#!/usr/bin/env python3
"""Verify an SEV-SNP ATTESTATION_REPORT for attested SSH.

  verify-report.py <report.bin> [--hostkey FILE | --hostkey-hex HEX | --hostkey-b64 BLOB | --report-data HEX]
                   [--measurement HEX] [--chip-id HEX] [--vcek CERT.pem|DER] [--chain CHAIN.pem]
                   [--host-data HEX] [--min-tcb HEX] [--ark-sha256 HEX]
                   [--policy HEX] [--platform-bits HEX] [--crl CRL.der]
                   [--unbound-vcek yes] [--no-signature yes]

Checks, each printed and any failure fatal:
  * report_data == SHA-512 of the 32 raw Ed25519 host public key bytes, given as
    a file of raw bytes, hex (what the server prints as SNP-HOSTKEY), or the
    base64 blob from `ssh-keyscan` / known_hosts / ssh -v ("ssh-ed25519 AAAA...")
    (or == --report-data)
  * measurement == --measurement (the DDC'd image's launch digest)
  * chip_id (64 bytes at 0x1A0) == --chip-id (pins the report to one CPU socket)
  * ECDSA P-384 signature over bytes 0..0x2A0 with the VCEK (if given);
    r and s are 72-byte little-endian fields at 0x2A0 / 0x2E8.
  * host_data (32 bytes at 0xC0) == --host-data (the attested builder: SHA-256 of the release archive)
  * always: policy DEBUG (bit 19) and MIGRATE_MA (bit 18) off, no migration agent
    (REPORT_ID_MA all ones), VMPL 0, signed by a VCEK with ECDSA P-384 (algo 1)
  * always: the measurement is not `revoked' in scripts/release-pins.txt
  * the VCEK is THIS chip's at THIS TCB: AMD's certificate extensions (hwID, and the boot loader,
    TEE, SNP and microcode SPLs) == the report's chip_id and reported_tcb.  Without it any AMD
    chip's key could sign a report naming ours.  --unbound-vcek yes skips it, for tests whose
    signer is a key of our own.
  * the chain's root is --ark-sha256 (of its public key), not merely self-signed
  * policy == --policy; every PLATFORM_INFO bit in --platform-bits is set (0x20: ALIAS_CHECK_COMPLETE)
  * --crl: AMD's list, signed by the ARK and current, does not have the ASK or the VCEK
  * the certificates are within their dates
  * a --chain is required with --vcek unless --unbound-vcek yes (a test's own signer)
  * a signature is required: no --vcek is a FAIL unless --no-signature yes says it is on purpose
  * reported_tcb and launch_tcb >= --min-tcb in every component byte (Milan/Genoa layout: byte 0 boot loader,
    1 TEE, 6 SNP, 7 microcode; the report's own little-endian u64)
Prints chip_id, TCBs and policy so a KDS VCEK fetch can be scripted from them.
"""
import sys, os, struct, hashlib
def u32(b,o): return struct.unpack_from('<I',b,o)[0]
def u64(b,o): return struct.unpack_from('<Q',b,o)[0]
PINS=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','scripts','release-pins.txt')
def revoked():
    r={}
    for l in open(PINS):
        f=l.split(None,2)
        if f and f[0]=='revoked': r[bytes.fromhex(f[1])]=f[2].strip()
    return r
# AMD's VCEK extensions ("VCEK Certificate and KDS Interface Specification", table 8), and the
# byte of the report's reported_tcb each SPL is (Milan / Genoa layout)
OID='1.3.6.1.4.1.3704.1.'
SPLS=((OID+'3.1',0,'boot loader'),(OID+'3.2',1,'TEE'),(OID+'3.3',6,'SNP'),(OID+'3.8',7,'microcode'))
def der_int(v):
    if len(v)<3 or v[0]!=2 or v[1]!=len(v)-2: raise ValueError('not a DER INTEGER: '+v.hex())
    return int.from_bytes(v[2:],'big')
def vcek_binding(cert, rep):
    """None when CERT is the VCEK of the report's chip at its reported TCB, else what differs."""
    x={e.oid.dotted_string:getattr(e.value,'value',b'') for e in cert.extensions}
    hw=x.get(OID+'4')
    if hw is None: return 'the certificate has no hwID extension'
    if len(hw)==66 and hw[:2]==b'\x04\x40': hw=hw[2:]
    if hw!=rep[0x1A0:0x1E0]: return 'the certificate is chip '+hw.hex()[:16]+'..., not the report\'s'
    for oid,byte,name in SPLS:
        if oid not in x: return 'the certificate has no %s SPL'%name
        v=der_int(x[oid])
        if v!=rep[0x180+byte]: return '%s SPL %d in the certificate, %d in the report'%(name,v,rep[0x180+byte])
    return None
def main():
    a=sys.argv[1:]; rep=open(a[0],'rb').read(); opts={}
    i=1
    known={'--'+o for o in ('hostkey hostkey-hex hostkey-b64 report-data measurement chip-id vcek chain host-data min-tcb ark-sha256 policy platform-bits crl unbound-vcek no-signature').split()}
    while i<len(a):
        if a[i] not in known or i+1>=len(a) or a[i] in opts: print("bad, repeated or valueless option:",a[i]); print("VERDICT FAIL"); sys.exit(2)
        opts[a[i]]=a[i+1]; i+=2
    assert len(rep)>=1184, f"report is {len(rep)} bytes, expected 1184"
    print(f"version {u32(rep,0)} guest_svn {u32(rep,4)} policy {u64(rep,8):#x} vmpl {u32(rep,0x30)} sig_algo {u32(rep,0x34)} signed_by {['VCEK','VLEK','?','?','?','?','?','none'][(u32(rep,0x48)>>2)&7]}")
    print(f"current_tcb {u64(rep,0x38):#018x} reported_tcb {u64(rep,0x180):#018x} committed_tcb {u64(rep,0x1E0):#018x} launch_tcb {u64(rep,0x1F0):#018x}")
    print("chip_id", rep[0x1A0:0x1E0].hex())
    rd=rep[0x50:0x90]; meas=rep[0x90:0xC0]
    print("report_data", rd.hex()); print("measurement", meas.hex())
    ok=True
    dbg=(u64(rep,8)>>19)&1; print("policy debug off:", dbg==0); ok&=dbg==0
    pol=u64(rep,8); ma=((pol>>18)&1)==0 and rep[0x160:0x180]==b'\xff'*32
    print("no migration agent:", ma); ok&=ma
    why=revoked().get(meas); print("measurement not revoked:", why is None, why or ''); ok&=why is None
    print("vmpl 0:", u32(rep,0x30)==0); ok&=u32(rep,0x30)==0
    sb=(u32(rep,0x48)>>2)&7; print("signed by a VCEK, ECDSA P-384:", sb==0 and u32(rep,0x34)==1); ok&=(sb==0 and u32(rep,0x34)==1)
    pi=u64(rep,0x40); print("platform_info %#x:"%pi, ', '.join(n if pi>>b&1 else 'no '+n for b,n in enumerate(('SMT','TSME','ECC','RAPL off','ciphertext hiding','alias check'))))
    if '--policy' in opts:
        pok=u64(rep,8)==int(opts['--policy'],16); print("policy is %s:"%opts['--policy'], pok); ok&=pok
    if '--platform-bits' in opts:
        w=int(opts['--platform-bits'],16); print("platform_info has bits %#x:"%w, pi&w==w); ok&=pi&w==w
    if '--host-data' in opts:
        want=bytes.fromhex(opts['--host-data']); hd=rep[0xC0:0xE0]
        print("host_data", hd.hex()); print("host_data matches:", hd==want and any(want)); ok&=(hd==want and any(want))
    if '--min-tcb' in opts:
        mt=struct.pack('<Q',int(opts['--min-tcb'],16)); rt=rep[0x180:0x188]
        tok=all(rt[k]>=mt[k] for k in (0,1,6,7))
        print("reported_tcb >= min_tcb (%s):" % opts['--min-tcb'], tok); ok&=tok
        lt=rep[0x1F0:0x1F8]; tok=all(lt[k]>=mt[k] for k in (0,1,6,7))
        print("launch_tcb >= min_tcb:", tok); ok&=tok
    hk=None
    if '--hostkey' in opts: hk=open(opts['--hostkey'],'rb').read()
    if '--hostkey-hex' in opts: hk=bytes.fromhex(opts['--hostkey-hex'])
    if '--hostkey-b64' in opts:
        import base64
        blob=base64.b64decode(opts['--hostkey-b64'].split()[-1] if ' ' in opts['--hostkey-b64'] else opts['--hostkey-b64'])
        n=struct.unpack_from('>I',blob,0)[0]; assert blob[4:4+n]==b'ssh-ed25519', blob[4:4+n]
        m=struct.unpack_from('>I',blob,4+n)[0]; hk=blob[8+n:8+n+m]
    if hk is not None:
        assert len(hk)==32, f"host key is {len(hk)} bytes, expected 32 raw Ed25519 bytes"
        print("hostkey", hk.hex())
        want=hashlib.sha512(hk).digest()
        print("report_data == SHA-512(hostkey):", rd==want); ok&=rd==want
    if '--report-data' in opts:
        want=bytes.fromhex(opts['--report-data']); print("report_data matches:", rd==want); ok&=rd==want
    if '--measurement' in opts:
        want=bytes.fromhex(opts['--measurement']); print("measurement matches:", meas==want); ok&=meas==want
    if '--chip-id' in opts:
        want=bytes.fromhex(opts['--chip-id']); print("chip_id matches:", rep[0x1A0:0x1E0]==want); ok&=rep[0x1A0:0x1E0]==want
    if '--vcek' in opts:
        from cryptography import x509
        from cryptography.hazmat.primitives.asymmetric import ec, rsa, padding
        from cryptography.hazmat.primitives.asymmetric.utils import encode_dss_signature
        from cryptography.hazmat.primitives import hashes
        raw=open(opts['--vcek'],'rb').read()
        cert=x509.load_pem_x509_certificate(raw) if raw.startswith(b'-----') else x509.load_der_x509_certificate(raw)
        if '--chain' in opts:
            # ASK then ARK, as AMD KDS serves cert_chain; the ARK is self-signed RSA-PSS 4096.
            pems=[b'-----BEGIN'+c for c in open(opts['--chain'],'rb').read().split(b'-----BEGIN')[1:]]
            ask,ark=[x509.load_pem_x509_certificate(c) for c in pems[:2]]
            def rsa_pss_ok(issuer, c):
                try:
                    issuer.public_key().verify(c.signature, c.tbs_certificate_bytes,
                        padding.PSS(mgf=padding.MGF1(c.signature_hash_algorithm), salt_length=c.signature_hash_algorithm.digest_size), c.signature_hash_algorithm)
                    return True
                except Exception as e: return False
            cok = rsa_pss_ok(ark, ark) and rsa_pss_ok(ark, ask) and rsa_pss_ok(ask, cert) and cert.issuer==ask.subject and ask.issuer==ark.subject
            if '--ark-sha256' in opts:
                from cryptography.hazmat.primitives import serialization as ser
                got=hashlib.sha256(ark.public_key().public_bytes(ser.Encoding.DER,ser.PublicFormat.SubjectPublicKeyInfo)).hexdigest()
                print("the root is the pinned ARK:", got==opts['--ark-sha256'].lower()); ok&=got==opts['--ark-sha256'].lower()
            print("signing key <- ASK/ASVK <- ARK chain:", cok, "| ARK", ark.subject.rfc4514_string()); ok&=cok
            import datetime
            now=datetime.datetime.now(datetime.timezone.utc)
            def utc(c,w): return getattr(c,w+'_utc',None) or getattr(c,w).replace(tzinfo=datetime.timezone.utc)
            dok=all(utc(c,'not_valid_before')<=now<=utc(c,'not_valid_after') for c in (cert,ask,ark))
            print("certificates are within their dates:", dok); ok&=dok
            if '--crl' in opts:
                try:
                    raw=open(opts['--crl'],'rb').read()
                    crl=x509.load_pem_x509_crl(raw) if raw.startswith(b'-----') else x509.load_der_x509_crl(raw)
                    ha=crl.signature_hash_algorithm
                    ark.public_key().verify(crl.signature, crl.tbs_certlist_bytes, padding.PSS(mgf=padding.MGF1(ha),salt_length=ha.digest_size), ha)
                    if not utc(crl,'last_update')<=now<=utc(crl,'next_update'): raise ValueError('the list is out of date')
                    hit=[c.subject.rfc4514_string()[:20] for c in (ask,cert) if crl.get_revoked_certificate_by_serial_number(c.serial_number)]
                    print("not on AMD's revocation list:", not hit, hit or ''); ok&=not hit
                except Exception as e: print("AMD's revocation list: BAD", repr(e)); ok=False
        elif opts.get('--unbound-vcek')!='yes' or '--ark-sha256' in opts or '--crl' in opts:
            print("chain to AMD's root: not checked (no --chain)"); ok=False
        if opts.get('--unbound-vcek')=='yes': print("VCEK is this chip's at this TCB: NOT CHECKED (--unbound-vcek)")
        else:
            try: why=vcek_binding(cert,rep)
            except Exception as e: why=str(e)
            print("VCEK is this chip's at this TCB:", why is None, why or ''); ok&=why is None
        r=int.from_bytes(rep[0x2A0:0x2A0+72],'little'); s=int.from_bytes(rep[0x2E8:0x2E8+72],'little')
        try:
            cert.public_key().verify(encode_dss_signature(r,s), rep[:0x2A0], ec.ECDSA(hashes.SHA384())); print("signature (VCEK/VLEK): valid")
        except Exception as e: print("signature (VCEK/VLEK): INVALID", e); ok=False
    else:
        print("VCEK signature: not checked (no --vcek)"); ok&=opts.get('--no-signature')=='yes'
    print("VERDICT", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
if __name__=='__main__': main()
