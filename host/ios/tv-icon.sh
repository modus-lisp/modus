#!/bin/sh
# tv-icon.sh ICON.png OBJS SDKN OUT -- an Apple TV's icon, made from a square one (build-ios.sh, MODUS_IOS_ICON): a
# layered image stack (two layers, the picture cropped to the TV's 5:3) at 400x240 and 800x480, its App Store size
# (1280x768), and the top shelf images (the picture in the middle of a dark band), compiled into OUT's Assets.car;
# the Info.plist keys they need are written to OBJS/icon.plist.
set -eu
ICON=$1; OBJS=$2; SDKN=$3; OUT=$4
CAT=$OBJS/Assets.xcassets; BRAND="$CAT/App Icon & Top Shelf Image.brandassets"
J='"info":{"author":"xcode","version":1}'
mkdir -p "$BRAND"
echo "{$J}" > "$CAT/Contents.json"
crop() {  # crop() SRC W H DST: the middle of SRC at W:H, scaled to W x H
  sips -s format png --cropToHeightWidth $(( 1024 * $3 / $2 )) 1024 "$1" --out "$4.tmp.png" >/dev/null
  sips -s format png -z "$3" "$2" "$4.tmp.png" --out "$4" >/dev/null; rm -f "$4.tmp.png"
}
stack() {  # stack() NAME SIZES...: an image stack of a back and a front layer, each its picture at each size
  ST="$BRAND/$1.imagestack"; shift
  mkdir -p "$ST"
  echo "{$J,\"layers\":[{\"filename\":\"Front.imagestacklayer\"},{\"filename\":\"Back.imagestacklayer\"}]}" > "$ST/Contents.json"
  for L in Front Back; do
    SET="$ST/$L.imagestacklayer/Content.imageset"; mkdir -p "$SET"; echo "{$J}" > "$ST/$L.imagestacklayer/Contents.json"
    IMGS=""; SCALE=1
    for WH in "$@"; do
      W=${WH%x*}; H=${WH#*x}; crop "$ICON" "$W" "$H" "$SET/$L-$WH.png"
      IMGS="$IMGS${IMGS:+,}{\"idiom\":\"tv\",\"scale\":\"${SCALE}x\",\"filename\":\"$L-$WH.png\"}"; SCALE=$((SCALE + 1))
    done
    echo "{\"images\":[$IMGS],$J}" > "$SET/Contents.json"
  done
}
shelf() {  # shelf() NAME W H: the picture, as tall as the shelf, in the middle of the dark of space, at 1x and 2x
  SET="$BRAND/$1.imageset"; mkdir -p "$SET"; IMGS=""
  for S in 1 2; do
    W=$(( $2 * S )); H=$(( $3 * S ))
    sips -s format png -z $H $H "$ICON" --out "$SET/s$S.png" >/dev/null
    sips -s format png --padToHeightWidth $H $W --padColor 0B0820 "$SET/s$S.png" --out "$SET/s$S.png" >/dev/null
    IMGS="$IMGS${IMGS:+,}{\"idiom\":\"tv\",\"scale\":\"${S}x\",\"filename\":\"s$S.png\"}"
  done
  echo "{\"images\":[$IMGS],$J}" > "$SET/Contents.json"
}
stack "App Icon" 400x240 800x480
stack "App Icon - App Store" 1280x768
shelf "Top Shelf Image" 1920 720
shelf "Top Shelf Image Wide" 2320 720
cat > "$BRAND/Contents.json" <<JSON
{"assets":[
 {"filename":"App Icon - App Store.imagestack","idiom":"tv","role":"primary-app-icon","size":"1280x768"},
 {"filename":"App Icon.imagestack","idiom":"tv","role":"primary-app-icon","size":"400x240"},
 {"filename":"Top Shelf Image Wide.imageset","idiom":"tv","role":"top-shelf-image-wide","size":"2320x720"},
 {"filename":"Top Shelf Image.imageset","idiom":"tv","role":"top-shelf-image","size":"1920x720"}],
 $J}
JSON
xcrun actool --compile "$OUT" --platform $SDKN --minimum-deployment-target 18.0 --target-device tv \
  --app-icon "App Icon & Top Shelf Image" --output-partial-info-plist "$OBJS/icon.plist" "$CAT" > "$OBJS/actool.log"
