#!/bin/bash
# inst.sh src.proof ClassDir "filename.proof"   -> installs into wtMX/src/main/key/ClassDir and replays
W=/home/tmp/claude-5720/s/220923667373/scratchpad/wtMX
d=$W/src/main/key/$2; [ "$2" = "." ] && d=$W/src/main/key
js='../../java'; [ "$2" = "." ] && js='../java'
sed "s#^\\\\javaSource \".*\";#\\\\javaSource \"$js\";#" "$1" > "$d/$3"
cd $W; /home/tmp/claude-5720/s/220923667373/scratchpad/mx/rp.sh "${d#$W/}/$3"
