#!/bin/bash
# replay.sh session cmdsfile  -- feeds blocks one by one, prints status lines
D=/home/tmp/claude-5720/s/220923667373/scratchpad/sp
s=$1; f=$2; blk=""
while IFS= read -r line; do
  if [ -z "$blk" ] && [[ "$line" != RUN* ]]; then
    r=$(printf '%s\n' "$line" | $D/cmd.sh $s | grep -E "^(OK|SCRIPT|CAUSE|OPEN|HIDDEN|NAMED|AUTOSUB|APPLIED|NOT APPLIED|NO GOAL|ERR|SAVED)" | tr '\n' ' '); echo "[$line] $r"; continue
  fi
  blk="$blk$line"$'\n'
  if [ "$line" = "GO" ]; then
    r=$(printf '%s' "$blk" | $D/cmd.sh $s | grep -E "^(OK|SCRIPT|CAUSE|OPEN|NO GOAL|ERR)" | tr '\n' ' '); echo "[$(echo "$blk" | head -1)] $r"; blk=""
  fi
done < $f
