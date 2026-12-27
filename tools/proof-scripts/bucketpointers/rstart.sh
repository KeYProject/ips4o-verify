#!/bin/bash
# rstart.sh tag idx [proj]
S=/home/tmp/claude-5720/s/220923667373/scratchpad/bp
cd /home/local/weigl/ips4o-verify
tag=$1; idx=$2; proj=${3:-src/main/key/project-bp-off.key}
name=$(awk -F'\t' -v i=$idx '$1==i{print $3}' $S/mine.txt)
case $idx in 1|3|4|51|152|204|205) proj=src/main/key/project-constr-bp.key;; esac
rm -f $S/fifo_$tag; mkfifo $S/fifo_$tag
: > $S/ro_$tag.txt
( exec 3<>$S/fifo_$tag; java -Dlogback.configurationFile=./gradle/disablelogging.xml -Dkey.contractOrder="$PWD/contract-order.txt" -cp tools/key-cli-3.1.0-dev.jar:$S/drv Repl $proj "$name" <&3 2>&1 | grep --line-buffered -v -E "INFO|WARN" > $S/ro_$tag.txt ) &
