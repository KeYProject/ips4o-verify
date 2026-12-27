#!/bin/bash
# rstart.sh tag loadfile "contract"
S=/home/tmp/claude-5720/s/220923667373/scratchpad; W=$S/wjE; B=/home/tmp/claude-5720/s/220923667373/scratchpad/wjE-tmp/n
tag=$1
rm -f $B/fifo_$tag; mkfifo $B/fifo_$tag
: > $B/ro_$tag.txt
( exec 3<>$B/fifo_$tag; java -Xmx12g -Dlogback.configurationFile=$W/gradle/disablelogging.xml -Djava.io.tmpdir=$S/jtmp -Dkey.contractOrder=$W/contract-order.txt -cp $W/tools/key-cli-3.1.0-dev.jar:/home/tmp/claude-5720/s/220923667373/scratchpad/wjE-tmp/drv5 Repl5 "$2" "$3" <&3 2>&1 | grep --line-buffered -v -E "INFO|WARN" > $B/ro_$tag.txt ) &
