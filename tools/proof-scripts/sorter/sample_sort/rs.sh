#!/bin/bash
# rs.sh tag loadfile
B=/home/tmp/claude-5720/s/220923667373/scratchpad/w6-samplesort-tmp/n; tag=$1; cd /home/tmp/claude-5720/s/220923667373/scratchpad/w6-samplesort
rm -f $B/fifo_$tag; mkfifo $B/fifo_$tag; : > $B/ro_$tag.txt
( exec 3<>$B/fifo_$tag; java -Xmx16g -Dlogback.configurationFile=/home/tmp/claude-5720/s/220923667373/scratchpad/w6-samplesort/gradle/disablelogging.xml -Djava.io.tmpdir=/home/tmp/claude-5720/s/220923667373/scratchpad/w6-samplesort-tmp/jtmp -Dkey.contractOrder=/home/tmp/claude-5720/s/220923667373/scratchpad/w6-samplesort/contract-order.txt -cp /home/tmp/claude-5720/s/220923667373/scratchpad/w6-samplesort/tools/key-cli-3.1.0-dev.jar:/home/tmp/claude-5720/s/220923667373/scratchpad/w6-samplesort-tmp/repl:/home/tmp/claude-5720/s/220923667373/scratchpad/w6-samplesort-tmp/cls Repl5 "$2" "$3" <&3 2>&1 | grep --line-buffered -v -a -E "INFO|WARN|^\sat |Unsolved" > $B/ro_$tag.txt ) &
