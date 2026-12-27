#!/bin/bash
# rp.sh <proof relative to wtBX>
W=/home/tmp/claude-5720/s/220923667373/scratchpad/wtBX
cd $W
r=$(timeout 3000 java -Xmx8g -Dlogback.configurationFile=$W/gradle/disablelogging.xml -Djava.io.tmpdir=/home/tmp/claude-5720/s/220923667373/scratchpad/jtmp -Dkey.contractOrder="$W/contract-order.txt" -jar tools/key-cli-3.1.0-dev.jar replay "$1" 2>&1 | tail -1 | cut -c1-60)
echo "$r | $1"
