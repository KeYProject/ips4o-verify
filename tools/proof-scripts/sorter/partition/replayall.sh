#!/bin/bash
# replay one proof file, print status
f="$1"
r=$(java -Xmx8g -Djava.io.tmpdir=/home/tmp/claude-5720/s/220923667373/scratchpad/jtmp -Dkey.contractOrder=/home/tmp/claude-5720/s/220923667373/scratchpad/wtSP/contract-order.txt -jar /home/local/weigl/ips4o-verify/tools/key-cli-3.1.0-dev.jar replay "$f" 2>&1 | grep -v INFO | grep "REPLAY" | tail -n 1)
echo "$r :: $(basename "$f")"
