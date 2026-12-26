#!/bin/bash
# usage: p.sh idx name
cd /home/local/weigl/ips4o-verify
S=/home/tmp/claude-5720/s/220923667373/scratchpad/tree
java -Dlogback.configurationFile=./gradle/disablelogging.xml -Dkey.contractOrder="$PWD/contract-order.txt" -jar tools/key-cli-3.1.0-dev.jar prove --choose-contract "$2" --timeout 280000 --proof $S/$1.proof --print-open-goals src/main/key/project-big-tree.key > $S/$1.log 2>&1
tail -5 $S/$1.log
