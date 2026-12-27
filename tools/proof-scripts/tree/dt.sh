#!/bin/bash
# d.sh name 'contract' scriptfile [partial]
cd /home/local/weigl/ips4o-verify
S=/home/tmp/claude-5720/s/220923667373/scratchpad/tree
java -Dlogback.configurationFile=./gradle/disablelogging.xml -Dkey.contractOrder="$PWD/contract-order.txt" -cp tools/key-cli-3.1.0-dev.jar:$S/drv Drv src/main/key/project-big-tree.key "$2" $3 $S/$1.proof $4 2>&1 | cut -c1-${W:-400}
