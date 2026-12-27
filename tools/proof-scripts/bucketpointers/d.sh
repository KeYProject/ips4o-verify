#!/bin/bash
# d.sh name idx script [partial]   (uses mine.txt idx; constr project for idx in 1 3 4 51 152 204 205)
S=/home/tmp/claude-5720/s/220923667373/scratchpad/bp
cd /home/local/weigl/ips4o-verify
name=$(awk -F'\t' -v i=$2 '$1==i{print $3}' $S/mine.txt)
proj=${PROJ:-src/main/key/project-big-bp.key}
case $2 in 1|3|4|51|152|204|205) proj=src/main/key/project-constr-bp.key;; esac
timeout ${TO:-900} java -Dlogback.configurationFile=./gradle/disablelogging.xml -Dkey.contractOrder="$PWD/contract-order.txt" -cp tools/key-cli-3.1.0-dev.jar:$S/drv Drv $proj "$name" $3 $S/$1.proof $4 2>&1 | grep -v INFO | cut -c1-${W:-300}
