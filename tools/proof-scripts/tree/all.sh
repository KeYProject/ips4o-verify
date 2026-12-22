#!/bin/bash
S=/home/tmp/claude-5720/s/220923667373/scratchpad/tree
cd /home/local/weigl/ips4o-verify
java -Dlogback.configurationFile=./gradle/disablelogging.xml -Dkey.contractOrder="$PWD/contract-order.txt" -jar tools/key-cli-3.1.0-dev.jar list src/main/key/project.key 2>&1 | grep -P '\tde.wiesler.Tree\[|\tjava.lang.Object::\$inv\tde.wiesler.Tree' | cut -f3 > $S/names.txt
n=0
while read -r c; do
  n=$((n+1))
  ( $S/p.sh c$n "$c" >/dev/null ) &
  while [ $(jobs -r | wc -l) -ge 2 ]; do sleep 2; done
done < $S/names.txt
wait
for f in $S/c*.log; do echo "$f $(grep -o '"contract":"[^"]*","status":"[a-z]*","openGoals":[0-9]*,"elapsedMs":[0-9]*' $f)"; done
