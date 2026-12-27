#!/bin/bash
# inst.sh scratchname 'contract name'
cd /home/local/weigl/ips4o-verify
S=/home/tmp/claude-5720/s/220923667373/scratchpad/tree
n=$(echo "$2" | sed 's/^de.wiesler.Tree\[//; s/\]\.JML/.JML/' )
# derive file name: Class(Class__method(sig)).JML kind.N.proof
c="$2"; cls=de.wiesler.Tree
m=$(echo "$c" | sed -E 's/^[^\[]*\[([^:]*)::([^]]*)\]\.(.*)$/\1|\2|\3/')
cl=${m%%|*}; rest=${m#*|}; meth=${rest%%|*}; kind=${rest#*|}
meth=$(echo "$meth" | sed 's/\[/(/g; s/\]/)/g')
f="src/main/key/Tree/$cl($cl"__"$meth).$kind.proof"
sed 's#^\\javaSource .*#\\javaSource "../../java";#' $S/$1.proof > "$f"
echo "$f"
java -Dlogback.configurationFile=./gradle/disablelogging.xml -Dkey.contractOrder="$PWD/contract-order.txt" -jar tools/key-cli-3.1.0-dev.jar replay "$f" 2>&1 | tail -3
