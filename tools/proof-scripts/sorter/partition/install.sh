#!/bin/bash
# install.sh shortname "filename-signature"
W=/home/tmp/claude-5720/s/220923667373/scratchpad/wtSP/src/main/key/Sorter
dst="$W/de.wiesler.Sorter(de.wiesler.Sorter__$2).JML $3.0.proof"
sed 's#^\\javaSource ".*";#\\javaSource "../../java";#' /home/tmp/claude-5720/s/220923667373/scratchpad/sp/proofs/$1.proof > "$dst"
grep -n "javaSource" "$dst"; echo "$dst"
