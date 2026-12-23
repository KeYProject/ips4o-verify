#!/bin/bash
# repl.sh name "contract" [loadfile]
D=/home/tmp/claude-5720/s/220923667373/scratchpad/sp
n=$1; rm -f $D/$n.fifo; mkfifo $D/$n.fifo
(sleep 10000000 > $D/$n.fifo &)
$D/k.sh P ${3:-src/main/key-overflow/project.key} "$2" $D/$n.transcript < $D/$n.fifo 2>&1 | grep --line-buffered -v -E 'INFO|WARN' > $D/$n.log &
echo started
