#!/bin/bash
# usage: ./run.sh LO HI NSHARDS   (writes out/shard_*.log)
cd "$(dirname "$0")"; mkdir -p out
LO=$1; HI=$2; NS=$3
for ((s=0; s<NS; s++)); do
  ( python3 -I verify_i3.py rows $LO $HI $s $NS > out/rows_$s.txt 2>out/shard_$s.log &&
    nice -n 5 ./factor128 < out/rows_$s.txt > out/fac_$s.txt &&
    nice -n 5 python3 -I verify_i3.py check out/rows_$s.txt out/fac_$s.txt >> out/shard_$s.log 2>&1 ) &
done
wait
grep -h -e CHECKED -e COUNTER -e Error out/shard_*.log > out/SUMMARY.txt
echo DONE >> out/SUMMARY.txt
