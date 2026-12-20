#!/bin/bash
# usage: ./run3.sh HI NSHARDS  -> rows of Erdos699.shape for off in {0,1,2}; writes out3/SUMMARY.txt
cd "$(dirname "$0")"; mkdir -p out3
HI=$1; NS=$2
for off in 0 1 2; do
  for ((s=0; s<NS; s++)); do
    ( python3 -I verify_i3.py rows3 8 $HI $off $s $NS > out3/rows_${off}_$s.txt 2>out3/shard_${off}_$s.log &&
      nice -n 5 ./factor128 < out3/rows_${off}_$s.txt > out3/fac_${off}_$s.txt &&
      nice -n 5 python3 -I verify_i3.py check3 out3/rows_${off}_$s.txt out3/fac_${off}_$s.txt >> out3/shard_${off}_$s.log 2>&1 ) &
  done
  wait
done
grep -H -e rows -e CHECKED3 -e COUNTER -e Error out3/shard_*.log > out3/SUMMARY.txt
echo DONE >> out3/SUMMARY.txt
