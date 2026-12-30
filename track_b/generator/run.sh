#!/bin/sh
# usage: OUT=dir KT_H=1.2106 KT_3=1.1142 KT_4=1.164 run.sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
P="${PYTHON:-python3}"
cd "$(dirname "$0")"; mkdir -p $OUT
{ echo "KT=$KT_H $P gen_KGH.py rho"; for i in $(seq 0 17); do echo "KT=$KT_H $P gen_KGH.py $i"; done
  for k in 0 1 2; do echo "KT=$KT_3 $P gen_K32.py $k 3"; echo "KT=$KT_4 $P gen_K42.py $k 3"; done; } | xargs -P 4 -I{} sh -c '{}'
