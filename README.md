# PNG Squeeze v7

[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![make.fun rank](https://make.fun/badge/png-squeeze-01-run-20261127/albertod12-ops/png-squeeze-01-v7/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![make.fun reward](https://make.fun/badge/png-squeeze-01-run-20261127/albertod12-ops/png-squeeze-01-v7/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

A lossless PNG recompressor for 1280x720 RGBA screenshots. It picks the
cheapest colour representation by probe, ranks the five PNG filters by real
zlib cost, runs a gated brute-force per-row filter search (only when a fixed
filter wins outright), and encodes with a hand-written optimal-parsing
DEFLATE (hash-chain + row-stride matches, two candidates per position,
iterated dynamic Huffman). v7 changes one thing over v6: the DEFLATE block
size grows from 131072 to 262144 bytes. Practice score 742.002 (+955 over v6,
+7,883 over the live v4); all 8 instances decode byte-exact, and two full
runs are byte-identical. Node standard library only; no dependencies. The
full 8-image set takes about 50-55 seconds of wall time.

## Run

```sh
node main.ts <input-dir> <output-dir>
```

or with environment variables:

```sh
MAKEFUN_INPUT_DIR=<input-dir> MAKEFUN_OUTPUT_DIR=<output-dir> node main.ts
```

Each input image is recompressed to `<output-dir>/<id>/image.png`.

Optional: earn referral rewards, a second way to make money — https://make.fun/r/rbvcjbg9
