# Large tables and lossless storage

The [research checkpoint](https://github.com/NoahWLono/GPT6-Solves-Classic-Games/releases/tag/doublesix-wip-2026-12-20) is a source tag. It has no separate binary assets. Use the current main branch for the newest results. The large home matrices can be regenerated locally. The [certificate directory](../certs/) contains raw-file digests and the smaller databases. The publishing utility in scripts/assets.py is for a maintainer with release asset permissions. It has no remote binary manifest to download at this checkpoint.

For the cubeless fifteen-checker table, allow 22 GB free to retain both packed and unpacked forms. Use a C++20 compiler with OpenMP and the BSD-licensed Zstandard library and headers. Validity is established on the raw stream after unpacking. Zstandard versions may differ in compressed output. The raw digest, the independently derived edge list and the all-state scan are the relevant checks.

```sh
make build/codec
make matrix
build/codec pack 54264 4 1 build/b15.bin build/b15.dsc
build/codec unpack build/b15.dsc | cmp build/b15.bin -
make verify-matrix
sha256sum -c certs/home.sha256
# Alternatively, read a stored integer by roller and opponent ID
build/codec get build/b15.dsc 54263 54263
```

The format of DSC1 is little-endian. The 16-byte header contains the ASCII magic, side count, bytes per signed field (2 or 4) and number of fields (1 or 2), as four uint32 words. Divide the square into up to 64 rows by 2,048 columns per tile. A row-major uint64 offset directory has an absolute byte offset for each tile and one final offset equal to the file length. Each tile is independent. Rows correspond to opponent IDs and columns to roller IDs. See [codec.cpp](../src/codec.cpp).

Take the difference from the prior row, then the prior column, resetting at tile edges to zero. Compute modulo the word size. Form the usual zigzag code of this signed residue, then concatenate the field planes in order and within each field the byte planes from low to high. Each such plane uses row-major order. Compress this byte array by Zstandard, retaining the uncompressed planes if the compressed size is at least the array length. A full-length tile therefore needs no decompressor. The inverse zigzag and two prefix sums recover every bit of each word. This is reversible representation. Any numerical rounding in the underlying certificate is accounted for separately.

For two related matrices with the same layout, use `build/codec delta-pack base.dsc second.bin difference.dsc` and `build/codec delta-unpack base.dsc difference.dsc`. A difference is an ordinary DSC1 matrix of unsigned word differences modulo the word size. It is meaningful only with the specified base. Validate the raw digest of the reconstructed result. This keeps the independently checked centered Jacoby values available without storing a second nearly identical copy. The Python reader supports modular differences and random access for either word size.

```sh
python3 src/query.py home 15 build/b15.dsc 6,6 6,6 --dice 2 1
python3 src/home_query.py build/c15.dsc 6,6 6,6 --cube jacoby \
  --center-file build/center15.dsc --jacoby-delta certs/jacoby15.delta.dsc
```

## Measured full-home storage

All sizes here are bytes. A 15-checker side ID includes the empty side, so the square arrays include the padding used by the verifier.

| File | Decoded | DSC1 | Availability |
|---|---:|---:|---|
| Cubeless | 11,778,326,784 | 9,542,321,788 | Local, source and raw digest public |
| Both owned fields | 11,778,326,784 | 6,866,694,571 | Local, source and raw digest public |
| Ordinary center | 5,889,163,392 | 3,111,536,909 | Local, source and raw digest public |
| Jacoby center | 5,889,163,392 | 41,186,192 | Public delta against ordinary center |

The three standalone matrices and the delta total 19,561,739,460 bytes. All four were independently decoded and compared with their raw files before those scratch copies were retired. The local workflow for the additional owned and centered matrices is

    make owned-home verify-owned-home
    build/codec pack 54264 2 2 build/c15.bin build/c15.dsc
    make center-home verify-center-home KIND=center
    build/codec pack 54264 2 1 build/center15.bin build/center15.dsc
    build/codec delta-unpack build/center15.dsc certs/jacoby15.delta.dsc >build/jacoby15.bin
    make verify-center-home KIND=jacoby
    sha256sum -c certs/owners.sha256 certs/center15.sha256 certs/jacoby15.sha256
    make verify-home-overlap

Use the earlier cubeless commands as well. Budget 56 GB free to retain both forms of all four outputs, plus space for lower-count databases and builds. To reduce peak disk requirements, compare each packed file with its original before retiring raw files no longer needed. The centered solver and center scans require a raw owned file.

The [overlap program](../scripts/cube_overlap.py) retrieves every live six-left pair, translating independently between colexicographic and pip IDs. It reconstructs all lower bounds from the upper files by legal roll enumeration, compares each signed interval with its exact rational using integer products, and checks the Jacoby difference vanishes throughout this region. [All 4,259,645 comparisons passed](../benchmarks/cube-overlap.txt). This cross-check supplements the independent all-state scans.

### Direct stream for the cubeless grid

`make stream-grid` uses about 12 GB RAM and streams complete 64-row groups to the same codec, so no full uncompressed temporary file is needed. It decodes and verifies the raw digest. [Packed digests](../certs/packed.sha256) also identify the exact byte streams on the development system. Library versions can change lossless coding without changing decoded values.
