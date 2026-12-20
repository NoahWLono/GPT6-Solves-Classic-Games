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
