# Large tables and lossless storage

Release [doublesix-wip-2026-12-20](https://github.com/NoahWLono/GPT6-Solves-Classic-Games/releases/tag/doublesix-wip-2026-12-20) is a data archive. Use the manifests under [certs](../certs/) for files that have completed publication. The manifest gives the complete compressed-file digest and the order, size and SHA-256 of each part. Concatenate in ascending part number with no separators. The GitHub CLI helper checks each part and resumes a partial download. No service is required to generate the underlying matrices from scratch.

For the cubeless fifteen-checker table, allow 22 GB free to retain both packed and unpacked forms. Use a C++20 compiler with OpenMP and the BSD-licensed Zstandard library and headers. Validity is established on the raw stream after unpacking. Zstandard versions may differ in compressed output. The raw digest, the independently derived edge list and the all-state scan are the relevant checks.

```sh
make build/codec
python3 scripts/assets.py download b15.dsc
build/codec unpack build/b15.dsc >build/b15.bin
make verify-matrix
sha256sum -c certs/home.sha256
# Alternatively, read a stored integer by roller and opponent ID
build/codec get build/b15.dsc 54263 54263
```

The format of DSC1 is little-endian. The 16-byte header contains the ASCII magic, side count, bytes per signed field (2 or 4) and number of fields (1 or 2), as four uint32 words. Divide the square into up to 64 rows by 2,048 columns per tile. A row-major uint64 offset directory has an absolute byte offset for each tile and one final offset equal to the file length. Each tile is independent. Rows correspond to opponent IDs and columns to roller IDs. See [codec.cpp](../src/codec.cpp).

Take the difference from the prior row, then the prior column, resetting at tile edges to zero. Compute modulo the word size. Form the usual zigzag code of this signed residue, then concatenate the field planes in order and within each field the byte planes from low to high. Each such plane uses row-major order. Compress this byte array by Zstandard, retaining the uncompressed planes if the compressed size is at least the array length. A full-length tile therefore needs no decompressor. The inverse zigzag and two prefix sums recover every bit of each word. This is reversible representation. Any numerical rounding in the underlying certificate is accounted for separately.
