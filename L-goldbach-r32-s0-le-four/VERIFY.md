# Local verification

This is a local Lean proof for Goldbach Research task
`L-goldbach-r32-s0-le-four`, not the official accepted work by another
contributor. The frozen statement SHA-256 is
`9cf9a87b6ab46475a3e7e54f74c1fa115fa9beaf892cdcef13f9a2f0dd54251d`.

- Theorem: `R32S0Four.local_frozen_r32_s0_le_four_via426` in
  `source/LocalFrozenVia426.lean`.
- The filed target path is reproduced under `target/` as a byte-identical
  reference copy. It is not a second module to build.
- Toolchain: Lean 4.36.0; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- The exact frozen proposition and its local axiom audit passed with the
  pinned upstream `Main` available. The recursive audit reported only
  `propext`, `Classical.choice`, and `Quot.sound`. This uses the platform's
  RH/GRH declarations; it is not a new proof of RH/GRH or binary Goldbach.
- This version was not uploaded to Goldbach Research.

Verify source integrity with `sha256sum -c SOURCE-SHA256.txt`. The
`source/` tree contains the 1,622 local Lean modules, including the
terminal theorem and its axiom audit. Use it as the local source and
build overlay on the
[pinned Goldbach upstream checkout](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/66883d2481f350526dd9d91c2d308a581a96ee42).
Make the pinned Mathlib and actual upstream `Main` available. From the
pinned Lake environment, compile `BUILD-ORDER.txt` in order (module
`A.B` is `source/A/B.lean`), with `lean -j 1 -DautoImplicit=false`.
Write a fresh .olean for each module to the overlay and keep that overlay
on LEAN_PATH. The last module prints the axiom audit. No precompiled
artifacts are included. See `provenance/PLATFORM-BASE.txt` for exact base
details and `PLATFORM-IMPORTS.txt` for external imports.

## Attribution

The analytic source ports include changes and local namespaces relative
to the upstream ternary Goldbach development, including work by Elliot
Glazer and contributors and Charlie Reams's formalization of Harald
Andres Helfgott's ternary Goldbach theorem. The historical Apache-2.0
license and notice are retained verbatim in `provenance/`. That notice
also discusses dependencies in its original historical release, which
this repository does not vendor. The pinned upstream `Main` provides
the RH and primitive Dirichlet GRH results credited to Levent Alpoege.
