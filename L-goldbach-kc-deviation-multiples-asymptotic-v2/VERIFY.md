# Local verification

This is an independently prepared proof of Goldbach Research task
`L-goldbach-kc-deviation-multiples-asymptotic-v2`, not the proof accepted by
the project. The source bundle digest recorded by Leck is
`7a10fabaecb6dda4946d48f870db9acff4e76e38190bcc9fa562723bac2a2d0f`.

- Entry: `lean/Conjectures/Goldbach/KcDeviationMultiplesAsymptoticV2.lean`
- Base: [Goldbach upstream at 66883d2481f350526dd9d91c2d308a581a96ee42](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/66883d2481f350526dd9d91c2d308a581a96ee42)
- Toolchain: Lean 4.36.0; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Verified locally on the pinned upstream environment with Lean and
  Leck 0.3.7. The reported axiom list was `propext`, `Classical.choice`,
  `Quot.sound`. The proof uses the pinned upstream RH/GRH results as
  dependencies; it does not claim new proofs of those results.
- Our proof was received by Goldbach Research but subsequently superseded
  by another contributor's official proof.

The Lean sources here are byte-for-byte those used for the local replay.
Verify them with `sha256sum -c SOURCE-SHA256.txt`. Replay on a disposable
checkout of the pinned base with its Mathlib and official GRH dependency
available, not by replacing files in a current project checkout. Use this
directory's `lean/` as a source overlay and compile the modules in
`BUILD-ORDER.txt` in order, making the resulting .olean files available in
the overlay on LEAN_PATH. Compile the entry last with the pinned Lean
toolchain and project Lake environment. See `PLATFORM-IMPORTS.txt` for
external modules. This repository intentionally does not ship their
build artifacts or the upstream project source tree.

## Attribution

The proof follows Karalis and Cleveland, *Two-sided deviations in
Goldbach's formula on arithmetic progressions under GRH*, version 5
([Zenodo](https://zenodo.org/records/24943007)). The selected analytic and
weighted-inverse helpers are adapted from the public upstream Goldbach
proof sources at the base revision above; the applicable Apache-2.0
license is included. These files contain the locally ported/adapted
versions, not an unmodified upstream distribution. Source notices were
retained, including Joris Roos's notice in `WeightedInverse.lean`.
