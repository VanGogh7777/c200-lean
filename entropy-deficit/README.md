# Off-half Gaussian capacity of a conserved thermal register

This formalization accompanies Mark Gladden's v1 manuscript *Reading a
conserved thermal register*. It proves that for every positive temperature
and every offset outside the half-integer gates, the full-charge capacity
is positive and the base-2 charge entropy satisfies H(Q_d) ≤ d(1 − ε)
for some ε > 0 and all sufficiently large depths d. The charge is the manuscript's
dyadic address of independent, untruncated integer Gaussian rotors.

- [Manuscript v1](paper/C200_Reading_a_conserved_thermal_register_v1.pdf)
- [Native proof and claim map](paper/NATIVE_COVERAGE_20261209.md)

## Lean

The project uses Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The complete
dependency lock is in `lake-manifest.json`.

```sh
lake build Solution Challenge
lake comparator --config comparator.json
```

`Challenge` states the claim with a single intentional theorem hole.
`Solution` proves the same declaration through the native model. The
solution depends on `propext`, `Classical.choice` and `Quot.sound`.

Mark Gladden (`VanGogh7777`) is the responsible maintainer. AbPh-owned Lean
source, the included manuscript and the coverage note are available under
[Apache License 2.0](LICENSE). Mathlib and its dependencies retain their
own licenses and attribution. [Credits](NOTICE)
