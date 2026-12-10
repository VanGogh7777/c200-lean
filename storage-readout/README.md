# Metered storage and readout of a conserved thermal register

For a fixed offset and positive temperature supplied by finite binary tape
names, the actual integer-Gaussian register supports every fixed positive rate
below its full-charge capacity. A generated code at each sufficiently large
depth has exponentially small maximal message error with a fixed number of
complete modular reports. One polynomial bounds the joint charge for code
setup, writing and reading. The same theorem verifies the closed hold, the
operating bounds for a designed sparse array and the two ideal decision
comparisons for exact origin and uncoded command recovery.

- [Manuscript v1](paper/C200_Reading_a_conserved_thermal_register_v1.pdf)
- [Native proof and scope](paper/NATIVE_COVERAGE_20261210.md)

## Lean

The project pins Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake build Solution Challenge
lake comparator --config comparator.json
```

`Challenge` states the claim with one intentional theorem hole. `Solution`
proves it using the native setup and physical model. The selected theorem
uses `propext`, `Classical.choice` and `Quot.sound`.

Mark Gladden (`VanGogh7777`) is the responsible maintainer. AbPh-owned Lean
source, the PDF and the coverage note are available under
[Apache License 2.0](LICENSE). [Credits and dependency terms](NOTICE)
