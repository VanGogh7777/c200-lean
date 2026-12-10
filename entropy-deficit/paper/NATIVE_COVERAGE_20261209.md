# Native Lean coverage for the off-half Gaussian result

9 December 2026 · C200 v1, *Reading a conserved thermal register*

The selected declaration gives two conclusions at every fixed real offset
u and temperature T with T > 0 and u outside the half-integers.

| Manuscript location | Checked native declaration |
| --- | --- |
| Section 2, p. 2, and Appendix C, pp. 13–14. Positive full-charge capacity C. | `C200.NativeChargeJoin.thermal_integerCapacity_pos_off_half` |
| Appendix C, pp. 13–14. Eventual uniform linear deficit in the full-charge entropy in bits. | `C200.NativeChargeJoin.thermal_chargeMass_off_half_bits` |

The theorem `C200.RegistrySurface.native_off_half_capacity_and_deficit`
joins the two conclusions. The comparison uses the original recurrence
F₀ = 0, F₁ = 1, Fᵢ₊₂ = Fᵢ₊₁ − 4Fᵢ and the corresponding integer address
reduced modulo 2ᵈ, representing Eq. (1). The proof connects the stand-alone
address to the native recursion by induction. It then identifies the full
countable pushforward, its real probability mass and the capacity defined
from the information increments. The native theorem
`C200.Physical.integer_spatial_limit` proves the entropy-limit
interpretation of that capacity for normalized integer site laws.

The site law uses inverse width 1/(2T) and sums the Boltzmann weights over
all integers. The Lean proof uses Gaussian Poisson summation and duality to
establish the nonvanishing used by the native strict-rate argument. The
manuscript uses the Jacobi triple product for that step. The Lean proof
then uses a triangular entropy bound for translated complex charge
observables and pays the carry boundary cost with an explicit code. This
is a different proof of the selected conclusion from the manuscript's
32nd-moment argument. The deficit is a positive ε in H(Q_d) ≤ d(1 − ε) at every d ≥ K. Both ε and K may depend on
u and T.

The scope here is the full-charge law. Appendix C's folded one-report
capacity C₁ and the operational guarantees for protected writes, report
counts and error rates are outside this comparison. The manuscript's p. 15
note describes the earlier finite formalization. The present selected
proof uses a 74-module native source closure. The PDF in this project is
the unchanged v1 edition with SHA-256
`cad09f9259a7f6183f6ec4fe5f749c10c4d3e5b92c5de52b40b7e560cdcaff82`.

This note is available under the Apache License, Version 2.0. See the
project notice for research, proof and dependency credits.
