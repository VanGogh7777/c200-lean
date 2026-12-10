# Native storage and readout coverage for C200 v1

This note accompanies the unchanged manuscript *Reading a conserved thermal
register*. The selected Lean declaration is
`C200.P6.Public.metered_storage_and_three_tasks` in [Solution.lean](../src/Solution.lean).
It combines the coded-message result in §§1, 3, 5 and 7, the positive contact
budget in Appendix A, and the ideal exact-origin and uncoded-command
comparisons in §7 and Eq. (6).

- **Fixed calibration and target rate.** The inputs are finite binary
  transition tables for the offset and temperature, each with a fixed
  polynomial clock and one-ulp accuracy. The temperature is positive and
  the requested rate is strictly between zero and the full-charge capacity.
  The theorem chooses the inner and outer rate margins, scale and numerical
  parameters, error exponent and a single natural-coefficient polynomial
  before the eventual depth quantifier. Its report count is fixed by the
  capacity and the target rate.
- **Coded messages.** The proof constructs the depth-specific code with
  the Gaussian rounding and normalized difference tables, the paid
  dynamic program and retained inner table, and the finite-field outer
  code. It gives a joint bound on setup, writing and reading, including
  work on arbitrary supplied raw export words in the declared cost model
  for tapes, gates, field operations and containers. The word cardinality
  and rate are explicit. The maximal message-error bound is for one
  unbounded product-Gaussian specimen, one binary write, every deterministic
  closed hold, and all admissible positive contact budgets and intensities
  in the scheduled read model. The reports are complete modular totals of
  one non-resetting weighted counter.
- **Operation.** The old hold is stochastic, stationary for the product law
  and preserves charge. For the designed O(D/log D) contact budget the
  real read time is polynomially bounded when the intensity has the stated
  inverse-polynomial lower bound. The number of additional dry-contact
  attempts has the stated exact expectation over the read horizon.
- **Ideal comparisons.** For ideal reports that are independent conditional on the held charge, the
  native successive-lift decoder and arbitrary-decision converse give the printed
  finite-depth bounds and separate logarithmic sufficient and necessary
  report inequalities for a fair whole origin. For a fair uncoded command
  observed via the exact origin, an explicit shift of a most likely noise
  charge attains the optimum over all subprobability decision rules. The
  optimum is bounded by the one-site parity peak raised to register depth.

The polynomial and error constants are for the supplied calibration and
strict rate. The selected statement assumes the finite tape names and does
not bound the cost of discovering them or the rate witnesses uniformly in
those inputs. The physical read model records the declared current reports.
Appendix B's physical exact-origin decoder and readers with arbitrary
event-time data fall outside this selected statement.
