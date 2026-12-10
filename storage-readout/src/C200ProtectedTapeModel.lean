/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate

/-! # Compact, explicit binary tape input contract for the C200 v1 protected interface -/

@[expose] public section
namespace C200.Protected.Tape

/-- One move of the binary work-tape head. -/
inductive Direction | left | right | stay

/-- Halt, or update one cell, move once, and emit at most one binary symbol. -/
inductive Instruction (n : ℕ)
  | halt
  | write (next : Fin (n+1)) (cell : Option Bool) (mv : Direction)
      (emit : Option Bool) (neg : Bool)

/-- Finite transition table, indexed only by the current control and cell. -/
structure Program where
  statesMinusOne : ℕ
  next : Fin (statesMinusOne+1) → Option Bool → Instruction statesMinusOne

/-- A two-way tape at its head, the finite control, and the little-endian output. -/
structure Snapshot (n : ℕ) where
  control : Fin (n+1)
  before : List (Option Bool)
  cell : Option Bool
  after : List (Option Bool)
  bits : List Bool
  negative : Bool
  stopped : Bool

/-- A false marker followed by exactly b unary precision cells. -/
def initial (n b : ℕ) : Snapshot n :=
  ⟨⟨0, Nat.zero_lt_succ n⟩, [], some false, List.replicate b (some true), [], false, false⟩

/-- A unit tape operation has no access to an arbitrary-width arithmetic oracle. -/
def advance (P : Program) (s : Snapshot P.statesMinusOne) : Snapshot P.statesMinusOne :=
  if s.stopped then s else
  match P.next s.control s.cell with
  | .halt => {s with stopped := true}
  | .write q cell mv emit neg =>
    let base := {s with control := q, cell := cell, bits := emit.elim s.bits (fun bit => bit :: s.bits), negative := neg}
    match mv with
    | .stay => base
    | .left => {base with before := base.before.tail, cell := base.before.head?.join, after := cell :: base.after}
    | .right => {base with before := cell :: base.before, cell := base.after.head?.join, after := base.after.tail}

/-- Start with precision b, pay t tape steps, and inspect the resulting tapes. -/
def execute (P : Program) (b t : ℕ) : Snapshot P.statesMinusOne :=
  (advance P)^[t] (initial P.statesMinusOne b)

/-- Little-endian mathematical readback. This is a specification, not a unit
    machine instruction. -/
def unsigned : List Bool → ℕ := List.rec 0 (fun a _ total => a.toNat + 2 * total)

/-- Interpret the sign bit of a physically emitted word. -/
def signed (s : Snapshot n) : ℤ :=
  if s.negative then -(unsigned s.bits : ℤ) else unsigned s.bits

/-- The input premise: literally an executable finite transition table and a
    fixed polynomial clock; it halts and returns one-ulp fixed-point names. -/
structure Name (x : ℝ) where
  program : Program
  coefficient : ℕ
  exponent : ℕ
  halts : ∀ b, (execute program b (coefficient*(b+1)^exponent)).stopped = true
  accuracy : ∀ b,
    |((signed (execute program b (coefficient*(b+1)^exponent)) : ℤ) : ℝ) - 2^b*x| ≤ 1

/-- The charged finite-step count, formulaically evaluated at unary precision. -/
def gas (P : Name x) (b : ℕ) : ℕ := P.coefficient*(b+1)^P.exponent

/-- Readout before constructing either rational guard. -/
def emission (P : Name x) (b : ℕ) : Snapshot P.program.statesMinusOne :=
  execute P.program b (gas P b)

/-- Exact rational guard on the same scalar output at p+2 queried bits. -/
def endpoint (P : Name x) (p : ℕ) (upper : Bool) : ℚ :=
  let z := signed (emission P (p+2))
  ((if upper then 2*z+3 else 2*z-3 : ℤ) : ℚ) / (2^(p+3):ℕ)

/-- Count unary input cells, actual finite-table steps, and routing for both
    guarded arithmetic calls, before charging the latter's own gates. -/
def endpointInputFee (P : Name x) (p : ℕ) : ℕ :=
  let b := p+2
  let g := gas P b
  (b+1)+g+2*(g+1)

end C200.Protected.Tape
end
