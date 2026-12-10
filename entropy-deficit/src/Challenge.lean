/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace C200.RegistrySurface
open Finset Filter
open scoped ENNReal Topology
noncomputable section

def F : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => F (n+1) - 4 * F n

abbrev G (d : ℕ) := ZMod (2^d)

def raw : (d : ℕ) → (Fin d → ℤ) → ℤ
  | 0, _ => 0
  | d+1, x => 2*raw d (fun i => x i.castSucc) + F (d+1)* x (Fin.last d)

def Q {d : ℕ} (x : Fin d → ℤ) : G d := (raw d x : ℤ)

def bitTerm (x : ℝ) : ℝ := Real.negMulLog x / Real.log 2

def Hfin {A : Type*} [Fintype A] (p : A → ℝ) : ℝ := ∑ a,bitTerm (p a)

def binaryFiber (x y : ℝ) := bitTerm x + bitTerm y - bitTerm (x+y)

/-- The finite-dimensional product mass of the full, untruncated integer site law. -/
def rawIntegerMass (w : ℤ → ℝ≥0∞) {d : ℕ} (x : Fin d → ℤ) : ℝ≥0∞ := ∏ i,w (x i)

/-- Countable pushforward, including every integer preimage of an address. -/
def epush {A B : Type*} (w : A → ℝ≥0∞) (f : A → B) (b : B) : ℝ≥0∞ := by
  classical
  exact ∑' a, if f a=b then w a else 0

/-- The *actual* native charge law of d iid integer rotors under the printed address Q. -/
def integerCharge (w : ℤ → ℝ≥0∞) (d : ℕ) : G d → ℝ≥0∞ :=
  epush (rawIntegerMass w) (Q (d:=d))

/-- Exact native probability as a real mass, with all integer preimages included. -/
def chargeMass (w : ℤ → ℝ≥0∞) (d : ℕ) (g : G d) : ℝ := (integerCharge w d g).toReal

/-- Conditional entropy of the lift after the full charge is seen, expressed on the
original native group using its half-period involution. -/
def halfEquivocation (d : ℕ) (p : G (d+1) → ℝ) :=
  (∑ x,binaryFiber (p x) (p (x+((2:ℤ)^d : ℤ))))/2

/-- Spatial capacity in bits per site: the infimum of the true native information
increments. The native entropy-limit identity is C200.Physical.integer_spatial_limit. -/
def integerCapacity (w : ℤ → ℝ≥0∞) : ℝ :=
  ⨅ d : ℕ, 1-halfEquivocation d (chargeMass w (d+1))

/-- The actual unnormalized Boltzmann site weight with arbitrary real offset and temperature. -/
def boltzmann (u T : ℝ) (n : ℤ) := Real.exp (-((n:ℝ)-u)^2/(2*T))

/-- Thermal single-site PMF on all of ℤ, not the earlier finite biased-bit example. -/
def thermalSite (u T : ℝ) (n : ℤ) : ℝ≥0∞ := ENNReal.ofReal (boltzmann u T n / ∑' m,boltzmann u T m)

/-- The unique real unit-circle phase at which a pair of equal leading sites cancels,
modulo the genuine integer period. -/
def HalfGate (u : ℝ) : Prop := ∃ j : ℤ,u=(j:ℝ)+1/2

/-- Off-half, the native Gaussian rotor has positive information capacity and
its untruncated integer-charge entropy has a uniform linear deficit eventually. -/
theorem native_off_half_capacity_and_deficit :
    ∀ (u T : ℝ), 0 < T → ¬ HalfGate u →
      0 < integerCapacity (thermalSite u T) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℕ, ∀ d : ℕ, K ≤ d →
        Hfin (chargeMass (thermalSite u T) d) ≤ (d : ℝ)*(1-ε) := by
  sorry

end
end C200.RegistrySurface
