/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module

public import U3.Origin
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
namespace U3
open Finset
noncomputable section
def bitTerm (x : ℝ) : ℝ := Real.negMulLog x / Real.log 2
def Hfin {A : Type*} [Fintype A] (p : A → ℝ) : ℝ := ∑ a,bitTerm (p a)

theorem bitTerm_mul (x y : ℝ) : bitTerm (x*y)=y*bitTerm x+x*bitTerm y := by
  simp only [bitTerm,Real.negMulLog_mul]; ring

theorem entropy_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (p : B → ℝ) :
    Hfin (fun a => p (e a))=Hfin p := Equiv.sum_comp e (fun b => bitTerm (p b))

theorem entropy_scale {A : Type*} [Fintype A] (a : ℝ) (p : A → ℝ) (hn : ∑ x,p x=1) :
    Hfin (fun x => a*p x)=bitTerm a+a*Hfin p := by
  simp only [Hfin,bitTerm_mul,sum_add_distrib,← sum_mul,← mul_sum,hn,one_mul]

theorem entropy_kernel {A B : Type*} [Fintype A] [Fintype B] (m : A → ℝ) (k : A → B → ℝ)
    (hn : ∀ a, ∑ b,k a b=1) :
    Hfin (fun ab : A × B => m ab.1 * k ab.1 ab.2)=Hfin m+∑ a,m a*Hfin (k a) := by
  unfold Hfin
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ a, (∑ b, bitTerm (m a*k a b))=bitTerm (m a)+m a*Hfin (k a) from
    fun a => entropy_scale _ _ (hn a)]
  rw [sum_add_distrib]; rfl

def haarMass (d : ℕ) : ℝ := ((2:ℝ)^d)⁻¹

theorem haar_normalized (d : ℕ) : (∑ _ : G d, haarMass d)=1 := by
  simp [haarMass,G,ZMod.card]

theorem haar_bits (d : ℕ) : Hfin (fun _ : G d => haarMass d)=(d:ℝ) := by
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simp [Hfin,bitTerm,Real.negMulLog,haarMass,G,ZMod.card,Real.log_pow]
  field_simp

/-- Split off the first report without summing over a list representation or a chosen encoding. -/
theorem sum_report_cons {k : ℕ} {A : Type*} [Fintype A] (f : (Fin (k+1) → A) → ℝ) :
    (∑ y,f y)=∑ a, ∑ t : Fin k → A, f (Fin.cons a t) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => A)) f,Fintype.sum_prod_type]
  rfl

end
end U3
