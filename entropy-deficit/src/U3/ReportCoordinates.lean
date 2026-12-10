/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module

public import U3.ErasureOutage

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d k : ℕ}
abbrev Side (d k : ℕ) := Fin k → G d

/-- Differences relative to the first export, then its absolute value. -/
def packReports (s : Side d k) (a : G d) : Fin (k+1) → G d :=
  Fin.cons a (fun i => a+s i)

def reportCoordinates (d k : ℕ) : Side d k × G d ≃ (Fin (k+1) → G d) where
  toFun v := packReports v.1 v.2
  invFun y := (fun i => y i.succ-y 0, y 0)
  left_inv := by intro ⟨s,a⟩; simp [packReports]
  right_inv := by
    intro y; funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [packReports]
    · simp [packReports]

theorem report_test_coords (f : (Fin (k+1) → G d) → ℝ) :
    (∑ y,f y)=∑ s : Side d k,∑ a,f (packReports s a) := by
  rw [← (reportCoordinates d k).sum_comp f,Fintype.sum_prod_type]; rfl

def jointNoise (p : G d → ℝ) (s : Side d k) (a : G d) :=
  givenWrite p 0 (packReports s a)
def sideNoise (p : G d → ℝ) (s : Side d k) := ∑ a,jointNoise p s a

/-- One and the same write contributes to every export, including its differences. -/
theorem translated_conditional_kernel (p : G d → ℝ) (g a : G d) (s : Side d k) :
    givenWrite p g (packReports s a)=jointNoise p s (a-g) := by
  unfold jointNoise givenWrite
  apply sum_congr rfl; intro z _
  congr 1
  unfold like
  apply prod_congr rfl; intro i _
  congr 1
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [packReports] <;> abel

theorem givenWrite_sum (p : G d → ℝ) (hn : ∑ z,p z=1) (g : G d) (j : ℕ) :
    (∑ y : Fin j → G d,givenWrite p g y)=1 := by
  unfold givenWrite; rw [sum_comm]; simp only [← mul_sum,like_normalized p hn,mul_one,hn]

theorem jointNoise_nonneg (p : G d → ℝ) (hp : ∀ z,0≤p z) (s : Side d k) (a : G d) :
    0≤jointNoise p s a :=
  sum_nonneg fun z _ => mul_nonneg (hp z) (prod_nonneg fun _ _ => hp _)

theorem sideNoise_normalized (p : G d → ℝ) (hn : ∑ z,p z=1) (k : ℕ) :
    (∑ s : Side d k,sideNoise p s)=1 := by
  rw [← givenWrite_sum p hn 0 (k+1),report_test_coords]; rfl

theorem sum_sub_right (g : G d) (f : G d → ℝ) : (∑ a,f (a-g))=∑ a,f a := by
  simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-g)) f

def outputMix (p prior : G d → ℝ) (s : Side d k) (a : G d) :=
  ∑ g,prior g*jointNoise p s (a-g)

theorem outputMix_side (p prior : G d → ℝ) (hπ : ∑ g,prior g=1) (s : Side d k) :
    (∑ a,outputMix p prior s a)=sideNoise p s := by
  unfold outputMix sideNoise; rw [sum_comm]
  simp only [← mul_sum,sum_sub_right,← sum_mul,hπ,one_mul]

theorem outputMix_haar (p : G d → ℝ) (s : Side d k) (a : G d) :
    outputMix p (fun _ => haarMass d) s a=haarMass d*sideNoise p s := by
  simp only [outputMix,← mul_sum,shift_sum,sideNoise]
end
end U3
