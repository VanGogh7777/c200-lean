/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module

public import U3.Information

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d : ℕ}
def siteRate (p : G d → ℝ) (k : ℕ) := payloadI p k/d
def ceilRate (p : G d → ℝ) := 1-Hfin p/d
def posteriorRate (p : G d → ℝ) (k : ℕ) := originGiven p k/d

/-- All terms refer to a single Haar origin and fresh independent emissions; k may be zero. -/
theorem finite_deficit (p : G d → ℝ) (hn : ∑ z,p z=1) (hd : 0<d) (k : ℕ) :
    ceilRate p-siteRate p k=finiteCMI (Y:=Fin k → G d) (freshLatent p)/d ∧
    ceilRate p-siteRate p k=posteriorRate p k-posteriorRate p (k+1) := by
  have hd' : (d:ℝ)≠0 := by positivity
  unfold ceilRate siteRate posteriorRate
  rw [latent_fresh_entropy p hn,payload_entropy_identity p hn]
  unfold originGiven
  rw [entropy_latent_reports p hn,entropy_latent_reports p hn]
  push_cast; constructor <;> field_simp <;> ring

theorem finite_consecutive (p : G d → ℝ) (hn : ∑ z,p z=1) (k : ℕ) :
    siteRate p (k+1)-siteRate p k=finiteCMI (Y:=Fin k → G d) (freshPair p)/d := by
  unfold siteRate; rw [payload_entropy_identity p hn,payload_entropy_identity p hn,fresh_pair_entropy p hn]
  ring

theorem finite_area_remainder (p : G d → ℝ) (hn : ∑ z,p z=1) (hd : 0<d) (m : ℕ) :
    (∑ k ∈ range m,(ceilRate p-siteRate p k))+posteriorRate p m=1 := by
  induction m with
  | zero =>
    simp [posteriorRate,originGiven,entropy_latent_reports p hn,no_reports_entropy,(ne_of_gt hd)]
  | succ m ih =>
    rw [sum_range_succ,(finite_deficit p hn hd m).2]; linarith

end
end U3
