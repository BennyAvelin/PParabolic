/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Calculus.ODE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! Absolute continuity and the actual derivative from the produced integral balance. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Wiener.LocalEnergy.Entropy.Estimate

private theorem absolutelyContinuous_congr_on_interval {Y Z : ℝ → ℝ} {a c : ℝ}
    (hZ : AbsolutelyContinuousOnInterval Z a c) (heq : EqOn Y Z (uIcc a c)) :
    AbsolutelyContinuousOnInterval Y a c := by
  rw [absolutelyContinuousOnInterval_iff] at hZ ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hZ ε hε
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have hsum : (∑ i ∈ Finset.range E.1, dist (Y (E.2 i).1) (Y (E.2 i).2)) =
      ∑ i ∈ Finset.range E.1, dist (Z (E.2 i).1) (Z (E.2 i).2) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq (hE.1 i hi).1, heq (hE.1 i hi).2]
  rw [hsum]
  exact hsmall E hE hlen

/-- Assuming the integral balance `hbal` and interval integrability `hf`, the
function `Y` is absolutely continuous and has derivative `f` almost everywhere
on `(a,c)`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.ac_and_deriv_of_integral_balance {Y f : ℝ → ℝ} {a c : ℝ}
    (hac : a ≤ c) (hf : IntervalIntegrable f volume a c)
    (hbal : ∀ r ∈ Icc a c, Y r - Y a = ∫ s in a..r, f s) :
    AbsolutelyContinuousOnInterval Y a c ∧
      (∀ᵐ r : ℝ, r ∈ Ioo a c → deriv Y r = f r) := by
  let Z : ℝ → ℝ := fun r => Y a + ∫ s in a..r, f s
  have heq : EqOn Y Z (Icc a c) := by
    intro r hr
    dsimp only [Z]
    exact (sub_eq_iff_eq_add.mp (hbal r hr)).trans (add_comm _ _)
  have hZ : AbsolutelyContinuousOnInterval Z a c :=
    ((contDiff_const : ContDiff ℝ (1 : ℕ∞) (fun _ : ℝ => Y a)).contDiffOn.absolutelyContinuousOnInterval).add
      (hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine ⟨Wiener.LocalEnergy.Entropy.Estimate.absolutelyContinuous_congr_on_interval hZ
    (by simpa only [uIcc_of_le hac] using heq), ?_⟩
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hf] with r hr hri
  have hdZ : HasDerivAt Z (f r) r :=
    (hr (by simpa only [uIcc_of_le hac] using Ioo_subset_Icc_self hri)
      a left_mem_uIcc).const_add (Y a)
  have hmem : ∀ᶠ s : ℝ in 𝓝 r, s ∈ Icc a c := Icc_mem_nhds hri.1 hri.2
  have hnear : Y =ᶠ[𝓝 r] Z := hmem.mono (fun _ hx => heq hx)
  exact (hdZ.congr_of_eventuallyEq hnear).deriv

end Wiener.LocalEnergy.Entropy.Estimate
