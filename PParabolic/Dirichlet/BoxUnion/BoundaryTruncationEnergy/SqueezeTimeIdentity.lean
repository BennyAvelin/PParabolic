/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Wiener.Resolutivity.Dirichlet

/-- The filter of all positive steps below a fixed positive margin is nontrivial. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_positive_step_filter_neBot {ρ : ℝ} (hρ : 0 < ρ) :
    (Filter.comap (fun h : {h : ℝ // 0 < h ∧ h < ρ} => h.val)
      (nhdsWithin 0 (Ioi 0))).NeBot := by
  apply Filter.comap_neBot_iff.mpr
  intro t ht
  have hne : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp)
  let _ : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := hne
  have hlt : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), h < ρ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (show ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), h < ρ from isOpen_Iio.mem_nhds hρ)
  have hall : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), h ∈ t ∧ 0 < h ∧ h < ρ := by
    filter_upwards [ht,self_mem_nhdsWithin,hlt] with h ha hb hc
    exact ⟨ha,hb,hc⟩
  obtain ⟨h,hm,hpos,hlt⟩ := hall.exists
  exact ⟨⟨h,hpos,hlt⟩,hm⟩

/-- The integrated sandwich and the independently established middle
quotient limit identify the dual pairing with the weighted time term. -/
private theorem dd36_sandwich_weighted_time_identity {ρ : ℝ} (hρ : 0 < ρ)
    (L M U : {h : ℝ // 0 < h ∧ h < ρ} → ℝ) (pair timeTerm : ℝ)
    (hleft : Tendsto L (Filter.comap (fun h => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 pair))
    (hright : Tendsto U (Filter.comap (fun h => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 pair))
    (hmiddle : Tendsto M (Filter.comap (fun h => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 timeTerm))
    (hsandwich : ∀ h, L h ≤ M h ∧ M h ≤ U h) :
    Tendsto M (Filter.comap (fun h => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 pair) ∧
      pair = timeTerm := by
  have hs := tendsto_of_tendsto_of_tendsto_of_le_of_le hleft hright
    (fun h => (hsandwich h).1) (fun h => (hsandwich h).2)
  let _ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_positive_step_filter_neBot hρ
  exact ⟨hs,tendsto_nhds_unique hs hmiddle⟩

end Wiener.Resolutivity.Dirichlet
end
