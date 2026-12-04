/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The derivative of the smooth entropy is the difference of the two
smooth threshold functions. -/
private theorem dd36_entropy_approx_derivative_formula (ε δ s : ℝ) :
    deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) s =
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ s - PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε δ s) / ε := by
  have h0 := ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 δ).differentiable (by norm_num) s).hasDerivAt
  have h1 := ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff ε δ).differentiable (by norm_num) s).hasDerivAt
  have hs := (h0.sub h1).div_const ε
  change deriv (fun x => (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ x - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox ε δ x) / ε) s = _
  simpa only [Pi.sub_apply, PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox] using hs.deriv

/-- Pointwise derivative convergence for every positive parameter sequence;
at the upper level the strict source mask is recovered when the gradient vanishes. -/
private theorem dd36_entropy_derivative_sequence {ε : ℝ} (hε : 0 < ε)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) (hd : Tendsto δ atTop (𝓝 0))
    (s : ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (G : X)
    (hz : s = ε → G = 0) :
    Tendsto (fun j => deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε (δ j)) s • G) atTop
      (𝓝 ((if 0 < s ∧ s < ε then 1 / ε else 0) • G)) := by
  have h0 := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_gStep (c := 0) hδ hd s
  have h1 := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_gStep (c := ε) hδ hd s
  have hd' : Tendsto (fun j => deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε (δ j)) s) atTop
      (𝓝 (((if (0 : ℝ) < s then 1 else 0) - (if ε < s then 1 else 0)) / ε)) := by
    simpa only [dd36_entropy_approx_derivative_formula] using (h0.sub h1).div_const ε
  by_cases he : s = ε
  · have hG := hz he
    simp [hG]
  · have heq : (((if (0 : ℝ) < s then 1 else 0) - (if ε < s then 1 else 0)) / ε) =
      (if 0 < s ∧ s < ε then 1 / ε else 0) := by
      rcases lt_or_gt_of_ne he with hlt | hgt <;> split_ifs <;> simp_all <;> linarith
    rw [← heq]
    exact hd'.smul tendsto_const_nhds
/-- The same derivative convergence holds over the entire positive-parameter filter. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_derivative_positive_limit {ε : ℝ} (hε : 0 < ε)
    (s : ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (G : X)
    (hz : s = ε → G = 0) :
    Tendsto (fun δ : ℝ => deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) s • G)
      (nhdsWithin 0 (Ioi 0)) (𝓝 ((if 0 < s ∧ s < ε then 1 / ε else 0) • G)) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro d hd
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hd.eventually self_mem_nhdsWithin)
  have hpos : ∀ j, 0 < d (j+N) := fun j => hN (j+N) (Nat.le_add_left N j)
  have hzero : Tendsto (fun j => d (j+N)) atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat N).2 (hd.mono_right nhdsWithin_le_nhds)
  exact (Filter.tendsto_add_atTop_iff_nat N).1 (Wiener.Resolutivity.Dirichlet.dd36_entropy_derivative_sequence hε _ hpos hzero s G hz)

end Wiener.Resolutivity.Dirichlet
end
