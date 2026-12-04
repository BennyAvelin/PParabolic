/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.BanachLpMollification
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Recovering the AE sign of a distribution from genuine nonnegative compact
smooth tests. A common AE set is produced by strong mollification convergence;
no continuous representative of the original scalar function is assumed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped ENNReal Topology ContDiff Convolution
namespace Wiener.LocalEnergy.Weak.Testing
open Evolution

/-- Nonpositivity against every actual nonnegative compact smooth test implies
AE nonpositivity on the open interval. The approximation is proved internally. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_nonpos_of_integral_nonneg_smooth (p : PParabolic.Exponent)
    {f : ℝ → ℝ} (hf : MemLp f p.q volume) {a b : ℝ}
    (hweak : ∀ (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a b → (∀ t, 0 ≤ θ t) → (∫ t, f t * θ t) ≤ 0) :
    ∀ᵐ t ∂volume, t ∈ Ioo a b → f t ≤ 0 := by
  let ε : ℕ → {r : ℝ // 0 < r} := fun k => ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hε : Tendsto (fun k => (ε k).val) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let fs : ℕ → ℝ → ℝ := fun k => PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (ε k) f
  have hm (k : ℕ) : MemLp (fs k) p.q volume :=
    PParabolic.Analysis.Internal.memLp_convolution p hf (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel _).continuous
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel _) (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg _) (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel _)
  have hconv : Tendsto (fun k => eLpNorm (fun t => fs k t - f t) p.q volume)
      atTop (𝓝 0) := by
    apply PParabolic.Analysis.Internal.tendsto_eLpNorm_convolution_sub p hf
      (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε k)).continuous)
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε k))
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε k)) (fun k => PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel (ε k)) hε
    intro k s hs
    have hs' : s ∈ Ioo (-(ε k).val) (ε k).val :=
      (congrArg (fun S : Set ℝ => s ∈ S) (PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel (ε k))).mp hs
    exact (abs_lt.mpr hs').le
  obtain ⟨σ, hσ, hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.mpr p.pos).ne' (fun k => (hm k).1) hf.1 hconv).exists_seq_tendsto_ae
  have hsign (t : ℝ) (ht : t ∈ Ioo a b) : ∀ᶠ k in atTop, fs k t ≤ 0 := by
    have hδ : 0 < min (t-a) (b-t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    filter_upwards [hε.eventually (gt_mem_nhds hδ)] with k hk
    let θ : ℝ → ℝ := fun r => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-r)
    have hθ : ContDiff ℝ ∞ θ :=
      (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel (ε k)).comp (contDiff_const.sub contDiff_id)
    have hcθ : HasCompactSupport θ :=
      (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel (ε k)).comp_homeomorph (Homeomorph.subLeft t)
    have hsκ : tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k)) ⊆ Icc (-(ε k).val) (ε k).val := by
      apply closure_minimal
      · rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel]
        exact Ioo_subset_Icc_self
      · exact isClosed_Icc
    have hsθ : tsupport θ ⊆ Ioo a b := by
      have heq : θ = PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) ∘ Homeomorph.subLeft t := rfl
      rw [heq, tsupport_comp_eq_preimage]
      intro r hr
      have hr' := hsκ hr
      change -(ε k).val ≤ t-r ∧ t-r ≤ (ε k).val at hr'
      have hk₁ := hk.trans_le (min_le_left (t-a) (b-t))
      have hk₂ := hk.trans_le (min_le_right (t-a) (b-t))
      constructor <;> linarith only [hr'.1, hr'.2, hk₁, hk₂]
    have hw := hweak θ hθ hcθ hsθ (fun r => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg (ε k) (t-r))
    have heq : fs k t = ∫ r, f r * θ r := by
      change (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) ⋆[lsmul ℝ ℝ, volume] f) t = _
      rw [convolution_eq_swap]
      apply integral_congr_ae
      filter_upwards with r
      change PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-r) * f r = f r * PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (t-r)
      exact mul_comm _ _
    rw [heq]
    exact hw
  filter_upwards [hlim] with t ht htI
  exact le_of_tendsto ht (hσ.tendsto_atTop.eventually (hsign t htI))

end Wiener.LocalEnergy.Weak.Testing
