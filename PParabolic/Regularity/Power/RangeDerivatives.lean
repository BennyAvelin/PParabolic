/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.RangeTruncation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import PParabolic.Analysis.ConjugateExponent
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Derivative convergence in the actual norm under smooth range exhaustion. -/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Wiener.LocalEnergy.Power

open SobolevTruncation

/-- All actual first derivatives vanish at a zero of a locally nonnegative
cutoff. This supplies the zero-state branch in derivative convergence. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.fderiv_eq_zero_of_nonneg_eq_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {phi : X → ℝ} {y : X}
    (hphi : ∀ᶠ z in 𝓝 y, 0 ≤ phi z) (hy : phi y = 0) : fderiv ℝ phi y = 0 := by
  have hmin : IsLocalMin phi y := by
    filter_upwards [hphi] with z hz
    simpa only [hy] using hz
  exact hmin.fderiv_eq_zero

/-- Every physical derivative is contracted by the range truncation. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.norm_gStep_smul_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (delta s : ℝ) (z : X) : ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 delta s • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 delta s)]
  exact mul_le_of_le_one_left (norm_nonneg _) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one 0 delta s)

/-- The actual derivative factors converge also at cutoff zeros; this uses the
vanishing of the original derivative there, rather than the false limit 1 for
the scalar smooth step at zero. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_gStep_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {delta : ℕ → ℝ} (hdpos : ∀ k, 0 < delta k) (hd : Tendsto delta atTop (𝓝 0))
    {s : ℝ} {z : X} (hs : 0 ≤ s) (hzero : s = 0 → z = 0) :
    Tendsto (fun k => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (delta k) s • z) atTop (𝓝 z) := by
  rcases eq_or_lt_of_le hs with hs | hs
  · have hz := hzero hs.symm
    subst z
    simpa only [smul_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : X)) atTop (𝓝 0))
  · simpa only [if_pos hs, one_smul] using
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_gStep (c := 0) hdpos hd s).smul_const z

/-- Finite-Lp convergence for physical cutoff derivatives on any measure.
Nonnegative cutoff and genuine vanishing at zero are the only range data. -/
private theorem tendsto_eLpNorm_range_derivative {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} (p : PParabolic.Exponent)
    {phi : α → ℝ} {z : α → X} {delta : ℕ → ℝ}
    (hphi : AEStronglyMeasurable phi μ) (hz : MemLp z p.q μ)
    (hdpos : ∀ k, 0 < delta k) (hd : Tendsto delta atTop (𝓝 0))
    (hphi0 : ∀ᵐ y ∂μ, 0 ≤ phi y) (hzero : ∀ᵐ y ∂μ, phi y = 0 → z y = 0) :
    Tendsto (fun k => eLpNorm (fun y => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (delta k) (phi y) • z y - z y)
      p.q μ) atTop (𝓝 0) := by
  apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated p.q_ne_zero p.q_lt_top.ne
    (fun k => ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous 0 (delta k)).comp_aestronglyMeasurable hphi).smul
      hz.aestronglyMeasurable) hz hz
  · intro k
    exact ae_of_all μ (fun y => PParabolic.Regularity.Internal.LocalEnergy.Power.norm_gStep_smul_le (delta k) (phi y) (z y))
  · filter_upwards [hphi0, hzero] with y hy hz0
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_gStep_smul hdpos hd hy hz0

/-- The time derivatives converge in L1 under exactly the finite-RHS
integrability produced earlier. -/
private theorem tendsto_integral_abs_range_time_derivative {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {phi dt : α → ℝ} {delta : ℕ → ℝ}
    (hphi : AEStronglyMeasurable phi μ) (hdt : Integrable dt μ)
    (hdpos : ∀ k, 0 < delta k) (hd : Tendsto delta atTop (𝓝 0))
    (hphi0 : ∀ᵐ y ∂μ, 0 ≤ phi y) (hzero : ∀ᵐ y ∂μ, phi y = 0 → dt y = 0) :
    Tendsto (fun k => ∫ y, |PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (delta k) (phi y) * dt y - dt y| ∂μ)
      atTop (𝓝 0) := by
  have hconv : ∀ᵐ y ∂μ,
      Tendsto (fun k => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (delta k) (phi y) * dt y - dt y) atTop (𝓝 0) := by
    filter_upwards [hphi0, hzero] with y hy hz
    simpa only [smul_eq_mul, sub_self] using (PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_gStep_smul hdpos hd hy hz).sub_const (dt y)
  have hdom := tendsto_integral_of_dominated_convergence (fun y => 2 * |dt y|)
    (fun k => ((((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous 0 (delta k)).comp_aestronglyMeasurable hphi).mul
      hdt.aestronglyMeasurable).sub hdt.aestronglyMeasurable).norm)
    (hdt.norm.const_mul 2) (fun k => ?_) (f := fun _ : α => (0 : ℝ)) ?_
  · simpa only [Real.norm_eq_abs, integral_zero, Pi.mul_apply, Pi.sub_apply] using hdom
  · filter_upwards [] with y
    simp only [Real.norm_eq_abs, abs_abs, Pi.mul_apply, Pi.sub_apply]
    calc
      _ ≤ |PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 (delta k) (phi y) * dt y| + |dt y| := abs_sub _ _
      _ ≤ |dt y| + |dt y| := add_le_add
        (by simpa only [smul_eq_mul, Real.norm_eq_abs] using
          PParabolic.Regularity.Internal.LocalEnergy.Power.norm_gStep_smul_le (delta k) (phi y) (dt y)) le_rfl
      _ = _ := (two_mul _).symm
  · filter_upwards [hconv] with y hy
    simpa only [Real.norm_eq_abs, abs_zero, Pi.mul_apply, Pi.sub_apply] using hy.norm

end Wiener.LocalEnergy.Power
