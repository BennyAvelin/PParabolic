/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set Wiener Evolution
open scoped ENNReal Topology

/-- Assuming `hF` gives convergence in the dual Lp space and `hG` gives an Lq
test field, the flux-test pairing converges for the given parameter filter. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_flux_test_pair_tendsto {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) {l : Filter ι}
    (F : ι → Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (F0 : Lp (PParabolic.HilbertVec n) p.dual.q μ) (hF : Tendsto F l (𝓝 F0))
    (G : α → PParabolic.HilbertVec n) (hG : MemLp G p.q μ) :
    Tendsto (fun i => ∫ y, inner ℝ (F i y) (G y) ∂μ) l
      (𝓝 (∫ y, inner ℝ (F0 y) (G y) ∂μ)) := by
  let g := hG.toLp G
  let L : Lp (PParabolic.HilbertVec n) p.dual.q μ →L[ℝ] ℝ := (PParabolic.Analysis.Internal.fluxLpPairing p).flip g
  have he (f : Lp (PParabolic.HilbertVec n) p.dual.q μ) :
      L f = ∫ y, inner ℝ (f y) (G y) ∂μ := by
    change PParabolic.Analysis.Internal.fluxLpPairing p f g = _
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with y hy
    rw [hy]
  have h := (L.continuous.tendsto F0).comp hF
  simpa only [Function.comp_def,he] using h

/-- The pointwise pairing of two continuous energy paths is integrable in time. -/
private theorem c29_hpath_pair_integrable {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (V U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) :
    Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T => inner ℝ (V.interior τ) (U.interior τ))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T) := by
  have hm : MemLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T => inner ℝ (V.interior τ) (U.interior τ))
      1 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T) := by
    apply MemLp.of_bound (V.continuous_interior.inner U.continuous_interior).aestronglyMeasurable
      (‖V‖ * ‖U‖)
    filter_upwards [] with τ
    exact (norm_inner_le_norm _ _).trans (mul_le_mul
      (V.norm_coe_le_norm (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) (U.norm_coe_le_norm (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ))
      (norm_nonneg _) (norm_nonneg _))
  exact hm.integrable le_rfl

/-- The time pairing with `V` satisfies the stated norm bound in terms of the
difference of the two paths. -/
private theorem c29_hpath_pair_sub_bound {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (V U1 U2 : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) :
    ‖(∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, inner ℝ (V.interior τ) (U1.interior τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T) -
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, inner ℝ (V.interior τ) (U2.interior τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T)‖ ≤
      (‖V‖ * ‖U1 - U2‖) * ((PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T) univ).toReal := by
  have he := integral_sub (c29_hpath_pair_integrable g V U1)
    (c29_hpath_pair_integrable g V U2)
  have hc : (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, inner ℝ (V.interior τ) ((U1-U2).interior τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T) =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T,
        inner ℝ (V.interior τ) (U1.interior τ) - inner ℝ (V.interior τ) (U2.interior τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T := by
    apply integral_congr_ae
    filter_upwards [] with τ
    exact inner_sub_right _ _ _
  rw [he.symm,hc.symm]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [] with τ
  exact (norm_inner_le_norm _ _).trans (mul_le_mul
    (V.norm_coe_le_norm (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) ((U1-U2).norm_coe_le_norm (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ))
    (norm_nonneg _) (norm_nonneg _))

/-- Assuming `hU` gives convergence of the paths, their pairing with the fixed
path `V` converges for the given filter. -/
private theorem c29_hpath_pair_tendsto {n : ℕ} {ι : Type*} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    {l : Filter ι} (V : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T)
    (U : ι → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) (U0 : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T)
    (hU : Tendsto U l (𝓝 U0)) :
    Tendsto (fun i => ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, inner ℝ (V.interior τ) ((U i).interior τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T) l
      (𝓝 (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, inner ℝ (V.interior τ) (U0.interior τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp hU
  have hb : Tendsto (fun i => (‖V‖ * ‖U i - U0‖) * ((PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T) univ).toReal)
      l (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (tendsto_const_nhds.mul hn).mul_const (((PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T) univ).toReal)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => c29_hpath_pair_sub_bound g V (U i) U0) hb

/-- Assuming `hU` gives convergence of the paths, pairing with the derivative
of `Q` converges for the given filter. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_time_derivative_pair_tendsto {n : ℕ} {ι : Type*} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    {l : Filter ι} (Q : ℝ → PParabolic.FunctionSpaces.ValueLp g.D) (hQ : ContDiff ℝ 1 Q)
    (U : ι → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) (U0 : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T)
    (hU : Tendsto U l (𝓝 U0)) :
    Tendsto (fun i => ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, inner ℝ (deriv Q τ.val) ((U i).interior τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T) l
      (𝓝 (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 g.T, inner ℝ (deriv Q τ.val) (U0.interior τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 g.T)) := by
  let V : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T :=
    ⟨fun t => deriv Q t.val,
      (hQ.continuous_deriv (by norm_num)).comp continuous_subtype_val⟩
  exact Wiener.Resolutivity.Obstacle.c29_hpath_pair_tendsto g V U U0 hU

end Wiener.Resolutivity.Obstacle
end
