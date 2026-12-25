/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevClasses
public import PParabolic.Analysis.SpatialLpMollification
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Cutoff localization and translation of fields; no Sobolev zero extension. -/

public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Wiener.BoundaryTrace

/-- Smooth compact multiplication preserves finite-p membership. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.memLp_compactSmooth_mul {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {u χ : PParabolic.Space n → ℝ}
    (hu : MemLp u p.q (volume.restrict D))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    MemLp (fun x => χ x * u x) p.q (volume.restrict D) := by
  exact ((hχ.continuous.memLp_of_hasCompactSupport hc).restrict D :
    MemLp χ ∞ (volume.restrict D)).fun_mul hu

/-- The genuine weak product rule permits cutoffs crossing the boundary. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.weakGradient_compactSmooth_mul {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    {χ : PParabolic.Space n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => χ x * u.toFun x)
      (fun x i => χ x * u.grad x i + u.toFun x * fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  intro i φ hφ hc hs
  let A : PParabolic.Space n → ℝ := fun x => χ x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let B : PParabolic.Space n → ℝ := fun x => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x
  let C : PParabolic.Space n → ℝ := fun x => χ x * φ x
  have hDφ : Continuous (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDχ : Continuous (fun x => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hAc : HasCompactSupport A := (hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).mul_left
  have hAs : tsupport A ⊆ D := tsupport_mul_subset_right.trans
    ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans hs)
  have hBc : HasCompactSupport B := hc.mul_left
  have hBs : tsupport B ⊆ D := tsupport_mul_subset_right.trans hs
  have hCc : HasCompactSupport C := hc.mul_left
  have hCs : tsupport C ⊆ D := tsupport_mul_subset_right.trans hs
  have hA : Integrable (fun x => u.toFun x * A x) (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp hD p u.memLp
    (hχ.continuous.mul hDφ) hAc hAs
  have hB : Integrable (fun x => u.toFun x * B x) (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp hD p u.memLp
    (hDχ.mul hφ.continuous) hBc hBs
  have hC : Integrable (fun x => u.grad x i * C x) (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp hD p (u.gradMemLp i)
    (hχ.continuous.mul hφ.continuous) hCc hCs
  have hd (x : PParabolic.Space n) : fderiv ℝ C x (PParabolic.FunctionSpaces.Internal.basisVec i) = A x + B x := by
    rw [fderiv_fun_mul (hχ.differentiable (by norm_num)).differentiableAt
      (hφ.differentiable (by norm_num)).differentiableAt]
    simp only [A, B, add_apply, smul_apply,
      smul_eq_mul]
    ring
  have hw := u.hasWeakGradient i C (hχ.mul hφ) hCc hCs
  simp_rw [hd, mul_add] at hw
  rw [integral_add hA hB] at hw
  have hl : (fun x => (χ x * u.toFun x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      fun x => u.toFun x * A x := by funext x; dsimp [A]; ring
  have hr : (fun x => (χ x * u.grad x i +
      u.toFun x * fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)) * φ x) =
      fun x => u.grad x i * C x + u.toFun x * B x := by
    funext x; dsimp [B, C]; ring
  rw [hl, hr, integral_add hC hB]
  linarith only [hw]

/-- A literal full Sobolev cutoff witness; its support need not lie in D. -/
@[expose] def _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.compactSmooth_mul {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) :
    PParabolic.FunctionSpaces.W1pFunction D p.q where
  toFun := fun x => χ x * u.toFun x
  grad := fun x i => χ x * u.grad x i + u.toFun x * fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)
  memLp := PParabolic.FunctionSpaces.Internal.BoundaryTrace.memLp_compactSmooth_mul p u.memLp hχ hc
  gradMemLp := fun i => by
    have hd : Continuous (fun x => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hdc := hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
    exact (PParabolic.FunctionSpaces.Internal.BoundaryTrace.memLp_compactSmooth_mul p (u.gradMemLp i) hχ hc).add
      (u.memLp.fun_mul ((hd.memLp_of_hasCompactSupport hdc).restrict D :
        MemLp (fun x => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∞ (volume.restrict D)))
  hasWeakGradient := PParabolic.FunctionSpaces.Internal.BoundaryTrace.weakGradient_compactSmooth_mul p hD u hχ

/-- Zero-extended values and physical gradients are Lp FIELDS whose translations converge.
No weak gradient identity across the boundary is asserted. -/
private theorem tendsto_zeroExtended_fields_translate {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : PParabolic.FunctionSpaces.W1pFunction D p.q) :
    Tendsto (fun s : PParabolic.Space n => eLpNorm
      (fun x => D.indicator u.toFun (x - s) - u.toFun x) p.q (volume.restrict D))
      (𝓝 0) (𝓝 0) ∧
    Tendsto (fun s : PParabolic.Space n => eLpNorm
      (fun x => D.indicator (fun y => PParabolic.HilbertVec.ofVec (u.grad y)) (x - s) -
        PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D)) (𝓝 0) (𝓝 0) := by
  have hF : MemLp (D.indicator u.toFun) p.q volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2 u.memLp
  have hg : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp u.gradMemLp
  have hG : MemLp (D.indicator (fun x => PParabolic.HilbertVec.ofVec (u.grad x))) p.q volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2 hg
  have hrestrict {X : Type} [NormedAddCommGroup X] {f : PParabolic.Space n → X}
      (hf : MemLp f p.q volume) :
      Tendsto (fun s : PParabolic.Space n => eLpNorm (fun x => f (x - s) - f x)
        p.q (volume.restrict D)) (𝓝 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_translate_sub p hf)
    · exact Eventually.of_forall (fun _ => bot_le)
    · exact Eventually.of_forall (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  constructor
  · apply (hrestrict hF).congr
    intro s
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    rw [indicator_of_mem hx]
  · apply (hrestrict hG).congr
    intro s
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    rw [indicator_of_mem hx]

end Wiener.BoundaryTrace
end
