/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EntropyEnergy
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceGradientLp
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Equation.Operator.Euler.FluxPairing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The actual source entropy expansion has integrable terms and nonnegative residual. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_integrable_and_nonnegative {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsolution : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) uraw)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) uraw G)
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (M : ℝ) (hM : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D a b), |uraw z| ≤ M)
    (k : ℝ) (Q : Set (PParabolic.Space n × ℝ)) (φ : PParabolic.Analysis.smoothTestSubmodule Q)
    (hφ : ∀ z, 0 ≤ φ.val z) (ε : ℝ) (hε : 0 < ε) :
    let E := PParabolic.spaceTimeCylinder D a b
    Integrable (fun y => -(∫ r in (0 : ℝ)..(uraw y-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw y-k) * inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) (volume.restrict E) ∧
    Integrable (fun y => φ.val y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) (volume.restrict E) ∧
    0 ≤ (∫ y in E, φ.val y * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw y-k) * ‖G y‖ ^ p.val) := by
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict (PParabolic.spaceTimeCylinder D a b)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure (volume.restrict (D ×ˢ Ioo a b))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    infer_instance
  have hvmeas : AEStronglyMeasurable (fun z => uraw z-k) μ :=
    hsolution.1.1.sub aestronglyMeasurable_const
  have hvbound : ∀ᵐ z ∂μ, ‖uraw z-k‖ ≤ |M|+|k| := by
    filter_upwards [hM] with z hz
    calc
      ‖uraw z-k‖ ≤ ‖uraw z‖+‖k‖ := norm_sub_le _ _
      _ ≤ |M|+|k| := by simpa only [Real.norm_eq_abs] using add_le_add (hz.trans (le_abs_self M)) (le_refl |k|)
  have hv : Integrable (fun z => uraw z-k) μ :=
    (MemLp.of_bound hvmeas (|M|+|k|) hvbound : MemLp (fun z => uraw z-k) 1 μ).integrable le_rfl
  have hg : MemLp G p.q μ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_gradient_memLp_of_graph p hD hDb F u hu uraw G hG hGident
  have hp : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    apply memLp_one_iff_integrable.mp
    simpa only [p.q_toReal] using hg.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hslope_mono : Monotone (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) := by
    intro x y hxy
    change min (max x 0 / ε) 1 ≤ min (max y 0 / ε) 1
    exact min_le_min_right _ (div_le_div_of_nonneg_right (max_le_max hxy le_rfl) hε.le)
  have hderiv_bound (r : ℝ) : ‖deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) r‖ ≤ 1/ε := by
    have h := norm_deriv_le_of_lipschitz (x₀ := r) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_lipschitz hε).1
    simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ 1/ε)] using h
  have hderiv_meas : AEStronglyMeasurable (fun z => deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw z-k)) μ :=
    ((measurable_deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε)).comp_aemeasurable hvmeas.aemeasurable).aestronglyMeasurable
  have hderiv : MemLp (fun z => deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw z-k)) ∞ μ :=
    memLp_top_of_bound hderiv_meas (1/ε) (Eventually.of_forall fun z => hderiv_bound _)
  have hφtop : MemLp φ.val ∞ μ :=
    (φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1).restrict (PParabolic.spaceTimeCylinder D a b)
  have hφgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) p.q μ := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1
      (φ.property.1.of_le (by norm_num)) φ.property.2.1 p.q volume
    exact h.mono_measure Measure.restrict_le_self
  have hφtime : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) ∞ μ := by
    have h : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) ∞ volume :=
      ((φ.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (φ.property.2.1.fderiv_apply ℝ (0,1))
    exact h.mono_measure Measure.restrict_le_self
  have hHmeas : AEStronglyMeasurable (fun z => ∫ r in (0 : ℝ)..(uraw z-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) μ := by
    have hm := ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff ε).continuous.comp_aestronglyMeasurable hvmeas).mul
      (aestronglyMeasurable_const (b := ε⁻¹))
    apply hm.congr
    filter_upwards with z
    have he : (∫ r in (0 : ℝ)..(uraw z-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) =
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (uraw z-k) / ε := by
      simpa only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope] using (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_source_primitive_cap hε (uraw z-k)).2.1
    simp only [Pi.mul_apply, div_eq_mul_inv] at he ⊢
    exact he.symm
  have hHint : Integrable (fun z => ∫ r in (0 : ℝ)..(uraw z-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) μ := by
    apply hv.norm.mono' hHmeas
    filter_upwards with z
    have he : (∫ r in (0 : ℝ)..(uraw z-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) =
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (uraw z-k) / ε := by
      simpa only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope] using (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_source_primitive_cap hε (uraw z-k)).2.1
    rw [he]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cappedPositiveEnergy_bound hε (uraw z-k)
  have htime : Integrable (fun z => (∫ r in (0 : ℝ)..(uraw z-k), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) μ := by
    apply (hHint.mul_of_top_right hφtime).congr
    filter_upwards with z
    simp only [Pi.mul_apply]
    ring
  have hflux : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hg hφgrad
  have hslope_meas : AEStronglyMeasurable (fun z => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw z-k)) μ :=
    (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_lipschitz hε).1.continuous.comp_aestronglyMeasurable hvmeas
  have hslope : MemLp (fun z => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw z-k)) ∞ μ :=
    memLp_top_of_bound hslope_meas 1 (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds hε (uraw z-k)).2.2)
  have hflux' : Integrable (fun z => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (uraw z-k) *
      inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) μ := by
    apply (hflux.mul_of_top_left hslope).congr
    filter_upwards with z
    simp only [Pi.mul_apply]
    ring
  have hres : Integrable (fun z => φ.val z * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (uraw z-k) * ‖G z‖ ^ p.val) μ := by
    have h := (hp.mul_of_top_right hderiv).mul_of_top_right hφtop
    apply h.congr
    filter_upwards with z
    simp only [Pi.mul_apply]
    ring
  refine ⟨?_, hres, ?_⟩
  · apply (htime.neg.add hflux').congr
    filter_upwards with z
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  · apply integral_nonneg_of_ae
    filter_upwards with z
    exact mul_nonneg (mul_nonneg (hφ z) hslope_mono.deriv_nonneg) (Real.rpow_nonneg (norm_nonneg _) _)
end Wiener.Resolutivity.Dirichlet
