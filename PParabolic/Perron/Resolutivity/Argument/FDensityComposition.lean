/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Composition of the thin-set density estimates. -/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Perron
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability
import PParabolic.Perron.Spine.Data
import PParabolic.Equation.Resolutivity.Data.SliceFubini
import PParabolic.Perron.Spine.Stability
import PParabolic.Perron.Resolutivity.Argument.FTimeTranslation
import PParabolic.Perron.Resolutivity.Argument.FPositiveConstruction
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationConstruction
import PParabolic.Perron.Resolutivity.Argument.PairedApproximationConvergence
import PParabolic.Perron.Resolutivity.Argument.FCompetitorConstruction
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

public section
noncomputable section


namespace Wiener.Resolutivity.Argument

open MeasureTheory Filter Set Wiener Wiener.Resolutivity.Obstacle
open scoped ENNReal Topology ContDiff

private instance rfc1_spatialFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

private instance rfc1_timeFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem memLp_continuousCompact_any {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PParabolic.Space n × ℝ → E) (hf : Continuous f) (hc : HasCompactSupport f)
    (r : ℝ≥0∞) : MemLp f r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hK : IsCompact (tsupport f) := hc.isCompact
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  have hbound : ∀ z, ‖f z‖ ≤ max C 0 := by
    intro z
    by_cases hz : z ∈ tsupport f
    · exact (hC ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    · have hzero : f z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hzero]
  have htop : MemLp f ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    memLp_top_of_bound hf.aestronglyMeasurable (max C 0) (ae_of_all _ hbound)
  have hfinite : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    exact PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d ▸ PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  exact htop.mono_exponent_of_measure_support_ne_top
    (fun z hz => image_eq_zero_of_notMem_tsupport hz)
    (ne_of_lt (@measure_lt_top _ _ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hfinite (tsupport f))) le_top

private theorem testTime_cont_compact {n : ℕ} (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) ∧
      HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) := by
  constructor
  · change Continuous (fun z => fderiv ℝ φ z (0, 1))
    exact (hφ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  · change HasCompactSupport (fun z => fderiv ℝ φ z (0, 1))
    exact HasCompactSupport.fderiv_apply (𝕜 := ℝ) hc (0, 1)

private theorem testSpatialComponent_cont_compact {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (i : Fin n) :
    Continuous (fun z => (fderiv ℝ φ z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) ∧
      HasCompactSupport (fun z => (fderiv ℝ φ z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) := by
  constructor
  · exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact HasCompactSupport.fderiv_apply (𝕜 := ℝ) hc (PParabolic.FunctionSpaces.Internal.basisVec i, 0)

private theorem slice_tsupport_subset_preimage {n : ℕ}
    (φ : PParabolic.Space n × ℝ → ℝ) (t : ℝ) :
    tsupport (fun x : PParabolic.Space n => φ (x, t)) ⊆
      (fun x : PParabolic.Space n => (x, t)) ⁻¹' tsupport φ := by
  have hsupport : Function.support (fun x : PParabolic.Space n => φ (x, t)) ⊆
      (fun x : PParabolic.Space n => (x, t)) ⁻¹' tsupport φ := by
    intro x hx
    have hs : (x, t) ∈ Function.support φ := by
      change φ (x, t) ≠ 0 at hx
      exact hx
    exact subset_closure hs
  have hclosed : IsClosed ((fun x : PParabolic.Space n => (x, t)) ⁻¹' tsupport φ) :=
    (isClosed_tsupport φ).preimage (by fun_prop)
  change closure (Function.support (fun x : PParabolic.Space n => φ (x, t))) ⊆ _
  exact closure_minimal hsupport hclosed

private theorem source_spatial_weak_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (F : PParabolic.Space n × Icc (0 : ℝ) d.T → ℝ)
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF : MemLp (PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension d.T_pos F) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (ha : MemLp a ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (haMeas : Measurable a)
    (hpartial : ∀ t : Icc (0 : ℝ) d.T, ∀ i : Fin n,
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn d.D i (fun x => F (x, t)) (fun x => a (x, t) i))
    (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) (i : Fin n) :
    (∫ z, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension d.T_pos F z *
        (fderiv ℝ φ.val z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      -∫ z, a z i * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let Fbar : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension d.T_pos F
  let φt : ℝ → PParabolic.Space n → ℝ := fun t x => φ.val (x, t)
  have hφSmooth : ContDiff ℝ (⊤ : ℕ∞) φ.val := φ.property.1
  have hφCompact : HasCompactSupport φ.val := φ.property.2.1
  have hφsupport : tsupport φ.val ⊆ d.Q := φ.property.2.2
  have hφL1 : MemLp φ.val 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    memLp_continuousCompact_any d φ.val hφSmooth.continuous hφCompact 1
  have hderivProps := testSpatialComponent_cont_compact φ.val hφSmooth hφCompact i
  have hderivL1 : MemLp (fun z => (fderiv ℝ φ.val z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) 1
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    memLp_continuousCompact_any d _ hderivProps.1 hderivProps.2 1
  have hAcoordMeas : Measurable (fun z => a z i) := by
    have hcoord : Continuous (fun v : PParabolic.HilbertVec n => v.ofLp i) := by
      convert (continuous_apply i).comp
        (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous using 1
      ext v
      rfl
    exact hcoord.measurable.comp haMeas
  have hAcoord : MemLp (fun z => a z i) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    ha.mono hAcoordMeas.aestronglyMeasurable (ae_of_all _ fun z =>
      (PiLp.norm_apply_le (a z) i))
  have hL : Integrable (fun z => Fbar z *
      (fderiv ℝ φ.val z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hF.integrable_mul hderivL1
  have hR : Integrable (fun z => a z i * φ.val z) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hAcoord.integrable_mul hφL1
  have htimeMem : ∀ᵐ t ∂(PParabolic.FunctionSpaces.timeMeasure d.T), t ∈ Ioo (0 : ℝ) d.T :=
    ae_restrict_mem measurableSet_Ioo
  have hsliceEquality : ∀ᵐ t ∂(PParabolic.FunctionSpaces.timeMeasure d.T),
      (∫ x in d.D, Fbar (x, t) * (fderiv ℝ φ.val (x, t))
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0) ∂volume) =
        -∫ x in d.D, a (x, t) i * φt t x ∂volume := by
    filter_upwards [htimeMem] with t ht
    let ti : Icc (0 : ℝ) d.T := ⟨t, ⟨ht.1.le, ht.2.le⟩⟩
    have hclamp : PParabolic.Equation.Internal.Resolutivity.Data.clampedTime d.T_pos t = ti := by
      apply Subtype.ext
      simp [PParabolic.Equation.Internal.Resolutivity.Data.clampedTime, ti, max_eq_left ht.1.le, min_eq_left ht.2.le]
    have htest : ContDiff ℝ (⊤ : ℕ∞) (φt t) ∧ HasCompactSupport (φt t) :=
      PParabolic.Equation.Internal.Resolutivity.Data.slice_contDiff_compact hφSmooth hφCompact t
    have htestSupport : tsupport (φt t) ⊆ d.D := by
      intro x hx
      have hx' : (x, t) ∈ tsupport φ.val :=
        (slice_tsupport_subset_preimage φ.val t hx)
      exact (hφsupport hx').1
    have hpartial' := hpartial ti i
    have hpartial' :
        (∫ x in d.D, F (x, ti) *
            (fderiv ℝ (φt t) x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume) =
          -∫ x in d.D, a (x, t) i * φt t x ∂volume := by
      simpa [φt, ti] using hpartial' (φt t) htest.1 htest.2 htestSupport
    have hderiv (x : PParabolic.Space n) :
        (fderiv ℝ (φt t) x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
          (fderiv ℝ φ.val (x, t)) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) :=
      PParabolic.Equation.Internal.Resolutivity.Data.fderiv_slice_apply hφSmooth t x i
    simpa [Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, hclamp, hderiv, φt] using hpartial'
  calc
    _ = ∫ t, ∫ x, Fbar (x, t) *
          (fderiv ℝ φ.val (x, t)) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) ∂(PParabolic.FunctionSpaces.spatialMeasure d.D)
          ∂(PParabolic.FunctionSpaces.timeMeasure d.T) := by
      simpa [Fbar, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure] using
        (integral_prod_symm _ hL)
    _ = ∫ t, -(∫ x, a (x, t) i * φt t x ∂(PParabolic.FunctionSpaces.spatialMeasure d.D))
          ∂(PParabolic.FunctionSpaces.timeMeasure d.T) := by
      apply integral_congr_ae
      filter_upwards [hsliceEquality] with t ht
      simpa [PParabolic.FunctionSpaces.spatialMeasure] using ht
    _ = -∫ t, ∫ x, a (x, t) i * φt t x ∂(PParabolic.FunctionSpaces.spatialMeasure d.D)
          ∂(PParabolic.FunctionSpaces.timeMeasure d.T) := by rw [integral_neg]
    _ = -∫ z, a z i * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      have hprod := integral_prod_symm
        (fun z : PParabolic.Space n × ℝ => a z i * φ.val z) hR
      simpa [φt, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure] using congrArg Neg.neg hprod.symm

end Wiener.Resolutivity.Argument
end



namespace Wiener.Resolutivity.Argument

open MeasureTheory Filter Set Wiener Wiener.Resolutivity.Obstacle
open scoped ENNReal Topology ContDiff

private theorem memLp_sourceProduct_of_cylinder {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) (f : PParabolic.Space n × ℝ → E)
    (hf : MemLp f q (volume.restrict d.Q)) :
    MemLp f q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  change MemLp f q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact hf

private theorem source_data_approximant {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘne : Θ.Nonempty) (hΘb : Bornology.IsBounded Θ)
    (hΘQ : closure Θ ⊆ d.Q) (f : C(frontier Θ, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d, ∃ hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D,
      sSup (Set.range fun ζ : frontier Θ =>
        ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD ζ - f ζ‖) < ε := by
  let D₀ : Set (PParabolic.Space n) := {y | PParabolic.spatialLength (y - d.center) < d.radius}
  have hD₀ : D₀ = d.D := by
    ext y
    simp [D₀, PParabolic.ShiftedObstacleData.D, PParabolic.Existence.Resolutivity.Obstacle.cDataDomain, PParabolic.euclideanBall]
  have hΘQ' : closure Θ ⊆ D₀ ×ˢ Ioo (0 : ℝ) d.T := by
    rw [hD₀]
    change closure Θ ⊆ d.Q
    exact hΘQ
  have hmeasure : volume.restrict (d.D ×ˢ Ioo (0 : ℝ) d.T) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    change volume.restrict (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius ×ˢ Ioo (0 : ℝ) d.T) =
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
    exact PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d
  obtain ⟨F, hData⟩ := PParabolic.Perron.Internal.Resolutivity.Spine.b1_data_boundary_density
    d.dimension_pos p d.T_pos d.radius_pos d.center Θ hΘ hΘne hΘb hΘQ' f ε hε
  dsimp [D₀] at hData
  rcases hData with ⟨hcont, herr, hameas, hFmem, haInf, haP, hbInf,
    hpartial, htime, hsource⟩
  rcases hsource with ⟨source, hsourceMeas, hsourceEq, hsourceBound⟩
  rcases hsourceBound with ⟨C, hC⟩
  let Fbar : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension d.T_pos F
  let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
  let b : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
  have hFmemVol : MemLp Fbar (∞ : ℝ≥0∞)
      (volume.restrict (d.D ×ˢ Ioo (0 : ℝ) d.T)) := by
    simpa [Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, D₀, hD₀] using hFmem
  have hAInfVol : MemLp a (∞ : ℝ≥0∞)
      (volume.restrict (d.D ×ˢ Ioo (0 : ℝ) d.T)) := by
    simpa [a, Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, D₀, hD₀] using haInf
  have hAPVol : MemLp a p.q
      (volume.restrict (d.D ×ˢ Ioo (0 : ℝ) d.T)) := by
    simpa [a, Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, D₀, hD₀] using haP
  have hBInfVol : MemLp b (∞ : ℝ≥0∞)
      (volume.restrict (d.D ×ˢ Ioo (0 : ℝ) d.T)) := by
    simpa [b, Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, D₀, hD₀] using hbInf
  have hFmem := memLp_sourceProduct_of_cylinder d (∞ : ℝ≥0∞) Fbar hFmemVol
  have hAInf := memLp_sourceProduct_of_cylinder d (∞ : ℝ≥0∞) a hAInfVol
  have hAP := memLp_sourceProduct_of_cylinder d p.q a hAPVol
  have hBInf := memLp_sourceProduct_of_cylinder d (∞ : ℝ≥0∞) b hBInfVol
  have hsourceBound : ∀ᵐ z ∂(volume.restrict d.Q), ‖source z‖ ≤ max C 0 := by
    filter_upwards [hC] with z hz
    rw [Real.norm_eq_abs]
    exact hz.trans (le_max_left C 0)
  have hsourceTopVol : MemLp source (∞ : ℝ≥0∞) (volume.restrict d.Q) :=
    memLp_top_of_bound hsourceMeas.aestronglyMeasurable (max C 0) hsourceBound
  have hsourceTop := memLp_sourceProduct_of_cylinder d (∞ : ℝ≥0∞) source hsourceTopVol
  have hct : Continuous (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime d.T_pos) := by
    have hraw : Continuous (fun t : ℝ => min (max t 0) d.T) :=
      (continuous_id.max continuous_const).min continuous_const
    exact hraw.subtype_mk (fun t => (PParabolic.Equation.Internal.Resolutivity.Data.clampedTime d.T_pos t).property)
  have hcont' : ContinuousOn F
      (closure d.D ×ˢ (Set.univ : Set (Icc (0 : ℝ) d.T))) := by
    simpa [D₀, hD₀] using hcont
  have hfirst : closure d.Q ⊆ {z : PParabolic.Space n × ℝ | z.1 ∈ closure d.D} := by
    apply closure_minimal ?_ ((isClosed_closure).preimage continuous_fst)
    intro z hz
    change z ∈ d.D ×ˢ Ioo (0 : ℝ) d.T at hz
    exact subset_closure hz.1
  have hmap : Continuous (fun z : PParabolic.Space n × ℝ =>
      (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime d.T_pos z.2)) :=
    continuous_fst.prodMk (hct.comp continuous_snd)
  have hmaps : MapsTo (fun z : PParabolic.Space n × ℝ =>
      (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime d.T_pos z.2)) (closure d.Q)
      (closure d.D ×ˢ (Set.univ : Set (Icc (0 : ℝ) d.T))) := by
    intro z hz
    exact ⟨hfirst hz, Set.mem_univ _⟩
  have hFcont : ContinuousOn Fbar (closure d.Q) := by
    change ContinuousOn (fun z => F (z.1, PParabolic.Equation.Internal.Resolutivity.Data.clampedTime d.T_pos z.2))
      (closure d.Q)
    exact hcont'.comp hmap.continuousOn hmaps
  let gradient : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hAP.toLp a
  have hgradAE : (gradient : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] a :=
    hAP.coeFn_toLp
  have hgradInf : MemLp (gradient : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (∞ : ℝ≥0∞)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    ⟨hAInf.1.congr hgradAE.symm, by
      simpa only [eLpNorm_congr_ae hgradAE.symm] using hAInf.2⟩
  let D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d :=
    ⟨Fbar, b, gradient, source⟩
  have htimeId (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
      (∫ z, D.F z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      -(∫ z, D.timeDerivative z * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have h := htime φ.val φ.property.1 φ.property.2.1 φ.property.2.2
    have hvol :
        -(∫ z, Fbar z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
          ∂(volume.restrict (d.D ×ˢ Ioo (0 : ℝ) d.T))) =
        ∫ z, b z * φ.val z ∂(volume.restrict (d.D ×ˢ Ioo (0 : ℝ) d.T)) := by
      simpa [Fbar, b, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,
        D₀, hD₀] using h
    have hprod :
        -(∫ z, Fbar z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ z, b z * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      simpa only [hmeasure] using hvol
    dsimp [D]
    linarith
  have hspatial (i : Fin n) (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
      (∫ z, D.F z * fderiv ℝ φ.val z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      -(∫ z, D.gradient z i * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have h := source_spatial_weak_identity d F a hFmem hAInf hameas hpartial φ i
    have hgradCoord : (fun z => D.gradient z i) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun z => a z i) := hgradAE.mono (fun z hz => congrArg (fun v : PParabolic.HilbertVec n => v i) hz)
    dsimp [D] at h ⊢
    calc
      _ = -∫ z, a z i * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := h
      _ = -∫ z, gradient z i * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hgradCoord] with z hz
        rw [hz]
  have hresidual (φ : PParabolic.Analysis.smoothTestSubmodule d.Q) :
      (∫ z, D.residual z * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ z, -D.F z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (D.gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    have h := hsourceEq φ.val φ.property.1 φ.property.2.1 φ.property.2.2
    have hvol :
        (∫ z, -Fbar z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
          ∂(volume.restrict (d.D ×ˢ Ioo (0 : ℝ) d.T))) =
        (∫ z, source z * φ.val z ∂(volume.restrict (d.D ×ˢ Ioo (0 : ℝ) d.T))) := by
      simpa [Fbar, a, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
        D₀, hD₀] using h
    have hprod :
        (∫ z, -Fbar z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        (∫ z, source z * φ.val z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      simpa only [hmeasure] using hvol
    have hflux : (fun z => PParabolic.Equation.pFlux p (gradient z)) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun z => PParabolic.Equation.pFlux p (a z)) := by
      filter_upwards [hgradAE] with z hz
      rw [hz]
    have hintegrand :
        (fun z => -Fbar z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (gradient z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =ᵐ[
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun z => -Fbar z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) := by
      filter_upwards [hflux] with z hz
      rw [hz]
    dsimp [D]
    calc
      _ = ∫ z, -Fbar z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hprod.symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hintegrand.symm] with z hz
        rw [hz]
  have hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D := by
    refine ⟨hFcont, hFmem, hBInf, hgradInf, hsourceTop, htimeId, hspatial, ?_⟩
    intro φ
    exact hresidual φ
  refine ⟨D, hD, ?_⟩
  have hclampBoundary (ζ : frontier Θ) :
      PParabolic.Equation.Internal.Resolutivity.Data.clampedTime d.T_pos ζ.val.2 =
        ⟨ζ.val.2, ⟨(hΘQ (frontier_subset_closure ζ.property)).2.1.le,
          (hΘQ (frontier_subset_closure ζ.property)).2.2.le⟩⟩ := by
    apply Subtype.ext
    simp [PParabolic.Equation.Internal.Resolutivity.Data.clampedTime, max_eq_left
      (hΘQ (frontier_subset_closure ζ.property)).2.1.le,
      min_eq_left (hΘQ (frontier_subset_closure ζ.property)).2.2.le]
  simpa [PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum, D, Fbar, PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension, hclampBoundary] using herr

private theorem rfc1_abs_interval (a b : EReal) (ma Ma mb Mb : ℝ)
    (haBot : a ≠ ⊥) (haTop : a ≠ ⊤)
    (hbBot : b ≠ ⊥) (hbTop : b ≠ ⊤)
    (hma : (ma : EReal) ≤ a) (hMa : a ≤ (Ma : EReal))
    (hmb : (mb : EReal) ≤ b) (hMb : b ≤ (Mb : EReal)) :
    |a.toReal - b.toReal| ≤ max (Ma - mb) (Mb - ma) := by
  have hmaR : ma ≤ a.toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_toReal haTop haBot]
    exact hma
  have hMaR : a.toReal ≤ Ma := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_toReal haTop haBot]
    exact hMa
  have hmbR : mb ≤ b.toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_toReal hbTop hbBot]
    exact hmb
  have hMbR : b.toReal ≤ Mb := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_toReal hbTop hbBot]
    exact hMb
  apply abs_le.mpr
  constructor
  · have h := le_max_right (Ma - mb) (Mb - ma)
    linarith
  · have h := le_max_left (Ma - mb) (Mb - ma)
    linarith

/-- The upper and lower Perron envelopes agree on the fixed source cylinder. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_density_on_cylinder {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (d : PParabolic.ShiftedObstacleData n p) (hΘQ : closure Θ ⊆ d.Q) :
    PParabolic.Perron.Internal.Resolutivity.Argument.fullBoundaryResolutivity p Θ := by
  classical
  rcases PParabolic.Obstacle.Internal.Legacy.Resolutivity.Obstacle.c30_obstacle_solutions_and_stability p n with
    ⟨Cen, Cst, hCen, hCst, F, R, h30⟩
  let _ := hCen
  let W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d := PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F
  have hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F := rfl
  obtain ⟨Cdeg, hCdeg, hPairedAt⟩ :=
    PParabolic.Perron.Internal.Resolutivity.Argument.paired_source_convergence p n Cst d.T hCst d.T_pos
  intro f z hz
  obtain ⟨_, _, _, _, _, _, _, _, hBoundsForTarget⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.perron_order_finiteness_full_range_source
      hn p Θ hΘne hΘ hΘb f
  rcases hBoundsForTarget z hz with
    ⟨_, _, _, hLowerBot, hLowerTop, hUpperBot, hUpperTop⟩
  have happrox (ε : ℝ) (hε : 0 < ε) :
      |(PParabolic.upperPerronEnvelope p Θ f z).toReal -
        (PParabolic.lowerPerronEnvelope p Θ f z).toReal| < 2 * ε := by
    obtain ⟨D, hD, herr⟩ := Wiener.Resolutivity.Argument.source_data_approximant d Θ hΘ hΘne hΘb hΘQ f ε hε
    let fD := PParabolic.Perron.Internal.Resolutivity.Argument.sourceBoundaryDatum d Θ hΘQ D hD
    obtain ⟨c, hc⟩ :=
      PParabolic.Perron.Internal.Resolutivity.Argument.initial_correction_choices hn p d Θ hΘ hΘb hΘQ D hD
    obtain ⟨H, ns, ν, hpos⟩ :=
      PParabolic.Perron.Internal.Resolutivity.Argument.positive_source_construction hn p d Θ hΘ hΘb hΘQ D hD c hc
        Cen Cst F R h30 W hW
    obtain ⟨wt, w, ms, hneg⟩ :=
      PParabolic.Perron.Internal.Resolutivity.Argument.negative_source_construction hn p d Θ hΘ hΘb hΘQ D hD c hc
        Cen Cst F R h30 W hW H ns ν hpos
    obtain ⟨Csing, hCsing, hpaired⟩ := hPairedAt hn d rfl Θ hΘ hΘb hΘQ
      D hD c hc Cen F R h30 W hW H ns ν hpos wt w ms hneg
    obtain ⟨upper, lower, hcompetitors, _⟩ :=
      PParabolic.Perron.Internal.Resolutivity.Argument.source_competitors_complete hn p d Θ hΘ hΘb hΘQ D hD c hc
        Cen Cst F R h30 W hW H ns ν hpos wt w ms hneg
    have hDetailed :=
      PParabolic.Perron.Internal.Resolutivity.Argument.source_fixed_data_equality hn p d Θ hΘne hΘ hΘb hΘQ D hD c hc
        Cen Cst F R h30 W hW H ns ν hpos wt w ms hneg
        Csing Cdeg hCsing hCdeg hpaired upper lower hcompetitors
    rcases hDetailed with ⟨_, _, _, hFixedBody⟩
    rcases hFixedBody with ⟨hEqual, _⟩
    obtain ⟨mf, Mf, _, _, _, _, _, _, hBoundsF⟩ :=
      PParabolic.Perron.Internal.PotentialTheory.perron_order_finiteness_full_range_source
        hn p Θ hΘne hΘ hΘb f
    obtain ⟨mD, MD, _, _, _, _, _, _, hBoundsD⟩ :=
      PParabolic.Perron.Internal.PotentialTheory.perron_order_finiteness_full_range_source
        hn p Θ hΘne hΘ hΘb fD
    obtain ⟨_, _, _, _, hUpperSup, hLowerSup⟩ :=
      PParabolic.Perron.Internal.PotentialTheory.perron_both_envelopes_uniform_stability
        hn p Θ hΘne hΘ hΘb f fD
    let upperDiff : Θ → ℝ := fun x =>
      |(PParabolic.upperPerronEnvelope p Θ f x.val).toReal -
        (PParabolic.upperPerronEnvelope p Θ fD x.val).toReal|
    let lowerDiff : Θ → ℝ := fun x =>
      |(PParabolic.lowerPerronEnvelope p Θ f x.val).toReal -
        (PParabolic.lowerPerronEnvelope p Θ fD x.val).toReal|
    have hUpperRange : BddAbove (Set.range upperDiff) := by
      refine ⟨max (Mf - mD) (MD - mf), ?_⟩
      rintro _ ⟨x, rfl⟩
      rcases hBoundsF x.val x.property with
        ⟨hmf, hlfu, huMf, _, _, huBot, huTop⟩
      rcases hBoundsD x.val x.property with
        ⟨hmD, hDlU, hDuM, _, _, hDuBot, hDuTop⟩
      have hml : (mf : EReal) ≤
          PParabolic.upperPerronEnvelope p Θ f x.val := hmf.trans hlfu
      have hMu : PParabolic.upperPerronEnvelope p Θ f x.val ≤ (Mf : EReal) := huMf
      have hDm : (mD : EReal) ≤
          PParabolic.upperPerronEnvelope p Θ fD x.val := hmD.trans hDlU
      exact Wiener.Resolutivity.Argument.rfc1_abs_interval _ _ mf Mf mD MD huBot huTop hDuBot hDuTop
        hml hMu hDm hDuM
    have hLowerRange : BddAbove (Set.range lowerDiff) := by
      refine ⟨max (Mf - mD) (MD - mf), ?_⟩
      rintro _ ⟨x, rfl⟩
      rcases hBoundsF x.val x.property with
        ⟨hmf, hlfu, huMf, hlBot, hlTop, _, _⟩
      rcases hBoundsD x.val x.property with
        ⟨hmD, hDlU, hDuM, hDlBot, hDlTop, _, _⟩
      have hMm : (mf : EReal) ≤
          PParabolic.lowerPerronEnvelope p Θ f x.val := hmf
      have hML : PParabolic.lowerPerronEnvelope p Θ f x.val ≤ (Mf : EReal) :=
        hlfu.trans huMf
      have hDm : (mD : EReal) ≤
          PParabolic.lowerPerronEnvelope p Θ fD x.val := hmD
      have hDM : PParabolic.lowerPerronEnvelope p Θ fD x.val ≤ (MD : EReal) :=
        hDlU.trans hDuM
      exact Wiener.Resolutivity.Argument.rfc1_abs_interval _ _ mf Mf mD MD hlBot hlTop hDlBot hDlTop
        hMm hML hDm hDM
    have hUpperBoundary :
        sSup (Set.range fun ζ : frontier Θ => |f ζ - fD ζ|) < ε := by
      simpa [fD, Real.norm_eq_abs, abs_sub_comm] using herr
    have hUpperErr : upperDiff ⟨z, hz⟩ < ε := by
      have hpoint := le_csSup hUpperRange ⟨⟨z, hz⟩, rfl⟩
      exact lt_of_le_of_lt (hpoint.trans hUpperSup) hUpperBoundary
    have hLowerErr : lowerDiff ⟨z, hz⟩ < ε := by
      have hpoint := le_csSup hLowerRange ⟨⟨z, hz⟩, rfl⟩
      exact lt_of_le_of_lt (hpoint.trans hLowerSup) hUpperBoundary
    have hEqualAt := hEqual z hz
    have hEqualReal :
        (PParabolic.upperPerronEnvelope p Θ fD z).toReal =
          (PParabolic.lowerPerronEnvelope p Θ fD z).toReal :=
      congrArg EReal.toReal hEqualAt.1.symm
    have hLowerErr' :
        |(PParabolic.lowerPerronEnvelope p Θ fD z).toReal -
          (PParabolic.lowerPerronEnvelope p Θ f z).toReal| < ε := by
      simpa [lowerDiff, abs_sub_comm] using hLowerErr
    calc
      _ = |((PParabolic.upperPerronEnvelope p Θ f z).toReal -
          (PParabolic.upperPerronEnvelope p Θ fD z).toReal) +
          ((PParabolic.lowerPerronEnvelope p Θ fD z).toReal -
            (PParabolic.lowerPerronEnvelope p Θ f z).toReal)| := by
        rw [hEqualReal]
        congr 1
        ring
      _ ≤ |(PParabolic.upperPerronEnvelope p Θ f z).toReal -
          (PParabolic.upperPerronEnvelope p Θ fD z).toReal| +
          |(PParabolic.lowerPerronEnvelope p Θ fD z).toReal -
            (PParabolic.lowerPerronEnvelope p Θ f z).toReal| := abs_add_le _ _
      _ < ε + ε := add_lt_add hUpperErr hLowerErr'
      _ = 2 * ε := by ring
  by_contra hne
  have hrealNe :
      (PParabolic.upperPerronEnvelope p Θ f z).toReal ≠
        (PParabolic.lowerPerronEnvelope p Θ f z).toReal := by
    intro hreal
    apply hne
    calc
      PParabolic.lowerPerronEnvelope p Θ f z =
          ((PParabolic.lowerPerronEnvelope p Θ f z).toReal : EReal) :=
        (EReal.coe_toReal hLowerTop hLowerBot).symm
      _ = ((PParabolic.upperPerronEnvelope p Θ f z).toReal : EReal) :=
        congrArg (fun x : ℝ => (x : EReal)) hreal.symm
      _ = PParabolic.upperPerronEnvelope p Θ f z :=
        EReal.coe_toReal hUpperTop hUpperBot
  have hd : 0 < |(PParabolic.upperPerronEnvelope p Θ f z).toReal -
      (PParabolic.lowerPerronEnvelope p Θ f z).toReal| :=
    abs_pos.mpr (sub_ne_zero.mpr hrealNe)
  let ε := |(PParabolic.upperPerronEnvelope p Θ f z).toReal -
      (PParabolic.lowerPerronEnvelope p Θ f z).toReal| / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall := happrox ε hε
  dsimp [ε] at hsmall
  linarith




end Wiener.Resolutivity.Argument


namespace Wiener.Resolutivity.Argument

open MeasureTheory Filter Set Wiener Wiener.Resolutivity.Obstacle
open scoped ENNReal Topology ContDiff

/-- Assuming `hTranslate` identifies the translated domain and `hΘQ` places its closure in
`d.Q`, the full-boundary resolutivity statement holds on the original domain. -/
private theorem source_f13_at_geometry {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (τ : ℝ) (Θ' : Set (PParabolic.Space n × ℝ))
    (hTranslate : Θ' = PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ)
    (d : PParabolic.ShiftedObstacleData n p) (hΘQ : closure Θ' ⊆ d.Q) :
    PParabolic.Perron.Internal.Resolutivity.Argument.fullBoundaryResolutivity p Θ := by
  cases hTranslate
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
    (0 : PParabolic.Space n) τ (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  have himage : e '' Θ = PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z, hz, ?_⟩
      simp [e,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm]
    · rintro ⟨z, hz, hzy⟩
      refine ⟨z, hz, ?_⟩
      simpa [e,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm] using hzy
  have hΘ'open : IsOpen (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ) := by
    rw [← himage]
    exact e.isOpenMap Θ hΘ
  have hΘ'ne : (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ).Nonempty := by
    obtain ⟨z, hz⟩ := hΘne
    exact ⟨(z.1, z.2 + τ), ⟨z, hz, rfl⟩⟩
  have hΘ'bdd : Bornology.IsBounded (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ) := by
    obtain ⟨C, hC⟩ := hΘb.exists_norm_le
    have hCtranslated : ∀ y ∈ PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ, ‖y‖ ≤ C + |τ| := by
      intro y hy
      rcases hy with ⟨z, hz, rfl⟩
      have hpair : (z.1, z.2 + τ) = (z.1, z.2) + (0, τ) := by
        ext <;> simp
      have hnormτ : ‖((0 : PParabolic.Space n), τ)‖ = |τ| := by simp
      calc
        ‖(z.1, z.2 + τ)‖ = ‖(z.1, z.2) + (0, τ)‖ := by rw [hpair]
        _ ≤ ‖(z.1, z.2)‖ + ‖(0, τ)‖ := norm_add_le _ _
        _ ≤ C + |τ| := by rw [hnormτ]; exact add_le_add (hC (z.1, z.2) hz) le_rfl
    apply (Metric.isBounded_iff_subset_closedBall (0 : PParabolic.Space n × ℝ)).2
    refine ⟨C + |τ|, ?_⟩
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hCtranslated y hy
  have hDensity := PParabolic.Perron.Internal.Resolutivity.Argument.source_density_on_cylinder hn p
    (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ) hΘ'ne hΘ'open hΘ'bdd d hΘQ
  intro f z hz
  obtain ⟨g, _, _, hcov⟩ :=
    PParabolic.Perron.Internal.Resolutivity.Argument.source_time_translation hn p Θ hΘne hΘ hΘb τ f
  have hz' : (z.1, z.2 + τ) ∈ PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ := by
    exact ⟨z, hz, rfl⟩
  have hshift := hcov z hz
  calc
    PParabolic.lowerPerronEnvelope p Θ f z =
        PParabolic.lowerPerronEnvelope p
          (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ) g (z.1, z.2 + τ) := hshift.1.symm
    _ = PParabolic.upperPerronEnvelope p
          (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ) g (z.1, z.2 + τ) := hDensity g (z.1, z.2 + τ) hz'
    _ = PParabolic.upperPerronEnvelope p Θ f z := hshift.2

end Wiener.Resolutivity.Argument


namespace Wiener.Resolutivity.Argument

open MeasureTheory Filter Set Wiener Wiener.Resolutivity.Obstacle
open scoped ENNReal Topology ContDiff

private theorem rfc1_source_cylinder_for_bounded_open {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘne : Θ.Nonempty) (hΘb : Bornology.IsBounded Θ) :
    ∃ τ : ℝ, ∃ Θ' : Set (PParabolic.Space n × ℝ), ∃ d : PParabolic.ShiftedObstacleData n p,
      Θ' = PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ ∧ IsOpen Θ' ∧
      Bornology.IsBounded Θ' ∧ closure Θ' ⊆ d.Q := by
  classical
  let hcompact : IsCompact (closure Θ) := hΘb.isCompact_closure
  obtain ⟨B, hB⟩ :=
    (hcompact.image continuous_fst).image (PParabolic.HilbertVec.ofVecL n).continuous
      |>.isBounded.subset_closedBall (0 : PParabolic.HilbertVec n)
  obtain ⟨C, hC⟩ := (hcompact.image continuous_snd).isBounded.exists_norm_le
  obtain ⟨z₀, hz₀⟩ := hΘne
  have hCnonneg : 0 ≤ C := by
    have h := hC z₀.2 ⟨z₀, subset_closure hz₀, rfl⟩
    rw [Real.norm_eq_abs] at h
    exact (abs_nonneg _).trans h
  have htime : ∀ z ∈ Θ, |z.2| ≤ C := by
    intro z hz
    have h := hC z.2 ⟨z, subset_closure hz, rfl⟩
    simpa only [Real.norm_eq_abs] using h
  have hspace : ∀ z ∈ Θ, PParabolic.spatialLength z.1 ≤ B := by
    intro z hz
    have h := hB ⟨z.1, ⟨z, subset_closure hz, rfl⟩, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, PParabolic.Analysis.spatialLength_eq_norm,
      PParabolic.HilbertVec.ofVecL_apply] using h
  let τ : ℝ := C + 1
  let T : ℝ := 2 * C + 3
  let R : ℝ := max B 0 + 1
  have hTpos : 0 < T := by dsimp [T]; linarith
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hspatialContinuous : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  let Θ' : Set (PParabolic.Space n × ℝ) := PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ
  have hΘ'open : IsOpen Θ' := by
    let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
      (0 : PParabolic.Space n) τ (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    have himage : e '' Θ = Θ' := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, by simp [e,
          PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
          PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
          PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm]⟩
      · rintro ⟨z, hz, hzy⟩
        refine ⟨z, hz, ?_⟩
        simpa [e,
          PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
          PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
          PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm] using hzy
    rw [← himage]
    exact e.isOpenMap Θ hΘ
  have hΘ'ne : Θ'.Nonempty := by
    exact ⟨(z₀.1, z₀.2 + τ), ⟨z₀, hz₀, rfl⟩⟩
  have hΘ'bdd : Bornology.IsBounded Θ' := by
    obtain ⟨C', hC'⟩ := hΘb.exists_norm_le
    have hpoint : ∀ y ∈ Θ', ‖y‖ ≤ C' + |τ| := by
      intro y hy
      rcases hy with ⟨z, hz, rfl⟩
      have hpair : (z.1, z.2 + τ) = (z.1, z.2) + ((0 : PParabolic.Space n), τ) := by
        ext <;> simp
      have hnormτ : ‖((0 : PParabolic.Space n), τ)‖ = |τ| := by simp
      calc
        ‖(z.1, z.2 + τ)‖ = ‖(z.1, z.2) + ((0 : PParabolic.Space n), τ)‖ := by rw [hpair]
        _ ≤ ‖(z.1, z.2)‖ + ‖((0 : PParabolic.Space n), τ)‖ := norm_add_le _ _
        _ ≤ C' + |τ| := by rw [hnormτ]; exact add_le_add (hC' z hz) le_rfl
    apply (Metric.isBounded_iff_subset_closedBall (0 : PParabolic.Space n × ℝ)).2
    refine ⟨C' + |τ|, ?_⟩
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hpoint y hy
  have hΘ'boundedCoords :
      Θ' ⊆ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ max B 0} ×ˢ
        Icc (1 : ℝ) (2 * C + 1)) := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    have ht := (abs_le.mp (htime z hz))
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · exact le_trans (hspace z hz) (le_max_left B 0)
    · dsimp [τ]
      linarith
    · dsimp [τ]
      linarith
  have hclosed : IsClosed
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ max B 0} ×ˢ Icc (1 : ℝ) (2 * C + 1)) := by
    exact (isClosed_le hspatialContinuous continuous_const).prod isClosed_Icc
  have hclosureCoords : closure Θ' ⊆
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ max B 0} ×ˢ Icc (1 : ℝ) (2 * C + 1)) :=
    closure_minimal hΘ'boundedCoords hclosed
  have hqmem : MemLp (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) (⊤ : ℝ≥0∞)
      (volume.restrict (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder (0 : PParabolic.Space n) R T)) := by
    exact memLp_top_of_bound measurable_const.aestronglyMeasurable 0
      (ae_of_all _ fun _ => by simp)
  let q : Lp ℝ ⊤ (volume.restrict (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder (0 : PParabolic.Space n) R T)) :=
    hqmem.toLp (fun _ => (0 : ℝ))
  let d : PParabolic.ShiftedObstacleData n p := {
    dimension_pos := hn
    center := 0
    radius := R
    radius_pos := hRpos
    T := T
    T_pos := hTpos
    aNeighborhood := Set.univ
    aNeighborhood_open := isOpen_univ
    aExtension := fun _ : PParabolic.Space n × ℝ => (0 : PParabolic.HilbertVec n)
    aExtension_smooth := by fun_prop
    aNeighborhood_contains_closedCylinder := Set.subset_univ _
    psiExtension := fun _ : PParabolic.Space n × ℝ => (0 : ℝ)
    psiExtension_smooth := by fun_prop
    psiExtension_compact := HasCompactSupport.zero
    psiExtension_support := by simp
    psi_nonpos := by intro y hy; simp
    q := q
    q_nonpos := by
      filter_upwards [hqmem.coeFn_toLp] with y hy
      rw [hy]
    delta := if p.val ≤ 2 then 1 else 0
    delta_range := by
      by_cases hp : p.val ≤ 2
      · simp [hp]
      · simp [hp]
  }
  have hclosureQ : closure Θ' ⊆ d.Q := by
    intro y hy
    have hy' := hclosureCoords hy
    change PParabolic.spatialLength (y.1 - (0 : PParabolic.Space n)) < R ∧ y.2 ∈ Ioo (0 : ℝ) T
    constructor
    · simpa using lt_of_le_of_lt hy'.1 (by
        dsimp [R]
        have := le_max_left B 0
        linarith)
    · constructor
      · linarith [hy'.2.1]
      · dsimp [T]
        linarith [hy'.2.2, hCnonneg]
  exact ⟨τ, Θ', d, rfl, hΘ'open, hΘ'bdd, hclosureQ⟩

end Wiener.Resolutivity.Argument


namespace Wiener.Resolutivity.Argument

open MeasureTheory Filter Set Wiener Wiener.Resolutivity.Obstacle
open scoped ENNReal Topology ContDiff

/-- Every nonempty bounded open set has equality of the upper and lower Perron envelopes for each
continuous boundary datum. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_f13_parent {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) : PParabolic.Perron.Internal.Resolutivity.Argument.fullBoundaryResolutivity p Θ := by
  obtain ⟨τ, Θ', d, hTranslate, _hΘ'open, _hΘ'bdd, hΘQ⟩ :=
    Wiener.Resolutivity.Argument.rfc1_source_cylinder_for_bounded_open hn p Θ hΘ hΘne hΘb
  exact Wiener.Resolutivity.Argument.source_f13_at_geometry hn p Θ hΘne hΘ hΘb τ Θ' hTranslate d hΘQ

end Wiener.Resolutivity.Argument
