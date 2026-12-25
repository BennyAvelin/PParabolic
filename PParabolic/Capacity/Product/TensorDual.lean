/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Continuation
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Elliptic.Capacity.SmoothTestEnergy
public import PParabolic.Analysis.Cutoff.ClockInterval
public import PParabolic.Analysis.Cutoff.SpatialDilation
public import PParabolic.Equation.Weak.Trace.ProductTest
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Capacity.Product.TensorCompetitor
import PParabolic.Elliptic.Capacity.LocalizedTests
import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
import PParabolic.Regularity.Power.PowerFamily
import PParabolic.Equation.Weak.Renormalized.DiscretePrimitive
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalized dual estimates for tensor product tests. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory Filter
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PParabolic.Capacity.Internal

/-- The spatial slices of one literal
normalized dual test have measurable gradient norms, the local Sobolev bound,
and an integrated gradient norm bounded by one on the reference ball. -/
theorem exists_normalized_test_slice_norm {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (D : PParabolic.GeneralReference.ReferenceDomain n) (R r : ℝ)
        (_hr : 0 < r) (_hR : 2 * r < R)
        (_hD : D.carrier = PParabolic.euclideanBall R)
        (ψ : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ PParabolic.GeneralReference.continuation D 0 ∧
          (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
            ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val
              ∂volume) ≤ 1}),
        ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
      (∀ t, 0 < t →
        eLpNorm (fun x : PParabolic.Space n => ψ.val (x, t)) p.q
          (volume.restrict
            (PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (2 * r))) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal r * G t) ∧
      (∀ t, G t = eLpNorm
        (PParabolic.FunctionSpaces.smoothSpatialGradient
          (fun x : PParabolic.Space n => ψ.val (x, t))) p.q
        (volume.restrict (PParabolic.euclideanBall R))) ∧
      (∫⁻ t in Ioi (0 : ℝ), G t ^ p.val ∂volume) ≤ 1 := by
  obtain ⟨C, hC, hlocal⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_lp_norm_le_radius_mul_gradient_norm hn p hp hpn
  refine ⟨C, hC, ?_⟩
  intro D R r _hr _hR _hD ψ
  have hr := _hr
  have hD := _hD
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let E : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ₑ ^ p.val
  let G : ℝ → ℝ≥0∞ := fun t =>
    (∫⁻ x in B, E (x, t) ∂volume) ^ (1 / p.val)
  have hpq : p.q = ENNReal.ofReal p.val := rfl
  have hpval : 0 < p.val := lt_trans (by norm_num) hp
  have hpq0 : p.q ≠ 0 := by
    rw [hpq]
    exact ENNReal.ofReal_ne_zero_iff.mpr hpval
  have hpqtop : p.q ≠ ⊤ := by
    rw [hpq]
    exact ENNReal.ofReal_ne_top
  have hqreal : p.q.toReal = p.val := by
    rw [hpq, ENNReal.toReal_ofReal hpval.le]
  have hψsmooth := ψ.property.1
  have hψcompact := ψ.property.2.1
  have hψsupport : tsupport ψ.val ⊆ B ×ˢ Ioi (0 : ℝ) := by
    simpa [PParabolic.GeneralReference.continuation, hD, B] using
      ψ.property.2.2.1
  have hgradcontinuous :
      Continuous (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val) := by
    change Continuous (fun z => PParabolic.HilbertVec.ofVec
      (fun i : Fin n => (fderiv ℝ ψ.val z)
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0)))
    apply (PParabolic.HilbertVec.ofVecL n).continuous.comp
    exact continuous_pi fun i =>
      (hψsmooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hEcontinuous : Continuous E := by
    dsimp [E]
    exact ENNReal.continuous_rpow_const.comp hgradcontinuous.enorm
  have hEmeas : Measurable E := hEcontinuous.measurable
  have hErestricted : AEMeasurable E
      ((volume.prod volume).restrict (B ×ˢ Ioi (0 : ℝ))) :=
    hEmeas.aemeasurable.mono_measure Measure.restrict_le_self
  have hTonelli :
      (∫⁻ z in B ×ˢ Ioi (0 : ℝ), E z ∂volume) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in B, E (x, t) ∂volume ∂volume := by
    change (∫⁻ z in B ×ˢ Ioi (0 : ℝ), E z ∂(volume.prod volume)) = _
    exact MeasureTheory.setLIntegral_prod_symm E hErestricted
  have hEbound : (∫⁻ z in B ×ˢ Ioi (0 : ℝ), E z ∂volume) ≤ 1 := by
    simpa [E, ofReal_norm', PParabolic.GeneralReference.continuation, hD, B] using
      ψ.property.2.2.2
  have hsliceMeas : Measurable (fun t : ℝ => ∫⁻ x in B, E (x, t) ∂volume) := by
    exact Measurable.lintegral_prod_left' hEmeas
  have hsectionSupport (t : ℝ) (ht : 0 < t) :
      tsupport (fun x : PParabolic.Space n => ψ.val (x, t)) ⊆ B := by
    calc
      tsupport (fun x : PParabolic.Space n => ψ.val (x, t)) ⊆
          (fun x => (x, t)) ⁻¹' tsupport ψ.val :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset
          ψ.val t
      _ ⊆ (fun x => (x, t)) ⁻¹' (B ×ˢ Ioi (0 : ℝ)) := preimage_mono hψsupport
      _ = B := by
        ext x
        simp [B, ht]
  have hgradSupport (t : ℝ) (ht : 0 < t) :
      Function.support (PParabolic.FunctionSpaces.smoothSpatialGradient
        (fun x : PParabolic.Space n => ψ.val (x, t))) ⊆ B := by
    intro x hx
    have hts : tsupport
        (PParabolic.FunctionSpaces.smoothSpatialGradient
          (fun y : PParabolic.Space n => ψ.val (y, t))) ⊆ B :=
      (PParabolic.Regularity.Internal.LocalEnergy.Power.tsupport_smoothSpatialGradient_subset
        (fun y : PParabolic.Space n => ψ.val (y, t))).trans (hsectionSupport t ht)
    exact hts (subset_tsupport _ hx)
  have hgradSectionEq (x : PParabolic.Space n) (t : ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (x, t) =
        PParabolic.FunctionSpaces.smoothSpatialGradient
          (fun y : PParabolic.Space n => ψ.val (y, t)) x := by
    apply PiLp.ext
    intro i
    change (fderiv ℝ ψ.val (x, t))
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
      (hψsmooth.differentiable (by norm_num)) x t
      (PParabolic.FunctionSpaces.Internal.basisVec i)).symm
  have hGradCont (t : ℝ) :
      Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient
        (fun x : PParabolic.Space n => ψ.val (x, t))) := by
    apply PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
    exact (hψsmooth.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hGformula (t : ℝ) :
      eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient
        (fun y : PParabolic.Space n => ψ.val (y, t))) p.q
        (volume.restrict B) = G t := by
    dsimp only [G]
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq0 hpqtop
      (hGradCont t).aestronglyMeasurable, hqreal]
    apply congrArg (fun z : ℝ≥0∞ => z ^ (1 / p.val))
    apply lintegral_congr_ae
    filter_upwards with x
    change ‖PParabolic.FunctionSpaces.smoothSpatialGradient
        (fun y : PParabolic.Space n => ψ.val (y, t)) x‖ₑ ^ p.val =
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        ψ.val (x, t)‖ₑ ^ p.val
    rw [hgradSectionEq x t]
  have hGmeas : Measurable G := by
    exact ENNReal.continuous_rpow_const.measurable.comp hsliceMeas
  have hGpower (t : ℝ) : G t ^ p.val = ∫⁻ x in B, E (x, t) ∂volume := by
    dsimp only [G]
    rw [← ENNReal.rpow_mul]
    have hexp : 1 / p.val * p.val = 1 := by
      field_simp [ne_of_gt hpval]
    rw [hexp, ENNReal.rpow_one]
  have hlocalPointwise : ∀ t, 0 < t →
      eLpNorm (fun x : PParabolic.Space n => ψ.val (x, t)) p.q
          (volume.restrict
            (PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (2 * r))) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r * G t := by
    intro t ht
    have hsec : ContDiff ℝ (∞ : ℕ∞ω) (fun x : PParabolic.Space n => ψ.val (x, t)) :=
      hψsmooth.comp (contDiff_id.prodMk contDiff_const)
    have hcsec : HasCompactSupport (fun x : PParabolic.Space n => ψ.val (x, t)) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
        hψcompact t
    have hglobal := hlocal r hr (fun x => ψ.val (x, t)) hsec hcsec
    have hrestr : eLpNorm
        (PParabolic.FunctionSpaces.smoothSpatialGradient
          (fun x : PParabolic.Space n => ψ.val (x, t))) p.q
        (volume.restrict B) = eLpNorm
          (PParabolic.FunctionSpaces.smoothSpatialGradient
            (fun x : PParabolic.Space n => ψ.val (x, t))) p.q volume :=
      MeasureTheory.eLpNorm_restrict_eq_of_support_subset
        (p := p.q) (μ := volume) (hGradCont t).aestronglyMeasurable (hgradSupport t ht)
    calc
      eLpNorm (fun x : PParabolic.Space n => ψ.val (x, t)) p.q
          (volume.restrict
            (PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (2 * r))) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal r *
            eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient
              (fun x : PParabolic.Space n => ψ.val (x, t))) p.q volume := hglobal
      _ = (C : ℝ≥0∞) * ENNReal.ofReal r * G t := by
        rw [← hrestr, hGformula]
  have henergyIterated :
      (∫⁻ t in Ioi (0 : ℝ), G t ^ p.val ∂volume) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in B, E (x, t) ∂volume ∂volume := by
    apply lintegral_congr_ae
    filter_upwards with t
    exact hGpower t
  have henergy : (∫⁻ t in Ioi (0 : ℝ), G t ^ p.val ∂volume) ≤ 1 := by
    rw [henergyIterated, ← hTonelli]
    exact hEbound
  exact ⟨G, hGmeas, hlocalPointwise,
    fun t => (hGformula t).symm, henergy⟩

private theorem dual_ibp_product_derivative {n : ℕ}
    {V ψ : PParabolic.Space n × ℝ → ℝ}
    (hV : ContDiff ℝ (∞ : ℕ∞ω) V) (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (V * ψ) z =
      V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z +
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ z := by
  unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
  rw [fderiv_mul
    ((hV.differentiable (by norm_num)).differentiableAt)
    ((hψ.differentiable (by norm_num)).differentiableAt)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [mul_comm (ψ z) ((fderiv ℝ V z) (0, 1))]

private theorem dual_ibp_first_integrable
    {n : ℕ}
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContDiff ℝ (∞ : ℕ∞ω) V)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun z => V z *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z) volume := by
  have hψderiv_cont : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ) := by
    change Continuous (fun z => fderiv ℝ ψ z (0, 1))
    exact (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hψderiv_compact : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ) := by
    change HasCompactSupport (fun z => fderiv ℝ ψ z (0, 1))
    exact hψc.fderiv_apply ℝ (0, 1)
  have hfirst_cont : Continuous (fun z =>
      V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z) :=
    hV.continuous.mul hψderiv_cont
  have hfirst_compact : HasCompactSupport (fun z =>
      V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z) :=
    hψderiv_compact.mul_left
  have hfirst_global : Integrable (fun z =>
      V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z) volume :=
    hfirst_cont.integrable_of_hasCompactSupport hfirst_compact
  exact hfirst_global

private theorem dual_ibp_second_integrable
    {n : ℕ}
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContDiff ℝ (∞ : ℕ∞ω) V)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun z =>
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ z) volume := by
  have hVderiv_cont : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V) := by
    change Continuous (fun z => fderiv ℝ V z (0, 1))
    exact (hV.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsecond_cont : Continuous (fun z =>
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ z) :=
    hVderiv_cont.mul hψ.continuous
  have hsecond_compact : HasCompactSupport (fun z =>
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ z) :=
    hψc.mul_left
  exact hsecond_cont.integrable_of_hasCompactSupport hsecond_compact

private theorem dual_ibp_equality
    {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContDiff ℝ (∞ : ℕ∞ω) V)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hψc : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ PParabolic.GeneralReference.continuation D 0)
    (hfirst : Integrable (fun z => V z *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z)
        (volume.restrict (PParabolic.GeneralReference.continuation D 0)))
    (hsecond : Integrable (fun z =>
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ z)
        (volume.restrict (PParabolic.GeneralReference.continuation D 0))) :
    (∫ z in PParabolic.GeneralReference.continuation D 0,
      V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z ∂volume) =
      -(∫ z in PParabolic.GeneralReference.continuation D 0,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ z ∂volume) := by
  let q : PParabolic.Space n × ℝ → ℝ := V * ψ
  have hq_smooth : ContDiff ℝ 1 q := by
    dsimp [q]
    exact (hV.mul hψ).of_le (by norm_num)
  have hq_compact : HasCompactSupport q := by
    dsimp [q]
    exact hψc.mul_left
  have hq_support : tsupport q ⊆ PParabolic.GeneralReference.continuation D 0 := by
    change tsupport (V * ψ) ⊆ PParabolic.GeneralReference.continuation D 0
    exact tsupport_mul_subset_right.trans hψsupport
  have hq_zero :
      (∫ z in PParabolic.GeneralReference.continuation D 0,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z ∂volume) = 0 := by
    calc
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
          have hnot : z ∉ tsupport q := fun hmem => hz (hq_support hmem)
          change fderiv ℝ q z (0, 1) = 0
          rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot]
          simp)
      _ = 0 :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.integral_testTimeDerivative_eq_zero
          hq_smooth hq_compact
  have hsum_zero :
      (∫ z in PParabolic.GeneralReference.continuation D 0,
        (V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z) +
          (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ z)
          ∂volume) = 0 := by
    calc
      _ = ∫ z in PParabolic.GeneralReference.continuation D 0,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z ∂volume := by
            apply integral_congr_ae
            exact Eventually.of_forall fun z =>
              (dual_ibp_product_derivative hV hψ z).symm
      _ = 0 := hq_zero
  have hadd_zero :
      (∫ z in PParabolic.GeneralReference.continuation D 0,
        V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z ∂volume) +
      (∫ z in PParabolic.GeneralReference.continuation D 0,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ z ∂volume) = 0 := by
    calc
      _ = ∫ z in PParabolic.GeneralReference.continuation D 0,
          (V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z) +
            (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ z)
            ∂volume := (integral_add hfirst hsecond).symm
      _ = 0 := hsum_zero
  exact (eq_neg_iff_add_eq_zero).2 hadd_zero

/-- For the tensor fixed by
the construction, every literal normalized continuation dual test has both
time-pairing factors integrable on that continuation, and time integration
by parts holds there. -/

theorem integral_normalized_tensor_time_derivative {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∀ (r : ℝ), 0 < r → ∀ (H : Set (PParabolic.Space n)), IsCompact H →
      H ⊆ {x | PParabolic.spatialLength x ≤ r} →
      ∀ (R : ℝ), 2 * r < R → ∀ (S : ℝ), 0 < S →
      ∀ (f : {u : PParabolic.Space n → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
          tsupport u ⊆ Set.univ ∧ ∀ x ∈ H, 1 ≤ u x}),
      let v : PParabolic.Space n → ℝ :=
        PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
      let g : PParabolic.Space n → ℝ := fun x =>
        Real.smoothTransition (2 * v x - 1)
      let η : ℝ → ℝ := PParabolic.Analysis.Internal.clockIntervalCutoff S
      let V : PParabolic.Space n × ℝ → ℝ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η
      ∀ (D : PParabolic.GeneralReference.ReferenceDomain n),
        D.carrier = PParabolic.euclideanBall R →
        ∀ (ψ : {u : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
            tsupport u ⊆ PParabolic.GeneralReference.continuation D 0 ∧
            (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
              ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u z‖ ^
                p.val ∂volume) ≤ 1}),
        Integrable (fun z => V z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z)
            (volume.restrict (PParabolic.GeneralReference.continuation D 0)) ∧
        Integrable (fun z =>
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z)
            (volume.restrict (PParabolic.GeneralReference.continuation D 0)) ∧
        (∫ z in PParabolic.GeneralReference.continuation D 0,
          V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂volume) =
          -(∫ z in PParabolic.GeneralReference.continuation D 0,
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z ∂volume) := by
  obtain ⟨C, hC, hTensor⟩ := PParabolic.Capacity.Internal.exists_stationary_variational_tensor hn p hp hpn
  intro r hr H hH hHr R hR S hS f
  dsimp only
  let v : PParabolic.Space n → ℝ :=
    PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
  let g : PParabolic.Space n → ℝ := fun x => Real.smoothTransition (2 * v x - 1)
  let η : ℝ → ℝ := PParabolic.Analysis.Internal.clockIntervalCutoff S
  let V : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η
  have hV := hTensor r hr H hH hHr R hR S hS f
  have hV_smooth : ContDiff ℝ (∞ : ℕ∞ω) V := by
    simpa only [v, g, η, V] using hV.1
  intro D hD ψ
  have hfirst_global := dual_ibp_first_integrable V hV_smooth ψ.val
    ψ.property.1 ψ.property.2.1
  have hsecond_global := dual_ibp_second_integrable V hV_smooth ψ.val
    ψ.property.1 ψ.property.2.1
  have hfirst : Integrable (fun z => V z *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z)
        (volume.restrict (PParabolic.GeneralReference.continuation D 0)) :=
    hfirst_global.mono_measure (μ := volume.restrict
      (PParabolic.GeneralReference.continuation D 0)) (ν := volume)
      Measure.restrict_le_self
  have hsecond : Integrable (fun z =>
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z)
        (volume.restrict (PParabolic.GeneralReference.continuation D 0)) :=
    hsecond_global.mono_measure (μ := volume.restrict
      (PParabolic.GeneralReference.continuation D 0)) (ν := volume)
      Measure.restrict_le_self
  exact ⟨hfirst, hsecond,
    dual_ibp_equality D V hV_smooth ψ.val ψ.property.1 ψ.property.2.1
      ψ.property.2.2.1 hfirst hsecond⟩

/-- The absolute pairing with the
fixed tensor is bounded by its spatial `L^p'` factor norm, the radius, and the
clock scale, uniformly over normalized continuation tests. -/
theorem normalized_tensor_test_pairing_le {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℝ), 0 < r → ∀ (H : Set (PParabolic.Space n)), IsCompact H →
        H ⊆ {x | PParabolic.spatialLength x ≤ r} →
        ∀ (R : ℝ), 2 * r < R → ∀ (S : ℝ), 0 < S →
        ∀ (f : {u : PParabolic.Space n → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
            tsupport u ⊆ Set.univ ∧ ∀ x ∈ H, 1 ≤ u x}),
        let v : PParabolic.Space n → ℝ :=
          PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
        let g : PParabolic.Space n → ℝ := fun x =>
          Real.smoothTransition (2 * v x - 1)
        let η : ℝ → ℝ := PParabolic.Analysis.Internal.clockIntervalCutoff S
        let V : PParabolic.Space n × ℝ → ℝ :=
          PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η
        ∀ (D : PParabolic.GeneralReference.ReferenceDomain n),
          D.carrier = PParabolic.euclideanBall R →
          ∀ (ψ : {u : PParabolic.Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
              tsupport u ⊆ PParabolic.GeneralReference.continuation D 0 ∧
              (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
                ENNReal.ofReal
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u z‖ ^
                      p.val ∂volume) ≤ 1}),
          |∫ z in PParabolic.GeneralReference.continuation D 0,
              V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂volume| ≤
            C * r * (eLpNorm g p.dual.q volume).toReal *
              S ^ (1 / p.conjugate - 1) := by
  obtain ⟨Csp, hCsp, hSections⟩ :=
    PParabolic.Capacity.Internal.exists_normalized_test_slice_norm hn p hp hpn
  obtain ⟨Ctm, hCtm, hTime⟩ :=
    PParabolic.Analysis.Internal.exists_clock_interval_cutoff_bounds p.val hp
  let C : ℝ := (Csp : ℝ) * Ctm
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (by exact_mod_cast hCsp : 0 < (Csp : ℝ)) hCtm
  refine ⟨C, hC, ?_⟩
  obtain ⟨Ctensor, hCtensor, hTensor⟩ :=
    PParabolic.Capacity.Internal.exists_stationary_variational_tensor hn p hp hpn
  intro r hr H hH hHr R hR S hS f
  dsimp only
  let v : PParabolic.Space n → ℝ :=
    PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
  let g : PParabolic.Space n → ℝ := fun x => Real.smoothTransition (2 * v x - 1)
  let η : ℝ → ℝ := PParabolic.Analysis.Internal.clockIntervalCutoff S
  let V : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η
  obtain ⟨hg, hgc, hgsupp, hVnonneg, hVlower, hgsm, hgcomp, hgsupport,
      hgone, hgrange, hgEnergy, hgLp, hηsm, hηcomp, hηsupp, hηrange,
      hηone, hηenergy, hηderiv, hVenergy⟩ :=
    hTensor r hr H hH hHr R hR S hS f
  have hηsm' : ContDiff ℝ (⊤ : ℕ∞) η := by
    simpa only [η] using hηsm
  have hVsm : ContDiff ℝ (∞ : ℕ∞ω) V := by
    simpa only [v, g, η, V] using hg
  intro D hD ψ
  obtain ⟨G, hGmeas, hLocal, hGnorm, hGenergy⟩ :=
    hSections D R r hr hR hD ψ
  have hIBP :=
    PParabolic.Capacity.Internal.integral_normalized_tensor_time_derivative hn p hp hpn
      r hr H hH hHr R hR S hS f D hD ψ
  have hTimeData := hTime S hS
  have hηderivBound := hTimeData.2.2.2.2.2.2
  have hηderivBound' :
      eLpNorm (deriv η) p.dual.q (volume.restrict (Ioi (0 : ℝ))) ≤
        ENNReal.ofReal (Ctm * S ^ (1 / p.conjugate - 1)) := by
    simpa [η, PParabolic.Exponent.dual_q, PParabolic.Exponent.conjugate] using
      hηderivBound
  let Bsmall : Set (PParabolic.Space n) := PParabolic.euclideanBall (2 * r)
  let BR : Set (PParabolic.Space n) := D.carrier
  let Gnorm : ℝ≥0∞ := eLpNorm g p.dual.q volume
  let F : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z =>
    ‖g z.1‖ₑ * ‖deriv η z.2‖ₑ * ‖ψ.val z‖ₑ
  have hgsuppFunction : Function.support g ⊆ Bsmall := by
    intro x hx
    exact hgsupport (subset_tsupport _ hx)
  have hGnormRestrict :
      eLpNorm g p.dual.q (volume.restrict Bsmall) = Gnorm := by
    exact MeasureTheory.eLpNorm_restrict_eq_of_support_subset hgsm.continuous.aestronglyMeasurable hgsuppFunction
  have hBall :
      PParabolic.FunctionSpaces.quantitativePhysicalBall 0 (2 * r) = Bsmall := by
    simp only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero,
      Bsmall]
  have hGnormFinite : Gnorm ≠ (⊤ : ℝ≥0∞) := by
    dsimp [Gnorm]
    exact (hgsm.continuous.memLp_of_hasCompactSupport hgcomp).eLpNorm_ne_top
  have hGpos : 0 ≤ Gnorm.toReal := ENNReal.toReal_nonneg
  have hψsmooth := ψ.property.1
  have hFmeasGlobal : Measurable F := by
    have h1 : Measurable (fun z : PParabolic.Space n × ℝ => ‖g z.1‖ₑ) :=
      (hgsm.continuous.comp continuous_fst).enorm.measurable
    have h2 : Measurable (fun z : PParabolic.Space n × ℝ => ‖deriv η z.2‖ₑ) :=
      ((hηsm'.continuous_deriv (by norm_num)).comp continuous_snd).enorm.measurable
    have h3 : Measurable (fun z : PParabolic.Space n × ℝ => ‖ψ.val z‖ₑ) :=
      hψsmooth.continuous.enorm.measurable
    exact (h1.mul h2).mul h3
  have hFmeas : AEMeasurable F
      ((volume.prod volume).restrict (BR ×ˢ Ioi (0 : ℝ))) :=
    hFmeasGlobal.aemeasurable.mono_measure Measure.restrict_le_self
  have hTonelli :
      (∫⁻ z in BR ×ˢ Ioi (0 : ℝ), F z ∂volume) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in BR, F (x, t) ∂volume ∂volume := by
    change (∫⁻ z in BR ×ˢ Ioi (0 : ℝ), F z ∂(volume.prod volume)) = _
    exact MeasureTheory.setLIntegral_prod_symm F hFmeas
  have hlocalHolder (t : ℝ) (ht : 0 < t) :
      (∫⁻ x in Bsmall, ‖g x‖ₑ * ‖ψ.val (x, t)‖ₑ ∂volume) ≤
        Gnorm * ((Csp : ℝ≥0∞) * ENNReal.ofReal r * G t) := by
    have hgm : AEMeasurable (fun x : PParabolic.Space n => ‖g x‖ₑ)
        (volume.restrict Bsmall) :=
      hgsm.continuous.enorm.measurable.aemeasurable.mono_measure
        Measure.restrict_le_self
    have hψsection : Continuous (fun x : PParabolic.Space n => ψ.val (x, t)) :=
      hψsmooth.continuous.comp (continuous_id.prodMk continuous_const)
    have hψm : AEMeasurable (fun x : PParabolic.Space n => ‖ψ.val (x, t)‖ₑ)
        (volume.restrict Bsmall) :=
      hψsection.enorm.measurable.aemeasurable.mono_measure Measure.restrict_le_self
    have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (volume.restrict Bsmall) p.real_holder_conjugate.symm hgm hψm
    have hNormG :
        eLpNorm g (ENNReal.ofReal p.conjugate) (volume.restrict Bsmall) =
          (∫⁻ x in Bsmall, ‖g x‖ₑ ^ p.conjugate ∂volume) ^ (1 / p.conjugate) := by
      have hq0 : ENNReal.ofReal p.conjugate ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr p.real_holder_conjugate.symm.pos
      have hqtop : ENNReal.ofReal p.conjugate ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
      rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
        hgsm.continuous.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofReal p.real_holder_conjugate.symm.pos.le]
      rfl
    have hNormψ :
        eLpNorm (fun x : PParabolic.Space n => ψ.val (x, t)) (ENNReal.ofReal p.val)
            (volume.restrict Bsmall) =
          (∫⁻ x in Bsmall, ‖ψ.val (x, t)‖ₑ ^ p.val ∂volume) ^ (1 / p.val) := by
      have hq0 : ENNReal.ofReal p.val ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr p.pos
      have hqtop : ENNReal.ofReal p.val ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
      rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
        hψsection.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofReal p.pos.le]
    have hHolder' :
        (∫⁻ x in Bsmall, ‖g x‖ₑ * ‖ψ.val (x, t)‖ₑ ∂volume) ≤
          eLpNorm g p.dual.q (volume.restrict Bsmall) *
            eLpNorm (fun x : PParabolic.Space n => ψ.val (x, t)) p.q
              (volume.restrict Bsmall) := by
      calc
        _ ≤ (∫⁻ x in Bsmall, ‖g x‖ₑ ^ p.conjugate ∂volume) ^
              (1 / p.conjugate) *
            (∫⁻ x in Bsmall, ‖ψ.val (x, t)‖ₑ ^ p.val ∂volume) ^
              (1 / p.val) := hHolder
        _ = _ := by
          simpa only [PParabolic.Exponent.dual_q, PParabolic.Exponent.dual_val,
            PParabolic.Exponent.q] using
            (show
              (∫⁻ x in Bsmall, ‖g x‖ₑ ^ p.conjugate ∂volume) ^
                  (1 / p.conjugate) *
                (∫⁻ x in Bsmall, ‖ψ.val (x, t)‖ₑ ^ p.val ∂volume) ^
                  (1 / p.val) =
              eLpNorm g (ENNReal.ofReal p.conjugate) (volume.restrict Bsmall) *
                eLpNorm (fun x : PParabolic.Space n => ψ.val (x, t))
                  (ENNReal.ofReal p.val) (volume.restrict Bsmall) by
                rw [← hNormG, ← hNormψ])
    have hlocal' := hLocal t ht
    rw [hBall] at hlocal'
    calc
      _ ≤ eLpNorm g p.dual.q (volume.restrict Bsmall) *
          eLpNorm (fun x : PParabolic.Space n => ψ.val (x, t)) p.q
            (volume.restrict Bsmall) := hHolder'
      _ ≤ Gnorm * ((Csp : ℝ≥0∞) * ENNReal.ofReal r * G t) := by
        rw [hGnormRestrict]
        exact mul_le_mul_of_nonneg_left hlocal' bot_le
  have hsectionSupport (t : ℝ) :
      Function.support (fun x : PParabolic.Space n => F (x, t)) ⊆ Bsmall := by
    intro x hx
    by_contra hxsmall
    have hgzero : g x = 0 := by
      by_contra hgnz
      exact hxsmall (hgsupport (subset_tsupport _ hgnz))
    exact hx (by simp [F, hgzero])
  have hspacePoint (t : ℝ) (ht : 0 < t) :
      (∫⁻ x in BR, F (x, t) ∂volume) ≤
        ((Csp : ℝ≥0∞) * ENNReal.ofReal r * Gnorm) *
          (G t * ‖deriv η t‖ₑ) := by
    have hfull := setLIntegral_le_lintegral (μ := volume) BR (fun x => F (x, t))
    have hreduce :
        (∫⁻ x, F (x, t) ∂volume) = ∫⁻ x in Bsmall, F (x, t) ∂volume :=
      (setLIntegral_eq_of_support_subset (hsectionSupport t)).symm
    have hconstMeas : Measurable
        (fun x : PParabolic.Space n => ‖g x‖ₑ * ‖ψ.val (x, t)‖ₑ) := by
      exact (hgsm.continuous.enorm.measurable).mul
        ((hψsmooth.continuous.comp (continuous_id.prodMk continuous_const)).enorm.measurable)
    have hconst : AEMeasurable
        (fun x : PParabolic.Space n => ‖g x‖ₑ * ‖ψ.val (x, t)‖ₑ)
        (volume.restrict Bsmall) :=
      hconstMeas.aemeasurable.mono_measure Measure.restrict_le_self
    have hfactor :
        (∫⁻ x in Bsmall, F (x, t) ∂volume) =
          (∫⁻ x in Bsmall, ‖g x‖ₑ * ‖ψ.val (x, t)‖ₑ ∂volume) *
            ‖deriv η t‖ₑ := by
      simpa only [F, mul_assoc, mul_left_comm, mul_comm] using
        (MeasureTheory.lintegral_mul_const'' (μ := volume.restrict Bsmall)
          (‖deriv η t‖ₑ)
          (f := fun x : PParabolic.Space n => ‖g x‖ₑ * ‖ψ.val (x, t)‖ₑ)
          hconst)
    calc
      _ ≤ ∫⁻ x, F (x, t) ∂volume := hfull
      _ = ∫⁻ x in Bsmall, F (x, t) ∂volume := hreduce
      _ ≤ (Gnorm * ((Csp : ℝ≥0∞) * ENNReal.ofReal r * G t)) *
            ‖deriv η t‖ₑ := by
          rw [hfactor]
          exact mul_le_mul_of_nonneg_right (hlocalHolder t ht) bot_le
      _ = ((Csp : ℝ≥0∞) * ENNReal.ofReal r * Gnorm) *
            (G t * ‖deriv η t‖ₑ) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
  have hderivNormMeas : Measurable (fun t : ℝ => ‖deriv η t‖ₑ) :=
    (hηsm'.continuous_deriv (by norm_num)).enorm.measurable
  have htimeHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq
    (volume.restrict (Ioi (0 : ℝ))) p.real_holder_conjugate
    (hGmeas.aemeasurable.mono_measure Measure.restrict_le_self)
    (hderivNormMeas.aemeasurable.mono_measure Measure.restrict_le_self)
  have hGpower :
      (∫⁻ t in Ioi (0 : ℝ), G t ^ p.val ∂volume) ^ (1 / p.val) ≤ 1 := by
    calc
      _ ≤ (1 : ℝ≥0∞) ^ (1 / p.val) :=
        ENNReal.rpow_le_rpow hGenergy (le_of_lt (one_div_pos.mpr p.pos))
      _ = 1 := by simp
  have htimeNorm :
      (∫⁻ t in Ioi (0 : ℝ), ‖deriv η t‖ₑ ^ p.conjugate ∂volume) ^
          (1 / p.conjugate) =
        eLpNorm (deriv η) p.dual.q (volume.restrict (Ioi (0 : ℝ))) := by
    symm
    change eLpNorm (deriv η) (ENNReal.ofReal p.conjugate)
      (volume.restrict (Ioi (0 : ℝ))) = _
    have hq0 : ENNReal.ofReal p.conjugate ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr p.real_holder_conjugate.symm.pos
    have hqtop : ENNReal.ofReal p.conjugate ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
      (hηsm'.continuous_deriv (by simp)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal p.real_holder_conjugate.symm.pos.le]
  have htimePair :
      (∫⁻ t in Ioi (0 : ℝ), G t * ‖deriv η t‖ₑ ∂volume) ≤
        ENNReal.ofReal (Ctm * S ^ (1 / p.conjugate - 1)) := by
    calc
      _ ≤ (∫⁻ t in Ioi (0 : ℝ), G t ^ p.val ∂volume) ^ (1 / p.val) *
          (∫⁻ t in Ioi (0 : ℝ), ‖deriv η t‖ₑ ^ p.conjugate ∂volume) ^
            (1 / p.conjugate) := htimeHolder
      _ ≤ 1 * eLpNorm (deriv η) p.dual.q
            (volume.restrict (Ioi (0 : ℝ))) := by
          rw [htimeNorm]
          exact mul_le_mul hGpower le_rfl bot_le bot_le
      _ ≤ ENNReal.ofReal (Ctm * S ^ (1 / p.conjugate - 1)) := by
          simpa only [one_mul] using hηderivBound'
  have houterMeas : AEMeasurable
      (fun t : ℝ => G t * ‖deriv η t‖ₑ) (volume.restrict (Ioi (0 : ℝ))) := by
    exact (hGmeas.mul hderivNormMeas).aemeasurable.mono_measure
      Measure.restrict_le_self
  have houter :
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in BR, F (x, t) ∂volume ∂volume) ≤
        ((Csp : ℝ≥0∞) * ENNReal.ofReal r * Gnorm) *
          ENNReal.ofReal (Ctm * S ^ (1 / p.conjugate - 1)) := by
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ),
            (((Csp : ℝ≥0∞) * ENNReal.ofReal r * Gnorm) *
              (G t * ‖deriv η t‖ₑ)) ∂volume := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hspacePoint t ht
      _ = ((Csp : ℝ≥0∞) * ENNReal.ofReal r * Gnorm) *
            (∫⁻ t in Ioi (0 : ℝ), G t * ‖deriv η t‖ₑ ∂volume) := by
          simpa only [mul_assoc] using
            (MeasureTheory.lintegral_const_mul''
              ((Csp : ℝ≥0∞) * ENNReal.ofReal r * Gnorm)
              houterMeas)
      _ ≤ ((Csp : ℝ≥0∞) * ENNReal.ofReal r * Gnorm) *
            ENNReal.ofReal (Ctm * S ^ (1 / p.conjugate - 1)) :=
          mul_le_mul_of_nonneg_left htimePair bot_le
  have hlintegralBound :
      (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
        ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z‖ₑ
          ∂volume) ≤
        ENNReal.ofReal (C * r * S ^ (1 / p.conjugate - 1)) * Gnorm := by
    change (∫⁻ z in BR ×ˢ Ioi (0 : ℝ),
      ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z‖ₑ
        ∂volume) ≤ _
    have hFidentity (z : PParabolic.Space n × ℝ) :
        F z =
          ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z‖ₑ := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative
        (by simpa only [g] using hgsm) hηsm' z]
      simp [F, v, g, η, mul_assoc, mul_comm]
    calc
      _ = ∫⁻ z in BR ×ˢ Ioi (0 : ℝ), F z ∂volume := by
          apply setLIntegral_congr_fun
          · exact D.geometry.1.measurableSet.prod measurableSet_Ioi
          · intro z hz
            exact (hFidentity z).symm
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in BR, F (x, t) ∂volume ∂volume := hTonelli
      _ ≤ ((Csp : ℝ≥0∞) * ENNReal.ofReal r * Gnorm) *
            ENNReal.ofReal (Ctm * S ^ (1 / p.conjugate - 1)) := houter
      _ = ENNReal.ofReal (C * r * S ^ (1 / p.conjugate - 1)) * Gnorm := by
          have hCspCast : (Csp : ℝ≥0∞) = ENNReal.ofReal (Csp : ℝ) := by simp
          have hCspNonneg : 0 ≤ (Csp : ℝ) := NNReal.coe_nonneg Csp
          have hCspRNonneg : 0 ≤ (Csp : ℝ) * r := mul_nonneg hCspNonneg hr.le
          have hproduct :
              (Csp : ℝ≥0∞) * ENNReal.ofReal r * Gnorm *
                  ENNReal.ofReal (Ctm * S ^ (1 / p.conjugate - 1)) =
                ENNReal.ofReal ((Csp : ℝ) * r * (Ctm * S ^ (1 / p.conjugate - 1))) *
                  Gnorm := by
            rw [hCspCast]
            calc
              _ = (ENNReal.ofReal (Csp : ℝ) * ENNReal.ofReal r *
                    ENNReal.ofReal (Ctm * S ^ (1 / p.conjugate - 1))) * Gnorm := by ac_rfl
              _ = _ := by
                rw [← ENNReal.ofReal_mul hCspNonneg,
                  ← ENNReal.ofReal_mul hCspRNonneg]
          rw [hproduct]
          congr 1
          dsimp [C]
          ac_rfl
  have hpairBound :
      |∫ z in PParabolic.GeneralReference.continuation D 0,
        V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂volume| ≤
        C * r * Gnorm.toReal * S ^ (1 / p.conjugate - 1) := by
    have hAbs :
        |∫ z in PParabolic.GeneralReference.continuation D 0,
          V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂volume| ≤
          ∫ z in PParabolic.GeneralReference.continuation D 0,
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z|
              ∂volume := by
      calc
        _ = |-(∫ z in PParabolic.GeneralReference.continuation D 0,
              PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z
                ∂volume)| := by rw [hIBP.2.2]
        _ = _ := by simp only [abs_neg]
        _ ≤ _ := abs_integral_le_integral_abs
    have hAbsEq' :
        (∫ z in PParabolic.GeneralReference.continuation D 0,
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z|
            ∂volume) =
          ENNReal.toReal
            (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
              ENNReal.ofReal
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z|
                ∂volume) := by
      apply integral_eq_lintegral_of_nonneg_ae
      · filter_upwards [] with z
        exact abs_nonneg _
      · exact hIBP.2.1.abs.aestronglyMeasurable
    have hAbsEq :
        (∫ z in PParabolic.GeneralReference.continuation D 0,
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z|
            ∂volume) =
          ENNReal.toReal
            (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
              ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z‖ₑ
                ∂volume) := by
      rw [hAbsEq']
      congr 1
      apply lintegral_congr_ae
      filter_upwards with z
      exact (Real.enorm_eq_ofReal_abs _).symm
    have hboundReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGnormFinite) hlintegralBound
    have hCpos : 0 < C * r * S ^ (1 / p.conjugate - 1) := by
      exact mul_pos (mul_pos hC hr) (Real.rpow_pos_of_pos hS _)
    have htoRealRight :
        (ENNReal.ofReal (C * r * S ^ (1 / p.conjugate - 1)) * Gnorm).toReal =
          C * r * S ^ (1 / p.conjugate - 1) * Gnorm.toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCpos.le]
    calc
      _ ≤ ∫ z in PParabolic.GeneralReference.continuation D 0,
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative V z * ψ.val z|
              ∂volume := hAbs
      _ = _ := hAbsEq
      _ ≤ (ENNReal.ofReal (C * r * S ^ (1 / p.conjugate - 1)) * Gnorm).toReal :=
        hboundReal
      _ = C * r * Gnorm.toReal * S ^ (1 / p.conjugate - 1) := by
        rw [htoRealRight]
        dsimp [C]
        ac_rfl
  simpa only [Gnorm] using hpairBound

/-- When `r ^ p.val ≤ S`, the owned
tensor's normalized dual supremum satisfies both uniform powered cost bounds,
including when the elliptic competitor has zero energy. -/
theorem normalized_tensor_dual_cost_le {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℝ), 0 < r →
      ∀ (H : Set (PParabolic.Space n)), IsCompact H →
        H ⊆ {x | PParabolic.spatialLength x ≤ r} →
      ∀ (R : ℝ), 2 * r < R →
      ∀ (S : ℝ), 0 < S → r ^ p.val ≤ S →
      ∀ (f : {u : PParabolic.Space n → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
          tsupport u ⊆ Set.univ ∧ ∀ x ∈ H, 1 ≤ u x}),
      let v : PParabolic.Space n → ℝ :=
        PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
      let g : PParabolic.Space n → ℝ := fun x => Real.smoothTransition (2 * v x - 1)
      let η : ℝ → ℝ := PParabolic.Analysis.Internal.clockIntervalCutoff S
      let V : PParabolic.Space n × ℝ → ℝ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η
      ∀ (D : PParabolic.GeneralReference.ReferenceDomain n),
        D.carrier = PParabolic.euclideanBall R →
        (⨆ ψ : {u : PParabolic.Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
              tsupport u ⊆ PParabolic.GeneralReference.continuation D 0 ∧
              (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
                ENNReal.ofReal
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u z‖ ^
                      p.val ∂volume) ≤ 1},
          ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D 0,
            V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂volume|) ^
            p.dual.val ≤
          ENNReal.ofReal (C * S * (r ^ p.val / S) ^ p.conjugate *
            PParabolic.GeneralReference.smoothSpatialEnergy p f.val) ∧
        (⨆ ψ : {u : PParabolic.Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
              tsupport u ⊆ PParabolic.GeneralReference.continuation D 0 ∧
              (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
                ENNReal.ofReal
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u z‖ ^
                      p.val ∂volume) ≤ 1},
          ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D 0,
            V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂volume|) ^
            p.dual.val ≤
          ENNReal.ofReal (C * S *
            PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by
  obtain ⟨Cpair, hCpair, hpair⟩ :=
    PParabolic.Capacity.Internal.normalized_tensor_test_pairing_le hn p hp hpn
  obtain ⟨Cthreshold, hCthreshold, hthreshold⟩ :=
    PParabolic.GeneralReference.exists_thresholded_elliptic_capacity_test hn p hp hpn
  let q : ℝ := p.conjugate
  let C : ℝ := Cpair ^ q * Cthreshold
  have hq : 0 < q := by
    dsimp [q, PParabolic.Exponent.conjugate]
    exact div_pos p.pos (by linarith)
  have hqne : q ≠ 0 := hq.ne'
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro r hr H hH hHr R hR S hS hRS f
  dsimp only
  let v : PParabolic.Space n → ℝ :=
    PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
  let g : PParabolic.Space n → ℝ := fun x => Real.smoothTransition (2 * v x - 1)
  let η : ℝ → ℝ := PParabolic.Analysis.Internal.clockIntervalCutoff S
  let V : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η
  obtain ⟨hg, hgc, hgsupp, hgone, hgrange, hgenergy, hglp⟩ :=
    hthreshold r hr H hH hHr f
  let N : ℝ := lpNorm g p.dual.q volume
  have hNnonneg : 0 ≤ N := by
    exact lpNorm_nonneg
  have hNformula : N = (∫ x, |g x| ^ q ∂volume) ^ q⁻¹ := by
    dsimp [N]
    have h := lpNorm_eq_integral_norm_rpow_toReal
      (p := p.dual.q) (μ := volume) (f := g) p.dual.q_ne_zero
      p.dual.q_lt_top.ne (hg.continuous.aestronglyMeasurable)
    simpa only [PParabolic.Exponent.dual_q, ENNReal.toReal_ofReal hq.le,
      q, Real.norm_eq_abs] using h
  have hqnonneg : 0 ≤ q := hq.le
  have hIntegralNonneg : 0 ≤ ∫ x, |g x| ^ q ∂volume := by
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun x =>
      Real.rpow_nonneg (abs_nonneg (g x)) q)
  have hNpow : N ^ q ≤ Cthreshold * r ^ p.val *
      PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
    calc
      N ^ q = ((∫ x, |g x| ^ q ∂volume) ^ q⁻¹) ^ q := by rw [hNformula]
      _ = (∫ x, |g x| ^ q ∂volume) ^ (q⁻¹ * q) := by
            rw [← Real.rpow_mul hIntegralNonneg]
      _ = ∫ x, |g x| ^ q ∂volume := by
            rw [inv_mul_cancel₀ hqne, Real.rpow_one]
      _ ≤ Cthreshold * r ^ p.val *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
            simpa [q, PParabolic.Exponent.conjugate, g, v] using hglp
  have hNtoReal : (eLpNorm g p.dual.q volume).toReal = N := by
    simpa [N] using (MeasureTheory.toReal_eLpNorm
      (μ := volume) (f := g))
  have hBnonneg (r S : ℝ) (hr : 0 < r) (hS : 0 < S) :
      0 ≤ Cpair * r * N * S ^ (q⁻¹ - 1) := by
    positivity
  have hBpow :
      (Cpair * r * N * S ^ (q⁻¹ - 1)) ^ q ≤
        C * S * (r ^ p.val / S) ^ q *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
    have hCpairne : Cpair ≠ 0 := ne_of_gt hCpair
    have hRpow : r ^ q * r ^ p.val = r ^ (q + p.val) := by
      rw [← Real.rpow_add hr]
    have hExponent : q + p.val = p.val * q := by
      dsimp [q, PParabolic.Exponent.conjugate]
      field_simp [show p.val - 1 ≠ 0 by linarith]
      ring
    have hSexp : (q⁻¹ - 1) * q = 1 - q := by
      field_simp
    have hratio :
        r ^ (p.val * q) * S ^ (1 - q) =
          S * (r ^ p.val / S) ^ q := by
      rw [Real.rpow_mul hr.le p.val q, Real.rpow_sub hS 1 q]
      rw [Real.rpow_one]
      rw [Real.div_rpow (Real.rpow_nonneg hr.le _) hS.le]
      have hSq : S ^ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hS q)
      field_simp [hS.ne', hSq]
    dsimp [C]
    calc
      (Cpair * r * N * S ^ (q⁻¹ - 1)) ^ q =
          Cpair ^ q * r ^ q * N ^ q * S ^ ((q⁻¹ - 1) * q) := by
            rw [show Cpair * r * N * S ^ (q⁻¹ - 1) =
                ((Cpair * r) * N) * S ^ (q⁻¹ - 1) by ring]
            rw [Real.mul_rpow (mul_nonneg (mul_nonneg (le_of_lt hCpair) hr.le)
              hNnonneg) (Real.rpow_nonneg hS.le _)]
            rw [Real.mul_rpow (mul_nonneg (le_of_lt hCpair) hr.le) hNnonneg]
            rw [Real.mul_rpow (le_of_lt hCpair) hr.le]
            rw [← Real.rpow_mul hS.le]
      _ ≤ Cpair ^ q * r ^ q *
          (Cthreshold * r ^ p.val *
            PParabolic.GeneralReference.smoothSpatialEnergy p f.val) *
          S ^ ((q⁻¹ - 1) * q) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hNpow
                (mul_nonneg (Real.rpow_nonneg (le_of_lt hCpair) _)
                  (Real.rpow_nonneg hr.le _)))
              (Real.rpow_nonneg hS.le _)
      _ = Cpair ^ q * Cthreshold *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val *
          (r ^ q * r ^ p.val * S ^ (1 - q)) := by
            rw [hSexp]
            ring
      _ = C * S * (r ^ p.val / S) ^ q *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
            rw [hRpow, hExponent, hratio]
            dsimp [C]
            ring
  intro D hD
  have hpairD := hpair r hr H hH hHr R hR S hS f D hD
  have hsupBase :
      (⨆ ψ : {u : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
            tsupport u ⊆ PParabolic.GeneralReference.continuation D 0 ∧
            (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
              ENNReal.ofReal
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u z‖ ^
                    p.val ∂volume) ≤ 1},
        ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D 0,
          V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂volume|) ≤
        ENNReal.ofReal (Cpair * r * N * S ^ (q⁻¹ - 1)) := by
    apply iSup_le
    intro ψ
    rw [← hNtoReal]
    apply ENNReal.ofReal_le_ofReal
    simpa [V, g, v, q] using hpairD ψ
  have hqposDual : 0 < p.dual.val := by
    simpa [PParabolic.Exponent.dual_val, q] using hq
  have hcost :
      (⨆ ψ : {u : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
            tsupport u ⊆ PParabolic.GeneralReference.continuation D 0 ∧
            (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
              ENNReal.ofReal
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u z‖ ^
                    p.val ∂volume) ≤ 1},
        ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D 0,
          V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂volume|) ^
        p.dual.val ≤
      ENNReal.ofReal (C * S * (r ^ p.val / S) ^ q *
        PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by
    calc
      _ ≤ ENNReal.ofReal (Cpair * r * N * S ^ (q⁻¹ - 1)) ^ p.dual.val :=
        ENNReal.rpow_le_rpow hsupBase (by positivity)
      _ = ENNReal.ofReal ((Cpair * r * N * S ^ (q⁻¹ - 1)) ^ q) := by
        rw [PParabolic.Exponent.dual_val, ← ENNReal.ofReal_rpow_of_nonneg
          (hBnonneg r S hr hS) hqnonneg]
      _ ≤ ENNReal.ofReal (C * S * (r ^ p.val / S) ^ q *
            PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by
        exact ENNReal.ofReal_le_ofReal hBpow
  have hratio : 0 ≤ (r ^ p.val / S) ∧ (r ^ p.val / S) ≤ 1 := by
    constructor
    · positivity
    · exact (div_le_one hS).2 hRS
  have hcost' :
      (⨆ ψ : {u : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
            tsupport u ⊆ PParabolic.GeneralReference.continuation D 0 ∧
            (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
              ENNReal.ofReal
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u z‖ ^
                    p.val ∂volume) ≤ 1},
        ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D 0,
          V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂volume|) ^
        p.dual.val ≤
      ENNReal.ofReal (C * S *
        PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by
    refine hcost.trans (ENNReal.ofReal_le_ofReal ?_)
    have hEr : 0 ≤ PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
      exact (PParabolic.GeneralReference.smooth_spatial_energy_lt_top_and_of_real_eq p f.val
        f.property.1 f.property.2.1).2.1
    have hCpS : 0 ≤ C * S := by positivity
    calc
      C * S * (r ^ p.val / S) ^ q *
          PParabolic.GeneralReference.smoothSpatialEnergy p f.val ≤
        C * S * 1 * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_one hratio.1 hratio.2 hqnonneg)
              hCpS) hEr
      _ = C * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by ring
  exact ⟨by simpa only [PParabolic.Exponent.dual_val, q] using hcost,
    by simpa only [PParabolic.Exponent.dual_val, q] using hcost'⟩


end PParabolic.Capacity.Internal

end
