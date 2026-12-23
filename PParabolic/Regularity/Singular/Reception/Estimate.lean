/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Reception.Flux.Cutoffs
public import PParabolic.Regularity.Singular.Reception.Flux.Identity
public import PParabolic.Regularity.Singular.Reception.Mass
public import PParabolic.Regularity.Singular.Reception.Annulus
import PParabolic.Regularity.Singular.Reception.Mass.Continuous
import PParabolic.Regularity.Singular.Reception.BeforeSource
import PParabolic.Regularity.Singular.Mass.Flux
import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
import PParabolic.Existence.Reaction.IntervalInvariance
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! Total singular forcing mass from the original data and a small canonical receiver. -/
public section
noncomputable section
open Wiener Wiener.LocalEnergy MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Reception.Singular
open Evolution
private theorem temporal_bound {n : ℕ} {B Kt : ℝ} (hB : 0 ≤ B) (hKt : 0 ≤ Kt)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ)
    (hUi : Integrable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)] u.interior t)
    (hnonneg : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ u t x)
    (hmass : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-17/4:ℝ) (-7/4) →
      (∫ x in PParabolic.euclideanBall 2, u t x) ≤ B)
    (φ : PParabolic.Space n → ℝ) (ζ : ℝ → ℝ)
    (hφ : Continuous φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hsφ : tsupport φ ⊆ PParabolic.euclideanBall (7/4))
    (hd : ∀ t, |deriv ζ t| ≤ Kt)
    (hdloc : ∀ t, deriv ζ t ≠ 0 → t ∈ Icc (-17/4:ℝ) (-7/4))
    (htemp : Integrable (fun y => U y * φ y.1 * deriv ζ y.2.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1)) :
    -(∫ y, U y * φ y.1 * deriv ζ y.2.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1) ≤ 6 * (B * Kt) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 64)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall 64).measure_lt_top.ne
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      -(∫ x, U (x,t) * φ x * deriv ζ t.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) ≤ B*Kt := by
    filter_upwards [hshare,hUi.prod_left_ae] with t ht hi
    by_cases hd0 : deriv ζ t.val = 0
    · simp only [hd0,mul_zero,integral_zero,neg_zero]
      exact mul_nonneg hB hKt
    have htI := hdloc t.val hd0
    have hiφ : Integrable (fun x => U (x,t)*φ x) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) :=
      hi.mul_bdd hφ.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hφ01 x).1]
        exact (hφ01 x).2)
    have hw : Integrable (u.interior t : PParabolic.Space n → ℝ) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) :=
      (Lp.memLp (u.interior t)).integrable (by norm_num)
    have hA0 : 0 ≤ ∫ x, U (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64) := by
      apply integral_nonneg_of_ae
      filter_upwards [ht,hnonneg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hu0
      rw [hx]
      exact mul_nonneg hu0 (hφ01 x).1
    have hA : (∫ x, U (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) ≤ B := by
      calc
        _ = ∫ x in PParabolic.euclideanBall 2, U (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64) := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => by
            apply hx
            have h := hsφ hmem
            change PParabolic.spatialLength x < 2
            change PParabolic.spatialLength x < 7/4 at h
            linarith only [h])
          rw [hφ0,mul_zero]
        _ ≤ ∫ x in PParabolic.euclideanBall 2, u.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64) := by
          apply integral_mono_ae hiφ.integrableOn hw.integrableOn
          filter_upwards [ae_restrict_of_ae ht,ae_restrict_of_ae (hnonneg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))]
            with x hx hu0
          rw [hx]
          exact mul_le_of_le_one_right hu0 (hφ01 x).2
        _ = ∫ x in PParabolic.euclideanBall 2, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x := by
          change (∫ x, u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x
            ∂(volume.restrict (PParabolic.euclideanBall 64)).restrict (PParabolic.euclideanBall 2)) = _
          rw [Measure.restrict_restrict (PParabolic.Analysis.isOpen_euclideanBall 2).measurableSet,
            inter_eq_left.mpr (by
              intro x hx
              change PParabolic.spatialLength x < 64
              change PParabolic.spatialLength x < 2 at hx
              linarith only [hx])]
        _ ≤ B := hmass (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) htI
    rw [integral_mul_const]
    calc
      _ = (∫ x, U (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) * (-deriv ζ t.val) := by ring
      _ ≤ (∫ x, U (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) * Kt :=
        mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hd t.val)) hA0
      _ ≤ B*Kt := mul_le_mul_of_nonneg_right hA hKt
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1
  let I : Set (PParabolic.FunctionSpaces.Evolution.Time (-5) 1) :=
    Subtype.val ⁻¹' Icc (-17/4:ℝ) (-7/4)
  have hI : MeasurableSet I := measurableSet_Icc.preimage measurable_subtype_coe
  have htime : ν.real I ≤ (5/2:ℝ) := by
    rw [Measure.real, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ hI]
    have hvol : volume (Icc (-17/4:ℝ) (-7/4)) = ENNReal.ofReal (5/2) := by
      rw [Real.volume_Icc]
      norm_num
    have hle : volume (Subtype.val '' I) ≤ ENNReal.ofReal (5/2) := by
      rw [← hvol]
      exact measure_mono (image_preimage_subset _ _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  calc
    _ = ∫ t, -(∫ x, U (x,t)*φ x*deriv ζ t.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64))
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1 := by
      exact (congrArg Neg.neg (integral_prod_symm _ htemp)).trans (integral_neg _).symm
    _ = ∫ t in I, -(∫ x, U (x,t)*φ x*deriv ζ t.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)) ∂ν := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      have hd0 : deriv ζ t.val = 0 := by
        by_contra hne
        exact ht (hdloc t.val hne)
      simp only [hd0,mul_zero,integral_zero,neg_zero]
    _ ≤ ∫ _t in I, B*Kt ∂ν :=
      integral_mono_ae htemp.integral_prod_right.neg.integrableOn (integrableOn_const (measure_ne_top ν I))
        (ae_restrict_of_ae hpoint)
    _ = ν.real I * (B*Kt) := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ 6*(B*Kt) := mul_le_mul_of_nonneg_right
      (htime.trans (by norm_num)) (mul_nonneg hB hKt)


private theorem localized_flux_bound {n : ℕ} (p : PParabolic.Exponent)
    {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → PParabolic.HilbertVec n}
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1))
    (hzero : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1,
      y.2.val ≤ (-33/8:ℝ) → G y = 0)
    {φ : PParabolic.Space n → ℝ} {ζ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hζ : Continuous ζ)
    (hζ01 : ∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1)
    (hsζ : tsupport ζ ⊆ Ioo (-17/4) (-29/16))
    (hgradloc : ∀ x, PParabolic.FunctionSpaces.smoothSpatialGradient φ x ≠ 0 → x ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n)
    {Kx E : ℝ} (hKx : 0 ≤ Kx)
    (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ≤ Kx)
    (henergy : (∫ y in {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 |
        y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n ∧ y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerTime},
      ‖G y‖^p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1) ≤ E) :
    |∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1| ≤
      Kx * E^((p.val-1)/p.val) *
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) 64) (-5) 1).real univ ^ (1/p.val) := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) 64) (-5) 1
  let S := {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 |
    y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus n ∧ y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.innerTime}
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 64)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall 64).measure_lt_top.ne
  let : IsFiniteMeasure μ := by dsimp only [μ,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]; infer_instance
  have hloc : (∫ y in S, inner ℝ (PParabolic.Equation.pFlux p (G y))
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val ∂μ) =
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hzero] with y hy hout
    by_cases hgrad0 : PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1 = 0
    · rw [hgrad0,inner_zero_right,zero_mul]
    by_cases hζ0 : ζ y.2.val = 0
    · rw [hζ0,mul_zero]
    have ht := hsζ (subset_tsupport ζ hζ0)
    have hlow : y.2.val ≤ (-33/8:ℝ) := by
      by_contra hlt
      apply hout
      exact ⟨hgradloc y.1 hgrad0,not_le.mp hlt,ht.2⟩
    rw [hy hlow,PParabolic.Equation.Internal.pFlux_zero,inner_zero_left,zero_mul]
  have htest : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 => ζ y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)
      (μ.restrict S) :=
    ((hζ.comp (continuous_subtype_val.comp continuous_snd)).smul
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hφ.of_le (by norm_num))).comp
        continuous_fst)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂μ.restrict S, ‖ζ y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1‖ ≤ Kx := by
    filter_upwards with y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hζ01 y.2.val).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hζ01 y.2.val).2).trans (hgrad y.1)
  have hh := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_flux_holder p
    (hG.mono_measure Measure.restrict_le_self) htest hKx hbound
  have heq : (∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (ζ y.2.val • PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)
      ∂μ.restrict S) =
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val ∂μ.restrict S := by
    apply integral_congr_ae
    filter_upwards with y
    rw [inner_smul_right,mul_comm]
  rw [heq,hloc] at hh
  have hα : 0 ≤ (p.val-1)/p.val := div_nonneg (sub_pos.mpr p.one_lt).le p.pos.le
  have hI0 : 0 ≤ ∫ y in S, ‖G y‖^p.val ∂μ :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hμ : (μ.restrict S).real univ ≤ μ.real univ := by
    simp only [Measure.real,Measure.restrict_apply_univ]
    exact ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ S))
  calc
    _ ≤ Kx * (∫ y in S, ‖G y‖^p.val ∂μ)^((p.val-1)/p.val) *
        (μ.restrict S).real univ^(1/p.val) := hh
    _ ≤ Kx * E^((p.val-1)/p.val) * μ.real univ^(1/p.val) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hI0 henergy hα) hKx)
        (Real.rpow_le_rpow (measureReal_nonneg) hμ (one_div_nonneg.mpr p.pos.le))
        (Real.rpow_nonneg (measureReal_nonneg) _) (mul_nonneg hKx (Real.rpow_nonneg
          (hI0.trans henergy) _))

private theorem zero_before_to_zero_le {n : ℕ}
    {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → PParabolic.HilbertVec n}
    (hzero : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1,
      y.2.val < (-33/8:ℝ) → G y = 0) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1,
      y.2.val ≤ (-33/8:ℝ) → G y = 0 := by
  have hne : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1, t.val ≠ (-33/8:ℝ) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) (-33/8:ℝ)))
  have hneprod : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) 64) (-5) 1,
      y.2.val ≠ (-33/8:ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae hne
  filter_upwards [hzero,hneprod] with y hy hne ht
  exact hy (lt_of_le_of_ne ht hne)

private theorem exists_total_forcing_mass_constant (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hpHigh : p.val < 2) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
    ∀ (Mu Mf : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        (by norm_num : (-5:ℝ)<1) 0 (fun x t _ => f (x,t.val)) u →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ u t x ∧ u t x ≤ Mu) →
      AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1, 0 ≤ f y ∧ f y ≤ Mf) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
        ¬ (PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2 ∈ Icc (-33/8:ℝ) (-15/8)) → f y = 0) →
    ∀ (U : PParabolic.Space n × ℝ → ℝ),
      AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)] u.interior t) →
    ∀ (η : ℝ) (hη : 0 < η ∧ η < 1/4),
      (∃ (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall 2),
        PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) U
          ⟨(x,-η), ⟨by
            change PParabolic.spatialLength x < 64
            have h := hx
            change PParabolic.spatialLength x < 2 at h
            linarith only [h], by
            constructor <;> linarith only [hη.1,hη.2]⟩⟩ < (c : EReal)) →
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) ≤ C := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 64)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall 64).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) 64) (-5) 1) := by
    unfold PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
    infer_instance
  have hp := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  obtain ⟨m0,c,hm0,hc,hc1,hmass⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_earlier_mass_constants n hn p hpLow _hpHigh
  obtain ⟨Ch,hCh,hheight⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_annular_height_constant n hn p hpLow _hpHigh
  obtain ⟨Ce,hCe,henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Annular.exists_annular_gradient_energy_constant n hn p hp
  obtain ⟨φ,ζ,Kx,Kt,hKx,hKt,hφ,hcφ,hsφ,hφ01,hφ1,hgrad,hgradloc,
    hζ,hcζ,hsζ,hζ01,hζ1,hderiv,hderivloc⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_flux_cutoffs n
  let M := Ch*(m0^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1)
  let E := Ce*(M^p.val+M^2)
  let V := (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) 64) (-5) 1).real univ
  let J := 6*(m0*Kt)+Kx*E^((p.val-1)/p.val)*V^(1/p.val)
  have hM : 0 ≤ M := mul_nonneg hCh.le
    (add_nonneg (Real.rpow_nonneg hm0.le _) zero_le_one)
  have hE : 0 ≤ E := mul_nonneg hCe.le
    (add_nonneg (Real.rpow_nonneg hM _) (sq_nonneg M))
  have hJ : 0 ≤ J := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hm0.le hKt.le))
    (mul_nonneg (mul_nonneg hKx.le (Real.rpow_nonneg hE _))
      (Real.rpow_nonneg measureReal_nonneg _))
  refine ⟨c,J+1,hc,hc1,add_pos_of_nonneg_of_pos hJ zero_lt_one,?_⟩
  intro Mu Mf f u hu hub hf hfb hsupport U hU hshare η hη hreceiver
  have hrec : ∃ y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) (-5) 1,
      y.val.1 ∈ PParabolic.euclideanBall 2 ∧ y.val.2 = -η ∧
      PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) U y < (c:EReal) := by
    rcases hreceiver with ⟨x,hx,hrecv⟩
    refine ⟨⟨(x,-η),?_,?_⟩,hx,rfl,?_⟩
    · change PParabolic.spatialLength x < 64
      have h : PParabolic.spatialLength x < 2 := hx
      linarith only [h]
    · constructor <;> linarith only [hη.1,hη.2]
    · exact hrecv
  have hB := hmass Mf Mu f u U hf hfb hsupport hu hub hU hshare η hη.1 hη.2 hrec
  have hBI : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      t.val ∈ Icc (-17/4:ℝ) (-7/4) → (∫ x in PParabolic.euclideanBall 2, u t x) ≤ m0 := by
    intro t ht
    apply hB t
    constructor <;> linarith only [ht.1,ht.2]
  obtain ⟨z,d,hw⟩ := hu.2
  let zs := fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
      (PParabolic.Analysis.isBounded_euclideanBall 64) hp u zs d := hw.toFullEnergyWitness hp
  let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ := fun y => f (y.1,y.2.val)
  let Us : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ := fun y => U (y.1,y.2.val)
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
      (PParabolic.Analysis.isBounded_euclideanBall 64) hp F zs d := by
    filter_upwards [hw.2.2.2.2] with t ht
    intro v
    simpa only [zs,F,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v
  have hUs : AEStronglyMeasurable Us (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1) :=
    hU.comp_measurePreserving ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (-5) 1).measurable,
      PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure _ (-5) 1⟩
  have hF : AEStronglyMeasurable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1) :=
    hf.comp_measurePreserving ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (-5) 1).measurable,
      PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure _ (-5) 1⟩
  have hFb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1, |F y| ≤ |Mf| :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr
      (hfb.mono fun _ hy => (abs_of_nonneg hy.1).trans_le (hy.2.trans (le_abs_self Mf)))
  have hs : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1,
      ¬ (PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2.val ∈ Icc (-33/8) (-15/8)) → F y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hsupport
  have hrange := PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices (PParabolic.Analysis.isBounded_euclideanBall 64) u Mu hUs hshare
    (Eventually.of_forall fun t => hub (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hUb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1, |Us y| ≤ |Mu| :=
    hrange.mono fun _ hy => (abs_of_nonneg hy.1).trans_le (hy.2.trans (le_abs_self Mu))
  have hlocal := (hheight m0 hm0.le hp u zs d f Mu Mf hfull heq hub hf hfb hsupport hBI).2
    Us hUs hshare
  have hUD : PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n ⊆ PParabolic.euclideanBall 64 := by
    intro x hx
    change PParabolic.spatialLength x < 64
    linarith only [hx.2]
  have hsource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1,
      y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n → y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerTime → F y = 0 := by
    filter_upwards [hs] with y hy hx _
    apply hy
    intro hbox
    linarith only [hx.1,hbox.1]
  obtain ⟨a,ha,_hai,haenergy⟩ := henergy (PParabolic.euclideanBall 64) (PParabolic.Analysis.isOpen_euclideanBall 64)
    (PParabolic.Analysis.isBounded_euclideanBall 64) hUD (-5) 1 (by norm_num) (by norm_num)
    u zs d Us F |Mu| |Mf| hfull heq hUs hshare hUb hF hFb hsource M hM hlocal
  have hprefix : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1,
      y.2.val < (-33/8:ℝ) → F y = 0 := by
    filter_upwards [hs] with y hy ht
    apply hy
    intro hbox
    exact (not_lt_of_ge hbox.2.1) ht
  have haoriginal : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => a (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)] (z t).gradientLp := by
    simpa only [zs,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ha
  have hazero := PParabolic.Regularity.Internal.Reception.Singular.joint_gradient_zero_before_forcing hp (by norm_num : (-5:ℝ)< -33/8)
    (by norm_num : (-33/8:ℝ)<1) hw hu.1 hprefix (Lp.aestronglyMeasurable a) haoriginal
  have hazeroLE := zero_before_to_zero_le hazero
  have hsφD : tsupport φ ⊆ PParabolic.euclideanBall 64 := hsφ.trans (by
    intro x hx
    change PParabolic.spatialLength x < 64
    change PParabolic.spatialLength x < 7/4 at hx
    linarith only [hx])
  have hsζT : tsupport ζ ⊆ Ioo (-5:ℝ) 1 := hsζ.trans (by
    intro t ht
    constructor <;> linarith only [ht.1,ht.2])
  obtain ⟨htemp,hflux,hid⟩ := PParabolic.Regularity.Internal.Reception.Singular.forced_separable_test_identity hp |Mf| hfull heq hUs hshare
    hF hFb (Lp.memLp a) ha φ ζ hφ hcφ hsφD hζ hcζ hsζT
  have hweighted : (∫ y, F y*φ y.1*ζ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1) =
      ∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1 := by
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    by_cases hbox : PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2.val ∈ Icc (-33/8) (-15/8)
    · rw [hφ1 y.1 (by linarith only [hbox.1]),hζ1 y.2.val hbox.2,mul_one,mul_one]
    · rw [hy hbox,zero_mul,zero_mul]
  have hmassid : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) =
      -(∫ y, Us y*φ y.1*deriv ζ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1) +
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (a y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)*ζ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1 := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1 f]
    exact hweighted.symm.trans hid
  have hderivI : ∀ t, deriv ζ t ≠ 0 → t ∈ Icc (-17/4:ℝ) (-7/4) := by
    intro t ht
    rcases hderivloc t ht with ht | ht
    · constructor <;> linarith only [ht.1,ht.2]
    · constructor <;> linarith only [ht.1,ht.2]
  have hUi := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.full_raw_value_memLp hp hfull hUs hshare).integrable p.q_one_lt.le
  have htbound := temporal_bound hm0.le hKt.le u Us hUi hshare
    (fun t => (hub t).mono fun _ hx => hx.1) hBI φ ζ hφ.continuous hφ01 hsφ hderiv hderivI htemp
  have hfbound := localized_flux_bound p (Lp.memLp a) hazeroLE hφ hζ.continuous hζ01 hsζ
    hgradloc hKx.le hgrad haenergy
  calc
    _ = _ := hmassid
    _ ≤ 6*(m0*Kt)+Kx*E^((p.val-1)/p.val)*V^(1/p.val) :=
      add_le_add htbound ((le_abs_self _).trans hfbound)
    _ ≤ J+1 := le_add_of_nonneg_right zero_le_one

private theorem exists_total_forcing_mass_from_original_data (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hpHigh : p.val < 2) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
    ∀ (Mu Mf : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        (by norm_num : (-5:ℝ)<1) 0 (fun x t _ => f (x,t.val)) u →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ u t x ∧ u t x ≤ Mu) →
      AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1, 0 ≤ f y ∧ f y ≤ Mf) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
        ¬ (PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2 ∈ Icc (-33/8:ℝ) (-15/8)) → f y = 0) →
    ∃ (U : PParabolic.Space n × ℝ → ℝ),
      AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)] u.interior t) ∧
    ∀ (η : ℝ) (hη : 0 < η ∧ η < 1/4),
      (∃ (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall 2),
        PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) U
          ⟨(x,-η), ⟨by
            change PParabolic.spatialLength x < 64
            have h := hx
            change PParabolic.spatialLength x < 2 at h
            linarith only [h], by
            constructor <;> linarith only [hη.1,hη.2]⟩⟩ < (c : EReal)) →
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) ≤ C := by
  obtain ⟨c,C,hc,hc1,hC,hmain⟩ := exists_total_forcing_mass_constant n hn p hpLow _hpHigh
  refine ⟨c,C,hc,hc1,hC,?_⟩
  intro Mu Mf f u hu hub hf hfb hs
  have hp := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  obtain ⟨z,d,hw⟩ := hu.2
  let zs := fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
      (PParabolic.Analysis.isBounded_euclideanBall 64) hp u zs d := hw.toFullEnergyWitness hp
  obtain ⟨U,_G,hraw,hshare⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile
    (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64) zs hfull.1
  have hU := hraw.value_memLp.aestronglyMeasurable
  have hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)] u.interior t := by
    filter_upwards [hshare,hfull.2.2.1] with t ht hpt
    exact ht.1.trans hpt
  exact ⟨U,hU,hpath,fun η hη hrec => hmain Mu Mf f u hu hub hf hfb hs U hU hpath η hη hrec⟩

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.exists_total_forcing_mass_constant_of_continuous_source (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hpHigh : p.val < 2) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
    ∀ (Mu Mf : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        (by norm_num : (-5:ℝ)<1) 0 (fun x t _ => f (x,t.val)) u →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ u t x ∧ u t x ≤ Mu) →
      AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1, 0 ≤ f y ∧ f y ≤ Mf) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
        ¬ (PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2 ∈ Icc (-33/8:ℝ) (-15/8)) → f y = 0) →
    ∀ (U : PParabolic.Space n × ℝ → ℝ),
      AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)] u.interior t) →
      ContinuousOn U (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) →
    ∀ (η : ℝ) (_hη : 0 < η ∧ η < 1/4),
      (∃ x : PParabolic.Space n, x ∈ PParabolic.euclideanBall 2 ∧ U (x,-η) < c) →
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) ≤ C := by
  obtain ⟨c,C,hc,hc1,hC,hmain⟩ := Wiener.Reception.Singular.exists_total_forcing_mass_constant n hn p hpLow _hpHigh
  refine ⟨c,C,hc,hc1,hC,?_⟩
  intro Mu Mf f u hu hub hf hfb hs U hU hshare hcont η hη hreceiver
  apply hmain Mu Mf f u hu hub hf hfb hs U hU hshare η hη
  rcases hreceiver with ⟨x,hx,hsmall⟩
  refine ⟨x,hx,?_⟩
  rw [PParabolic.Regularity.Internal.Reception.Singular.canonicalLower_eq_of_continuous_source U hcont]
  exact EReal.coe_lt_coe_iff.mpr hsmall

/-- Step 2 of the proof of `lem:reception` for `p_c < p < 2`, in forward form (forthcoming revision
of arXiv:2610.26466, `eq:mass-from-averages`): for every `H ≥ 0` there is `C_H` such that, if the
spatial integral of `u` over `B_2` is at most `H` at every time of `[-17/4, -7/4]`, then the total
forcing mass is at most `C_H`. -/
theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.exists_total_forcing_mass_of_earlier_mass_bound (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hpHigh : p.val < 2) :
    ∀ (H : ℝ), 0 ≤ H → ∃ C : ℝ, 0 < C ∧
    ∀ (Mu Mf : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        (by norm_num : (-5:ℝ)<1) 0 (fun x t _ => f (x,t.val)) u →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ u t x ∧ u t x ≤ Mu) →
      AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1, 0 ≤ f y ∧ f y ≤ Mf) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1,
        ¬ (PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2 ∈ Icc (-33/8:ℝ) (-15/8)) → f y = 0) →
    ∀ (U : PParabolic.Space n × ℝ → ℝ),
      AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)] u.interior t) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1, t.val ∈ Icc (-17/4:ℝ) (-7/4) →
        (∫ x in PParabolic.euclideanBall 2, u t x) ≤ H) →
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) ≤ C := by
  intro H hH
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 64)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall 64).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) 64) (-5) 1) := by
    unfold PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
    infer_instance
  have hp := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  obtain ⟨Ch,hCh,hheight⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_annular_height_constant n hn p hpLow _hpHigh
  obtain ⟨Ce,hCe,henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Annular.exists_annular_gradient_energy_constant n hn p hp
  obtain ⟨φ,ζ,Kx,Kt,hKx,hKt,hφ,hcφ,hsφ,hφ01,hφ1,hgrad,hgradloc,
    hζ,hcζ,hsζ,hζ01,hζ1,hderiv,hderivloc⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_flux_cutoffs n
  let M := Ch*(H^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1)
  let E := Ce*(M^p.val+M^2)
  let V := (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) 64) (-5) 1).real univ
  let J := 6*(H*Kt)+Kx*E^((p.val-1)/p.val)*V^(1/p.val)
  have hM : 0 ≤ M := mul_nonneg hCh.le
    (add_nonneg (Real.rpow_nonneg hH _) zero_le_one)
  have hE : 0 ≤ E := mul_nonneg hCe.le
    (add_nonneg (Real.rpow_nonneg hM _) (sq_nonneg M))
  have hJ : 0 ≤ J := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hH hKt.le))
    (mul_nonneg (mul_nonneg hKx.le (Real.rpow_nonneg hE _))
      (Real.rpow_nonneg measureReal_nonneg _))
  refine ⟨J+1,add_pos_of_nonneg_of_pos hJ zero_lt_one,?_⟩
  intro Mu Mf f u hu hub hf hfb hsupport U hU hshare hB
  obtain ⟨z,d,hw⟩ := hu.2
  let zs := fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
      (PParabolic.Analysis.isBounded_euclideanBall 64) hp u zs d := hw.toFullEnergyWitness hp
  let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ := fun y => f (y.1,y.2.val)
  let Us : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (-5) 1 → ℝ := fun y => U (y.1,y.2.val)
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
      (PParabolic.Analysis.isBounded_euclideanBall 64) hp F zs d := by
    filter_upwards [hw.2.2.2.2] with t ht
    intro v
    simpa only [zs,F,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v
  have hUs : AEStronglyMeasurable Us (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1) :=
    hU.comp_measurePreserving ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (-5) 1).measurable,
      PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure _ (-5) 1⟩
  have hF : AEStronglyMeasurable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1) :=
    hf.comp_measurePreserving ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (-5) 1).measurable,
      PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure _ (-5) 1⟩
  have hFb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1, |F y| ≤ |Mf| :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr
      (hfb.mono fun _ hy => (abs_of_nonneg hy.1).trans_le (hy.2.trans (le_abs_self Mf)))
  have hs : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1,
      ¬ (PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2.val ∈ Icc (-33/8) (-15/8)) → F y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hsupport
  have hrange := PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices (PParabolic.Analysis.isBounded_euclideanBall 64) u Mu hUs hshare
    (Eventually.of_forall fun t => hub (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hUb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1, |Us y| ≤ |Mu| :=
    hrange.mono fun _ hy => (abs_of_nonneg hy.1).trans_le (hy.2.trans (le_abs_self Mu))
  have hlocal := (hheight H hH hp u zs d f Mu Mf hfull heq hub hf hfb hsupport hB).2
    Us hUs hshare
  have hUD : PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n ⊆ PParabolic.euclideanBall 64 := by
    intro x hx
    change PParabolic.spatialLength x < 64
    linarith only [hx.2]
  have hsource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1,
      y.1 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n → y.2.val ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerTime → F y = 0 := by
    filter_upwards [hs] with y hy hx _
    apply hy
    intro hbox
    linarith only [hx.1,hbox.1]
  obtain ⟨a,ha,_hai,haenergy⟩ := henergy (PParabolic.euclideanBall 64) (PParabolic.Analysis.isOpen_euclideanBall 64)
    (PParabolic.Analysis.isBounded_euclideanBall 64) hUD (-5) 1 (by norm_num) (by norm_num)
    u zs d Us F |Mu| |Mf| hfull heq hUs hshare hUb hF hFb hsource M hM hlocal
  have hprefix : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1,
      y.2.val < (-33/8:ℝ) → F y = 0 := by
    filter_upwards [hs] with y hy ht
    apply hy
    intro hbox
    exact (not_lt_of_ge hbox.2.1) ht
  have haoriginal : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => a (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)] (z t).gradientLp := by
    simpa only [zs,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ha
  have hazero := PParabolic.Regularity.Internal.Reception.Singular.joint_gradient_zero_before_forcing hp (by norm_num : (-5:ℝ)< -33/8)
    (by norm_num : (-33/8:ℝ)<1) hw hu.1 hprefix (Lp.aestronglyMeasurable a) haoriginal
  have hazeroLE := zero_before_to_zero_le hazero
  have hsφD : tsupport φ ⊆ PParabolic.euclideanBall 64 := hsφ.trans (by
    intro x hx
    change PParabolic.spatialLength x < 64
    change PParabolic.spatialLength x < 7/4 at hx
    linarith only [hx])
  have hsζT : tsupport ζ ⊆ Ioo (-5:ℝ) 1 := hsζ.trans (by
    intro t ht
    constructor <;> linarith only [ht.1,ht.2])
  obtain ⟨htemp,_hflux,hid⟩ := PParabolic.Regularity.Internal.Reception.Singular.forced_separable_test_identity hp |Mf| hfull heq hUs hshare
    hF hFb (Lp.memLp a) ha φ ζ hφ hcφ hsφD hζ hcζ hsζT
  have hweighted : (∫ y, F y*φ y.1*ζ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1) =
      ∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1 := by
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    by_cases hbox : PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧ y.2.val ∈ Icc (-33/8) (-15/8)
    · rw [hφ1 y.1 (by linarith only [hbox.1]),hζ1 y.2.val hbox.2,mul_one,mul_one]
    · rw [hy hbox,zero_mul,zero_mul]
  have hmassid : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) =
      -(∫ y, Us y*φ y.1*deriv ζ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1) +
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (a y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)*ζ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1 := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure (PParabolic.euclideanBall 64) (-5) 1 f]
    exact hweighted.symm.trans hid
  have hderivI : ∀ t, deriv ζ t ≠ 0 → t ∈ Icc (-17/4:ℝ) (-7/4) := by
    intro t ht
    rcases hderivloc t ht with ht | ht
    · constructor <;> linarith only [ht.1,ht.2]
    · constructor <;> linarith only [ht.1,ht.2]
  have hUi := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.full_raw_value_memLp hp hfull hUs hshare).integrable p.q_one_lt.le
  have htbound := temporal_bound hH hKt.le u Us hUi hshare
    (fun t => (hub t).mono fun _ hx => hx.1) hB φ ζ hφ.continuous hφ01 hsφ hderiv hderivI htemp
  have hfbound := localized_flux_bound p (Lp.memLp a) hazeroLE hφ hζ.continuous hζ01 hsζ
    hgradloc hKx.le hgrad haenergy
  calc
    _ = _ := hmassid
    _ ≤ 6*(H*Kt)+Kx*E^((p.val-1)/p.val)*V^(1/p.val) :=
      add_le_add htbound ((le_abs_self _).trans hfbound)
    _ ≤ J+1 := le_add_of_nonneg_right zero_le_one

end Wiener.Reception.Singular
