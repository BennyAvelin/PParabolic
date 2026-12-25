/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.ParabolicSobolev.SmoothProfileDensity
public import PParabolic.GeneralReference.VariationalCapacity
public import PParabolic.Equation.Weak.Basic.Definitions

import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Regularity.Power.JointCutoff
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Analysis.TestFunctions.BoundedSupremum

/-! Smooth-test duality for the gradient-norm evolution carrier. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace PParabolic.Capacity.Internal.Capacity

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
  {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- AKP Section 2.3: the literal
normalized test class in `variationalCapacity` is invariant under negation, so
its signed pairing supremum equals the absolute-value pairing supremum. -/
theorem variational_test_iSup_eq_iSup_abs
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b : ℝ) (φ : PParabolic.Space n × ℝ → ℝ) :
    (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
        (∫⁻ z in PParabolic.GeneralReference.continuation D b,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal (∫ z in PParabolic.GeneralReference.continuation D b,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z)) =
    ⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
        (∫⁻ z in PParabolic.GeneralReference.continuation D b,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z| := by
  let Test : Set (PParabolic.Space n × ℝ → ℝ) := {f |
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∫⁻ z in PParabolic.GeneralReference.continuation D b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1}
  let F (ψ : Test) : ℝ :=
    ∫ z in PParabolic.GeneralReference.continuation D b,
      φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.1 z
  let neg : Test → Test := fun ψ => ⟨-ψ.1, by
    refine ⟨ψ.2.1.neg, ψ.2.2.1.neg, ?_, ?_⟩
    · simpa only [tsupport_neg] using ψ.2.2.2.1
    · have hgrad :
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (-ψ.1) =
          fun z => -PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.1 z := by
        funext z
        apply PiLp.ext
        intro i
        change fderiv ℝ (-ψ.1) z
            (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
        rw [fderiv_neg]
        rfl
      have henergy :
          (∫⁻ z in PParabolic.GeneralReference.continuation D b,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (-ψ.1) z‖ ^ p.val) =
          ∫⁻ z in PParabolic.GeneralReference.continuation D b,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.1 z‖ ^ p.val := by
        apply lintegral_congr_ae
        filter_upwards with z
        rw [hgrad]
        simp
      rw [henergy]
      exact ψ.2.2.2.2⟩
  have hFneg : ∀ ψ : Test, F (neg ψ) = -F ψ := by
    intro ψ
    have htime :
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (-ψ.1) =
          fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.1 z := by
      funext z
      change fderiv ℝ (-ψ.1) z (0, 1) = _
      rw [fderiv_neg]
      rfl
    unfold F
    rw [show (fun z => φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (-ψ.1) z) =
        fun z => -(φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.1 z) by
      funext z
      rw [htime]
      ring, integral_neg]
  change (⨆ ψ : Test, ENNReal.ofReal (F ψ)) =
    ⨆ ψ : Test, ENNReal.ofReal |F ψ|
  exact PParabolic.Analysis.Internal.PotentialTheory.iSup_ofReal_eq_iSup_ofReal_abs_of_neg F neg hFneg

/-- AKP Section 2.3: if the first
factor is smooth and compactly supported and the second is smooth, the raw
time-derivative pairing is integrable on the continuation. This applies in
particular to every literal variational test. -/
theorem integrable_smooth_test_mul_time_derivative
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (φ ψ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) :
    Integrable (fun z => φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z)
      (volume.restrict (PParabolic.GeneralReference.continuation D b)) := by
  let f := fun z : PParabolic.Space n × ℝ =>
    φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z
  have htime : Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z) := by
    change Continuous (fun z => fderiv ℝ ψ z (0, 1))
    exact (hψ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hfcont : Continuous f := hφ.continuous.mul htime
  have hfsupport : Function.support f ⊆ tsupport φ := by
    intro z hz
    apply subset_tsupport φ
    apply Function.mem_support.mpr
    exact left_ne_zero_of_mul (Function.mem_support.mp (by simpa [f] using hz))
  have hfc : HasCompactSupport f := hcφ.mono' hfsupport
  exact (hfcont.integrable_of_hasCompactSupport hfc).mono_measure Measure.restrict_le_self

set_option linter.style.haveILetI false in
/-- A nonnegative bound on the absolute value of the functional over smooth
ray profiles of norm at most one bounds its operator norm on the whole carrier. -/
theorem opNorm_le_of_smooth_ray_tests (b : ℝ)
    (L : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hTests : ∀ U ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles (n := n) (hn := hn)
        (p := p) (D := D) (ho := ho) (hb := hb) b,
      ‖U‖ ≤ 1 → ‖L U‖ ≤ C) :
    ‖L‖ ≤ C := by
  let X := Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
    (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)
  let S := PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles (n := n) (hn := hn) (p := p)
    (D := D) (ho := ho) (hb := hb) b
  let A : Set X := {U | U ∈ S ∧ ‖U‖ ≤ 1}
  have hdensity :=
    (PParabolic.FunctionSpaces.Internal.Evolution.dense_smooth_profiles_and_unit_balls (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb)).2 b
  have hclosed : IsClosed {U : X | ‖L U‖ ≤ C} :=
    isClosed_le L.continuous.norm continuous_const
  have hsubset : A ⊆ {U : X | ‖L U‖ ≤ C} := by
    rintro U ⟨hU, hUnorm⟩
    exact hTests U hU hUnorm
  have hclosure : closure A ⊆ {U : X | ‖L U‖ ≤ C} :=
    closure_minimal hsubset hclosed
  apply ContinuousLinearMap.opNorm_le_bound L hC
  intro U
  by_cases hUnorm : ‖U‖ = 0
  · have hUzero : U = 0 := norm_eq_zero.mp hUnorm
    simp [hUzero]
  · have hUpos : 0 < ‖U‖ := lt_of_le_of_ne (norm_nonneg U) (Ne.symm hUnorm)
    let V : X := ‖U‖⁻¹ • U
    have hVnorm : ‖V‖ = 1 := by
      change ‖‖U‖⁻¹ • U‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hUpos)]
      exact inv_mul_cancel₀ (ne_of_gt hUpos)
    have hVclosure : V ∈ closure A := hdensity.2 V hVnorm.le
    have hVbound : ‖L V‖ ≤ C := hclosure hVclosure
    have hscale : ‖U‖ • L V = L U := by
      calc
        ‖U‖ • L V = L (‖U‖ • V) := (map_smul L _ _).symm
        _ = L U := by simp [V, smul_smul, mul_inv_cancel₀ (ne_of_gt hUpos)]
    calc
      ‖L U‖ = ‖‖U‖ • L V‖ := by rw [← hscale]
      _ = ‖U‖ * ‖L V‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg U)]
      _ ≤ ‖U‖ * C := mul_le_mul_of_nonneg_left hVbound (norm_nonneg U)
      _ = C * ‖U‖ := mul_comm _ _

/-- AKP Section 2.3: on the fixed
gradient-norm Bochner carrier, the operator norm is exactly the supremum over
the normalized continuation profiles supplied by `smooth_test_density`. -/
theorem opNorm_eq_iSup_smooth_ray_tests (b : ℝ)
    (L : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) →L[ℝ] ℝ) :
    ENNReal.ofReal ‖L‖ =
      ⨆ U : {V : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
          (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) //
          V ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles (n := n) (hn := hn) (p := p)
            (D := D) (ho := ho) (hb := hb) b ∧ ‖V‖ ≤ 1},
        ENNReal.ofReal |L U.val| := by
  let X := Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
    (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)
  let Tests := {V : X //
    V ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b ∧ ‖V‖ ≤ 1}
  let S : ENNReal := ⨆ U : Tests, ENNReal.ofReal |L U.val|
  have hSup_le : S ≤ ENNReal.ofReal ‖L‖ := by
    refine iSup_le fun U => ?_
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.norm_eq_abs]
    calc
      ‖L U.val‖ ≤ ‖L‖ * ‖U.val‖ := L.le_opNorm _
      _ ≤ ‖L‖ := mul_le_of_le_one_right (norm_nonneg L) U.property.2
  have hS_ne : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSup_le
  have hTests : ∀ U ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb) b,
      ‖U‖ ≤ 1 → ‖L U‖ ≤ S.toReal := by
    intro U hU hUnorm
    have hval : ENNReal.ofReal |L U| ≤ S :=
      le_iSup_of_le (⟨U, hU, hUnorm⟩ : Tests) le_rfl
    have hval' := (ENNReal.ofReal_le_iff_le_toReal hS_ne).1 hval
    simpa only [Real.norm_eq_abs] using hval'
  have hNorm : ‖L‖ ≤ S.toReal :=
    opNorm_le_of_smooth_ray_tests (n := n) (hn := hn)
      (p := p) (D := D) (ho := ho) (hb := hb) b L ENNReal.toReal_nonneg hTests
  apply le_antisymm
  · calc
      ENNReal.ofReal ‖L‖ ≤ ENNReal.ofReal S.toReal := ENNReal.ofReal_le_ofReal hNorm
      _ = S := ENNReal.ofReal_toReal hS_ne
  · exact hSup_le

/-- AKP Section 2.3: on a finite
time interval, a bound on every normalized joint smooth profile extends to
the whole exact-gradient Bochner carrier. -/
private noncomputable def lpRestrict {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (μ : Measure α)
    (s : Set α) : Lp E q μ →L[ℝ] Lp E q (μ.restrict s) := by
  let f : Lp E q μ →ₗ[ℝ] Lp E q (μ.restrict s) := {
    toFun := fun U => ((Lp.memLp U).restrict s).toLp U
    map_add' := by
      intro U V
      apply Lp.ext
      filter_upwards [((Lp.memLp (U + V)).restrict s).coeFn_toLp,
        (Lp.coeFn_add U V).filter_mono (ae_mono Measure.restrict_le_self),
        (((Lp.memLp U).restrict s).coeFn_toLp),
        (((Lp.memLp V).restrict s).coeFn_toLp),
        Lp.coeFn_add
          (((Lp.memLp U).restrict s).toLp U)
          (((Lp.memLp V).restrict s).toLp V)] with x hUV hsum hU hV hAdd
      calc
        _ = (U + V) x := hUV
        _ = U x + V x := hsum
        _ = ((Lp.memLp U).restrict s).toLp U x +
            ((Lp.memLp V).restrict s).toLp V x := by rw [hU, hV]
        _ = _ := (hAdd).symm
    map_smul' := by
      intro c U
      apply Lp.ext
      filter_upwards [((Lp.memLp (c • U)).restrict s).coeFn_toLp,
        (Lp.coeFn_smul c U).filter_mono (ae_mono Measure.restrict_le_self),
        (((Lp.memLp U).restrict s).coeFn_toLp),
        Lp.coeFn_smul c (((Lp.memLp U).restrict s).toLp U)] with x hcU hsmul hU hmul
      calc
        _ = (c • U) x := hcU
        _ = c • U x := hsmul
        _ = c • (((Lp.memLp U).restrict s).toLp U x) := by rw [hU]
        _ = _ := (hmul).symm }
  refine f.mkContinuous 1 ?_
  intro U
  change ‖((Lp.memLp U).restrict s).toLp U‖ ≤ 1 * ‖U‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top U)
    (eLpNorm_mono_measure U Measure.restrict_le_self)

private theorem ray_time_inclusion_measurePreserving (b T : ℝ) :
    MeasurePreserving
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        (⟨t.val, t.property.1⟩ : PParabolic.FunctionSpaces.Evolution.RayTime b))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      ((PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b).restrict {t | t.val < T}) := by
  let ι : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.RayTime b :=
    fun t => ⟨t.val, t.property.1⟩
  let s : Set (PParabolic.FunctionSpaces.Evolution.RayTime b) := {t | t.val < T}
  have hι : Measurable ι := by
    exact (continuous_subtype_val.subtype_mk (fun t => by
      have ht := t.property
      change b < t.val ∧ t.val < T at ht
      exact ht.1)).measurable
  have hleft :
      Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = volume.restrict (Set.Ioo b T) :=
    map_comap_subtype_coe measurableSet_Ioo volume
  have hright :
      Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)
        ((PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b).restrict s) = volume.restrict (Set.Ioo b T) := by
    change Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)
        ((volume.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)).restrict s) = _
    rw [show s = (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ) ⁻¹' Set.Ioo b T from by
      ext t
      change t.val < T ↔ b < t.val ∧ t.val < T
      constructor
      · intro ht
        exact ⟨t.property, ht⟩
      · exact fun ht => ht.2]
    have hrestrict :
        (volume.restrict (Set.Ioo b T)).comap
            (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ) =
          (volume.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)).restrict
            ((Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ) ⁻¹' Set.Ioo b T) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_restrict
        volume (Set.Ioo b T)
    calc
      Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)
          ((volume.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)).restrict
            ((Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ) ⁻¹' Set.Ioo b T)) =
        Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)
          ((volume.restrict (Set.Ioo b T)).comap
            (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)) := by rw [← hrestrict]
      _ = (volume.restrict (Set.Ioo b T)).restrict
            (Set.range (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)) :=
          (MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap _
      _ = volume.restrict (Set.Ioo b T) := by
        rw [Measure.restrict_restrict]
        · congr 1
          ext x
          simp [Set.Ioo]
        · exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_range
  refine ⟨hι, ?_⟩
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_injective
  calc
    Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)
        (Measure.map ι (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
      Measure.map (Subtype.val ∘ ι)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      Measure.map_map measurable_subtype_coe hι
    _ = Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      congr 1
    _ = volume.restrict (Set.Ioo b T) := hleft
    _ = Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ)
          ((PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b).restrict s) := hright.symm

private noncomputable def lpCompMeasurePreserving
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (μ : Measure α) (ν : Measure β) (f : α → β)
    (h : MeasurePreserving f μ ν) : Lp E q ν →L[ℝ] Lp E q μ := by
  let A : Lp E q ν →+ Lp E q μ :=
    Lp.compMeasurePreserving (E := E) (p := q) f h
  let F : Lp E q ν →ₗ[ℝ] Lp E q μ := {
    toFun := A
    map_add' := A.map_add
    map_smul' := by
      intro c U
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (c • U) h,
        h.quasiMeasurePreserving.ae (Lp.coeFn_smul c U),
        Lp.coeFn_compMeasurePreserving U h,
        Lp.coeFn_smul c (A U)] with x hcomp hsmul hcompU hsmulA
      have hcompU' : (A U) x = U (f x) := by
        simpa only [Function.comp_apply] using hcompU
      change (A (c • U)) x = (c • A U) x
      calc
        _ = (c • U) (f x) := by simpa only [Function.comp_apply] using hcomp
        _ = c • U (f x) := hsmul
        _ = c • A U x := by rw [← hcompU']
        _ = _ := hsmulA.symm }
  refine F.mkContinuous 1 ?_
  intro U
  change ‖A U‖ ≤ 1 * ‖U‖
  rw [one_mul, Lp.norm_compMeasurePreserving]

private noncomputable def restrictRayProfileToInterval (b T : ℝ) :
    Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) →L[ℝ]
    Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let s : Set (PParabolic.FunctionSpaces.Evolution.RayTime b) := {t | t.val < T}
  exact (lpCompMeasurePreserving p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    ((PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b).restrict s)
    (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      (⟨t.val, t.property.1⟩ : PParabolic.FunctionSpaces.Evolution.RayTime b))
    (ray_time_inclusion_measurePreserving b T)).comp
      (lpRestrict p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) s)

private theorem ray_to_finite_restriction_toLp (b T : ℝ)
    (Z : PParabolic.FunctionSpaces.Evolution.RayTime b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)) :
    restrictRayProfileToInterval (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T (hZ.toLp Z) =
    ((hZ.restrict {t | t.val < T}).comp_measurePreserving
      (ray_time_inclusion_measurePreserving b T)).toLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        Z (⟨t.val, t.property.1⟩ : PParabolic.FunctionSpaces.Evolution.RayTime b)) := by
  let i : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.RayTime b :=
    fun t => ⟨t.val, t.property.1⟩
  let hMP := ray_time_inclusion_measurePreserving b T
  let s : Set (PParabolic.FunctionSpaces.Evolution.RayTime b) := {t | t.val < T}
  have hZR : MemLp (Z ∘ i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (hZ.restrict s).comp_measurePreserving hMP
  change Lp.compMeasurePreserving i hMP
      (lpRestrict p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) s (hZ.toLp Z)) =
    hZR.toLp (Z ∘ i)
  apply Lp.ext
  have hU : hZ.toLp Z =ᵐ[(PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b).restrict s] Z :=
    hZ.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self)
  have hRestrict :
      lpRestrict p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) s (hZ.toLp Z) =ᵐ[
        (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b).restrict s] hZ.toLp Z := by
    exact ((Lp.memLp (hZ.toLp Z)).restrict s).coeFn_toLp
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (lpRestrict p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) s (hZ.toLp Z)) hMP,
    hMP.quasiMeasurePreserving.ae hRestrict,
    hMP.quasiMeasurePreserving.ae hU,
    hZR.coeFn_toLp] with t hcomp hrestrict hU' hZR'
  change (Lp.compMeasurePreserving i hMP
      (lpRestrict p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) s (hZ.toLp Z))) t =
    (lpRestrict p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) s (hZ.toLp Z)) (i t) at hcomp
  change (lpRestrict p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) s
      (hZ.toLp Z)) (i t) = (hZ.toLp Z) (i t) at hrestrict
  change (hZ.toLp Z) (i t) = Z (i t) at hU'
  change hZR.toLp (Z ∘ i) t = Z (i t) at hZR'
  calc
    _ = (lpRestrict p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) s
        (hZ.toLp Z)) (i t) := hcomp
    _ = (hZ.toLp Z) (i t) := hrestrict
    _ = Z (i t) := hU'
    _ = _ := hZR'.symm

/-- AKP Section 2.3: compact
source support is contained below one finite time horizon above the initial ray. -/
theorem exists_source_horizon (b : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hcφ : HasCompactSupport φ) :
    ∃ T, b < T ∧ tsupport φ ⊆ Set.univ ×ˢ Set.Iio T := by
  let K := Prod.snd '' tsupport φ
  have hK : IsCompact K := hcφ.isCompact.image continuous_snd
  obtain ⟨M, hM⟩ := hK.bddAbove
  refine ⟨max (b + 1) (M + 1), ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · intro z hz
    have hzK : z.2 ∈ K := ⟨z, hz, rfl⟩
    have hMT : M < max (b + 1) (M + 1) :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact ⟨Set.mem_univ _, (hM hzK).trans_lt hMT⟩

/-- AKP Section 2.3: the actual
smooth source time derivative acts continuously on the fixed continuation ray
gradient-norm Bochner carrier. -/
private noncomputable def smoothRaySourceAction
    (b : ℝ) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) →L[ℝ] ℝ := by
  let T := Classical.choose (exists_source_horizon (n := n) b φ hcφ)
  exact (PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T φ hφ hcφ).comp
    (restrictRayProfileToInterval (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T)

private theorem smooth_source_action_profile_apply
    (b : ℝ) (φ Φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hcΦ : HasCompactSupport Φ)
    (hsΦ : tsupport Φ ⊆ D ×ˢ Set.Ioi b)
    (Z : PParabolic.FunctionSpaces.Evolution.RayTime b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b))
    (hZslice : ∀ t : PParabolic.FunctionSpaces.Evolution.RayTime b,
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
        (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
        (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D),
        Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ) :
    smoothRaySourceAction (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b φ hφ hcφ (hZ.toLp Z) =
      ∫ z in D ×ˢ Set.Ioi b,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Φ z := by
  let T := Classical.choose (exists_source_horizon (n := n) b φ hcφ)
  have hT := Classical.choose_spec
    (exists_source_horizon (n := n) b φ hcφ)
  let i : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.RayTime b :=
    fun t => ⟨t.val, t.property.1⟩
  let hMP := ray_time_inclusion_measurePreserving b T
  let Zf : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => Z (i t)
  let hZf : MemLp Zf p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (hZ.restrict {t | t.val < T}).comp_measurePreserving hMP
  have hZfslice (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
        (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
        (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D),
        Zf t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ := by
    simpa [Zf, i] using hZslice (i t)
  have hUfin := ray_to_finite_restriction_toLp
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
    b T Z hZ
  have hActionFin := PParabolic.FunctionSpaces.Internal.Evolution.finite_smooth_source_action_profile_apply
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
    b T hb φ hφ hcφ Φ hΦ hcΦ Zf hZf hZfslice
  have hq : tsupport (φ * Φ) ⊆ PParabolic.spaceTimeCylinder D b T := by
    intro z hz
    have hright : z ∈ D ×ˢ Set.Ioi b :=
      (tsupport_mul_subset_right (f := φ) (g := Φ)).trans hsΦ hz
    have hleft : z ∈ Set.univ ×ˢ Set.Iio T :=
      (tsupport_mul_subset_left (f := φ) (g := Φ)).trans hT.2 hz
    exact ⟨hright.1, hright.2, hleft.2⟩
  have hParts := PParabolic.FunctionSpaces.Internal.Evolution.finite_integral_by_parts_of_product_support
    (n := n) (D := D) b T φ Φ hφ hcφ hΦ hcΦ hq
  let J : PParabolic.Space n × ℝ → ℝ := fun z =>
    φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Φ z
  have hJright : tsupport J ⊆ D ×ˢ Set.Ioi b := by
    exact (tsupport_mul_subset_right (f := φ)
      (g := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Φ)).trans
      ((by
        change tsupport (fderiv ℝ Φ · (0, 1)) ⊆ D ×ˢ Set.Ioi b
        exact (tsupport_fderiv_apply_subset ℝ (0, 1)).trans hsΦ))
  have hJleft : tsupport J ⊆ Set.univ ×ˢ Set.Iio T := by
    exact (tsupport_mul_subset_left (f := φ)
      (g := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Φ)).trans hT.2
  have hJE : tsupport J ⊆ PParabolic.spaceTimeCylinder D b T := by
    intro z hz
    have hr := hJright hz
    have hl := hJleft hz
    exact ⟨hr.1, hr.2, hl.2⟩
  have hEΩ : PParabolic.spaceTimeCylinder D b T ⊆ D ×ˢ Set.Ioi b := by
    intro z hz
    exact ⟨hz.1, hz.2.1⟩
  have hΩ : MeasurableSet (D ×ˢ Set.Ioi b) := ho.measurableSet.prod isOpen_Ioi.measurableSet
  have hFiniteToSet :
      (∫ z, J (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫ z in PParabolic.spaceTimeCylinder D b T, J z ∂(volume.prod volume) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure,
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    simp [PParabolic.spaceTimeCylinder]
  have hSet :
      (∫ z in D ×ˢ Set.Ioi b, J z ∂(volume.prod volume)) =
      ∫ z in PParabolic.spaceTimeCylinder D b T, J z ∂(volume.prod volume) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hEΩ (by
      intro z hz
      by_contra hzero
      have hzJ : z ∈ tsupport J := subset_tsupport J (Function.mem_support.mpr hzero)
      exact hz.2 (hJE hzJ))
  calc
    _ = PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
          (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
          b T φ hφ hcφ
          (restrictRayProfileToInterval
            (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
            b T (hZ.toLp Z)) := by
      rfl
    _ = ∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
          (z.1, z.2.val) * Φ (z.1, z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      rw [hUfin]
      exact hActionFin
    _ = ∫ z, J (z.1, z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      exact hParts
    _ = ∫ z in PParabolic.spaceTimeCylinder D b T, J z ∂(volume.prod volume) := hFiniteToSet
    _ = ∫ z in D ×ˢ Set.Ioi b, J z ∂(volume.prod volume) := hSet.symm
    _ = _ := rfl

private theorem continuation_profile_gradient_energy
    (b : ℝ) (Φ : PParabolic.Space n × ℝ → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hcΦ : HasCompactSupport Φ)
    (hsΦ : tsupport Φ ⊆ D ×ˢ Set.Ioi b)
    (Z : PParabolic.FunctionSpaces.Evolution.RayTime b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b))
    (hZslice : ∀ t : PParabolic.FunctionSpaces.Evolution.RayTime b,
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
        (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
        (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D),
        Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ) :
    ENNReal.ofReal ‖hZ.toLp Z‖ ^ p.val =
      ∫⁻ z in D ×ˢ Set.Ioi b,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ z‖ ^ p.val := by
  let T := Classical.choose (exists_source_horizon (n := n) b Φ hcΦ)
  have hT := Classical.choose_spec
    (exists_source_horizon (n := n) b Φ hcΦ)
  let s : Set (PParabolic.FunctionSpaces.Evolution.RayTime b) := {t | t.val < T}
  let i : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.RayTime b :=
    fun t => ⟨t.val, t.property.1⟩
  let hMP := ray_time_inclusion_measurePreserving b T
  let Zf : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => Z (i t)
  let hZf : MemLp Zf p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (hZ.restrict s).comp_measurePreserving hMP
  have hZfslice (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
        (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
        (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D),
        Zf t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ := by
    simpa [Zf, i] using hZslice (i t)
  let V := restrictRayProfileToInterval
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb) b T
    (hZ.toLp Z)
  have hV : V = hZf.toLp Zf :=
    ray_to_finite_restriction_toLp
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T Z hZ
  let K : Set ℝ := Prod.snd '' tsupport Φ
  let Ks : Set (PParabolic.FunctionSpaces.Evolution.RayTime b) := {t | t.val ∈ K}
  have hZsupport : Function.support Z ⊆ Ks := by
    intro t ht
    by_contra htk
    have hsliceZero (x : PParabolic.Space n) : Φ (x, t.val) = 0 := by
      by_contra hx
      apply htk
      exact ⟨(x, t.val), subset_tsupport Φ (Function.mem_support.mpr hx), rfl⟩
    have hfun : (fun x : PParabolic.Space n => Φ (x, t.val)) = 0 := funext hsliceZero
    obtain ⟨hψ, hcψ, hsψ, hZt⟩ := hZslice t
    have hZzero : Z t = 0 := by
      rw [hZt]
      apply PParabolic.FunctionSpaces.DirichletSpace.gradientLp_injective
      rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth]
      have hgrad : PParabolic.FunctionSpaces.smoothSpatialGradient
          (fun x : PParabolic.Space n => Φ (x, t)) = 0 := by
        rw [hfun]
        funext x
        apply PiLp.ext
        intro j
        simp [PParabolic.FunctionSpaces.smoothSpatialGradient]
      let hm := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
        (D := D) p hψ hcψ
      have hLpzero : hm.toLp
          (PParabolic.FunctionSpaces.smoothSpatialGradient
            (fun x : PParabolic.Space n => Φ (x, t))) = 0 := by
        apply Lp.ext
        filter_upwards [hm.coeFn_toLp,
          Lp.coeFn_zero (E := PParabolic.HilbertVec n) (p := p.q)
            (μ := PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
        rw [hx, hgrad]
        exact hz.symm
      simp [hLpzero]
    exact (Function.mem_support.mp ht) hZzero
  have hZsupportT : Function.support Z ⊆ s := by
    intro t ht
    obtain ⟨z, hz, hzt⟩ := hZsupport ht
    have hzT := (hT.2 hz).2
    rw [hzt] at hzT
    exact hzT
  have hnormENN : eLpNorm Z p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) =
      eLpNorm Z p.q ((PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b).restrict s) := by
    exact (eLpNorm_restrict_eq_of_support_subset hZ.aestronglyMeasurable hZsupportT).symm
  have hnormMap : eLpNorm (Z ∘ i) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      eLpNorm Z p.q ((PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b).restrict s) :=
    eLpNorm_comp_measurePreserving (hZ.restrict s).aestronglyMeasurable hMP
  have hnorm : ‖hZ.toLp Z‖ = ‖V‖ := by
    rw [hV, Lp.norm_toLp, Lp.norm_toLp]
    exact congrArg ENNReal.toReal (hnormENN.trans hnormMap.symm)
  have hfinite := PParabolic.FunctionSpaces.Internal.Evolution.finite_profile_gradient_energy
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
    b T (hZf.toLp Zf) Φ hΦ hcΦ Zf hZf rfl hZfslice
  let grad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ
  let F : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖grad z‖ ^ p.val
  have hFsupport : Function.support F ⊆ PParabolic.spaceTimeCylinder D b T := by
    intro z hz
    have hzgrad : z ∈ Function.support grad := by
      apply Function.mem_support.mpr
      intro hzero
      have hFzero : F z = 0 := by
        simp [F, hzero]
        exact p.pos
      exact (Function.mem_support.mp hz) hFzero
    have hzg := PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset
      Φ (subset_tsupport grad hzgrad)
    have hr := hsΦ hzg
    have ht := hT.2 hzg
    exact ⟨hr.1, hr.2, ht.2⟩
  have hEΩ : PParabolic.spaceTimeCylinder D b T ⊆ D ×ˢ Set.Ioi b := by
    intro z hz
    exact ⟨hz.1, hz.2.1⟩
  have hEnergySet :
      (∫⁻ z in D ×ˢ Set.Ioi b, F z ∂(volume.prod volume)) =
      ∫⁻ z in PParabolic.spaceTimeCylinder D b T, F z ∂(volume.prod volume) := by
    simpa [PParabolic.spaceTimeCylinder] using
      (setLIntegral_eq_of_support_subset (hFsupport.trans hEΩ)).trans
        (setLIntegral_eq_of_support_subset hFsupport).symm
  have hFiniteSet :
      (∫⁻ z, F (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫⁻ z in PParabolic.spaceTimeCylinder D b T,
        F z ∂(volume.prod volume) := by
    calc
      _ = ∫⁻ z, F z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
        by
          rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T]
          exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
            (n := n) b T).lintegral_map F |>.symm
      _ = _ := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
        rfl
  calc
    ENNReal.ofReal ‖hZ.toLp Z‖ ^ p.val = ENNReal.ofReal ‖V‖ ^ p.val := by rw [hnorm]
    _ = ∫⁻ z, F (z.1, z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      simpa [F, grad, hV] using hfinite
    _ = ∫⁻ z in PParabolic.spaceTimeCylinder D b T, F z ∂(volume.prod volume) := hFiniteSet
    _ = ∫⁻ z in D ×ˢ Set.Ioi b, F z ∂(volume.prod volume) := hEnergySet.symm

set_option linter.style.haveILetI false in
/-- AKP Section 2.3: every
literal continuation test has one profile in the fixed ray gradient carrier,
with its exact energy and spatial-slice representation recorded. -/
theorem exists_ray_profile_of_smooth_test
    (b : ℝ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D ×ˢ Set.Ioi b) :
    ∃ (Z : PParabolic.FunctionSpaces.Evolution.RayTime b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)),
      (∀ t : PParabolic.FunctionSpaces.Evolution.RayTime b,
        ∃ (hψ' : ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ (x, t.val)))
          (hcψ' : HasCompactSupport (fun x => ψ (x, t.val)))
          (hsψ' : tsupport (fun x => ψ (x, t.val)) ⊆ D),
          Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
            (hn := hn) (p := p) (ho := ho) (hb := hb)
            (fun x => ψ (x, t.val)) hψ' hcψ' hsψ') ∧
      ENNReal.ofReal ‖hZ.toLp Z‖ ^ p.val =
        ∫⁻ z in D ×ˢ Set.Ioi b,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ z‖ ^ p.val ∧
      hZ.toLp Z ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles (n := n) (hn := hn) (p := p)
        (D := D) (ho := ho) (hb := hb) b := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let ν := PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b
  let G := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
  let g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n := fun t x =>
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => ψ (y, t)) x
  have hGcont : Continuous G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hψ.of_le (by norm_num))
  have hGcompact : HasCompactSupport G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcψ
  obtain ⟨C, hC⟩ := hGcont.bounded_above_of_compact_support hGcompact
  have hslice (t : ℝ) : ContDiff ℝ (∞ : ℕ∞ω) (fun x : PParabolic.Space n => ψ (x, t)) :=
    hψ.comp (contDiff_id.prodMk contDiff_const)
  have hsliceC (t : ℝ) : HasCompactSupport (fun x : PParabolic.Space n => ψ (x, t)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
      hcψ t
  have hsliceS (t : ℝ) : tsupport (fun x : PParabolic.Space n => ψ (x, t)) ⊆ D := by
    intro x hx
    exact (hsψ (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset
      ψ t hx)).1
  have hg (t : ℝ) : MemLp (g t) p.q μ :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hslice t) (hsliceC t)
  have hbound (t : ℝ) (x : PParabolic.Space n) : ‖g t x‖ ≤ max C 0 := by
    rw [show g t x = G (x, t) from by
      dsimp [g, G]
      exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
        (hψ.differentiable (by simp) (x, t))]
    exact (hC (x, t)).trans (le_max_left _ _)
  have hcont : ∀ᵐ x ∂μ, Continuous (fun t => g t x) := by
    filter_upwards with x
    convert hGcont.comp (continuous_const.prodMk continuous_id) using 1
    funext t
    dsimp [g, G]
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
      (hψ.differentiable (by simp) (x, t))
  let η : ℝ → PParabolic.FunctionSpaces.GradientLp p D := fun t => (hg t).toLp (g t)
  have hηcont : Continuous η :=
    PParabolic.Existence.Internal.Replacement.continuous_spatialLp_of_bounded
      μ p g hg (max C 0) (le_max_right _ _)
      (fun t => Filter.Eventually.of_forall (hbound t)) hcont
  let rangeIso := PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  have hηmem (t : ℝ) : η t ∈
      PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
        (hn := hn) (p := p) (ho := ho) (hb := hb) := by
    rw [PParabolic.FunctionSpaces.DirichletSpace.mem_gradientRangeSubmodule]
    refine ⟨PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := ho) (hb := hb)
      (fun x => ψ (x, t)) (hslice t) (hsliceC t) (hsliceS t), ?_⟩
    rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth]
  let ηrange : ℝ → PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
      (hn := hn) (p := p) (ho := ho) (hb := hb) := fun t => ⟨η t, hηmem t⟩
  let Zall : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun t => rangeIso.symm (ηrange t)
  have hηrangeCont : Continuous ηrange := continuous_induced_rng.mpr hηcont
  have hZallCont : Continuous Zall := rangeIso.symm.continuous.comp hηrangeCont
  have hZallSlice (t : ℝ) : Zall t =
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (fun x => ψ (x, t)) (hslice t) (hsliceC t) (hsliceS t) := by
    apply (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv_symm_eq_iff
      (ηrange t) _).2
    exact (PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth
      (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      (fun x => ψ (x, t)) (hslice t) (hsliceC t) (hsliceS t)).symm
  let K : Set ℝ := Prod.snd '' tsupport ψ
  have hK : IsCompact K := hcψ.isCompact.image continuous_snd
  have hZsupport : Function.support Zall ⊆ K := by
    intro t ht
    by_contra htk
    have hsliceZero (x : PParabolic.Space n) : ψ (x, t) = 0 := by
      by_contra hx
      apply htk
      exact ⟨(x, t), subset_tsupport ψ (Function.mem_support.mpr hx), rfl⟩
    have hfun : (fun x : PParabolic.Space n => ψ (x, t)) = 0 := funext hsliceZero
    have hZzero : Zall t = 0 := by
      apply PParabolic.FunctionSpaces.DirichletSpace.gradientLp_injective
      rw [hZallSlice t, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth]
      have hgrad : PParabolic.FunctionSpaces.smoothSpatialGradient
          (fun x : PParabolic.Space n => ψ (x, t)) = 0 := by
        rw [hfun]
        funext x
        apply PiLp.ext
        intro i
        simp [PParabolic.FunctionSpaces.smoothSpatialGradient]
      have hmem := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient (D := D)
        p (hslice t) (hsliceC t)
      have hLpzero : hmem.toLp
          (PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => ψ (x, t))) = 0 := by
        apply Lp.ext
        filter_upwards [hmem.coeFn_toLp,
          Lp.coeFn_zero (E := PParabolic.HilbertVec n) (p := p.q) (μ := μ)]
          with x hx hzero
        rw [hx, hgrad]
        exact hzero.symm
      simpa using hLpzero
    exact (Function.mem_support.mp ht) hZzero
  have hZcompact : HasCompactSupport Zall :=
    IsCompact.of_isClosed_subset hK (isClosed_tsupport _) (closure_minimal hZsupport hK.isClosed)
  have hglobal : MemLp Zall p.q volume := hZallCont.memLp_of_hasCompactSupport hZcompact
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ) ν = volume.restrict (Set.Ioi b) :=
    map_comap_subtype_coe measurableSet_Ioi volume
  have hrestricted : MemLp Zall p.q (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.RayTime b → ℝ) ν) := by
    rw [hmap]
    exact hglobal.restrict (Set.Ioi b)
  have hZ : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.RayTime b => Zall t.val) p.q ν :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).memLp_map_measure_iff.mp hrestricted
  let Z : PParabolic.FunctionSpaces.Evolution.RayTime b → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun t => Zall t.val
  have hZslice (t : PParabolic.FunctionSpaces.Evolution.RayTime b) :
      ∃ (hψ' : ContDiff ℝ (∞ : ℕ∞ω) (fun x => ψ (x, t.val)))
        (hcψ' : HasCompactSupport (fun x => ψ (x, t.val)))
        (hsψ' : tsupport (fun x => ψ (x, t.val)) ⊆ D),
        Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (fun x => ψ (x, t.val)) hψ' hcψ' hsψ' := by
    exact ⟨hslice t.val, hsliceC t.val, hsliceS t.val, hZallSlice t.val⟩
  have hProfile : hZ.toLp Z ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb) b := by
    unfold PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles
    exact ⟨ψ, hψ, hcψ, hsψ, Z, hZ, rfl, hZslice⟩
  have hEnergy := continuation_profile_gradient_energy
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
    b ψ hψ hcψ hsψ Z hZ hZslice
  exact ⟨Z, hZ, hZslice, hEnergy, hProfile⟩

set_option linter.unusedVariables false in
/-- AKP Section 2.3: the fixed
continuation source action has the exact operator norm given by the literal
normalized smooth-test supremum, and each test is represented by one profile
with its exact energy and action identities. Pairing integrability, signed-supremum,
and `p'`-power identities are included. -/
theorem exists_smooth_ray_source_action_with_dual_norm
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D.carrier ×ˢ (Set.univ : Set ℝ)) :
    ∃ L : Lp
        (PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1)
        p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b) →L[ℝ] ℝ,
      (∀ ψ : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
          (∫⁻ z in PParabolic.GeneralReference.continuation D b,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖
                ^ p.val) ≤ 1},
        ∃ (Z : PParabolic.FunctionSpaces.Evolution.RayTime b → PParabolic.FunctionSpaces.DirichletSpace hn p
              D.geometry.1 D.geometry.2.2.1)
            (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)),
          (∀ t : PParabolic.FunctionSpaces.Evolution.RayTime b,
            ∃ (hψ' : ContDiff ℝ (⊤ : ℕ∞)
                (fun x => ψ.val (x, t.val)))
              (hcψ' : HasCompactSupport (fun x => ψ.val (x, t.val)))
              (hsψ' : tsupport (fun x => ψ.val (x, t.val)) ⊆ D.carrier),
              Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
                (hn := hn) (p := p) (ho := D.geometry.1)
                (hb := D.geometry.2.2.1)
                (fun x => ψ.val (x, t.val)) hψ' hcψ' hsψ') ∧
          hZ.toLp Z ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles
            (n := n) (hn := hn) (p := p)
            (D := D.carrier) (ho := D.geometry.1)
            (hb := D.geometry.2.2.1) b ∧
          ENNReal.ofReal ‖hZ.toLp Z‖ ^ p.val =
            ∫⁻ z in PParabolic.GeneralReference.continuation D b,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                  ψ.val z‖ ^ p.val ∧
          L (hZ.toLp Z) =
            ∫ z in PParabolic.GeneralReference.continuation D b,
              φ z *
                PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                  ψ.val z) ∧
      ENNReal.ofReal ‖L‖ =
        ⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
            tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
            (∫⁻ z in PParabolic.GeneralReference.continuation D b,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                  f z‖ ^ p.val) ≤ 1},
          ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
            φ z *
              PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                ψ.val z| ∧
      (ENNReal.ofReal ‖L‖) ^ p.dual.val =
        (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
            tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
            (∫⁻ z in PParabolic.GeneralReference.continuation D b,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                  f z‖ ^ p.val) ≤ 1},
          ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
            φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              ψ.val z|) ^ p.dual.val ∧
      (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
          (∫⁻ z in PParabolic.GeneralReference.continuation D b,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖
                ^ p.val) ≤ 1},
        ENNReal.ofReal (∫ z in PParabolic.GeneralReference.continuation D b,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z)) =
      (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
          (∫⁻ z in PParabolic.GeneralReference.continuation D b,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖
                ^ p.val) ≤ 1},
        ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ∧
      (∀ ψ : PParabolic.Space n × ℝ → ℝ,
        ContDiff ℝ (∞ : ℕ∞ω) ψ → HasCompactSupport ψ →
        Integrable
          (fun z => φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z)
          (volume.restrict (PParabolic.GeneralReference.continuation D b))) := by
  let X := Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1) p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)
  let Test : Type _ := {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
    tsupport f ⊆ PParabolic.GeneralReference.continuation D b ∧
    (∫⁻ z in PParabolic.GeneralReference.continuation D b,
      ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1}
  let Profile : Type _ := {U : X //
    U ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles (n := n) (hn := hn) (p := p)
      (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1) b ∧
    ‖U‖ ≤ 1}
  let L := smoothRaySourceAction (n := n) (hn := hn) (p := p)
    (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
    b φ hφ hcφ
  have hNormSup := opNorm_eq_iSup_smooth_ray_tests
    (n := n) (hn := hn) (p := p) (D := D.carrier)
    (ho := D.geometry.1) (hb := D.geometry.2.2.1) b L
  have hProfile_le_test :
      (⨆ U : Profile, ENNReal.ofReal |L U.val|) ≤
      (⨆ ψ : Test, ENNReal.ofReal |∫ z in
        PParabolic.GeneralReference.continuation D b,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) := by
    refine iSup_le fun U => ?_
    rcases U.property.1 with hUprofile
    unfold PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles at hUprofile
    rcases hUprofile with ⟨Φ, hΦ, hcΦ, hsΦ, Z, hZ, hUZ, hZslice⟩
    have hEnergy := continuation_profile_gradient_energy
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      b Φ hΦ hcΦ hsΦ Z hZ hZslice
    have hEnergyLe :
        (∫⁻ z in PParabolic.GeneralReference.continuation D b,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ z‖ ^ p.val) ≤ 1 := by
      simpa only [PParabolic.GeneralReference.continuation] using (calc
        (∫⁻ z in D.carrier ×ˢ Set.Ioi b,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ z‖ ^ p.val) =
            ENNReal.ofReal ‖hZ.toLp Z‖ ^ p.val := hEnergy.symm
        _ = ENNReal.ofReal ‖U.val‖ ^ p.val := by rw [← hUZ]
        _ ≤ 1 := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg U.val) p.pos.le]
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
            (Real.rpow_le_one (norm_nonneg U.val) U.property.2 p.pos.le))
    let ψ : Test := ⟨Φ, hΦ.of_le (by norm_num), hcΦ, by
      simpa only [PParabolic.GeneralReference.continuation] using hsΦ,
      hEnergyLe⟩
    have hAction := smooth_source_action_profile_apply
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      b φ Φ hφ hcφ hΦ hcΦ hsΦ Z hZ hZslice
    have hAction' : L U.val =
        ∫ z in PParabolic.GeneralReference.continuation D b,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Φ z := by
      rw [hUZ]
      simpa only [PParabolic.GeneralReference.continuation] using hAction
    exact le_iSup_of_le ψ (by rw [← hAction'])
  have hTest_le_profile :
      (⨆ ψ : Test, ENNReal.ofReal |∫ z in
        PParabolic.GeneralReference.continuation D b,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ≤
      (⨆ U : Profile, ENNReal.ofReal |L U.val|) := by
    refine iSup_le fun ψ => ?_
    have hsψ : tsupport ψ.val ⊆ D.carrier ×ˢ Set.Ioi b := by
      simpa only [PParabolic.GeneralReference.continuation] using ψ.property.2.2.1
    obtain ⟨Z, hZ, hZslice, hEnergy, hUprofile⟩ :=
      exists_ray_profile_of_smooth_test
        (n := n) (hn := hn) (p := p) (D := D.carrier)
        (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        b ψ.val ψ.property.1 ψ.property.2.1 hsψ
    have hEnergyLe :
        ENNReal.ofReal ‖hZ.toLp Z‖ ^ p.val ≤ 1 := by
      rw [hEnergy]
      simpa only [PParabolic.GeneralReference.continuation] using ψ.property.2.2.2
    have hpow : ‖hZ.toLp Z‖ ^ p.val ≤ 1 := by
      apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp
      simpa only [← ENNReal.ofReal_one,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le] using hEnergyLe
    have hUnorm : ‖hZ.toLp Z‖ ≤ 1 := by
      by_contra hnot
      have hgt : 1 < ‖hZ.toLp Z‖ := lt_of_not_ge hnot
      have hpowgt : 1 < ‖hZ.toLp Z‖ ^ p.val := Real.one_lt_rpow hgt p.pos
      exact (not_lt_of_ge hpow) hpowgt
    let U : Profile := ⟨hZ.toLp Z, hUprofile, hUnorm⟩
    have hAction := smooth_source_action_profile_apply
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      b φ ψ.val hφ hcφ (ψ.property.1.of_le (by norm_num))
      ψ.property.2.1 hsψ Z hZ hZslice
    have hAction' : L U.val =
        ∫ z in PParabolic.GeneralReference.continuation D b,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z := by
      change L (hZ.toLp Z) = _
      simpa only [PParabolic.GeneralReference.continuation] using hAction
    exact le_iSup_of_le U (by rw [← hAction'])
  have hSup := hProfile_le_test.antisymm hTest_le_profile
  have hNorm : ENNReal.ofReal ‖L‖ =
      (⨆ ψ : Test, ENNReal.ofReal |∫ z in
        PParabolic.GeneralReference.continuation D b,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) := by
    simpa only [Test, Profile] using hNormSup.trans hSup
  have hPower := congrArg (fun S : ENNReal => S ^ p.dual.val) hNorm
  have hSigned := variational_test_iSup_eq_iSup_abs p D b φ
  refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ
    let ψ' : Test := ψ
    have hsψ : tsupport ψ.val ⊆ D.carrier ×ˢ Set.Ioi b := by
      simpa only [PParabolic.GeneralReference.continuation] using ψ.property.2.2.1
    obtain ⟨Z, hZ, hZslice, hEnergy, hUprofile⟩ :=
      exists_ray_profile_of_smooth_test
        (n := n) (hn := hn) (p := p) (D := D.carrier)
        (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        b ψ.val ψ.property.1 ψ.property.2.1 hsψ
    have hEnergy' : ENNReal.ofReal ‖hZ.toLp Z‖ ^ p.val =
        ∫⁻ z in PParabolic.GeneralReference.continuation D b,
          ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val := by
      simpa only [PParabolic.GeneralReference.continuation] using hEnergy
    have hAction := smooth_source_action_profile_apply
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1)
      b φ ψ.val hφ hcφ (ψ.property.1.of_le (by norm_num))
      ψ.property.2.1 hsψ Z hZ hZslice
    have hAction' : L (hZ.toLp Z) =
        ∫ z in PParabolic.GeneralReference.continuation D b,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z := by
      simpa only [PParabolic.GeneralReference.continuation] using hAction
    exact ⟨Z, hZ, hZslice, hUprofile, hEnergy', hAction'⟩
  · simpa only [Test] using hNorm
  · simpa only [Test] using hPower
  · exact hSigned
  · intro ψ hψ hcψ
    exact integrable_smooth_test_mul_time_derivative D b φ ψ hφ hcφ hψ




end PParabolic.Capacity.Internal.Capacity

end
