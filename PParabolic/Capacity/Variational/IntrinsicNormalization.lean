/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.Variational.TruncatedCost

import PParabolic.Capacity.Variational.SmoothCompetitors

/-! Intrinsic clock roots and continuity moduli for the truncated smooth cost. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.GeneralReference

private abbrev horizonTest {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b t : ℝ) :=
  {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ D.carrier ×ˢ Ioo b t ∧
      (∫⁻ z in D.carrier ×ˢ Ioo b t,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1}

private def horizonDualSup {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b t : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ ψ : horizonTest p D b t,
    ENNReal.ofReal |∫ z in D.carrier ×ˢ Ioo b t,
      φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|

private theorem horizon_test_mono {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b s t : ℝ) (hst : s ≤ t)
    (φ : PParabolic.Space n × ℝ → ℝ) :
    horizonDualSup p D b s φ ≤ horizonDualSup p D b t φ := by
  classical
  let gradCost (f : PParabolic.Space n × ℝ → ℝ)
      (z : PParabolic.Space n × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val
  let pair (f : PParabolic.Space n × ℝ → ℝ)
      (z : PParabolic.Space n × ℝ) : ℝ :=
    φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z
  have hST : D.carrier ×ˢ Ioo b s ⊆ D.carrier ×ˢ Ioo b t :=
    Set.prod_mono (Subset.rfl) (Ioo_subset_Ioo le_rfl hst)
  refine iSup_le fun ψ => ?_
  have hgradSupport : Function.support (gradCost ψ.val) ⊆ D.carrier ×ˢ Ioo b s := by
    intro z hz
    have hzgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z ≠ 0 := by
      intro hzero
      apply hz
      simp [gradCost, hzero]
      exact p.pos
    exact ψ.property.2.2.1
      (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset
        ψ.val (subset_tsupport _ (Function.mem_support.mpr hzgrad)))
  have hgradEq :
      (∫⁻ z in D.carrier ×ˢ Ioo b t, gradCost ψ.val z) =
        ∫⁻ z in D.carrier ×ˢ Ioo b s, gradCost ψ.val z := by
    exact (setLIntegral_eq_of_support_subset (hgradSupport.trans hST)).trans
      (setLIntegral_eq_of_support_subset hgradSupport).symm
  let ψT : horizonTest p D b t := ⟨ψ.val,
    ⟨ψ.property.1, ⟨ψ.property.2.1,
      ⟨ψ.property.2.2.1.trans hST, by
        simpa only [gradCost] using hgradEq ▸ ψ.property.2.2.2⟩⟩⟩⟩
  have hpairSupport : Function.support (pair ψ.val) ⊆ D.carrier ×ˢ Ioo b s := by
    intro z hz
    have hderiv : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ≠ 0 := by
      intro hzero
      apply hz
      simp [pair, hzero]
    have hderivts :
        tsupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val) ⊆
          tsupport ψ.val := by
      change tsupport (fderiv ℝ ψ.val · (0, 1)) ⊆ tsupport ψ.val
      exact tsupport_fderiv_apply_subset ℝ (0, 1)
    exact ψ.property.2.2.1
      (hderivts (subset_tsupport _ (Function.mem_support.mpr hderiv)))
  have hpairEq :
      (∫ z in D.carrier ×ˢ Ioo b t, pair ψ.val z) =
        ∫ z in D.carrier ×ˢ Ioo b s, pair ψ.val z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (D.geometry.1.measurableSet.prod measurableSet_Ioo) hST
    intro z hz
    by_contra hne
    exact hz.2 (hpairSupport (Function.mem_support.mpr hne))
  rw [← hpairEq]
  exact le_iSup_of_le ψT le_rfl

private theorem horizon_test_integral_by_parts {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b t : ℝ)
    (φ ψ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hcψ : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ D.carrier ×ˢ Ioo b t) :
    ∫ z in D.carrier ×ˢ Ioo b t,
      φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z =
    ∫ z in D.carrier ×ˢ Ioo b t,
      -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * ψ z := by
  let dφ := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
  let dψ := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b t
  have hzero := PParabolic.Equation.LocalEnergy.Weak.integral_timeDerivative_cylinder_eq_zero
    (D := D.carrier) (a := b) (b := t) ((hφ.mul hψ).of_le (by norm_num))
    (hcψ.mono' (by
      intro z hz
      apply subset_tsupport ψ
      apply Function.mem_support.mpr
      exact right_ne_zero_of_mul (Function.mem_support.mp (by simpa using hz))))
    (tsupport_mul_subset_right.trans hψs)
  have hdφCont : Continuous dφ := by
    change Continuous (fun z => fderiv ℝ φ z (0, 1))
    exact (hφ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hdψCont : Continuous dψ := by
    change Continuous (fun z => fderiv ℝ ψ z (0, 1))
    exact (hψ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hμle : μ ≤ volume.prod volume := by
    dsimp [μ]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hI₁ : Integrable (fun z => dφ z * ψ z) μ := by
    have hcont : Continuous (fun z => dφ z * ψ z) := hdφCont.mul hψ.continuous
    have hcompact : HasCompactSupport (fun z => dφ z * ψ z) := hcψ.mono' (by
      intro z hz
      apply subset_tsupport ψ
      apply Function.mem_support.mpr
      exact right_ne_zero_of_mul (Function.mem_support.mp (by simpa using hz)))
    exact (hcont.integrable_of_hasCompactSupport hcompact).mono_measure hμle
  have hI₂ : Integrable (fun z => φ z * dψ z) μ := by
    have hcont : Continuous (fun z => φ z * dψ z) := hφ.continuous.mul hdψCont
    have hcompact : HasCompactSupport (fun z => φ z * dψ z) := hcφ.mono' (by
      intro z hz
      apply subset_tsupport φ
      apply Function.mem_support.mpr
      exact left_ne_zero_of_mul (Function.mem_support.mp (by simpa using hz)))
    exact (hcont.integrable_of_hasCompactSupport hcompact).mono_measure hμle
  have hderiv (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ * ψ) z =
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * ψ z +
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z := by
    have hφd : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)).differentiableAt
    have hψd : DifferentiableAt ℝ ψ z := (hψ.differentiable (by simp)).differentiableAt
    change fderiv ℝ (φ * ψ) z (0, 1) = _
    rw [fderiv_mul hφd hψd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative]
    ring
  have hsum : (∫ z, dφ z * ψ z ∂μ) + ∫ z, φ z * dψ z ∂μ = 0 := by
    have hsum' : ∫ z, (dφ z * ψ z + φ z * dψ z) ∂μ = 0 := by
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (φ * ψ) z ∂μ := integral_congr_ae (Eventually.of_forall fun z => (hderiv z).symm)
        _ = 0 := hzero
    rw [integral_add hI₁ hI₂] at hsum'
    exact hsum'
  have hset : μ = (volume.prod volume).restrict (D.carrier ×ˢ Ioo b t) := by
    dsimp [μ]
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  calc
    _ = ∫ z, φ z * dψ z ∂μ := by rw [hset]; rfl
    _ = -∫ z, dφ z * ψ z ∂μ := by linarith
    _ = ∫ z in D.carrier ×ˢ Ioo b t, -dφ z * ψ z := by
      rw [hset]
      rw [Measure.volume_eq_prod]
      simp only [neg_mul]
      rw [← integral_neg]

private theorem horizon_gradient_added_bound {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, s ≤ t →
      (∫⁻ z in D.carrier ×ˢ Ioo s t,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) ≤
        ENNReal.ofReal (C * (t - s)) := by
  classical
  have hgradCont : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hφ.of_le (by norm_num))
  have hgradCompact : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcφ
  obtain ⟨M, hM⟩ := hgradCont.bounded_above_of_compact_support hgradCompact
  let B : ℝ := max M 0
  let V : ℝ := (volume D.carrier).toReal
  let C : ℝ := B ^ p.val * V
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hDvol : volume D.carrier ≠ ⊤ := D.geometry.2.2.1.measure_lt_top.ne
  refine ⟨C, hC, ?_⟩
  intro s t hst
  let A : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo s t
  have hgradBound (z : PParabolic.Space n × ℝ) :
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ≤ B :=
    (hM z).trans (le_max_left M 0)
  have hpoint (z : PParabolic.Space n × ℝ) :
      ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val ≤
        ENNReal.ofReal (B ^ p.val) := by
    calc
      _ = ENNReal.ofReal
          (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) :=
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le
      _ ≤ ENNReal.ofReal (B ^ p.val) :=
        ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (norm_nonneg _) (hgradBound z) p.pos.le)
  have hmass : (volume.prod volume) A = volume D.carrier * ENNReal.ofReal (t - s) := by
    dsimp [A]
    rw [Measure.prod_prod, Real.volume_Ioo]
  calc
    _ ≤ ∫⁻ z in A, ENNReal.ofReal (B ^ p.val) := by
      apply lintegral_mono
      intro z
      exact hpoint z
    _ = ENNReal.ofReal (B ^ p.val) * (volume.prod volume) A := by
      rw [Measure.volume_eq_prod]
      simp [A, lintegral_const, Measure.restrict_apply]
    _ = ENNReal.ofReal (C * (t - s)) := by
      have hvol : volume D.carrier = ENNReal.ofReal V :=
        (ENNReal.ofReal_toReal hDvol).symm
      rw [hmass, hvol]
      calc
        _ = ENNReal.ofReal (B ^ p.val * (V * (t - s))) := by
          rw [← ENNReal.ofReal_mul hV]
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B ^ p.val)]
        _ = ENNReal.ofReal (C * (t - s)) := by
          congr 1
          dsimp [C]
          ring

private theorem horizon_cylinder_decomposition {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b s t : ℝ)
    (hbs : b ≤ s) (hst : s ≤ t) :
    D.carrier ×ˢ Ioo b t =
      ((D.carrier ×ˢ Ioo b s) ∪ (D.carrier ×ˢ (Ioo b t ∩ {s}))) ∪
        (D.carrier ×ˢ Ioo s t) := by
  ext z
  constructor
  · rintro ⟨hx, htime⟩
    rcases lt_trichotomy z.2 s with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hx, htime.1, hlt⟩)
    · exact Or.inl (Or.inr ⟨hx, ⟨htime, Set.mem_singleton_iff.mpr heq⟩⟩)
    · exact Or.inr ⟨hx, hgt, htime.2⟩
  · rintro (⟨⟨hx, hbz, hzs⟩ | ⟨hx, ⟨htime, hzs⟩⟩⟩ | ⟨hx, hsz, hzt⟩)
    · exact ⟨hx, ⟨hbz, lt_of_lt_of_le hzs hst⟩⟩
    · exact ⟨hx, htime⟩
    · exact ⟨hx, ⟨lt_of_le_of_lt hbs hsz, hzt⟩⟩

private theorem horizon_slice_measure_zero {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b s t : ℝ) :
    (volume.prod volume) (D.carrier ×ˢ (Ioo b t ∩ {s})) = 0 := by
  rw [Measure.prod_prod]
  have hzero : volume (Ioo b t ∩ {s}) = 0 := by
    apply measure_mono_null (inter_subset_right)
    simp
  rw [hzero, mul_zero]

private theorem horizon_lintegral_split {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b s t : ℝ)
    (hbs : b ≤ s) (hst : s ≤ t)
    (f : PParabolic.Space n × ℝ → ℝ≥0∞) :
    (∫⁻ z in D.carrier ×ˢ Ioo b t, f z) =
      (∫⁻ z in D.carrier ×ˢ Ioo b s, f z) +
        ∫⁻ z in D.carrier ×ˢ Ioo s t, f z := by
  let A : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b s
  let C : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ (Ioo b t ∩ {s})
  let B : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo s t
  let μ : Measure (PParabolic.Space n × ℝ) := volume
  have hAC : Disjoint A C := by
    rw [Set.disjoint_left]
    intro z hzA hzC
    have hzs : z.2 = s := Set.mem_singleton_iff.mp hzC.2.2
    exact (ne_of_lt hzA.2.2) hzs
  have hACB : Disjoint (A ∪ C) B := by
    rw [Set.disjoint_left]
    intro z hzAC hzB
    rcases hzAC with hzA | hzC
    · exact (not_lt_of_ge (le_of_lt hzB.2.1)) hzA.2.2
    · have hzs : z.2 = s := Set.mem_singleton_iff.mp hzC.2.2
      simpa [hzs] using hzB.2.1
  have hCzero : μ.restrict C = 0 := by
    apply Measure.restrict_eq_zero.mpr
    simpa [C, μ, Measure.volume_eq_prod] using
      horizon_slice_measure_zero D b s t
  rw [horizon_cylinder_decomposition D b s t hbs hst]
  rw [lintegral_union (D.geometry.1.measurableSet.prod measurableSet_Ioo) hACB]
  rw [lintegral_union (D.geometry.1.measurableSet.prod
    (measurableSet_Ioo.inter (measurableSet_singleton s))) hAC]
  rw [show (∫⁻ z in C, f z) = 0 by
    change ∫⁻ z, f z ∂μ.restrict C = 0
    rw [hCzero, lintegral_zero_measure]]
  simp [A]

private theorem horizon_set_integral_split {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b s t : ℝ)
    (hbs : b ≤ s) (hst : s ≤ t)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∫ z in D.carrier ×ˢ Ioo b t, f z) =
      (∫ z in D.carrier ×ˢ Ioo b s, f z) +
        ∫ z in D.carrier ×ˢ Ioo s t, f z := by
  let A : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b s
  let C : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ (Ioo b t ∩ {s})
  let B : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo s t
  let μ : Measure (PParabolic.Space n × ℝ) := volume
  have hfint : Integrable f μ := hf.integrable_of_hasCompactSupport hfc
  have hAint : IntegrableOn f A μ := hfint.integrableOn
  have hCint : IntegrableOn f C μ := hfint.integrableOn
  have hBint : IntegrableOn f B μ := hfint.integrableOn
  have hAC : Disjoint A C := by
    rw [Set.disjoint_left]
    intro z hzA hzC
    have hzs : z.2 = s := Set.mem_singleton_iff.mp hzC.2.2
    exact (ne_of_lt hzA.2.2) hzs
  have hACB : Disjoint (A ∪ C) B := by
    rw [Set.disjoint_left]
    intro z hzAC hzB
    rcases hzAC with hzA | hzC
    · exact (not_lt_of_ge (le_of_lt hzB.2.1)) hzA.2.2
    · have hzs : z.2 = s := Set.mem_singleton_iff.mp hzC.2.2
      simpa [hzs] using hzB.2.1
  have hCzero : μ.restrict C = 0 := by
    apply Measure.restrict_eq_zero.mpr
    simpa [C, μ, Measure.volume_eq_prod] using
      horizon_slice_measure_zero D b s t
  have hCintzero : (∫ z in C, f z) = 0 := by
    change ∫ z, f z ∂μ.restrict C = 0
    rw [hCzero, integral_zero_measure]
  calc
    _ = ∫ z in (A ∪ C) ∪ B, f z := by
      rw [horizon_cylinder_decomposition D b s t hbs hst]
    _ = (∫ z in A ∪ C, f z) + ∫ z in B, f z := by
      exact setIntegral_union hACB
        (D.geometry.1.measurableSet.prod measurableSet_Ioo) hfint.integrableOn hBint
    _ = ((∫ z in A, f z) + ∫ z in C, f z) + ∫ z in B, f z := by
      rw [setIntegral_union hAC
        (D.geometry.1.measurableSet.prod
          (measurableSet_Ioo.inter (measurableSet_singleton s))) hAint hCint]
    _ = _ := by rw [hCintzero]; ring

private theorem horizon_cost_ne_top {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b t : ℝ)
    (hbt : b ≤ t) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    _root_.PParabolic.GeneralReference.truncatedWCost p D b t φ ≠ ⊤ := by
  rcases eq_or_lt_of_le hbt with heq | hlt
  · subst t
    rw [_root_.PParabolic.GeneralReference.truncatedWCost_eq_zero_at_bottom]
    exact ENNReal.zero_ne_top
  · exact _root_.PParabolic.GeneralReference.truncatedWCost_ne_top_of_smooth_compact
      hn p D b t hlt φ hφ hcφ

private theorem horizon_modulus_continuousOn
    (b : ℝ) (F : ℝ → ℝ) (C q : ℝ)
    (hq : 0 < q)
    (hmod : ∀ s t : ℝ, b ≤ s → s ≤ t →
      |F t - F s| ≤ C * (t - s) ^ q) :
    ContinuousOn F (Ici b) := by
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let g : ℝ → ℝ := fun y => C * |y - x| ^ q
  have habs : ContinuousAt (fun y : ℝ => |y - x|) x := by
    exact continuous_abs.continuousAt.comp (continuousAt_id.sub continuousAt_const)
  have hg : ContinuousAt g x := by
    dsimp [g]
    exact continuousAt_const.mul ((Real.continuous_rpow_const hq.le).continuousAt.comp habs)
  have hgx : g x = 0 := by
    simp [g, hq.ne']
  have hnear : g ⁻¹' Iio ε ∈ 𝓝 x :=
    hg.eventually (Iio_mem_nhds (by rw [hgx]; exact hε))
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, hδ, ?_⟩
  intro y hy hdist
  have hbound : |F y - F x| ≤ g y := by
    by_cases hxy : x ≤ y
    · have h := hmod x y hx hxy
      simpa [g, abs_of_nonneg (sub_nonneg.mpr hxy)] using h
    · have hyx : y ≤ x := le_of_not_ge hxy
      have h := hmod y x hy hyx
      rw [abs_sub_comm] at h
      simpa [g, abs_of_nonpos (sub_nonpos.mpr hyx)] using h
  have hgy : g y < ε := hδball (Metric.mem_ball.mpr hdist)
  calc
    dist (F y) (F x) = |F y - F x| := Real.dist_eq _ _
    _ ≤ g y := hbound
    _ < ε := hgy

/-- AKP Definition 2.6: the actual spatial-gradient cost and literal normalized smooth-test
supremum have quantitative moduli on every finite horizon. -/
theorem truncated_dual_sup_horizon_modulus {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    ∃ Cg Cd : ℝ, 0 ≤ Cg ∧ 0 ≤ Cd ∧
      ∀ s t : ℝ, b ≤ s → s ≤ t →
        |((∫⁻ z in D.carrier ×ˢ Ioo b t,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val).toReal) -
          ((∫⁻ z in D.carrier ×ˢ Ioo b s,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val).toReal)| ≤
            Cg * (t - s) ∧
        |((⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
              ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
                tsupport f ⊆ D.carrier ×ˢ Ioo b t ∧
                (∫⁻ z in D.carrier ×ˢ Ioo b t,
                  ENNReal.ofReal
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
            ENNReal.ofReal |∫ z in D.carrier ×ˢ Ioo b t,
              φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|).toReal) -
          ((⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
              ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
                tsupport f ⊆ D.carrier ×ˢ Ioo b s ∧
                (∫⁻ z in D.carrier ×ˢ Ioo b s,
                  ENNReal.ofReal
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
            ENNReal.ofReal |∫ z in D.carrier ×ˢ Ioo b s,
              φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|).toReal)| ≤
            Cd * (t - s) ^ (1 / p.dual.val) := by
  classical
  obtain ⟨Cg, hCg, hGadd⟩ := horizon_gradient_added_bound p D φ hφ hcφ
  obtain ⟨Cd, hCd, hNadd⟩ := _root_.PParabolic.GeneralReference.truncated_added_interval_pairing_bound
    hn p D φ hφ hcφ
  refine ⟨Cg, Cd, hCg, hCd, ?_⟩
  intro s t hbs hst
  let G (r : ℝ) : ℝ≥0∞ :=
    ∫⁻ z in D.carrier ×ˢ Ioo b r,
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
  let N (r : ℝ) : ℝ≥0∞ :=
    ⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ×ˢ Ioo b r ∧
          (∫⁻ z in D.carrier ×ˢ Ioo b r,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in D.carrier ×ˢ Ioo b r,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|
  have hcost (r : ℝ) : _root_.PParabolic.GeneralReference.truncatedWCost p D b r φ =
      G r + N r ^ p.dual.val := by
    rfl
  have hfinS : _root_.PParabolic.GeneralReference.truncatedWCost p D b s φ ≠ ⊤ :=
    horizon_cost_ne_top hn p D b s hbs φ hφ hcφ
  have hfinT : _root_.PParabolic.GeneralReference.truncatedWCost p D b t φ ≠ ⊤ :=
    horizon_cost_ne_top hn p D b t (le_trans hbs hst) φ hφ hcφ
  have hpartsS : G s ≠ ⊤ ∧ N s ^ p.dual.val ≠ ⊤ := by
    rw [hcost s] at hfinS
    exact ENNReal.add_ne_top.mp hfinS
  have hpartsT : G t ≠ ⊤ ∧ N t ^ p.dual.val ≠ ⊤ := by
    rw [hcost t] at hfinT
    exact ENNReal.add_ne_top.mp hfinT
  have hNfinS : N s ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos p.dual.pos] at hpartsS
    exact hpartsS.2 rfl
  have hNfinT : N t ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos p.dual.pos] at hpartsT
    exact hpartsT.2 rfl
  have hGmono : G s ≤ G t := by
    apply lintegral_mono_set
    exact Set.prod_mono (Subset.rfl) (Ioo_subset_Ioo le_rfl hst)
  have hGsplit := horizon_lintegral_split D b s t hbs hst
    (fun z => ENNReal.ofReal
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val)
  have hGadded : G t ≤ G s + ENNReal.ofReal (Cg * (t - s)) := by
    calc
      G t = G s + ∫⁻ z in D.carrier ×ˢ Ioo s t,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val := hGsplit
      _ ≤ G s + ENNReal.ofReal (Cg * (t - s)) := by
        exact add_le_add_right (hGadd s t hst) (G s)
  have hGupper : (G t).toReal ≤ (G s).toReal + Cg * (t - s) := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hpartsS.1, ENNReal.ofReal_ne_top⟩) hGadded
    rw [ENNReal.toReal_add hpartsS.1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hCg (sub_nonneg.mpr hst))] at h
    exact h
  have hGlower : (G s).toReal ≤ (G t).toReal := ENNReal.toReal_mono hpartsT.1 hGmono
  have hGabs : |(G t).toReal - (G s).toReal| ≤ Cg * (t - s) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hGlower)]
    linarith
  have hNmono : N s ≤ N t := horizon_test_mono p D b s t hst φ
  let K : ℝ := Cd * (t - s) ^ (1 / p.dual.val)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg hCd (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
  have hNupperEnn : N t ≤ N s + ENNReal.ofReal K := by
    refine iSup_le fun ψ => ?_
    let dφ := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
    let pairAdded : ℝ := ∫ z in D.carrier ×ˢ Ioo s t, -dφ z * ψ.val z
    let pairRestricted : ℝ := ∫ z in D.carrier ×ˢ Ioo b s, -dφ z * ψ.val z
    have hdφCont : Continuous dφ := by
      change Continuous (fun z => fderiv ℝ φ z (0, 1))
      exact (hφ.continuous_fderiv_apply (by simp)).comp
        (continuous_id.prodMk continuous_const)
    have hpairCont : Continuous (fun z => -dφ z * ψ.val z) :=
      hdφCont.neg.mul ψ.property.1.continuous
    have hpairCompact : HasCompactSupport (fun z => -dφ z * ψ.val z) :=
      ψ.property.2.1.mono' (by
        intro z hz
        apply subset_tsupport ψ.val
        apply Function.mem_support.mpr
        have hne : -dφ z * ψ.val z ≠ 0 := Function.mem_support.mp hz
        exact right_ne_zero_of_mul (by simpa using hne))
    have hparts := horizon_set_integral_split D b s t hbs hst
      (fun z => -dφ z * ψ.val z) hpairCont hpairCompact
    have hIBP := horizon_test_integral_by_parts D b t φ ψ.val
      hφ hcφ ψ.property.1 ψ.property.2.1 ψ.property.2.2.1
    have hpair :
        (∫ z in D.carrier ×ˢ Ioo b t,
          φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) =
          pairRestricted + pairAdded := by
      calc
        _ = ∫ z in D.carrier ×ˢ Ioo b t, -dφ z * ψ.val z := hIBP
        _ = pairRestricted + pairAdded := by
          simpa [pairRestricted, pairAdded] using hparts
    have hrestricted := _root_.PParabolic.GeneralReference.truncated_restricted_pairing_le
      hn p D b s t hbs hst φ hφ hcφ ψ
    have hadded : |pairAdded| ≤ K := by
      simpa [pairAdded, dφ, K] using hNadd b s t hbs hst ψ
    have hpairBound : ENNReal.ofReal |pairRestricted + pairAdded| ≤
        N s + ENNReal.ofReal K := by
      calc
        _ ≤ ENNReal.ofReal (|pairRestricted| + |pairAdded|) :=
          ENNReal.ofReal_le_ofReal (abs_add_le _ _)
        _ = ENNReal.ofReal |pairRestricted| + ENNReal.ofReal |pairAdded| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ N s + ENNReal.ofReal K :=
          add_le_add hrestricted (ENNReal.ofReal_le_ofReal hadded)
    rw [hpair]
    exact hpairBound
  have hNupperReal : (N t).toReal ≤ (N s).toReal + K := by
    have hsumfin : N s + ENNReal.ofReal K ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hNfinS, ENNReal.ofReal_ne_top⟩
    have h := ENNReal.toReal_mono hsumfin hNupperEnn
    rw [ENNReal.toReal_add hNfinS ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hK] at h
    exact h
  have hNlowerReal : (N s).toReal ≤ (N t).toReal :=
    ENNReal.toReal_mono hNfinT hNmono
  have hNabs : |(N t).toReal - (N s).toReal| ≤ K := by
    rw [abs_of_nonneg (sub_nonneg.mpr hNlowerReal)]
    linarith
  exact ⟨hGabs, by simpa [K] using hNabs⟩

/-- AKP Definition 2.6: the exact ENNReal truncated cost is continuous on the horizons at or
above its bottom time. -/
theorem continuousOn_truncatedWCost {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    ContinuousOn (fun t : ℝ => _root_.PParabolic.GeneralReference.truncatedWCost p D b t φ) (Ici b) := by
  classical
  obtain ⟨Cg, Cd, hCg, hCd, hmod⟩ :=
    truncated_dual_sup_horizon_modulus hn p D b φ hφ hcφ
  let G (r : ℝ) : ℝ≥0∞ :=
    ∫⁻ z in D.carrier ×ˢ Ioo b r,
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
  let N (r : ℝ) : ℝ≥0∞ :=
    ⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D.carrier ×ˢ Ioo b r ∧
          (∫⁻ z in D.carrier ×ˢ Ioo b r,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
      ENNReal.ofReal |∫ z in D.carrier ×ˢ Ioo b r,
        φ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|
  have hcost (r : ℝ) : _root_.PParabolic.GeneralReference.truncatedWCost p D b r φ =
      G r + N r ^ p.dual.val := by
    rfl
  have hGmod : ∀ s t : ℝ, b ≤ s → s ≤ t →
      |(G t).toReal - (G s).toReal| ≤ Cg * (t - s) ^ (1 : ℝ) := by
    intro s t hbs hst
    have h := (hmod s t hbs hst).1
    simpa [G, Real.rpow_one] using h
  have hNmod : ∀ s t : ℝ, b ≤ s → s ≤ t →
      |(N t).toReal - (N s).toReal| ≤
        Cd * (t - s) ^ (1 / p.dual.val) := by
    intro s t hbs hst
    exact (hmod s t hbs hst).2
  have hGcont : ContinuousOn (fun r => (G r).toReal) (Ici b) :=
    horizon_modulus_continuousOn b (fun r => (G r).toReal)
      Cg 1 (by norm_num) hGmod
  have hNcont : ContinuousOn (fun r => (N r).toReal) (Ici b) :=
    horizon_modulus_continuousOn b (fun r => (N r).toReal)
      Cd (1 / p.dual.val) (one_div_pos.mpr p.dual.pos) hNmod
  let H (r : ℝ) : ℝ := (G r).toReal + (N r).toReal ^ p.dual.val
  have hHcont : ContinuousOn H (Ici b) := by
    dsimp [H]
    exact hGcont.add
      ((Real.continuous_rpow_const p.dual.pos.le).comp_continuousOn hNcont)
  have hcost_eq (r : ℝ) (hr : b ≤ r) :
      _root_.PParabolic.GeneralReference.truncatedWCost p D b r φ = ENNReal.ofReal (H r) := by
    have hfin : _root_.PParabolic.GeneralReference.truncatedWCost p D b r φ ≠ ⊤ :=
      horizon_cost_ne_top hn p D b r hr φ hφ hcφ
    have hparts : G r ≠ ⊤ ∧ N r ^ p.dual.val ≠ ⊤ := by
      rw [hcost r] at hfin
      exact ENNReal.add_ne_top.mp hfin
    have hreal : (_root_.PParabolic.GeneralReference.truncatedWCost p D b r φ).toReal = H r := by
      rw [hcost r, ENNReal.toReal_add hparts.1 hparts.2,
        ← ENNReal.toReal_rpow]
    calc
      _root_.PParabolic.GeneralReference.truncatedWCost p D b r φ =
          ENNReal.ofReal (_root_.PParabolic.GeneralReference.truncatedWCost p D b r φ).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
      _ = ENNReal.ofReal (H r) := by rw [hreal]
  have hENNcont : ContinuousOn (fun r => ENNReal.ofReal (H r)) (Ici b) :=
    ENNReal.continuous_ofReal.comp_continuousOn hHcont
  apply hENNcont.congr
  intro r hr
  exact hcost_eq r hr

private theorem assembly_unique_positive_root_of_endpoint_data
    (R : ℝ → ℝ) (cInf : ℝ) (hcInf : 0 < cInf)
    (hRcont : ContinuousOn R (Ioi 0))
    (hRmono : ∀ x y, 0 < x → 0 < y → x < y → R y ≤ R x)
    (hRzero : Tendsto R (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (𝓝 cInf))
    (hRinf : Tendsto R atTop (𝓝 0)) :
    ∃! x : ℝ, 0 < x ∧ x ^ 2 = R x := by
  have hsmallR : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)), cInf / 2 < R x := by
    exact hRzero.eventually (Ioi_mem_nhds (by linarith [hcInf]))
  have hsmallX : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)), x < 1 := by
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have hsmallSq : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)), x ^ 2 < cInf / 2 := by
    have hhalf : 0 < cInf / 2 := by positivity
    have hcont : ContinuousAt (fun x : ℝ => x ^ 2) (0 : ℝ) := continuousAt_id.pow 2
    have hmem : (0 : ℝ) ^ 2 < cInf / 2 := by simpa using hhalf
    exact (hcont.eventually (Iio_mem_nhds hmem)).filter_mono nhdsWithin_le_nhds
  have hsmallPos : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)), 0 < x := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))] with x hx
    exact hx
  obtain ⟨a, ⟨⟨haR, haX⟩, haSq⟩, ha0⟩ := (((hsmallR.and hsmallX).and hsmallSq).and hsmallPos).exists
  have hlargeR : ∀ᶠ x in atTop, R x < 1 := by
    exact hRinf.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlargeX : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  obtain ⟨b, hbR, hbX⟩ := (hlargeR.and hlargeX).exists
  have hab : a ≤ b := le_trans (le_of_lt haX) (le_of_lt hbX)
  let F : ℝ → ℝ := fun x => x ^ 2 - R x
  have hFcont : ContinuousOn F (Icc a b) := by
    have hpow : ContinuousOn (fun x : ℝ => x ^ 2) (Icc a b) :=
      continuousOn_id.pow 2
    have hR' : ContinuousOn R (Icc a b) := hRcont.mono (by
      intro x hx
      exact lt_of_lt_of_le ha0 hx.1)
    exact hpow.sub hR'
  have hFa : F a < 0 := by
    simp only [F]
    nlinarith
  have hFb : 0 < F b := by
    simp only [F]
    nlinarith
  have h0mem : 0 ∈ Icc (F a) (F b) := by
    constructor <;> linarith
  have h0 : 0 ∈ F '' Icc a b := intermediate_value_Icc hab hFcont h0mem
  obtain ⟨x, hxI, hxF⟩ := h0
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hxI.1
  have hxroot : x ^ 2 = R x := by
    dsimp [F] at hxF
    linarith
  refine ⟨x, ⟨hx0, hxroot⟩, ?_⟩
  intro y hy
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hRy := hRmono y x hy.1 hx0 hlt
    have hsq : 0 < (x - y) * (x + y) :=
      mul_pos (sub_pos.mpr hlt) (by linarith)
    nlinarith
  · have hRy := hRmono x y hx0 hy.1 hgt
    have hsq : 0 < (y - x) * (x + y) :=
      mul_pos (sub_pos.mpr hgt) (by linarith)
    nlinarith

/-- AKP Definition 2.6 and Section 2.3: the actual smooth compact competitor has one unique
nonnegative intrinsic root, and every positive-cost competitor has one unique
positive root for its literal truncated cost. -/
theorem existsUnique_intrinsic_clock_root {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (T S : ℝ)
    (hT : 0 < T) (hS : 0 < S)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D.carrier ×ˢ Set.Iio S) :
    (∃! lam : ℝ, 0 ≤ lam ∧
      ENNReal.ofReal (lam ^ 2) =
        _root_.PParabolic.GeneralReference.intrinsicEquationCost p D T S φ lam) ∧
    (_root_.PParabolic.GeneralReference.truncatedWCost p D 0 S φ ≠ 0 →
      ∃! lam : ℝ, 0 < lam ∧
        ENNReal.ofReal (lam ^ 2) =
          _root_.PParabolic.GeneralReference.truncatedWCost p D 0
            (T * Real.rpow lam (2 - p.val)) φ) := by
  let C : ℝ≥0∞ := _root_.PParabolic.GeneralReference.truncatedWCost p D 0 S φ
  have hCfinite : C ≠ ⊤ := by
    exact _root_.PParabolic.GeneralReference.truncatedWCost_ne_top_of_smooth_compact_support
      hn p D 0 S hS φ hφ hcφ hsφ S
  by_cases hCzero : C = 0
  · have hzero := _root_.PParabolic.GeneralReference.intrinsic_zero_root_unique
      p D T S φ hcφ hsφ hCzero
    refine ⟨hzero, ?_⟩
    intro hCne
    exact (hCne hCzero).elim
  · have hCpos : 0 < C := lt_of_le_of_ne bot_le (Ne.symm hCzero)
    let cInf : ℝ := C.toReal
    have hcInf : 0 < cInf := ENNReal.toReal_pos hCzero hCfinite
    let K : ℝ → ℝ≥0∞ := fun t => _root_.PParabolic.GeneralReference.truncatedWCost p D 0 t φ
    have hcostFinite (t : ℝ) : K t ≠ ⊤ := by
      simpa [K] using (_root_.PParabolic.GeneralReference.truncatedWCost_ne_top_of_smooth_compact_support
        hn p D 0 S hS φ hφ hcφ hsφ t)
    have hKcont : ContinuousOn K (Ici 0) := by
      change ContinuousOn (fun t : ℝ => _root_.PParabolic.GeneralReference.truncatedWCost p D 0 t φ) (Ici 0)
      exact continuousOn_truncatedWCost hn p D 0 φ hφ hcφ
    have hKrealCont : ContinuousOn (fun t : ℝ => (K t).toReal) (Ici 0) := by
      intro t ht
      have hinner : ContinuousWithinAt K (Ici 0) t := hKcont.continuousWithinAt ht
      have houter : ContinuousAt ENNReal.toReal (K t) :=
        ENNReal.continuousAt_toReal (hcostFinite t)
      exact houter.comp_continuousWithinAt hinner
    let H : ℝ → ℝ := fun lam => T * Real.rpow lam (2 - p.val)
    let R : ℝ → ℝ := fun lam => (K (H lam)).toReal
    have hRcont : ContinuousOn R (Ioi 0) := by
      intro lam hlam
      have hHcont : ContinuousAt H lam := by
        dsimp [H]
        exact continuousAt_const.mul
          (Real.continuousAt_rpow_const lam (2 - p.val) (Or.inl hlam.ne'))
      have hHwithin : ContinuousWithinAt H (Ioi 0) lam := hHcont.continuousWithinAt
      have hHmaps : MapsTo H (Ioi 0) (Ici 0) := by
        intro x hx
        dsimp [H]
        exact Set.mem_Ici.mpr (le_of_lt (mul_pos hT (Real.rpow_pos_of_pos hx _)))
      have houter : ContinuousWithinAt (fun t : ℝ => (K t).toReal)
          (Ici 0) (H lam) := hKrealCont.continuousWithinAt (hHmaps hlam)
      have hcomp := houter.comp hHwithin hHmaps
      change ContinuousWithinAt (fun x : ℝ => (K (H x)).toReal) (Ioi 0) lam
      exact hcomp
    have hRmono : ∀ x y, 0 < x → 0 < y → x < y → R y ≤ R x := by
      intro x y hx hy hxy
      have hhor : T * Real.rpow y (2 - p.val) ≤
          T * Real.rpow x (2 - p.val) := by
        apply mul_le_mul_of_nonneg_left _ hT.le
        exact Real.rpow_le_rpow_of_nonpos hx hxy.le (by linarith)
      have hcost := _root_.PParabolic.GeneralReference.truncatedWCost_mono p D 0
        (T * Real.rpow y (2 - p.val))
        (T * Real.rpow x (2 - p.val)) hhor φ
      exact ENNReal.toReal_mono
        (hcostFinite (T * Real.rpow x (2 - p.val))) hcost
    have hcostAtZero := _root_.PParabolic.GeneralReference.intrinsic_cost_tendsto_atZero
      p hp D 0 T S hT φ hcφ hsφ
    have hRzero : Tendsto R (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 cInf) := by
      have hcostAtZeroK : Tendsto (fun lam : ℝ => K (H lam))
          (nhdsWithin 0 (Ioi 0)) (𝓝 C) := by
        simpa [K, H, C] using hcostAtZero
      have h := (ENNReal.continuousAt_toReal hCfinite).tendsto.comp hcostAtZeroK
      change Tendsto (fun lam : ℝ => (K (H lam)).toReal)
        (nhdsWithin 0 (Ioi 0)) (𝓝 C.toReal)
      exact h
    have hexp : 2 - p.val = -(p.val - 2) := by ring
    have hpow : Tendsto (fun lam : ℝ => Real.rpow lam (2 - p.val))
        atTop (𝓝 0) := by
      simpa only [Real.rpow_eq_pow, hexp] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < p.val - 2))
    have hhorTop : Tendsto
        (fun lam : ℝ => T * Real.rpow lam (2 - p.val)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    have hhorIci : Tendsto
        (fun lam : ℝ => T * Real.rpow lam (2 - p.val)) atTop
        (nhdsWithin (0 : ℝ) (Ici 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hhorTop, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact Set.mem_Ici.mpr (le_of_lt (mul_pos hT (Real.rpow_pos_of_pos hlam _)))
    have hcostBottom : Tendsto (fun lam : ℝ => K (H lam)) atTop (𝓝 0) := by
      have hH : Tendsto H atTop (nhdsWithin (0 : ℝ) (Ici 0)) := by
        simpa [H] using hhorIci
      have h := (hKcont.continuousWithinAt (show (0 : ℝ) ∈ Ici 0 by simp)).tendsto.comp hH
      change Tendsto (fun lam : ℝ => K (H lam)) atTop (𝓝 (K 0)) at h
      simpa [K, _root_.PParabolic.GeneralReference.truncatedWCost_eq_zero_at_bottom] using h
    have hRinf : Tendsto R atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hcostBottom
      change Tendsto (fun lam : ℝ => (K (H lam)).toReal) atTop (𝓝 0)
      exact h
    have hRroot := assembly_unique_positive_root_of_endpoint_data
      R cInf hcInf hRcont hRmono hRzero hRinf
    obtain ⟨lam, ⟨hlam, hlamroot⟩, hRunique⟩ := hRroot
    have hcostLamFinite :
        _root_.PParabolic.GeneralReference.truncatedWCost p D 0
          (T * Real.rpow lam (2 - p.val)) φ ≠ ⊤ :=
      hcostFinite (T * Real.rpow lam (2 - p.val))
    have hcostLam :
        _root_.PParabolic.GeneralReference.truncatedWCost p D 0
          (T * Real.rpow lam (2 - p.val)) φ = ENNReal.ofReal (R lam) := by
      simpa [K, H, R] using (ENNReal.ofReal_toReal hcostLamFinite).symm
    have hroot : ENNReal.ofReal (lam ^ 2) =
        _root_.PParabolic.GeneralReference.truncatedWCost p D 0
          (T * Real.rpow lam (2 - p.val)) φ := by
      rw [hcostLam, hlamroot]
    have hpositive : ∃! x : ℝ, 0 < x ∧
        ENNReal.ofReal (x ^ 2) = _root_.PParabolic.GeneralReference.truncatedWCost p D 0
          (T * Real.rpow x (2 - p.val)) φ := by
      refine ⟨lam, ⟨hlam, hroot⟩, ?_⟩
      intro x hx
      exact _root_.PParabolic.GeneralReference.intrinsic_positive_root_unique p hp D 0 T hT φ
        hx.1 hlam hx.2 hroot
    have hnonnegative : ∃! x : ℝ, 0 ≤ x ∧
        ENNReal.ofReal (x ^ 2) = _root_.PParabolic.GeneralReference.intrinsicEquationCost p D T S φ x := by
      refine ⟨lam, ?_, ?_⟩
      · constructor
        · exact le_of_lt hlam
        · simpa [_root_.PParabolic.GeneralReference.intrinsicEquationCost, hlam] using hroot
      · intro x hx
        have hxne : x ≠ 0 := by
          intro hx0
          subst x
          have hzero : C = 0 := by
            simpa [_root_.PParabolic.GeneralReference.intrinsicEquationCost] using hx.2.symm
          exact hCzero hzero
        have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxne)
        exact _root_.PParabolic.GeneralReference.intrinsic_positive_root_unique p hp D 0 T hT φ
          hxpos hlam (by simpa [_root_.PParabolic.GeneralReference.intrinsicEquationCost, hxpos] using hx.2)
          (by simpa [_root_.PParabolic.GeneralReference.intrinsicEquationCost, hlam] using hroot)
    exact ⟨hnonnegative, fun _ => hpositive⟩

end PParabolic.GeneralReference

end
