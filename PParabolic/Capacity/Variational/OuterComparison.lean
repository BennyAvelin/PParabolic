/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.Variational.FiniteEnergyComparison
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ParabolicCapacity
import PParabolic.Capacity.Compact.DecreasingMass
import PParabolic.Capacity.Variational.IntrinsicNormalization
import PParabolic.Capacity.Variational.NormalizedTraceBound
import PParabolic.Capacity.Variational.OuterEnergyApproximation
import PParabolic.Capacity.Variational.TruncatedCost
import PParabolic.Existence.HomogeneousReplacement.Terminal.UniformEnergy
import PParabolic.GeneralReference.Capacity.ParabolicCapacityTopIndependent
import PParabolic.GeneralReference.Capacity.DatumExtensionality
import PParabolic.GeneralReference.Capacity.UnitHeightDatum
import PParabolic.Obstacle.Reduction.OuterCompactApproximation

/-! Finite-union and compact-set variational capacity comparisons. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.GeneralReference

private theorem energy_datum_parabolicCapacity_eq {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp2 : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (hbottom : d.bottom = 0)
    (hheight : d.height = 1) (lam : ℝ) (hlam : 0 < lam)
    (htrans : d.compactSet ⊆ d.domain.carrier ×ˢ
      Set.Ioo 0 (d.top * Real.rpow lam (2 - p.val))) :
    GeneralReference.parabolicCapacity hn p (Or.inr hp2)
        (intrinsicEnergyDatum d p lam hbottom hlam htrans) =
      GeneralReference.parabolicCapacity hn p (Or.inr hp2) d := by
  let e := intrinsicEnergyDatum d p lam hbottom hlam htrans
  have heBottom : e.bottom = 0 := by
    simp [e, intrinsicEnergyDatum]
  have heTop : e.top = d.top * Real.rpow lam (2 - p.val) := by
    simp [e, intrinsicEnergyDatum]
  have hdTopPos : 0 < d.top := by
    rw [← hbottom]
    exact d.bottom_lt_top
  have heTopPos : 0 < e.top := by
    rw [heTop]
    exact mul_pos hdTopPos (Real.rpow_pos_of_pos hlam _)
  let c := max d.top e.top
  have hcPos : 0 < c := lt_of_lt_of_le hdTopPos (le_max_left _ _)
  have hdc : d.bottom < c := by rw [hbottom]; exact hcPos
  have hec : e.bottom < c := by rw [heBottom]; exact hcPos
  have hKD : d.compactSet ⊆
      PParabolic.spaceTimeCylinder d.domain.carrier d.bottom c := by
    intro z hz
    have hz' := d.subset hz
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Set.Ioo d.bottom d.top at hz'
    rcases hz' with ⟨hx, ht⟩
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Set.Ioo d.bottom c
    exact ⟨hx, ⟨ht.1, lt_of_lt_of_le ht.2 (le_max_left _ _)⟩⟩
  have hKE : e.compactSet ⊆
      PParabolic.spaceTimeCylinder e.domain.carrier e.bottom c := by
    intro z hz
    have hz' := e.subset hz
    change z.1 ∈ e.domain.carrier ∧ z.2 ∈ Set.Ioo e.bottom e.top at hz'
    rcases hz' with ⟨hx, ht⟩
    change z.1 ∈ e.domain.carrier ∧ z.2 ∈ Set.Ioo e.bottom c
    exact ⟨hx, ⟨ht.1, lt_of_lt_of_le ht.2 (le_max_right _ _)⟩⟩
  let dC : GeneralReference.CapacityDatum n :=
    { d with top := c, bottom_lt_top := hdc, subset := hKD }
  let eC : GeneralReference.CapacityDatum n :=
    { e with top := c, bottom_lt_top := hec, subset := hKE }
  have hCeq : eC = dC := by
    cases d with
    | mk ref height compact hpos hcompact hsubset =>
      cases ref with
      | mk domain bottom top hbt =>
        change bottom = 0 at hbottom
        subst bottom
        change height = 1 at hheight
        subst height
        simp [eC, dC, e, c, intrinsicEnergyDatum]
  have hdCapacity := GeneralReference.parabolicCapacity_top_independent
    hn p ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) d c hdc hKD
  have heCapacity := GeneralReference.parabolicCapacity_top_independent
    hn p ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) e c hec hKE
  calc
    GeneralReference.parabolicCapacity hn p
        ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) e =
        GeneralReference.parabolicCapacity hn p
          ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) eC :=
      heCapacity.symm
    _ = GeneralReference.parabolicCapacity hn p
          ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) dC := by
      rw [hCeq]
    _ = GeneralReference.parabolicCapacity hn p
          ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) d := hdCapacity

/-- For bottom-zero, unit-height data on sufficiently long horizons, bound the
finite variational capacity of a finite box union by a multiple of its
parabolic capacity. The coefficient depends on `n,p`, and the horizon threshold
can also depend on the reference domain. A positive intrinsic root requires
the compact set to lie in the transformed window. -/
theorem finiteVariationalCapacity_le_parabolicCapacity_of_box_union {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 1 < C ∧
      ∀ D : GeneralReference.ReferenceDomain n, ∃ T_D : ℝ, 0 < T_D ∧
        ∀ d : GeneralReference.CapacityDatum n, d.domain = D →
          d.bottom = 0 → d.height = 1 → T_D ≤ d.top →
          ∀ (m : ℕ) (lo hi : Fin m → Space n) (s t : Fin m → ℝ),
            (∀ j i, lo j i < hi j i) → (∀ j, s j < t j) →
            d.compactSet = ⋃ j : Fin m,
              Set.Icc (lo j) (hi j) ×ˢ Set.Icc (s j) (t j) →
            ∀ lam : ℝ, 0 ≤ lam →
              ENNReal.ofReal (lam ^ 2) =
                finiteVariationalCapacity p d.domain d.top d.compactSet →
              (lam = 0 ∨ d.compactSet ⊆ d.domain.carrier ×ˢ
                Set.Ioo 0 (d.top * Real.rpow lam (2 - p.val))) →
              finiteVariationalCapacity p d.domain d.top d.compactSet ≤
                ENNReal.ofReal C * GeneralReference.parabolicCapacity hn p
                  ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) d := by
  let A : ℝ :=
    12 * (2 * 8 ^ n) ^ p.val * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p
  let C : ℝ := 1 + 2 * A
  have hCp : 0 < PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p :=
    PParabolic.Existence.Internal.Replacement.backward_energy_order_cp_pos p
  have hA : 0 < A := by
    dsimp [A]
    positivity
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    nlinarith
  · intro D
    obtain ⟨T_D, hT_D, _htrace⟩ :=
      slice_energy_le_const_of_large_horizon_and_unit_cost hn p hp2 D
    refine ⟨T_D, hT_D, ?_⟩
    intro d hdomain hbottom hheight hlarge m lo hi s t hbox htime hK
      lam hlam hroot htrans
    subst D
    let V := finiteVariationalCapacity p d.domain d.top d.compactSet
    by_cases hzero : lam = 0
    · have hVzero : V = 0 := by
        dsimp [V]
        rw [← hroot, hzero]
        norm_num
      change V ≤ ENNReal.ofReal C * GeneralReference.parabolicCapacity hn p
        ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) d
      rw [hVzero]
      exact bot_le
    · have hlampos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hzero)
      rcases htrans with hrootzero | htrans
      · exact (hzero hrootzero).elim
      · let e := intrinsicEnergyDatum d p lam hbottom hlampos htrans
        have hforward := finiteVariationalCapacity_le_energyCapacity hn p hp2 d
          hbottom hheight m lo hi s t hbox htime hK lam hlampos hroot htrans
        have henergy : energyCapacity p e ≤
            (2 : ℝ≥0∞) * GeneralReference.parabolicCapacity hn p
              (Or.inr hp2) e := by
          have hpW : IsWienerExponent n p :=
            (PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)
          have h := energyCapacity_le_parabolicCapacity_unitHeight hn p hpW hp2 e
          dsimp only at h
          have heHeight : e.height = 1 := by
            simp [e, intrinsicEnergyDatum, hheight]
          have heOne :
              ({ e with height := 1, height_pos := by norm_num } :
                GeneralReference.CapacityDatum n) = e := by
            cases d with
            | mk ref height compact hpos hcompact hsubset =>
              change height = 1 at hheight
              subst height
              rfl
          simpa only [heOne] using h
        have hcapacity := energy_datum_parabolicCapacity_eq
          hn p hp2 d hbottom hheight lam hlampos htrans
        have hmul : ENNReal.ofReal A *
              ((2 : ℝ≥0∞) * GeneralReference.parabolicCapacity hn p
                ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) e) =
            ENNReal.ofReal (2 * A) * GeneralReference.parabolicCapacity hn p
              ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) d := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
            ← mul_assoc, ← ENNReal.ofReal_mul hA.le]
          rw [show A * 2 = 2 * A by ring, hcapacity]
        have hcoeff : ENNReal.ofReal (2 * A) ≤ ENNReal.ofReal C := by
          apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).2
          dsimp [C]
          linarith
        calc
          V ≤ ENNReal.ofReal A * energyCapacity p e := by
            simpa [V, e, intrinsicEnergyDatum] using hforward
          _ ≤ ENNReal.ofReal A *
                ((2 : ℝ≥0∞) * GeneralReference.parabolicCapacity hn p
                  ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) e) :=
              mul_le_mul_right henergy (ENNReal.ofReal A)
          _ = ENNReal.ofReal (2 * A) *
                GeneralReference.parabolicCapacity hn p
                  ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) d := hmul
          _ ≤ ENNReal.ofReal C *
                GeneralReference.parabolicCapacity hn p
                  ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp2)) d :=
              mul_le_mul_left hcoeff _

private theorem measure_finite_variationalCapacity_mono {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (T : ℝ)
    (K L : Set (Space n × ℝ)) (hKL : K ⊆ L) :
    finiteVariationalCapacity p D T K ≤
      finiteVariationalCapacity p D T L := by
  unfold finiteVariationalCapacity
  apply le_sInf
  intro a ha
  rcases ha with ⟨φ, S, lam, hφ, hcφ, hsφ, hS, hmajor, hlam, ha, hroot⟩
  apply sInf_le
  refine ⟨φ, S, lam, hφ, hcφ, hsφ, hS, ?_, hlam, ha, hroot⟩
  intro z
  by_cases hzK : z ∈ K
  · have hzL : z ∈ L := hKL hzK
    rw [Set.indicator_of_mem hzK]
    have h := hmajor z
    rw [Set.indicator_of_mem hzL] at h
    exact h
  · rw [Set.indicator_of_notMem hzK]
    by_cases hzL : z ∈ L
    · have h := hmajor z
      rw [Set.indicator_of_mem hzL] at h
      exact le_trans (by norm_num) h
    · have h := hmajor z
      rw [Set.indicator_of_notMem hzL] at h
      exact h

private theorem measure_testSpatialGradient_smul {n : ℕ}
    (a : ℝ) (φ : Space n × ℝ → ℝ) (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (z : Space n × ℝ) :
    Equation.LocalEnergy.Weak.testSpatialGradient (a • φ) z =
      a • Equation.LocalEnergy.Weak.testSpatialGradient φ z := by
  unfold Equation.LocalEnergy.Weak.testSpatialGradient
  rw [fderiv_const_smul (hφ.differentiable (by simp) z)]
  rfl

private theorem measure_truncated_wcost_smul_formula {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (T : ℝ)
    (φ : Space n × ℝ → ℝ) (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (hcφ : HasCompactSupport φ) (a : ℝ) (ha : 1 ≤ a) :
    truncatedWCost p D 0 T (a • φ) =
      ENNReal.ofReal a ^ p.val *
          (∫⁻ z in D.carrier ×ˢ Ioo (0 : ℝ) T,
            ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) +
        ENNReal.ofReal a ^ p.dual.val *
          (⨆ ψ : {f : Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
              tsupport f ⊆ D.carrier ×ˢ Ioo (0 : ℝ) T ∧
              (∫⁻ z in D.carrier ×ˢ Ioo (0 : ℝ) T,
                ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^
                  p.val) ≤ 1},
            ENNReal.ofReal |∫ z in D.carrier ×ˢ Ioo (0 : ℝ) T,
              φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
              p.dual.val := by
  let U : Set (Space n × ℝ) := D.carrier ×ˢ Ioo (0 : ℝ) T
  let μ := volume.restrict U
  let A : ℝ≥0∞ := ENNReal.ofReal a
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have hA : 1 ≤ A := by simpa [A] using ENNReal.ofReal_le_ofReal ha
  have hgrad (z : Space n × ℝ) :
      ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient (a • φ) z‖ ^ p.val =
        A ^ p.val *
          ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val := by
    rw [measure_testSpatialGradient_smul a φ hφ z, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha0]
    calc
      ENNReal.ofReal
          (a * ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖) ^ p.val =
        ENNReal.ofReal
          ((a * ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖) ^ p.val) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg ha0 (norm_nonneg _)) p.pos.le]
      _ = ENNReal.ofReal (a ^ p.val *
          ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) := by
            rw [Real.mul_rpow ha0 (norm_nonneg _)]
      _ = ENNReal.ofReal (a ^ p.val) *
          ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg ha0 _),
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
      _ = A ^ p.val *
          ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val := by
            rw [ENNReal.ofReal_rpow_of_nonneg ha0 p.pos.le,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  have hgradCost :
      (∫⁻ z in U,
        ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient (a • φ) z‖ ^ p.val) =
      A ^ p.val *
        (∫⁻ z in U,
          ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val) := by
    change (∫⁻ z, ENNReal.ofReal
      ‖Equation.LocalEnergy.Weak.testSpatialGradient (a • φ) z‖ ^ p.val ∂μ) = _
    calc
      _ = ∫⁻ z, A ^ p.val *
          ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val ∂μ := by
          apply lintegral_congr_ae
          exact Filter.Eventually.of_forall hgrad
      _ = A ^ p.val * (∫⁻ z,
          ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val ∂μ) := by
          have hcoeff : A ^ p.val ≠ (⊤ : ℝ≥0∞) :=
            ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top
          rw [lintegral_const_mul' _ _ hcoeff]
  let Test := {f : Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∫⁻ z in U,
        ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1}
  let S : ℝ≥0∞ := ⨆ ψ : Test,
    ENNReal.ofReal |∫ z in U,
      φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|
  have hdualSup : (⨆ ψ : Test,
      ENNReal.ofReal |∫ z in U,
        (a • φ) z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) = A * S := by
    calc
      _ = ⨆ ψ : Test, A * ENNReal.ofReal |∫ z in U,
          φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z| := by
          apply iSup_congr
          intro ψ
          let f := fun z : Space n × ℝ =>
            φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z
          have htime : Continuous (fun z : Space n × ℝ =>
              Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) := by
            change Continuous (fun z => fderiv ℝ ψ.val z (0, 1))
            exact (ψ.property.1.continuous_fderiv_apply (by simp)).comp
              (continuous_id.prodMk continuous_const)
          have hfcont : Continuous f := hφ.continuous.mul htime
          have hfsupport : Function.support f ⊆ tsupport φ := by
            intro z hz
            apply subset_tsupport φ
            apply Function.mem_support.mpr
            exact left_ne_zero_of_mul (Function.mem_support.mp (by simpa [f] using hz))
          have hfc : HasCompactSupport f := hcφ.mono' hfsupport
          have hIntVol : Integrable f volume := hfcont.integrable_of_hasCompactSupport hfc
          have hInt : Integrable f (volume.restrict U) :=
            hIntVol.mono_measure Measure.restrict_le_self
          have hpair : (∫ z in U,
              (a • φ) z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) =
              a * (∫ z in U,
                φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) := by
            change (∫ z, (a • φ) z *
              Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z ∂μ) = _
            calc
              _ = ∫ z, a • (φ z *
                  Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) ∂μ := by
                  apply integral_congr_ae
                  filter_upwards with z
                  change a * φ z *
                    Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z = _
                  ring
              _ = _ := by
                  rw [integral_smul]
                  rfl
          rw [hpair, abs_mul, abs_of_nonneg ha0, ENNReal.ofReal_mul ha0]
      _ = A * S := by rw [ENNReal.mul_iSup]
  change
    (∫⁻ z in U,
      ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient (a • φ) z‖ ^ p.val) +
      (⨆ ψ : Test,
        ENNReal.ofReal |∫ z in U,
          (a • φ) z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
        p.dual.val = _
  rw [hgradCost, hdualSup, ENNReal.mul_rpow_of_nonneg A S p.dual.pos.le]

private theorem measure_truncated_wcost_smul_le {n : ℕ}
    (p : Exponent) (hp : 2 < p.val)
    (D : GeneralReference.ReferenceDomain n) (T : ℝ)
    (φ : Space n × ℝ → ℝ) (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (hcφ : HasCompactSupport φ) (a : ℝ) (ha : 1 ≤ a) :
    truncatedWCost p D 0 T (a • φ) ≤
      ENNReal.ofReal (a ^ p.val) * truncatedWCost p D 0 T φ := by
  let A : ℝ≥0∞ := ENNReal.ofReal a
  have hA : 1 ≤ A := by simpa [A] using ENNReal.ofReal_le_ofReal ha
  have hdualExp : p.dual.val ≤ p.val := by
    rw [Exponent.dual_val, p.real_holder_conjugate.conjugate_eq]
    apply (div_le_iff₀ (sub_pos.mpr p.one_lt)).2
    nlinarith [mul_nonneg (by linarith : 0 ≤ p.val)
      (by linarith : 0 ≤ p.val - 2)]
  have hpower : A ^ p.dual.val ≤ A ^ p.val :=
    ENNReal.rpow_le_rpow_of_exponent_le hA hdualExp
  let G := ∫⁻ z in D.carrier ×ˢ Ioo (0 : ℝ) T,
    ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
  let S := ⨆ ψ : {f : Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ Ioo (0 : ℝ) T ∧
        (∫⁻ z in D.carrier ×ˢ Ioo (0 : ℝ) T,
          ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
    ENNReal.ofReal |∫ z in D.carrier ×ˢ Ioo (0 : ℝ) T,
      φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|
  rw [measure_truncated_wcost_smul_formula p D T φ hφ hcφ a ha]
  rw [← ENNReal.ofReal_rpow_of_nonneg (le_trans (by norm_num) ha) p.pos.le]
  change A ^ p.val * G + A ^ p.dual.val * S ^ p.dual.val ≤
    A ^ p.val * (G + S ^ p.dual.val)
  rw [mul_add]
  apply add_le_add
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right hpower bot_le

private theorem measure_truncated_wcost_le_smul {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (T : ℝ)
    (φ : Space n × ℝ → ℝ) (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (hcφ : HasCompactSupport φ) (a : ℝ) (ha : 1 ≤ a) :
    truncatedWCost p D 0 T φ ≤
      truncatedWCost p D 0 T (a • φ) := by
  let A : ℝ≥0∞ := ENNReal.ofReal a
  let G := ∫⁻ z in D.carrier ×ˢ Ioo (0 : ℝ) T,
    ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
  let S := ⨆ ψ : {f : Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ Ioo (0 : ℝ) T ∧
        (∫⁻ z in D.carrier ×ˢ Ioo (0 : ℝ) T,
          ENNReal.ofReal ‖Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1},
    ENNReal.ofReal |∫ z in D.carrier ×ˢ Ioo (0 : ℝ) T,
      φ z * Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|
  have hA : 1 ≤ A := by simpa [A] using ENNReal.ofReal_le_ofReal ha
  have hAp : 1 ≤ A ^ p.val := by
    calc
      1 = A ^ (0 : ℝ) := by simp
      _ ≤ A ^ p.val := ENNReal.rpow_le_rpow_of_exponent_le hA p.pos.le
  have hApdual : 1 ≤ A ^ p.dual.val := by
    calc
      1 = A ^ (0 : ℝ) := by simp
      _ ≤ A ^ p.dual.val := ENNReal.rpow_le_rpow_of_exponent_le hA p.dual.pos.le
  rw [measure_truncated_wcost_smul_formula p D T φ hφ hcφ a ha]
  change G + S ^ p.dual.val ≤
    A ^ p.val * G + A ^ p.dual.val * S ^ p.dual.val
  apply add_le_add
  · calc
      G = 1 * G := by simp
      _ ≤ A ^ p.val * G := mul_le_mul_of_nonneg_right hAp bot_le
  · calc
      S ^ p.dual.val = 1 * S ^ p.dual.val := by simp
      _ ≤ A ^ p.dual.val * S ^ p.dual.val :=
        mul_le_mul_of_nonneg_right hApdual bot_le

private theorem measure_positive_root_le_of_cost_bound {n : ℕ}
    (p : Exponent) (hp : 2 < p.val)
    (D : GeneralReference.ReferenceDomain n) (T : ℝ) (hT : 0 < T)
    (φ : Space n × ℝ → ℝ) {μ μ' : ℝ}
    (hμ' : 0 < μ')
    (hroot : ENNReal.ofReal (μ ^ 2) =
      truncatedWCost p D 0
        (T * Real.rpow μ (2 - p.val)) φ)
    (hbound : truncatedWCost p D 0
        (T * Real.rpow μ' (2 - p.val)) φ ≤ ENNReal.ofReal (μ' ^ 2)) :
    μ ≤ μ' := by
  by_contra hle
  have hlt : μ' < μ := lt_of_not_ge hle
  have hscale : Real.rpow μ (2 - p.val) ≤ Real.rpow μ' (2 - p.val) :=
    Real.rpow_le_rpow_of_nonpos hμ' hlt.le (by linarith)
  have hcost : truncatedWCost p D 0
      (T * Real.rpow μ (2 - p.val)) φ ≤
      truncatedWCost p D 0
        (T * Real.rpow μ' (2 - p.val)) φ :=
    truncatedWCost_mono p D 0 _ _
      (mul_le_mul_of_nonneg_left hscale hT.le) φ
  have hsqENN : ENNReal.ofReal (μ ^ 2) ≤ ENNReal.ofReal (μ' ^ 2) :=
    hroot.trans_le (hcost.trans hbound)
  have hsq : μ ^ 2 ≤ μ' ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg μ')).mp hsqENN
  have hstrict : μ' ^ 2 < μ ^ 2 := by
    have hdiff : 0 < (μ - μ') * (μ + μ') :=
      mul_pos (sub_pos.mpr hlt) (by linarith)
    nlinarith
  exact (not_lt_of_ge hsq hstrict)

private theorem measure_nested_eventually_subset {n : ℕ}
    (L : Set (Space n × ℝ)) (hL : IsCompact L)
    (Kj : ℕ → Set (Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (hKjL : ∀ j, Kj j ⊆ L) (hanti : Antitone Kj)
    (K : Set (Space n × ℝ)) (hinter : (⋂ j, Kj j) = K)
    (O : Set (Space n × ℝ)) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ N : ℕ, ∀ j, N ≤ j → Kj j ⊆ O := by
  let W : ℕ → Set (Space n × ℝ) := fun j => O ∪ (Kj j)ᶜ
  have hWopen : ∀ j, IsOpen (W j) := by
    intro j
    exact hO.union ((hKj j).isClosed.isOpen_compl)
  have hcover : L ⊆ ⋃ j, W j := by
    intro z hzL
    by_cases hzO : z ∈ O
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl hzO⟩
    · have hznotInter : z ∉ ⋂ j, Kj j := by
        intro hzInter
        have hzK : z ∈ K := by rw [← hinter]; exact hzInter
        exact hzO (hKO hzK)
      have hznotAll : ¬ ∀ j, z ∈ Kj j := by
        intro hzAll
        exact hznotInter (Set.mem_iInter.mpr hzAll)
      obtain ⟨j, hznot⟩ := not_forall.mp hznotAll
      exact Set.mem_iUnion.mpr ⟨j, Or.inr hznot⟩
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover W hWopen hcover
  let N := s.sup id
  refine ⟨N, ?_⟩
  intro j hj z hzj
  have hzL := hKjL j hzj
  rcases Set.mem_iUnion.mp (hs hzL) with ⟨i, hi⟩
  rcases Set.mem_iUnion.mp hi with ⟨his, hzW⟩
  have hiN : i ≤ N := by
    dsimp [N]
    exact Finset.le_sup (f := fun k : ℕ => k) his
  rcases hzW with hzO | hznot
  · exact hzO
  · exact (hznot ((hanti (le_trans hiN hj)) hzj)).elim

private theorem measure_finite_capacity_empty {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (T : ℝ) :
    finiteVariationalCapacity p D T (∅ : Set (Space n × ℝ)) = 0 := by
  apply le_antisymm
  · unfold finiteVariationalCapacity
    apply sInf_le
    refine ⟨(fun _ : Space n × ℝ => (0 : ℝ)), 1, 0,
      contDiff_const, ?_, ?_, by norm_num, ?_, le_rfl, (by simp), ?_⟩
    · exact HasCompactSupport.intro isCompact_empty (by simp)
    · simp
    · intro z
      simp
    · have hzero : HilbertVec.ofVec (fun _ : Fin n => (0 : ℝ)) = 0 := by
        rw [← HilbertVec.ofVecL_apply]
        exact map_zero (HilbertVec.ofVecL n)
      have hqpos : 0 < p.conjugate := p.real_holder_conjugate.symm.pos
      simp [intrinsicEquationCost, truncatedWCost, hzero,
        Equation.LocalEnergy.Weak.testSpatialGradient,
        Equation.LocalEnergy.Weak.testTimeDerivative,
        ENNReal.zero_rpow_of_pos p.pos, ENNReal.zero_rpow_of_pos hqpos]
  · exact bot_le

private theorem measure_near_minimizer {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (T : ℝ)
    (K : Set (Space n × ℝ)) (lam r : ℝ) (hlam : 0 < lam)
    (hr : 0 < r) (hlr : lam < r)
    (hroot : ENNReal.ofReal (lam ^ 2) =
      finiteVariationalCapacity p D T K) :
    ∃ (φ : Space n × ℝ → ℝ) (S μ : ℝ),
      ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ D.carrier ×ˢ Iio S ∧ 0 < S ∧
      (∀ z, Set.indicator K (fun _ => (1 : ℝ)) z ≤ φ z) ∧
      0 < μ ∧ μ < r ∧
      ENNReal.ofReal (μ ^ 2) =
        intrinsicEquationCost p D T S φ μ := by
  have hlt : finiteVariationalCapacity p D T K < ENNReal.ofReal (r ^ 2) := by
    rw [← hroot]
    apply ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hr) |>.2
    exact (sq_lt_sq₀ hlam.le hr.le).2 hlr
  unfold finiteVariationalCapacity at hlt
  obtain ⟨a, ha, ha_lt⟩ := sInf_lt_iff.mp hlt
  rcases ha with ⟨φ, S, μ, hφ, hcφ, hsφ, hS, hmajor, hμ, ha, hμroot⟩
  have hμle : lam ≤ μ := by
    have hmem : ENNReal.ofReal (μ ^ 2) ∈
        {a : ℝ≥0∞ | ∃ (φ : Space n × ℝ → ℝ) (S μ : ℝ),
          ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
          tsupport φ ⊆ D.carrier ×ˢ Iio S ∧ 0 < S ∧
          (∀ z, Set.indicator K (fun _ => (1 : ℝ)) z ≤ φ z) ∧ 0 ≤ μ ∧
          a = ENNReal.ofReal (μ ^ 2) ∧
          ENNReal.ofReal (μ ^ 2) =
            intrinsicEquationCost p D T S φ μ} := by
      exact ⟨φ, S, μ, hφ, hcφ, hsφ, hS, hmajor, hμ, rfl, hμroot⟩
    have hVle : finiteVariationalCapacity p D T K ≤ ENNReal.ofReal (μ ^ 2) :=
      sInf_le hmem
    have hsqENN : ENNReal.ofReal (lam ^ 2) ≤ ENNReal.ofReal (μ ^ 2) := by
      rw [hroot]
      exact hVle
    have hsq : lam ^ 2 ≤ μ ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (sq_nonneg μ)).mp hsqENN
    nlinarith
  have hμpos : 0 < μ := lt_of_lt_of_le hlam hμle
  have hμlt : μ < r := by
    have hsqENN : ENNReal.ofReal (μ ^ 2) < ENNReal.ofReal (r ^ 2) := by
      simpa [ha] using ha_lt
    have hsq : μ ^ 2 < r ^ 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hr)).mp hsqENN
    exact (sq_lt_sq₀ hμ hr.le).1 hsq
  exact ⟨φ, S, μ, hφ, hcφ, hsφ, hS, hmajor, hμpos, hμlt, hμroot⟩

private theorem measure_scaled_candidate_root {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (D : GeneralReference.ReferenceDomain n) (T : ℝ) (hT : 0 < T)
    (φ : Space n × ℝ → ℝ) (S μ e a : ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D.carrier ×ˢ Iio S)
    (hS : 0 < S) (hμ : 0 < μ) (hμe : μ < e)
    (ha : 1 ≤ a) (hroot : ENNReal.ofReal (μ ^ 2) =
      truncatedWCost p D 0 (T * Real.rpow μ (2 - p.val)) φ)
    (hscalar : a ^ p.val * μ ^ 2 ≤ e ^ 2) :
    ∃ Sroot μa : ℝ, 0 < Sroot ∧
      ContDiff ℝ (∞ : ℕ∞ω) (a • φ) ∧ HasCompactSupport (a • φ) ∧
      tsupport (a • φ) ⊆ D.carrier ×ˢ Iio Sroot ∧
      0 < μa ∧ μa ≤ e ∧
      ENNReal.ofReal (μa ^ 2) =
        truncatedWCost p D 0
          (T * Real.rpow μa (2 - p.val)) (a • φ) := by
  let Sroot := max (S + 1) (T * Real.rpow μ (2 - p.val) + 1)
  have hSroot : 0 < Sroot := by
    dsimp [Sroot]
    positivity
  have hSlt : S < Sroot := by
    dsimp [Sroot]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hμwindow : T * Real.rpow μ (2 - p.val) < Sroot := by
    dsimp [Sroot]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hφa : ContDiff ℝ (∞ : ℕ∞ω) (a • φ) := hφ.const_smul a
  have hcφa : HasCompactSupport (a • φ) := hcφ.smul_left
  have hsφa : tsupport (a • φ) ⊆ D.carrier ×ˢ Iio Sroot := by
    intro z hz
    have hzφ : z ∈ tsupport φ :=
      tsupport_smul_subset_right (fun _ : Space n × ℝ => a) φ hz
    exact ⟨(hsφ hzφ).1, lt_trans (hsφ hzφ).2 hSlt⟩
  have hcostμpos : truncatedWCost p D 0
      (T * Real.rpow μ (2 - p.val)) (a • φ) ≠ 0 := by
    have hμcostpos : 0 < truncatedWCost p D 0
        (T * Real.rpow μ (2 - p.val)) φ := by
      rw [← hroot]
      exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hμ)
    have hle := measure_truncated_wcost_le_smul
      p D (T * Real.rpow μ (2 - p.val)) φ hφ hcφ a ha
    exact ne_of_gt (lt_of_lt_of_le hμcostpos hle)
  have hcostSrootpos : 0 < truncatedWCost p D 0 Sroot (a • φ) := by
    apply lt_of_lt_of_le _ (truncatedWCost_mono p D 0
      (T * Real.rpow μ (2 - p.val)) Sroot hμwindow.le (a • φ))
    exact lt_of_le_of_ne bot_le (Ne.symm hcostμpos)
  have hrootExist := existsUnique_intrinsic_clock_root hn p hp D T Sroot
    hT hSroot (a • φ) hφa hcφa hsφa
  obtain ⟨μa, hμa, _hμaUnique⟩ := hrootExist.2 (ne_of_gt hcostSrootpos)
  have hrootA : ENNReal.ofReal (μa ^ 2) =
      truncatedWCost p D 0
        (T * Real.rpow μa (2 - p.val)) (a • φ) := hμa.2
  have heμ : 0 < e := lt_trans hμ hμe
  have hrpow : Real.rpow e (2 - p.val) ≤ Real.rpow μ (2 - p.val) :=
    Real.rpow_le_rpow_of_nonpos hμ hμe.le (by linarith)
  have hwindow : T * Real.rpow e (2 - p.val) ≤
      T * Real.rpow μ (2 - p.val) := mul_le_mul_of_nonneg_left hrpow hT.le
  have hscaled := measure_truncated_wcost_smul_le p hp D
    (T * Real.rpow e (2 - p.val)) φ hφ hcφ a ha
  have hmono := truncatedWCost_mono p D 0
    (T * Real.rpow e (2 - p.val)) (T * Real.rpow μ (2 - p.val))
    hwindow φ
  have hbound : truncatedWCost p D 0
      (T * Real.rpow e (2 - p.val)) (a • φ) ≤ ENNReal.ofReal (e ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal (a ^ p.val) *
          truncatedWCost p D 0 (T * Real.rpow e (2 - p.val)) φ := hscaled
      _ ≤ ENNReal.ofReal (a ^ p.val) *
          truncatedWCost p D 0 (T * Real.rpow μ (2 - p.val)) φ :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ENNReal.ofReal (a ^ p.val * μ ^ 2) := by
        rw [← hroot, ← ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ p.val)]
      _ ≤ ENNReal.ofReal (e ^ 2) :=
        ENNReal.ofReal_le_ofReal hscalar
  have hμa_le := measure_positive_root_le_of_cost_bound p hp D T hT
    (a • φ) (μ := μa) (μ' := e) heμ hrootA hbound
  exact ⟨Sroot, μa, hSroot, hφa, hcφa, hsφa, hμa.1, hμa_le, hrootA⟩

/-- Extend the finite box-union comparison to compact bottom-zero, unit-height data
on sufficiently long horizons. For a positive intrinsic root, the compact set
must lie in the transformed window. -/
theorem finiteVariationalCapacity_le_parabolicCapacity_of_compact {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 1 < C ∧
      ∀ D : GeneralReference.ReferenceDomain n, ∃ T_D : ℝ, 0 < T_D ∧
        ∀ d : GeneralReference.CapacityDatum n, d.domain = D →
          d.bottom = 0 → d.height = 1 → T_D ≤ d.top →
          ∀ lam : ℝ, 0 ≤ lam →
            ENNReal.ofReal (lam ^ 2) =
              finiteVariationalCapacity p d.domain d.top d.compactSet →
            (lam = 0 ∨ d.compactSet ⊆ d.domain.carrier ×ˢ
              Ioo 0 (d.top * Real.rpow lam (2 - p.val))) →
            finiteVariationalCapacity p d.domain d.top d.compactSet ≤
              ENNReal.ofReal C * GeneralReference.parabolicCapacity hn p
                ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d := by
  classical
  obtain ⟨C, hC, hfinite⟩ := finiteVariationalCapacity_le_parabolicCapacity_of_box_union hn p hp
  refine ⟨C, hC, ?_⟩
  intro D
  obtain ⟨T_D, hT_D, hfiniteD⟩ := hfinite D
  refine ⟨T_D, hT_D, ?_⟩
  intro d hdomain hbottom hheight hlarge lam hlam hroot htrans
  subst D
  let V := finiteVariationalCapacity p d.domain d.top d.compactSet
  have hTpos : 0 < d.top := by rw [← hbottom]; exact d.bottom_lt_top
  by_cases hzero : lam = 0
  · have hVzero : V = 0 := by
      dsimp [V]
      rw [← hroot, hzero]
      norm_num
    change V ≤ ENNReal.ofReal C * GeneralReference.parabolicCapacity hn p
      ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d
    rw [hVzero]
    exact bot_le
  · have hlampos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hzero)
    rcases htrans with hrootzero | htrans
    · exact (hzero hrootzero).elim
    · have hKne : d.compactSet.Nonempty := by
        by_contra h
        have hKempty : d.compactSet = ∅ := Set.not_nonempty_iff_eq_empty.mp h
        have hVempty := measure_finite_capacity_empty p d.domain d.top
        have hVpos : 0 < V := by
          change 0 < finiteVariationalCapacity p d.domain d.top d.compactSet
          rw [← hroot]
          exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hlampos)
        have hVzero : V = 0 := by
          dsimp [V]
          rw [hKempty]
          exact hVempty
        rw [hVzero] at hVpos
        exact (lt_irrefl 0 hVpos)
      obtain ⟨zmax, hzmax, hmax⟩ :=
        d.isCompact.exists_isMaxOn hKne continuous_snd.continuousOn
      let m := zmax.2
      have hmpos : 0 < m := by
        have hz := d.subset hzmax
        change zmax.1 ∈ d.domain.carrier ∧ zmax.2 ∈ Ioo d.bottom d.top at hz
        rw [hbottom] at hz
        exact hz.2.1
      have hmtop : m < d.top := by
        have hz := d.subset hzmax
        change zmax.1 ∈ d.domain.carrier ∧ zmax.2 ∈ Ioo d.bottom d.top at hz
        rw [hbottom] at hz
        exact hz.2.2
      have hmroot : m < d.top * Real.rpow lam (2 - p.val) := by
        exact (htrans hzmax).2.2
      let f : ℝ → ℝ := fun x => d.top * Real.rpow x (2 - p.val)
      have hfcont : ContinuousAt f lam := by
        dsimp [f]
        exact continuousAt_const.mul
          (Real.continuousAt_rpow_const lam (2 - p.val) (Or.inl hlampos.ne'))
      have hgap : 0 < f lam - m := by
        dsimp [f]
        exact sub_pos.mpr hmroot
      obtain ⟨δ, hδpos, hδ⟩ :=
        Metric.continuousAt_iff.mp hfcont (f lam - m) hgap
      let e := lam + δ / 2
      have hLamE : lam < e := by dsimp [e]; linarith
      have hnear : dist e lam < δ := by
        have hde : e - lam = δ / 2 := by dsimp [e]; ring
        rw [Real.dist_eq, hde, abs_of_nonneg (by positivity : 0 ≤ δ / 2)]
        linarith
      have hfeNear : dist (f e) (f lam) < f lam - m := hδ hnear
      have hmfe : m < f e := by
        have h := (abs_lt.mp (by simpa [Real.dist_eq] using hfeNear)).1
        dsimp [f] at *
        linarith
      let U := min d.top (f e)
      have hmU : m < U := lt_min hmtop hmfe
      let S := (m + U) / 2
      have hmS : m < S := by dsimp [S]; linarith
      have hSU : S < U := by dsimp [S]; linarith
      have hSpos : 0 < S := lt_trans hmpos hmS
      have hStop : S < d.top := lt_of_lt_of_le hSU (min_le_left _ _)
      have hSfe : S < f e := lt_of_lt_of_le hSU (min_le_right _ _)
      have hKQ : d.compactSet ⊆ d.domain.carrier ×ˢ Ioo 0 S := by
        intro z hz
        have hzD := d.subset hz
        change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top at hzD
        rw [hbottom] at hzD
        rcases hzD with ⟨hx, ht⟩
        have htm : z.2 ≤ m := hmax hz
        exact ⟨hx, ⟨ht.1, lt_of_le_of_lt htm hmS⟩⟩
      obtain ⟨L, hL, hLQ, N, x0, ρ, s, t, Kj, φcover, hρ, hst, hbox,
          hKj, hKjInterior, hKjS, hanti, hinter, hKjL, hφcover, hcφcover,
          hsφcover, hφL⟩ :=
        exists_nested_box_cover_with_smooth_plateau d.domain.carrier 0 S
          d.domain.geometry.1 (by linarith) d.compactSet d.isCompact hKQ
      have hKjQ (j : ℕ) : Kj j ⊆ GeneralReference.cylinder d.toReferenceCylinder := by
        intro z hz
        have hzj := hKjS j hz
        change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo 0 S at hzj
        change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top
        rw [hbottom]
        exact ⟨hzj.1, ⟨hzj.2.1, lt_trans hzj.2.2 hStop⟩⟩
      let dseq : ℕ → GeneralReference.CapacityDatum n := fun j =>
        CapacityDatum.ofCompactUnitHeight d.toReferenceCylinder (Kj j) (hKj j) (hKjQ j)
      let dlim : GeneralReference.CapacityDatum n :=
        CapacityDatum.ofCompactUnitHeight d.toReferenceCylinder (⋂ j, Kj j)
          ((hKj 0).of_isClosed_subset (isClosed_iInter fun j => (hKj j).isClosed)
            (iInter_subset Kj 0))
          ((iInter_subset Kj 0).trans (hKjQ 0))
      have hlimEq : dlim = d := by
        apply PParabolic.GeneralReference.CapacityDatum.ext_of_cylinder_compactSet_height
        · rfl
        · simp [dlim, CapacityDatum.ofCompactUnitHeight, hheight]
        · simp [dlim, CapacityDatum.ofCompactUnitHeight, hinter]
      have hLamSquare : lam ^ 2 < (Real.sqrt (e * lam)) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt (mul_pos (lt_trans hlampos hLamE) hlampos))]
        nlinarith [mul_pos hlampos (sub_pos.mpr hLamE)]
      have hLamSqrt : lam < Real.sqrt (e * lam) :=
        (sq_lt_sq₀ hlampos.le (Real.sqrt_nonneg _)).1 hLamSquare
      let r := (lam + Real.sqrt (e * lam)) / 2
      have hrpos : 0 < r := by dsimp [r]; positivity
      have hLamR : lam < r := by dsimp [r]; linarith
      have hrr : r < Real.sqrt (e * lam) := by dsimp [r]; linarith
      have hrrsq : r ^ 2 < e * lam := by
        have h := (sq_lt_sq₀ (by positivity : 0 ≤ r) (Real.sqrt_nonneg _)).2 hrr
        rw [Real.sq_sqrt (le_of_lt (mul_pos (lt_trans hlampos hLamE) hlampos))] at h
        exact h
      have hrE : r < e := by
        have hrootE : Real.sqrt (e * lam) < e := by
          apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (le_of_lt (lt_trans hlampos hLamE))).1
          rw [Real.sq_sqrt (le_of_lt (mul_pos (lt_trans hlampos hLamE) hlampos))]
          nlinarith [mul_pos (lt_trans hlampos hLamE) (sub_pos.mpr hLamE)]
        exact lt_trans hrr hrootE
      obtain ⟨φ, Sφ, μ, hφ, hcφ, hsφ, hSφ, hmajor, hμpos, hμr, hμroot⟩ :=
        measure_near_minimizer p d.domain d.top d.compactSet lam r
          hlampos hrpos hLamR hroot
      have hratio : 1 < e / lam := by
        apply (lt_div_iff₀ hlampos).2
        nlinarith
      let a := Real.rpow (e / lam) (1 / p.val)
      have ha1 : 1 ≤ a := by
        dsimp [a]
        exact (Real.one_lt_rpow hratio (by positivity : 0 < 1 / p.val)).le
      have hapow : a ^ p.val = e / lam := by
        dsimp [a]
        rw [← Real.rpow_mul (le_of_lt
          (div_pos (lt_trans hlampos hLamE) hlampos)) (1 / p.val) p.val]
        have hexp : (1 / p.val) * p.val = 1 := by field_simp [p.pos.ne']
        rw [hexp, Real.rpow_one]
      have hscalar : a ^ p.val * μ ^ 2 ≤ e ^ 2 := by
        have hμsq : μ ^ 2 < e * lam := by
          have h := (sq_lt_sq₀ hμpos.le hrpos.le).2 hμr
          exact lt_trans h hrrsq
        apply le_of_lt
        calc
          a ^ p.val * μ ^ 2 < a ^ p.val * (e * lam) :=
            mul_lt_mul_of_pos_left hμsq (by rw [hapow]; positivity)
          _ = e ^ 2 := by rw [hapow]; field_simp [hlampos.ne']
      have hμrootPos : ENNReal.ofReal (μ ^ 2) = truncatedWCost p
          d.domain 0 (d.top * Real.rpow μ (2 - p.val)) φ := by
        simpa [intrinsicEquationCost, hμpos] using hμroot
      obtain ⟨Sroot, μa, hSroot, hφa, hcφa, hsφa, hμapos, hμae, hμaRoot⟩ :=
        measure_scaled_candidate_root hn p hp d.domain d.top hTpos
          φ Sφ μ e a hφ hcφ hsφ hSφ hμpos (lt_trans hμr hrE) ha1 hμrootPos hscalar
      have hO : IsOpen {z : Space n × ℝ | 1 < a * φ z} :=
        isOpen_lt continuous_const (continuous_const.mul hφ.continuous)
      have hKO : d.compactSet ⊆ {z : Space n × ℝ | 1 < a * φ z} := by
        intro z hz
        have hφz := hmajor z
        rw [Set.indicator_of_mem hz] at hφz
        dsimp [a]
        nlinarith [Real.one_lt_rpow hratio (by positivity : 0 < 1 / p.val)]
      obtain ⟨Nopen, hNopen⟩ := measure_nested_eventually_subset L hL
        Kj hKj hKjL hanti d.compactSet hinter {z | 1 < a * φ z} hO hKO
      have hOroot (j : ℕ) (hj : Nopen ≤ j) : Kj j ⊆
          {z : Space n × ℝ | 1 < a * φ z} := hNopen j hj
      have hmassLimit := tendsto_capacitaryMeasure_mass_of_antitone hn p
        ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp))
        d.toReferenceCylinder Kj hKj hanti (hKjQ 0)
      have hφnonneg (z : Space n × ℝ) : 0 ≤ φ z := by
        by_cases hz : z ∈ d.compactSet
        · have h := hmajor z
          rw [Set.indicator_of_mem hz] at h
          linarith
        · have h := hmajor z
          rw [Set.indicator_of_notMem hz] at h
          exact h
      have hKsubset (j : ℕ) : d.compactSet ⊆ Kj j :=
        (hKjInterior j).trans interior_subset
      have hVpos : 0 < V := by
        change 0 < finiteVariationalCapacity p d.domain d.top d.compactSet
        rw [← hroot]
        exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hlampos)
      let lo (j : ℕ) : Fin (N j) → Space n := x0 j
      let hi (j : ℕ) : Fin (N j) → Space n := fun i =>
        fun k => x0 j i k + ρ j i
      have hlohi (j : ℕ) (i : Fin (N j)) (k : Fin n) :
          lo j i k < hi j i k := by
        dsimp [lo, hi]
        exact lt_add_of_pos_right _ (hρ j i)
      have hbox' (j : ℕ) : (dseq j).compactSet =
          ⋃ i : Fin (N j),
            Set.Icc (lo j i) (hi j i) ×ˢ Set.Icc (s j i) (t j i) := by
        change Kj j = ⋃ i : Fin (N j),
          Set.Icc (lo j i) (hi j i) ×ˢ Set.Icc (s j i) (t j i)
        rw [hbox j]
        ext z
        simp [lo, hi, Set.mem_Icc]
      have hsequenceBound (j : ℕ) (hj : Nopen ≤ j) :
          V ≤ ENNReal.ofReal C *
            GeneralReference.parabolicCapacity hn p
              ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) (dseq j) := by
        have hVjUpper : finiteVariationalCapacity p d.domain d.top (Kj j) ≤
            ENNReal.ofReal (μa ^ 2) := by
          unfold finiteVariationalCapacity
          apply sInf_le
          refine ⟨a • φ, Sroot, μa, hφa, hcφa, hsφa, hSroot, ?_,
            le_of_lt hμapos, rfl, ?_⟩
          · intro z
            by_cases hz : z ∈ Kj j
            · rw [Set.indicator_of_mem hz]
              have hstrict := hOroot j hj hz
              exact le_of_lt (by simpa [smul_eq_mul] using hstrict)
            · rw [Set.indicator_of_notMem hz]
              have ha0 : 0 ≤ a := le_trans (by norm_num) ha1
              simpa [smul_eq_mul] using mul_nonneg ha0 (hφnonneg z)
          · rw [intrinsicEquationCost, if_pos hμapos]
            exact hμaRoot
        let Vj := finiteVariationalCapacity p (dseq j).domain
          (dseq j).top (dseq j).compactSet
        have hVjUpperSeq : Vj ≤ ENNReal.ofReal (μa ^ 2) := by
          simpa [Vj, dseq, CapacityDatum.ofCompactUnitHeight] using hVjUpper
        have hmono : V ≤ Vj := by
          dsimp [V, Vj]
          exact measure_finite_variationalCapacity_mono p d.domain d.top
            d.compactSet (Kj j) (hKsubset j)
        have hVjpos : 0 < Vj := lt_of_lt_of_le (by simpa [V] using hVpos) hmono
        have hVjFinite : Vj ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVjUpperSeq
        let lamj := Real.sqrt Vj.toReal
        have hlamj : 0 ≤ lamj := Real.sqrt_nonneg _
        have hrootj : ENNReal.ofReal (lamj ^ 2) = Vj := by
          dsimp [lamj]
          rw [Real.sq_sqrt ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hVjFinite]
        have hlamjpos : 0 < lamj := by
          dsimp [lamj]
          apply Real.sqrt_pos.mpr
          exact ENNReal.toReal_pos (ne_of_gt hVjpos) hVjFinite
        have hlamjle : lamj ≤ μa := by
          have hsqENN : ENNReal.ofReal (lamj ^ 2) ≤ ENNReal.ofReal (μa ^ 2) :=
            hrootj.trans_le hVjUpperSeq
          have hsq : lamj ^ 2 ≤ μa ^ 2 :=
            (ENNReal.ofReal_le_ofReal_iff (sq_nonneg μa)).mp hsqENN
          exact (sq_le_sq₀ hlamj hμapos.le).1 hsq
        have hlamjE : lamj ≤ e := hlamjle.trans hμae
        have htransj : Kj j ⊆ d.domain.carrier ×ˢ
            Ioo 0 (d.top * Real.rpow lamj (2 - p.val)) := by
          intro z hz
          have hzS := hKjS j hz
          change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo 0 S at hzS
          have hpow : Real.rpow e (2 - p.val) ≤
              Real.rpow lamj (2 - p.val) :=
            Real.rpow_le_rpow_of_nonpos hlamjpos hlamjE (by linarith [hp])
          have htime : z.2 < d.top * Real.rpow lamj (2 - p.val) := by
            calc
              z.2 < S := hzS.2.2
              _ < d.top * Real.rpow e (2 - p.val) := by simpa [f] using hSfe
              _ ≤ d.top * Real.rpow lamj (2 - p.val) :=
                mul_le_mul_of_nonneg_left hpow hTpos.le
          exact ⟨hzS.1, ⟨hzS.2.1, htime⟩⟩
        have hrootjSeq : ENNReal.ofReal (lamj ^ 2) =
            finiteVariationalCapacity p (dseq j).domain
              (dseq j).top (dseq j).compactSet := by
          simpa [Vj] using hrootj
        have hcmp := hfiniteD (dseq j)
          (by simp [dseq, CapacityDatum.ofCompactUnitHeight])
          (by simp [dseq, CapacityDatum.ofCompactUnitHeight, hbottom])
          (by simp [dseq, CapacityDatum.ofCompactUnitHeight])
          (by simpa [dseq, CapacityDatum.ofCompactUnitHeight] using hlarge)
          (N j) (lo j) (hi j) (s j) (t j)
          (hlohi j) (hst j) (hbox' j) lamj hlamj hrootjSeq (Or.inr (by
            simpa [dseq, CapacityDatum.ofCompactUnitHeight] using htransj))
        have hVjComp : Vj ≤ ENNReal.ofReal C *
            GeneralReference.parabolicCapacity hn p
              ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) (dseq j) := by
          simpa [Vj] using hcmp
        exact hmono.trans hVjComp
      rcases hmassLimit with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, hCapacityLimitSuffix⟩
      rcases hCapacityLimitSuffix with
        ⟨_, _, _, _, hCapacitySeqFinite, hCapacityLimFinite, hCapacityLimits⟩
      rcases hCapacityLimits with ⟨_, hCapacityToRealLimit⟩
      have hCapacityLimit : Tendsto
          (fun j => (GeneralReference.parabolicCapacity hn p
            ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) (dseq j)).toReal)
          atTop (𝓝 ((GeneralReference.parabolicCapacity hn p
            ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d).toReal)) := by
        simpa [dseq, dlim, hlimEq] using hCapacityToRealLimit
      have hCapacityLimFinite' : GeneralReference.parabolicCapacity hn p
          ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d < ⊤ := by
        simpa [dlim, hlimEq] using hCapacityLimFinite
      have hCnonneg : 0 ≤ C := le_of_lt (lt_trans zero_lt_one hC)
      have hright : Tendsto
          (fun j => C * (GeneralReference.parabolicCapacity hn p
            ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) (dseq j)).toReal)
          atTop (𝓝 (C * (GeneralReference.parabolicCapacity hn p
            ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d).toReal)) :=
        tendsto_const_nhds.mul hCapacityLimit
      have hrealBound (j : ℕ) (hj : Nopen ≤ j) :
          V.toReal ≤ C * (GeneralReference.parabolicCapacity hn p
            ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) (dseq j)).toReal := by
        have hineq := hsequenceBound j hj
        have hseqfinite : GeneralReference.parabolicCapacity hn p
            ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) (dseq j) < ⊤ := by
          simpa [dseq] using hCapacitySeqFinite j
        have hprodFinite := ENNReal.mul_lt_top
          (ENNReal.ofReal_lt_top (r := C)) hseqfinite
        have htoReal := ENNReal.toReal_mono hprodFinite.ne hineq
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCnonneg] at htoReal
        have hVreal : V.toReal = (finiteVariationalCapacity p
            d.domain d.top d.compactSet).toReal := by rfl
        simpa [hVreal] using htoReal
      have hrealLimit : V.toReal ≤ C *
          (GeneralReference.parabolicCapacity hn p
            ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d).toReal :=
        ge_of_tendsto hright (Filter.eventually_atTop.2
          ⟨Nopen, fun j hj => hrealBound j hj⟩)
      have hVfinite : V ≠ ⊤ := by
        dsimp [V]
        rw [← hroot]
        exact ENNReal.ofReal_ne_top
      have hprodFinite := ENNReal.mul_lt_top
        (ENNReal.ofReal_lt_top (r := C)) hCapacityLimFinite'
      have hfinal : V ≤ ENNReal.ofReal C * GeneralReference.parabolicCapacity hn p
          ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d := by
        apply (ENNReal.toReal_le_toReal hVfinite hprodFinite.ne).mp
        simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCnonneg] using hrealLimit
      simpa [V] using hfinal

end PParabolic.GeneralReference

end
