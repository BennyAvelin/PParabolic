/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PParabolic.Analysis.SmoothApproximation.CompactL1Control
public import PParabolic.Equation.Coefficient.Weak
public import PParabolic.Equation.Weak.AveragedResidual.Quotient
public import PParabolic.Equation.Weak.Renormalized.MixedResidual
public import PParabolic.Equation.Weak.Testing.NonnegativeDensity
public import PParabolic.Existence.Rothe.Variational.EulerEstimates
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls

public import PParabolic.Equation.Weak.Testing.DistributionSign
public import PParabolic.Equation.Weak.Testing.Range
public import PParabolic.Equation.Weak.Testing.ScalarPrimitive
public import PParabolic.Equation.Weak.Renormalized.StateBounds
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
public import PParabolic.FunctionSpaces.TimeDependent.LocalEnergy.WeightedEnergy
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Equation.Weak.WeakMinLimit
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap

/-! # Local averaged testing and cutoff energy

Auxiliary estimates for `lem:persistence` and `subsec:coefficient-sufficiency` (forthcoming revision
of arXiv:2610.26466). -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Propagation

open Equation.LocalEnergy.Weak (cylinderMeasure initialTraceFilter)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (sourceTimeExtension forwardDifferenceQuotient)
open FunctionSpaces
open Analysis.Internal (movingTimeAverage)


/-- Vanishing local essential right L² trace on a positive-volume base (`lem:persistence`). -/
def HasZeroInitialTrace {n : ℕ} (D : Set (Space n)) (s S : ℝ) (u : Space n × ℝ → ℝ) : Prop :=
  0 < (volume : Measure (Space n)) D ∧ s < S ∧
    Tendsto (fun t => eLpNorm (fun x => u (x,t)) 2 (volume.restrict D))
      (initialTraceFilter s S) (𝓝 0)

/-- Conjugate integrability of the actual coefficient flux on a cylinder (forthcoming revision of
arXiv:2610.26466, `eq:coefficient-growth`). -/
theorem memLp_flux_on_cylinder {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : Set (Space n)} {a c : ℝ}
    {G : Space n × ℝ → HilbertVec n} (hG : MemLp G p.q (cylinderMeasure D a c)) :
    MemLp (fun z => A z (G z)) p.dual.q (Equation.LocalEnergy.Weak.cylinderMeasure D a c) := by
  apply memLp_flux p (ν := ν) (Λ := Λ) A _ hG
  rw [show Equation.LocalEnergy.Weak.cylinderMeasure D a c =
      volume.restrict (spaceTimeCylinder D a c) from Measure.prod_restrict D (Ioo a c)]
  exact Measure.restrict_le_self

/-- Evaluation of the coefficient flux on a truncated gradient (forthcoming revision of
arXiv:2610.26466, `eq:coefficient-growth`). -/
theorem flux_truncatedGradient_ae_eq {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (b : ℝ) :
    (fun z => A z (if u z < b then G z else 0)) =ᵐ[μ]
      (fun z => if u z < b then A z (G z) else 0) := by
  filter_upwards [ae_mono hμ (ae_flux_zero p (ν := ν) (Λ := Λ) A)] with z hz
  by_cases h : u z < b <;> simp [h, hz]

/-- Structural Young absorption for the cutoff error (`lem:persistence`). -/
theorem exists_structural_cutoff_young_constant (p : Exponent) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (F G d : HilbertVec n) (u η : ℝ),
      0 ≤ η → ‖F‖ ≤ Λ * ‖G‖ ^ (p.val - 1) →
      |(p.val * η ^ (p.val - 1) * u) * inner ℝ F d| ≤
        (ν / 2) * (η ^ p.val * ‖G‖ ^ p.val) + C * (|u| ^ p.val * ‖d‖ ^ p.val) := by
  let q := p.dual
  have hq : q.conjugate = p.val := (Real.HolderConjugate.conjExponent p.one_lt).symm.conjugate_eq.symm
  have hexp : (p.val - 1) * q.val = p.val :=
    (Real.HolderConjugate.conjExponent p.one_lt).sub_one_mul_conj
  obtain ⟨C, hC, hY⟩ := Existence.Internal.exists_scaled_young_constant q (p.val * Λ / ν)
    (div_nonneg (mul_nonneg p.pos.le hΛ.le) hν.le)
  refine ⟨ν * C, mul_nonneg hν.le hC, ?_⟩
  intro n F G d u η hη hF
  have h := hY (|u| * ‖d‖) ((η * ‖G‖) ^ (p.val - 1))
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg (mul_nonneg hη (norm_nonneg _)) _)
  rw [hq, ← Real.rpow_mul (mul_nonneg hη (norm_nonneg _)), hexp,
    Real.mul_rpow hη (norm_nonneg _), Real.mul_rpow hη (norm_nonneg _),
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] at h
  have hcomp := mul_le_mul_of_nonneg_left h hν.le
  have hi := (abs_real_inner_le_norm F d).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg d))
  calc
    _ = (p.val * η ^ (p.val - 1) * |u|) * |inner ℝ F d| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos p.pos, abs_of_nonneg (Real.rpow_nonneg hη _)]
    _ ≤ (p.val * η ^ (p.val - 1) * |u|) * ((Λ * ‖G‖ ^ (p.val - 1)) * ‖d‖) :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg (mul_nonneg p.pos.le (Real.rpow_nonneg hη _)) (abs_nonneg _))
    _ = ν * (|u| * ‖d‖ * (p.val * Λ / ν) * (η ^ (p.val - 1) * ‖G‖ ^ (p.val - 1))) := by
      field_simp
    _ ≤ _ := hcomp.trans_eq (by ring)

/-- Weighted slice moment (`lem:persistence`). -/
def weightedSliceMoment {n : ℕ} (p : Exponent) (D : Set (Space n)) (η : Space n → ℝ)
    (u : Space n × ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in D, ‖u (x,t)‖ₑ ^ (2 : ℝ) * ‖η x‖ₑ ^ p.val

/-- Weighted gradient moment (`lem:persistence`). -/
def weightedGradientMoment {n : ℕ} (p : Exponent) (D : Set (Space n)) (s c : ℝ)
    (η : Space n → ℝ) (G : Space n × ℝ → HilbertVec n) : ℝ≥0∞ :=
  ∫⁻ z in spaceTimeCylinder D s c, ‖η z.1‖ₑ ^ p.val * ‖G z‖ₑ ^ p.val

/-- Cutoff error (`lem:persistence`). -/
def cutoffError {n : ℕ} (p : Exponent) (D : Set (Space n)) (s c : ℝ)
    (η : {η : Space n → ℝ // ContDiff ℝ ∞ η}) (u : Space n × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in spaceTimeCylinder D s c, ‖u z‖ₑ ^ p.val * ‖smoothSpatialGradient η.val z.1‖ₑ ^ p.val

variable {n : ℕ}

/-- The forward-averaged inequality against smooth tests (`lem:persistence`). -/
theorem forwardAverage_inequality {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (H : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) V G)
    (hV : MemLp V p.q (cylinderMeasure D a c)) (hG : MemLp G p.q (cylinderMeasure D a c))
    (hh : 0<h)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (c-h))) (hφ : ∀ y, 0≤φ.val y) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
    let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => A y (G y) i)
    Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) μ) ∧
    (∫ y, (∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂μ) ≤ 0 := by
  let μx := volume.restrict D
  let μ := μx.prod (volume : Measure ℝ)
  let δMeasure := volume.restrict (Ioc 0 h)
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
  let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => A y (G y) i)
  let q := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
  let Q := fun i : Fin n => fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i
  have hv : MemLp v p.q μ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV
  have hflux := memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hG
  have hf : ∀ i, MemLp (f i) p.dual.q μ := fun i =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ ((hflux).eval_piLp i)
  have hq : MemLp q p.dual.q μ := by
    have hq₀ := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q
      (volume.prod volume)
    dsimp only [μ, μx]
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact hq₀.restrict _
  have hQ : ∀ i, MemLp (Q i) p.q μ := by
    intro i
    have hQ₀ := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q
      (volume.prod volume)).eval_piLp i
    dsimp only [μ, μx]
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) D]
    exact hQ₀.restrict _
  have hT := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini μx p p.dual p.holder_conjugate.symm h v q hv hq
  have hS := fun i => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini μx p.dual p p.holder_conjugate h
    (f i) (Q i) (hf i) (hQ i)
  let R : ℝ → ℝ := fun r =>
    (∑ i, ∫ y, f i (y.1,y.2+r)*Q i y ∂μ) -
      ∫ y, v (y.1,y.2+r)*q y ∂μ
  have hRint : Integrable R δMeasure :=
    (integrable_finsetSum Finset.univ (fun i _ => (hS i).1)).sub hT.1
  have hRnonpos : ∀ᵐ r ∂δMeasure, R r ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c) :=
      ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translatedTest_mem φ hr.1.le hr.2⟩
    have ht0 : (∫ y, weakIntegrand A V G ψ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ≤ 0 :=
      (by
        rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
          from Measure.prod_restrict D (Ioo a c)]
        simpa [Pi.zero_apply] using H.2 ψ (fun y => by
          change 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ.val y
          rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest_apply]
          exact hφ _))
    have hti : Integrable (fun y => v y*q (y.1,y.2-r)) μ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μx p p.dual p.holder_conjugate.symm r v q hv hq
    have hsi : ∀ i, Integrable (fun y => f i y*Q i (y.1,y.2-r)) μ := fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μx p.dual p p.holder_conjugate r (f i) (Q i) (hf i) (hQ i)
    have heq : R r = ∫ y, weakIntegrand A V G ψ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c := by
      dsimp only [R]
      have hs (i : Fin n) : (∫ y, f i (y.1,y.2+r)*Q i y ∂μ) =
          ∫ y, f i y*Q i (y.1,y.2-r) ∂μ :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p.dual p p.holder_conjugate r
          (f i) (Q i) (hf i) (hQ i)
      simp_rw [hs]
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq μx p p.dual p.holder_conjugate.symm r v q hv hq]
      rw [← integral_finsetSum Finset.univ (fun i _ => hsi i), ← integral_sub
        (integrable_finsetSum Finset.univ (fun i _ => hsi i)) hti]
      rw [show (∫ y, weakIntegrand A V G ψ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
        ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (weakIntegrand A V G ψ) y ∂μ by
          simpa only [mul_one, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, μ, μx] using PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_pairing_eq (μ := μx)
            (weakIntegrand A V G ψ) (fun _ => 1)]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y.2 ∈ Ioo a c
      · simp only [v, f, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, mem_prod, mem_univ, true_and, hy,
          indicator_of_mem]
        change _ = weakIntegrand A V G (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.translateTest r φ) y
        rw [PParabolic.Coefficient.weakIntegrand, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testTimeDerivative_translateTest r φ.property.1,
          PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.testSpatialGradient_translateTest r φ.property.1, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp only [Q, q]
        simp_rw [mul_comm (A y (G y) _)]
        ring
      · have hny : y ∉ univ ×ˢ Ioo a c := fun hmem => hy hmem.2
        simp only [v, f, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, indicator_of_notMem hny, zero_mul,
          Finset.sum_const_zero, sub_zero]
    rw [heq]
    exact ht0
  have hRle : (∫ r, R r ∂δMeasure) ≤ 0 := integral_nonpos_of_ae hRnonpos
  refine ⟨hT.2.1, fun i => (hS i).2.1, ?_⟩
  rw [integral_sub (integrable_finsetSum Finset.univ (fun i _ => (hS i).2.1)) hT.2.1,
    integral_finsetSum Finset.univ (fun i _ => (hS i).2.1)]
  simp_rw [(hS _).2.2]
  rw [hT.2.2, ← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun i _ => (hS i).1),
    ← mul_sub, ← integral_sub (integrable_finsetSum Finset.univ (fun i _ => (hS i).1)) hT.1]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hh).le hRle

/-- The forward difference quotient form of the averaged inequality (`lem:persistence`). -/
theorem forwardDifferenceQuotient_inequality {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c h : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (H : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) V G) (hb : Bornology.IsBounded D)
    (hV : MemLp V p.q (cylinderMeasure D a c)) (hG : MemLp G p.q (cylinderMeasure D a c))
    (hh : 0<h)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a (c-h))) (hφ : ∀ y, 0≤φ.val y) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
    let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => A y (G y) i)
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) μ) ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * φ.val y +
      ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f i (y.1,t)) y.2 *
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i ∂μ) ≤ 0 := by
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
  let f := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c (fun y => A y (G y) i)
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  have hvi : Integrable v μ := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V
      (memLp_one_iff_integrable.mpr (hV.integrable p.q_one_lt.le)))
  have hv := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hV
  obtain ⟨hti, hsi, hineq⟩ := forwardAverage_inequality (ν := ν) (Λ := Λ) H hV hG hh φ hφ
  obtain ⟨hqi, heq⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.integral_forwardDifferenceQuotient_test hv hvi hh φ
  refine ⟨hqi, hsi, ?_⟩
  rw [integral_add hqi (integrable_finsetSum Finset.univ (fun i _ => hsi i)), heq]
  rw [integral_sub (integrable_finsetSum Finset.univ (fun i _ => hsi i)) hti] at hineq
  linarith only [hineq]

/-- Countably many fixed tests suffice to obtain one good set for the whole
closure, even when the time-dependent functionals are given only a.e (`lem:persistence`). -/
theorem ae_nonpos_on_closure {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [SecondCountableTopology X] {μ : Measure T}
    (S : Set X) (L : T → X → ℝ)
    (hL : ∀ᵐ t ∂μ, Continuous (L t))
    (hS : ∀ x ∈ S, ∀ᵐ t ∂μ, L t x ≤ 0) :
    ∀ᵐ t ∂μ, ∀ x ∈ closure S, L t x ≤ 0 := by
  obtain ⟨S₀, hcount, hDense⟩ := TopologicalSpace.exists_countable_dense (α := S)
  let : Countable S₀ := hcount.to_subtype
  have ha : ∀ᵐ t ∂μ, ∀ x : S₀, L t x ≤ 0 :=
    ae_all_iff.mpr (fun x => hS x.val x.val.property)
  filter_upwards [hL, ha] with t ht htest
  intro x hx
  have hclosed : IsClosed {y | L t y ≤ 0} := isClosed_le ht continuous_const
  have hsub : Set.image (Subtype.val : S → X) S₀ ⊆ {y | L t y ≤ 0} := by
    rintro _ ⟨y, hy, rfl⟩
    exact htest ⟨y, hy⟩
  apply closure_minimal hsub hclosed
  apply closure_minimal _ isClosed_closure hx
  intro y hy
  exact continuous_subtype_val.range_subset_closure_image_dense hDense ⟨⟨y, hy⟩, rfl⟩

/-- Separability of the spatial Dirichlet test space (`lem:persistence`). -/
theorem secondCountable_dirichlet {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) :
    SecondCountableTopology (FunctionSpaces.DirichletSpace hn p ho hb) := by
  let : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let : Fact (p.q ≠ (⊤ : ℝ≥0∞)) := ⟨ENNReal.ofReal_ne_top⟩
  let g : FunctionSpaces.DirichletSpace hn p ho hb → FunctionSpaces.GradientLp p D :=
    FunctionSpaces.DirichletSpace.gradientLp
  have hg : Isometry g := by
    intro x y
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    change ENNReal.ofReal ‖x.gradientLp - y.gradientLp‖ =
      ENNReal.ofReal ‖(x - y).gradientLp‖
    rw [FunctionSpaces.DirichletSpace.gradientLp_sub]
  let : IsSeparable (FunctionSpaces.spatialMeasure D) := by
    change IsSeparable ((volume : Measure (Space n)).restrict D)
    infer_instance
  let : SecondCountableTopology (FunctionSpaces.GradientLp p D) := by
    change SecondCountableTopology (Lp (HilbertVec n) p.q (FunctionSpaces.spatialMeasure D))
    infer_instance
  exact hg.isEmbedding.secondCountableTopology

/-- The nonnegative Sobolev tests are covered simultaneously. The input
is a sign for each fixed smooth test, and the a.e. continuity of the pairing (`lem:persistence`). -/
theorem ae_nonpos_on_dirichlet_cone {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) {μ : Measure ℝ}
    (L : ℝ → FunctionSpaces.DirichletSpace hn p ho hb → ℝ)
    (hL : ∀ᵐ t ∂μ, Continuous (L t))
    (hs : ∀ (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hsupp : tsupport φ ⊆ D), (∀ x, 0 ≤ φ x) →
      ∀ᵐ t ∂μ, L t (FunctionSpaces.DirichletSpace.ofSupportedSmooth φ hφ hc hsupp) ≤ 0) :
    ∀ᵐ t ∂μ, ∀ w : FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x) → L t w ≤ 0 := by
  let := secondCountable_dirichlet hn p ho hb
  let S : Set (FunctionSpaces.DirichletSpace hn p ho hb) :=
    {w | ∃ (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hsupp : tsupport φ ⊆ D), (∀ x, 0 ≤ φ x) ∧
        w = FunctionSpaces.DirichletSpace.ofSupportedSmooth φ hφ hc hsupp}
  have hS : ∀ w ∈ S, ∀ᵐ t ∂μ, L t w ≤ 0 := by
    rintro w ⟨φ, hφ, hc, hsupp, h0, rfl⟩
    exact hs φ hφ hc hsupp h0
  filter_upwards [ae_nonpos_on_closure S L hL hS] with t ht w hw
  apply ht
  obtain ⟨φ, hφ, hc, hsupp, h0, htend⟩ :=
    Equation.Internal.LocalEnergy.Weak.Testing.exists_nonneg_supportedSmooth_tendsto w hw
  exact mem_closure_iff_seq_limit.mpr
    ⟨_, fun k => ⟨φ k, hφ k, hc k, hsupp k, h0 k, rfl⟩, htend⟩

open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (forwardDifferenceQuotient sourceTimeExtension sourceTimeExtension_memLp
    memLp_forwardDifferenceQuotient memLp_spatialMovingTimeAverage)
open Analysis.Internal (movingTimeAverage)

/-- Insertion of compact Sobolev tests in the forward difference inequality (`lem:persistence`). -/
theorem forwardDifferenceQuotient_mixed_nonpos {p : Exponent} {D : Set (Space n)}
    {a c h : ℝ} {v f : Space n × ℝ → ℝ} {G g : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hv : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) v G)
    (hV : MemLp v p.q (cylinderMeasure D a c)) (hG : MemLp G p.q (cylinderMeasure D a c))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (B : ℝ) (hB : ∀ᵐ z ∂cylinderMeasure D a c, ‖v z‖ ≤ B) (hh : 0 < h)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKQ : K ⊆ spaceTimeCylinder D a (c - h))
    (hs : Function.support f ⊆ K) (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hf₀ : ∀ᵐ z ∂volume, 0 ≤ f z)
    (hgweak : Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let dv := forwardDifferenceQuotient h (sourceTimeExtension a c v)
    let Fh := fun (i : Fin n) (z : Space n × ℝ) => movingTimeAverage h
      (fun r => sourceTimeExtension a c (fun y => A y (G y) i) (z.1,r)) z.2
    Integrable (fun z => dv z * f z) μ ∧
    (∀ i, Integrable (fun z => Fh i z * g z i) μ) ∧
    (∫ z, dv z * f z + ∑ i, Fh i z * g z i ∂μ) ≤ 0 := by
  dsimp only
  have hflux := memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hG
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  have hL2 : MemLp v 2 (cylinderMeasure D a c) := MemLp.of_bound hV.aestronglyMeasurable B hB
  exact Equation.Internal.LocalEnergy.Weak.Renormalized.mixed_residual_nonpos p ho
    K hK hKQ f g hs hf hg hf₀ hgweak _ _
    (memLp_forwardDifferenceQuotient (sourceTimeExtension_memLp _ hL2) h)
    (fun i => memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
      (sourceTimeExtension_memLp _ (hflux.eval_piLp i)) hh)
    (fun φ hφ => (forwardDifferenceQuotient_inequality (ν := ν) (Λ := Λ) hv hb hV hG hh φ hφ).2.2)

/-- The buffered two-endpoint estimate used to reach the zero bottom.
For a good endpoint t the bound holds for every earlier a in one conull set (`lem:persistence`). -/
private def InteriorEnergyAt {n : ℕ} (p : Exponent) (A : StructureOperator n) (C : ℝ) : Prop :=
  ∀ (D : Set (Space n)) (a c : ℝ) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ) (M : ℝ),
    IsOpen D → Bornology.IsBounded D → a < c →
    IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G →
    Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), 0 ≤ u z ∧ u z ≤ M) →
    (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
    ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ good) ∧
      ∀ a' t, a' ∈ good → t ∈ good → a < a' → a' < t → t < c →
        weightedSliceMoment p D η u t + weightedGradientMoment p D a' t η G ≤
          ENNReal.ofReal C * (weightedSliceMoment p D η u a' + cutoffError p D a' t ⟨η, hη⟩ u)

/-- The zero-bottom estimate uses a cutoff on an
intermediate ball; the right hand side is finite by boundedness (`lem:persistence`). -/
def Internal.ZeroBottomEnergyAt {n : ℕ} (p : Exponent) (A : StructureOperator n) (C : ℝ) : Prop :=
  ∀ (x₀ : Space n) (R r M s T c : ℝ) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
    0 < r → r < R → s < c → c ≤ T →
    IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) u G →
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T), 0 ≤ u z ∧ u z ≤ M) →
    HasZeroInitialTrace (quantitativePhysicalBall x₀ r) s T u →
    (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ quantitativePhysicalBall x₀ r →
    (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
    essSup (weightedSliceMoment p (quantitativePhysicalBall x₀ r) η u) (volume.restrict (Ioo s c)) +
      weightedGradientMoment p (quantitativePhysicalBall x₀ r) s c η G ≤
      ENNReal.ofReal C * cutoffError p (quantitativePhysicalBall x₀ r) s c ⟨η, hη⟩ u

open Equation.LocalEnergy.Weak (HasEnergyOn testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak.Trace
open FunctionSpaces.Evolution (Time timeMeasure)

/-- Conjugate exponent comparison in the degenerate range of `lem:persistence`. -/
private theorem dual_q_le_q (p : Exponent) (hp : 2 < p.val) : p.dual.q ≤ p.q := by
  apply ENNReal.ofReal_le_ofReal
  rw [Exponent.dual_val]
  change p.val / (p.val - 1) ≤ p.val
  exact div_le_self p.pos.le (by linarith)

open Equation.Internal.LocalEnergy.Weak (movingTimeAverage_hilbertVec_coord_ae
  memLp_joint_vector_average)

/-- The time extension of the actual flux of `eq:coefficient-equation` (forthcoming revision of
arXiv:2610.26466) has the same conjugate integrability on the full product. -/
private theorem memLp_flux_timeExtension {p : Exponent} {D : Set (Space n)}
    {a c : ℝ} {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {G : Space n × ℝ → HilbertVec n}
    (hG : MemLp G p.q (cylinderMeasure D a c)) :
    MemLp ((Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z))) p.dual.q
      ((volume.restrict D).prod volume) := by
  rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet,
    ← Measure.prod_restrict (μ := volume.restrict D) (ν := volume),
    Measure.restrict_univ]
  exact memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hG

/-- The factorization of a spatial pairing against a smooth time factor for
the averaged inequality of `lem:persistence`. -/
private theorem integral_tensor_factor {D : Set (Space n)} {a b : ℝ}
    {f : Space n × ℝ → ℝ} {θ : ℝ → ℝ}
    (hθ : tsupport θ ⊆ Ioo a b)
    (hi : Integrable (fun z => f z * θ z.2) ((volume.restrict D).prod volume)) :
    (∫ z, f z * θ z.2 ∂(volume.restrict D).prod volume) =
      ∫ t in Ioo a b, (∫ x, f (x,t) ∂volume.restrict D) * θ t := by
  rw [integral_prod_symm _ hi, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  rw [integral_mul_const]
  by_cases ht : t ∈ Ioo a b
  · rw [indicator_of_mem ht]
  · have hzero : θ t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hθ h))
    simp [ht, hzero]

/-- Fixed spatial test sign for `lem:persistence`, obtained by the
nonnegative tensor tests in the smooth forward difference inequality. -/
private theorem ae_nonpos_forward_pairing_smooth {p : Exponent} {D : Set (Space n)}
    {a c h : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hb : Bornology.IsBounded D) (hU : MemLp u p.q (cylinderMeasure D a c))
    (hG : MemLp G p.q (cylinderMeasure D a c)) (hh : 0 < h)
    (ψ : Space n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D) (hψ₀ : ∀ x, 0 ≤ ψ x)
    {r : ℝ → ℝ} (hr : MemLp r p.dual.q (volume.restrict (Ioo a (c - h))))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a (c - h)),
      r t = (∫ x, forwardDifferenceQuotient h (sourceTimeExtension a c u) (x,t) *
          ψ x ∂spatialMeasure D) +
        ∫ x, inner ℝ (movingTimeAverage h
          (fun v => (Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z)) (x,v)) t)
          (smoothSpatialGradient ψ x) ∂spatialMeasure D) :
    ∀ᵐ t ∂volume.restrict (Ioo a (c - h)), r t ≤ 0 := by
  let I := Ioo a (c - h)
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let F := (Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z))
  let q := forwardDifferenceQuotient h (sourceTimeExtension a c u)
  let f := fun z : Space n × ℝ => q z * ψ z.1 +
    inner ℝ (movingTimeAverage h (fun v => F (z.1,v)) z.2) (smoothSpatialGradient ψ z.1)
  have heF := movingTimeAverage_hilbertVec_coord_ae (volume.restrict D) p.dual
    (memLp_flux_timeExtension (ν := ν) (Λ := Λ) A hG) h
  have hr₀ : MemLp (I.indicator r) p.dual.q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hr
  have hsign := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_nonpos_of_integral_nonneg_smooth p.dual hr₀
    (a := a) (b := c - h)
  have htests : ∀ (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ I → (∀ t, 0 ≤ θ t) → (∫ t, I.indicator r t * θ t) ≤ 0 := by
    intro θ hθ hcθ hsθ hθ₀
    let Φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a (c - h)) :=
      ⟨productTest ψ θ, contDiff_productTest hψ hθ, hasCompactSupport_productTest hcψ hcθ,
        fun z hz => ⟨hsψ (tsupport_productTest hz).1, hsθ (tsupport_productTest hz).2⟩⟩
    obtain ⟨hi, hj, hle⟩ := forwardDifferenceQuotient_inequality (ν := ν) (Λ := Λ) hu hb hU hG hh Φ
      (fun z => mul_nonneg (hψ₀ _) (hθ₀ _))
    let g : Space n × ℝ → ℝ := fun z => q z * Φ.val z +
      ∑ i : Fin n, movingTimeAverage h
        (fun v => sourceTimeExtension a c (fun y => A y (G y) i) (z.1,v)) z.2 *
          testSpatialGradient Φ.val z i
    have hig : Integrable g μ := hi.add (integrable_finsetSum Finset.univ (fun i _ => hj i))
    have hfg : g =ᵐ[μ] fun z => f z * θ z.2 := by
      filter_upwards [heF] with z hz
      simp only [g, f, Φ, productTest_spatialGradient hψ hθ]
      have hcoord (i : Fin n) :
          movingTimeAverage h (fun v => sourceTimeExtension a c
            (fun y => A y (G y) i) (z.1,v)) z.2 =
            movingTimeAverage h (fun v => F (z.1,v)) z.2 i := by
        convert (hz i).symm using 2
        funext v
        by_cases hv : (z.1,v) ∈ (Set.univ : Set (Space n)) ×ˢ Ioo a c <;>
          simp [sourceTimeExtension, hv]
      simp_rw [hcoord]
      change q z * (ψ z.1 * θ z.2) +
        ∑ i : Fin n, movingTimeAverage h (fun v => F (z.1,v)) z.2 i *
          (θ z.2 * smoothSpatialGradient ψ z.1 i) = _
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [add_mul, Finset.sum_mul]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i _
        ring
    have hi' := hig.congr hfg
    have hs : (∫ z, f z * θ z.2 ∂μ) ≤ 0 := by
      rw [← integral_congr_ae hfg]
      exact hle
    rw [integral_tensor_factor hsθ hi'] at hs
    rw [show (fun t => I.indicator r t * θ t) = I.indicator (fun t => r t * θ t)
      from funext (fun t => by by_cases ht : t ∈ I <;> simp [ht]),
      integral_indicator measurableSet_Ioo]
    have hμ : cylinderMeasure D a (c - h) ≤ μ :=
      Measure.prod_mono le_rfl Measure.restrict_le_self
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have hq := Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient
      (sourceTimeExtension_memLp _ hU) h
    have hFh := memLp_joint_vector_average (volume.restrict D) p.dual
      (memLp_flux_timeExtension (ν := ν) (Λ := Λ) A hG) hh
    let : IsFiniteMeasure (volume.restrict (Ioo a (c - h))) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hψq := ((hψ.continuous.memLp_of_hasCompactSupport hcψ :
      MemLp ψ p.dual.q volume).restrict D).comp_fst (ν := volume.restrict (Ioo a (c - h)))
    have hdψ := (FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hψ hcψ).comp_fst
      (ν := volume.restrict (Ioo a (c - h)))
    have hiq : Integrable (fun z => q z * ψ z.1) (cylinderMeasure D a (c - h)) := by
      apply (hψq.integrable_mul (hq.mono_measure hμ)).congr
      exact Eventually.of_forall fun z => mul_comm (ψ z.1) (q z)
    have hiF := Analysis.Internal.integrable_dual_inner p (hFh.mono_measure hμ) hdψ
    apply le_trans _ hs
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [heq, hiq.prod_left_ae, hiF.prod_left_ae] with t ht htq htF
    rw [ht, show (∫ x, f (x,t) ∂spatialMeasure D) =
      (∫ x, q (x,t) * ψ x ∂spatialMeasure D) +
        ∫ x, inner ℝ (movingTimeAverage h (fun v => F (x,v)) t)
          (smoothSpatialGradient ψ x) ∂spatialMeasure D from integral_add htq htF]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr (hsign htests),
      ae_restrict_mem (μ := volume) (s := I) measurableSet_Ioo] with t ht htI
  simpa only [indicator_of_mem htI] using ht

/-- The averaged inequality for `lem:persistence` holds on one time event
for every nonnegative zero-trace spatial test. -/
theorem localAveragedTestingAt {p : Exponent} {ν Λ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (hn : 2 ≤ n) (hp : 2 < p.val) :
    ∀ (D : Set (Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (a c h : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      0 < h → a < c - h →
      IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G →
      MemLp u p.q (cylinderMeasure D a c) →
      MemLp G p.q (cylinderMeasure D a c) →
      let Fh := fun (x : Space n) t => movingTimeAverage h
        (fun r => (Ioo a c).indicator (fun r => A (x,r) (G (x,r))) r) t
      let du := forwardDifferenceQuotient h (sourceTimeExtension a c u)
      ∀ᵐ t ∂volume.restrict (Ioo a (c - h)), ∀ w : DirichletSpace hn p ho hb,
        (∀ᵐ x ∂spatialMeasure D, 0 ≤ w.scalarLp x) →
        Integrable (fun x => du (x,t) * w.scalarLp x) (spatialMeasure D) ∧
        Integrable (fun x => inner ℝ (Fh x t) (w.gradientLp x)) (spatialMeasure D) ∧
        ((∫ x, du (x,t) * w.scalarLp x ∂spatialMeasure D) +
          ∫ x, inner ℝ (Fh x t) (w.gradientLp x) ∂spatialMeasure D) ≤ 0 := by
  intro D ho hb a c h u G hh _ hu hU hG
  dsimp only
  let b := c - h
  let F := (Set.univ ×ˢ Ioo a c).indicator (fun z => A z (G z))
  let Fh : Space n × ℝ → HilbertVec n := fun z =>
    movingTimeAverage h (fun v => F (z.1,v)) z.2
  let q := forwardDifferenceQuotient h (sourceTimeExtension a c u)
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let μt := volume.restrict (Ioo a b)
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure D).prod μt))
  have hμ : cylinderMeasure D a b ≤ μ :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hq : MemLp q p.dual.q (cylinderMeasure D a b) :=
    ((Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient
      (sourceTimeExtension_memLp _ hU) h).mono_measure hμ).mono_exponent (dual_q_le_q p hp)
  have hFh : MemLp Fh p.dual.q (cylinderMeasure D a b) :=
    (memLp_joint_vector_average (volume.restrict D) p.dual
      (memLp_flux_timeExtension (ν := ν) (Λ := Λ) A hG) hh).mono_measure hμ
  obtain ⟨d, hd, hrepr⟩ := exists_source_flux_dual (hn := hn) (ho := ho) (hb := hb) hFh hq.neg
  let L : ℝ → DirichletSpace hn p ho hb → ℝ := fun t =>
    if ht : t ∈ Ioo a b then fun w => -d ⟨t, ht⟩ w else 0
  have hLrepr : ∀ᵐ t ∂μt, ∀ w : DirichletSpace hn p ho hb, L t w =
      (∫ x, q (x,t) * w.scalarLp x ∂spatialMeasure D) +
        ∫ x, inner ℝ (Fh (x,t)) (w.gradientLp x) ∂spatialMeasure D := by
    apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
    filter_upwards [hrepr] with t ht w
    simp only [L, dif_pos t.property, ht, Pi.neg_apply, neg_mul, integral_neg, neg_sub,
      sub_neg_eq_add, add_comm]
  have hLtest (w : DirichletSpace hn p ho hb) : MemLp (fun t => L t w) p.dual.q μt := by
    change MemLp (fun t => L t w) p.dual.q (volume.restrict (Ioo a b))
    rw [← map_comap_subtype_coe (μ := (volume : Measure ℝ)) measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    change MemLp (fun t : Time a b => L t.val w) p.dual.q (timeMeasure a b)
    have he := (((ContinuousLinearMap.apply ℝ ℝ) w).comp_memLp' hd).neg
    convert he using 1
    funext t
    change L t.val w = -(d t w)
    simp only [L, dif_pos t.property]
  have hLc : ∀ᵐ t ∂μt, Continuous (L t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo a b) measurableSet_Ioo] with t ht
    simp only [L, dif_pos ht]
    exact (d ⟨t,ht⟩).continuous.neg
  have hcon := ae_nonpos_on_dirichlet_cone hn p ho hb L hLc
    (fun ψ hψ hcψ hsψ hψ₀ => by
      apply ae_nonpos_forward_pairing_smooth (ν := ν) (Λ := Λ) hu hb hU hG hh ψ hψ hcψ hsψ hψ₀ (hLtest _)
      filter_upwards [hLrepr] with t ht
      rw [ht]
      congr 1
      · apply integral_congr_ae
        filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_value_ae (hn := hn) (hb := hb) ψ hψ hcψ hsψ] with x hx
        rw [hx]
      · apply integral_congr_ae
        filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_gradient_ae (hn := hn) (hb := hb) ψ hψ hcψ hsψ] with x hx
        rw [hx])
  filter_upwards [hcon, hLrepr, Analysis.Internal.ae_memLp_sections p.dual hq,
      Analysis.Internal.ae_memLp_sections p.dual hFh] with t ht ht' htq htF
  intro w hw
  have hF_eq (x : Space n) : Fh (x,t) = movingTimeAverage h
      (fun v => (Ioo a c).indicator (fun v => A (x,v) (G (x,v))) v) t := by
    change movingTimeAverage h (fun v => F (x,v)) t = _
    apply congrArg (fun f => movingTimeAverage h f t)
    funext v
    by_cases hv : v ∈ Ioo a c <;> simp [F, hv]
  simp_rw [← hF_eq]
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  exact ⟨htq.integrable_mul (Lp.memLp w.scalarLp),
    Analysis.Internal.integrable_dual_inner p htF (Lp.memLp w.gradientLp), ht' w ▸ ht w hw⟩

/-- Simultaneous good testing times and small bottom square moments.
The sequence is strictly decreasing, so the corresponding open intervals
increase to the full open-bottom interval (`lem:persistence`). -/
theorem exists_good_bottom_sequence {s T : ℝ} (hsT : s < T) {E : Set ℝ}
    (hE : ∀ᵐ t ∂volume.restrict (Ioo s T), t ∈ E) {m : ℝ → ℝ≥0∞}
    (htrace : Tendsto m (initialTraceFilter s T) (𝓝 0)) :
    ∃ a : ℕ → ℝ, StrictAnti a ∧ (∀ j, a j ∈ Ioo s T ∧ a j ∈ E) ∧
      Tendsto a atTop (𝓝 s) ∧ Tendsto (m ∘ a) atTop (𝓝 0) := by
  let ℓ := initialTraceFilter s T
  have : NeBot ℓ := Equation.Internal.LocalEnergy.Weak.initialTraceFilter_neBot hsT
  have hℓn : ℓ ≤ 𝓝[Ioo s T] s := Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s T
  have hℓae : ℓ ≤ ae volume := Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae s T
  have hJ : ∀ᶠ t in ℓ, t ∈ Ioo s T := hℓn self_mem_nhdsWithin
  have hEg : ∀ᶠ t in ℓ, t ∈ E := by
    filter_upwards [hℓae ((ae_restrict_iff' measurableSet_Ioo).mp hE), hJ] with t ht htJ
    exact ht htJ
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have he (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hpick (j : ℕ) (upper : {t : ℝ // s < t}) :
      ∃ t, t ∈ Ioo s T ∧ t ∈ E ∧ t < upper.val ∧ t < s + ε j ∧ m t < ENNReal.ofReal (ε j) := by
    have hu : ∀ᶠ t in ℓ, t < upper.val :=
      hℓn (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds upper.property))
    have ht : ∀ᶠ t in ℓ, t < s + ε j :=
      hℓn (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right _ (he j))))
    have hm := htrace.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (he j)))
    exact (hJ.and (hEg.and (hu.and (ht.and hm)))).exists
  let chooseTime (j : ℕ) (upper : {t : ℝ // s < t}) : {t : ℝ // s < t} :=
    ⟨(hpick j upper).choose, (hpick j upper).choose_spec.1.1⟩
  let times : ℕ → {t : ℝ // s < t} :=
    Nat.rec (chooseTime 0 ⟨T, hsT⟩) (fun j t => chooseTime (j+1) t)
  let a : ℕ → ℝ := fun j => (times j).val
  have hspec (j : ℕ) : a j ∈ Ioo s T ∧ a j ∈ E ∧ a j < s + ε j ∧ m (a j) < ENNReal.ofReal (ε j) := by
    cases j with
    | zero =>
      obtain ⟨hJ, hE, _, ht, hm⟩ := (hpick 0 ⟨T, hsT⟩).choose_spec
      exact ⟨hJ, hE, ht, hm⟩
    | succ j =>
      obtain ⟨hJ, hE, _, ht, hm⟩ := (hpick (j+1) (times j)).choose_spec
      exact ⟨hJ, hE, ht, hm⟩
  refine ⟨a, strictAnti_nat_of_succ_lt (fun j => (hpick (j+1) (times j)).choose_spec.2.2.1),
    fun j => ⟨(hspec j).1, (hspec j).2.1⟩, ?_, ?_⟩
  · have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hεs : Tendsto (fun j => s + ε j) atTop (𝓝 s) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := s)).add hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεs
      (fun j => (hspec j).1.1.le) (fun j => (hspec j).2.2.1.le)
  · have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hε' : Tendsto (fun j => ENNReal.ofReal (ε j)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε'
      (fun _ => bot_le) (fun j => (hspec j).2.2.2.le)

/-- The weighted bottom square in `lem:persistence` vanishes along the
essential right trace filter. -/
theorem tendsto_weightedSliceMoment_zero {p : Exponent} {D : Set (Space n)}
    {s T : ℝ} {u : Space n × ℝ → ℝ} {η : Space n → ℝ}
    (hu : HasZeroInitialTrace D s T u) (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) :
    Tendsto (weightedSliceMoment p D η u) (initialTraceFilter s T) (𝓝 0) := by
  have he : ∀ᶠ t in initialTraceFilter s T,
      weightedSliceMoment p D η u t ≤ (eLpNorm (fun x => u (x,t)) 2 (volume.restrict D)) ^ (2 : ℝ) := by
    filter_upwards [(tendsto_order.1 hu.2.2).2 ∞ ENNReal.zero_lt_top] with t ht
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (aestronglyMeasurable_of_eLpNorm_lt_top ht),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one]
    apply lintegral_mono
    intro x
    have hηx : ‖η x‖ₑ ^ p.val ≤ 1 := by
      rw [Real.enorm_eq_ofReal (hη x).1, ← ENNReal.one_rpow p.val]
      exact ENNReal.rpow_le_rpow (by simpa using ENNReal.ofReal_le_ofReal (hη x).2) p.pos.le
    exact mul_le_of_le_one_right' hηx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
    (Eventually.of_forall fun _ => zero_le) he
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
    (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp hu.2.2

/-- Exhaustion of an open time window at both ends in the zero-bottom argument
for `lem:persistence`. The finite error bounds the initially local gradient
moments before their finiteness through the bottom is known. -/
private theorem essSup_add_lintegral_le_of_good_bottom {X : Type*} [MeasurableSpace X]
    (D : Set X) (μ : Measure (X × ℝ)) {s c T : ℝ} (hsc : s < c) (hcT : c ≤ T)
    {m : ℝ → ℝ≥0∞} {g e : X × ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {E : Set ℝ} (hE : ∀ᵐ t ∂volume.restrict (Ioo s T), t ∈ E)
    (htrace : Tendsto m (initialTraceFilter s T) (𝓝 0))
    (hbound : ∀ a t, a ∈ E → t ∈ E → s < a → a < t → t < c →
      m t + (∫⁻ z in D ×ˢ Ioo a t, g z ∂μ) ≤
        C * (m a + ∫⁻ z in D ×ˢ Ioo a t, e z ∂μ)) :
    essSup m (volume.restrict (Ioo s c)) + (∫⁻ z in D ×ˢ Ioo s c, g z ∂μ) ≤
      C * (∫⁻ z in D ×ˢ Ioo s c, e z ∂μ) + C * (∫⁻ z in D ×ˢ Ioo s c, e z ∂μ) := by
  obtain ⟨a, ha, haE, hat, ham⟩ := exists_good_bottom_sequence (hsc.trans_le hcT) hE htrace
  let B := ∫⁻ z in D ×ˢ Ioo s c, e z ∂μ
  have hlocal (t : ℝ) (ht : t ∈ Ioo s c) (htE : t ∈ E) :
      m t + (∫⁻ z in D ×ˢ Ioo s t, g z ∂μ) ≤ C * B := by
    have hu : (⋃ j : ℕ, D ×ˢ Ioo (a j) t) = D ×ˢ Ioo s t := by
      ext z
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := mem_iUnion.mp hz
        exact ⟨hj.1, (haE j).1.1.trans hj.2.1, hj.2.2⟩
      · intro hz
        obtain ⟨j, hj⟩ := (hat.eventually (gt_mem_nhds hz.2.1)).exists
        exact mem_iUnion.mpr ⟨j, hz.1, hj, hz.2.2⟩
    rw [← hu, setLIntegral_iUnion_of_directed g
      (fun i j => ⟨max i j,
        Set.prod_mono subset_rfl (Ioo_subset_Ioo_left (ha.antitone (le_max_left _ _))),
        Set.prod_mono subset_rfl (Ioo_subset_Ioo_left (ha.antitone (le_max_right _ _)))⟩)]
    rw [ENNReal.add_iSup]
    apply iSup_le
    intro j
    have hlim : Tendsto (fun k : ℕ => C * (m (a k) + B)) atTop (𝓝 (C * B)) := by
      apply ENNReal.Tendsto.const_mul _ (Or.inr hC)
      simpa only [Function.comp_def, zero_add] using ham.add (tendsto_const_nhds (x := B))
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop j, hat.eventually (gt_mem_nhds ht.1)] with k hkj hkt
    calc
      _ ≤ m t + ∫⁻ z in D ×ˢ Ioo (a k) t, g z ∂μ :=
        add_le_add_right (lintegral_mono_set (Set.prod_mono subset_rfl
          (Ioo_subset_Ioo_left (ha.antitone hkj)))) _
      _ ≤ _ := (hbound (a k) t (haE k).2 htE (haE k).1.1 hkt ht.2).trans
        (mul_le_mul' le_rfl (add_le_add_right (lintegral_mono_set
          (Set.prod_mono subset_rfl (Ioo_subset_Ioo (haE k).1.1.le ht.2.le))) _) )
  have he : ∀ᵐ t ∂volume.restrict (Ioo s c), t ∈ E :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hcT) hE
  have hm : essSup m (volume.restrict (Ioo s c)) ≤ C * B := by
    apply essSup_le_of_ae_le (C * B)
    filter_upwards [he, ae_restrict_mem (μ := volume) (s := Ioo s c) measurableSet_Ioo]
      with t htE ht
    exact le_trans le_self_add (hlocal t ht htE)
  have hg (d : ℝ) (hd : d < c) : (∫⁻ z in D ×ˢ Ioo s d, g z ∂μ) ≤ C * B := by
    have hvol : volume (Ioo (max s d) c) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hsc hd))).ne'
    have hgood := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_left (le_max_left s d)) he
    have : NeBot (ae (volume.restrict (Ioo (max s d) c))) :=
      ae_neBot.2 (by simpa [Measure.restrict_eq_zero] using hvol)
    obtain ⟨t, htE, ht⟩ :=
      (hgood.and (ae_restrict_mem (μ := volume) (s := Ioo (max s d) c) measurableSet_Ioo)).exists
    exact (lintegral_mono_set (Set.prod_mono subset_rfl
      (Ioo_subset_Ioo_right ((le_max_right s d).trans ht.1.le)))).trans
        (le_trans le_add_self (hlocal t ⟨(le_max_left s d).trans_lt ht.1, ht.2⟩ htE))
  let t (j : ℕ) := c - 1 / ((j : ℝ) + 1)
  have htt : Tendsto t atTop (𝓝 c) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlt (j : ℕ) : t j < c := sub_lt_self _ (by positivity)
  have htmono : Monotone t := by
    intro i j hij
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) _
  have hu : (⋃ j : ℕ, D ×ˢ Ioo s (t j)) = D ×ˢ Ioo s c := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      exact ⟨hj.1, hj.2.1, hj.2.2.trans (hlt j)⟩
    · intro hz
      obtain ⟨j, hj⟩ := (htt.eventually (lt_mem_nhds hz.2.2)).exists
      exact mem_iUnion.mpr ⟨j, hz.1, hz.2.1, hj⟩
  apply add_le_add hm
  change _ ≤ C * B
  conv_lhs => rw [← hu]
  rw [setLIntegral_iUnion_of_directed g
    (fun i j => ⟨max i j,
      Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (htmono (le_max_left _ _))),
      Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (htmono (le_max_right _ _)))⟩)]
  exact iSup_le fun j => hg (t j) (hlt j)

/-- A strictly smaller physical ball is compactly contained in the larger ball
of `lem:persistence`. -/
theorem closure_quantitativePhysicalBall_subset {x₀ : Space n} {r R : ℝ} (h : r < R) :
    closure (quantitativePhysicalBall x₀ r) ⊆ quantitativePhysicalBall x₀ R := by
  have hc : Continuous (fun x : Space n => spatialLength (x - x₀)) := by
    simp only [Analysis.spatialLength_eq_norm]
    exact ((HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hcl : closure (quantitativePhysicalBall x₀ r) ⊆ {x | spatialLength (x - x₀) ≤ r} :=
    closure_minimal (fun _ hx => (show spatialLength (_ - x₀) < r from hx).le)
      (isClosed_le hc continuous_const)
  exact fun _ hx => lt_of_le_of_lt (hcl hx) h

/-- Turn the interior bound into the zero-bottom estimate of `lem:persistence`
by a countable buffered exhaustion and essential trace convergence. -/
private theorem zeroBottomEnergyAt_of_interiorEnergyAt {p : Exponent} {A : StructureOperator n} {C : ℝ}
    (hInterior : InteriorEnergyAt p A C) : Internal.ZeroBottomEnergyAt p A (2 * C) := by
  intro x₀ R r M s T c u G η _ hrR hsc hcT hu hBounds htrace hη hcη hsη hη01
  let D := quantitativePhysicalBall x₀ r
  let Q := spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T
  have ho : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ r
  have hb : Bornology.IsBounded D := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x₀ r
  have hD : closure D ⊆ quantitativePhysicalBall x₀ R := closure_quantitativePhysicalBall_subset hrR
  let W := {ab : ℚ × ℚ // s < (ab.1 : ℝ) ∧ (ab.1 : ℝ) < (ab.2 : ℝ) ∧ (ab.2 : ℝ) < T}
  let l (w : W) : ℝ := w.val.1
  let r' (w : W) : ℝ := w.val.2
  have hlocal (w : W) := by
    have hQ (w : W) : closure D ×ˢ Icc (l w) (r' w) ⊆ Q := by
      intro z hz
      exact ⟨hD hz.1, w.property.1.trans_le hz.2.1, hz.2.2.trans_lt w.property.2.2⟩
    have hsub : spaceTimeCylinder D (l w) (r' w) ⊆ Q :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans (hQ w)
    have henergy := hu.1.rawEnergy.2.2 D ho hb.isCompact_closure _ _ w.property.2.1 (hQ w)
    exact hInterior D (l w) (r' w) u G η M ho hb w.property.2.1
      (hu.restrict (ho.prod isOpen_Ioo) hsub) henergy
      (ae_mono (Measure.restrict_mono hsub le_rfl) hBounds) hη hcη hsη hη01
  choose good hgood hestimate using hlocal
  let E := {t : ℝ | ∀ w : W, t ∈ Ioo (l w) (r' w) → t ∈ good w}
  have hE : ∀ᵐ t ∂volume.restrict (Ioo s T), t ∈ E := by
    apply ae_all_iff.mpr
    intro w
    exact ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp (hgood w))
  unfold weightedGradientMoment cutoffError
  have hb' := essSup_add_lintegral_le_of_good_bottom D volume hsc hcT ENNReal.ofReal_ne_top
    hE (tendsto_weightedSliceMoment_zero (p := p) htrace hη01)
    (g := fun z => ‖η z.1‖ₑ ^ p.val * ‖G z‖ₑ ^ p.val)
    (e := fun z => ‖u z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val)
    (C := ENNReal.ofReal C)
  have he (a t : ℝ) (ha : a ∈ E) (ht : t ∈ E) (hsa : s < a) (hat : a < t) (htc : t < c) :
      weightedSliceMoment p D η u t + weightedGradientMoment p D a t η G ≤
        ENNReal.ofReal C * (weightedSliceMoment p D η u a + cutoffError p D a t ⟨η, hη⟩ u) := by
    obtain ⟨α, hsα, hαa⟩ := exists_rat_btwn hsa
    obtain ⟨β, htβ, hβT⟩ := exists_rat_btwn (htc.trans_le hcT)
    let w : W := ⟨(α, β), hsα, hαa.trans (hat.trans htβ), hβT⟩
    exact hestimate w a t (ha w ⟨hαa, hat.trans htβ⟩) (ht w ⟨hαa.trans hat, htβ⟩)
      hαa hat htβ
  specialize hb' he
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    two_mul, add_mul]
  exact hb'

/-- Real cutoff powers in the energy and Sobolev tests of `lem:persistence`. -/
theorem cutoff_rpow {η : Space n → ℝ} {a : ℝ} (ha : 1 ≤ a)
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η) :
    ContDiff ℝ 1 (fun x => η x ^ a) ∧ HasCompactSupport (fun x => η x ^ a) ∧
    tsupport (fun x => η x ^ a) ⊆ tsupport η ∧
    ∀ x, smoothSpatialGradient (fun x => η x ^ a) x =
      (a * η x ^ (a - 1)) • smoothSpatialGradient η x := by
  have hc : ContDiff ℝ 1 (fun x => η x ^ a) :=
    (Real.contDiff_rpow_const_of_le (n := 1) (by simpa using ha)).comp (hη.of_le (by simp))
  have hs : tsupport (fun x => η x ^ a) ⊆ tsupport η := by
    refine closure_minimal ?_ (isClosed_tsupport η)
    intro x hx
    by_contra h
    exact (Function.mem_support.mp hx) (by rw [image_eq_zero_of_notMem_tsupport h,
      Real.zero_rpow (by linarith : a ≠ 0)])
  refine ⟨hc, HasCompactSupport.of_support_subset_isCompact hcη.isCompact
    ((subset_tsupport _).trans hs), hs, fun x => ?_⟩
  have hd := ((hη.differentiable (by simp) x).hasFDerivAt.rpow_const (p := a) (Or.inr ha)).fderiv
  apply PiLp.ext
  intro i
  simp only [smoothSpatialGradient, hd, PiLp.smul_apply, HilbertVec.ofVec, PiLp.toLp_apply,
    smul_apply]

open Equation.Internal.LocalEnergy.Weak.Renormalized
  (averagedValue averagedGradient averaged_hasEnergyOn averagedValue_range)
open FunctionSpaces.Internal.LocalEnergy.Spatial
  (cutoffElement cutoffElement_value_ae cutoffElement_gradient_ae
    continuous_spatialGradient hasCompactSupport_spatialGradient)

/-- The time primitive for the square test in `lem:persistence`, integrated
over the spatial fibers. -/
private theorem integral_forward_square_mul_eq {D : Set (Space n)}
    {f : Space n × ℝ → ℝ} (hf : MemLp f 2 ((volume.restrict D).prod volume))
    {h a t : ℝ} (hh : 0 < h) (hat : a < t) (q : Space n → ℝ)
    (hqm : Measurable q) (hq₀ : ∀ x, 0 ≤ q x) (hq₁ : ∀ x, q x ≤ 1)
    (hV : ∀ b : ℝ, MemLp (fun x => movingTimeAverage h (fun r => f (x,r)) b) 2
      (volume.restrict D))
    (hi : Integrable (fun z => forwardDifferenceQuotient h f z *
      (q z.1 * movingTimeAverage h (fun r => f (z.1,r)) z.2)) (cylinderMeasure D a t)) :
    (∫ z, forwardDifferenceQuotient h f z *
      (q z.1 * movingTimeAverage h (fun r => f (z.1,r)) z.2) ∂cylinderMeasure D a t) =
    (∫ x in D, (1/2 : ℝ) * q x *
      (movingTimeAverage h (fun r => f (x,r)) t)^2) -
    (∫ x in D, (1/2 : ℝ) * q x *
      (movingTimeAverage h (fun r => f (x,r)) a)^2) := by
  let V (t : ℝ) (x : Space n) := movingTimeAverage h (fun r => f (x,r)) t
  let two : Exponent := ⟨2, by norm_num⟩
  have hf' : MemLp f two.q ((volume.restrict D).prod volume) := by
    simpa [two, Exponent.q] using hf
  have hs := Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume.restrict D) two hf'
  have hex (b : ℝ) : Integrable (fun x => (1/2 : ℝ) * q x * (V b x)^2) (volume.restrict D) := by
    have hi := FunctionSpaces.Internal.LocalEnergy.integrable_weighted_square q hqm hq₀ hq₁
      ((hV b).toLp (V b))
    apply (hi.const_mul (1/2 : ℝ)).congr
    filter_upwards [(hV b).coeFn_toLp] with x hx
    rw [hx, mul_assoc]
  rw [cylinderMeasure, integral_prod _ hi, ← integral_sub (hex t) (hex a)]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  let J := fun s : ℝ => s^2 / 2
  have hJ : ContDiff ℝ 1 J := (contDiff_id.pow 2).div_const 2
  have hdJ (s : ℝ) : deriv J s = s := by
    simp [J, deriv_div_const]
  have hq : AbsolutelyContinuousOnInterval (fun _ : ℝ => q x) a t :=
    (contDiff_const (c := q x) : ContDiff ℝ 1 (fun _ : ℝ => q x)).contDiffOn.absolutelyContinuousOnInterval
  have h := Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time
    (hx.locallyIntegrable two.q_one_lt.le) hJ hh hq
  rw [intervalIntegral.integral_of_le hat.le] at h
  simp only [hdJ, deriv_const, mul_zero, intervalIntegral.integral_zero, sub_zero] at h
  rw [← restrict_Ioo_eq_restrict_Ioc] at h
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with b
    simp only [forwardDifferenceQuotient]
    ring
  · dsimp [J, V]
    ring

/-- The buffered square energy inequality from the (u_h q) test in
`lem:persistence`. The two endpoints are strictly inside the averaging slab. -/
private theorem forward_square_energy {p : Exponent} {D : Set (Space n)}
    (hn : 2 ≤ n) (hp : 2 < p.val) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c a' t h : ℝ} (ha : a < a') (hat : a' < t) (ht : t < c - h) (hh : 0 < h)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {M : ℝ} (hB : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ u z ∧ u z ≤ M)
    (q : Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (hV : ∀ b : ℝ, MemLp (fun x => averagedValue h a c u (x,b)) 2 (volume.restrict D)) :
    let V := averagedValue h a c u
    let H := averagedGradient h a c G
    let Fh := fun z : Space n × ℝ => movingTimeAverage h
      (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
    (∫ x in D, (1/2 : ℝ) * q x * V (x,t)^2) +
      (∫ z, inner ℝ (Fh z) (q z.1 • H z + V z • smoothSpatialGradient q z.1)
        ∂cylinderMeasure D a' t) ≤
    ∫ x in D, (1/2 : ℝ) * q x * V (x,a')^2 := by
  dsimp only
  let V := averagedValue h a c u
  let H := averagedGradient h a c G
  let f := sourceTimeExtension a c u
  let Q := forwardDifferenceQuotient h f
  let Fh : Space n × ℝ → HilbertVec n := fun z => movingTimeAverage h
    (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo a' t)
  let μ := cylinderMeasure D a' t
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) :=
    inferInstanceAs (IsFiniteMeasure (μx.prod (volume.restrict (Ioo a c))))
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have h2p : (2 : ℝ≥0∞) ≤ p.q := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hf2 : MemLp f 2 (μx.prod volume) :=
    sourceTimeExtension_memLp _ (hE.value_memLp.mono_exponent h2p)
  have hQ := (Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient
    hf2 h).mono_measure (Measure.prod_mono (ν := μt) le_rfl Measure.restrict_le_self)
  have hE' := averaged_hasEnergyOn hb hE hh a' t
  have hv := hE'.value_memLp.mono_exponent h2p
  have hG := hE'.gradient_memLp
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ μx).comp_fst μt
  have hdqtop : MemLp (fun z : Space n × ℝ => smoothSpatialGradient q z.1) ⊤ μ :=
    ((continuous_spatialGradient hq).memLp_of_hasCompactSupport (hasCompactSupport_spatialGradient hcq)
      : MemLp (smoothSpatialGradient q) ⊤ μx).comp_fst μt
  have hFh : MemLp Fh p.dual.q μ := by
    have h := memLp_joint_vector_average μx p.dual
      (memLp_flux_timeExtension (ν := ν) (Λ := Λ) A hE.gradient_memLp) hh
    apply (h.mono_measure (Measure.prod_mono (ν := μt) le_rfl Measure.restrict_le_self)).ae_eq
    filter_upwards with z
    apply congrArg (fun F => movingTimeAverage _ F z.2)
    funext r
    by_cases hr : r ∈ Ioo a c <;> simp [hr]
  have hvq : MemLp (fun z => q z.1 * V z) 2 μ := hqtop.fun_mul hv
  have hi : Integrable (fun z => Q z * (q z.1 * V z)) μ := hQ.integrable_mul hvq
  have hj : Integrable (fun z => inner ℝ (Fh z) (q z.1 • H z +
      V z • smoothSpatialGradient q z.1)) μ :=
    Analysis.Internal.integrable_dual_inner p hFh
      ((hqtop.smul hG).add (hE'.value_memLp.smul hdqtop))
  have hs := localAveragedTestingAt (ν := ν) (Λ := Λ) (A := A) hn hp
    D ho hb a c h u G hh (ha.trans (hat.trans ht)) hu hE.value_memLp hE.gradient_memLp
  have hs' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha.le ht.le) hs
  obtain ⟨z, _, hzs⟩ := HasEnergyOn.Internal.exists_profile (h := hE') ho hb
  have hr := averagedValue_range (e := t) hb hE hB hh ha.le (by linarith)
  have hsign : ∀ᵐ b ∂μt,
      (∫ x, Q (x,b) * (q x * V (x,b)) ∂μx) +
        (∫ x, inner ℝ (Fh (x,b)) (q x • H (x,b) + V (x,b) • smoothSpatialGradient q x) ∂μx) ≤ 0 := by
    filter_upwards [hs', hzs, Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hr)] with b hb' hzb hVb
    let w := cutoffElement hn hb q hq hcq hsq (z b)
    have hw : w.scalarLp =ᵐ[μx] fun x => q x * V (x,b) := by
      filter_upwards [cutoffElement_value_ae hn hb q hq hcq hsq (z b), hzb.1] with x hx hvx
      exact hx.trans (congrArg (q x * ·) hvx)
    have hwg : w.gradientLp =ᵐ[μx] fun x =>
        q x • H (x,b) + V (x,b) • smoothSpatialGradient q x := by
      filter_upwards [cutoffElement_gradient_ae hn hb q hq hcq hsq (z b), hzb.1, hzb.2]
        with x hx hvx hgx
      rw [hx, hvx, hgx]
    have hw0 : ∀ᵐ x ∂μx, 0 ≤ w.scalarLp x := by
      filter_upwards [hw, hVb] with x hx hx'
      rw [hx]
      exact mul_nonneg (hq0 x) hx'.1
    have h := (hb' w hw0).2.2
    change (∫ x, Q (x,b) * w.scalarLp x ∂μx) +
      (∫ x, inner ℝ (Fh (x,b)) (w.gradientLp x) ∂μx) ≤ 0 at h
    rw [integral_congr_ae (hw.mono fun _ hx => congrArg (_ * ·) hx),
      integral_congr_ae (hwg.mono fun _ hx => congrArg (inner ℝ _) hx)] at h
    exact h
  have hle := integral_nonpos_of_ae hsign
  rw [integral_add (hi.integral_prod_right) (hj.integral_prod_right),
    ← integral_prod_symm _ hi, ← integral_prod_symm _ hj] at hle
  have htime := integral_forward_square_mul_eq hf2 hh hat q hq.continuous.measurable hq0 hq1 hV hi
  change (∫ z, Q z * (q z.1 * V z) ∂μ) = _ at htime
  change (∫ z, Q z * (q z.1 * V z) ∂μ) +
    (∫ z, inner ℝ (Fh z) (q z.1 • H z + V z • smoothSpatialGradient q z.1) ∂μ) ≤ 0 at hle
  have htime' : (∫ z, Q z * (q z.1 * V z) ∂μ) =
      (∫ x in D, (1/2 : ℝ) * q x * V (x,t)^2) -
        (∫ x in D, (1/2 : ℝ) * q x * V (x,a')^2) := htime
  rw [htime'] at hle
  change (∫ x in D, (1/2 : ℝ) * q x * V (x,t)^2) +
      (∫ z, inner ℝ (Fh z) (q z.1 • H z + V z • smoothSpatialGradient q z.1) ∂μ) ≤
    (∫ x in D, (1/2 : ℝ) * q x * V (x,a')^2)
  linarith only [hle]

/-- Young absorption in the interior square estimate of `lem:persistence`,
with the coercivity and growth constants fixed before the coefficient field. -/
private theorem exists_weightedEnergy_absorption (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (A : StructureOperator n) [IsPStructure p ν Λ A]
      {D : Set (Space n)} {a t : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
      {η : Space n → ℝ}, (hη : ContDiff ℝ ∞ η) → HasCompactSupport η →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → MemLp u p.q (cylinderMeasure D a t) →
      MemLp G p.q (cylinderMeasure D a t) →
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      X/2 + (∫ z, inner ℝ (A z (G z)) (η z.1 ^ p.val • G z +
        u z • ((p.val * η z.1 ^ (p.val - 1)) • smoothSpatialGradient η z.1))
        ∂cylinderMeasure D a t) ≤ Y/2 →
      ENNReal.ofReal X + weightedGradientMoment p D a t η G ≤
        ENNReal.ofReal C * (ENNReal.ofReal Y + cutoffError p D a t ⟨η, hη⟩ u) := by
  obtain ⟨C₀, hC₀, hYoung⟩ := exists_structural_cutoff_young_constant p hν hΛ
  let L := max 1 ν⁻¹
  let C := L * max 1 (2 * C₀)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0 < C := mul_pos hL (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C, hC, ?_⟩
  intro n A _ D a t u G η hη hcη hη01 hu hG X Y hX hY henergy
  let μ := cylinderMeasure D a t
  let q := fun x => η x ^ p.val
  let F := fun z => A z (G z)
  let dη := smoothSpatialGradient η
  let g := fun z : Space n × ℝ => q z.1 * ‖G z‖ ^ p.val
  let e := fun z : Space n × ℝ => ‖u z‖ ^ p.val * ‖dη z.1‖ ^ p.val
  let B := fun z : Space n × ℝ => q z.1 • G z + u z • smoothSpatialGradient q z.1
  obtain ⟨hq, hcq, _, hdq⟩ := cutoff_rpow p.one_lt.le hη hcη
  let : IsFiniteMeasure (volume.restrict (Ioo a t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ (volume.restrict D)).comp_fst _
  have htop : MemLp (fun z : Space n × ℝ => smoothSpatialGradient q z.1) ⊤ μ :=
    ((continuous_spatialGradient hq).memLp_of_hasCompactSupport (hasCompactSupport_spatialGradient hcq)
      : MemLp (smoothSpatialGradient q) ⊤ (volume.restrict D)).comp_fst _
  have hF : MemLp F p.dual.q μ := memLp_flux p (ν := ν) (Λ := Λ) A
    (by rw [show μ = volume.restrict (spaceTimeCylinder D a t)
      from Measure.prod_restrict D (Ioo a t)]; exact Measure.restrict_le_self) hG
  have hBi : MemLp B p.q μ :=
    (hqtop.smul hG).add (hu.smul htop)
  have hpair := Analysis.Internal.integrable_dual_inner p hF hBi
  have hg0 : ∀ z, 0 ≤ g z := fun z => mul_nonneg (Real.rpow_nonneg (hη01 z.1).1 _) (by positivity)
  have he0 : ∀ z, 0 ≤ e z := fun _ => by dsimp [e]; positivity
  have hiG : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    simpa [p.q_toReal, ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable] using hG.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hiU : Integrable (fun z => ‖u z‖ ^ p.val) μ := by
    simpa [p.q_toReal, ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable] using hu.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hgi : Integrable g μ := hiG.mul_of_top_right hqtop
  have hdηc := continuous_spatialGradient (hη.of_le (by simp))
  have hdηk := hasCompactSupport_spatialGradient hcη
  have hdηtop : MemLp (fun z : Space n × ℝ => ‖dη z.1‖ ^ p.val) ⊤ μ := by
    have hc : Continuous (fun x => ‖dη x‖ ^ p.val) :=
      (Real.continuous_rpow_const p.pos.le).comp hdηc.norm
    have hk : HasCompactSupport (fun x => ‖dη x‖ ^ p.val) := by
      apply hdηk.mono
      intro x hx
      by_contra h
      exact (Function.mem_support.mp hx) (by rw [show dη x = 0 from Function.notMem_support.mp h, norm_zero,
        Real.zero_rpow p.pos.ne'])
    exact (hc.memLp_of_hasCompactSupport hk : MemLp _ ⊤ (volume.restrict D)).comp_fst _
  have hei : Integrable e μ := hiU.mul_of_top_left hdηtop
  have hstruct : ∀ᵐ z ∂μ, ∀ ξ : HilbertVec n,
      ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ ∧ ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1) := by
    have hμ : μ ≤ volume := by
      rw [show μ = volume.restrict (spaceTimeCylinder D a t)
        from Measure.prod_restrict D (Ioo a t)]
      exact Measure.restrict_le_self
    filter_upwards [ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)),
      ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hz' ξ
    exact ⟨hz ξ, hz' ξ⟩
  have hpoint : ∀ᵐ z ∂μ, (ν / 2) * g z - C₀ * e z ≤ inner ℝ (F z) (B z) := by
    filter_upwards [hstruct] with z hz
    have hmain := mul_le_mul_of_nonneg_left (hz (G z)).1
      (Real.rpow_nonneg (hη01 z.1).1 p.val)
    have herror := hYoung (F z) (G z) (dη z.1) (u z) (η z.1) (hη01 z.1).1 (hz (G z)).2
    have habs := (neg_abs_le ((p.val * η z.1 ^ (p.val - 1) * u z) * inner ℝ (F z) (dη z.1)))
    dsimp only [B, g, e, q, dη]
    rw [inner_add_right, inner_smul_right, hdq, smul_smul, inner_smul_right]
    simp only [Real.norm_eq_abs] at herror ⊢
    rw [mul_comm (u z) (p.val * η z.1 ^ (p.val - 1))]
    nlinarith only [hmain, herror, habs]
  have hpairLower := integral_mono_ae ((hgi.const_mul (ν / 2)).sub (hei.const_mul C₀))
    hpair hpoint
  have hsplit := integral_sub (hgi.const_mul (ν / 2)) (hei.const_mul C₀)
  change (∫ z, (ν / 2) * g z - C₀ * e z ∂μ) ≤ _ at hpairLower
  rw [hsplit, integral_const_mul, integral_const_mul] at hpairLower
  simp_rw [← hdq] at henergy
  have henergy' : X + ν * (∫ z, g z ∂μ) ≤ Y + 2 * C₀ * (∫ z, e z ∂μ) := by
    linarith only [henergy, hpairLower]
  have hG0 := integral_nonneg (f := g) hg0 (μ := μ)
  have hE0 := integral_nonneg (f := e) he0 (μ := μ)
  have hνL : 1 ≤ L * ν := by
    calc
      1 = ν⁻¹ * ν := (inv_mul_cancel₀ hν.ne').symm
      _ ≤ L * ν := mul_le_mul_of_nonneg_right (le_max_right _ _) hν.le
  have hscaled : X + (∫ z, g z ∂μ) ≤ C * (Y + (∫ z, e z ∂μ)) := by
    calc
      _ ≤ L * (X + ν * (∫ z, g z ∂μ)) := by
        rw [mul_add, ← mul_assoc]
        exact add_le_add (le_mul_of_one_le_left hX (le_max_left _ _))
          (le_mul_of_one_le_left hG0 hνL)
      _ ≤ L * (Y + 2 * C₀ * (∫ z, e z ∂μ)) := mul_le_mul_of_nonneg_left henergy' hL.le
      _ ≤ L * (max 1 (2 * C₀) * Y + max 1 (2 * C₀) * (∫ z, e z ∂μ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (le_mul_of_one_le_left hY (le_max_left _ _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hE0)) hL.le
      _ = _ := by dsimp only [C]; ring
  have hμ : μ = volume.restrict (spaceTimeCylinder D a t) := Measure.prod_restrict D (Ioo a t)
  have hgm : weightedGradientMoment p D a t η G = ENNReal.ofReal (∫ z, g z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
    unfold weightedGradientMoment
    rw [← hμ]
    apply lintegral_congr
    intro z
    change _ = ENNReal.ofReal (η z.1 ^ p.val * ‖G z‖ ^ p.val)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hη01 z.1).1 _),
      ← ENNReal.ofReal_rpow_of_nonneg (hη01 z.1).1 p.pos.le, Real.enorm_eq_ofReal (hη01 z.1).1,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm]
  have hem : cutoffError p D a t ⟨η, hη⟩ u = ENNReal.ofReal (∫ z, e z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hei (Eventually.of_forall he0)]
    unfold cutoffError
    rw [← hμ]
    apply lintegral_congr
    intro z
    change ‖u z‖ₑ ^ p.val * ‖dη z.1‖ₑ ^ p.val =
      ENNReal.ofReal (‖u z‖ ^ p.val * ‖dη z.1‖ ^ p.val)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm, ofReal_norm]
  rw [hgm, hem, ← ENNReal.ofReal_add hX hG0, ← ENNReal.ofReal_add hY hE0,
    ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal hscaled

/-- The good endpoints and square primitive for the fixed spatial weight in
`lem:persistence`. The good event works for every positive averaging width. -/
private theorem exists_weightedEnergy_endpoints {p : Exponent} (hp : 2 < p.val)
    {D : Set (Space n)} (hb : Bornology.IsBounded D) {a c : ℝ}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D a c u G) (q : Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    (∀ h b : ℝ, MemLp (fun x => averagedValue h a c u (x,b)) 2 (volume.restrict D)) ∧
    ∀ᵐ b ∂volume.restrict (Ioo a c),
      MemLp (fun x => u (x,b)) 2 (volume.restrict D) ∧
      Tendsto (fun h => ∫ x in D, (1/2 : ℝ) * q x * (averagedValue h a c u (x,b)) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in D, (1/2 : ℝ) * q x * (u (x,b)) ^ 2)) := by
  let μx := volume.restrict D
  let μt := volume.restrict (Ioo a c)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D a c) := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  let two : Exponent := ⟨2, by norm_num⟩
  have he : two.q = 2 := by norm_num [two, Exponent.q]
  have h2p : two.q ≤ p.q := ENNReal.ofReal_le_ofReal hp.le
  have hf := hE.value_memLp.mono_exponent h2p
  obtain ⟨v, hv, hvs⟩ := Analysis.Internal.exists_lp_sections (μ := μx) (ν := μt) two u hf
  let Z := (Ioo a c).indicator v
  have hZ : MemLp Z two.q volume := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hv
  have hZs : ∀ᵐ b ∂volume, (Z b : Space n → ℝ) =ᵐ[μx] fun x => sourceTimeExtension a c u (x,b) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hvs] with b hb
    by_cases h : b ∈ Ioo a c
    · rw [show Z b = v b from indicator_of_mem h _]
      filter_upwards [hb h] with x hx
      rw [hx, sourceTimeExtension, indicator_of_mem (show (x,b) ∈ Set.univ ×ˢ Ioo a c from ⟨mem_univ _,h⟩)]
    · rw [show Z b = 0 from indicator_of_notMem h _]
      filter_upwards [Lp.coeFn_zero ℝ two.q μx] with x hx
      simp only [sourceTimeExtension, Set.mem_prod, mem_univ, true_and,h, not_false_eq_true,
        indicator_of_notMem, hx, Pi.zero_apply]
  have hId (h b : ℝ) := Existence.Internal.movingTimeAverage_Lp_sections_sigmaFinite two
    (sourceTimeExtension_memLp _ hf) hZ hZs h b
  constructor
  · intro h b
    simpa only [he, averagedValue] using (Lp.memLp (movingTimeAverage h Z b)).ae_eq (hId h b)
  filter_upwards [ae_restrict_of_ae hZs,
    ae_restrict_of_ae (Equation.Internal.LocalEnergy.Weak.Testing.ae_tendsto_movingTimeAverage_of_memLp two hZ),
    ae_restrict_mem (μ := volume) (s := Ioo a c) measurableSet_Ioo] with b hbs hbconv hbmem
  have hbu : (Z b : Space n → ℝ) =ᵐ[μx] fun x => u (x,b) := by
    filter_upwards [hbs] with x hx
    simpa [sourceTimeExtension, hbmem] using hx
  refine ⟨by simpa only [he] using (Lp.memLp (Z b)).ae_eq hbu, ?_⟩
  let E (v : Lp ℝ two.q μx) := (1/2 : ℝ) * ∫ x, q x * (v x)^2 ∂μx
  have hEcAux (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r = 2) :
      Continuous (fun v : Lp ℝ r μx => (1/2 : ℝ) * ∫ x, q x * (v x)^2 ∂μx) := by
    subst r
    exact FunctionSpaces.Internal.LocalEnergy.continuous_weightedEnergy q hq hq0 hq1
  let : Fact (1 ≤ two.q) := ⟨two.q_one_lt.le⟩
  have hEc : Continuous E := hEcAux _ he
  have hEnt (w : Lp ℝ two.q μx) {f : Space n → ℝ} (hw : (w : Space n → ℝ) =ᵐ[μx] f) :
      E w = ∫ x in D, (1/2 : ℝ) * q x * (f x)^2 := by
    dsimp only [E]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx, mul_assoc]
  have hd := (hEc.tendsto (Z b)).comp hbconv
  simpa only [Function.comp_def, averagedValue, hEnt _ hbu, hEnt _ (hId _ _)] using hd

/-- Strong convergence of the forward averages on an interior subslab in
`lem:persistence`. The actual flux is averaged before taking its limit. -/
theorem tendsto_forwardAverages_on_cylinder {p : Exponent} {D : Set (Space n)}
    (ho : IsOpen D) {a c d e : ℝ} (had : a ≤ d) (hec : e ≤ c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hUlp : MemLp u p.q (cylinderMeasure D a c))
    (hGlp : MemLp G p.q (cylinderMeasure D a c))
    {ε : ℕ → ℝ} (hepos : ∀ j, 0 < ε j) (helim : Tendsto ε atTop (𝓝 0)) :
    let μ := cylinderMeasure D d e
    let V (j : ℕ) := averagedValue (ε j) a c u
    let H (j : ℕ) := averagedGradient (ε j) a c G
    let F (z : Space n × ℝ) := A z (G z)
    let Fh (j : ℕ) (z : Space n × ℝ) := movingTimeAverage (ε j)
      (fun r => (Ioo a c).indicator (fun r => F (z.1,r)) r) z.2
    (∀ j, MemLp (Fh j) p.dual.q μ) ∧
      Tendsto (fun j => eLpNorm (V j - u) p.q μ) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (H j - G) p.q μ) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (Fh j - F) p.dual.q μ) atTop (𝓝 0) := by
  dsimp only
  let μx := volume.restrict D
  let μ := cylinderMeasure D d e
  let μ₀ := μx.prod (volume : Measure ℝ)
  let S : Set (Space n × ℝ) := Set.univ ×ˢ Ioo a c
  let F : Space n × ℝ → HilbertVec n := S.indicator (fun z => A z (G z))
  let H : Space n × ℝ → HilbertVec n := S.indicator G
  let U := sourceTimeExtension a c u
  let Fh (j : ℕ) (z : Space n × ℝ) := movingTimeAverage (ε j) (fun r => F (z.1,r)) z.2
  have hfEq (j : ℕ) (z : Space n × ℝ) : Fh j z = movingTimeAverage (ε j)
      (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2 := by
    change movingTimeAverage (ε j) (fun r => F (z.1,r)) z.2 = _
    apply congrArg (fun f => movingTimeAverage (ε j) f z.2)
    funext r
    by_cases hr : r ∈ Ioo a c <;> simp [F, S, hr]
  let Hh (j : ℕ) := averagedGradient (ε j) a c G
  let Uh (j : ℕ) := averagedValue (ε j) a c u
  have hF := memLp_flux_timeExtension (ν := ν) (Λ := Λ) A hGlp
  have hU := sourceTimeExtension_memLp u hUlp
  have hH : MemLp H p.q μ₀ := by
    rw [show H = S.indicator G from rfl, memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet,
      ← Measure.prod_restrict (μ := μx) (ν := volume), Measure.restrict_univ]
    exact hGlp
  have hHh (j : ℕ) : Hh j =ᵐ[μ₀] fun z => movingTimeAverage (ε j) (fun r => H (z.1,r)) z.2 := by
    filter_upwards [movingTimeAverage_hilbertVec_coord_ae μx p hH (ε j)] with z hz
    apply PiLp.ext
    intro i
    change movingTimeAverage (ε j) (fun r => sourceTimeExtension a c (fun y => G y i) (z.1,r)) z.2 =
      (movingTimeAverage (ε j) (fun r => H (z.1,r)) z.2) i
    rw [hz i]
    apply congrArg (fun f => movingTimeAverage (ε j) f z.2)
    funext r
    by_cases hr : r ∈ Ioo a c <;> simp [H, S, sourceTimeExtension, hr]
  have hμμ : μ ≤ μ₀ := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hre : ∀ᵐ z ∂μ, z ∈ S := by
    have hz : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D d e), z ∈ spaceTimeCylinder D d e :=
      ae_restrict_mem (ho.prod isOpen_Ioo).measurableSet
    have hμeq : μ = volume.restrict (spaceTimeCylinder D d e) := Measure.prod_restrict D (Ioo d e)
    exact (hμeq ▸ hz).mono fun z hz => ⟨mem_univ _, had.trans_lt hz.2.1, hz.2.2.trans_le hec⟩
  have hrestrict {Y : Type} [NormedAddCommGroup Y] {b : ℕ → Space n × ℝ → Y}
      {r : ℝ≥0∞} (h : Tendsto (fun j => eLpNorm (b j) r μ₀) atTop (𝓝 0)) :
      Tendsto (fun j => eLpNorm (b j) r μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      (fun j => eLpNorm_mono_measure (p := r) (b j) hμμ)
  have hFt₀ : Tendsto (fun j => eLpNorm (Fh j - F) p.dual.q μ₀) atTop (𝓝 0) := by
    exact Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_vector_average_sub
      μx p.dual (f := F) hF hepos helim
  have hFt : Tendsto (fun j => eLpNorm (Fh j - F) p.dual.q μ) atTop (𝓝 0) :=
    hrestrict hFt₀
  let Hbar (j : ℕ) (z : Space n × ℝ) :=
    movingTimeAverage (ε j) (fun r => H (z.1,r)) z.2
  have hHbar : Tendsto (fun j => eLpNorm (Hbar j - H) p.q μ) atTop (𝓝 0) :=
    hrestrict (b := fun j => Hbar j - H)
      (Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_vector_average_sub
        μx p hH hepos helim)
  have hHt : Tendsto (fun j => eLpNorm (Hh j - H) p.q μ) atTop (𝓝 0) := by
    refine hHbar.congr fun j => eLpNorm_congr_ae ?_
    have heq : Hh j =ᵐ[μ] Hbar j := (hHh j).filter_mono (ae_mono hμμ)
    exact heq.symm.sub (EventuallyEq.rfl (l := ae μ) (f := H))
  have hUt : Tendsto (fun j => eLpNorm (Uh j - U) p.q μ) atTop (𝓝 0) :=
    hrestrict (b := fun j => Uh j - U)
      (Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub
        μx p hU hepos helim)
  have hFm (j : ℕ) : MemLp (Fh j) p.dual.q μ :=
    (memLp_joint_vector_average μx p.dual hF (hepos j)).mono_measure hμμ
  have hUeq : U =ᵐ[μ] u := hre.mono fun z hz => indicator_of_mem hz _
  have hHeq : H =ᵐ[μ] G := hre.mono fun z hz => indicator_of_mem hz _
  have hFeq : F =ᵐ[μ] fun z => A z (G z) := hre.mono fun z hz => indicator_of_mem hz _
  refine ⟨fun j => (hFm j).ae_eq (Eventually.of_forall (hfEq j)), ?_, ?_, ?_⟩
  · exact hUt.congr fun j => eLpNorm_congr_ae (EventuallyEq.rfl.sub hUeq)
  · exact hHt.congr fun j => eLpNorm_congr_ae (EventuallyEq.rfl.sub hHeq)
  · refine hFt.congr fun j => eLpNorm_congr_ae ?_
    have heq : Fh j =ᵐ[μ] _ := Eventually.of_forall (hfEq j)
    exact heq.sub hFeq

/-- The unaveraged square energy inequality of `lem:persistence` holds
for both endpoints in one full-measure set on each buffered energy slab. -/
private theorem exists_good_weightedEnergy {p : Exponent} {D : Set (Space n)}
    (hn : 2 ≤ n) (hp : 2 < p.val) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {M : ℝ} (hB : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ u z ∧ u z ≤ M)
    (q : Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ good) ∧
      ∀ a' t, a' ∈ good → t ∈ good → a < a' → a' < t → t < c →
      MemLp (fun x => u (x,a')) 2 (volume.restrict D) ∧
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, (1/2 : ℝ) * q x * (u (x,t))^2) +
        (∫ z, inner ℝ (A z (G z)) (q z.1 • G z + u z • smoothSpatialGradient q z.1)
          ∂cylinderMeasure D a' t) ≤
      ∫ x in D, (1/2 : ℝ) * q x * (u (x,a'))^2 := by
  obtain ⟨hV, hgood⟩ := exists_weightedEnergy_endpoints hp hb hE q hq.continuous.measurable hq0 hq1
  refine ⟨{b | _}, hgood, ?_⟩
  intro a' t ha' ht' ha hat ht
  obtain ⟨ha2, halim⟩ := ha'
  obtain ⟨ht2, htlim⟩ := ht'
  refine ⟨ha2, ht2, ?_⟩
  let μx := volume.restrict D
  let μ := cylinderMeasure D a' t
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hepos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have helim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have helim' : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨helim, Eventually.of_forall hepos⟩
  let Fh (j : ℕ) (z : Space n × ℝ) := movingTimeAverage (ε j)
    (fun r => (Ioo a c).indicator (fun r => A (z.1,r) (G (z.1,r))) r) z.2
  let Hh (j : ℕ) := averagedGradient (ε j) a c G
  let Uh (j : ℕ) := averagedValue (ε j) a c u
  obtain ⟨hFm, hUt, hHt, hFt⟩ := tendsto_forwardAverages_on_cylinder ho ha.le ht.le
    (ν := ν) (Λ := Λ) (A := A) hE.value_memLp hE.gradient_memLp hepos helim
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo ha.le ht.le) le_rfl)
  have hU := hE.value_memLp.mono_measure hsub
  have hG := hE.gradient_memLp.mono_measure hsub
  have havg (j : ℕ) := averaged_hasEnergyOn hb hE (hepos j) a' t
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ μx).comp_fst _
  let dq := smoothSpatialGradient q
  have hdc := continuous_spatialGradient hq
  have hdk := hasCompactSupport_spatialGradient hcq
  have hdtop : MemLp (fun z : Space n × ℝ => dq z.1) ⊤ μ :=
    (hdc.memLp_of_hasCompactSupport hdk : MemLp dq ⊤ μx).comp_fst _
  let B (v : Space n × ℝ → ℝ) (g : Space n × ℝ → HilbertVec n) :=
    fun z : Space n × ℝ => q z.1 • g z + v z • dq z.1
  have hBm {v : Space n × ℝ → ℝ} {g : Space n × ℝ → HilbertVec n}
      (hv : MemLp v p.q μ) (hg : MemLp g p.q μ) : MemLp (B v g) p.q μ :=
    (hqtop.smul hg).add (hv.smul (q := ⊤) (r := p.q) hdtop)
  have hBt : Tendsto (fun j => eLpNorm (B (Uh j) (Hh j) - B u G) p.q μ) atTop (𝓝 0) := by
    obtain ⟨CQ, hCQ⟩ := hq.continuous.norm.bddAbove_range_of_hasCompactSupport hcq.norm
    obtain ⟨CD, hCD⟩ := hdc.norm.bddAbove_range_of_hasCompactSupport hdk.norm
    have h₁ := Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul
      (C := CQ) (f := fun j z => q z.1 • (Hh j z - G z)) hHt
      (Eventually.of_forall fun j => Eventually.of_forall fun z => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hCQ (mem_range_self _)) (norm_nonneg _))
      (Eventually.of_forall fun j => hqtop.aestronglyMeasurable.smul
        (((havg j).gradient_memLp).sub hG).aestronglyMeasurable)
    have h₂ := Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_eLpNorm_of_eventual_norm_le_mul
      (C := CD) (f := fun j z => (Uh j z - u z) • dq z.1) hUt
      (Eventually.of_forall fun j => Eventually.of_forall fun z => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hCD (mem_range_self _)) (norm_nonneg _))
      (Eventually.of_forall fun j => (((havg j).value_memLp).sub hU).aestronglyMeasurable.smul
        hdtop.aestronglyMeasurable)
    apply (Analysis.Internal.tendsto_eLpNorm_add_zero p.q_one_lt.le
      (fun j => hqtop.aestronglyMeasurable.smul (((havg j).gradient_memLp).sub hG).aestronglyMeasurable)
      (fun j => (((havg j).value_memLp).sub hU).aestronglyMeasurable.smul hdtop.aestronglyMeasurable)
      h₁ h₂).congr
    intro j
    apply eLpNorm_congr_ae
    filter_upwards with z
    dsimp [B]
    rw [smul_sub, sub_smul]
    abel
  have hpair := Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p
    ((memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp).mono_measure hsub) (hBm hU hG)
    hFm (fun j => hBm (havg j).value_memLp (havg j).gradient_memLp) hFt hBt
  apply le_of_tendsto_of_tendsto ((htlim.comp helim').add hpair) (halim.comp helim')
  filter_upwards [helim.eventually (gt_mem_nhds (sub_pos.mpr ht))] with j hj
  have h := forward_square_energy hn hp ho hb ha hat (by linarith : t < c - ε j)
    (hepos j) (ν := ν) (Λ := Λ) hu hE hB q hq hcq hsq hq0 hq1 (hV (ε j))
  exact h

/-- The buffered cutoff estimate for `lem:persistence`, with one common
full-measure set for the lower and upper endpoints. -/
theorem exists_interiorEnergyAt (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (D : Set (Space n)) (a c : ℝ) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ) (M : ℝ),
        IsOpen D → Bornology.IsBounded D → a < c →
        IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G →
        Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), 0 ≤ u z ∧ u z ≤ M) →
        (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
        ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ good) ∧
          ∀ a' t, a' ∈ good → t ∈ good → a < a' → a' < t → t < c →
            weightedSliceMoment p D η u t + weightedGradientMoment p D a' t η G ≤
              ENNReal.ofReal C * (weightedSliceMoment p D η u a' + cutoffError p D a' t ⟨η, hη⟩ u) := by
  obtain ⟨C, hC, hAbsorb⟩ := exists_weightedEnergy_absorption p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ D a c u G η M ho hb _ hu hE hB hη hcη hsη hη01
  let q := fun x => η x ^ p.val
  obtain ⟨hq, hcq, hqs, hdq⟩ := cutoff_rpow p.one_lt.le hη hcη
  have hq0 (x : Space n) : 0 ≤ q x := Real.rpow_nonneg (hη01 x).1 _
  have hq1 (x : Space n) : q x ≤ 1 := Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le
  have hB' : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ u z ∧ u z ≤ M := by
    rw [show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
      from Measure.prod_restrict D (Ioo a c)]
    exact hB
  obtain ⟨good, hgood, hest⟩ :=
    exists_good_weightedEnergy hn hp ho hb (ν := ν) (Λ := Λ) hu hE hB' q hq hcq
      (hqs.trans hsη) hq0 hq1
  refine ⟨good, hgood, ?_⟩
  intro a' t ha' ht' ha hat ht
  obtain ⟨ha2, ht2, hab⟩ := hest a' t ha' ht' ha hat ht
  let X (t : ℝ) := ∫ x in D, q x * (u (x,t))^2
  have hX0 (t : ℝ) : 0 ≤ X t := integral_nonneg fun x => mul_nonneg (hq0 x) (sq_nonneg _)
  have heq (b : ℝ) (hb : MemLp (fun x => u (x,b)) 2 (volume.restrict D)) :
      weightedSliceMoment p D η u b = ENNReal.ofReal (X b) := by
    have hi : Integrable (fun x => q x * (u (x,b))^2) (volume.restrict D) := by
      have hi := FunctionSpaces.Internal.LocalEnergy.integrable_weighted_square q hq.continuous.measurable
        hq0 hq1 (hb.toLp _)
      apply hi.congr
      filter_upwards [hb.coeFn_toLp] with x hx
      rw [hx]
    dsimp only [X]
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => mul_nonneg (hq0 x) (sq_nonneg _))]
    apply lintegral_congr
    intro x
    have hsquare : ‖u (x,b)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((u (x,b))^2) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
    rw [hsquare, ENNReal.ofReal_mul (hq0 x), Real.enorm_eq_ofReal (hη01 x).1,
      ← ENNReal.ofReal_rpow_of_nonneg (hη01 x).1 p.pos.le, mul_comm]

  rw [heq a' ha2, heq t ht2]
  have hμ : cylinderMeasure D a' t ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo ha.le ht.le) le_rfl)
  apply hAbsorb A hη hcη hη01 (hE.value_memLp.mono_measure hμ)
    (hE.gradient_memLp.mono_measure hμ) (X t) (X a') (hX0 _) (hX0 _)
  have hHalf (b : ℝ) : (∫ x in D, (1/2 : ℝ) * q x * (u (x,b))^2) = X b / 2 := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    change (1/2 : ℝ) * X b = X b / 2
    ring
  rw [hHalf, hHalf] at hab
  dsimp only [q] at hab
  simp_rw [hdq] at hab
  exact hab

/-- Uniform cutoff energy through the open bottom and horizon of `lem:persistence` for the
coefficient structure of `eq:coefficient-equation` (forthcoming revision of arXiv:2610.26466). -/
theorem exists_zeroBottomEnergyAt (n : ℕ) (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A],
      ∀ (x₀ : Space n) (R r M s T c : ℝ) (u : Space n × ℝ → ℝ)
        (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
        0 < r → r < R → s < c → c ≤ T →
        IsWeakSubsolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T) u G →
        (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ R) s T), 0 ≤ u z ∧ u z ≤ M) →
        HasZeroInitialTrace (quantitativePhysicalBall x₀ r) s T u →
        (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ quantitativePhysicalBall x₀ r →
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
        essSup (weightedSliceMoment p (quantitativePhysicalBall x₀ r) η u) (volume.restrict (Ioo s c)) +
          weightedGradientMoment p (quantitativePhysicalBall x₀ r) s c η G ≤
          ENNReal.ofReal C * cutoffError p (quantitativePhysicalBall x₀ r) s c ⟨η, hη⟩ u := by
  obtain ⟨C, hC, hInterior⟩ := exists_interiorEnergyAt n hn p hp hν hΛ
  exact ⟨2 * C, by positivity, fun A _ => zeroBottomEnergyAt_of_interiorEnergyAt (hInterior A)⟩

end PParabolic.Coefficient.Propagation
