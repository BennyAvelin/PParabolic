/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
public import PParabolic.Coefficient.Wiener.Singular.Definitions
import PParabolic.Capacity.Infrastructure.Necessity.OuterNeighborhood
import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
import PParabolic.Coefficient.Wiener.Statements
import PParabolic.Coefficient.Wiener.Sufficiency.Upper
import PParabolic.Coefficient.Wiener.Singular.Scales

/-! Trial increments, capacity bounds, and compact neighborhoods for the singular intrinsic Wiener test. -/

public section

set_option autoImplicit false

open Set Filter
open scoped BigOperators Topology
open PParabolic.Capacity.Necessity (dyadicTime intrinsicRadius_pos regularizationAlpha
  regularizationGamma)
open PParabolic.Capacity.Internal.Necessity (dyadicTime_pos regularizedWiderRadius
  regularizedIntrinsicQ)

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- The strict domination condition for singular trial increments can be written as
positivity of the difference (`s:d-above-omega`). -/
theorem above_omega_budget (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (ε : ℝ) (hε : 0 < ε)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
    (I : Set ℕ) (hI : I = univ ∨ ∃ m : ℕ, I = Iic m) (d : ℕ → ℝ) :
    ((∀ i ∈ I, d i - intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC
      a ha ⟨N + i, by omega⟩ > 0) ∧ (∑' i, d i) ≤ ε * a ∧ (∀ i ∉ I, d i = 0)) ↔
    ((∀ i ∈ I, intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC
      a ha ⟨N + i, by omega⟩ < d i) ∧ (∑' i, d i) ≤ ε * a ∧ (∀ i ∉ I, d i = 0)) := by
  constructor
  · rintro ⟨hpos, hbudget, hpad⟩
    exact ⟨fun i hi => sub_pos.mp (hpos i hi), hbudget, hpad⟩
  · rintro ⟨habove, hbudget, hpad⟩
    exact ⟨fun i hi => sub_pos.mpr (habove i hi), hbudget, hpad⟩

set_option linter.unusedVariables false in
/-- The regularized increments give admissible trial heights and radii on the
participating indices. -/
theorem regularized_trial_increments (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (K : ℝ) (hK : 0 < K)
    (hKlarge : 2 / (regularizationAlpha p.val * regularizationGamma p.val) ≤ K) :
    ∃ ε > (0 : ℝ), regularizationGamma p.val * K * ε < 1 ∧
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
        (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : ℕ) (hN : 0 < N)
        (I : Set ℕ) (hI : I = univ ∨ ∃ m : ℕ, I = Iic m) (d : ℕ → ℝ)
        (hd : ∀ i, 0 ≤ d i) (hds : Summable d) (hdpos : 0 < ∑' i, d i)
        (habove : ∀ i ∈ I, intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar
          hL hC a ha ⟨N + i, by omega⟩ < d i)
        (hpad : ∀ i ∉ I, d i = 0) (hsum : (∑' i, d i) ≤ ε * a),
        let w := regularizedWiderRadius ((N : ℤ) - 1) p.val K d
        let q := regularizedIntrinsicQ ((N : ℤ) - 1) p.val K d
        ∀ i ∈ I, ∃ hq : 0 < q i, q i < a ∧ 2 * d i ≤ q i ∧
          intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC
            a ha ⟨N + i, by omega⟩ < q i ∧ w i = intrinsicRadius p (N + i) (q i) hq := by
  obtain ⟨ε, hε, hεK⟩ := exists_small_budget hn p hp hp₂ K hK hKlarge
  refine ⟨ε, hε, hεK, ?_⟩
  intro A _ L Cstar hL hC Θ hzero a ha R₀ hR₀ N hN I hI d hd hds hdpos habove hpad hsum
    w q i hi
  obtain ⟨hb, _, htrial, hdom⟩ := regularize_sequence hn p hp hp₂ N K hK d hd hds hdpos
  let j : ℤ := (N : ℤ) - 1 + (i : ℤ)
  have hj : (N : ℤ) - 1 ≤ j := by dsimp [j]; omega
  have hbpos := (hb j hj).1
  have hγ : 0 < regularizationGamma p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hq_eq : q i = regularizationGamma p.val * regularizedTail p N K d j := (htrial i).2.2
  have hq : 0 < q i := hq_eq.symm ▸ mul_pos hγ hbpos
  have hα : 0 < regularizationAlpha p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hα₁ : regularizationAlpha p.val < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr hp₂)))
  have hweight (k : ℕ) :
      regularizationAlpha p.val ^ (j - ((N : ℤ) + (k : ℤ))).natAbs * d k ≤ d k :=
    mul_le_of_le_one_left (hd k) (pow_le_one₀ hα.le hα₁.le)
  have hrow : Summable (fun k : ℕ =>
      regularizationAlpha p.val ^ (j - ((N : ℤ) + (k : ℤ))).natAbs * d k) :=
    hds.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hα.le _) (hd k)) hweight
  have hbudget : regularizedTail p N K d j ≤ K * ∑' k, d k := by
    rw [regularized_tail_formula hn p hp hp₂ N K hK d hd hds hdpos j hj]
    exact mul_le_mul_of_nonneg_left (hrow.tsum_le_tsum hweight hds) hK.le
  have hqa : q i < a := calc
    q i = regularizationGamma p.val * regularizedTail p N K d j := hq_eq
    _ ≤ regularizationGamma p.val * (K * ∑' k, d k) :=
      mul_le_mul_of_nonneg_left hbudget hγ.le
    _ ≤ regularizationGamma p.val * (K * (ε * a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hK.le) hγ.le
    _ = (regularizationGamma p.val * K * ε) * a := by simp only [mul_assoc]
    _ < a := by simpa only [one_mul] using mul_lt_mul_of_pos_right hεK ha
  have hdom_i : 2 * d i ≤ q i := hdom hKlarge i
  have hdi : d i ≤ 2 * d i := by
    simpa only [two_mul] using le_add_of_nonneg_right (a := d i) (hd i)
  refine ⟨hq, hqa, hdom_i, (habove i hi).trans_le (hdi.trans hdom_i), ?_⟩
  have hw_eq : w i = 2 * Capacity.Necessity.intrinsicRadius p.val
      (regularizedTail p N K d j) j := (htrial i).1
  have hw : 0 < w i := hw_eq.symm ▸
    mul_pos (by norm_num) (intrinsicRadius_pos p.val _ j hbpos)
  have htime : intrinsicTime (N + i) = dyadicTime ((N : ℤ) + (i : ℤ)) := by
    rw [← Int.natCast_add]
    simp only [intrinsicTime, dyadicTime, inv_pow, Int.cast_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have htpos : 0 < intrinsicTime (N + i) := htime.symm ▸ dyadicTime_pos _
  have hq_time : q i = (dyadicTime ((N : ℤ) + (i : ℤ)) / (w i) ^ p.val) ^
      (1 / (2 - p.val)) := (htrial i).2.1
  have hqpow : q i ^ (2 - p.val) = intrinsicTime (N + i) / (w i) ^ p.val := by
    rw [hq_time, ← htime, one_div]
    exact Real.rpow_inv_rpow
      (div_nonneg htpos.le (Real.rpow_nonneg hw.le _)) (sub_pos.mpr hp₂).ne'
  have hqneg : q i ^ (p.val - 2) = (intrinsicTime (N + i) / (w i) ^ p.val)⁻¹ := by
    rw [show p.val - 2 = -(2 - p.val) by ring, Real.rpow_neg hq.le, hqpow]
  rw [intrinsicRadius, hqneg, inv_div, div_mul_cancel₀ _ htpos.ne', one_div,
    Real.rpow_rpow_inv hw.le p.pos.ne']

set_option linter.unusedVariables false in
/-- In dimension at least two and the singular Wiener range, the failed strict trial bounds the
structural capacity of the compact inner piece in the same cylinder and at the same height. -/
theorem failed_inner_trial (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (j : {j : ℕ // 0 < j})
    (q rWide : ℝ) (hq : 0 < q) (hqa : q < a) (hrWide : rWide = intrinsicRadius p j.val q hq)
    (hfail : intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha j < q) :
    ∃ (d : CapacityDatum n)
      (hdQ : d.toReferenceCylinder = (CapacityDatum.ofBall
        (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen L hL a ha j q hq hqa.le)).toReferenceCylinder)
      (hdh : d.height = a)
      (hdK : d.compactSet = ((fun j : ℕ => Θ.carrierᶜ ∩
        (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) j.val ∩
        {z : Space n × ℝ | spatialLength z.1 ≤ rWide})),
      parabolicCapacity hn p hp ν Λ ν₁ A d ≤ parabolicCapacity hn p hp ν Λ ν₁ A
        (CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen L hL a ha j q hq hqa.le)) ∧
      parabolicCapacity hn p hp ν Λ ν₁ A
        (CapacityDatum.ofBall (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen L hL a ha j q hq hqa.le)) ≤
        Cstar * q * rWide ^ n ∧
      ((fun j : ℕ => Θ.carrierᶜ ∩
        (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) j.val ∩
        {z : Space n × ℝ | spatialLength z.1 ≤ rWide}) ∪
      ((fun j : ℕ => Θ.carrierᶜ ∩
        (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) j.val ∩
        {z : Space n × ℝ | rWide ≤ spatialLength z.1}) =
      (fun j : ℕ => Θ.carrierᶜ ∩
        (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) j.val := by
  let trial := CapacityDatum.ofBall
    (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen L hL a ha j q hq hqa.le)
  let piece := Internal.finiteComplementPiece Θ.carrier R₀ j
  let inner := piece ∩ {z : Space n × ℝ | spatialLength z.1 ≤ rWide}
  have hpiece := Internal.finiteComplementPiece_eq Θ.carrier Θ.isOpen hzero R₀ hR₀ j
  have hr : 0 < rWide :=
    hrWide.symm ▸ (Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq).2.1
  have hsub : inner ⊆ trial.compactSet := by
    intro z hz
    have hzPiece : z ∈ Internal.finiteComplementPiece Θ.carrier R₀ j := hz.1
    rw [hpiece] at hzPiece
    have hzBall : z.1 ∈ closure (euclideanBall rWide) := by
      rw [Capacity.Internal.Capacity.closure_euclideanBall_source rWide hr]
      exact hz.2
    change z ∈ Θ.carrierᶜ ∩ (closure (euclideanBall (intrinsicRadius p j.val q hq)) ×ˢ
      Icc (-4 * intrinsicTime j.val) (-2 * intrinsicTime j.val))
    rw [← hrWide]
    exact ⟨hzPiece.1, hzBall, hzPiece.2.2⟩
  have hclosed : IsClosed inner := by
    dsimp only [inner, piece]
    rw [hpiece]
    exact (Θ.isOpen.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)).inter
      (isClosed_le (Analysis.continuous_spatialLength.comp continuous_fst) continuous_const)
  let d : CapacityDatum n :=
    { toReferenceCylinder := trial.toReferenceCylinder
      height := trial.height
      compactSet := inner
      height_pos := trial.height_pos
      isCompact := trial.isCompact.of_isClosed_subset hclosed hsub
      subset := hsub.trans trial.subset }
  refine ⟨d, rfl, rfl, ?_, Internal.capacityMonoSet hn p hp ν Λ ν₁ A d trial rfl rfl hsub, ?_, ?_⟩
  · dsimp only [d, inner, piece]
    rw [hpiece]
  · change parabolicCapacity hn p hp ν Λ ν₁ A trial ≤ Cstar * q * rWide ^ n
    by_contra! hstrict
    unfold intrinsicWienerTerm at hfail
    refine (not_le_of_gt hfail) (le_csSup ⟨a, ?_⟩ (Or.inl ⟨hq, hqa.le, ?_⟩))
    · rintro t (⟨_, hta, _⟩ | ht)
      · exact hta
      · rw [Set.mem_singleton_iff.mp ht]
        exact ha.le
    · rw [← hrWide]
      exact hstrict
  · change inner ∪ (piece ∩ {z : Space n × ℝ | rWide ≤ spatialLength z.1}) = piece
    refine subset_antisymm (union_subset inter_subset_left inter_subset_left) ?_
    intro z hz
    rcases le_total (spatialLength z.1) rWide with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩

/-- Enlarge the inner piece within the trial cylinder while retaining the doubled capacity
budget (`s:Oi-cap`). -/
theorem enlarge_inner_trial (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (j : {j : ℕ // 0 < j})
    (q rWide : ℝ) (hq : 0 < q) (hqa : q < a) (hrWide : rWide = intrinsicRadius p j.val q hq)
    (hfail : intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen L Cstar hL hC a ha j < q) :
    ∃ (dPlus : CapacityDatum n), dPlus.toReferenceCylinder = (CapacityDatum.ofBall
      (Internal.intrinsicCapacityData p Θ.carrier Θ.isOpen L hL a ha j q hq hqa.le)).toReferenceCylinder ∧
      dPlus.height = a ∧
      ((fun j : ℕ => Θ.carrierᶜ ∩
        (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) j.val ∩
        {z : Space n × ℝ | spatialLength z.1 ≤ rWide}) ⊆ interior dPlus.compactSet ∧
      dPlus.compactSet ⊆ (euclideanBall (2 * rWide) ×ˢ
        Icc (-9 * intrinsicTime j.val / 2) (-3 * intrinsicTime j.val / 2)) ∧
      (((fun j : ℕ => Θ.carrierᶜ ∩
        (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) j.val ∩
        {z : Space n × ℝ | spatialLength z.1 ≤ rWide}) = ∅ → dPlus.compactSet = ∅) ∧
      parabolicCapacity hn p hp ν Λ ν₁ A dPlus ≤ 2 * Cstar * q * rWide ^ n := by
  obtain ⟨d, hdQ, hdh, hdK, hcap, htrial, _⟩ :=
    failed_inner_trial hn p hp hp₂ ν Λ ν₁ A L Cstar hL hC Θ hzero a ha R₀ hR₀ j
      q rWide hq hqa hrWide hfail
  let s := intrinsicTime j.val
  have hgeom := Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq
  have hs : 0 < s := hgeom.1
  have hr : 0 < rWide := hrWide.symm ▸ hgeom.2.1
  let V : Set (Space n × ℝ) := euclideanBall (2 * rWide) ×ˢ Ioo (-9 * s / 2) (-3 * s / 2)
  let U := V ∩ cylinder d.toReferenceCylinder
  have hU : IsOpen U :=
    ((Analysis.isOpen_euclideanBall _).prod isOpen_Ioo).inter (isOpen_cylinder _)
  have hdU : d.compactSet ⊆ U := by
    intro z hz
    have hfit := hz
    rw [hdK] at hfit
    have hx : spatialLength z.1 ≤ rWide := hfit.2
    have ht : z.2 ∈ Icc (-4 * s) (-2 * s) := hfit.1.2.2
    refine ⟨⟨?_, ?_⟩, d.subset hz⟩
    · change spatialLength z.1 < 2 * rWide
      linarith only [hx, hr]
    · exact ⟨by linarith only [ht.1, hs], by linarith only [ht.2, hs]⟩
  obtain ⟨δ, hδ, hδU⟩ := d.isCompact.exists_cthickening_subset_open hU hdU
  let ε (k : ℕ) : ℝ := δ * (1 / ((k : ℝ) + 1))
  have hεpos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεle (k : ℕ) : ε k ≤ δ := by
    apply mul_le_of_le_one_right hδ.le
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hεanti : Antitone ε := by
    intro k l hkl
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hkl) le_rfl)) hδ.le
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  let K (k : ℕ) := Metric.cthickening (ε k) d.compactSet
  have hKU (k : ℕ) : K k ⊆ U :=
    (Metric.cthickening_mono (hεle k) _).trans hδU
  have hinside (k : ℕ) : d.compactSet ⊆ interior (K k) :=
    (Metric.self_subset_thickening (hεpos k) _).trans (Metric.thickening_subset_interior_cthickening _ _)
  have hinter : d.compactSet = ⋂ k, K k := by
    refine subset_antisymm (subset_iInter fun k => (hinside k).trans interior_subset) ?_
    intro z hz
    rw [← d.isCompact.isClosed.closure_eq, Metric.closure_eq_iInter_cthickening]
    refine mem_iInter.mpr fun t => mem_iInter.mpr fun ht => ?_
    obtain ⟨k, hk⟩ := (hεlim.eventually_lt_const ht).exists
    exact Metric.cthickening_mono hk.le _ (mem_iInter.mp hz k)
  let D (k : ℕ) : CapacityDatum n := { d with
    compactSet := K k
    isCompact := d.isCompact.cthickening
    subset := (hKU k).trans inter_subset_right }
  have hlimit := (Internal.decreasingCompactCapacity hn p hp ν Λ ν₁ A D d
    (fun _ => ⟨rfl, rfl⟩) (fun _ _ hkl => Metric.cthickening_mono (hεanti hkl) _) hinter).2
  have hbudpos : 0 < Cstar * q * rWide ^ n := mul_pos (mul_pos hC hq) (pow_pos hr n)
  have hcaplt : parabolicCapacity hn p hp ν Λ ν₁ A d < 2 * Cstar * q * rWide ^ n := by
    rw [two_mul, add_mul, add_mul]
    exact (hcap.trans htrial).trans_lt (lt_add_of_pos_right _ hbudpos)
  obtain ⟨k, hk⟩ := (hlimit.eventually_lt_const hcaplt).exists
  refine ⟨D k, hdQ, hdh, hdK ▸ hinside k, ?_, ?_, hk.le⟩
  · intro z hz
    have hloc : z ∈ V := (hKU k hz).1
    exact ⟨hloc.1, hloc.2.1.le, hloc.2.2.le⟩
  · intro he
    have hdempty : d.compactSet = ∅ := hdK.trans he
    change Metric.cthickening (ε k) d.compactSet = ∅
    rw [hdempty, Metric.cthickening_empty]

set_option linter.unusedVariables false in
/-- Enlarge the outer piece within the specified spatial separation and time band (`s:Li-location`). -/
theorem enlarge_outer_piece (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (j : {j : ℕ // 0 < j}) (r : ℝ) (hr : 0 < r) :
    ∃ Fplus : Set (Space n × ℝ), IsCompact Fplus ∧
      ((fun j : ℕ => Θ.carrierᶜ ∩
        (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) j.val ∩
        {z : Space n × ℝ | 2 * r ≤ spatialLength z.1}) ⊆ interior Fplus ∧
      Fplus ⊆ ({x : Space n | (3 / 2 : ℝ) * r < spatialLength x} ×ˢ
        Icc (-9 * intrinsicTime j.val / 2) (-3 * intrinsicTime j.val / 2)) ∧
      (((fun j : ℕ => Θ.carrierᶜ ∩
        (closure (euclideanBall R₀) ×ˢ Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))) j.val ∩
        {z : Space n × ℝ | 2 * r ≤ spatialLength z.1}) = ∅ → Fplus = ∅) := by
  let s := intrinsicTime j.val
  have hs : 0 < s := by dsimp [s, intrinsicTime]; positivity
  let F : Set (Space n × ℝ) := Internal.finiteComplementPiece Θ.carrier R₀ j ∩
    {z | 2 * r ≤ spatialLength z.1}
  have hpiece := Internal.finiteComplementPiece_eq Θ.carrier Θ.isOpen hzero R₀ hR₀ j
  have hF : IsCompact F := by
    dsimp only [F]
    rw [hpiece]
    exact ((Analysis.isBounded_euclideanBall (n := n) R₀).isCompact_closure.prod
      isCompact_Icc).of_isClosed_subset
      ((Θ.isOpen.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)).inter
        (isClosed_le continuous_const (Analysis.continuous_spatialLength.comp continuous_fst)))
      (inter_subset_left.trans inter_subset_right)
  obtain ⟨Fplus, hFplus, hinside, hloc, hempty⟩ :=
    Capacity.Internal.Necessity.exists_outer_neighborhood r s hr hs F hF
      (fun _ hz => hz.2) (fun _ hz => hz.1.2.2)
  change ∃ Fplus : Set (Space n × ℝ), IsCompact Fplus ∧ F ⊆ interior Fplus ∧
    Fplus ⊆ ({x : Space n | (3 / 2 : ℝ) * r < spatialLength x} ×ˢ Icc (-9 * s / 2) (-3 * s / 2)) ∧
    (F = ∅ → Fplus = ∅)
  refine ⟨Fplus, hFplus, hinside, ?_, hempty⟩
  intro z hz
  refine ⟨?_, (hloc hz).2⟩
  change (3 / 2 : ℝ) * r < spatialLength z.1
  rw [div_mul_eq_mul_div]
  exact (hloc hz).1

end PParabolic.Coefficient.Internal
