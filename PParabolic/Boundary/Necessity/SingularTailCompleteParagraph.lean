/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.SingularTailBudgetIterationPotential
public import PParabolic.Boundary.Necessity.FiniteMaxPotentialSupremum
public import PParabolic.Boundary.Necessity.SingularTailApplication
import PParabolic.Boundary.Necessity.IntrinsicNecessityComplementDyadicCover
import PParabolic.Boundary.Necessity.IterationGeometryShift
import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak Wiener.Evolution Wiener.Sufficiency Wiener.Capacity Wiener.Evolution.Penalty Wiener.Replacement Wiener.LocalEnergy.Weak.Trace Wiener.LocalEnergy.Singular.Comparison
open scoped Topology ENNReal

private theorem finite_sup_prime_continuous_source {α X : Type*} [TopologicalSpace X]
    [DecidableEq α] (s : Finset α) :
    ∀ (hs : s.Nonempty) (f : α → X → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (s.sup' hs f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hs
      rcases hs with ⟨i, hi⟩
      simp at hi
  | @insert a s ha ih =>
      intro hs f hf
      by_cases hsn : s.Nonempty
      · rw [Finset.sup'_insert hsn]
        exact (hf a (Finset.mem_insert_self ..)).sup
          (ih hsn f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsn
        subst s
        simpa [insert_empty_eq, Finset.sup'_singleton] using hf a (by simp)

private theorem finite_sup_prime_compact_support_source {α X : Type*} [TopologicalSpace X]
    [DecidableEq α] (s : Finset α) :
    ∀ (hs : s.Nonempty) (f : α → X → ℝ),
      (∀ i ∈ s, HasCompactSupport (f i)) → HasCompactSupport (s.sup' hs f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hs
      rcases hs with ⟨i, hi⟩
      simp at hi
  | @insert a s ha ih =>
      intro hs f hf
      by_cases hsn : s.Nonempty
      · rw [Finset.sup'_insert hsn]
        exact (hf a (Finset.mem_insert_self ..)).sup
          (ih hsn f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsn
        subst s
        simpa [insert_empty_eq, Finset.sup'_singleton] using hf a (by simp)

private theorem finite_sup_prime_support_subset_source {α X : Type*} [TopologicalSpace X]
    [DecidableEq α] (s : Finset α) :
    ∀ (hs : s.Nonempty) (f : α → X → ℝ),
      Function.support (s.sup' hs f) ⊆ ⋃ i : {i // i ∈ s}, tsupport (f i.val) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hs
      rcases hs with ⟨i, hi⟩
      simp at hi
  | @insert a s ha ih =>
      intro hs f
      by_cases hsn : s.Nonempty
      · rw [Finset.sup'_insert hsn]
        intro z hz
        have hsup : Function.support (f a ⊔ s.sup' hsn f) ⊆
            Function.support (f a) ∪ Function.support (s.sup' hsn f) :=
          Function.support_sup (f a) (s.sup' hsn f)
        rcases hsup hz with hfa | hrest
        · exact Set.mem_iUnion.2 ⟨⟨a, Finset.mem_insert_self a s⟩,
            subset_tsupport (f := f a) hfa⟩
        · rcases Set.mem_iUnion.1 (ih hsn f hrest) with ⟨i, hzi⟩
          exact Set.mem_iUnion.2 ⟨⟨i.val, Finset.mem_insert_of_mem i.property⟩, hzi⟩
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsn
        subst s
        simpa [insert_empty_eq, Finset.sup'_singleton] using
          (subset_tsupport (f := f a))

private theorem compactLowerRegularization_mono_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (f g : PParabolic.Space n × ℝ → EReal)
    (hfg : ∀ z, f z ≤ g z) (z : PParabolic.Space n × ℝ) :
    PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U f z ≤ PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U g z := by
  unfold PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization
  apply iSup_le
  intro r
  apply le_iSup_of_le r
  unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
  apply le_iInf
  intro y
  exact (iInf_le (fun q : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r.val => f q.val) y).trans (hfg y.val)

private theorem compactLowerRegularization_congr_on_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (f g : PParabolic.Space n × ℝ → EReal)
    (hfg : ∀ z ∈ U, f z = g z) (z : PParabolic.Space n × ℝ) :
    PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U f z = PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U g z := by
  unfold PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization
  apply iSup_congr
  intro ρ
  unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
  apply iInf_congr
  intro y
  exact hfg y.val (ρ.property.2 (subset_closure y.property))

private theorem bounded_balayage_source_reduction_identity {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (ψ : PParabolic.Space n × ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hψ : ∀ z ∈ U, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∀ z ∈ U, PParabolic.boundedBalayage p U ψ a z =
      PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z := by
  obtain ⟨_, _, hredEq, henv, _⟩ :=
    PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p U hU a ha ψ hψ
  intro z hz
  change PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z = _
  calc
    PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z =
        PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z :=
      compactLowerRegularization_congr_on_source U _ _
        (fun y hy => hredEq y hy) z
    _ = PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) z := henv _ z hz

private theorem superparabolic_congr_on_source {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) :
    PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, he hz ▸ hfinite⟩
  · intro a b s t hab hst hbox h hc hp hb z hz
    rw [← he (hbox (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hbox h hc hp ?_ z hz
    intro y hy
    rw [he (hbox (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hb y hy

private theorem finite_max_bounds_source {n : ℕ}
    (N j : ℕ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (a : ℝ)
    (hψ : ∀ i z, 0 ≤ ψ i z ∧ ψ i z ≤ a) :
    let I := Finset.Icc N (N + j)
    I.Nonempty ∧ ∀ z, 0 ≤ I.sup' (by
      dsimp [I]
      exact ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩)
        (fun i => ψ i z) ∧
      I.sup' (by
        dsimp [I]
        exact ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩)
        (fun i => ψ i z) ≤ a := by
  change (Finset.Icc N (N + j)).Nonempty ∧ ∀ z,
    0 ≤ (Finset.Icc N (N + j)).sup'
      ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
      (fun i => ψ i z) ∧
    (Finset.Icc N (N + j)).sup'
      ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
      (fun i => ψ i z) ≤ a
  have hN : N ∈ Finset.Icc N (N + j) :=
    Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩
  have hI : (Finset.Icc N (N + j)).Nonempty := ⟨N, hN⟩
  refine ⟨hI, ?_⟩
  intro z
  constructor
  · exact (hψ N z).1.trans (Finset.le_sup' (fun i => ψ i z) hN)
  · exact (Finset.sup'_le_iff hI (fun i => ψ i z)).2
      (fun i hi => (hψ i z).2)

private theorem bounded_balayage_bounds_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (ψ : PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
    0 ≤ PParabolic.boundedBalayage p U ψ a z ∧ PParabolic.boundedBalayage p U ψ a z ≤ a := by
  have hredBounds (y : PParabolic.Space n × ℝ) (hy : y ∈ U) :
      0 ≤ PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a y ∧
        PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a y ≤ (a : EReal) := by
    obtain ⟨hconst, _, _, _, _⟩ := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p U hU a ha ψ
      (fun z _ => hψ z)
    constructor
    · unfold PParabolic.Obstacle.Comparison.boundedPointwiseReduction
      apply le_iInf
      intro v
      exact (v.property.1.2 y hy).1
    · unfold PParabolic.Obstacle.Comparison.boundedPointwiseReduction
      exact iInf_le_of_le ⟨(fun _ => (a : EReal)), hconst⟩ le_rfl
  have hnb := (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall z 1).mem_nhds
      (PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z (by norm_num))
  obtain ⟨K, hK, hKclosed, hKU⟩ := exists_mem_nhds_isClosed_subset
    (Filter.inter_mem hnb (hU.mem_nhds hz))
  obtain ⟨r, hr, hrK⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z hK
  have hrU : closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) ⊆ U := by
    exact (closure_minimal hrK hKclosed).trans (fun y hy => (hKU hy).2)
  have hsmall :
      0 ≤ PParabolic.Analysis.Internal.Comparison.ballInfimum (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z r := by
    unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
    apply le_iInf
    intro y
    exact hredBounds y.val (hrU (subset_closure y.property)) |>.1
  have hlarge (ρ : {ρ : ℝ // 0 < ρ ∧ closure (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ) ⊆ U}) :
      PParabolic.Analysis.Internal.Comparison.ballInfimum (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a) z ρ.val ≤ (a : EReal) := by
    unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
    exact iInf_le_of_le ⟨z, PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z ρ.property.1⟩
      (hredBounds z hz).2
  constructor
  · unfold PParabolic.boundedBalayage PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization
    exact le_iSup_of_le ⟨r, hr, hrU⟩ hsmall
  · unfold PParabolic.boundedBalayage PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization
    exact iSup_le hlarge

private theorem bounded_balayage_obstacle_mono_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ψ φ : PParabolic.Space n × ℝ → ℝ) (a : ℝ)
    (hψφ : ∀ z, ψ z ≤ φ z) :
    ∀ z, PParabolic.boundedBalayage p U ψ a z ≤ PParabolic.boundedBalayage p U φ a z := by
  intro z
  have hsubset (v : PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p U φ a) :
      v.val ∈ PParabolic.Obstacle.Internal.Comparison.boundedPointwiseMajorants p U ψ a := by
    refine ⟨?_, v.property.2⟩
    refine ⟨v.property.1.1, ?_⟩
    intro y hy
    exact ⟨(v.property.1.2 y hy).1,
      (EReal.coe_le_coe_iff.mpr (hψφ y)).trans (v.property.1.2 y hy).2⟩
  have hred (y : PParabolic.Space n × ℝ) : PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U ψ a y ≤
      PParabolic.Obstacle.Comparison.boundedPointwiseReduction p U φ a y := by
    unfold PParabolic.Obstacle.Comparison.boundedPointwiseReduction
    apply le_iInf
    intro v
    exact iInf_le_of_le ⟨v.val, hsubset v⟩ le_rfl
  exact compactLowerRegularization_mono_source U _ _ hred z

/-- Assuming `hψ` bounds each obstacle by `a`, the bounded balayages of their
finite maxima form an increasing sequence. Its supremum is superparabolic,
lies in `[0,a]`, and equals the supremum indexed by all `m ≥ N`; each finite
balayage equals the lower regularization of its pointwise reduction. -/
private theorem generic_bounded_reduction_step2_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ i z, 0 ≤ ψ i z ∧ ψ i z ≤ a) :
    let ψmax : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (Finset.Icc N (N + j)).sup'
        ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
        (fun i => ψ i z)
    let U_m : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
      (PParabolic.boundedBalayage p U (ψmax j) a z).toReal
    let Ulim : PParabolic.Space n × ℝ → EReal := fun z =>
      ⨆ j : ℕ, (U_m j z : EReal)
    let U_source_m : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ := fun m z =>
      (PParabolic.boundedBalayage p U
        ((Finset.Icc N m.1).sup'
          ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, m.2⟩⟩ (fun i => ψ i)) a z).toReal
    let U_source : PParabolic.Space n × ℝ → EReal := fun z =>
      ⨆ m : {m : ℕ // N ≤ m}, (U_source_m m z : EReal)
    PParabolic.IsSuperparabolic p U Ulim ∧
      (∀ z ∈ U, (0 : EReal) ≤ Ulim z ∧ Ulim z ≤ (a : EReal)) ∧
      (∀ z, Ulim z = U_source z) ∧
      (∀ (j : ℕ) (z : PParabolic.Space n × ℝ), z ∈ U → U_m j z ≤ U_m (j + 1) z) ∧
      (∀ (j : ℕ) (z : PParabolic.Space n × ℝ), z ∈ U → 0 ≤ U_m j z ∧ U_m j z ≤ a) ∧
      (∀ (j : ℕ) (z : PParabolic.Space n × ℝ), z ∈ U →
        (U_m j z : EReal) = PParabolic.boundedBalayage p U (ψmax j) a z) ∧
      (∀ (j : ℕ) (z : PParabolic.Space n × ℝ), z ∈ U →
        PParabolic.boundedBalayage p U (ψmax j) a z =
          PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U (ψmax j)) z) := by
  classical
  let ψmax : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    (Finset.Icc N (N + j)).sup'
      ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
      (fun i => ψ i z)
  let U_m : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    (PParabolic.boundedBalayage p U (ψmax j) a z).toReal
  let Ulim : PParabolic.Space n × ℝ → EReal := fun z =>
    ⨆ j : ℕ, (U_m j z : EReal)
  let U_source_m : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ := fun m z =>
    (PParabolic.boundedBalayage p U
      ((Finset.Icc N m.1).sup'
        ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, m.2⟩⟩ (fun i => ψ i)) a z).toReal
  let U_source : PParabolic.Space n × ℝ → EReal := fun z =>
    ⨆ m : {m : ℕ // N ≤ m}, (U_source_m m z : EReal)
  change PParabolic.IsSuperparabolic p U Ulim ∧
      (∀ z ∈ U, (0 : EReal) ≤ Ulim z ∧ Ulim z ≤ (a : EReal)) ∧
      (∀ z, Ulim z = U_source z) ∧
      (∀ (j : ℕ) (z : PParabolic.Space n × ℝ), z ∈ U → U_m j z ≤ U_m (j + 1) z) ∧
      (∀ (j : ℕ) (z : PParabolic.Space n × ℝ), z ∈ U → 0 ≤ U_m j z ∧ U_m j z ≤ a) ∧
      (∀ (j : ℕ) (z : PParabolic.Space n × ℝ), z ∈ U →
        (U_m j z : EReal) = PParabolic.boundedBalayage p U (ψmax j) a z) ∧
      (∀ (j : ℕ) (z : PParabolic.Space n × ℝ), z ∈ U →
        PParabolic.boundedBalayage p U (ψmax j) a z =
          PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U (ψmax j)) z)
  have hψmax (j : ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ ψmax j z ∧ ψmax j z ≤ a := by
    exact (finite_max_bounds_source N j ψ a hψ).2 z
  have hψmono (j : ℕ) (z : PParabolic.Space n × ℝ) : ψmax j z ≤ ψmax (j + 1) z := by
    dsimp [ψmax]
    apply (Finset.sup'_le_iff
      (⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩)
      (fun i => ψ i z)).2
    intro i hi
    apply Finset.le_sup' (fun k => ψ k z)
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      ((Finset.mem_Icc.mp hi).2).trans (Nat.le_add_right (N + j) 1)⟩
  have hsuperBal (j : ℕ) : PParabolic.IsSuperparabolic p U (PParabolic.boundedBalayage p U (ψmax j) a) :=
    (PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source hn p hp U hU a ha (ψmax j)
      (fun z _ => hψmax j z)).1
  have hboundsBal (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      0 ≤ PParabolic.boundedBalayage p U (ψmax j) a z ∧
        PParabolic.boundedBalayage p U (ψmax j) a z ≤ (a : EReal) :=
    bounded_balayage_bounds_source p U hU (ψmax j) a ha (hψmax j) z hz
  have hsourceId (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (U_m j z : EReal) = PParabolic.boundedBalayage p U (ψmax j) a z := by
    dsimp [U_m]
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top a) (hboundsBal j z hz).2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hboundsBal j z hz).1))
  have hsuper : ∀ j, PParabolic.IsSuperparabolic p U (fun z => (U_m j z : EReal)) := by
    intro j
    apply superparabolic_congr_on_source (hsuperBal j)
    intro z hz
    exact (hsourceId j z hz).symm
  have hmono : ∀ j z, z ∈ U → (U_m j z : EReal) ≤ (U_m (j + 1) z : EReal) := by
    intro j z hz
    rw [hsourceId j z hz, hsourceId (j + 1) z hz]
    exact bounded_balayage_obstacle_mono_source p U (ψmax j) (ψmax (j + 1)) a
      (hψmono j) z
  have hbound : ∀ j z, z ∈ U →
      (0 : EReal) ≤ (U_m j z : EReal) ∧ (U_m j z : EReal) ≤ (a : EReal) := by
    intro j z hz
    rw [hsourceId j z hz]
    exact hboundsBal j z hz
  have hsum := PParabolic.Boundary.Internal.Necessity.bounded_pointwise_increasing_supremum_source hn p hp U hU
    (fun j z => (U_m j z : EReal)) a ha hsuper hmono hbound
  have hsourceSeqEq (m : {m : ℕ // N ≤ m}) (z : PParabolic.Space n × ℝ) :
      U_source_m m z = U_m (m.1 - N) z := by
    have hindex : N + (m.1 - N) = m.1 := Nat.add_sub_of_le m.2
    have hI : (Finset.Icc N m.1).Nonempty :=
      ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, m.2⟩⟩
    have hobst : (Finset.Icc N m.1).sup' hI (fun i => ψ i) = ψmax (m.1 - N) := by
      calc
        (Finset.Icc N m.1).sup' hI (fun i => ψ i) =
            fun y => (Finset.Icc N m.1).sup' hI (fun i => ψ i y) := by
              funext y
              exact Finset.sup'_apply hI (fun i => ψ i) y
        _ = ψmax (m.1 - N) := by
          funext y
          simp [ψmax, hindex]
    dsimp [U_source_m, U_m]
    rw [hobst]
  have hsourceSup (z : PParabolic.Space n × ℝ) : Ulim z = U_source z := by
    change (⨆ j : ℕ, (U_m j z : EReal)) =
      ⨆ m : {m : ℕ // N ≤ m}, (U_source_m m z : EReal)
    apply le_antisymm
    · apply iSup_le
      intro j
      let m : {m : ℕ // N ≤ m} := ⟨N + j, Nat.le_add_right N j⟩
      have hidx : U_source_m m z = U_m j z := by
        have hI : (Finset.Icc N (N + j)).Nonempty :=
          ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
        have hobst : (Finset.Icc N (N + j)).sup' hI (fun i => ψ i) = ψmax j := by
          calc
            (Finset.Icc N (N + j)).sup' hI (fun i => ψ i) =
                fun y => (Finset.Icc N (N + j)).sup' hI (fun i => ψ i y) := by
                  funext y
                  exact Finset.sup'_apply hI (fun i => ψ i) y
            _ = ψmax j := by
              funext y
              rfl
        dsimp [m, U_source_m, U_m]
        rw [hobst]
      calc
        (U_m j z : EReal) = (U_source_m m z : EReal) :=
          congrArg (fun x : ℝ => (x : EReal)) hidx.symm
        _ ≤ ⨆ m : {m : ℕ // N ≤ m}, (U_source_m m z : EReal) :=
          le_iSup_of_le m le_rfl
    · apply iSup_le
      intro m
      calc
        (U_source_m m z : EReal) = (U_m (m.1 - N) z : EReal) :=
          congrArg (fun x : ℝ => (x : EReal)) (hsourceSeqEq m z)
        _ ≤ ⨆ j : ℕ, (U_m j z : EReal) := le_iSup_of_le (m.1 - N) le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ulim] using hsum.1
  · intro z hz
    have hlow : (0 : EReal) ≤ ⨆ j : ℕ, (U_m j z : EReal) :=
      le_iSup_of_le 0 (hbound 0 z hz).1
    have hupp : (⨆ j : ℕ, (U_m j z : EReal)) ≤ (a : EReal) :=
      iSup_le fun j => (hbound j z hz).2
    exact ⟨by simpa [Ulim] using hlow, by simpa [Ulim] using hupp⟩
  · exact hsourceSup
  · intro j z hz
    exact EReal.coe_le_coe_iff.mp (hmono j z hz)
  · intro j z hz
    exact ⟨EReal.coe_le_coe_iff.mp (hbound j z hz).1,
      EReal.coe_le_coe_iff.mp (hbound j z hz).2⟩
  · intro j z hz
    exact hsourceId j z hz
  · intro j z hz
    exact bounded_balayage_source_reduction_identity p U hU (ψmax j) a ha
      (fun y _ => hψmax j y) z hz



private theorem pen1g_real_coe_sup_range {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hb : BddAbove (range f)) :
    ((sSup (range f) : ℝ) : EReal) = ⨆ i, (f i : EReal) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : sSup (range f) ≤ c := by
      apply csSup_le (range_nonempty f)
      rintro y ⟨i,rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_iSup (fun i => (f i : EReal)) i).trans hc.le)
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc')
  · exact iSup_le fun i => EReal.coe_le_coe_iff.mpr (le_csSup hb ⟨i,rfl⟩)

private theorem singular_tail_source_budget_iteration_with_slices {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (hbc : b < c),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ∧
      (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
      let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let β : ℤ → ℝ := fun j => bseq (j-base).toNat
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
      let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
      let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
      let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
      let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
      let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 (Classical.choose hstep) β r
      let Cnorm : ℝ := C0 / (((2:ℝ)^(-3/(2*p.val)))^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
      Summable bseq ∧ (∀ k, 0 < bseq k ∧
        PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
        bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
        (∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ y ∈ V, ψ i y = a) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base+k-1)) (PParabolic.Boundary.Necessity.iterationTime (base+k)) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1)))) ×ˢ
        {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      Monotone levels ∧ (∀ j, 0 ≤ levels j) ∧
      (∀ (k : ℕ), levels ⟨base+k,by omega⟩ < ε*a/2 ∧ Cnorm*bseq k < ε*a/2) ∧
      ∀ m : ℕ, let I := Finset.Icc 0 m
        let hI : I.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
        let ψmax := I.sup' hI ψ
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c) (u g : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ q, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hbc
            0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) ψmax) (P q)) ∧
          (∀ q, ContinuousOn (u q) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ q y, y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u q y ∧ u q y ≤ a) ∧
          (∀ q, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
            (fun x => u q (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P q).interior t) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c →
            TendstoUniformlyOn (fun q y => u q y)
              (fun y => (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a y).toReal)
              atTop K) ∧
          (∀ q k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y = ((q+1:ℕ):ℝ)*max (ψmax y-u q y) 0) ∧
          (∀ q (hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c),
            P q ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0) ∧
          (∀ q k, (∫ y in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))^n) ∧
          (∀ (q k : ℕ), let j : ℤ := base+k
            (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*bseq k*(r j)^n) ∧
          ∀ (k : ℕ), let j : ℤ := base+k
            let M : ℝ := ∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a
                (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal-levels ⟨j,by omega⟩) 0
            M ≤ C0*bseq k*(r j)^n ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal ≤ Cnorm*bseq k ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal < ε*a/2 := by
  classical
  let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
  let L := Classical.choose hrec
  let Cstar := Classical.choose (Classical.choose_spec hrec)
  obtain ⟨C0,hC0,hbudget⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_fixed_budget_full_reference_source hn p hpc hp2
  refine ⟨C0,hC0,?_⟩
  intro T _hscale hthreshold a R0 ha hR0 hω ε hε
  let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
  let Cθ := Classical.choose hstep
  have hCθ : 0 < Cθ := (Classical.choose_spec hstep).1
  let Clev : ℝ := Cθ*(C0^(p.val/(p.val+(n:ℝ)*(p.val-2))) + (2:ℝ)^(1/(2-p.val)))
  let Cnorm : ℝ := C0 / (((2:ℝ)^(-3/(2*p.val)))^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
  have hlev : 0 ≤ Clev := by dsimp [Clev]; positivity
  have hnorm : 0 ≤ Cnorm := by dsimp [Cnorm]; positivity
  let C : ℝ := max Clev Cnorm
  obtain ⟨N,R,b,c,ψ,hN,hR0R,hb,hbc,hc,hΘ,hsum,hseq,hsmall,hψ,hwin,hslice,hpaths⟩ :=
    hbudget T hthreshold a R0 ha hR0 hω ε C hε (le_trans hlev (le_max_left _ _))
  let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
  let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
  let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let base : ℤ := (N:ℤ)-1
  let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
  let β : ℤ → ℝ := fun j => bseq (j-base).toNat
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
  let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Cθ β r
  have hbp : ∀ k, 0 < bseq k := fun k => (hseq k).1
  have hβ := PParabolic.Boundary.Internal.Necessity.singular_tail_integer_reindex N bseq (PParabolic.Capacity.Necessity.regularizationAlpha p.val) hseq hsum
  have hbβ : ∀ j, base ≤ j → 0 < β j := hβ.1
  have hsβ : Summable (fun j : {j : ℤ // base ≤ j} => β j.val) := hβ.2.2.1
  have hsumEq : (∑' j : {j : ℤ // base ≤ j}, β j.val) = ∑' k, bseq k := hβ.2.2.2
  have hsum0 : 0 ≤ ∑' k, bseq k := tsum_nonneg (fun k => (hbp k).le)
  have hsmallL : Clev * (∑' k, bseq k) < ε*a/2 :=
    (mul_le_mul_of_nonneg_right (le_max_left Clev Cnorm) hsum0).trans_lt hsmall
  have hsmallN : Cnorm * (∑' k, bseq k) < ε*a/2 :=
    (mul_le_mul_of_nonneg_right (le_max_right Clev Cnorm) hsum0).trans_lt hsmall
  obtain ⟨_Cθ,hCθeq,_hCθpos,_hz,_hm,_hnonneg,_hlevel,hstrict⟩ :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_common_levels n N p C0 hn hpc hp2 hC0 β hbβ hsβ
  rw [hCθeq] at hstrict _hm _hnonneg
  have hmono : Monotone levels := _hm
  have hnonneg : ∀ j, 0 ≤ levels j := _hnonneg
  have hlevels : ∀ (k : ℕ), levels ⟨base+k,by omega⟩ < ε*a/2 ∧ Cnorm*bseq k < ε*a/2 := by
    intro k
    constructor
    · have hsmallL' : Clev * (∑' j : {j : ℤ // base ≤ j}, β j.val) < ε*a/2 := by
        rw [hsumEq]
        exact hsmallL
      have hh := hstrict ε a (by simpa only [Clev,Cθ] using hsmallL') (base+k) (by omega)
      simpa only [hCθeq] using hh
    · have hh := hsum.le_tsum k (fun j _ => (hbp j).le)
      exact (mul_le_mul_of_nonneg_left hh hnorm).trans_lt hsmallN
  have hcompact : IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) :=
    T.isBounded.isCompact_closure.inter_right (isClosed_le continuous_snd continuous_const)
  have hΘsub : (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz
    exact hΘ z hz.1 hz.2
  refine ⟨N,R,b,c,ψ,hbc,hN,hR0R,hb,hbc,hc,hcompact,hΘsub,hsum,hseq,hψ,hwin,hslice,hmono,hnonneg,hlevels,?_⟩
  intro m
  let I : Finset ℕ := Finset.Icc 0 m
  have hI : I.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
  have hIr : I = Finset.range (m+1) := by ext i; simp [I]
  obtain ⟨paths,u,g,hsol,_huniq,hu,hubounds,hrep,hzero,hsource,hraw⟩ := hpaths m
  have hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) := hb.le
  have h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c := by
    have hmargin := PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_time_margin N 0
    have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities base
    have hidx : base-1 = (N:ℤ)-2 := by dsimp [base]; omega
    rw [hidx] at hid
    linarith [hmargin.2,PParabolic.Capacity.Internal.Necessity.dyadicTime_pos base]
  let P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c := fun q => paths q c hbc
  have hsol' : ∀ q, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hbc 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) (I.sup' hI ψ)) (P q) := by
    intro q
    simpa only [hIr] using hsol q c hbc
  have hz : ∀ q, P q ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0 := fun q => hzero q c hbc hb0 h0c
  have hsource' : ∀ q k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
      g q y = ((q+1:ℕ):ℝ)*max ((I.sup' hI ψ) y-u q y) 0 := by
    simpa only [hIr] using hsource
  have hψfamily : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
      ∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a := fun i => ⟨(hψ i).1,(hψ i).2.1,(hψ i).2.2.1,(hψ i).2.2.2.1⟩
  have hp := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding
  have hR : 0 < R := hR0.trans hR0R
  have hconv := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_path_local_uniform_convergence hn p hpc hp2 R b c a hR hbc ha
    0 m (Nat.zero_le m) ψ (fun i _ => hψfamily i) hp P u hsol'
    (fun q => (hu q).mono (fun _ hy => ⟨hy.1,hy.2.1⟩)) (fun q => hrep q c hbc)
  have hpot := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_potential_iteration hn p hpc hp2 hp N R b c a C0 hR hbc ha hb0 h0c
    bseq hseq hsum hwin hslice m ψ hψfamily P u g hsol' hu hubounds (fun q => hrep q c hbc) hz hsource' hraw
  have hψmaxCont : Continuous (I.sup' hI ψ) := by
    refine Finset.sup'_induction hI ψ (p := fun f : PParabolic.Space n × ℝ → ℝ => Continuous f) ?_ ?_
    · intro f hf g hg; exact hf.max hg
    · intro i _; exact (hψfamily i).1.continuous
  have hψmaxBound : ∀ y, 0 ≤ (I.sup' hI ψ) y ∧ (I.sup' hI ψ) y ≤ a := by
    refine Finset.sup'_induction hI ψ (p := fun f : PParabolic.Space n × ℝ → ℝ => ∀ y, 0 ≤ f y ∧ f y ≤ a) ?_ ?_
    · intro f hf g hg y
      exact ⟨le_max_of_le_left (hf y).1,max_le (hf y).2 (hg y).2⟩
    · intro i _; exact (hψfamily i).2.2.2
  have hpen : ∀ (q k : ℕ), let j : ℤ := base+k
      (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
        max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*bseq k*(r j)^n := by
    intro q k
    let j : ℤ := base+k
    have hj : base ≤ j := by dsimp [j]; omega
    have hk : β j = bseq k := by dsimp [β,j]; congr 1; omega
    have hit := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_penalty_iteration hn p hpc hp2 hp N R b c a C0 hbc hb0 h0c
      bseq hseq hsum hwin (I.sup' hI ψ) hψmaxCont hψmaxBound q (u q) (g q) (P q)
      (hsol' q) (hu q) (hubounds q) (hrep q c hbc) (hz q) (hsource' q) (hraw q)
    have hh := hit j hj
    change (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
      max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*β j*(r j)^(n:ℝ) at hh
    simpa only [hk,Real.rpow_natCast] using hh
  refine ⟨P,u,g,hsol',hu,hubounds,(fun q => hrep q c hbc),hconv,hsource',?_,hraw,hpen,?_⟩
  · intro q hb0' h0c'
    exact hzero q c hbc hb0' h0c'
  · intro k
    let j : ℤ := base+k
    have hk : β j = bseq k := by dsimp [β,j]; congr 1; omega
    have hkn : β (j+1) = bseq (k+1) := by dsimp [β,j]; congr 1; omega
    let M : ℝ := ∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
      max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) (I.sup' hI ψ) a
        (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal-levels ⟨j,by omega⟩) 0
    have hM : M ≤ C0*bseq k*(r j)^n := hpot k
    have hMnorm : M ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))^n := by
      simpa only [r,hk,j] using hM
    have hrequiv : r (j+1) = PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+((k+1:ℕ):ℤ)) := by
      simp only [r,hkn]
      congr 1
      dsimp [j]
      omega
    refine ⟨hM,?_,?_⟩
    · have hnrm := PParabolic.Boundary.Internal.Necessity.singular_tail_normalized_excess_bound (n := n) base p.val C0 p.pos hp2 hC0 bseq hbp (fun k => (hseq k).2)
      have hh := hnrm.2 k M hMnorm
      simpa only [← hrequiv,Cnorm] using hh
    · have hnrm := PParabolic.Boundary.Internal.Necessity.singular_tail_normalized_excess_strict (n := n) base p.val C0 p.pos hp2 hC0 bseq hbp (fun k => (hseq k).2) hsum ε a (by simpa only [Cnorm] using hsmallN)
      have hh := hnrm k M hMnorm
      simpa only [← hrequiv,Cnorm] using hh


/-- Every selected finite potential has a measurable spatial section on an interior slice. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.finite_max_potential_slice_measurable {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (R b c a r t : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {z | z.2 < 0} ∧
      ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a)
    (hslice : closure (PParabolic.euclideanBall (n := n) r) ×ˢ {t} ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) :
    ∀ m : ℕ, AEStronglyMeasurable (fun x =>
      (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
        (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
          (fun i => ψ i z)) a (x,t)).toReal) (volume.restrict (PParabolic.euclideanBall r)) := by
  intro m
  have hid := PParabolic.Boundary.Internal.Necessity.singular_tail_finite_max_ball_source_identity hn p hpc hp2 R b c a hR hbc ha 0 ψ
    (fun i _ => hψ i)
  dsimp only at hid
  obtain ⟨v,hvc,_hvw,_hbound,_hvb,_hvl,_htrace,_hsol,_hoff,_hmin,_hsuper,_hmajor,_hred,_hbal,hidv⟩ := hid ⟨m,Nat.zero_le m⟩
  have hc : ContinuousOn (fun x => v (x,t)) (PParabolic.euclideanBall r) := by
    apply hvc.comp (continuousOn_id.prodMk continuousOn_const)
    intro x hx
    have hz : (x,t) ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := hslice ⟨subset_closure hx, by simp⟩
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have heq : ContinuousOn (fun x =>
      (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
        (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
          (fun i => ψ i z)) a (x,t)).toReal) (PParabolic.euclideanBall r) := by
    apply hc.congr
    intro x hx
    exact hidv (x,t) (hslice ⟨subset_closure hx, by simp⟩)
  exact heq.aestronglyMeasurable (PParabolic.Analysis.isOpen_euclideanBall r).measurableSet


/-- A bounded pointwise limit inherits a uniform integral bound on its excess. -/
private theorem bounded_limit_integral_from_excess {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (f : ℕ → α → ℝ) (u : α → ℝ) (a c M : ℝ)
    (hfmeas : ∀ m, AEStronglyMeasurable (f m) μ)
    (hbound : ∀ m x, 0 ≤ f m x ∧ f m x ≤ a)
    (hconv : ∀ x, Tendsto (fun m => f m x) atTop (𝓝 (u x)))
    (hexc : ∀ m, Integrable (fun x => max (f m x - c) 0) μ)
    (hbudget : ∀ m, (∫ x, max (f m x-c) 0 ∂μ) ≤ M) :
    (∫ x, u x ∂μ) ≤ μ.real univ * c + M := by
  have hdom : Integrable (fun _ : α => a) μ := integrable_const a
  have hnorm (m : ℕ) : ∀ᵐ x ∂μ, ‖f m x‖ ≤ a := by
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbound m x).1]
      exact (hbound m x).2
  have hlim : Tendsto (fun m => ∫ x, f m x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => a) hfmeas hdom hnorm
    exact Filter.Eventually.of_forall hconv
  apply le_of_tendsto hlim
  exact Filter.Eventually.of_forall fun m => by
    have hfi : Integrable (f m) μ := hdom.mono' (hfmeas m) (hnorm m)
    have hc : Integrable (fun _ : α => c) μ := integrable_const c
    have hi := integral_mono_ae hfi (hc.add (hexc m)) (Filter.Eventually.of_forall fun x => by
      change f m x ≤ c + max (f m x-c) 0
      have hx := le_max_left (f m x-c) (0:ℝ)
      linarith)
    change (∫ x, f m x ∂μ) ≤ ∫ x, c + max (f m x-c) 0 ∂μ at hi
    rw [integral_add hc (hexc m)] at hi
    simp only [integral_const, smul_eq_mul] at hi
    linarith [hbudget m]

/-- Normalized form of the bounded-limit excess estimate. -/
private theorem bounded_limit_mean_from_excess {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : 0 < μ.real univ)
    (f : ℕ → α → ℝ) (u : α → ℝ) (a c M : ℝ)
    (hfmeas : ∀ m, AEStronglyMeasurable (f m) μ)
    (hbound : ∀ m x, 0 ≤ f m x ∧ f m x ≤ a)
    (hconv : ∀ x, Tendsto (fun m => f m x) atTop (𝓝 (u x)))
    (hexc : ∀ m, Integrable (fun x => max (f m x - c) 0) μ)
    (hbudget : ∀ m, (∫ x, max (f m x-c) 0 ∂μ) ≤ M) :
    (∫ x, u x ∂μ) / μ.real univ ≤ c + M / μ.real univ := by
  have h := bounded_limit_integral_from_excess μ f u a c M hfmeas hbound hconv hexc hbudget
  calc
    _ ≤ (μ.real univ * c + M) / μ.real univ := div_le_div_of_nonneg_right h hμ.le
    _ = c + M / μ.real univ := by field_simp

/-- A strict upper bound on a mean yields a point below that bound. -/
private theorem exists_point_below_mean_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : Set α) (hS : MeasurableSet S)
    (u : α → ℝ) (hInt : IntegrableOn u S μ) (hμ : 0 < (μ S).toReal)
    (ε : ℝ) (hmean : (∫ x in S, u x ∂μ) / (μ S).toReal < ε) :
    ∃ x ∈ S, u x < ε := by
  by_contra hnot
  have hpoint : ∀ x ∈ S, ε ≤ u x := by
    intro x hx
    by_contra h
    exact hnot ⟨x,hx,lt_of_not_ge h⟩
  have hc : IntegrableOn (fun _ : α => ε) S μ := integrable_const ε
  have hae : ∀ᵐ x ∂μ.restrict S, ε ≤ u x := by
    filter_upwards [ae_restrict_mem hS] with x hx
    exact hpoint x hx
  have hi := integral_mono_ae hc hInt hae
  simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hi
  have hle : ε ≤ (∫ x in S, u x ∂μ) / (μ S).toReal := by
    apply (le_div_iff₀ hμ).2
    simpa only [mul_comm] using hi
  exact (not_lt_of_ge hle) hmean
/-- A bounded measurable slice has an integrable positive excess on a finite measure. -/
private theorem bounded_slice_excess_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (a c : ℝ)
    (hf : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ a) :
    Integrable (fun x => max (f x-c) 0) μ := by
  have hmeas : AEStronglyMeasurable (fun x => max (f x-c) 0) μ :=
    ((hf.aemeasurable.sub aemeasurable_const).max aemeasurable_const).aestronglyMeasurable
  have hdom : Integrable (fun _ : α => a + |c|) μ := integrable_const _
  apply hdom.mono' hmeas
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have hc := neg_abs_le c
  have hc0 := abs_nonneg c
  exact max_le (by linarith [hx.2]) (by linarith [hx.1])

/-- The normalized excess estimate passes to an almost everywhere limit. -/
private theorem ae_bounded_limit_mean_from_excess {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : 0 < μ.real univ)
    (f : ℕ → α → ℝ) (u : α → ℝ) (a c M : ℝ)
    (hfmeas : ∀ m, AEStronglyMeasurable (f m) μ)
    (hbound : ∀ m, ∀ᵐ x ∂μ, 0 ≤ f m x ∧ f m x ≤ a)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun m => f m x) atTop (𝓝 (u x)))
    (hexc : ∀ m, Integrable (fun x => max (f m x - c) 0) μ)
    (hbudget : ∀ m, (∫ x, max (f m x-c) 0 ∂μ) ≤ M) :
    (∫ x, u x ∂μ) / μ.real univ ≤ c + M / μ.real univ := by
  have hdom : Integrable (fun _ : α => a) μ := integrable_const a
  have hnorm (m : ℕ) : ∀ᵐ x ∂μ, ‖f m x‖ ≤ a := by
    filter_upwards [hbound m] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hlim : Tendsto (fun m => ∫ x, f m x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
    exact tendsto_integral_of_dominated_convergence (fun _ => a) hfmeas hdom hnorm hconv
  have hi : (∫ x, u x ∂μ) ≤ μ.real univ * c + M := by
    apply le_of_tendsto hlim
    exact Filter.Eventually.of_forall fun m => by
      have hfi : Integrable (f m) μ := hdom.mono' (hfmeas m) (hnorm m)
      have hc : Integrable (fun _ : α => c) μ := integrable_const c
      have hb := integral_mono_ae hfi (hc.add (hexc m)) (Filter.Eventually.of_forall fun x => by
        change f m x ≤ c + max (f m x-c) 0
        have hx := le_max_left (f m x-c) (0:ℝ)
        linarith)
      change (∫ x, f m x ∂μ) ≤ ∫ x, c + max (f m x-c) 0 ∂μ at hb
      rw [integral_add hc (hexc m)] at hb
      simp only [integral_const, smul_eq_mul] at hb
      linarith [hbudget m]
  calc
    _ ≤ (μ.real univ * c + M) / μ.real univ := div_le_div_of_nonneg_right hi hμ.le
    _ = c + M / μ.real univ := by field_simp


/-- The actual finite-max potentials pass a common slice excess bound to their supremum. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.finite_max_supremum_slice_mean {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (R b c a r t level M : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a) (hr : 0 < r)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {z | z.2 < 0} ∧
      ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a)
    (hslice : closure (PParabolic.euclideanBall (n := n) r) ×ˢ {t} ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) :
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
    let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z =>
      (PParabolic.boundedBalayage p Q (fun y => (Finset.Icc 0 m).sup'
        ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i y)) a z).toReal
    let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ, (U m z : EReal)
    (∀ m, (∫ x in PParabolic.euclideanBall (n := n) r, max (U m (x,t)-level) 0) ≤ M) →
    IntegrableOn (fun x => (Ulim (x,t)).toReal) (PParabolic.euclideanBall (n := n) r) volume ∧
    (∫ x in PParabolic.euclideanBall (n := n) r, (Ulim (x,t)).toReal) /
      (volume (PParabolic.euclideanBall (n := n) r)).toReal ≤ level + M / (volume (PParabolic.euclideanBall (n := n) r)).toReal := by
  classical
  dsimp only
  intro hbudget
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z =>
      (PParabolic.boundedBalayage p Q (fun y => (Finset.Icc 0 m).sup'
        ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i y)) a z).toReal
  let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ, (U m z : EReal)
  let μ := volume.restrict (PParabolic.euclideanBall (n := n) r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).measure_lt_top.ne
  have hμ : 0 < μ.real univ := by
    simpa only [μ,Measure.real,Measure.restrict_apply_univ,PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) hr
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hsup := Wiener.Necessity.generic_bounded_reduction_step2_source hn p (Or.inl ⟨hpc,hp2⟩) Q hQ 0 a ha.le ψ
    (fun i z => (hψ i).2.2.2 z)
  dsimp only at hsup
  have hm (m : ℕ) : AEStronglyMeasurable (fun x => U m (x,t)) μ := by
    exact PParabolic.Boundary.Internal.Necessity.finite_max_potential_slice_measurable hn p hpc hp2 R b c a r t hR hbc ha ψ hψ hslice m
  have hb (m : ℕ) : ∀ᵐ x ∂μ, 0 ≤ U m (x,t) ∧ U m (x,t) ≤ a := by
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall r).measurableSet] with x hx
    have hz : (x,t) ∈ Q := hslice ⟨subset_closure hx, by simp⟩
    simpa only [U,Nat.zero_add] using hsup.2.2.2.2.1 m (x,t) hz
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun m => U m (x,t)) atTop (𝓝 (Ulim (x,t)).toReal) := by
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall r).measurableSet] with x hx
    have hz : (x,t) ∈ Q := hslice ⟨subset_closure hx, by simp⟩
    let v : ℕ → ℝ := fun m => U m (x,t)
    have hmono : Monotone v := monotone_nat_of_le_succ (fun m => by
      simpa only [v,U,Nat.zero_add] using hsup.2.2.2.1 m (x,t) hz)
    have hbdd : BddAbove (Set.range v) := ⟨a, by
      rintro y ⟨m,rfl⟩
      simpa only [v,U,Nat.zero_add] using (hsup.2.2.2.2.1 m (x,t) hz).2⟩
    have hid := Wiener.Necessity.pen1g_real_coe_sup_range v hbdd
    have hreal := congrArg EReal.toReal hid
    have hlim := tendsto_atTop_ciSup hmono hbdd
    simpa only [EReal.toReal_coe,v,Ulim,Nat.zero_add] using (hreal ▸ hlim)
  have hexc (m : ℕ) : Integrable (fun x => max (U m (x,t)-level) 0) μ :=
    Wiener.Necessity.bounded_slice_excess_integrable μ (fun x => U m (x,t)) a level (hm m) (hb m)
  have h := Wiener.Necessity.ae_bounded_limit_mean_from_excess μ hμ (fun m x => U m (x,t))
    (fun x => (Ulim (x,t)).toReal) a level M hm hb hconv hexc hbudget
  have hmeas : AEStronglyMeasurable (fun x => (Ulim (x,t)).toReal) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hm hconv
  have hbounds : ∀ᵐ x ∂μ, ‖(Ulim (x,t)).toReal‖ ≤ a := by
    filter_upwards [hconv, (ae_all_iff.mpr hb)] with x hx hbx
    have hlower : 0 ≤ (Ulim (x,t)).toReal := ge_of_tendsto hx
      (Filter.Eventually.of_forall (fun m => (hbx m).1))
    have hupper : (Ulim (x,t)).toReal ≤ a := le_of_tendsto hx
      (Filter.Eventually.of_forall (fun m => (hbx m).2))
    simpa only [Real.norm_eq_abs,abs_of_nonneg hlower] using hupper
  have hint : Integrable (fun x => (Ulim (x,t)).toReal) μ :=
    (integrable_const a).mono' hmeas hbounds
  refine ⟨?_,?_⟩
  · simpa only [IntegrableOn,μ,U,Ulim,Q] using hint
  · simpa only [μ,Measure.real,Measure.restrict_apply_univ,U,Ulim,Q] using h


private theorem iteration_dyadic_nat_copy (k : ℕ) :
    PParabolic.Capacity.Necessity.dyadicTime (k : ℤ) = (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp [PParabolic.Capacity.Necessity.dyadicTime]
  | succ k ih =>
      have h := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor ((k + 1 : ℕ) : ℤ)
      have hi : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hi, ih] at h
      rw [pow_succ]
      linarith

/-- The shifted iteration times converge to zero from below. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.iteration_time_shift_tendsto (base : ℤ) :
    Tendsto (fun k : ℕ => PParabolic.Boundary.Necessity.iterationTime (base+k)) atTop (𝓝 0) ∧
      ∀ k : ℕ, PParabolic.Boundary.Necessity.iterationTime (base+k) < 0 := by
  have hdyad (k : ℕ) : PParabolic.Capacity.Necessity.dyadicTime (base+k) = PParabolic.Capacity.Necessity.dyadicTime base * PParabolic.Capacity.Necessity.dyadicTime k := by
    unfold PParabolic.Capacity.Necessity.dyadicTime
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    push_cast
    ring
  have hpow : Tendsto (fun k : ℕ => PParabolic.Capacity.Necessity.dyadicTime (k:ℤ)) atTop (𝓝 0) := by
    simpa only [Wiener.Necessity.iteration_dyadic_nat_copy] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1))
  constructor
  · have h := hpow.const_mul (-2 * PParabolic.Capacity.Necessity.dyadicTime base)
    simpa only [PParabolic.Boundary.Necessity.iterationTime,hdyad,mul_assoc,mul_zero] using h
  · intro k
    unfold PParabolic.Boundary.Necessity.iterationTime
    exact mul_neg_of_neg_of_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _)

/-- On late slices, the source's complementary bands cover the local complement. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.late_slice_complement_cover {n : ℕ} (Theta : Set (PParabolic.Space n × ℝ))
    (R0 : ℝ) (N : ℕ) (rad time : ℕ → ℝ) (hR0 : 0 < R0)
    (hrad : Tendsto rad atTop (𝓝 0)) (htime : Tendsto time atTop (𝓝 0))
    (htneg : ∀ k, time k < 0) :
    ∃ K : ℕ, ∀ k ≥ K,
      (∀ x ∈ PParabolic.euclideanBall (n := n) (rad k), PParabolic.spatialLength x < R0/2) ∧
      (-2 * PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < time k ∧ time k < 0) ∧
      ∀ x ∈ PParabolic.euclideanBall (n := n) (rad k), (x,time k) ∉ Theta →
        ∃ j : ℕ, N ≤ j ∧ (x,time k) ∈ Thetaᶜ ∩
          ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ))) := by
  have hlimr : ∀ᶠ k in atTop, rad k < R0/2 :=
    (tendsto_order.1 hrad).2 (R0/2) (by linarith)
  have hlimt : ∀ᶠ k in atTop, -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < time k :=
    (tendsto_order.1 htime).1 (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) (by linarith [PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)])
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hlimr.and hlimt)
  refine ⟨K,fun k hk => ?_⟩
  obtain ⟨hsmall,ht⟩ := hK k hk
  refine ⟨?_,⟨ht,htneg k⟩,?_⟩
  · intro x hx
    exact lt_trans hx hsmall
  · intro x hx hnot
    apply PParabolic.Boundary.Internal.Necessity.necessity_complement_dyadic_tail_cover Theta R0 N (x,time k) hnot
    · change PParabolic.spatialLength x ≤ R0
      change PParabolic.spatialLength x < rad k at hx
      linarith
    · exact ht
    · exact htneg k

/-- A strict mean bound on a ball produces a point below the same bound. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.ball_point_below_mean {n : ℕ} (r ε : ℝ) (hr : 0 < r)
    (u : PParabolic.Space n → ℝ) (hu : IntegrableOn u (PParabolic.euclideanBall r) volume)
    (hmean : (∫ x in PParabolic.euclideanBall r, u x) / (volume (PParabolic.euclideanBall (n := n) r)).toReal < ε) :
    ∃ x ∈ PParabolic.euclideanBall r, u x < ε := by
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) r)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).measure_lt_top.ne
  have hv : 0 < (volume (PParabolic.euclideanBall (n := n) r)).toReal := by
    simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) hr
  by_contra hnot
  have hpoint : ∀ x ∈ PParabolic.euclideanBall r, ε ≤ u x := by
    intro x hx
    by_contra h
    exact hnot ⟨x,hx,lt_of_not_ge h⟩
  have hc : IntegrableOn (fun _ : PParabolic.Space n => ε) (PParabolic.euclideanBall r) volume := integrable_const ε
  have hae : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall r), ε ≤ u x := by
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall r).measurableSet] with x hx
    exact hpoint x hx
  have hi := integral_mono_ae hc hu hae
  simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hi
  have hle : ε ≤ (∫ x in PParabolic.euclideanBall r, u x) / (volume (PParabolic.euclideanBall (n := n) r)).toReal := by
    apply (le_div_iff₀ hv).2
    simpa only [mul_comm] using hi
  exact (not_lt_of_ge hle) hmean

/-- Strict means and height contact select an interior sequence tending to the origin. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.interior_sequence_of_slice_means {n : ℕ}
    (Theta : Set (PParabolic.Space n × ℝ)) (a ε : ℝ) (ha : 0 < a) (hε : ε < 1)
    (rad time : ℕ → ℝ) (u : PParabolic.Space n × ℝ → ℝ) (K : ℕ)
    (hrad : ∀ k, 0 < rad k)
    (hradlim : Tendsto rad atTop (𝓝 0)) (htimelim : Tendsto time atTop (𝓝 0))
    (htneg : ∀ k, time k < 0)
    (hint : ∀ k, IntegrableOn (fun x => u (x,time k)) (PParabolic.euclideanBall (n := n) (rad k)) volume)
    (hmean : ∀ k, (∫ x in PParabolic.euclideanBall (n := n) (rad k), u (x,time k)) /
      (volume (PParabolic.euclideanBall (n := n) (rad k))).toReal < ε*a)
    (hcontact : ∀ k ≥ K, ∀ x ∈ PParabolic.euclideanBall (n := n) (rad k),
      (x,time k) ∉ Theta → u (x,time k) = a) :
    ∃ z : ℕ → PParabolic.Space n × ℝ, (∀ k, z k ∈ Theta ∧ (z k).2 < 0 ∧ u (z k) < ε*a) ∧
      Tendsto z atTop (𝓝 (0,0)) := by
  have hex : ∀ k : ℕ, ∃ x ∈ PParabolic.euclideanBall (n := n) (rad (K+k)),
      u (x,time (K+k)) < ε*a := by
    intro k
    exact PParabolic.Boundary.Internal.Necessity.ball_point_below_mean (rad (K+k)) (ε*a) (hrad (K+k))
      (fun x => u (x,time (K+k))) (hint (K+k)) (hmean (K+k))
  choose x hx hxsmall using hex
  let z : ℕ → PParabolic.Space n × ℝ := fun k => (x k,time (K+k))
  have hz (k : ℕ) : z k ∈ Theta ∧ (z k).2 < 0 ∧ u (z k) < ε*a := by
    refine ⟨?_,htneg (K+k),hxsmall k⟩
    by_contra hnot
    have h := hcontact (K+k) (by omega) (x k) (hx k) hnot
    have hstrict : ε*a < a := by nlinarith
    have hsmall := hxsmall k
    rw [h] at hsmall
    linarith
  have hradlim' : Tendsto (fun k : ℕ => rad (K+k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.add_comm] using hradlim.comp (tendsto_add_atTop_nat K)
  have hhilbert : Tendsto (fun k => PParabolic.HilbertVec.ofVec (x k)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hradlim'
    · intro k
      exact norm_nonneg _
    · intro k
      have hh := hx k
      change PParabolic.spatialLength (x k) < rad (K+k) at hh
      simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hh.le
  have hxt : Tendsto x atTop (𝓝 0) := by
    have h := (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.continuousAt.tendsto.comp hhilbert
    change Tendsto (fun k => (PParabolic.HilbertVec.ofVec (x k)).toVec) atTop (𝓝 0) at h
    simpa only [PParabolic.HilbertVec.toVec_ofVec] using h
  have htt : Tendsto (fun k : ℕ => time (K+k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.add_comm] using htimelim.comp (tendsto_add_atTop_nat K)
  refine ⟨z,hz,?_⟩
  simpa only [z,nhds_prod_eq] using hxt.prodMk htt


/-- Bounded increasing supremum of the actual finite-max tail potentials. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_actual_supremum_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (hbc : b < c),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ∧
      (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
        (∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ y ∈ V, ψ i y = a) ∧
      (let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let β : ℤ → ℝ := fun j => bseq (j-base).toNat
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
      let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
      let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
      let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
      let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
      let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 (Classical.choose hstep) β r
      let Cnorm : ℝ := C0 / (((2:ℝ)^(-3/(2*p.val)))^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
      Summable bseq ∧ (∀ k, 0 < bseq k ∧
        PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
        bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k) ∧
      (∀ k : ℕ, 0 < PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ∧
      Tendsto (fun k : ℕ => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) atTop (𝓝 0) ∧
      Antitone (fun k : ℕ => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
        (∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ y ∈ V, ψ i y = a) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base+k-1)) (PParabolic.Boundary.Necessity.iterationTime (base+k)) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1)))) ×ˢ
        {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ (k m : ℕ), AEStronglyMeasurable (fun x =>
        (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
          (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
            (fun i => ψ i z)) a (x,PParabolic.Boundary.Necessity.iterationTime (base+k))).toReal)
        (volume.restrict (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1)))))) ∧
      (∀ k : ℕ, let j : ℤ := base+k
        let radius := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))
        let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ,
          (((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
            (fun y => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
              (fun i => ψ i y)) a z).toReal : ℝ) : EReal)
        IntegrableOn (fun x => (Ulim (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal) (PParabolic.euclideanBall (n := n) radius) volume ∧
        (∫ x in PParabolic.euclideanBall (n := n) radius, (Ulim (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal) /
          (volume (PParabolic.euclideanBall (n := n) radius)).toReal ≤ levels ⟨j,by omega⟩ + Cnorm*bseq k ∧
        levels ⟨j,by omega⟩ + Cnorm*bseq k < ε*a) ∧
      (∃ K : ℕ, ∀ k ≥ K,
        (∀ x ∈ PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))), PParabolic.spatialLength x < R0/2) ∧
        (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < PParabolic.Boundary.Necessity.iterationTime (base+k) ∧ PParabolic.Boundary.Necessity.iterationTime (base+k) < 0) ∧
        ∀ x ∈ PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))),
          (x,PParabolic.Boundary.Necessity.iterationTime (base+k)) ∉ T.theta →
          ∃ i : ℕ, N ≤ i ∧ (x,PParabolic.Boundary.Necessity.iterationTime (base+k)) ∈ T.thetaᶜ ∩
            ({y : PParabolic.Space n | PParabolic.spatialLength y ≤ R0} ×ˢ
              Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) ∧
      Monotone levels ∧ (∀ j, 0 ≤ levels j) ∧
      (∀ (k : ℕ), levels ⟨base+k,by omega⟩ < ε*a/2 ∧ Cnorm*bseq k < ε*a/2) ∧
      ∀ m : ℕ, let I := Finset.Icc 0 m
        let hI : I.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
        let ψmax := I.sup' hI ψ
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c) (u g : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ q, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hbc
            0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) ψmax) (P q)) ∧
          (∀ q, ContinuousOn (u q) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ q y, y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u q y ∧ u q y ≤ a) ∧
          (∀ q, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
            (fun x => u q (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P q).interior t) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c →
            TendstoUniformlyOn (fun q y => u q y)
              (fun y => (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a y).toReal)
              atTop K) ∧
          (∀ q k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y = ((q+1:ℕ):ℝ)*max (ψmax y-u q y) 0) ∧
          (∀ q (hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c),
            P q ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0) ∧
          (∀ q k, (∫ y in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))^n) ∧
          (∀ (q k : ℕ), let j : ℤ := base+k
            (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*bseq k*(r j)^n) ∧
          ∀ (k : ℕ), let j : ℤ := base+k
            let M : ℝ := ∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a
                (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal-levels ⟨j,by omega⟩) 0
            M ≤ C0*bseq k*(r j)^n ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal ≤ Cnorm*bseq k ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal < ε*a/2) ∧
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
      let ψmax : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z =>
        (Finset.Icc 0 m).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i z)
      let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z => (PParabolic.boundedBalayage p Q (ψmax m) a z).toReal
      let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ, (U m z : EReal)
      PParabolic.IsSuperparabolic p Q Ulim ∧
      (∀ z ∈ Q, (0 : EReal) ≤ Ulim z ∧ Ulim z ≤ (a : EReal)) ∧
      (∀ m z, z ∈ Q → U m z ≤ U (m+1) z) ∧
      (∀ m z, z ∈ Q → 0 ≤ U m z ∧ U m z ≤ a) ∧
      (∀ m z, z ∈ Q → (U m z : EReal) = PParabolic.boundedBalayage p Q (ψmax m) a z) ∧
      (∀ z ∈ Q, Tendsto (fun m => U m z) atTop (𝓝 (Ulim z).toReal)) ∧
      (∀ i, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
          Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
        V ⊆ Q ∧ ∀ m, i ≤ m → ∀ z ∈ Q ∩ V, U m z = a ∧ Ulim z = (a : EReal)) := by
  classical
  dsimp only
  obtain ⟨C0,hC0,hmain⟩ := Wiener.Necessity.singular_tail_source_budget_iteration_with_slices hn p hpc hp2
  refine ⟨C0,hC0,?_⟩
  intro T hscale hthreshold a R0 ha hR0 hω ε hε
  obtain ⟨N,R,b,c,ψ,hbc,hN,hR,hb,_hbc2,hc,_hcpt,_hΘ,hsum,hratio,hψ,hwin,hslice,hmon,hnon,hlevels,hper⟩ :=
    hmain T hscale hthreshold a R0 ha hR0 hω ε hε
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hbounds : ∀ i z, 0 ≤ ψ i z ∧ ψ i z ≤ a := fun i z => (hψ i).2.2.2.1 z
  have hsup := Wiener.Necessity.generic_bounded_reduction_step2_source hn p (Or.inl ⟨hpc,hp2⟩) Q hQ 0 a ha.le ψ hbounds
  dsimp only at hsup
  refine ⟨N,R,b,c,ψ,hbc,hN,hR,hb,hbc,hc,_hcpt,_hΘ,hψ,?_,?_⟩
  · refine ⟨hsum,hratio,?_,?_,?_,hψ,hwin,hslice,?_,?_,?_,hmon,hnon,hlevels,hper⟩
    · intro k
      exact PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val _ _ (hratio k).1
    · have hgeo := PParabolic.Boundary.Internal.Necessity.intrinsic_iteration_geometry_shift ((N:ℤ)-1) p.val p.pos hp2 _
        (fun k => (hratio k).1) (fun k => ⟨(hratio k).2.1,(hratio k).2.2⟩)
      exact hgeo.2.2.2.1
    · have hgeo := PParabolic.Boundary.Internal.Necessity.intrinsic_iteration_geometry_shift ((N:ℤ)-1) p.val p.pos hp2 _
        (fun q => (hratio q).1) (fun q => ⟨(hratio q).2.1,(hratio q).2.2⟩)
      apply antitone_nat_of_succ_le
      intro k
      have hpos := PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val _ (((N:ℤ)-1)+k) (hratio k).1
      have hratio' := (div_le_iff₀ hpos).mp (hgeo.2.1 k).2
      have hθ := hgeo.2.2.1.le
      have hm := mul_le_mul_of_nonneg_right hθ hpos.le
      have hn := hratio'.trans (by simpa only [one_mul] using hm)
      simpa only [Nat.cast_add,Nat.cast_one] using hn
    · intro k m
      apply PParabolic.Boundary.Internal.Necessity.finite_max_potential_slice_measurable hn p hpc hp2 R b c a _ _ (hR0.trans hR) hbc ha ψ
      · intro i
        exact ⟨(hψ i).1,(hψ i).2.1,(hψ i).2.2.1,(hψ i).2.2.2.1⟩
      · exact hslice k
    · intro k
      have hsmall := hlevels k
      refine ⟨?_,?_⟩
      · let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
        let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
        let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
        let base : ℤ := (N:ℤ)-1
        let bseq : ℕ → ℝ := fun q => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d q
        let β : ℤ → ℝ := fun j => bseq (j-base).toNat
        let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
        let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
        have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
        have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
          (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
        let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
        let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 (Classical.choose hstep) β r
        let Cnorm : ℝ := C0 / (((2:ℝ)^(-3/(2*p.val)))^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
        let j : ℤ := base+k
        let rad : ℝ := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))
        let M : ℝ := C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))^n
        have hbpos : ∀ q, 0 < bseq q := fun q => (hratio q).1
        have hrad : 0 < rad := PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (bseq (k+1)) (base+(k+1)) (hbpos (k+1))
        have hβk : β j = bseq k := by dsimp [β,j]; congr 1; omega
        have hβnext : β (j+1) = bseq (k+1) := by dsimp [β,j]; congr 1; omega
        have hrequiv : r (j+1) = rad := by
          dsimp only [r,rad]
          rw [hβnext]
          congr 1
          dsimp [j]
          omega
        have hrj : r j = PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k) := by
          dsimp only [r]
          rw [hβk]
        have hfamily : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
            tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {z | z.2 < 0} ∧
            ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := fun i =>
          ⟨(hψ i).1,(hψ i).2.1,(hψ i).2.2.1,(hψ i).2.2.2.1⟩
        have hmean := PParabolic.Boundary.Internal.Necessity.finite_max_supremum_slice_mean hn p hpc hp2 R b c a rad (PParabolic.Boundary.Necessity.iterationTime j)
          (levels ⟨j,by omega⟩) M (hR0.trans hR) hbc ha hrad ψ hfamily (hslice k)
        have hbudget : ∀ m, (∫ x in PParabolic.euclideanBall (n := n) rad,
          max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
            (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
              (fun i => ψ i z)) a (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal - levels ⟨j,by omega⟩) 0) ≤ M := by
          intro m
          obtain ⟨_P,_u,_g,_h1,_h2,_h3,_h4,_h5,_h6,_h7,_h8,_h9,hfinal⟩ := hper m
          have hh := (hfinal k).1
          have heq : (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ ψ =
              (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
                (fun i => ψ i z)) := by
            funext z
            exact Finset.sup'_apply _ ψ z
          rw [heq] at hh
          change (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
            max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
              (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
                (fun i => ψ i z)) a (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal - levels ⟨j,by omega⟩) 0) ≤
                C0*bseq k*(r j)^n at hh
          simpa only [hrequiv,hrj,M] using hh
        have hnrm := PParabolic.Boundary.Internal.Necessity.singular_tail_normalized_excess_bound (n := n) base p.val C0 p.pos hp2 hC0 bseq hbpos
          (fun q => ⟨(hratio q).2.1,(hratio q).2.2⟩)
        have hn := hnrm.2 k M (by simp only [M]; exact le_rfl)
        have hbound : M / (volume (PParabolic.euclideanBall (n := n) rad)).toReal ≤ Cnorm*bseq k := by
          simpa only [Cnorm,rad,Nat.cast_add,Nat.cast_one] using hn
        exact (hmean hbudget).1
      · constructor
        · let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
          let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
          let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
          let base : ℤ := (N:ℤ)-1
          let bseq : ℕ → ℝ := fun q => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d q
          let β : ℤ → ℝ := fun j => bseq (j-base).toNat
          let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
          let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
          have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
          have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
            (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
          let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
          let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 (Classical.choose hstep) β r
          let Cnorm : ℝ := C0 / (((2:ℝ)^(-3/(2*p.val)))^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
          let j : ℤ := base+k
          let rad : ℝ := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))
          let M : ℝ := C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))^n
          have hbpos : ∀ q, 0 < bseq q := fun q => (hratio q).1
          have hrad : 0 < rad := PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (bseq (k+1)) (base+(k+1)) (hbpos (k+1))
          have hβk : β j = bseq k := by dsimp [β,j]; congr 1; omega
          have hβnext : β (j+1) = bseq (k+1) := by dsimp [β,j]; congr 1; omega
          have hrequiv : r (j+1) = rad := by
            dsimp only [r,rad]
            rw [hβnext]
            congr 1
            dsimp [j]
            omega
          have hrj : r j = PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k) := by
            dsimp only [r]
            rw [hβk]
          have hfamily : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
              tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {z | z.2 < 0} ∧
              ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := fun i =>
            ⟨(hψ i).1,(hψ i).2.1,(hψ i).2.2.1,(hψ i).2.2.2.1⟩
          have hmean := PParabolic.Boundary.Internal.Necessity.finite_max_supremum_slice_mean hn p hpc hp2 R b c a rad (PParabolic.Boundary.Necessity.iterationTime j)
            (levels ⟨j,by omega⟩) M (hR0.trans hR) hbc ha hrad ψ hfamily (hslice k)
          have hbudget : ∀ m, (∫ x in PParabolic.euclideanBall (n := n) rad,
            max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
              (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
                (fun i => ψ i z)) a (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal - levels ⟨j,by omega⟩) 0) ≤ M := by
            intro m
            obtain ⟨_P,_u,_g,_h1,_h2,_h3,_h4,_h5,_h6,_h7,_h8,_h9,hfinal⟩ := hper m
            have hh := (hfinal k).1
            have heq : (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ ψ =
                (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
                  (fun i => ψ i z)) := by
              funext z
              exact Finset.sup'_apply _ ψ z
            rw [heq] at hh
            change (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
                (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
                  (fun i => ψ i z)) a (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal - levels ⟨j,by omega⟩) 0) ≤
                  C0*bseq k*(r j)^n at hh
            simpa only [hrequiv,hrj,M] using hh
          have hnrm := PParabolic.Boundary.Internal.Necessity.singular_tail_normalized_excess_bound (n := n) base p.val C0 p.pos hp2 hC0 bseq hbpos
            (fun q => ⟨(hratio q).2.1,(hratio q).2.2⟩)
          have hn := hnrm.2 k M (by simp only [M]; exact le_rfl)
          have hbound : M / (volume (PParabolic.euclideanBall (n := n) rad)).toReal ≤ Cnorm*bseq k := by
            simpa only [Cnorm,rad,Nat.cast_add,Nat.cast_one] using hn
          exact (hmean hbudget).2 |>.trans (add_le_add (le_refl _) hbound)
        · linarith [hsmall.1, hsmall.2]
    · have hgeo := PParabolic.Boundary.Internal.Necessity.intrinsic_iteration_geometry_shift ((N:ℤ)-1) p.val p.pos hp2 _
        (fun q => (hratio q).1) (fun q => ⟨(hratio q).2.1,(hratio q).2.2⟩)
      have hlim := hgeo.2.2.2.1.comp (tendsto_add_atTop_nat 1)
      have htime := PParabolic.Boundary.Internal.Necessity.iteration_time_shift_tendsto ((N:ℤ)-1)
      exact PParabolic.Boundary.Internal.Necessity.late_slice_complement_cover T.theta R0 N _ _ hR0 hlim htime.1 htime.2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.zero_add] using hsup.1
    · simpa only [Nat.zero_add] using hsup.2.1
    · simpa only [Nat.zero_add] using hsup.2.2.2.1
    · simpa only [Nat.zero_add] using hsup.2.2.2.2.1
    · simpa only [Nat.zero_add] using hsup.2.2.2.2.2.1
    · intro z hz
      let v : ℕ → ℝ := fun m => (PParabolic.boundedBalayage p Q
        (fun y => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
          (fun i => ψ i y)) a z).toReal
      have hvmono : Monotone v := monotone_nat_of_le_succ (fun m => by
        simpa only [v,Nat.zero_add] using hsup.2.2.2.1 m z hz)
      have hvbdd : BddAbove (Set.range v) := ⟨a, by
        rintro y ⟨m,rfl⟩
        simpa only [v,Nat.zero_add] using (hsup.2.2.2.2.1 m z hz).2⟩
      have hid := Wiener.Necessity.pen1g_real_coe_sup_range v hvbdd
      have hreal := congrArg EReal.toReal hid
      have hlim := tendsto_atTop_ciSup hvmono hvbdd
      simpa only [EReal.toReal_coe, v, Nat.zero_add] using (hreal ▸ hlim)
    · intro i
      obtain ⟨V,hV,hEV,hψV⟩ := (hψ i).2.2.2.2
      refine ⟨V,hV,hEV,?_,?_⟩
      · intro z hz
        have hsupport : z ∈ tsupport (ψ i) := subset_closure (by
          change ψ i z ≠ 0
          rw [hψV z hz]
          exact ne_of_gt ha)
        exact ((hψ i).2.2.1 hsupport).1
      · intro m him z hz
        have hfamily : ∀ j, 0 ≤ j → ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
            tsupport (ψ j) ⊆ Q ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧ ∀ y, 0 ≤ ψ j y ∧ ψ j y ≤ a := by
          intro j _
          exact ⟨(hψ j).1,(hψ j).2.1,(hψ j).2.2.1,(hψ j).2.2.2.1⟩
        have hRpos : 0 < R := hR0.trans hR
        have hid := PParabolic.Boundary.Internal.Necessity.singular_tail_finite_max_ball_source_identity hn p hpc hp2 R b c a hRpos hbc ha 0 ψ hfamily
        dsimp only at hid
        obtain ⟨v,_hvc,_hvw,hvbound,_hvb,_hvl,_htrace,_hsol,_hoff,_hmin,_hsuper,_hmajor,_hred,_hbal,hidv⟩ := hid ⟨m,Nat.zero_le m⟩
        have hi : i ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨Nat.zero_le i,him⟩
        have hmax : ψ i z ≤ (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun j => ψ j z) :=
          Finset.le_sup' (fun j => ψ j z) hi
        have hzcl : z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b c :=
          ⟨subset_closure hz.1.1,hz.1.2.1.le,hz.1.2.2.le⟩
        have hv := hvbound z hzcl
        have hvEq : v z = a := by rw [hψV z hz.2] at hmax; linarith [hv.2.2,hv.2.1]
        have hUm : (PParabolic.boundedBalayage p Q
          (fun y => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun j => ψ j y)) a z).toReal = a := by
          exact (hidv z hz.1).trans hvEq
        refine ⟨hUm, ?_⟩
        apply le_antisymm
        · simpa only [Nat.zero_add] using (hsup.2.1 z hz.1).2
        · apply le_iSup_of_le m
          exact (congrArg (fun x : ℝ => (x : EReal)) hUm).ge
  

/-- On the common reference cylinder `Q` the finite-maximum balayages `U_m` are superparabolic, increasing in `m` and
between `0` and `a`, and their pointwise supremum equals `a` on a neighbourhood in `Q` of every complementary point
with `|x| ≤ R₀` and `-2 s_N < t < 0`. Step 2 of the proof of `prop:necessity` for `p_c < p < 2`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_fixed_tail_supremum_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (N : ℕ) (R0 R b c a : ℝ) (hR0 : 0 < R0) (hR : R0 < R) (hbc : b < c) (ha : 0 < a)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
        {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        Θᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
          Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
        ∀ z ∈ V, ψ i z = a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
    let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z =>
      (PParabolic.boundedBalayage p Q
        (fun y => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i y)) a z).toReal
    let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ, (U m z : EReal)
    (∀ m, PParabolic.IsSuperparabolic p Q (fun z => (U m z : EReal))) ∧
    (∀ m z, z ∈ Q → U m z ≤ U (m+1) z) ∧
    (∀ m z, z ∈ Q → 0 ≤ U m z ∧ U m z ≤ a) ∧
    ∀ x, x ∉ Θ → PParabolic.spatialLength x.1 ≤ R0 →
      -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < x.2 → x.2 < 0 →
      ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ Q ∧
        ∀ y ∈ W, Ulim y = (a : EReal) := by
  classical
  intro Q U Ulim
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hbounds (i : ℕ) (z : PParabolic.Space n × ℝ) : 0 ≤ ψ i z ∧ ψ i z ≤ a :=
    (hψ i).2.2.2.1 z
  have hstep := generic_bounded_reduction_step2_source hn p (Or.inl ⟨hpc, hp2⟩)
    Q hQ 0 a ha.le ψ hbounds
  dsimp only at hstep
  let ψmax (m : ℕ) (z : PParabolic.Space n × ℝ) :=
    (Finset.Icc 0 m).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le m⟩⟩ (fun i => ψ i z)
  have hsuper (m : ℕ) : PParabolic.IsSuperparabolic p Q (fun z => (U m z : EReal)) := by
    have hmaxBounds (z : PParabolic.Space n × ℝ) : 0 ≤ ψmax m z ∧ ψmax m z ≤ a := by
      have hzero : 0 ∈ Finset.Icc (0 : ℕ) m :=
        Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le m⟩
      change 0 ≤ (Finset.Icc 0 m).sup' ⟨0, hzero⟩ (fun i => ψ i z) ∧
        (Finset.Icc 0 m).sup' ⟨0, hzero⟩ (fun i => ψ i z) ≤ a
      exact ⟨(hbounds 0 z).1.trans (Finset.le_sup' (fun i => ψ i z) hzero),
        (Finset.sup'_le_iff ⟨0, hzero⟩ _).2 (fun i _ => (hbounds i z).2)⟩
    have hbal := (PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source
      hn p (Or.inl ⟨hpc, hp2⟩) Q hQ a ha.le (ψmax m) (fun z _ => hmaxBounds z)).1
    apply superparabolic_congr_on_source hbal
    intro z hz
    simpa only [U, ψmax, Nat.zero_add] using (hstep.2.2.2.2.2.1 m z hz).symm
  refine ⟨hsuper, ?_, ?_, ?_⟩
  · simpa only [U, Nat.zero_add] using hstep.2.2.2.1
  · simpa only [U, Nat.zero_add] using hstep.2.2.2.2.1
  · intro x hxΘ hxR ht ht0
    obtain ⟨j, hj, hxj⟩ :=
      PParabolic.Boundary.Internal.Necessity.necessity_complement_dyadic_tail_cover
        Θ R0 N x hxΘ hxR ht ht0
    obtain ⟨V, hV, hbandV, hψV⟩ := (hψ (j - N)).2.2.2.2
    have hindex : N + (j - N) = j := Nat.add_sub_of_le hj
    have hxV : x ∈ V := hbandV (by simpa only [hindex] using hxj)
    have hVQ : V ⊆ Q := by
      intro y hy
      have hySupport : y ∈ tsupport (ψ (j - N)) := subset_closure (by
        change ψ (j - N) y ≠ 0
        rw [hψV y hy]
        exact ne_of_gt ha)
      exact ((hψ (j - N)).2.2.1 hySupport).1
    have hfamily (i : ℕ) (_ : 0 ≤ i) :
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          tsupport (ψ i) ⊆ Q ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
          ∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a :=
      ⟨(hψ i).1, (hψ i).2.1, (hψ i).2.2.1, hbounds i⟩
    have hidentity :=
      PParabolic.Boundary.Internal.Necessity.singular_tail_finite_max_ball_source_identity
        hn p hpc hp2 R b c a (hR0.trans hR) hbc ha 0 ψ hfamily
    dsimp only at hidentity
    have hcontact (m : ℕ) (hm : j - N ≤ m) (y : PParabolic.Space n × ℝ) (hy : y ∈ V ∩ Q) :
        U m y = a := by
      obtain ⟨v, _, _, hvBounds, _, _, _, _, _, _, _, _, _, _, hvId⟩ :=
        hidentity ⟨m, Nat.zero_le m⟩
      have hmem : j - N ∈ Finset.Icc 0 m :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm⟩
      have hmax : a ≤ ψmax m y := by
        rw [← hψV y hy.1]
        exact Finset.le_sup' (fun i => ψ i y) hmem
      have hyClosed : y ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b c :=
        ⟨subset_closure hy.2.1, hy.2.2.1.le, hy.2.2.2.le⟩
      have hv := hvBounds y hyClosed
      exact (hvId y hy.2).trans (le_antisymm hv.2.1 (hmax.trans hv.2.2))
    refine ⟨V ∩ Q, hV.inter hQ, ⟨hxV, hVQ hxV⟩, inter_subset_right, ?_⟩
    intro y hy
    apply le_antisymm
    · simpa only [Ulim, U, Nat.zero_add] using (hstep.2.1 y hy.2).2
    · exact le_iSup_of_le (j - N) (EReal.coe_le_coe_iff.mpr (hcontact (j - N) le_rfl y hy).ge)

/-- The selected finite-max potentials have interior low-value points approaching the origin. -/
private theorem singular_tail_selected_interior_sequence {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
      let U : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ,
        (((PParabolic.boundedBalayage p Q (fun y => (Finset.Icc 0 m).sup'
          ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i y)) a z).toReal : ℝ) : EReal)
      1 ≤ N ∧ PParabolic.IsSuperparabolic p Q U ∧
      ∃ z : ℕ → PParabolic.Space n × ℝ, (∀ k, z k ∈ T.theta ∧ (z k).2 < 0 ∧ (U (z k)).toReal < ε*a) ∧
        Tendsto z atTop (𝓝 (0,0)) := by
  classical
  dsimp only
  intro T hscale hthreshold a R0 ha hR0 hω ε hε hε1
  obtain ⟨_C0,_hC0,hmain⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_supremum_source hn p hpc hp2
  obtain ⟨N,R,b,c,ψ,hbc,hN,_hR,_hb,_hbc2,_hc,_hcompact,_hTheta,_hψ,hfields,
    hsuper,_hbound,_hmonU,_hUbound,_hidentity,_hconv,hcontact⟩ :=
    hmain T hscale hthreshold a R0 ha hR0 hω ε hε
  obtain ⟨_hsum,hratio,_hrpos,hradlim,_hradanti,_hψ2,_hwin,_hslice,_hmeas,havg,hlate,_hmon,_hnon,_hlevels,_hper⟩ := hfields
  let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
  let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
  let Kseq : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let base : ℤ := (N:ℤ)-1
  let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) Kseq d k
  let rad : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))
  let time : ℕ → ℝ := fun k => PParabolic.Boundary.Necessity.iterationTime (base+k)
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  let U : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ,
    (((PParabolic.boundedBalayage p Q (fun y => (Finset.Icc 0 m).sup'
      ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i y)) a z).toReal : ℝ) : EReal)
  have hrpos : ∀ k, 0 < rad k := fun k => PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (bseq (k+1)) (base+(k+1)) (hratio (k+1)).1
  have hrlim : Tendsto rad atTop (𝓝 0) := by
    simpa only [rad,base,bseq,Kseq,d,hpStanding,Function.comp_def,Nat.cast_add,Nat.cast_one] using hradlim.comp (tendsto_add_atTop_nat 1)
  have ht := PParabolic.Boundary.Internal.Necessity.iteration_time_shift_tendsto base
  obtain ⟨J,hJ⟩ := hlate
  have hint : ∀ k, IntegrableOn (fun x => (U (x,time k)).toReal) (PParabolic.euclideanBall (n := n) (rad k)) volume :=
    fun k => (havg k).1
  have hmean : ∀ k, (∫ x in PParabolic.euclideanBall (n := n) (rad k), (U (x,time k)).toReal) /
      (volume (PParabolic.euclideanBall (n := n) (rad k))).toReal < ε*a := fun k =>
    ((havg k).2.1).trans_lt ((havg k).2.2)
  have hcon : ∀ k ≥ J, ∀ x ∈ PParabolic.euclideanBall (n := n) (rad k),
      (x,time k) ∉ T.theta → (U (x,time k)).toReal = a := by
    intro k hk x hx hnot
    obtain ⟨i,hi,hmem⟩ := (hJ k hk).2.2 x hx hnot
    obtain ⟨V,_hV,hEV,_hVQ,hvalue⟩ := hcontact (i-N)
    have hidx : N+(i-N) = i := by omega
    have hzV : (x,time k) ∈ V := hEV (by simpa only [hidx] using hmem)
    have hzQ : (x,time k) ∈ Q := _hslice k ⟨subset_closure hx,rfl⟩
    have hh := (hvalue (i-N) le_rfl (x,time k) ⟨hzQ,hzV⟩).2
    have hh' := congrArg EReal.toReal hh
    simpa only [EReal.toReal_coe,U,Q,time] using hh'
  obtain ⟨z,hz,hzlim⟩ := PParabolic.Boundary.Internal.Necessity.interior_sequence_of_slice_means T.theta a ε ha hε1 rad time
    (fun z => (U z).toReal) J hrpos hrlim ht.1 ht.2 hint hmean hcon
  exact ⟨N,R,b,c,ψ,hN,hsuper,z,hz,hzlim⟩


/-- The singular-tail construction gives smooth obstacles with small intrinsic
capacity and a whole-space potential whose values approach zero at the origin. -/
theorem _root_.PParabolic.singularTail_potential_small {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (hbc : b < c),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ∧
      (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
        (∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ y ∈ V, ψ i y = a) ∧
      (let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let β : ℤ → ℝ := fun j => bseq (j-base).toNat
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
      let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
      let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
      let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
      let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
      let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 (Classical.choose hstep) β r
      let Cnorm : ℝ := C0 / (((2:ℝ)^(-3/(2*p.val)))^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
      Summable bseq ∧ (∀ k, 0 < bseq k ∧
        PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
        bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k) ∧
      (∀ k : ℕ, 0 < PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ∧
      Tendsto (fun k : ℕ => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) atTop (𝓝 0) ∧
      Antitone (fun k : ℕ => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
        (∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ y ∈ V, ψ i y = a) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base+k-1)) (PParabolic.Boundary.Necessity.iterationTime (base+k)) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1)))) ×ˢ
        {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ (k m : ℕ), AEStronglyMeasurable (fun x =>
        (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
          (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
            (fun i => ψ i z)) a (x,PParabolic.Boundary.Necessity.iterationTime (base+k))).toReal)
        (volume.restrict (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1)))))) ∧
      (∀ k : ℕ, let j : ℤ := base+k
        let radius := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))
        let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ,
          (((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
            (fun y => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
              (fun i => ψ i y)) a z).toReal : ℝ) : EReal)
        IntegrableOn (fun x => (Ulim (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal) (PParabolic.euclideanBall (n := n) radius) volume ∧
        (∫ x in PParabolic.euclideanBall (n := n) radius, (Ulim (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal) /
          (volume (PParabolic.euclideanBall (n := n) radius)).toReal ≤ levels ⟨j,by omega⟩ + Cnorm*bseq k ∧
        levels ⟨j,by omega⟩ + Cnorm*bseq k < ε*a) ∧
      (∃ K : ℕ, ∀ k ≥ K,
        (∀ x ∈ PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))), PParabolic.spatialLength x < R0/2) ∧
        (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < PParabolic.Boundary.Necessity.iterationTime (base+k) ∧ PParabolic.Boundary.Necessity.iterationTime (base+k) < 0) ∧
        ∀ x ∈ PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))),
          (x,PParabolic.Boundary.Necessity.iterationTime (base+k)) ∉ T.theta →
          ∃ i : ℕ, N ≤ i ∧ (x,PParabolic.Boundary.Necessity.iterationTime (base+k)) ∈ T.thetaᶜ ∩
            ({y : PParabolic.Space n | PParabolic.spatialLength y ≤ R0} ×ˢ
              Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))) ∧
      Monotone levels ∧ (∀ j, 0 ≤ levels j) ∧
      (∀ (k : ℕ), levels ⟨base+k,by omega⟩ < ε*a/2 ∧ Cnorm*bseq k < ε*a/2) ∧
      ∀ m : ℕ, let I := Finset.Icc 0 m
        let hI : I.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
        let ψmax := I.sup' hI ψ
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c) (u g : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ q, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hbc
            0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) ψmax) (P q)) ∧
          (∀ q, ContinuousOn (u q) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ q y, y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u q y ∧ u q y ≤ a) ∧
          (∀ q, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
            (fun x => u q (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P q).interior t) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c →
            TendstoUniformlyOn (fun q y => u q y)
              (fun y => (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a y).toReal)
              atTop K) ∧
          (∀ q k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y = ((q+1:ℕ):ℝ)*max (ψmax y-u q y) 0) ∧
          (∀ q (hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c),
            P q ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0) ∧
          (∀ q k, (∫ y in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))^n) ∧
          (∀ (q k : ℕ), let j : ℤ := base+k
            (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*bseq k*(r j)^n) ∧
          ∀ (k : ℕ), let j : ℤ := base+k
            let M : ℝ := ∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a
                (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal-levels ⟨j,by omega⟩) 0
            M ≤ C0*bseq k*(r j)^n ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal ≤ Cnorm*bseq k ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal < ε*a/2) ∧
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
      let ψmax : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z =>
        (Finset.Icc 0 m).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i z)
      let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z => (PParabolic.boundedBalayage p Q (ψmax m) a z).toReal
      let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ, (U m z : EReal)
      PParabolic.IsSuperparabolic p Q Ulim ∧
      (∀ z ∈ Q, (0 : EReal) ≤ Ulim z ∧ Ulim z ≤ (a : EReal)) ∧
      (∀ m z, z ∈ Q → U m z ≤ U (m+1) z) ∧
      (∀ m z, z ∈ Q → 0 ≤ U m z ∧ U m z ≤ a) ∧
      (∀ m z, z ∈ Q → (U m z : EReal) = PParabolic.boundedBalayage p Q (ψmax m) a z) ∧
      (∀ z ∈ Q, Tendsto (fun m => U m z) atTop (𝓝 (Ulim z).toReal)) ∧
      (∀ i, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
          Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
        V ⊆ Q ∧ ∀ m, i ≤ m → ∀ z ∈ Q ∩ V, U m z = a ∧ Ulim z = (a : EReal)) ∧
      (let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
       let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
       let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
       let base : ℤ := (N:ℤ)-1
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
       ∀ k : ℕ, let S := closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))) ×ˢ
         {PParabolic.Boundary.Necessity.iterationTime (base+k)}
         IsCompact S ∧ S ⊆ Q) ∧
      (∀ m : ℕ, ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v (closure (PParabolic.euclideanBall R) ×ˢ Icc b c) ∧
        (∀ x ∈ closure (PParabolic.euclideanBall R), v (x,b) = 0) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b c, v (x,t) = 0) ∧
        ∀ z ∈ Q, U m z = v z) ∧
      ∃ z : ℕ → PParabolic.Space n × ℝ, (∀ k, z k ∈ T.theta ∧ z k ∈ Q ∧ (z k).2 < 0 ∧
        (Ulim (z k)).toReal < ε*a ∧ Ulim (z k) < (ε*a : EReal)) ∧
        Tendsto z atTop (𝓝 (0,0)) := by
  classical
  dsimp only
  obtain ⟨_C0,_hC0,hmain⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_supremum_source hn p hpc hp2
  refine ⟨_C0,_hC0,?_⟩
  intro T hscale hthreshold a R0 ha hR0 hω ε hε hε1
  obtain ⟨N,R,b,c,ψ,hbc,hN,_hR,_hb,_hbc2,_hc,_hcompact,_hTheta,_hψ,hfields,
    hsuper,_hbound,_hmonU,_hUbound,_hidentity,_hconv,hcontact⟩ :=
    hmain T hscale hthreshold a R0 ha hR0 hω ε hε
  have hfieldsSaved := hfields
  obtain ⟨_hsum,hratio,_hrpos,hradlim,_hradanti,_hψ2,_hwin,_hslice,_hmeas,havg,hlate,_hmon,_hnon,_hlevels,_hper⟩ := hfields
  let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
  let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
  let Kseq : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let base : ℤ := (N:ℤ)-1
  let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) Kseq d k
  let rad : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+(k+1))
  let time : ℕ → ℝ := fun k => PParabolic.Boundary.Necessity.iterationTime (base+k)
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  let U : PParabolic.Space n × ℝ → EReal := fun z => ⨆ m : ℕ,
    (((PParabolic.boundedBalayage p Q (fun y => (Finset.Icc 0 m).sup'
      ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i y)) a z).toReal : ℝ) : EReal)
  have hrpos : ∀ k, 0 < rad k := fun k => PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (bseq (k+1)) (base+(k+1)) (hratio (k+1)).1
  have hrlim : Tendsto rad atTop (𝓝 0) := by
    simpa only [rad,base,bseq,Kseq,d,hpStanding,Function.comp_def,Nat.cast_add,Nat.cast_one] using hradlim.comp (tendsto_add_atTop_nat 1)
  have ht := PParabolic.Boundary.Internal.Necessity.iteration_time_shift_tendsto base
  obtain ⟨J,hJ⟩ := hlate
  have hint : ∀ k, IntegrableOn (fun x => (U (x,time k)).toReal) (PParabolic.euclideanBall (n := n) (rad k)) volume :=
    fun k => (havg k).1
  have hmean : ∀ k, (∫ x in PParabolic.euclideanBall (n := n) (rad k), (U (x,time k)).toReal) /
      (volume (PParabolic.euclideanBall (n := n) (rad k))).toReal < ε*a := fun k =>
    ((havg k).2.1).trans_lt ((havg k).2.2)
  have hcon : ∀ k ≥ J, ∀ x ∈ PParabolic.euclideanBall (n := n) (rad k),
      (x,time k) ∉ T.theta → (U (x,time k)).toReal = a := by
    intro k hk x hx hnot
    obtain ⟨i,hi,hmem⟩ := (hJ k hk).2.2 x hx hnot
    obtain ⟨V,_hV,hEV,_hVQ,hvalue⟩ := hcontact (i-N)
    have hidx : N+(i-N) = i := by omega
    have hzV : (x,time k) ∈ V := hEV (by simpa only [hidx] using hmem)
    have hzQ : (x,time k) ∈ Q := _hslice k ⟨subset_closure hx,rfl⟩
    have hh := (hvalue (i-N) le_rfl (x,time k) ⟨hzQ,hzV⟩).2
    have hh' := congrArg EReal.toReal hh
    simpa only [EReal.toReal_coe,U,Q,time] using hh'
  obtain ⟨z,hz,hzlim⟩ := PParabolic.Boundary.Internal.Necessity.interior_sequence_of_slice_means T.theta a ε ha hε1 rad time
    (fun z => (U z).toReal) J hrpos hrlim ht.1 ht.2 hint hmean hcon
  have hcompactSlices : ∀ k : ℕ,
      IsCompact (closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))) ×ˢ
        {PParabolic.Boundary.Necessity.iterationTime (base+k)}) ∧
      closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))) ×ˢ
        {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆ Q := by
    intro k
    constructor
    · exact (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n _).prod isCompact_singleton
    · intro z hz
      apply _hwin k
      refine ⟨hz.1,?_⟩
      have ht : PParabolic.Boundary.Necessity.iterationTime (base+k-1) ≤ PParabolic.Boundary.Necessity.iterationTime (base+k) :=
        (PParabolic.Boundary.Internal.Necessity.iteration_time_strict_mono (by omega : base+k-1 < base+k)).le
      have htEq : z.2 = PParabolic.Boundary.Necessity.iterationTime (base+k) := hz.2
      rw [htEq]
      exact ⟨ht,le_rfl⟩
  have htraces : ∀ m : ℕ, ∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (closure (PParabolic.euclideanBall R) ×ˢ Icc b c) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), v (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b c, v (x,t) = 0) ∧
      ∀ z ∈ Q, (PParabolic.boundedBalayage p Q
        (fun y => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
          (fun i => ψ i y)) a z).toReal = v z := by
    intro m
    have hfamily : ∀ i, 0 ≤ i → ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ Q ∩ {y | y.2 < 0} ∧ ∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a := by
      intro i _
      exact ⟨(_hψ i).1,(_hψ i).2.1,(_hψ i).2.2.1,(_hψ i).2.2.2.1⟩
    have hid := PParabolic.Boundary.Internal.Necessity.singular_tail_finite_max_ball_source_identity hn p hpc hp2 R b c a (hR0.trans _hR) hbc ha 0 ψ hfamily
    dsimp only at hid
    obtain ⟨v,hvc,_hw,_hbound,hvb,hvl,_htrace,_hsol,_hoff,_hmin,_hsuper,_hmajor,_hred,_hbal,hidv⟩ := hid ⟨m,Nat.zero_le m⟩
    exact ⟨v,hvc,hvb,hvl,hidv⟩
  have hz' : ∀ k, z k ∈ T.theta ∧ z k ∈ Q ∧ (z k).2 < 0 ∧
      (U (z k)).toReal < ε*a ∧ U (z k) < (ε*a : EReal) := by
    intro k
    have hk := hz k
    have hzQ : z k ∈ Q := _hTheta ⟨subset_closure hk.1,hk.2.1.le⟩
    have hb := _hbound (z k) hzQ
    have hcast : ((U (z k)).toReal : EReal) = U (z k) := EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top a) hb.2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb.1))
    have hlt : U (z k) < (ε*a : EReal) := by
      rw [← hcast]
      exact EReal.coe_lt_coe_iff.mpr hk.2.2
    exact ⟨hk.1,hzQ,hk.2.1,hk.2.2,hlt⟩
  exact ⟨N,R,b,c,ψ,hbc,hN,_hR,_hb,_hbc2,_hc,_hcompact,_hTheta,_hψ,hfieldsSaved,
    hsuper,_hbound,_hmonU,_hUbound,_hidentity,_hconv,hcontact,hcompactSlices,htraces,z,hz',hzlim⟩

end Wiener.Necessity
