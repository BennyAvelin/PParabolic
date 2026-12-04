/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.MonotoneSupremum
public import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Obstacle.Penalty.Degenerate.PenaltyStabilization
import PParabolic.Capacity.WholeSpace.WholeSpacePotentialUse
import PParabolic.Boundary.Necessity.SingularTailApplication
import PParabolic.Obstacle.Penalty.ContinuationObstacle
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Comparison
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
    (hψ : ∀ i, N ≤ i → ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) :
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
  · exact (hψ N le_rfl z).1.trans (Finset.le_sup' (fun i => ψ i z) hN)
  · exact (Finset.sup'_le_iff hI (fun i => ψ i z)).2
      (fun i hi => (hψ i (Finset.mem_Icc.mp hi).1 z).2)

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
    (hψ : ∀ i, N ≤ i → ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) :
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



private theorem finite_max_actual_obstacle_data {n N : ℕ} (R a t₁ : ℝ)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ i, N ≤ i →
      Continuous (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
        tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0) :
    ∀ j : ℕ,
      let ψmax : PParabolic.Space n × ℝ → ℝ :=
        (Finset.Icc N (N + j)).sup'
          ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
          (fun i => ψ i)
      Continuous ψmax ∧ HasCompactSupport ψmax ∧
        (∀ z, 0 ≤ ψmax z ∧ ψmax z ≤ a) ∧
        tsupport ψmax ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0 := by
  classical
  intro j
  let I : Finset ℕ := Finset.Icc N (N + j)
  let hI : I.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
  let ψmaxF : PParabolic.Space n × ℝ → ℝ := I.sup' hI (fun i => ψ i)
  have hcontF : Continuous ψmaxF := by
    change Continuous (I.sup' hI (fun i => ψ i))
    apply finite_sup_prime_continuous_source I hI (fun i => ψ i)
    intro i hi
    exact (hψ i (Finset.mem_Icc.mp hi).1).1
  have hcompactF : HasCompactSupport ψmaxF := by
    change HasCompactSupport (I.sup' hI (fun i => ψ i))
    apply finite_sup_prime_compact_support_source I hI (fun i => ψ i)
    intro i hi
    exact (hψ i (Finset.mem_Icc.mp hi).1).2.1
  have hboundsF : ∀ z, 0 ≤ ψmaxF z ∧ ψmaxF z ≤ a := by
    intro z
    have hN : N ∈ I := Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩
    change 0 ≤ (I.sup' hI (fun i => ψ i)) z ∧
      (I.sup' hI (fun i => ψ i)) z ≤ a
    rw [Finset.sup'_apply]
    constructor
    · exact ((hψ N (Nat.le_refl N)).2.2.1 z).1.trans
        (Finset.le_sup' (fun i => ψ i z) hN)
    · exact (Finset.sup'_le_iff hI (fun i => ψ i z)).2 fun i hi =>
        ((hψ i (Finset.mem_Icc.mp hi).1).2.2.1 z).2
  have hsupportFunction : Function.support ψmaxF ⊆
      ⋃ i : {i // i ∈ I}, tsupport (ψ i.val) := by
    change Function.support (I.sup' hI (fun i => ψ i)) ⊆ _
    exact finite_sup_prime_support_subset_source I hI (fun i => ψ i)
  have hcompactUnion : IsCompact (⋃ i : {i // i ∈ I}, tsupport (ψ i.val)) :=
    isCompact_iUnion fun i => (hψ i.val (Finset.mem_Icc.mp i.property).1).2.1
  have hclosed : IsClosed (⋃ i : {i // i ∈ I}, tsupport (ψ i.val)) :=
    hcompactUnion.isClosed
  have hsupportF : tsupport ψmaxF ⊆
      ⋃ i : {i // i ∈ I}, tsupport (ψ i.val) := by
    change closure (Function.support ψmaxF) ⊆ _
    exact closure_minimal hsupportFunction hclosed
  have hballtimeF : tsupport ψmaxF ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0 := by
    intro z hz
    rcases Set.mem_iUnion.mp (hsupportF hz) with ⟨i, hzi⟩
    exact (hψ i.val (Finset.mem_Icc.mp i.property).1).2.2.2 hzi
  have hEq : ψmaxF = (Finset.Icc N (N + j)).sup'
      ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
      (fun i => ψ i) := by
    rfl
  rw [hEq] at hcontF hcompactF hboundsF hballtimeF
  exact ⟨hcontF, hcompactF, hboundsF, hballtimeF⟩


end Wiener.Necessity
end

noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Comparison
open scoped Topology

/-- Assuming `hopen`, `hcover`, `hbox`, `hcompat`, `hsuper`, `hbound`, and
`hmono`, compatible bounded superparabolic families glue to a family on all
spacetime whose pointwise increasing supremum is superparabolic. -/
private theorem compatible_exhaustion_monotone_sup_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Q : ℕ → Set (PParabolic.Space n × ℝ)) (v : ℕ → ℕ → PParabolic.Space n × ℝ → ℝ)
    (a : ℝ) (ha : 0 ≤ a)
    (hopen : ∀ i, IsOpen (Q i))
    (hcover : ∀ z, ∃ i, z ∈ Q i)
    (hbox : ∀ (lo hi : PParabolic.Space n) (s t : ℝ), s < t →
      ∃ i, closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ Q i)
    (hcompat : ∀ i k, i ≤ k → ∀ j z, z ∈ Q i → v i j z = v k j z)
    (hsuper : ∀ i j, PParabolic.IsSuperparabolic p (Q i) (fun z => (v i j z : EReal)))
    (hbound : ∀ i j z, z ∈ Q i → 0 ≤ v i j z ∧ v i j z ≤ a)
    (hmono : ∀ i j z, z ∈ Q i → v i j z ≤ v i (j + 1) z) :
    ∃ U : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ i j z, z ∈ Q i → U j z = v i j z) ∧
      (∀ j, PParabolic.IsSuperparabolic p Set.univ (fun z => (U j z : EReal))) ∧
      (∀ j z, 0 ≤ U j z ∧ U j z ≤ a) ∧
      (∀ j z, U j z ≤ U (j+1) z) ∧
      PParabolic.IsSuperparabolic p Set.univ (fun z => ⨆ j : ℕ, (U j z : EReal)) ∧
      (∀ z, (0 : EReal) ≤ ⨆ j : ℕ, (U j z : EReal)) ∧
      (∀ z, (⨆ j : ℕ, (U j z : EReal)) ≤ (a : EReal)) := by
  classical
  let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => v (Nat.find (hcover z)) j z
  have hvalue (i j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Q i) : U j z = v i j z := by
    let k := Nat.find (hcover z)
    have hzk : z ∈ Q k := Nat.find_spec (hcover z)
    change v k j z = v i j z
    by_cases hki : k ≤ i
    · exact hcompat k i hki j z hzk
    · exact (hcompat i k (Nat.le_of_not_ge hki) j z hz).symm
  have hUsuper (j : ℕ) : PParabolic.IsSuperparabolic p Set.univ (fun z => (U j z : EReal)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z _hz
      obtain ⟨i, hi⟩ := hcover z
      apply lowerSemicontinuousWithinAt_iff.mpr
      intro r hr
      have hr' : r < (v i j z : EReal) := by rw [← hvalue i j z hi]; exact hr
      have hev := lowerSemicontinuousWithinAt_iff.mp ((hsuper i j).1 z hi) r hr'
      have hev' : ∀ᶠ y in 𝓝 z, r < (v i j y : EReal) := by
        simpa only [nhdsWithin_eq_nhds.mpr ((hopen i).mem_nhds hi)] using hev
      have hEq : ∀ᶠ y in 𝓝 z, (U j y : EReal) = (v i j y : EReal) := by
        filter_upwards [(hopen i).mem_nhds hi] with y hy
        exact congrArg (fun x : ℝ => (x : EReal)) (hvalue i j y hy)
      simp only [nhdsWithin_univ]
      filter_upwards [hev', hEq] with y hy he
      rw [he]
      exact hy
    · intro z _hz
      exact EReal.coe_ne_bot _
    · intro z _hz
      exact subset_closure ⟨Set.mem_univ z, EReal.coe_ne_top _⟩
    · intro lo hi s t hlohi hst _hbox h hc hp' hb z hz
      obtain ⟨i, hQi⟩ := hbox lo hi s t hst
      have hboundary : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
          (h y : EReal) ≤ (v i j y : EReal) := by
        intro y hy
        have hyQi := hQi (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi s t hst hy)
        rw [← hvalue i j y hyQi]
        exact hb y hy
      have hzQi := hQi (subset_closure hz)
      change (h z : EReal) ≤ (U j z : EReal)
      rw [hvalue i j z hzQi]
      exact (hsuper i j).2.2.2 lo hi s t hlohi hst hQi h hc hp' hboundary z hz
  have hUbounds (j : ℕ) (z : PParabolic.Space n × ℝ) : 0 ≤ U j z ∧ U j z ≤ a := by
    obtain ⟨i, hi⟩ := hcover z
    rw [hvalue i j z hi]
    exact hbound i j z hi
  have hUmono (j : ℕ) (z : PParabolic.Space n × ℝ) : U j z ≤ U (j+1) z := by
    obtain ⟨i, hi⟩ := hcover z
    rw [hvalue i j z hi, hvalue i (j+1) z hi]
    exact hmono i j z hi
  have hsum := PParabolic.Boundary.Internal.Necessity.bounded_pointwise_increasing_supremum_source hn p hp Set.univ isOpen_univ
    (fun j z => (U j z : EReal)) a ha hUsuper
    (fun j z _ => EReal.coe_le_coe_iff.mpr (hUmono j z))
    (fun j z _ => ⟨EReal.coe_le_coe_iff.mpr (hUbounds j z).1,
      EReal.coe_le_coe_iff.mpr (hUbounds j z).2⟩)
  refine ⟨U, hvalue, hUsuper, hUbounds, hUmono, hsum.1, ?_, ?_⟩
  · intro z
    exact le_iSup_of_le 0 (EReal.coe_le_coe_iff.mpr (hUbounds 0 z).1)
  · intro z
    exact iSup_le fun j => EReal.coe_le_coe_iff.mpr (hUbounds j z).2

end Wiener.Necessity
end

noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Comparison
open scoped Topology

/-- A nonnegative potential which vanishes in an initial time strip extends
superparabolically by zero to the earlier times of its spatial reference. -/
private theorem superparabolic_zero_prehistory_source {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (b ε : ℝ) (hε : 0 < ε) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p (D ×ˢ Ioi b) (fun z => (u z : EReal)))
    (hzero : ∀ x ∈ D, ∀ t ∈ Ioo b (b+ε), u (x,t) = 0) :
    PParabolic.IsSuperparabolic p (D ×ˢ Set.univ)
      (fun z => ((if z.2 ≤ b then 0 else u z) : ℝ)) := by
  classical
  let W : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ b then 0 else u z
  let Ω : Set (PParabolic.Space n × ℝ) := D ×ˢ (Set.univ : Set ℝ)
  let V : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi b
  let Z : Set (PParabolic.Space n × ℝ) := D ×ˢ Iio (b+ε)
  have hΩ : IsOpen Ω := hD.prod isOpen_univ
  have hV : IsOpen V := hD.prod isOpen_Ioi
  have hZ : IsOpen Z := hD.prod isOpen_Iio
  have hWzero (z : PParabolic.Space n × ℝ) (hz : z ∈ Z) : W z = 0 := by
    by_cases ht : z.2 ≤ b
    · simp [W, ht]
    · have hzu := hzero z.1 hz.1 z.2 ⟨lt_of_not_ge ht, hz.2⟩
      simpa [W, ht] using hzu
  have hWvalue (z : PParabolic.Space n × ℝ) (hz : z ∈ V) : W z = u z := by
    simp [W, not_le_of_gt (show b < z.2 from hz.2)]
  have hWlsc : LowerSemicontinuousOn (fun z => (W z : EReal)) Ω := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · have hconst := (PParabolic.IsSuperparabolic.const p Ω hΩ 0).1 z hz
      apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq hconst hz
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hZ.mem_nhds hzZ)] with y _hy hyZ
      simp only [hWzero y hyZ, EReal.coe_zero]
    · have hzV : z ∈ V := by
        refine ⟨hz.1, ?_⟩
        have htime : b+ε ≤ z.2 := le_of_not_gt (fun h => hzZ ⟨hz.1,h⟩)
        change b < z.2
        linarith
      apply lowerSemicontinuousWithinAt_iff.mpr
      intro r hr
      have hr' : r < (u z : EReal) := by rw [← hWvalue z hzV]; exact hr
      have hev := lowerSemicontinuousWithinAt_iff.mp (hu.1 z hzV) r hr'
      change ∀ᶠ y in 𝓝[V] z, r < (u y : EReal) at hev
      have hev' : ∀ᶠ y in 𝓝 z, r < (u y : EReal) := by
        simpa only [nhdsWithin_eq_nhds.mpr (hV.mem_nhds hzV)] using hev
      have heq : ∀ᶠ y in 𝓝 z, (W y : EReal) = (u y : EReal) := by
        filter_upwards [hV.mem_nhds hzV] with y hy
        rw [hWvalue y hy]
      filter_upwards [hev'.filter_mono nhdsWithin_le_nhds,
        heq.filter_mono nhdsWithin_le_nhds] with y hy he
      rwa [he]
  refine ⟨hWlsc, ?_, ?_, ?_⟩
  · intro z _hz
    exact EReal.coe_ne_bot _
  · intro z hz
    exact subset_closure ⟨hz, EReal.coe_ne_top _⟩
  · intro lo hi s t hlohi hst hbox h hc hp hb z hz
    have hspace (y : PParabolic.Space n × ℝ) (hy : y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) : y.1 ∈ D :=
      (hbox hy).1
    by_cases ht : t ≤ b
    · have hbd : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t, h y ≤ 0 := by
        intro y hy
        have hycl := PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi s t hst hy
        have hyt : y.2 ≤ b := by
          rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst] at hycl
          exact hycl.2.2.trans ht
        have he := hb y hy
        simpa [W, hyt] using (EReal.coe_le_coe_iff.mp he)
      have hcmp := PParabolic.Supersolutions.Internal.Comparison.comparisonBox_le_constant p lo hi s t 0 hst h hc hp hbd z hz
      have hzt : z.2 ≤ b := hz.2.2.le.trans ht
      simpa [W, hzt] using (EReal.coe_le_coe_iff.mpr hcmp)
    · have hbt : b < t := lt_of_not_ge ht
      by_cases hs : b < s
      · have hboxV : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ V := by
          intro y hy
          have hytime : s ≤ y.2 := by
            rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst] at hy
            exact hy.2.1
          exact ⟨hspace y hy, hs.trans_le hytime⟩
        have hbd : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t, (h y : EReal) ≤ (u y : EReal) := by
          intro y hy
          have hyV := hboxV (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi s t hst hy)
          rw [← hWvalue y hyV]
          exact hb y hy
        have hzV := hboxV (subset_closure hz)
        change (h z : EReal) ≤ (W z : EReal)
        rw [hWvalue z hzV]
        exact hu.2.2.2 lo hi s t hlohi hst hboxV h hc hp hbd z hz
      · have hsb : s ≤ b := le_of_not_gt hs
        obtain ⟨τ, hbτ, hτmin⟩ := exists_between (lt_min hbt (by linarith : b < b+ε))
        have hτt : τ < t := hτmin.trans_le (min_le_left _ _)
        have hτε : τ < b+ε := hτmin.trans_le (min_le_right _ _)
        have hsτ : s < τ := hsb.trans_lt hbτ
        have hsub : PParabolic.Analysis.Comparison.comparisonBox lo hi s τ ⊆ PParabolic.Analysis.Comparison.comparisonBox lo hi s t := by
          intro y hy
          exact ⟨hy.1, hy.2.1, hy.2.2.trans hτt⟩
        have hsubcl := closure_mono hsub
        have hbdsub : PParabolic.Analysis.Comparison.comparisonBoundary lo hi s τ ⊆ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t := by
          intro y hy
          rcases hy with hy | hy
          · exact Or.inl hy
          · exact Or.inr ⟨hy.1, hy.2.1, hy.2.2.trans hτt.le⟩
        have hbd0 : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s τ, h y ≤ 0 := by
          intro y hy
          have hycl := PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi s τ hsτ hy
          have hybig := hsubcl hycl
          have hyt : y.2 < b+ε := by
            rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hsτ] at hycl
            exact hycl.2.2.trans_lt hτε
          have he := hb y (hbdsub hy)
          have hw : W y = 0 := hWzero y ⟨hspace y hybig, hyt⟩
          change (h y : EReal) ≤ (W y : EReal) at he
          rw [hw] at he
          exact EReal.coe_le_coe_iff.mp he
        have hfirst := PParabolic.Supersolutions.Internal.Comparison.comparisonBox_le_constant p lo hi s τ 0 hsτ h (hc.mono hsubcl)
          (PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p _ _ hsub h hp) hbd0
        have hclosed : IsClosed (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s τ) ∩ h ⁻¹' Iic (0 : ℝ)) :=
          (hc.mono hsubcl).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
        have hfirstClosure : ∀ y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s τ), h y ≤ 0 := by
          have hC : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s τ) ⊆
              closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s τ) ∩ h ⁻¹' Iic (0 : ℝ) := by
            apply closure_minimal _ hclosed
            intro y hy
            exact ⟨subset_closure hy, hfirst y hy⟩
          intro y hy
          exact (hC hy).2
        have hsub2 : PParabolic.Analysis.Comparison.comparisonBox lo hi τ t ⊆ PParabolic.Analysis.Comparison.comparisonBox lo hi s t := by
          intro y hy
          exact ⟨hy.1, hsτ.trans hy.2.1, hy.2.2⟩
        have hsubcl2 := closure_mono hsub2
        have hboxV : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi τ t) ⊆ V := by
          intro y hy
          have hybig := hsubcl2 hy
          have hytime : τ ≤ y.2 := by
            rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hτt] at hy
            exact hy.2.1
          exact ⟨hspace y hybig, hbτ.trans_le hytime⟩
        have hbd2 : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi τ t, (h y : EReal) ≤ (u y : EReal) := by
          intro y hy
          have hyV := hboxV (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box lo hi τ t hτt hy)
          rw [← hWvalue y hyV]
          rcases hy with hy | hy
          · have htime : y.2 = τ := mem_singleton_iff.mp hy.2
            have hyfirst : y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s τ) := by
              rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hsτ]
              exact ⟨hy.1, by rw [htime]; exact ⟨hsτ.le, le_rfl⟩⟩
            have hw : W y = 0 := hWzero y ⟨hyV.1, by rw [htime]; exact hτε⟩
            rw [hw]
            exact EReal.coe_le_coe_iff.mpr (hfirstClosure y hyfirst)
          · exact hb y (Or.inr ⟨hy.1, hsτ.le.trans hy.2.1, hy.2.2⟩)
        by_cases hzτ : z.2 ≤ τ
        · have hzfirst : z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s τ) := by
            rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hsτ]
            exact ⟨subset_closure hz.1, hz.2.1.le, hzτ⟩
          have hw : W z = 0 := hWzero z ⟨hspace z (subset_closure hz), hzτ.trans_lt hτε⟩
          change (h z : EReal) ≤ (W z : EReal)
          rw [hw]
          exact EReal.coe_le_coe_iff.mpr (hfirstClosure z hzfirst)
        · have hzt : τ < z.2 := lt_of_not_ge hzτ
          have hzsub : z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi τ t := ⟨hz.1, hzt, hz.2.2⟩
          have hzV := hboxV (subset_closure hzsub)
          change (h z : EReal) ≤ (W z : EReal)
          rw [hWvalue z hzV]
          exact hu.2.2.2 lo hi τ t hlohi hτt hboxV h (hc.mono hsubcl2)
            (PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p _ _ hsub2 h hp) hbd2 z hzsub

end Wiener.Necessity
end

noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Comparison
open scoped Topology

/-- The continuation reduction, extended by zero before its source interval,
is the actual ball potential on the full spatial reference. -/
private theorem continuation_balayage_zero_past_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (L b a : ℝ) (hL : 0 < L) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ) (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder L b)
    (hψbound : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
    let W : PParabolic.Space n × ℝ → ℝ := fun z =>
      if z.2 ≤ b then 0 else (PParabolic.boundedBalayage p Ω ψ a z).toReal
    PParabolic.IsSuperparabolic p (PParabolic.euclideanBall L ×ˢ (Set.univ : Set ℝ))
        (fun z => (W z : EReal)) ∧
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ (Set.univ : Set ℝ), 0 ≤ W z ∧ W z ≤ a) ∧
      (∀ z ∈ Ω, (W z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z ∧
        (W z : EReal) = PParabolic.balayage p L b ψ z) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder L b
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall L
  let W : PParabolic.Space n × ℝ → ℝ := fun z =>
    if z.2 ≤ b then 0 else (PParabolic.boundedBalayage p Ω ψ a z).toReal
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioi
  obtain ⟨V, _hcont, _hweak, hVrange, _hbottom, _hlateral, _htrace,
      _hcontact, _hoff, hVsuper, _hminimal, hVred, hVzero, _hdecay⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp L b a hL ha ψ hψc hψcompact
      hψsupport hψbound
  have hbal (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.boundedBalayage p Ω ψ a z = (V z : EReal) := by
    calc
      PParabolic.boundedBalayage p Ω ψ a z = PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z :=
        bounded_balayage_source_reduction_identity p Ω hΩ ψ a ha (fun y _ => hψbound y) z hz
      _ = (V z : EReal) := (hVred z hz).2
  have hWvalue (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : W z = V z := by
    have ht : ¬z.2 ≤ b := not_le_of_gt (show b < z.2 from hz.2)
    dsimp [W]
    rw [if_neg ht, hbal z hz, EReal.toReal_coe]
  obtain ⟨ε, hε, hVzero⟩ := hVzero
  have hExt := superparabolic_zero_prehistory_source p D (PParabolic.Analysis.isOpen_euclideanBall L)
    b ε hε V hVsuper hVzero
  have hWsuper : PParabolic.IsSuperparabolic p (D ×ˢ (Set.univ : Set ℝ)) (fun z => (W z : EReal)) := by
    apply superparabolic_congr_on_source hExt
    intro z hz
    by_cases ht : z.2 ≤ b
    · simp [W, ht]
    · have hzΩ : z ∈ Ω := ⟨hz.1, lt_of_not_ge ht⟩
      simp only [ht, if_false]
      exact congrArg (fun x : ℝ => (x : EReal)) (hWvalue z hzΩ).symm
  refine ⟨hWsuper, ?_, ?_⟩
  · intro z hz
    change 0 ≤ W z ∧ W z ≤ a
    by_cases ht : z.2 ≤ b
    · simp [W, ht, ha]
    · have hzΩ : z ∈ Ω := ⟨hz.1, lt_of_not_ge ht⟩
      rw [hWvalue z hzΩ]
      exact ⟨(hVrange z hzΩ).1, (hVrange z hzΩ).2.1⟩
  · intro z hz
    change (W z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z ∧
      (W z : EReal) = PParabolic.balayage p L b ψ z
    rw [hWvalue z hz]
    exact ⟨(hVred z hz).1.symm, (hVred z hz).2.symm⟩

end Wiener.Necessity
end

noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Comparison
open scoped Topology

/-- Assuming the stated continuous, compactly supported, bounded, and increasing
obstacle family, its finite-ball potentials agree on nested cylinders with a
whole-space family having zero prehistory. -/
private theorem regular_continuous_obstacle_exhaustion_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b t₁ a : ℝ) (hR : 0 < R) (hbt₁ : b < t₁) (ht₁ : t₁ ≤ 0)
    (ha : 0 ≤ a) (f : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hfcont : ∀ j, Continuous (f j)) (hfcompact : ∀ j, HasCompactSupport (f j))
    (hfbound : ∀ j z, 0 ≤ f j z ∧ f j z ≤ a)
    (hfsupport : ∀ j, tsupport (f j) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0)
    (hfmono : ∀ j z, f j z ≤ f (j+1) z) :
    let T : ℕ → ℝ := fun i => (i : ℝ) + 1
    let L : ℕ → ℝ := fun i =>
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (T i) + 3 + (i : ℝ)
    let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun i => PParabolic.euclideanBall (L i) ×ˢ Iio (T i)
    let V : ℕ → ℕ → PParabolic.Space n × ℝ → ℝ := fun i j z =>
      if z.2 ≤ b then 0 else
        (PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder (L i) b) (f j) a z).toReal
    ∃ U : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ i j z, z ∈ Q i → U j z = V i j z) ∧
      (∀ i j z, z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (T i) →
        (U j z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (T i)) (f j) z) ∧
      (∀ j z, z.2 ≤ b → U j z = 0) ∧
      (∀ j, PParabolic.IsSuperparabolic p Set.univ (fun z => (U j z : EReal))) ∧
      (∀ j z, 0 ≤ U j z ∧ U j z ≤ a) ∧
      (∀ j z, U j z ≤ U (j+1) z) ∧
      PParabolic.IsSuperparabolic p Set.univ (fun z => ⨆ j : ℕ, (U j z : EReal)) ∧
      (∀ z, (0 : EReal) ≤ ⨆ j : ℕ, (U j z : EReal)) ∧
      (∀ z, (⨆ j : ℕ, (U j z : EReal)) ≤ (a : EReal)) := by
  classical
  dsimp only
  let T : ℕ → ℝ := fun i => (i : ℝ) + 1
  let L : ℕ → ℝ := fun i =>
    PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (T i) + 3 + (i : ℝ)
  let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun i => PParabolic.euclideanBall (L i) ×ˢ Iio (T i)
  let V : ℕ → ℕ → PParabolic.Space n × ℝ → ℝ := fun i j z =>
    if z.2 ≤ b then 0 else
      (PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder (L i) b) (f j) a z).toReal
  have hb0 : b < 0 := hbt₁.trans_le ht₁
  have hTpos (i : ℕ) : 0 < T i := by dsimp [T]; positivity
  have hbT (i : ℕ) : b < T i := hb0.trans (hTpos i)
  have hbase (i : ℕ) : R + 1 ≤
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (T i) :=
    PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p hp2 R a b (T i) ha (hbT i).le
  have hRLi (i : ℕ) : R < L i := by
    dsimp [L]
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith [hbase i]
  have hLpos (i : ℕ) : 0 < L i := hR.trans (hRLi i)
  have hiL (i : ℕ) : (i : ℝ) ≤ L i := by
    dsimp [L]
    linarith [hbase i]
  have hTmono : Monotone T := by
    intro i k hik
    dsimp [T]
    have hik' : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
    linarith
  have hLmono : Monotone L := by
    intro i k hik
    have ht := (PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p hp2 R a b ha)
      (hTmono hik)
    have hik' : (i : ℝ) ≤ k := Nat.cast_le.mpr hik
    dsimp [L]
    linarith
  have hQopen (i : ℕ) : IsOpen (Q i) := (PParabolic.Analysis.isOpen_euclideanBall (L i)).prod isOpen_Iio
  have hQmono : Monotone Q := by
    intro i k hik z hz
    exact ⟨lt_of_lt_of_le hz.1 (hLmono hik), hz.2.trans_le (hTmono hik)⟩
  have hcover (z : PParabolic.Space n × ℝ) : ∃ i, z ∈ Q i := by
    obtain ⟨i, hi⟩ := exists_nat_gt (max (PParabolic.spatialLength z.1) z.2)
    refine ⟨i, ?_, ?_⟩
    · exact (lt_of_le_of_lt (le_max_left _ _) hi).trans_le (hiL i)
    · change z.2 < (i : ℝ) + 1
      have hz := (lt_of_le_of_lt (le_max_right (PParabolic.spatialLength z.1) z.2) hi)
      linarith
  have hbox (lo hi : PParabolic.Space n) (s t : ℝ) (hst : s < t) :
      ∃ i, closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ Q i := by
    have hK : IsCompact (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) := by
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst]
      exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
    have hKcover : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ ⋃ i, Q i := by
      intro z _hz
      obtain ⟨i, hi⟩ := hcover z
      exact mem_iUnion.mpr ⟨i, hi⟩
    obtain ⟨S, hS⟩ := hK.elim_finite_subcover Q hQopen hKcover
    refine ⟨S.sup id, ?_⟩
    intro z hz
    obtain ⟨i, hiS, hiQ⟩ := mem_iUnion₂.mp (hS hz)
    exact hQmono (Finset.le_sup (f := id) hiS) hiQ
  have hsupport (i j : ℕ) : tsupport (f j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder (L i) b := by
    intro z hz
    have hz' := hfsupport j hz
    exact ⟨hz'.1.trans (hRLi i), hbt₁.trans_le hz'.2.1⟩
  have hdata (i j : ℕ) := continuation_balayage_zero_past_source hn p (Or.inr hp2)
    (L i) b a (hLpos i) ha (f j) (hfcont j) (hfcompact j) (hsupport i j) (hfbound j)
  have hsuper (i j : ℕ) : PParabolic.IsSuperparabolic p (Q i) (fun z => (V i j z : EReal)) := by
    have hv := (hdata i j).1
    have hsub : Q i ⊆ PParabolic.euclideanBall (L i) ×ˢ (Set.univ : Set ℝ) := fun _ hz => ⟨hz.1, Set.mem_univ _⟩
    refine ⟨hv.1.mono hsub, fun z hz => hv.2.1 z (hsub hz), ?_, ?_⟩
    · intro z hz
      exact subset_closure ⟨hz, EReal.coe_ne_top _⟩
    · intro lo hi s t hlohi hst hcl h hc hp hb z hz
      exact hv.2.2.2 lo hi s t hlohi hst (hcl.trans hsub) h hc hp hb z hz
  have hbound (i j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Q i) :
      0 ≤ V i j z ∧ V i j z ≤ a :=
    (hdata i j).2.1 z ⟨hz.1, Set.mem_univ _⟩
  have hcoerce (i j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder (L i) b) :
      (V i j z : EReal) = PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder (L i) b) (f j) a z := by
    have hbnd := bounded_balayage_bounds_source p (PParabolic.Analysis.Comparison.continuationCylinder (L i) b)
      ((PParabolic.Analysis.isOpen_euclideanBall (L i)).prod isOpen_Ioi) (f j) a ha (hfbound j) z hz
    have ht : ¬ z.2 ≤ b := not_le_of_gt (show b < z.2 from hz.2)
    dsimp [V]
    rw [if_neg ht]
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top a) hbnd.2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hbnd.1))
  have hmono (i j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Q i) : V i j z ≤ V i (j+1) z := by
    by_cases ht : z.2 ≤ b
    · simp [V, ht]
    · have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder (L i) b := ⟨hz.1, lt_of_not_ge ht⟩
      apply EReal.coe_le_coe_iff.mp
      rw [hcoerce i j z hzΩ, hcoerce i (j+1) z hzΩ]
      exact bounded_balayage_obstacle_mono_source p (PParabolic.Analysis.Comparison.continuationCylinder (L i) b)
        (f j) (f (j+1)) a (hfmono j) z
  have hcompat (i k : ℕ) (hik : i ≤ k) (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Q i) :
      V i j z = V k j z := by
    by_cases ht : z.2 ≤ b
    · simp [V, ht]
    · have hbz : b < z.2 := lt_of_not_ge ht
      have hxk : z.1 ∈ PParabolic.euclideanBall (L k) := lt_of_lt_of_le hz.1 (hLmono hik)
      have hLthreshold : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (T i) + 2 < L i := by
        dsimp [L]
        have hni : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith
      obtain ⟨_hpaths, _hfinite, _hlonger, _hfiniteCompare, hstab⟩ :=
        PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn ⟨p, hp2⟩ R (L i) (L k) a b t₁ 0 (T i)
          hR hbt₁ ht₁ (hTpos i) hLthreshold (hLmono hik) (f j) (hfcont j)
          (hfbound j) (hfsupport j)
      obtain ⟨U0, U1, _hc0, _hc1, hred0, hred1, hstable⟩ := hstab
      have hzi : z ∈ PParabolic.euclideanBall (L i) ×ˢ Ioc b (T i) := ⟨hz.1, hbz, hz.2.le⟩
      have hzk : z ∈ PParabolic.euclideanBall (L k) ×ˢ Ioc b (T i) := ⟨hxk, hbz, hz.2.le⟩
      have he := congrFun (hstable z.2 ⟨hbz.le, hz.2.le⟩) z.1
      rw [Set.indicator_of_mem hz.1, Set.indicator_of_mem hxk] at he
      have hvi := ((hdata i j).2.2 z ⟨hz.1,hbz⟩).2
      have hvk := ((hdata k j).2.2 z ⟨hxk,hbz⟩).2
      apply EReal.coe_injective
      calc
        (V i j z : EReal) = PParabolic.balayage p (L i) b (f j) z := hvi
        _ = (U0 z : EReal) := (hred0 z hzi).2.1
        _ = (U1 z : EReal) := congrArg (fun x : ℝ => (x : EReal)) he
        _ = PParabolic.balayage p (L k) b (f j) z := (hred1 z hzk).2.1.symm
        _ = (V k j z : EReal) := hvk.symm
  obtain ⟨U, hUlocal, hUsuper, hUbounds, hUmono, hSup, hSup0, hSupa⟩ :=
    compatible_exhaustion_monotone_sup_source hn p (Or.inr hp2) Q V a ha
      hQopen hcover hbox hcompat hsuper hbound hmono
  refine ⟨U, hUlocal, ?_, ?_, hUsuper, hUbounds, hUmono, hSup, hSup0, hSupa⟩
  · intro i j z hz
    have hzQ : z ∈ Q i := ⟨hz.1, hz.2.2⟩
    have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder (L i) b := ⟨hz.1, hz.2.1⟩
    have hbaseL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (T i) + 3 ≤ L i := by
      dsimp [L]
      have hni : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    obtain ⟨_U0, _hcont, _hweak, _hrange, _hbottom, _hlateral, _htrace,
      _hcontact, _hoff, _hmin, _hsuper, _hmaj, _hred, _hcontinuation, hlarge⟩ :=
      PParabolic.Capacity.Internal.Necessity.nproof_whole_space_continuous_stabilized_potential_use_site_source hn ⟨p, hp2⟩
        R b t₁ 0 (T i) a hR hbt₁ ht₁ (hTpos i) (f j) (hfcont j) (hfbound j) (hfsupport j)
    obtain ⟨V0, _hVc, hfinite, hcontinuation, _hstable⟩ := hlarge (L i) hbaseL
    have hzIoc : z ∈ PParabolic.euclideanBall (L i) ×ˢ Ioc b (T i) := ⟨hz.1, hz.2.1, hz.2.2.le⟩
    rw [hUlocal i j z hzQ]
    calc
      (V i j z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder (L i) b) (f j) z :=
        ((hdata i j).2.2 z hzΩ).1
      _ = (V0 z : EReal) := (hcontinuation z hzIoc).1
      _ = PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (T i)) (f j) z :=
        (hfinite z hz).1.symm
  · intro j z hz
    obtain ⟨i, hi⟩ := hcover z
    rw [hUlocal i j z hi]
    simp [V, hz]

end Wiener.Necessity
end

noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Comparison
open scoped Topology

private theorem real_sup_coe_eq_ereal_sup {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hb : BddAbove (range f)) :
    ((sSup (range f) : ℝ) : EReal) = ⨆ i, (f i : EReal) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real h
    have hcle : sSup (range f) ≤ c := by
      apply csSup_le (range_nonempty f)
      rintro y ⟨i,rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_iSup (fun i => (f i : EReal)) i).trans hc.le)
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc')
  · exact iSup_le fun i => EReal.coe_le_coe_iff.mpr (le_csSup hb ⟨i,rfl⟩)

private theorem coe_sup_eq_indexed_real_sup {α β : Type*} [Nonempty β]
    (f : α → ℝ) (g : β → ℝ) (h : ℝ)
    (hs : (⨆ i, (f i : EReal)) = ⨆ j, (g j : EReal))
    (hf : ∀ i, f i ≤ h) :
    (⨆ i, (f i : EReal)) = ((sSup (range g) : ℝ) : EReal) := by
  have hg : BddAbove (range g) := by
    refine ⟨h,?_⟩
    rintro _ ⟨j,rfl⟩
    apply EReal.coe_le_coe_iff.mp
    calc
      (g j : EReal) ≤ ⨆ j, (g j : EReal) := le_iSup (fun j => (g j : EReal)) j
      _ = ⨆ i, (f i : EReal) := hs.symm
      _ ≤ (h : EReal) := iSup_le (fun i => EReal.coe_le_coe_iff.mpr (hf i))
  exact hs.trans (real_sup_coe_eq_ereal_sup g hg).symm

/-- Assuming `hψbounds`, the finite maxima of the obstacle family have bounded
balayages whose whole-space extensions increase to a superparabolic function
in both exponent ranges. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_intro_step2_same_obstacles_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (N : ℕ) (h : ℝ) (hh : 0 ≤ h) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψbounds : ∀ i, N ≤ i → ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) :
    let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
      (Finset.Icc N (N+j)).sup'
        ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩ (fun i => ψ i)
    (∀ _hp2 : 2 < p.val, ∀ (R b t₁ : ℝ), 0 < R → b < t₁ → t₁ ≤ 0 →
      (∀ i, N ≤ i → Continuous (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0) →
      let H : ℕ → ℝ := fun i => (i : ℝ)+1
      let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h b (H i)+3+(i:ℝ)
      let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun i => PParabolic.euclideanBall (L i) ×ˢ Iio (H i)
      ∃ U : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ i j z, z ∈ Q i → U j z = if z.2 ≤ b then 0 else
          (PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder (L i) b) (f j) h z).toReal) ∧
        (∀ U' : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ i j z, z ∈ Q i → U' j z = if z.2 ≤ b then 0 else
            (PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder (L i) b) (f j) h z).toReal) →
          U' = U) ∧
        (∀ j z, 0 ≤ U j z ∧ U j z ≤ h) ∧
        (∀ j z, U j z ≤ U (j+1) z) ∧
        PParabolic.IsSuperparabolic p Set.univ (fun z => ⨆ j : ℕ, (U j z : EReal)) ∧
        (∀ z, (0:EReal) ≤ ⨆ j : ℕ, (U j z : EReal)) ∧
        (∀ z, (⨆ j : ℕ, (U j z : EReal)) ≤ (h:EReal)) ∧
        (∀ z, (⨆ j : ℕ, (U j z : EReal)) = ((sSup (range (fun j => U j z)) : ℝ) : EReal)) ∧
        (∀ z, (⨆ j : ℕ, (U j z : EReal)) =
          ⨆ m : {m : ℕ // N ≤ m}, (U (m.1-N) z : EReal)) ∧
        (∀ z, (⨆ j : ℕ, (U j z : EReal)) =
          ((sSup (range (fun m : {m : ℕ // N ≤ m} => U (m.1-N) z)) : ℝ) : EReal))) ∧
    (∀ (_hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hp2 : p.val < 2)
      (R b c : ℝ),
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
      let U : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => (PParabolic.boundedBalayage p Q (f j) h z).toReal
      let Ulim : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (U j z : EReal)
      PParabolic.IsSuperparabolic p Q Ulim ∧
      (∀ z ∈ Q, (0:EReal) ≤ Ulim z ∧ Ulim z ≤ (h:EReal)) ∧
      (∀ z, Ulim z = ⨆ m : {m : ℕ // N ≤ m},
        ((PParabolic.boundedBalayage p Q
          ((Finset.Icc N m.1).sup' ⟨N, Finset.mem_Icc.mpr ⟨le_rfl,m.2⟩⟩ (fun i => ψ i)) h z).toReal : EReal)) ∧
      (∀ j z, z ∈ Q → U j z ≤ U (j+1) z) ∧
      (∀ j z, z ∈ Q → 0 ≤ U j z ∧ U j z ≤ h) ∧
      (∀ j z, z ∈ Q → (U j z : EReal) = PParabolic.boundedBalayage p Q (f j) h z) ∧
      (∀ z ∈ Q, Ulim z = ((sSup (range (fun j => U j z)) : ℝ) : EReal)) ∧
      (∀ z ∈ Q, Ulim z = ((sSup (range (fun m : {m : ℕ // N ≤ m} =>
        (PParabolic.boundedBalayage p Q (fun w => (Finset.Icc N m.1).sup'
          ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,m.2⟩⟩ (fun i => ψ i w)) h z).toReal)) : ℝ) : EReal))) := by
  classical
  dsimp only
  let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
    (Finset.Icc N (N+j)).sup'
      ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩ (fun i => ψ i)
  constructor
  · intro hp2 R b t₁ hR hbt ht₁ hψ
    have hdata : ∀ i, N ≤ i → Continuous (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) ∧
        tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0 := by
      intro i hi
      exact ⟨(hψ i hi).1,(hψ i hi).2.1,hψbounds i hi,(hψ i hi).2.2⟩
    have hmax (j : ℕ) := Wiener.Necessity.finite_max_actual_obstacle_data R h t₁ ψ hdata j
    have hmono (j : ℕ) (z : PParabolic.Space n × ℝ) : f j z ≤ f (j+1) z := by
      let I := Finset.Icc N (N+j)
      let J := Finset.Icc N (N+(j+1))
      have hI : I.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩
      have hJ : J.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N (j+1)⟩⟩
      change (I.sup' hI (fun i => ψ i)) z ≤ (J.sup' hJ (fun i => ψ i)) z
      rw [Finset.sup'_apply,Finset.sup'_apply]
      apply (Finset.sup'_le_iff hI (fun i => ψ i z)).2
      intro i hi
      apply Finset.le_sup' (fun k => ψ k z)
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        ((Finset.mem_Icc.mp hi).2).trans (Nat.le_add_right (N+j) 1)⟩
    obtain ⟨U,hlocal,_hfinite,_hpre,_hsuper,hbounds,hmonou,hsup,hlow,hupp⟩ :=
      Wiener.Necessity.regular_continuous_obstacle_exhaustion_source hn p hp2 R b t₁ h hR hbt ht₁ hh f
        (fun j => (hmax j).1) (fun j => (hmax j).2.1)
        (fun j => (hmax j).2.2.1) (fun j => (hmax j).2.2.2) hmono
    have hindex (z : PParabolic.Space n × ℝ) : (⨆ j : ℕ, (U j z : EReal)) =
        ⨆ m : {m : ℕ // N ≤ m}, (U (m.1-N) z : EReal) := by
      apply le_antisymm
      · apply iSup_le
        intro j
        apply le_iSup_of_le ⟨N+j,Nat.le_add_right N j⟩
        simp only [Nat.add_sub_cancel_left]
        exact le_rfl
      · apply iSup_le
        intro m
        exact le_iSup_of_le (m.1-N) le_rfl
    refine ⟨U,hlocal,?_,hbounds,hmonou,hsup,hlow,hupp,?_,hindex,?_⟩
    · intro U' hU'
      funext j z
      obtain ⟨i, hi⟩ := exists_nat_gt (max (PParabolic.spatialLength z.1) z.2)
      have hH : b < (i:ℝ)+1 := by
        have hi0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg i
        linarith
      have hbase := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p hp2 R h b ((i:ℝ)+1) hh hH.le
      have hzi : z ∈ PParabolic.euclideanBall
          (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h b ((i:ℝ)+1)+3+(i:ℝ)) ×ˢ
          Iio ((i:ℝ)+1) := by
        refine ⟨?_,?_⟩
        · change PParabolic.spatialLength z.1 < _
          have := le_max_left (PParabolic.spatialLength z.1) z.2
          linarith
        · change z.2 < (i:ℝ)+1
          have := le_max_right (PParabolic.spatialLength z.1) z.2
          linarith
      exact (hU' i j z hzi).trans (hlocal i j z hzi).symm
    · intro z
      have hb : BddAbove (range (fun j => U j z)) := by
        refine ⟨h,?_⟩
        rintro _ ⟨j,rfl⟩
        exact (hbounds j z).2
      exact (Wiener.Necessity.real_sup_coe_eq_ereal_sup (fun j => U j z) hb).symm
    · intro z
      let _ : Nonempty {m : ℕ // N ≤ m} := ⟨⟨N,le_rfl⟩⟩
      exact Wiener.Necessity.coe_sup_eq_indexed_real_sup (fun j => U j z)
        (fun m : {m : ℕ // N ≤ m} => U (m.1-N) z) h (hindex z)
        (fun j => (hbounds j z).2)
  · intro _hpc _hp2 R b c
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
    have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
    have hs := Wiener.Necessity.generic_bounded_reduction_step2_source hn p hp Q hQ N h hh ψ hψbounds
    dsimp only at hs
    have hfeq (j : ℕ) :
        (fun z => (Finset.Icc N (N+j)).sup'
          ⟨N, Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => ψ i z)) = f j := by
      funext z
      exact (Finset.sup'_apply _ _ z).symm
    simp only [hfeq] at hs
    refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1,?_,?_⟩
    · intro z hz
      have hb : BddAbove (range (fun j => (PParabolic.boundedBalayage p Q (f j) h z).toReal)) := by
        refine ⟨h,?_⟩
        rintro _ ⟨j,rfl⟩
        exact (hs.2.2.2.2.1 j z hz).2
      exact (Wiener.Necessity.real_sup_coe_eq_ereal_sup (fun j => (PParabolic.boundedBalayage p Q (f j) h z).toReal) hb).symm
    · intro z hz
      let _ : Nonempty {m : ℕ // N ≤ m} := ⟨⟨N,le_rfl⟩⟩
      have hobst (m : {m : ℕ // N ≤ m}) :
          (fun w => (Finset.Icc N m.1).sup'
            ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,m.2⟩⟩ (fun i => ψ i w)) =
          (Finset.Icc N m.1).sup'
            ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,m.2⟩⟩ (fun i => ψ i) := by
        funext w
        exact (Finset.sup'_apply _ _ w).symm
      have hseq : (⨆ j : ℕ, ((PParabolic.boundedBalayage p Q (f j) h z).toReal : EReal)) =
          ⨆ m : {m : ℕ // N ≤ m},
            ((PParabolic.boundedBalayage p Q (fun w => (Finset.Icc N m.1).sup'
              ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,m.2⟩⟩ (fun i => ψ i w)) h z).toReal : EReal) := by
        simpa only [hobst] using hs.2.2.1 z
      exact Wiener.Necessity.coe_sup_eq_indexed_real_sup _ _ h hseq
        (fun j => (hs.2.2.2.2.1 j z hz).2)

end Wiener.Necessity
end
