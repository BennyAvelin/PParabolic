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



private theorem regular_step1_actual_obstacles {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j))
    (R0 : ℝ) (hR0 : 0 < R0) (A Csrc : ℝ)
    (hA : 1 < A) (hCsrc : 0 ≤ Csrc) :
    let h : ℝ := a / A
    ∃ N : ℕ, ∃ R : ℝ, ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ,
      1 ≤ N ∧ R0 < R ∧
      ∀ i, N ≤ i →
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) ∧
        tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ
          Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) 0 := by
  classical
  let h : ℝ := a / A
  have hh : 0 < h := div_pos ha (by linarith)
  obtain ⟨N, hN, _hbudget, O, Lsets, R, ψ, hR, hgeo, hobs⟩ :=
    PParabolic.Capacity.Internal.Necessity.regular_source_tail_fixed_inner_capacity hn p hp2 T a ha hω R0 h Csrc hR0 hh hCsrc
  refine ⟨N, R, ψ, hN, hR, ?_⟩
  intro i hi
  obtain ⟨hCinf, hComp, hbounds, _hV, hSupportOL, hSupportBall⟩ := hobs i hi
  obtain ⟨_hωb, _hbA, hbi, hgeo_i⟩ := hgeo i hi
  obtain ⟨hO, hOQ, _hLcompact, _hcore, _hemptyO, hOtime,
      _hrem, _hemptyL, hLtime, _hmeasure, _hcapacity⟩ := hgeo_i
  have hdi : ∀ i : ℕ, N ≤ i →
      PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) ≤ PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) := by
    intro k hk
    unfold PParabolic.Capacity.Necessity.dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -(k : ℤ) ≤ -(N : ℤ) by omega)
  have hposN : 0 < PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N : ℤ)
  have hleft (k : ℕ) (hk : N ≤ k) :
      -9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2 ≤ -9 * PParabolic.Capacity.Necessity.dyadicTime (k : ℤ) / 2 := by
    nlinarith [hdi k hk]
  have htime (z : PParabolic.Space n × ℝ) (hz : z ∈ tsupport (ψ i)) :
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) 0 := by
    have hzOL := hSupportOL hz
    rcases hzOL with hzO | hzL
    · rcases hOtime hzO with ⟨_hx, ht⟩
      have hleft' := hleft i hi
      constructor
      · exact hleft'.trans (le_of_lt ht.1)
      · linarith [ht.2, PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i : ℤ)]
    · have ht := (hLtime hzL).2
      have hleft' := hleft i hi
      constructor
      · exact hleft'.trans ht.1
      · linarith [ht.2, PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i : ℤ)]
  exact ⟨hCinf, hComp, hbounds, fun z hz => ⟨hSupportBall hz |>.1, htime z hz⟩⟩

private theorem singular_step1_actual_obstacles {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
    (R0 : ℝ) (hR0 : 0 < R0) :
    ∃ N : ℕ, ∃ R : ℝ, ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ,
      1 ≤ N ∧ R0 < R ∧
      ∀ i, N ≤ i →
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
        tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ
          Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) 0 := by
  classical
  obtain ⟨N, hN, _hsmall, _hseq, O, Lsets, R, ψ, hR, hgeo, hobs⟩ :=
    PParabolic.Capacity.Internal.Necessity.singular_source_tail_fixed_inner_capacity hn p hpc hp2 T a ha hω (a / 2)
      (by linarith) R0 hR0
  refine ⟨N, R, ψ, hN, hR, ?_⟩
  intro i hi
  obtain ⟨hCinf, hComp, hbounds, _hV, hSupportOL, hSupportBall⟩ := hobs i hi
  obtain ⟨_hωq, _hqa, hqi, hgeo_i⟩ := hgeo i hi
  obtain ⟨_hwide, hO, hOQ, _hLcompact, _hcore, _hemptyO, hOtime,
      _hrem, _hemptyL, hLtime, _hmeasure, _hcapacity⟩ := hgeo_i
  have hdi : ∀ i : ℕ, N ≤ i →
      PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) ≤ PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) := by
    intro k hk
    unfold PParabolic.Capacity.Necessity.dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -(k : ℤ) ≤ -(N : ℤ) by omega)
  have hposN : 0 < PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N : ℤ)
  have hleft (k : ℕ) (hk : N ≤ k) :
      -9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2 ≤ -9 * PParabolic.Capacity.Necessity.dyadicTime (k : ℤ) / 2 := by
    nlinarith [hdi k hk]
  have htime (z : PParabolic.Space n × ℝ) (hz : z ∈ tsupport (ψ i)) :
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) 0 := by
    have hzOL := hSupportOL hz
    rcases hzOL with hzO | hzL
    · rcases hOtime hzO with ⟨_hx, ht⟩
      have hleft' := hleft i hi
      constructor
      · exact hleft'.trans (le_of_lt ht.1)
      · linarith [ht.2, PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i : ℤ)]
    · have ht := (hLtime hzL).2
      have hleft' := hleft i hi
      constructor
      · exact hleft'.trans ht.1
      · linarith [ht.2, PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i : ℤ)]
  exact ⟨hCinf, hComp, hbounds, fun z hz => ⟨hSupportBall hz |>.1, htime z hz⟩⟩

private theorem finite_max_actual_obstacle_data {n N : ℕ} (R a t₁ : ℝ)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ i, N ≤ i →
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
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
    exact (hψ i (Finset.mem_Icc.mp hi).1).1.continuous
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

private theorem regular_step1_finite_max_whole_space_identity {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable
      (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j))
    (R0 : ℝ) (hR0 : 0 < R0) (A Csrc : ℝ)
    (hA : 1 < A) (hCsrc : 0 ≤ Csrc) :
    let h : ℝ := a / A
    ∃ N : ℕ, ∃ R : ℝ, ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ,
      1 ≤ N ∧ R0 < R ∧
      ∀ j : ℕ, ∃ V : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsSuperparabolic p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall
      (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h
              ((-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) - 1) 1 + 3))
            ((-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) - 1) 1)
          (fun z => (V z : EReal)) ∧
        (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall
            (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h
              ((-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) - 1) 1 + 3))
            ((-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) - 1) 1,
          0 ≤ V z ∧ V z ≤ h) ∧
        (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall
            (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h
              ((-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) - 1) 1 + 3))
            ((-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) - 1) 1,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall
              (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h
                ((-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) - 1) 1 + 3))
              ((-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) - 1) 1)
            (fun y => (Finset.Icc N (N + j)).sup'
              ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
              (fun i => ψ i y)) z = (V z : EReal)) := by
  classical
  let h : ℝ := a / A
  obtain ⟨N, R, ψ, hN, hR, hψ⟩ :=
    regular_step1_actual_obstacles hn p hp2 T a ha hω R0 hR0 A Csrc hA hCsrc
  let t₁ : ℝ := -9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2
  let b : ℝ := t₁ - 1
  refine ⟨N, R, ψ, hN, hR, ?_⟩
  intro j
  have hmax := finite_max_actual_obstacle_data R h t₁ ψ hψ j
  dsimp [t₁, b] at hmax ⊢
  obtain ⟨hcont, hcompact, hbounds, hsupport⟩ := hmax
  let I : Finset ℕ := Finset.Icc N (N + j)
  let hI : I.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
  have hcontPointwise : Continuous (fun z => I.sup' hI (fun i => ψ i z)) := by
    have heq : (fun z => I.sup' hI (fun i => ψ i z)) = I.sup' hI (fun i => ψ i) := by
      funext z
      exact (Finset.sup'_apply hI (fun i => ψ i) z).symm
    rw [heq]
    exact hcont
  have hboundsPointwise : ∀ z,
      0 ≤ I.sup' hI (fun i => ψ i z) ∧ I.sup' hI (fun i => ψ i z) ≤ h := by
    intro z
    rw [← Finset.sup'_apply hI (fun i => ψ i) z]
    exact hbounds z
  have hsupportPointwise : tsupport (fun z => I.sup' hI (fun i => ψ i z)) ⊆
      PParabolic.euclideanBall R ×ˢ Icc t₁ 0 := by
    have heq : (fun z => I.sup' hI (fun i => ψ i z)) = I.sup' hI (fun i => ψ i) := by
      funext z
      exact (Finset.sup'_apply hI (fun i => ψ i) z).symm
    rw [heq]
    exact hsupport
  have hRpos : 0 < R := hR0.trans hR
  have ht₁0 : t₁ ≤ 0 := by
    dsimp [t₁]
    nlinarith [PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N : ℤ)]
  obtain ⟨V, _hcontV, _hweak, hrange, _hbottom, _hlateral, _htrace,
      _hcontact, _hoff, _hmin, hsuper, _hmaj, hred, _hcontinuation, _hlarge⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_whole_space_continuous_stabilized_potential_use_site_source hn
      ⟨p, hp2⟩ R b t₁ 0 1 h hRpos (by dsimp [b, t₁]; linarith)
      ht₁0 (by norm_num)
      (fun z => (Finset.Icc N (N + j)).sup'
        ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
        (fun i => ψ i z)) hcontPointwise hboundsPointwise hsupportPointwise
  exact ⟨V, hsuper, fun z hz => by
    have hz' : z ∈ closure (PParabolic.euclideanBall
        (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h b 1 + 3)) ×ˢ Icc b 1 :=
      ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    exact ⟨(hrange z hz').1, (hrange z hz').2.1⟩, fun z hz => (hred z hz).1⟩

end Wiener.Necessity
end


namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Comparison
open scoped Topology ENNReal
noncomputable section

/-- Assuming `hω` and `hR0`, for all sufficiently large indices the
singular-tail obstacles are supported in one open ball-cylinder whose top time
is strictly below zero. -/
private theorem singular_step1_actual_obstacles_in_fixed_cylinder {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
    (R0 : ℝ) (hR0 : 0 < R0) :
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ R0 < R ∧ b < c ∧
      (∀ i, N ≤ i →
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
            {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      ∀ i z, 0 ≤ ψ i z ∧ ψ i z ≤ a := by
  classical
  obtain ⟨N0, hN0, _hsmall, _hseq, O, Lsets, R, ψraw, hR, hgeo, hobs⟩ :=
    PParabolic.Capacity.Internal.Necessity.singular_source_tail_fixed_inner_capacity hn p hpc hp2 T a ha hω (a / 2)
      (by linarith) R0 hR0
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i z => if N0 ≤ i then ψraw i z else 0
  let b : ℝ := -9 * PParabolic.Capacity.Necessity.dyadicTime (N0 : ℤ) / 2 - 1
  let c : ℝ := 1
  have hbc : b < c := by
    dsimp [b, c]
    linarith [PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N0 : ℤ)]
  have hdi : ∀ i : ℕ, N0 ≤ i →
      PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) ≤ PParabolic.Capacity.Necessity.dyadicTime (N0 : ℤ) := by
    intro k hk
    unfold PParabolic.Capacity.Necessity.dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -(k : ℤ) ≤ -(N0 : ℤ) by omega)
  have hleft (i : ℕ) (hi : N0 ≤ i) :
      -9 * PParabolic.Capacity.Necessity.dyadicTime (N0 : ℤ) / 2 ≤ -9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2 := by
    nlinarith [hdi i hi]
  have hpos (i : ℕ) : 0 < PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i : ℤ)
  refine ⟨N0, R, b, c, ψ, hN0, ?_, hbc, ?_, ?_⟩
  · exact hR
  · intro i hi
    obtain ⟨hCinf, hComp, hbounds, _hV, hSupportOL, hSupportBall⟩ := hobs i hi
    obtain ⟨_hωq, _hqa, _hqi, hgeo_i⟩ := hgeo i hi
    obtain ⟨_hwide, hO, _hOQ, _hLcompact, _hcore, _hemptyO, hOtime,
        _hrem, _hemptyL, hLtime, _hmeasure, _hcapacity⟩ := hgeo_i
    have hneg (z : PParabolic.Space n × ℝ) (hz : z ∈ tsupport (ψ i)) : z.2 < 0 := by
      have hzraw : z ∈ tsupport (ψraw i) := by simpa [ψ, hi] using hz
      rcases hSupportOL hzraw with hzO | hzL
      · have ht := (hOtime hzO).2
        have hupper : -3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2 < 0 := by
          nlinarith [hpos i]
        exact lt_trans ht.2 hupper
      · have ht := (hLtime hzL).2.2
        have hupper : -3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2 < 0 := by
          nlinarith [hpos i]
        exact lt_of_le_of_lt ht hupper
    have hsource (z : PParabolic.Space n × ℝ) (hz : z ∈ tsupport (ψ i)) :
        z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
          {w : PParabolic.Space n × ℝ | w.2 < 0} := by
      have hzraw : z ∈ tsupport (ψraw i) := by simpa [ψ, hi] using hz
      have hzBallRaw := hSupportBall hzraw
      have hzneg := hneg z hz
      have htimeLow : b < z.2 := by
        have hiLow : -9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2 ≤ z.2 := by
          rcases hSupportOL hzraw with hzO | hzL
          · exact le_of_lt (hOtime hzO).2.1
          · exact (hLtime hzL).2.1
        dsimp [b]
        linarith [hleft i hi]
      have htimeHigh : z.2 < c := by
        dsimp [c]
        linarith
      refine ⟨?_, hzneg⟩
      change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Set.Ioo b c
      exact ⟨hzBallRaw.1, ⟨htimeLow, htimeHigh⟩⟩
    exact ⟨by simpa [ψ, hi] using hCinf,
      by simpa [ψ, hi] using hComp, hsource,
      by simpa [ψ, hi] using hbounds⟩
  · intro i z
    by_cases hi : N0 ≤ i
    · simpa [ψ, hi] using (hobs i hi).2.2.1 z
    · constructor
      · simp [ψ, hi]
      · simpa [ψ, hi] using ha.le


/-- Assuming `hω` and `hR0`, the singular obstacle family has finite-cylinder
potentials with the stated boundedness, regularity, and reduction properties. -/
private theorem singular_step2_actual_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
    (R0 : ℝ) (hR0 : 0 < R0) :
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (Usrc : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ R0 < R ∧ b < c ∧
      (∀ i, N ≤ i →
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
          {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      (let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
       let ψmax : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
         (Finset.Icc N (N + j)).sup'
           ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
           (fun i => ψ i z)
       let U_m : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
         (PParabolic.boundedBalayage p Q (ψmax j) a z).toReal
       let U : PParabolic.Space n × ℝ → EReal := fun z =>
         ⨆ j : ℕ, (U_m j z : EReal)
       PParabolic.IsSuperparabolic p Q U ∧
         (∀ z ∈ Q, (0 : EReal) ≤ U z ∧ U z ≤ (a : EReal)) ∧
         (∀ j z, z ∈ Q → U_m j z = Usrc j z)) := by
  classical
  obtain ⟨N, R, b, c, ψ, hN, hR, hbc, hψ⟩ :=
    singular_step1_actual_obstacles_in_fixed_cylinder hn p hpc hp2 T a ha hω R0 hR0
  have hψall := hψ.2
  have hψtail := hψ.1
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  have hRpos : 0 < R := lt_trans hR0 hR
  let ψmax : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    (Finset.Icc N (N + j)).sup'
      ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
      (fun i => ψ i z)
  let U_m : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    (PParabolic.boundedBalayage p Q (ψmax j) a z).toReal
  let U : PParabolic.Space n × ℝ → EReal := fun z =>
    ⨆ j : ℕ, (U_m j z : EReal)
  have hQ : IsOpen Q := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Set.Ioo b c)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hψbounds (i : ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ ψ i z ∧ ψ i z ≤ a := hψall i z
  obtain ⟨hStep2Super, hStep2Bounds, _hseq, _hmono, _hbound,
      _hsourceReduction, _hregularization⟩ :=
    generic_bounded_reduction_step2_source hn p (Or.inl ⟨hpc, hp2⟩)
      Q hQ N a (le_of_lt ha) ψ hψbounds
  have hsourceInput := PParabolic.Boundary.Internal.Necessity.singular_tail_finite_max_ball_source_identity hn p hpc hp2
    R b c a hRpos hbc ha N ψ hψtail
  have hsourceFamily (j : ℕ) :
      ∃ V : PParabolic.Space n × ℝ → ℝ, ∀ z ∈ Q, U_m j z = V z := by
    let m : {m : ℕ // N ≤ m} := ⟨N + j, Nat.le_add_right N j⟩
    obtain ⟨V, _hcont, _hweak, _hbounds, _hbottom, _hlateral, _htrace,
      _hcontact, _hoffsource, _hminimal, _hsuper, _hmajorants, _hreduction,
      _hbounded, hsame⟩ := hsourceInput m
    refine ⟨V, ?_⟩
    intro z hz
    dsimp [U_m, ψmax, Q, m]
    simpa only [Nat.add_sub_cancel_left] using hsame z hz
  choose V hV using hsourceFamily
  refine ⟨N, R, b, c, ψ, V, hN, hR, hbc, hψtail, ?_⟩
  dsimp only [Q, ψmax, U_m, U]
  refine ⟨?_, ?_, ?_⟩
  · exact hStep2Super
  · exact hStep2Bounds
  · exact hV

end
end Wiener.Necessity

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

/-- Assuming `hR`, `hbt₁`, `ht₁`, `ha`, `hfcont`, `hfcompact`, `hfbound`,
`hfsupport`, and `hfmono`, the finite-ball potentials agree on nested cylinders
with a whole-space family having zero prehistory. -/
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
open Set Wiener
open scoped Topology

private theorem regular_step1_named_obstacles_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j))
    (R0 : ℝ) (hR0 : 0 < R0) (A Csrc : ℝ) (hA : 1 < A) (hCsrc : 0 ≤ Csrc) :
    let h : ℝ := a / A
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    let bseq : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j +
      (a / 2) * ((1 / 2 : ℝ) ^ j)
    ∃ N : ℕ, ∃ R : ℝ, ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ,
      1 ≤ N ∧ Csrc * (∑' j : ℕ, bseq (j + N)) < h / 4 ∧ R0 < R ∧
      (∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)),
        (∀ i (_hi : N ≤ i),
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha i < bseq i ∧ bseq i < a ∧
          ∃ hbi : 0 < bseq i,
            let ρ := PParabolic.intrinsicRadius p i (bseq i) hbi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i (bseq i) hbi
            ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
              IsCompact (L i) ∧
              PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ ⊆ interior (O i) ∧
              (PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ = ∅ → O i = ∅) ∧
              O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
                Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
              PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ ⊆ interior (L i) ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ = ∅ → L i = ∅) ∧
              L i ⊆ {z | 3 * ρ / 4 < PParabolic.spatialLength z.1 ∧
                z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
                  (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)} ∧
              let dO : PParabolic.CapacityDatum n :=
                { d with compactSet := O i, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * bseq i * ρ ^ n) ∧
        ∀ i, N ≤ i → tsupport (ψ i) ⊆ O i ∪ L i) ∧
      ∀ i, N ≤ i →
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) ∧
        (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧ ∀ z ∈ V, ψ i z = h) ∧
        tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ
          Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) 0 := by
  classical
  let h : ℝ := a / A
  have hh : 0 < h := div_pos ha (by linarith)
  obtain ⟨N, hN, hbudget, O, Lsets, R, ψ, hR, hgeo, hobs⟩ :=
    PParabolic.Capacity.Internal.Necessity.regular_source_tail_fixed_inner_capacity hn p hp2 T a ha hω R0 h Csrc hR0 hh hCsrc
  refine ⟨N, R, ψ, hN, hbudget, hR, ⟨O, Lsets, hgeo, fun i hi => (hobs i hi).2.2.2.2.1⟩, ?_⟩
  intro i hi
  obtain ⟨hCinf, hComp, hbounds, hV, hSupportOL, hSupportBall⟩ := hobs i hi
  obtain ⟨_hωb, _hbA, _hbi, hgeo_i⟩ := hgeo i hi
  obtain ⟨_hO, _hOQ, _hLcompact, _hcore, _hemptyO, hOtime,
      _hrem, _hemptyL, hLtime, _hmeasure, _hcapacity⟩ := hgeo_i
  have hdi : ∀ i : ℕ, N ≤ i →
      PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) ≤ PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) := by
    intro k hk
    unfold PParabolic.Capacity.Necessity.dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -(k : ℤ) ≤ -(N : ℤ) by omega)
  have hleft (k : ℕ) (hk : N ≤ k) :
      -9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2 ≤ -9 * PParabolic.Capacity.Necessity.dyadicTime (k : ℤ) / 2 := by
    nlinarith [hdi k hk]
  have htime (z : PParabolic.Space n × ℝ) (hz : z ∈ tsupport (ψ i)) :
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) 0 := by
    rcases hSupportOL hz with hzO | hzL
    · have ht := (hOtime hzO).2
      constructor
      · exact (hleft i hi).trans (le_of_lt ht.1)
      · linarith [ht.2, PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i : ℤ)]
    · have ht := (hLtime hzL).2
      constructor
      · exact (hleft i hi).trans ht.1
      · linarith [ht.2, PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i : ℤ)]
  exact ⟨hCinf, hComp, hbounds, hV,
    fun z hz => ⟨(hSupportBall hz).1, htime z hz⟩⟩

end Wiener.Necessity
end

noncomputable section
namespace Wiener.Necessity
open Set Wiener
open scoped Topology

private theorem singular_step1_named_obstacles_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
    (δ : ℝ) (hδ : 0 < δ) (R0 : ℝ) (hR0 : 0 < R0) :
    let dSource : ℕ → ℝ := fun j =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j + (1 / 2 : ℝ) ^ j
    let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ (∑' j : ℕ, dSource (j+N)) < δ ∧
      (let dseq : ℕ → ℝ := fun k => dSource (k+N)
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq k
       Summable bseq ∧
       (∑' k : ℕ, bseq k) ≤ K * ((1 + PParabolic.Capacity.Necessity.regularizationAlpha p.val) /
         (1 - PParabolic.Capacity.Necessity.regularizationAlpha p.val)) * (∑' k : ℕ, dseq k) ∧
       ∀ k : ℕ, 0 < bseq k ∧ PParabolic.Capacity.Necessity.regularizationAlpha p.val * bseq k ≤ bseq (k+1) ∧
         bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹ * bseq k) ∧
      R0 < R ∧
      (∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)),
        (∀ i (_hi : N ≤ i),
          let dgeom : ℕ → ℝ := fun k => dSource (k + N)
          let base : ℤ := (N : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dgeom (i - N)
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha i) < qi ∧ qi < a ∧
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i qi hqi
            PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dgeom (i - N) = ρ ∧
            ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
              IsCompact (L i) ∧
              PParabolic.Capacity.Internal.Necessity.innerCore (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ ⊆ interior (O i) ∧
              (PParabolic.Capacity.Internal.Necessity.innerCore (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ = ∅ → O i = ∅) ∧
              O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
                Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
              PParabolic.Capacity.Internal.Necessity.outerRemainder (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ ⊆ interior (L i) ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ = ∅ → L i = ∅) ∧
              let dO : PParabolic.CapacityDatum n :=
                { d with compactSet := O i, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc, hp2⟩) dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc, hp2⟩) dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * qi * ρ ^ n) ∧
        (∀ i, N ≤ i → tsupport (ψ i) ⊆ O i ∪ L i) ∧
        (∀ i (_hi : N ≤ i),
          let dgeom : ℕ → ℝ := fun k => dSource (k + N)
          let base : ℤ := (N : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dgeom (i - N)
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            (∀ z : PParabolic.Space n × ℝ, z ∈ L i → 3 * ρ / 4 < PParabolic.spatialLength z.1)) ∧
        (∀ i (_hi : N ≤ i) (z : PParabolic.Space n × ℝ), z ∈ L i →
          z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2))) ∧
      b < c ∧
      (∀ i, N ≤ i →
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
        tsupport (ψ i) ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
            {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      ∀ (i : ℕ) (w : PParabolic.Space n × ℝ), 0 ≤ ψ i w ∧ ψ i w ≤ a := by
  classical
  obtain ⟨N0, hN0, hsmall, hseq, O, Lsets, R, ψraw, hR, hgeo, hobs⟩ :=
    PParabolic.Capacity.Internal.Necessity.singular_source_tail_fixed_inner_capacity hn p hpc hp2 T a ha hω δ hδ R0 hR0
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i z => if N0 ≤ i then ψraw i z else 0
  let b : ℝ := -9 * PParabolic.Capacity.Necessity.dyadicTime (N0 : ℤ) / 2 - 1
  let c : ℝ := 1
  have hbc : b < c := by
    dsimp [b, c]
    linarith [PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N0 : ℤ)]
  have hdi : ∀ i : ℕ, N0 ≤ i →
      PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) ≤ PParabolic.Capacity.Necessity.dyadicTime (N0 : ℤ) := by
    intro k hk
    unfold PParabolic.Capacity.Necessity.dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -(k : ℤ) ≤ -(N0 : ℤ) by omega)
  have hleft (i : ℕ) (hi : N0 ≤ i) :
      -9 * PParabolic.Capacity.Necessity.dyadicTime (N0 : ℤ) / 2 ≤ -9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2 := by
    nlinarith [hdi i hi]
  have hpos (i : ℕ) : 0 < PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i : ℤ)
  refine ⟨N0, R, b, c, ψ, hN0, hsmall, hseq, hR, ?_, hbc, ?_, ?_⟩
  · refine ⟨O, Lsets, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨h1,h2,hqi,hwide,hO,hOQ,hL,hcore,heO,hOtime,hrem,heL,hLtime,hfinite,hcap⟩ := hgeo i hi
      exact ⟨h1,h2,hqi,hwide,hO,hOQ,hL,hcore,heO,hOtime,hrem,heL,hfinite,hcap⟩
    · intro i hi
      simpa [ψ, hi] using (hobs i hi).2.2.2.2.1
    · intro i hi
      obtain ⟨_,_,hqi,_,_,_,_,_,_,_,_,_,hLtime,_,_⟩ := hgeo i hi
      exact ⟨hqi, fun z hz => (hLtime hz).1⟩
    · intro i hi z hz
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hLtime,_,_⟩ := hgeo i hi
      exact (hLtime hz).2
  · intro i hi
    obtain ⟨hCinf, hComp, hbounds, hV, hSupportOL, hSupportBall⟩ := hobs i hi
    obtain ⟨_hωq, _hqa, _hqi, hgeo_i⟩ := hgeo i hi
    obtain ⟨_hwide, hO, _hOQ, _hLcompact, _hcore, _hemptyO, hOtime,
        _hrem, _hemptyL, hLtime, _hmeasure, _hcapacity⟩ := hgeo_i
    have hneg (z : PParabolic.Space n × ℝ) (hz : z ∈ tsupport (ψ i)) : z.2 < 0 := by
      have hzraw : z ∈ tsupport (ψraw i) := by simpa [ψ, hi] using hz
      rcases hSupportOL hzraw with hzO | hzL
      · have ht := (hOtime hzO).2
        have hupper : -3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2 < 0 := by
          nlinarith [hpos i]
        exact lt_trans ht.2 hupper
      · have ht := (hLtime hzL).2.2
        have hupper : -3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2 < 0 := by
          nlinarith [hpos i]
        exact lt_of_le_of_lt ht hupper
    have hsource (z : PParabolic.Space n × ℝ) (hz : z ∈ tsupport (ψ i)) :
        z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
          {w : PParabolic.Space n × ℝ | w.2 < 0} := by
      have hzraw : z ∈ tsupport (ψraw i) := by simpa [ψ, hi] using hz
      have hzBallRaw := hSupportBall hzraw
      have hzneg := hneg z hz
      have htimeLow : b < z.2 := by
        have hiLow : -9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2 ≤ z.2 := by
          rcases hSupportOL hzraw with hzO | hzL
          · exact le_of_lt (hOtime hzO).2.1
          · exact (hLtime hzL).2.1
        dsimp [b]
        linarith [hleft i hi]
      have htimeHigh : z.2 < c := by
        dsimp [c]
        linarith
      refine ⟨?_, hzneg⟩
      change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Set.Ioo b c
      exact ⟨hzBallRaw.1, ⟨htimeLow, htimeHigh⟩⟩
    exact ⟨by simpa [ψ, hi] using hCinf,
      by simpa [ψ, hi] using hComp, by simpa [ψ, hi] using hV, hsource,
      by simpa [ψ, hi] using hbounds⟩
  · intro i z
    by_cases hi : N0 ≤ i
    · simpa [ψ, hi] using (hobs i hi).2.2.1 z
    · constructor
      · simp [ψ, hi]
      · simpa [ψ, hi] using ha.le



end Wiener.Necessity
end

noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Comparison
open scoped Topology

private theorem regular_step2_actual_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j))
    (R0 : ℝ) (hR0 : 0 < R0) (A Csrc : ℝ) (hA : 1 < A) (hCsrc : 0 ≤ Csrc) :
    let h : ℝ := a / A
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    let bseq : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j +
      (a / 2) * ((1 / 2 : ℝ) ^ j)
    ∃ (N : ℕ) (R : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (U : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ Csrc * (∑' j : ℕ, bseq (j + N)) < h / 4 ∧ R0 < R ∧
      (∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)),
        (∀ i (_hi : N ≤ i),
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha i < bseq i ∧ bseq i < a ∧
          ∃ hbi : 0 < bseq i,
            let ρ := PParabolic.intrinsicRadius p i (bseq i) hbi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i (bseq i) hbi
            ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
              IsCompact (L i) ∧
              PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ ⊆ interior (O i) ∧
              (PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ = ∅ → O i = ∅) ∧
              O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
                Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
              PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ ⊆ interior (L i) ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ = ∅ → L i = ∅) ∧
              L i ⊆ {z | 3 * ρ / 4 < PParabolic.spatialLength z.1 ∧
                z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
                  (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)} ∧
              let dO : PParabolic.CapacityDatum n :=
                { d with compactSet := O i, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * bseq i * ρ ^ n) ∧
        ∀ i, N ≤ i → tsupport (ψ i) ⊆ O i ∪ L i) ∧
      (∀ i, N ≤ i →
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) ∧
        (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧ ∀ z ∈ V, ψ i z = h) ∧
        tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ
          Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) 0) ∧
      (let t₁ : ℝ := -9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2
       let b : ℝ := t₁ - 1
       let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
         (Finset.Icc N (N+j)).sup'
           ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩ (fun i => ψ i)
       let H : ℕ → ℝ := fun i => (i : ℝ) + 1
       let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h b (H i) + 3 + (i : ℝ)
       let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun i => PParabolic.euclideanBall (L i) ×ˢ Iio (H i)
       (∀ i j z, z ∈ Q i → U j z =
         (if z.2 ≤ b then 0 else
           (PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder (L i) b) (f j) h z).toReal)) ∧
       (∀ i j z, z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i) →
         (U j z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p
           (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i)) (f j) z) ∧
       (∀ j z, z.2 ≤ b → U j z = 0) ∧
       (∀ j, PParabolic.IsSuperparabolic p Set.univ (fun z => (U j z : EReal))) ∧
       (∀ j z, 0 ≤ U j z ∧ U j z ≤ h) ∧
       (∀ j z, U j z ≤ U (j+1) z) ∧
       PParabolic.IsSuperparabolic p Set.univ (fun z => ⨆ j : ℕ, (U j z : EReal)) ∧
       (∀ z, (0 : EReal) ≤ ⨆ j : ℕ, (U j z : EReal)) ∧
       (∀ z, (⨆ j : ℕ, (U j z : EReal)) ≤ (h : EReal)) ∧
       (∀ z, (⨆ j : ℕ, (U j z : EReal)) =
         ⨆ m : {m : ℕ // N ≤ m}, (U (m.1 - N) z : EReal)) ∧
       (∀ i j, ∃ Usrc : PParabolic.Space n × ℝ → ℝ,
         ContinuousOn Usrc (closure (PParabolic.euclideanBall (L i)) ×ˢ Icc b (H i)) ∧
         PParabolic.IsWeakSupersolution p
           (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i)) Usrc ∧
         PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i))
           (fun z => (Usrc z : EReal)) ∧
         ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i),
           (U j z : EReal) = (Usrc z : EReal) ∧
           PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i))
             (f j) z = (Usrc z : EReal))) := by
  classical
  let h : ℝ := a / A
  have hh : 0 < h := div_pos ha (by linarith)
  obtain ⟨N, R, ψ, hN, hbudget, hR, hpin, hψ⟩ :=
    regular_step1_named_obstacles_source hn p hp2 T a ha hω R0 hR0 A Csrc hA hCsrc
  let t₁ : ℝ := -9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2
  let b : ℝ := t₁ - 1
  let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
    (Finset.Icc N (N+j)).sup'
      ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩ (fun i => ψ i)
  have hψdata : ∀ i, N ≤ i →
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) ∧
      tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0 := by
    intro i hi
    have hhψ := hψ i hi
    exact ⟨hhψ.1, hhψ.2.1, hhψ.2.2.1, hhψ.2.2.2.2⟩
  have hdata (j : ℕ) := finite_max_actual_obstacle_data R h t₁ ψ hψdata j
  have hmono (j : ℕ) (z : PParabolic.Space n × ℝ) : f j z ≤ f (j+1) z := by
    let I := Finset.Icc N (N+j)
    let J := Finset.Icc N (N+(j+1))
    have hI : I.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩
    have hJ : J.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N (j+1)⟩⟩
    change (I.sup' hI (fun i => ψ i)) z ≤ (J.sup' hJ (fun i => ψ i)) z
    have hIeval : (I.sup' hI (fun i => ψ i)) z = I.sup' hI (fun i => ψ i z) :=
      Finset.sup'_apply hI (fun i => ψ i) z
    have hJeval : (J.sup' hJ (fun i => ψ i)) z = J.sup' hJ (fun i => ψ i z) :=
      Finset.sup'_apply hJ (fun i => ψ i) z
    rw [hIeval, hJeval]
    apply (Finset.sup'_le_iff hI (fun i => ψ i z)).2
    intro i hi
    apply Finset.le_sup' (fun k => ψ k z)
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      ((Finset.mem_Icc.mp hi).2).trans (Nat.le_add_right (N+j) 1)⟩
  have ht₁0 : t₁ ≤ 0 := by dsimp [t₁]; nlinarith [PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N : ℤ)]
  have hbt₁ : b < t₁ := by dsimp [b]; linarith
  obtain ⟨U, hU⟩ := regular_continuous_obstacle_exhaustion_source hn p hp2 R b t₁ h
    (hR0.trans hR) hbt₁ ht₁0 hh.le f (fun j => (hdata j).1)
    (fun j => (hdata j).2.1) (fun j => (hdata j).2.2.1)
    (fun j => (hdata j).2.2.2) hmono
  obtain ⟨hlocal, hfinite, hpre, hsuper, hbounds, hmonoU, hsup, hlow, hupp⟩ := hU
  refine ⟨N, R, ψ, U, hN, hbudget, hR, hpin, hψ, hlocal, hfinite, hpre,
    hsuper, hbounds, hmonoU, hsup, hlow, hupp, ?_, ?_⟩
  · intro z
    apply le_antisymm
    · apply iSup_le
      intro j
      apply le_iSup_of_le ⟨N+j, Nat.le_add_right N j⟩
      simp only [Nat.add_sub_cancel_left]
      exact le_rfl
    · apply iSup_le
      intro m
      exact le_iSup_of_le (m.1 - N) le_rfl
  · intro i j
    let H : ℝ := (i : ℝ) + 1
    let L : ℝ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h b H + 3 + (i : ℝ)
    have hH : 0 < H := by dsimp [H]; positivity
    have hbH : b < H := (hbt₁.trans_le ht₁0).trans hH
    have hbase := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p hp2 R h b H hh.le hbH.le
    have hRL : R < L := by
      dsimp [L]
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have hfsource : tsupport (f j) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H := by
      intro z hz
      have hz' := (hdata j).2.2.2 hz
      exact ⟨hz'.1.trans hRL, hbt₁.trans_le hz'.2.1, hz'.2.2.trans_lt hH⟩
    obtain ⟨Usrc, hcont, hweak, _hrange, _hbottom, _hlateral, _htrace,
      _hcontact, _hoff, _hmin, hsupSrc, _hmajor, hred⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_source hn p (Or.inr hp2) L b H h
        ((hR0.trans hR).trans hRL) hbH hh.le (f j) (hdata j).1
        (hdata j).2.1 hfsource (hdata j).2.2.1
    refine ⟨Usrc, hcont, hweak, hsupSrc, ?_⟩
    intro z hz
    exact ⟨(hfinite i j z hz).trans (hred z hz).1, (hred z hz).1⟩

end Wiener.Necessity
end

noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Comparison
open scoped Topology

private theorem singular_step2_named_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a)
    (hω : Summable (fun j : ℕ =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
    (δ : ℝ) (hδ : 0 < δ) (R0 : ℝ) (hR0 : 0 < R0) :
    let dSource : ℕ → ℝ := fun j =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j + (1 / 2 : ℝ) ^ j
    let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ (∑' j : ℕ, dSource (j+N)) < δ ∧
      (let dseq : ℕ → ℝ := fun k => dSource (k+N)
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq k
       Summable bseq ∧
       (∑' k : ℕ, bseq k) ≤ K * ((1 + PParabolic.Capacity.Necessity.regularizationAlpha p.val) /
         (1 - PParabolic.Capacity.Necessity.regularizationAlpha p.val)) * (∑' k : ℕ, dseq k) ∧
       ∀ k : ℕ, 0 < bseq k ∧ PParabolic.Capacity.Necessity.regularizationAlpha p.val * bseq k ≤ bseq (k+1) ∧
         bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹ * bseq k) ∧
      R0 < R ∧
      (∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)),
        (∀ i (_hi : N ≤ i),
          let dgeom : ℕ → ℝ := fun k => dSource (k + N)
          let base : ℤ := (N : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dgeom (i - N)
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha i) < qi ∧ qi < a ∧
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i qi hqi
            PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dgeom (i - N) = ρ ∧
            ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
              IsCompact (L i) ∧
              PParabolic.Capacity.Internal.Necessity.innerCore (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ ⊆ interior (O i) ∧
              (PParabolic.Capacity.Internal.Necessity.innerCore (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ = ∅ → O i = ∅) ∧
              O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
                Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
              PParabolic.Capacity.Internal.Necessity.outerRemainder (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ ⊆ interior (L i) ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ = ∅ → L i = ∅) ∧
              let dO : PParabolic.CapacityDatum n :=
                { d with compactSet := O i, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc, hp2⟩) dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc, hp2⟩) dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * qi * ρ ^ n) ∧
        (∀ i, N ≤ i → tsupport (ψ i) ⊆ O i ∪ L i) ∧
        (∀ i (_hi : N ≤ i),
          let dgeom : ℕ → ℝ := fun k => dSource (k + N)
          let base : ℤ := (N : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dgeom (i - N)
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            (∀ z : PParabolic.Space n × ℝ, z ∈ L i → 3 * ρ / 4 < PParabolic.spatialLength z.1)) ∧
        (∀ i (_hi : N ≤ i) (z : PParabolic.Space n × ℝ), z ∈ L i →
          z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2))) ∧
      b < c ∧
      IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ∧
      (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
      (∀ i, N ≤ i →
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
          {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      (let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
       let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
         (Finset.Icc N (N+j)).sup'
           ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩ (fun i => ψ i z)
       let U_m : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => (PParabolic.boundedBalayage p Q (f j) a z).toReal
       let U : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (U_m j z : EReal)
       PParabolic.IsSuperparabolic p Q U ∧
       (∀ z ∈ Q, (0 : EReal) ≤ U z ∧ U z ≤ (a : EReal)) ∧
       (∀ j z, z ∈ Q → 0 ≤ U_m j z ∧ U_m j z ≤ a) ∧
       (∀ j z, z ∈ Q → U_m j z ≤ U_m (j+1) z) ∧
       (∀ z, U z = ⨆ m : {m : ℕ // N ≤ m},
         ((PParabolic.boundedBalayage p Q ((Finset.Icc N m.1).sup'
           ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, m.2⟩⟩ (fun i => ψ i)) a z).toReal : EReal)) ∧
       ∀ j, ∃ Usrc : PParabolic.Space n × ℝ → ℝ,
         ContinuousOn Usrc (closure (PParabolic.euclideanBall R) ×ˢ Icc b c) ∧
         PParabolic.IsWeakSupersolution p Q Usrc ∧
         PParabolic.IsSuperparabolic p Q (fun z => (Usrc z : EReal)) ∧
         ∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (f j) z = (Usrc z : EReal) ∧
           PParabolic.boundedBalayage p Q (f j) a z = (Usrc z : EReal) ∧ U_m j z = Usrc z) := by
  classical
  obtain ⟨N, R0', b0, c0, ψ, hN, hsmall, hseq, hR0', hpin, hb0c0, hψtail, hψall⟩ :=
    singular_step1_named_obstacles_source hn p hpc hp2 T a ha hω δ hδ R0 hR0
  have hK : IsCompact (closure T.theta) := T.isBounded.isCompact_closure
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  obtain ⟨M, hM⟩ := (hK.image (hlen.comp continuous_fst)).bddAbove
  obtain ⟨m, hm⟩ := (hK.image continuous_snd).bddBelow
  let R : ℝ := max R0' (M+1) + 1
  let b : ℝ := min b0 (m-1) - 1
  let c : ℝ := max c0 1 + 1
  have hRR : R0' < R := by dsimp [R]; linarith [le_max_left R0' (M+1)]
  have hRM : M < R := by dsimp [R]; linarith [le_max_right R0' (M+1)]
  have hbb : b < b0 := by dsimp [b]; linarith [min_le_left b0 (m-1)]
  have hbm : b < m := by dsimp [b]; linarith [min_le_right b0 (m-1)]
  have hcc : c0 < c := by dsimp [c]; linarith [le_max_left c0 1]
  have hc0 : 0 < c := by dsimp [c]; linarith [le_max_right c0 1]
  have hR : R0 < R := hR0'.trans hRR
  have hbc : b < c := hbb.trans (hb0c0.trans hcc)
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hcompact : IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) :=
    hK.inter_right (isClosed_le continuous_snd continuous_const)
  have hKQ : closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0} ⊆ Q := by
    intro z hz
    have hzM : PParabolic.spatialLength z.1 ≤ M := hM ⟨z, hz.1, rfl⟩
    have hzm : m ≤ z.2 := hm ⟨z, hz.1, rfl⟩
    exact ⟨hzM.trans_lt hRM, hbm.trans_le hzm, hz.2.trans_lt hc0⟩
  have hψ (i : ℕ) (hi : N ≤ i) :
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
          Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ⊆ V ∧
        ∀ z ∈ V, ψ i z = a) ∧
      tsupport (ψ i) ⊆ Q ∩ {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
      ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := by
    obtain ⟨hc, hcompact', hV, hs, hbnd⟩ := hψtail i hi
    refine ⟨hc, hcompact', hV, ?_, hbnd⟩
    intro z hz
    have hzs := hs hz
    exact ⟨⟨lt_of_lt_of_le hzs.1.1 hRR.le, hbb.trans hzs.1.2.1,
      hzs.1.2.2.trans hcc⟩, hzs.2⟩
  have hψsrc (i : ℕ) (hi : N ≤ i) :
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ Q ∩ {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
      ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := by
    have h := hψ i hi
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    (Finset.Icc N (N+j)).sup'
      ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩ (fun i => ψ i z)
  let U_m : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => (PParabolic.boundedBalayage p Q (f j) a z).toReal
  let U : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (U_m j z : EReal)
  obtain ⟨hSup, hBounds, hIndex, hMono, hTermBounds, _hReduction, _hRegularization⟩ :=
    generic_bounded_reduction_step2_source hn p (Or.inl ⟨hpc,hp2⟩)
      Q hQopen N a ha.le ψ hψall
  have hsrc := PParabolic.Boundary.Internal.Necessity.singular_tail_finite_max_ball_source_identity hn p hpc hp2
    R b c a (hR0.trans hR) hbc ha N ψ hψsrc
  refine ⟨N, R, b, c, ψ, hN, hsmall, hseq, hR, hpin, hbc, hcompact, hKQ, hψ, ?_⟩
  dsimp only
  refine ⟨hSup, hBounds, hTermBounds, hMono, hIndex, ?_⟩
  intro j
  let m : {m : ℕ // N ≤ m} := ⟨N+j, Nat.le_add_right N j⟩
  obtain ⟨V, hVc, hVweak, _hVrange, _hbottom, _hlateral, _htrace,
    _hcontact, _hoff, _hmin, hVsuper, _hmaj, hred, hbal, hsame⟩ := hsrc m
  refine ⟨V, hVc, hVweak, hVsuper, ?_⟩
  intro z hz
  exact ⟨(hred z hz).1, hbal z hz, hsame z hz⟩

end Wiener.Necessity
end

noncomputable section
namespace Wiener.Necessity
open Set Wiener Wiener.Comparison
open scoped Topology

/-- In both exponent ranges, there is a tail of smooth obstacles with controlled
compact neighborhoods and associated potentials satisfying compact continuity
on the continuation cylinder. -/
private theorem necessity_step2_compact_continuity_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (T : PParabolic.IntrinsicData n p)
    (a : ℝ) (ha : 0 < a) (R0 : ℝ) (hR0 : 0 < R0) :
    (∀ (hp2 : 2 < p.val)
      (_hω : Summable (fun j : ℕ =>
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j))
      (A Csrc : ℝ) (_hA : 1 < A) (_hCsrc : 0 ≤ Csrc),
    let h : ℝ := a / A
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    let bseq : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha j +
      (a / 2) * ((1 / 2 : ℝ) ^ j)
    ∃ (N : ℕ) (R : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (U : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ Csrc * (∑' j : ℕ, bseq (j + N)) < h / 4 ∧ R0 < R ∧
      (∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)),
        (∀ i (_hi : N ≤ i),
          PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp2) T a ha i < bseq i ∧ bseq i < a ∧
          ∃ hbi : 0 < bseq i,
            let ρ := PParabolic.intrinsicRadius p i (bseq i) hbi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i (bseq i) hbi
            ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
              IsCompact (L i) ∧
              PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ ⊆ interior (O i) ∧
              (PParabolic.Capacity.Internal.Necessity.innerCore (E i) ρ = ∅ → O i = ∅) ∧
              O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
                Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
              PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ ⊆ interior (L i) ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) ρ = ∅ → L i = ∅) ∧
              L i ⊆ {z | 3 * ρ / 4 < PParabolic.spatialLength z.1 ∧
                z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)
                  (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2)} ∧
              let dO : PParabolic.CapacityDatum n :=
                { d with compactSet := O i, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inr hp2) dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * bseq i * ρ ^ n) ∧
        ∀ i, N ≤ i → tsupport (ψ i) ⊆ O i ∪ L i) ∧
      (∀ i, N ≤ i →
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ h) ∧
        (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧ ∀ z ∈ V, ψ i z = h) ∧
        tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ
          Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2) 0) ∧
      (let t₁ : ℝ := -9 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) / 2
       let b : ℝ := t₁ - 1
       let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
         (Finset.Icc N (N+j)).sup'
           ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩ (fun i => ψ i)
       let H : ℕ → ℝ := fun i => (i : ℝ) + 1
       let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h b (H i) + 3 + (i : ℝ)
       let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun i => PParabolic.euclideanBall (L i) ×ˢ Iio (H i)
       (∀ i j z, z ∈ Q i → U j z =
         (if z.2 ≤ b then 0 else
           (PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder (L i) b) (f j) h z).toReal)) ∧
       (∀ i j z, z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i) →
         (U j z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p
           (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i)) (f j) z) ∧
       (∀ j z, z.2 ≤ b → U j z = 0) ∧
       (∀ j, PParabolic.IsSuperparabolic p Set.univ (fun z => (U j z : EReal))) ∧
       (∀ j z, 0 ≤ U j z ∧ U j z ≤ h) ∧
       (∀ j z, U j z ≤ U (j+1) z) ∧
       PParabolic.IsSuperparabolic p Set.univ (fun z => ⨆ j : ℕ, (U j z : EReal)) ∧
       (∀ z, (0 : EReal) ≤ ⨆ j : ℕ, (U j z : EReal)) ∧
       (∀ z, (⨆ j : ℕ, (U j z : EReal)) ≤ (h : EReal)) ∧
       (∀ z, (⨆ j : ℕ, (U j z : EReal)) =
         ⨆ m : {m : ℕ // N ≤ m}, (U (m.1 - N) z : EReal)) ∧
       (∀ i j, ∃ Usrc : PParabolic.Space n × ℝ → ℝ,
         ContinuousOn Usrc (closure (PParabolic.euclideanBall (L i)) ×ˢ Icc b (H i)) ∧
         PParabolic.IsWeakSupersolution p
           (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i)) Usrc ∧
         PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i))
           (fun z => (Usrc z : EReal)) ∧
         ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i),
           (U j z : EReal) = (Usrc z : EReal) ∧
           PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L i)) b (H i))
             (f j) z = (Usrc z : EReal)))) ∧
    (∀ (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
      (hp2 : p.val < 2)
      (_hω : Summable (fun j : ℕ =>
        PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j))
      (δ : ℝ) (_hδ : 0 < δ),
    let dSource : ℕ → ℝ := fun j =>
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha j + (1 / 2 : ℝ) ^ j
    let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ (∑' j : ℕ, dSource (j+N)) < δ ∧
      (let dseq : ℕ → ℝ := fun k => dSource (k+N)
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq k
       Summable bseq ∧
       (∑' k : ℕ, bseq k) ≤ K * ((1 + PParabolic.Capacity.Necessity.regularizationAlpha p.val) /
         (1 - PParabolic.Capacity.Necessity.regularizationAlpha p.val)) * (∑' k : ℕ, dseq k) ∧
       ∀ k : ℕ, 0 < bseq k ∧ PParabolic.Capacity.Necessity.regularizationAlpha p.val * bseq k ≤ bseq (k+1) ∧
         bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹ * bseq k) ∧
      R0 < R ∧
      (∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)),
        (∀ i (_hi : N ≤ i),
          let dgeom : ℕ → ℝ := fun k => dSource (k + N)
          let base : ℤ := (N : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dgeom (i - N)
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc, hp2⟩) T a ha i) < qi ∧ qi < a ∧
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i qi hqi
            PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dgeom (i - N) = ρ ∧
            ∃ (hO : IsCompact (O i)) (hOQ : O i ⊆ PParabolic.Capacity.cylinder d),
              IsCompact (L i) ∧
              PParabolic.Capacity.Internal.Necessity.innerCore (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ ⊆ interior (O i) ∧
              (PParabolic.Capacity.Internal.Necessity.innerCore (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ = ∅ → O i = ∅) ∧
              O i ⊆ PParabolic.euclideanBall (2 * ρ) ×ˢ
                Ioo (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) ∧
              PParabolic.Capacity.Internal.Necessity.outerRemainder (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ ⊆ interior (L i) ∧
              (PParabolic.Capacity.Internal.Necessity.outerRemainder (T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))) ρ = ∅ → L i = ∅) ∧
              let dO : PParabolic.CapacityDatum n :=
                { d with compactSet := O i, isCompact := hO, subset := hOQ }
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc, hp2⟩) dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p (Or.inl ⟨hpc, hp2⟩) dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * qi * ρ ^ n) ∧
        (∀ i, N ≤ i → tsupport (ψ i) ⊆ O i ∪ L i) ∧
        (∀ i (_hi : N ≤ i),
          let dgeom : ℕ → ℝ := fun k => dSource (k + N)
          let base : ℤ := (N : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dgeom (i - N)
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            (∀ z : PParabolic.Space n × ℝ, z ∈ L i → 3 * ρ / 4 < PParabolic.spatialLength z.1)) ∧
        (∀ i (_hi : N ≤ i) (z : PParabolic.Space n × ℝ), z ∈ L i →
          z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2) (-3 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ) / 2))) ∧
      b < c ∧
      IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ∧
      (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
      (∀ i, N ≤ i →
        ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
          {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      (let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
       let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
         (Finset.Icc N (N+j)).sup'
           ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, Nat.le_add_right N j⟩⟩ (fun i => ψ i z)
       let U_m : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => (PParabolic.boundedBalayage p Q (f j) a z).toReal
       let U : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (U_m j z : EReal)
       PParabolic.IsSuperparabolic p Q U ∧
       (∀ z ∈ Q, (0 : EReal) ≤ U z ∧ U z ≤ (a : EReal)) ∧
       (∀ j z, z ∈ Q → 0 ≤ U_m j z ∧ U_m j z ≤ a) ∧
       (∀ j z, z ∈ Q → U_m j z ≤ U_m (j+1) z) ∧
       (∀ z, U z = ⨆ m : {m : ℕ // N ≤ m},
         ((PParabolic.boundedBalayage p Q ((Finset.Icc N m.1).sup'
           ⟨N, Finset.mem_Icc.mpr ⟨Nat.le_refl N, m.2⟩⟩ (fun i => ψ i)) a z).toReal : EReal)) ∧
       ∀ j, ∃ Usrc : PParabolic.Space n × ℝ → ℝ,
         ContinuousOn Usrc (closure (PParabolic.euclideanBall R) ×ˢ Icc b c) ∧
         PParabolic.IsWeakSupersolution p Q Usrc ∧
         PParabolic.IsSuperparabolic p Q (fun z => (Usrc z : EReal)) ∧
         ∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (f j) z = (Usrc z : EReal) ∧
           PParabolic.boundedBalayage p Q (f j) a z = (Usrc z : EReal) ∧ U_m j z = Usrc z)) := by
  constructor
  · intro hp2 hω A Csrc hA hCsrc
    exact regular_step2_actual_source hn p hp2 T a ha hω R0 hR0 A Csrc hA hCsrc
  · intro hpc hp2 hω δ hδ
    exact singular_step2_named_source hn p hpc hp2 T a ha hω δ hδ R0 hR0

end Wiener.Necessity
end
