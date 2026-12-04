/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.IntrinsicNecessitySummary
public import PParabolic.Boundary.Necessity.UpperMainSmallTailFixedFamilyWitness
public import PParabolic.Boundary.Necessity.UpperMainCumulativeWitness
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.PotentialTheory Wiener.LocalEnergy.Degenerate Wiener.LocalEnergy.Weak Wiener.Evolution Wiener.Evolution.Penalty Wiener.Replacement Wiener.LocalEnergy.Weak.Trace Wiener.LocalEnergy.Singular.Comparison
open scoped Topology ENNReal BigOperators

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


private theorem actual_step2_local_complement {n : ℕ} (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (Theta : Set (PParabolic.Space n × ℝ)) (R0 R b : ℝ) (hR : 0 < R)
    (N : ℕ) (h : ℝ) (hh : 0 < h) (χ U : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hχbound : ∀ i, N ≤ i → ∀ z, 0 ≤ χ i z ∧ χ i z ≤ h)
    (hcover : ∀ i, N ≤ i → ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      Thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ⊆ V ∧
      ∀ z ∈ V, χ i z = h)
    (hupper : ∀ j z, U j z ≤ h)
    (hlocal : let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
      (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
      let H : ℕ → ℝ := fun i => (i:ℝ)+1
      let Lref : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h b (H i)+3+(i:ℝ)
      ∀ i j z, z ∈ PParabolic.euclideanBall (Lref i) ×ˢ Iio (H i) →
        U j z = if z.2 ≤ b then 0 else
          (PParabolic.boundedBalayage p (PParabolic.Analysis.Comparison.continuationCylinder (Lref i) b) (f j) h z).toReal)
    (z : PParabolic.Space n × ℝ) (hz : z ∉ Theta) (hx : PParabolic.spatialLength z.1 ≤ R0)
    (ht : -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < z.2) (htb : b < z.2) (ht0 : z.2 < 0) :
    (⨆ j : ℕ, (U j z : EReal)) = (h : EReal) := by
  classical
  let H : ℕ → ℝ := fun i => (i:ℝ)+1
  let Lref : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R h b (H i)+3+(i:ℝ)
  obtain ⟨i,hi,hE⟩ := PParabolic.Boundary.Internal.Necessity.necessity_complement_dyadic_tail_cover Theta R0 N z hz hx ht ht0
  let j := i-N
  have hidx : N+j = i := Nat.add_sub_of_le hi
  obtain ⟨V,hV,hEV,hχV⟩ := hcover i hi
  have hzV : z ∈ V := hEV hE
  obtain ⟨k,hk⟩ := exists_nat_gt (max (PParabolic.spatialLength z.1) z.2)
  have hH : b < H k := by dsimp [H]; have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hbase := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p hp2 R h b (H k) hh.le hH.le
  have hxL : z.1 ∈ PParabolic.euclideanBall (Lref k) := by
    change PParabolic.spatialLength z.1 < Lref k
    have hkx := (le_max_left (PParabolic.spatialLength z.1) z.2).trans_lt hk
    dsimp [Lref]
    linarith
  have htH : z.2 < H k := by
    have hkt := (le_max_right (PParabolic.spatialLength z.1) z.2).trans_lt hk
    dsimp [H]
    linarith
  have hzQ : z ∈ PParabolic.euclideanBall (Lref k) ×ˢ Iio (H k) := ⟨hxL,htH⟩
  have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder (Lref k) b := ⟨hxL,htb⟩
  have hΩ : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) (Lref k) b) :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) (Lref k)).prod isOpen_Ioi
  let χshift : ℕ → PParabolic.Space n × ℝ → ℝ := fun k => χ (N+k)
  have hshift : ∀ k z, 0 ≤ χshift k z ∧ χshift k z ≤ h :=
    fun k z => hχbound (N+k) (Nat.le_add_right N k) z
  have hχV' : ∀ y ∈ V, χshift j y = h := by simpa only [χshift,hidx] using hχV
  have hbal := PParabolic.Boundary.Internal.Necessity.finite_max_potential_local_height p (PParabolic.Analysis.Comparison.continuationCylinder (Lref k) b) V hΩ hV h hh.le χshift hshift j hχV' z hzΩ hzV
  have hf : (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i) =
      (Finset.Icc 0 j).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le j⟩⟩ (fun i => χshift i) :=
    PParabolic.Boundary.Internal.Necessity.finite_max_tail_shift N j χ
  have hU : U j z = h := by
    rw [hlocal k j z hzQ, if_neg (not_le_of_gt htb)]
    dsimp only
    rw [hf, hbal]
    exact EReal.toReal_coe h
  apply le_antisymm
  · exact iSup_le fun j => EReal.coe_le_coe_iff.mpr (hupper j z)
  · apply le_iSup_of_le j
    exact EReal.coe_le_coe_iff.mpr hU.ge

private theorem necessity_intro_regular_small_interior_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let B := w.C * w.B₀
    let A := w.A
    let hA : 1 < A := w.body.2.2.2.2.2.1
    ∃ (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) →
    ∃ (N : ℕ) (_hN : 1 ≤ N) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    let Site := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)) (j : ℕ) =>
    ((F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n)
    let Outcome := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) =>
      let I := Finset.Icc N m
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0) ∧
      U (0,0) < h/4
    Summable q ∧
    Summable (fun j => q j - PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) ∧
    C * (∑' j : ℕ, q (j+N)) < h/4 ∧
    (∀ j, N ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j ∧ q j < a) ∧
    (∀ j, N ≤ j → r j ≤ a ^ ((p.val.val-2)/p.val.val) *
      (PParabolic.intrinsicTime j) ^ (1/p.val.val)) ∧
    ∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      (∀ j, N ≤ j → Site G O ψ θ hG hO j) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ j, N ≤ j →
        tsupport (ψ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
        tsupport (θ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
      (∀ m : ℕ, N ≤ m → Outcome G O ψ θ m) ∧
      ∃ (Usrc : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ),
        (∀ m, Usrc m (0,0) < h/4) ∧
        (∀ m, let I := Finset.Icc N m.val
          let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
          let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
          ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
            tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂+1)+3
              ∀ z, z.2 ≤ H → Usrc m z =
                (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
                  (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
        ∃ (R : ℝ) (Ustep : ℕ → PParabolic.Space n × ℝ → ℝ),
          0 < R ∧
          (∀ i, N ≤ i → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
            tsupport (θ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             Ustep j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) ∧
          (∀ U' : ℕ → PParabolic.Space n × ℝ → ℝ,
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             U' j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) → U' = Ustep) ∧
          (∀ j z, 0 ≤ Ustep j z ∧ Ustep j z ≤ h) ∧
          (∀ j z, Ustep j z ≤ Ustep (j+1) z) ∧
          (∀ j, Ustep j (0,0) = Usrc ⟨N+j,Nat.le_add_right N j⟩ (0,0)) ∧
          let W : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (Ustep j z : EReal)
          let u : PParabolic.Space n × ℝ → ℝ := fun z => (W z).toReal
          PParabolic.IsSuperparabolic p.val Set.univ W ∧ (∀ z, (u z : EReal) = W z) ∧ W (0,0) ≤ (h/4 : ℝ) ∧
          W (0,0) = PParabolic.pastEssLiminf Set.univ u ⟨(0,0),Set.mem_univ _⟩ ∧
          (∀ z, PParabolic.spatialLength z.1 ≤ R₀ → -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < z.2 → -6 < z.2 → z.2 < 0 → z ∉ T.theta → W z = (h:EReal)) ∧
          ∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 (0,0)) ∧
            ∀ k, x k ∈ T.theta ∧ (x k).2 < 0 ∧ u (x k) < h/2 := by
  classical
  intro L Cstar B A hA
  obtain ⟨C,hC,_hshape,hmain⟩ := PParabolic.Boundary.Internal.Necessity.upper_main_small_tail_fixed_family_of_witness hn p w
  refine ⟨C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ hω
  obtain ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,hsupport,hout⟩ :=
    hmain T hTL hTC a R₀ ha hR₀ hω
  have hex (m : {m : ℕ // N ≤ m}) : ∃ u : PParabolic.Space n × ℝ → ℝ,
      u (0,0) < (a/A)/4 ∧ u (0,0) ≤ C * ∑ j ∈ Finset.Icc N m.val, q j ∧
      let I := Finset.Icc N m.val
      let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
      let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
      ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
        tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
        tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
        ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂+1)+3
          ∀ z, z.2 ≤ H → u z =
            (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
              (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := by
    obtain ⟨R,b,t₁,t₂,hR,hbt,htt,htneg,hf,hg,V,u,hV,hzero,hpin,hupper,heq,hpower,hmax,hsmall⟩ := hout m.val m.property
    exact ⟨u,hsmall,hupper.trans_eq heq,R,b,t₁,t₂,hR,hbt,htt,htneg,hf,hg,fun H z hz => (hpin H z hz).2⟩
  choose Usrc hU using hex
  have hcover : ∀ j, N ≤ j →
      ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧
      (∀ z, 0 ≤ max (ψ j z) (θ j z) ∧ max (ψ j z) (θ j z) ≤ a/A) ∧
      ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
        T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
          Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) ⊆ V ∧
        ∀ z ∈ V, max (ψ j z) (θ j z) = a/A := by
    intro j hj
    have hs := hsite j hj
    dsimp only at hs
    obtain ⟨hgeo,hψ,hθ,_⟩ := hs
    obtain ⟨_hψc,_hψk,_hψs,hψb,Vψ,hVψ,hF,hψv⟩ := hψ
    obtain ⟨_hθc,_hθk,_hθs,hθb,Vθ,hVθ,hK,hθv⟩ := hθ
    refine ⟨_hψc,_hψk,_hθc,_hθk,?_,Vψ ∪ Vθ,hVψ.union hVθ,?_,?_⟩
    · intro z
      exact ⟨le_max_of_le_left (hψb z).1, max_le (hψb z).2 (hθb z).2⟩
    · intro z hz
      by_cases hzcore : PParabolic.spatialLength z.1 ≤ PParabolic.intrinsicRadius p.val j (q j) (hq j)
      · exact Or.inr (hK ⟨hz,hzcore⟩)
      · exact Or.inl (hF ⟨hz,le_of_not_ge hzcore⟩)
    · intro z hz
      rcases hz with hz | hz
      · have hp : ψ j z = a/A := hψv hz
        rw [hp, max_eq_left (hθb z).2]
      · have ht : θ j z = a/A := hθv hz
        rw [ht, max_eq_right (hψb z).2]
  have hsmall : ∀ m, Usrc m (0,0) < (a/A)/4 := fun m => (hU m).1
  have hpin : ∀ m, let I := Finset.Icc N m.val
      let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
      let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
      ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
        tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
        tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
        ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂+1)+3
          ∀ z, z.2 ≤ H → Usrc m z =
            (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
              (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1) := fun m => (hU m).2.2
  let h : ℝ := a/A
  have hh : 0 < h := div_pos ha (by linarith)
  obtain ⟨R,hR,hband⟩ := hsupport
  let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
  have hχbound : ∀ i, N ≤ i → ∀ z, 0 ≤ χ i z ∧ χ i z ≤ h := by
    intro i hi z
    exact (hcover i hi).2.2.2.2.1 z
  have hχdata : ∀ i, N ≤ i → Continuous (χ i) ∧ HasCompactSupport (χ i) ∧
      (∀ z, 0 ≤ χ i z ∧ χ i z ≤ h) ∧
      tsupport (χ i) ⊆ PParabolic.euclideanBall R ×ˢ Icc (-5) 0 := by
    intro i hi
    have hd := hcover i hi
    have hs := hband i hi
    have hcs : HasCompactSupport (χ i) := hd.2.1.sup hd.2.2.2.1
    have hsup : tsupport (χ i) ⊆ tsupport (ψ i) ∪ tsupport (θ i) := by
      change closure (Function.support (fun z => max (ψ i z) (θ i z))) ⊆ _
      simpa only [tsupport, closure_union, Pi.sup_apply] using closure_mono (Function.support_sup (ψ i) (θ i))
    refine ⟨hd.1.continuous.max hd.2.2.1.continuous,hcs,hχbound i hi,?_⟩
    intro z hz
    rcases hsup hz with hz | hz
    · have hz' := hs.1 hz
      exact ⟨hz'.1,hz'.2.1.le,hz'.2.2.le⟩
    · have hz' := hs.2 hz
      exact ⟨hz'.1,hz'.2.1.le,hz'.2.2.le⟩
  have h2 := (PParabolic.Boundary.Internal.Necessity.necessity_intro_step2_same_obstacles_source hn p.val (Or.inr p.property) N h hh.le χ hχbound).1
    p.property R (-6) (-5) hR (by norm_num) (by norm_num)
    (fun i hi => ⟨(hχdata i hi).1,(hχdata i hi).2.1,(hχdata i hi).2.2.2⟩)
  dsimp only at h2
  obtain ⟨Ustep,hlocal,hunique,hbound,hmono,hsuper,hlow,hupp,hreal,hindex,hindexreal⟩ := h2
  have hfiniteData := finite_max_actual_obstacle_data R h (-5) χ hχdata
  have heqOrigin : ∀ j, Ustep j (0,0) = Usrc ⟨N+j,Nat.le_add_right N j⟩ (0,0) := by
    intro j
    let m : {m : ℕ // N ≤ m} := ⟨N+j,Nat.le_add_right N j⟩
    let I := Finset.Icc N m.val
    have hI : I.Nonempty := ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,m.property⟩⟩
    let f : PParabolic.Space n × ℝ → ℝ := I.sup' hI ψ
    let g : PParabolic.Space n × ℝ → ℝ := I.sup' hI θ
    let F : PParabolic.Space n × ℝ → ℝ := I.sup' hI χ
    have hfg : max f g = F := PParabolic.Boundary.Internal.Necessity.restoration_paired_max_identity I hI ψ θ
    have hfd := hfiniteData j
    dsimp only at hfd
    have hFcont : Continuous F := hfd.1
    have hFcompact : HasCompactSupport F := hfd.2.1
    have hFbound : ∀ z, 0 ≤ F z ∧ F z ≤ h := hfd.2.2.1
    have hFuniform : tsupport F ⊆ PParabolic.euclideanBall R ×ˢ Icc (-5) 0 := hfd.2.2.2
    obtain ⟨Rm,b,t₁,t₂,hRm,hbt,htt,htneg,hf,hg,hsource⟩ := hpin m
    change tsupport (if hI' : I.Nonempty then I.sup' hI' ψ else 0) ⊆ _ at hf
    change tsupport (if hI' : I.Nonempty then I.sup' hI' θ else 0) ⊆ _ at hg
    rw [dif_pos hI] at hf hg
    change tsupport f ⊆ _ at hf
    change tsupport g ⊆ _ at hg
    have hR1 : 0 < 3*Rm := by linarith
    have hband1 : tsupport F ⊆ PParabolic.euclideanBall (3*Rm) ×ˢ Icc t₁ t₂ := by
      rw [← hfg]
      have hs : tsupport (max f g) ⊆ tsupport f ∪ tsupport g := by
        change closure (Function.support (fun z => max (f z) (g z))) ⊆ _
        simpa only [tsupport, closure_union, Pi.sup_apply] using closure_mono (Function.support_sup f g)
      exact hs.trans (union_subset hf hg)
    have hband2 : tsupport F ⊆ PParabolic.euclideanBall R ×ˢ Icc (-5) (max t₂ (-4)) := by
      intro z hz
      have h₁ := hband1 hz
      have h₂ := hFuniform hz
      exact ⟨h₂.1,h₂.2.1,h₁.2.2.trans (le_max_left _ _)⟩
    have htupper : max t₂ (-4) < 0 := max_lt htneg (by norm_num)
    have hss : (-5:ℝ) ≤ max t₂ (-4) := (by norm_num : (-5:ℝ) ≤ -4).trans (le_max_right _ _)
    have hsource' : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*Rm) h b (max H t₂+1)+3
      ∀ z, z.2 ≤ H → Usrc m z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) F (x,z.2)).toReal) z.1 := by
      have hs' := hsource
      change ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*Rm) h b (max H t₂+1)+3
        ∀ z, z.2 ≤ H → Usrc m z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
            (max (if hI' : I.Nonempty then I.sup' hI' ψ else 0)
              (if hI' : I.Nonempty then I.sup' hI' θ else 0)) (x,z.2)).toReal) z.1 at hs'
      simp only [dif_pos hI] at hs'
      change ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*Rm) h b (max H t₂+1)+3
        ∀ z, z.2 ≤ H → Usrc m z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1 at hs'
      simpa only [hfg] using hs' 
    let L₂ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) 1+3
    have hlocal' : ∀ z ∈ PParabolic.euclideanBall L₂ ×ˢ Iio (1:ℝ), Ustep j z =
        if z.2 ≤ (-6:ℝ) then 0 else (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ (-6)) F h z).toReal := by
      intro z hz
      have hlocal0 := hlocal 0 j
      simp only [Nat.cast_zero,zero_add,add_zero] at hlocal0
      simpa only [L₂,m,I,F] using hlocal0 z hz 
    have hcmp := PParabolic.Boundary.Internal.Necessity.source_finite_potential_eq_step2_at_origin hn p (3*Rm) R h b (-6) t₁ t₂ (-5) (max t₂ (-4))
      hR1 hR hbt (by norm_num) htt hss htneg htupper F (Usrc m) (Ustep j) hFcont hFcompact hFbound hband1 hband2 hsource' hlocal'
    exact hcmp.symm
  let W : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (Ustep j z : EReal)
  let u : PParabolic.Space n × ℝ → ℝ := fun z => (W z).toReal
  have hcoe (z : PParabolic.Space n × ℝ) : (u z : EReal) = W z :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top h) (hupp z))
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hlow z)))
  have hsuperu : PParabolic.IsSuperparabolic p.val Set.univ (fun z => (u z : EReal)) := by
    have heq : (fun z => (u z : EReal)) = W := funext hcoe
    rw [heq]
    exact hsuper
  have hbounded : ∃ M : ℝ, ∀ z ∈ (Set.univ : Set (PParabolic.Space n × ℝ)), |u z| ≤ M := by
    refine ⟨h,?_⟩
    intro z _
    have hlo : 0 ≤ u z := EReal.coe_le_coe_iff.mp (by rw [hcoe]; exact hlow z)
    have hhi : u z ≤ h := EReal.coe_le_coe_iff.mp (by rw [hcoe]; exact hupp z)
    simpa only [abs_of_nonneg hlo] using hhi
  have hcan := PParabolic.Boundary.Internal.Necessity.bounded_superparabolic_past_representative_display hn p.val (Or.inr p.property)
    Set.univ isOpen_univ u hsuperu hbounded ((0 : PParabolic.Space n), (0 : ℝ)) (Set.mem_univ _)
  have hsmallE : W (0,0) ≤ (h/4 : ℝ) := by
    apply iSup_le
    intro j
    apply EReal.coe_le_coe_iff.mpr
    rw [heqOrigin]
    exact (hsmall ⟨N+j,Nat.le_add_right N j⟩).le
  have hsmallU : u (0,0) ≤ h/4 := EReal.coe_le_coe_iff.mp (by rw [hcoe]; exact hsmallE)
  have hcover' : ∀ i, N ≤ i → ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
        Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ⊆ V ∧ ∀ z ∈ V, χ i z = h := by
    intro i hi
    obtain ⟨V,hV,hE,hχV⟩ := (hcover i hi).2.2.2.2.2
    refine ⟨V,hV,?_,hχV⟩
    intro z hz
    apply hE
    have hx : z.1 ∈ closure (PParabolic.euclideanBall R₀) := by
      rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀]
      exact hz.2.1
    exact ⟨hz.1,hx,by simpa [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime] using hz.2.2⟩
  have hcontact (z : PParabolic.Space n × ℝ) (hx : PParabolic.spatialLength z.1 ≤ R₀)
      (ht : -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < z.2) (htb : -6 < z.2) (ht0 : z.2 < 0)
      (hout : z ∉ T.theta) : W z = (h : EReal) :=
    actual_step2_local_complement p.val p.property T.theta R₀ R (-6) hR N h hh χ Ustep
      hχbound hcover' (fun j z => (hbound j z).2) hlocal z hout hx ht htb ht0
  let V : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R₀ ×ˢ Ioi (max (-6) (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)))
  have hV : IsOpen V := (PParabolic.Analysis.isOpen_euclideanBall R₀).prod isOpen_Ioi
  have hzV : ((0 : PParabolic.Space n),(0 : ℝ)) ∈ V := by
    constructor
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < R₀
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hR₀
    · have hs := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)
      change max (-6) (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) < (0:ℝ)
      exact max_lt (by norm_num) (by linarith)
  have hcontactReal (z : PParabolic.Space n × ℝ) (hz : z ∈ V) (ht : z.2 < 0) (hout : z ∉ T.theta) : u z = h := by
    apply EReal.coe_injective
    have ht1 := (le_max_right (-6) (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ))).trans_lt hz.2
    have ht2 := (le_max_left (-6) (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ))).trans_lt hz.2
    rw [hcoe, hcontact z (le_of_lt hz.1) ht1 ht2 ht hout]
  have hseq := PParabolic.Boundary.Internal.Necessity.past_canonical_interior_sequence u ((0 : PParabolic.Space n), (0 : ℝ)) T.theta V hV hzV h hh
    hcan hsmallU hcontactReal
  refine ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,⟨R,hR,hband⟩,hout,
    Usrc,hsmall,hpin,R,Ustep,hR,hband,hlocal,hunique,hbound,hmono,heqOrigin,hsuper,hcoe,hsmallE,(hcoe _).symm.trans hcan,?_,hseq⟩
  intro z hx ht htb ht0 houtside
  exact hcontact z hx ht htb ht0 houtside

private theorem necessity_regular_eventual_complement_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let B := w.C * w.B₀
    let A := w.A
    let hA : 1 < A := w.body.2.2.2.2.2.1
    ∃ (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) →
    ∃ (N : ℕ) (_hN : 1 ≤ N) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    let Site := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)) (j : ℕ) =>
    ((F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n)
    let Outcome := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) =>
      let I := Finset.Icc N m
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0) ∧
      U (0,0) < h/4
    Summable q ∧
    Summable (fun j => q j - PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) ∧
    C * (∑' j : ℕ, q (j+N)) < h/4 ∧
    (∀ j, N ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j ∧ q j < a) ∧
    (∀ j, N ≤ j → r j ≤ a ^ ((p.val.val-2)/p.val.val) *
      (PParabolic.intrinsicTime j) ^ (1/p.val.val)) ∧
    ∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      (∀ j, N ≤ j → Site G O ψ θ hG hO j) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ j, N ≤ j →
        tsupport (ψ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
        tsupport (θ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
      (∀ m : ℕ, N ≤ m → Outcome G O ψ θ m) ∧
      ∃ (Usrc : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ),
        (∀ m, Usrc m (0,0) < h/4) ∧
        (∀ m, let I := Finset.Icc N m.val
          let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
          let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
          ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
            tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂+1)+3
              ∀ z, z.2 ≤ H → Usrc m z =
                (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
                  (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
        ∃ (R : ℝ) (Ustep : ℕ → PParabolic.Space n × ℝ → ℝ),
          0 < R ∧
          (∀ i, N ≤ i → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
            tsupport (θ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             Ustep j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) ∧
          (∀ U' : ℕ → PParabolic.Space n × ℝ → ℝ,
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             U' j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) → U' = Ustep) ∧
          (∀ j z, 0 ≤ Ustep j z ∧ Ustep j z ≤ h) ∧
          (∀ j z, Ustep j z ≤ Ustep (j+1) z) ∧
          (∀ j, Ustep j (0,0) = Usrc ⟨N+j,Nat.le_add_right N j⟩ (0,0)) ∧
          let W : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (Ustep j z : EReal)
          let u : PParabolic.Space n × ℝ → ℝ := fun z => (W z).toReal
          PParabolic.IsSuperparabolic p.val Set.univ W ∧ (∀ z, (u z : EReal) = W z) ∧ W (0,0) ≤ (h/4 : ℝ) ∧
          W (0,0) = PParabolic.pastEssLiminf Set.univ u ⟨(0,0),Set.mem_univ _⟩ ∧
          (∀ z, PParabolic.spatialLength z.1 ≤ R₀ → -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < z.2 → -6 < z.2 → z.2 < 0 → z ∉ T.theta → W z = (h:EReal)) ∧
          (∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 (0,0)) ∧
            ∀ k, x k ∈ T.theta ∧ (x k).2 < 0 ∧ u (x k) < h/2) ∧
          (∀ z, z ∉ T.theta → PParabolic.spatialLength z.1 ≤ R₀ →
            -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < z.2 → z.2 < 0 →
            ∃ i : ℕ, N ≤ i ∧ z ∈ T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
              Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ∧
            ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧
              (∀ y ∈ V, max (ψ i y) (θ i y) = h) ∧
              (∀ m, i-N ≤ m → ∀ y ∈ V, Ustep m y = h ∧ W y = (h : EReal))) := by
  classical
  intro L Cstar B A hA
  obtain ⟨C,hC,hmain⟩ := necessity_intro_regular_small_interior_of_witness hn p w
  refine ⟨C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ hω
  obtain ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,hsupport,hout,
    Usrc,hsmall,hpin,R,Ustep,hR,hband,hlocal,hunique,hbound,hmono,heqOrigin,
    hsuper,hcoe,hsmallE,hcanonical,hcontact,hseq⟩ := hmain T hTL hTC a R₀ ha hR₀ hω
  refine ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,hsupport,hout,
    Usrc,hsmall,hpin,R,Ustep,hR,hband,hlocal,hunique,hbound,hmono,heqOrigin,
    hsuper,hcoe,hsmallE,hcanonical,hcontact,hseq,?_⟩
  let h : ℝ := a/A
  let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
  have hh : 0 < h := div_pos ha (by linarith)
  have hcover : ∀ i, N ≤ i → ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
        Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ⊆ V ∧ ∀ z ∈ V, χ i z = h := by
    intro j hj
    have hs := hsite j hj
    dsimp only at hs
    obtain ⟨hgeo,hψ,hθ,_⟩ := hs
    obtain ⟨_hψc,_hψk,_hψs,hψb,Vψ,hVψ,hF,hψv⟩ := hψ
    obtain ⟨_hθc,_hθk,_hθs,hθb,Vθ,hVθ,hK,hθv⟩ := hθ
    refine ⟨Vψ ∪ Vθ,hVψ.union hVθ,?_,?_⟩
    · intro z hz
      have hzE : z ∈ T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
          Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) := by
        have hx : z.1 ∈ closure (PParabolic.euclideanBall R₀) := by
          rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R₀ hR₀]
          exact hz.2.1
        exact ⟨hz.1,hx,by simpa [PParabolic.intrinsicTime,PParabolic.Capacity.Necessity.dyadicTime] using hz.2.2⟩
      by_cases hzcore : PParabolic.spatialLength z.1 ≤ PParabolic.intrinsicRadius p.val j (q j) (hq j)
      · exact Or.inr (hK ⟨hzE,hzcore⟩)
      · exact Or.inl (hF ⟨hzE,le_of_not_ge hzcore⟩)
    · intro z hz
      rcases hz with hz | hz
      · have hp : ψ j z = a/A := hψv hz
        change max (ψ j z) (θ j z) = a/A
        rw [hp, max_eq_left (hθb z).2]
      · have ht : θ j z = a/A := hθv hz
        change max (ψ j z) (θ j z) = a/A
        rw [ht, max_eq_right (hψb z).2]
  have hχbound : ∀ i, N ≤ i → ∀ z, 0 ≤ χ i z ∧ χ i z ≤ h := by
    intro j hj z
    have hs := hsite j hj
    dsimp only at hs
    obtain ⟨_,hψ,hθ,_⟩ := hs
    have hbψ := hψ.2.2.2.1 z
    have hbθ := hθ.2.2.2.1 z
    exact ⟨le_max_of_le_left hbψ.1, max_le hbψ.2 hbθ.2⟩
  intro z hz hx ht ht0
  have hsle : PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ≤ 1 := by
    unfold PParabolic.Capacity.Necessity.dyadicTime
    have hnneg : -((N : ℤ) : ℝ) ≤ 0 := neg_nonpos.mpr (by positivity)
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hnneg
  have htb : (-6:ℝ) < z.2 := by linarith
  exact PParabolic.Boundary.Internal.Necessity.actual_step2_eventual_complement_contact p.val p.property T.theta R₀ R (-6) hR N h hh χ Ustep
    hχbound hcover (fun j y => (hbound j y).2) hlocal z hz hx ht htb ht0

private theorem source_window_boundary {n : ℕ} {p : PParabolic.Exponent}
    (Θ Q : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (U : PParabolic.Space n × ℝ → EReal) (hU : PParabolic.IsSuperparabolic p Q U)
    (hsub : PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ ⊆ Q) (h R s : ℝ) (hR : 0 < R)
    (hcontact : ∀ ξ, ξ ∉ Θ → PParabolic.spatialLength ξ.1 ≤ R → -2*s < ξ.2 → ξ.2 < 0 →
      ξ ∈ Q ∧ U ξ = (h:EReal)) :
    ∀ ξ ∈ frontier Θ, ξ ∈ PParabolic.euclideanBall (R/2) ×ˢ Ioo (-2*s) (2*s) → ξ.2 < 0 →
      (h:EReal) ≤ Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) := by
  intro ξ hξ hξW hξt
  have hnot : ξ ∉ Θ := by
    intro hmem
    rw [frontier, hΘ.interior_eq] at hξ
    exact hξ.2 hmem
  have hsp : PParabolic.spatialLength ξ.1 ≤ R := by
    have hlt : PParabolic.spatialLength ξ.1 < R/2 := hξW.1
    linarith
  obtain ⟨hξQ,heq⟩ := hcontact ξ hnot hsp hξW.2.1 hξt
  have hlsc := (hU.1 ξ hξQ).mono hsub
  simpa only [heq] using lowerSemicontinuousWithinAt_iff_le_liminf.mp hlsc


theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_regular_perron_of_witness {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p) :
    let L := w.L
    let Cstar := w.Cstar
    let B := w.C * w.B₀
    let A := w.A
    let hA : 1 < A := w.body.2.2.2.2.2.1
    ∃ (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) →
    ∃ (N : ℕ) (_hN : 1 ≤ N) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    let Site := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)) (j : ℕ) =>
    ((F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n)
    let Outcome := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) =>
      let I := Finset.Icc N m
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0) ∧
      U (0,0) < h/4
    Summable q ∧
    Summable (fun j => q j - PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) ∧
    C * (∑' j : ℕ, q (j+N)) < h/4 ∧
    (∀ j, N ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j ∧ q j < a) ∧
    (∀ j, N ≤ j → r j ≤ a ^ ((p.val.val-2)/p.val.val) *
      (PParabolic.intrinsicTime j) ^ (1/p.val.val)) ∧
    ∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      (∀ j, N ≤ j → Site G O ψ θ hG hO j) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ j, N ≤ j →
        tsupport (ψ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
        tsupport (θ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
      (∀ m : ℕ, N ≤ m → Outcome G O ψ θ m) ∧
      ∃ (Usrc : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ),
        (∀ m, Usrc m (0,0) < h/4) ∧
        (∀ m, let I := Finset.Icc N m.val
          let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
          let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
          ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
            tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂+1)+3
              ∀ z, z.2 ≤ H → Usrc m z =
                (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
                  (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
        ∃ (R : ℝ) (Ustep : ℕ → PParabolic.Space n × ℝ → ℝ),
          0 < R ∧
          (∀ i, N ≤ i → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
            tsupport (θ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             Ustep j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) ∧
          (∀ U' : ℕ → PParabolic.Space n × ℝ → ℝ,
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             U' j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) → U' = Ustep) ∧
          (∀ j z, 0 ≤ Ustep j z ∧ Ustep j z ≤ h) ∧
          (∀ j z, Ustep j z ≤ Ustep (j+1) z) ∧
          (∀ j, Ustep j (0,0) = Usrc ⟨N+j,Nat.le_add_right N j⟩ (0,0)) ∧
          let W : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (Ustep j z : EReal)
          let u : PParabolic.Space n × ℝ → ℝ := fun z => (W z).toReal
          PParabolic.IsSuperparabolic p.val Set.univ W ∧ (∀ z, (u z : EReal) = W z) ∧ W (0,0) ≤ (h/4 : ℝ) ∧
          W (0,0) = PParabolic.pastEssLiminf Set.univ u ⟨(0,0),Set.mem_univ _⟩ ∧
          (∀ z, PParabolic.spatialLength z.1 ≤ R₀ → -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < z.2 → -6 < z.2 → z.2 < 0 → z ∉ T.theta → W z = (h:EReal)) ∧
          (∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 (0,0)) ∧
            ∀ k, x k ∈ T.theta ∧ (x k).2 < 0 ∧ u (x k) < h/2) ∧
          (∀ z, z ∉ T.theta → PParabolic.spatialLength z.1 ≤ R₀ →
            -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < z.2 → z.2 < 0 →
            ∃ i : ℕ, N ≤ i ∧ z ∈ T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
              Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ∧
            ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧
              (∀ y ∈ V, max (ψ i y) (θ i y) = h) ∧
              (∀ m, i-N ≤ m → ∀ y ∈ V, Ustep m y = h ∧ W y = (h : EReal))) ∧
          (∀ ξ ∈ frontier T.theta, ξ ∈ PParabolic.euclideanBall (R₀/2) ×ˢ
            Ioo (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) (2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) → ξ.2 < 0 →
            (h:EReal) ≤ Filter.liminf W (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta] ξ)) ∧
          h/2 < h ∧
          (∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 (0,0)) ∧
            (∀ k, x k ∈ T.theta ∧ (x k).2 < 0 ∧ W (x k) < ((h/2:ℝ):EReal)) ∧
            Filter.limsup (fun k => W (x k)) atTop ≤ ((h/2:ℝ):EReal)) ∧
          ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩ := by
  classical
  intro L Cstar B A hA
  obtain ⟨C,hC,hmain⟩ := Wiener.Necessity.necessity_regular_eventual_complement_of_witness hn p w
  refine ⟨C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ hω
  obtain ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,hsupport,hout,
    Usrc,hsmall,hpin,R,Ustep,hR,hband,hlocal,hunique,hbound,hmono,heqOrigin,
    hsuper,hcoe,hsmallE,hcanonical,hcontact,hseq,hlocalcontact⟩ := hmain T hTL hTC a R₀ ha hR₀ hω
  obtain ⟨x,hxlim,hx⟩ := hseq
  let W : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (Ustep j z : EReal)
  have hh : 0 < a/A := div_pos ha (by linarith)
  have hnonneg : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta, (0:EReal) ≤ W z := by
    intro z _
    exact (EReal.coe_nonneg.mpr (hbound 0 z).1).trans (le_iSup (fun j => (Ustep j z : EReal)) 0)
  have hupper : ∃ M : ℝ, ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta, W z ≤ (M:EReal) := by
    refine ⟨a/A,?_⟩
    intro z _
    exact iSup_le fun j => EReal.coe_le_coe_iff.mpr (hbound j z).2
  have hbd : ∀ ξ, ξ ∉ T.theta → PParabolic.spatialLength ξ.1 ≤ R₀ →
      -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < ξ.2 → ξ.2 < 0 → ξ ∈ (Set.univ : Set (PParabolic.Space n × ℝ)) ∧ W ξ = ((a/A):EReal) := by
    intro ξ hξ hξR hξt hξ0
    obtain ⟨i,hi,hmem,V,hV,hξV,hψ,hval⟩ := hlocalcontact ξ hξ hξR hξt hξ0
    exact ⟨Set.mem_univ ξ,(hval (i-N) le_rfl ξ hξV).2⟩
  have hxneg : ∀ k, x k ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta := by
    intro k
    exact ⟨(hx k).1,(hx k).2.1⟩
  have hxsmall : ∀ k, W (x k) < (((a/A)/2:ℝ):EReal) := by
    intro k
    have heq : ((W (x k)).toReal : EReal) = W (x k) := by simpa [W] using hcoe (x k)
    rw [← heq]
    exact EReal.coe_lt_coe_iff.mpr (hx k).2.2
  have hpResult := PParabolic.Boundary.Internal.Necessity.perron_on_source_window hn p.val (Or.inr p.property) T.theta Set.univ T.isOpen T.isBounded
    T.zero_mem_frontier W hsuper (Set.subset_univ _) hnonneg hupper (a/A) R₀ (PParabolic.Capacity.Necessity.dyadicTime (N:ℤ))
    hh hR₀ (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)) hbd x hxneg hxlim hxsmall
  have hboundary := Wiener.Necessity.source_window_boundary T.theta Set.univ T.isOpen W hsuper (Set.subset_univ _)
    (a/A) R₀ (PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) hR₀ hbd
  refine ⟨N,hN,q,hq,hqs,hdiff,hbudget,hstrict,hrad,G,O,ψ,θ,hG,hO,hsite,hsupport,hout,
    Usrc,hsmall,hpin,R,Ustep,hR,hband,hlocal,hunique,hbound,hmono,heqOrigin,
    hsuper,hcoe,hsmallE,hcanonical,hcontact,⟨x,hxlim,hx⟩,hlocalcontact,hboundary,by linarith,
    ⟨x,hxlim,?_,hpResult.1⟩,hpResult.2⟩
  intro k
  exact ⟨(hx k).1,(hx k).2.1,hxsmall k⟩



/-- The necessity construction with the cumulative estimate at its actual height. -/
private theorem necessity_intro_summary_same_waiting_witness {n : ℕ} (hn : 2 ≤ n) :
  (∀ p : {p : PParabolic.Exponent // 2 < p.val},
    ∃ w : PParabolic.Boundary.Internal.Necessity.RemainderWaitingWitness hn p,
    (    let L := w.L
    let Cstar := w.Cstar
    ∃ (C : ℝ) (_hC : 0 < C),
    (∃ C₀ : ℝ, 0 < C₀ ∧ C = max (C₀ * (2*w.Cstar)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val))) 1) ∧
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
    let I := Finset.Icc N m
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ hK : IsCompact (⋃ j ∈ I, E j),
      Nonempty (PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/w.A) hK
        (div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1))) ∧
      ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/w.A) hK
        (div_pos ha (lt_trans zero_lt_one w.body.2.2.2.2.2.1)),
      F.potential 0 (0,0) ≤ min (a/w.A)
        (C * ∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j)) ∧
    (    let L := w.L
    let Cstar := w.Cstar
    let B := w.C * w.B₀
    let A := w.A
    let hA : 1 < A := w.body.2.2.2.2.2.1
    ∃ (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    Summable (fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) →
    ∃ (N : ℕ) (_hN : 1 ≤ N) (q : ℕ → ℝ) (hq : ∀ j, 0 < q j),
    let h := a/A
    let r : ℕ → ℝ := fun j => PParabolic.intrinsicRadius p.val j (q j) (hq j)
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    let F := fun j => PParabolic.Capacity.Internal.Necessity.outerRemainder (E j) (r j)
    let K := fun j => PParabolic.Capacity.Internal.Necessity.innerCore (E j) (r j)
    let d := fun j => PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j (q j) (hq j)
    let Site := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)) (j : ℕ) =>
    ((F j ⊆ interior (G j) ∧ K j ⊆ interior (O j) ∧
       G j ⊆ PParabolic.euclideanBall (3*R₀) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       O j ⊆ PParabolic.euclideanBall (2*r j) ×ˢ Icc (-9*PParabolic.intrinsicTime j/2) (-3*PParabolic.intrinsicTime j/2) ∧
       ∃ e : ℝ, 0 < e ∧ ∀ z ∈ G j, e ≤ PParabolic.spatialLength z.1) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ G j ∧
       (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ F j ⊆ V ∧ EqOn (ψ j) (fun _ => h) V) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (θ j) ∧ HasCompactSupport (θ j) ∧ tsupport (θ j) ⊆ O j ∧
       (∀ z, 0 ≤ θ j z ∧ θ j z ≤ h) ∧
       ∃ V, IsOpen V ∧ K j ⊆ V ∧ EqOn (θ j) (fun _ => h) V) ∧
      (∀ R : ℝ, 0 < R →
        PParabolic.wholeSpaceCapacity hn p (G j ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) a
          ((hG j).inter_right (isClosed_closure.prod isClosed_univ)) ha ≤
          ENNReal.ofReal (B * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val.val) *
            (PParabolic.intrinsicTime j)^(-PParabolic.Capacity.Internal.Necessity.growthDelta p.val.val))) ∧
      ∃ hOQ : O j ⊆ PParabolic.Capacity.cylinder (d j),
        let dO : PParabolic.CapacityDatum n := {d j with compactSet := O j, isCompact := hO j, subset := hOQ}
        (PParabolic.wholeSpaceCapacity hn p (O j) h (hO j) (div_pos ha (by linarith))).toReal ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ∧
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dO).toReal ≤
          2*Cstar * q j * (r j)^n)
    let Outcome := fun (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) =>
      let I := Finset.Icc N m
    let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
    let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
    ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
      tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
    ∃ V U : PParabolic.Space n × ℝ → ℝ,
      V (0,0) = 0 ∧
      (∀ z, z.2 ≤ b → V z = 0 ∧ U z = 0) ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H →
          V z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) f (x,z.2)).toReal) z.1) ∧
          U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
      U (0,0) ≤ C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) ∧
      (C * ∑ j ∈ I,
        (q j * (r j)^n)^(p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
          (PParabolic.intrinsicTime j)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val))) = C * ∑ j ∈ I, q j ∧
      (∀ j ∈ I, q j * (r j)^n =
        (q j)^(((n:ℝ)*(p.val.val-2)+p.val.val)/p.val.val) *
          (PParabolic.intrinsicTime j)^((n:ℝ)/p.val.val)) ∧
      max f g = (if hI : I.Nonempty then I.sup' hI (fun j => max (ψ j) (θ j)) else 0) ∧
      U (0,0) < h/4
    Summable q ∧
    Summable (fun j => q j - PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) ∧
    C * (∑' j : ℕ, q (j+N)) < h/4 ∧
    (∀ j, N ≤ j → PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j ∧ q j < a) ∧
    (∀ j, N ≤ j → r j ≤ a ^ ((p.val.val-2)/p.val.val) *
      (PParabolic.intrinsicTime j) ^ (1/p.val.val)) ∧
    ∃ (G O : ℕ → Set (PParabolic.Space n × ℝ)) (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hG : ∀ j, IsCompact (G j)) (hO : ∀ j, IsCompact (O j)),
      (∀ j, N ≤ j → Site G O ψ θ hG hO j) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ j, N ≤ j →
        tsupport (ψ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
        tsupport (θ j) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
      (∀ m : ℕ, N ≤ m → Outcome G O ψ θ m) ∧
      ∃ (Usrc : {m : ℕ // N ≤ m} → PParabolic.Space n × ℝ → ℝ),
        (∀ m, Usrc m (0,0) < h/4) ∧
        (∀ m, let I := Finset.Icc N m.val
          let f : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI ψ else 0
          let g : PParabolic.Space n × ℝ → ℝ := if hI : I.Nonempty then I.sup' hI θ else 0
          ∃ R b t₁ t₂ : ℝ, R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
            tsupport f ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            tsupport g ⊆ PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ ∧
            ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) h b (max H t₂+1)+3
              ∀ z, z.2 ≤ H → Usrc m z =
                (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
                  (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) (max f g) (x,z.2)).toReal) z.1)) ∧
        ∃ (R : ℝ) (Ustep : ℕ → PParabolic.Space n × ℝ → ℝ),
          0 < R ∧
          (∀ i, N ≤ i → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0 ∧
            tsupport (θ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo (-5) 0) ∧
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             Ustep j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) ∧
          (∀ U' : ℕ → PParabolic.Space n × ℝ → ℝ,
          (let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => max (ψ i) (θ i)
           let f : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
             (Finset.Icc N (N+j)).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_add_right N j⟩⟩ (fun i => χ i)
           let H : ℕ → ℝ := fun i => (i:ℝ)+1
           let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h (-6) (H i)+3+(i:ℝ)
           ∀ i j z, z ∈ PParabolic.euclideanBall (L i) ×ˢ Iio (H i) →
             U' j z = if z.2 ≤ (-6:ℝ) then 0 else
               (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) (-6)) (f j) h z).toReal) → U' = Ustep) ∧
          (∀ j z, 0 ≤ Ustep j z ∧ Ustep j z ≤ h) ∧
          (∀ j z, Ustep j z ≤ Ustep (j+1) z) ∧
          (∀ j, Ustep j (0,0) = Usrc ⟨N+j,Nat.le_add_right N j⟩ (0,0)) ∧
          let W : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, (Ustep j z : EReal)
          let u : PParabolic.Space n × ℝ → ℝ := fun z => (W z).toReal
          PParabolic.IsSuperparabolic p.val Set.univ W ∧ (∀ z, (u z : EReal) = W z) ∧ W (0,0) ≤ (h/4 : ℝ) ∧
          W (0,0) = PParabolic.pastEssLiminf Set.univ u ⟨(0,0),Set.mem_univ _⟩ ∧
          (∀ z, PParabolic.spatialLength z.1 ≤ R₀ → -2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) < z.2 → -6 < z.2 → z.2 < 0 → z ∉ T.theta → W z = (h:EReal)) ∧
          (∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 (0,0)) ∧
            ∀ k, x k ∈ T.theta ∧ (x k).2 < 0 ∧ u (x k) < h/2) ∧
          (∀ z, z ∉ T.theta → PParabolic.spatialLength z.1 ≤ R₀ →
            -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < z.2 → z.2 < 0 →
            ∃ i : ℕ, N ≤ i ∧ z ∈ T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R₀} ×ˢ
              Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ∧
            ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧
              (∀ y ∈ V, max (ψ i y) (θ i y) = h) ∧
              (∀ m, i-N ≤ m → ∀ y ∈ V, Ustep m y = h ∧ W y = (h : EReal))) ∧
          (∀ ξ ∈ frontier T.theta, ξ ∈ PParabolic.euclideanBall (R₀/2) ×ˢ
            Ioo (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) (2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) → ξ.2 < 0 →
            (h:EReal) ≤ Filter.liminf W (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta] ξ)) ∧
          h/2 < h ∧
          (∃ x : ℕ → PParabolic.Space n × ℝ, Tendsto x atTop (𝓝 (0,0)) ∧
            (∀ k, x k ∈ T.theta ∧ (x k).2 < 0 ∧ W (x k) < ((h/2:ℝ):EReal)) ∧
            Filter.limsup (fun k => W (x k)) atTop ≤ ((h/2:ℝ):EReal)) ∧
          ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p.val T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩)) ∧
  (∀ (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2),
    (    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    let ε : ℝ := 1/4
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
        Tendsto z atTop (𝓝 (0,0)) ∧
      (∀ x, x ∉ T.theta → PParabolic.spatialLength x.1 ≤ R0 →
        -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < x.2 → x.2 < 0 →
        ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ Q ∧
          ∀ y ∈ W, Ulim y = (a : EReal)) ∧
      ∃ (ψ' : ℕ → PParabolic.Space n × ℝ → ℝ) (U' : ℕ → PParabolic.Space n × ℝ → ℝ)
        (V : PParabolic.Space n × ℝ → EReal), ψ' = ψ ∧ U' = U ∧ V = Ulim ∧
        PParabolic.IsSuperparabolic p Q V ∧
        (∀ y ∈ Q, (0 : EReal) ≤ V y ∧ V y ≤ (a : EReal)) ∧
      (∀ x, x ∉ T.theta → PParabolic.spatialLength x.1 ≤ R0 →
        -2 * PParabolic.Capacity.Necessity.dyadicTime (N : ℤ) < x.2 → x.2 < 0 →
        ∃ i : ℕ, N ≤ i ∧
          x ∈ T.thetaᶜ ∩ ({y : PParabolic.Space n | PParabolic.spatialLength y ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ))) ∧
          ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ Q ∧
          (∀ y ∈ W, ψ (i-N) y = a) ∧
          (∀ m, i-N ≤ m → ∀ y ∈ W, U m y = a ∧ Ulim y = (a : EReal))) ∧
      (∀ ξ ∈ frontier T.theta, ξ ∈ PParabolic.euclideanBall (R0/2) ×ˢ
        Ioo (-2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) (2*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) → ξ.2 < 0 →
        (a:EReal) ≤ Filter.liminf Ulim (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart T.theta] ξ)) ∧
      a/2 < a ∧
      (∃ w : ℕ → PParabolic.Space n × ℝ, Tendsto w atTop (𝓝 (0,0)) ∧
        (∀ k, w k ∈ T.theta ∧ (w k).2 < 0 ∧ Ulim (w k) < ((a/2:ℝ):EReal)) ∧
        Filter.limsup (fun k => Ulim (w k)) atTop ≤ ((a/2:ℝ):EReal)) ∧
      ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p T.theta ⟨((0:PParabolic.Space n),(0:ℝ)),T.zero_mem_frontier⟩)) := by
  constructor
  · intro p
    obtain ⟨w⟩ := (PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p).witness_exists hn p
    exact ⟨w, PParabolic.Boundary.Internal.Necessity.upper_main_cumulative_source_of_witness hn p w,
      PParabolic.Boundary.Internal.Necessity.necessity_regular_perron_of_witness hn p w⟩
  · intro p hpc hp2
    exact PParabolic.Boundary.Internal.Necessity.necessity_singular_perron_source hn p hpc hp2

end Wiener.Necessity
end
