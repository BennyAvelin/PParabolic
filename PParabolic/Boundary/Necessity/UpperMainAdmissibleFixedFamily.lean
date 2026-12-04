/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.SameObstacleFiniteSupremum
public import PParabolic.Boundary.Necessity.UpperMainSmallTailFixedFamily
public import PParabolic.Boundary.Necessity.UpperMainCompactComparison
public import PParabolic.Boundary.Necessity.UpperMainCumulative
public import PParabolic.Boundary.Necessity.ContinuousObstacleWholeSpaceAnyBall
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.Sufficiency Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped ENNReal
open scoped Topology

/-- A continuous obstacle supported in a bounded time interval has a unique
globally superparabolic zero-past potential whose values agree with its
finite-cylinder reductions. -/
private theorem continuous_obstacle_whole_space_superparabolic {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R b t₁ h : ℝ)
    (hR : 0 < R) (hbt : b < t₁) (ht₁ : t₁ ≤ 0) (hh : 0 ≤ h)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ h)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0) :
    let H : ℕ → ℝ := fun i => (i : ℝ)+1
    let L : ℕ → ℝ := fun i => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h b (H i)+3+(i:ℝ)
    let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun i => PParabolic.euclideanBall (L i) ×ˢ Iio (H i)
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ i z, z ∈ Q i → U z = if z.2 ≤ b then 0 else
        (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) b) ψ h z).toReal) ∧
      (∀ W : PParabolic.Space n × ℝ → ℝ,
        (∀ i z, z ∈ Q i → W z = if z.2 ≤ b then 0 else
          (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder (L i) b) ψ h z).toReal) → W = U) ∧
      (∀ z, 0 ≤ U z ∧ U z ≤ h) ∧
      PParabolic.IsSuperparabolic p.val Set.univ (fun z => (U z : EReal)) := by
  classical
  dsimp only
  have hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val.val ∧ p.val.val < 2) ∨ 2 < p.val.val := Or.inr p.property
  have hs := (PParabolic.Boundary.Internal.Necessity.necessity_intro_step2_same_obstacles_source hn p.val hp 0 h hh (fun _ => ψ)
    (fun _ _ => hψb)).1 p.property R b t₁ hR hbt ht₁ (fun _ _ => ⟨hψ,hcψ,hψs⟩)
  dsimp only at hs
  obtain ⟨U,hpin,hunique,hbounds,_hmono,hsuper,_hlo,_hhi,_hrest⟩ := hs
  have hobs (k : ℕ) :
      (Finset.Icc 0 (0+k)).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right 0 k⟩⟩
        (fun _ => ψ) = ψ := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun _ _ => le_rfl)
    · exact Finset.le_sup' (fun _ => ψ) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right 0 k⟩)
  have hconst (j : ℕ) (z : PParabolic.Space n × ℝ) : U j z = U 0 z := by
    have heq : (fun _ : ℕ => U 0) = U := by
      apply hunique
      intro i k z hz
      have h := hpin i 0 z hz
      simpa only [hobs] using h
    exact (congrFun (congrFun heq j) z).symm
  refine ⟨U 0, ?_, ?_, hbounds 0, ?_⟩
  · intro i z hz
    simpa only [hobs] using hpin i 0 z hz
  · intro W hW
    have heq : (fun _ : ℕ => W) = U := by
      apply hunique
      intro i j z hz
      simpa only [hobs] using hW i z hz
    exact congrFun heq 0
  · have heq : (fun z => ⨆ j : ℕ, (U j z : EReal)) = (fun z => (U 0 z : EReal)) := by
      funext z
      simp only [hconst, iSup_const]
    rw [← heq]
    exact hsuper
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

/-- Assuming `U` agrees with the finite-cylinder reductions (`hpin`), it is
bounded by the obstacle height and is globally superparabolic. -/
private theorem pinned_continuous_obstacle_whole_space_superparabolic {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R b t₁ t₂ h : ℝ)
    (hR : 0 < R) (hbt : b < t₁) (htt : t₁ ≤ t₂) (ht₂ : t₂ ≤ 0) (hh : 0 ≤ h)
    (ψ U : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ h)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hpin : ∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h b (max T t₂+1)+3
      ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) :
    (∀ z, 0 ≤ U z ∧ U z ≤ h) ∧ PParabolic.IsSuperparabolic p.val Set.univ (fun z => (U z : EReal)) := by
  classical
  have hs0 : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ 0 := by
    intro z hz
    have hv := hψs hz
    exact ⟨hv.1,hv.2.1,hv.2.2.trans ht₂⟩
  obtain ⟨V,hVpin,huniq,hbounds,hsuper⟩ :=
    continuous_obstacle_whole_space_superparabolic hn p R b t₁ h hR hbt (htt.trans ht₂) hh ψ hψ hcψ hψb hs0
  dsimp only at hVpin huniq
  have hUpin (i : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.euclideanBall (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h b ((i:ℝ)+1)+3+(i:ℝ)) ×ˢ Iio ((i:ℝ)+1)) :
      U z = if z.2 ≤ b then 0 else (PParabolic.boundedBalayage p.val
        (PParabolic.Analysis.Comparison.continuationCylinder (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h b ((i:ℝ)+1)+3+(i:ℝ)) b) ψ h z).toReal := by
    let T : ℝ := (i:ℝ)+1
    let L₁ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h b (max T t₂+1)+3
    let L₂ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h b T+3+(i:ℝ)
    have hTpos : 0 < T := by dsimp [T]; positivity
    have ht₂T : t₂ < T := ht₂.trans_lt hTpos
    have hL₁ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h b T + 2 < L₁ := by
      have hm := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property R h b hh (show T ≤ max T t₂ + 1 by linarith [le_max_left T t₂])
      dsimp [L₁]
      linarith
    have hL₂ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R h b T + 2 < L₂ := by
      dsimp [L₂]
      have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have hbT : b < T := (hbt.trans_le (htt.trans ht₂)).trans hTpos
    have hbase := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R h b T hh hbT.le
    have hL₂pos : 0 < L₂ := by dsimp [L₂]; have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith
    have hsupport : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder L₂ b := by
      intro y hy
      have hy' := hψs hy
      have hRL : R ≤ L₂ := by dsimp [L₂]; have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith
      exact ⟨hy'.1.trans_le hRL,hbt.trans_le hy'.2.1⟩
    have hcont := PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p.val (Or.inr p.property)
      L₂ b h hL₂pos hh ψ hψ hcψ hsupport hψb
    obtain ⟨v,hv⟩ := hcont
    have hred := hv.2.2.2.2.2.2.2.2.2.2.1
    have hopen : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) L₂ b) := (PParabolic.Analysis.isOpen_euclideanBall L₂).prod isOpen_Ioi
    have hbounded := bounded_balayage_source_reduction_identity p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b)
      hopen ψ h hh (fun y _ => hψb y)
    have hp := hpin T z (by exact (show z.2 < T from hz.2).le)
    change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L₁).indicator
      (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₁ b) ψ (x,z.2)).toReal) z.1 at hp
    by_cases hzb : z.2 ≤ b
    · simpa only [if_pos hzb] using hp
    · have hzbt : b < z.2 := lt_of_not_ge hzb
      have hzL₂ : z.1 ∈ PParabolic.euclideanBall L₂ := hz.1
      have hzD : z ∈ PParabolic.Analysis.Comparison.continuationCylinder L₂ b := ⟨hzL₂,hzbt⟩
      have he := (hbounded z hzD).trans ((hred z hzD).2)
      have hredE := (hred z hzD).1
      have hreal : (PParabolic.boundedBalayage p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b) ψ h z).toReal =
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b) ψ z).toReal := by rw [he,hredE]
      have heq := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_any_stabilizing_balls_potential_agree hn p R L₁ L₂ h b t₁ t₂ T
        hR hbt htt ht₂T hL₁ hL₂ ψ hψ hψb hψs z.2 ⟨hzbt,hz.2⟩
      rw [if_neg hzb] at hp ⊢
      rw [hp]
      calc
        _ = (PParabolic.euclideanBall L₂).indicator (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L₂ b) ψ (x,z.2)).toReal) z.1 := congrFun heq z.1
        _ = _ := by rw [indicator_of_mem hzL₂]; exact hreal.symm
  have heq : U = V := huniq U hUpin
  rw [heq]
  exact ⟨hbounds,hsuper⟩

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


/-- Assuming `U` agrees with the finite-cylinder reductions (`hpin`), its values
lie between zero and the obstacle height. -/
private theorem pinned_obstacle_height_bounds {n : ℕ} (p : PParabolic.Exponent)
    (R b t₂ h : ℝ) (hh : 0 ≤ h) (ψ U : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ h)
    (hpin : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (3*R) h b (max H t₂ + 1) + 3
      ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1)) :
    ∀ z, 0 ≤ U z ∧ U z ≤ h := by
  intro z
  let H := z.2
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p (3*R) h b (max H t₂ + 1) + 3
  have hp := hpin H z le_rfl
  change U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
    (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) at hp
  by_cases ht : z.2 ≤ b
  · rw [if_pos ht] at hp
    rw [hp]
    exact ⟨le_rfl,hh⟩
  · rw [if_neg ht] at hp
    by_cases hx : z.1 ∈ PParabolic.euclideanBall L
    · rw [indicator_of_mem hx] at hp
      let D := PParabolic.Analysis.Comparison.continuationCylinder (n := n) L b
      have hz : z ∈ D := ⟨hx,lt_of_not_ge ht⟩
      have hD : IsOpen D := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioi
      have hlo : (0 : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p D ψ z := by
        apply le_iInf
        intro v
        exact (v.property.2 z hz).1
      have hhi : PParabolic.Supersolutions.Comparison.pointwiseReduction p D ψ z ≤ (h : EReal) := by
        have hc := PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p D hD ψ h hh (fun y _ => (hψ y).2)
        exact iInf_le_of_le ⟨fun _ => (h : EReal),hc⟩ le_rfl
      have hlo' := EReal.toReal_nonneg hlo
      have hhi' := EReal.toReal_le_toReal hhi (by intro he; rw [he] at hlo; simp at hlo) (by simp)
      rw [hp]
      exact ⟨hlo', by simpa using hhi'⟩
    · rw [indicator_of_notMem hx] at hp
      rw [hp]
      exact ⟨le_rfl,hh⟩

private theorem upper_main_source_prefix_admissible {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    ∀ (T : PParabolic.IntrinsicData n p.val), T.scale = PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW →
      T.threshold = PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ N : ℕ, 1 ≤ N → ∀ η : ℝ, 0 < η →
    ∃ (q : ℕ → ℝ) (_hq : ∀ j, 0 < q j),
    (∀ I : Finset ℕ, (∑ j ∈ I, q j) ≤
      (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η) ∧
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ),
    ∀ m : ℕ, N ≤ m →
    (∀ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a) →
    let I := Finset.Icc N m
    ∃ (R b t₁ t₂ : ℝ) (U : PParabolic.Space n × ℝ → ℝ),
      R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
            (max (if hI : I.Nonempty then I.sup' hI ψ else 0)
              (if hI : I.Nonempty then I.sup' hI θ else 0)) (x,z.2)).toReal) z.1)) ∧
      (∀ z, 0 ≤ U z ∧ U z ≤ a/A) ∧
      PParabolic.IsSuperparabolic p.val Set.univ (fun z => (U z : EReal)) ∧
      U (0,0) ≤ C * ∑ j ∈ I, q j ∧
      U (0,0) ≤ C * (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + C*η ∧
      ∀ (hK : IsCompact (⋃ j ∈ I, E j))
        (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/A) hK
          (div_pos ha (lt_trans zero_lt_one hA))),
        F.potential 0 (0,0) ≤ U (0,0) ∧
        ∀ z ∈ ⋃ j ∈ I, E j, ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ z ∈ W ∧
          EqOn U (fun _ => a/A) W := by
  classical
  let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
  have hRestore := PParabolic.Boundary.Internal.Necessity.upper_main_restore_cores_fixed_prefix hn p
  dsimp only at hRestore
  obtain ⟨A,hA,C,hC,hrest⟩ := hRestore
  refine ⟨A,hA,C,hC,?_⟩
  intro T hTL hTC a R₀ ha hR₀ N hN η hη
  obtain ⟨q,hqspec,hsum⟩ := PParabolic.Boundary.Internal.Necessity.upper_main_fixed_increments_allow_saturation hn p.val p.property T a ha η hη
  have hq : ∀ j, 0 < q j := fun j => (hqspec j).1
  refine ⟨q,hq,hsum,?_⟩
  dsimp only
  have hresult := hrest T hTL hTC a R₀ ha hR₀ N hN q hq
  obtain ⟨⟨G,O,ψ,θ,hG,hO,_hsite,hprefix⟩,_hfinal⟩ := hresult
  refine ⟨ψ,θ,?_⟩
  intro m hm hnon
  have hadm : ∀ j ∈ Finset.Icc N m, q j < a ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < q j := by
    intro j hj
    have h := (hqspec j).2.2.2 (hnon j hj)
    exact ⟨h.2,h.1⟩
  let I := Finset.Icc N m
  have hI : I.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩
  have hj (j : ℕ) (hj : j ∈ I) : N ≤ j := (Finset.mem_Icc.mp hj).1
  have hresult := hprefix m hm hadm
  obtain ⟨hsites,hresult⟩ := hresult
  obtain ⟨R,b,t₁,t₂,hR,hbt,htt,ht0,hfs,hgs,V,U,hV0,hzero,hpin,hbound,hsumeq,hpow,hmax⟩ := hresult
  have hI' : (Finset.Icc N m).Nonempty := hI
  simp only [dif_pos hI'] at hfs hgs hpin
  have hmaxbound : ∀ z, 0 ≤ max (I.sup' hI ψ) (I.sup' hI θ) z ∧
      max (I.sup' hI ψ) (I.sup' hI θ) z ≤ a/A := by
    intro z
    have hIcopy := hI
    obtain ⟨j,hj'⟩ := hIcopy
    have hl : ψ j z ≤ (I.sup' hI ψ) z := (Finset.le_sup' ψ hj') z
    have hf : (I.sup' hI ψ) z ≤ a/A := by
      rw [Finset.sup'_apply]
      exact Finset.sup'_le hI _ (fun i hi => ((hsites i hi).2.1.2.2.2.1 z).2)
    have hg : (I.sup' hI θ) z ≤ a/A := by
      rw [Finset.sup'_apply]
      exact Finset.sup'_le hI _ (fun i hi => ((hsites i hi).2.2.1.2.2.2.1 z).2)
    change 0 ≤ max ((I.sup' hI ψ) z) ((I.sup' hI θ) z) ∧ _
    exact ⟨(((hsites j hj').2.1.2.2.2.1 z).1.trans hl).trans (le_max_left _ _), max_le hf hg⟩
  have hpinU := fun H z hz => (hpin H z hz).2
  have hheight := pinned_obstacle_height_bounds p.val R b t₂ (a/A)
    (div_nonneg ha.le (le_of_lt (lt_trans zero_lt_one hA)))
    (max (I.sup' hI ψ) (I.sup' hI θ)) U hmaxbound hpinU
  have hcontψ : Continuous (I.sup' hI ψ) :=
    finite_sup_prime_continuous_source I hI ψ (fun j hj => (hsites j hj).2.1.1.continuous)
  have hcontθ : Continuous (I.sup' hI θ) :=
    finite_sup_prime_continuous_source I hI θ (fun j hj => (hsites j hj).2.2.1.1.continuous)
  have hcompψ : HasCompactSupport (I.sup' hI ψ) :=
    finite_sup_prime_compact_support_source I hI ψ (fun j hj => (hsites j hj).2.1.2.1)
  have hcompθ : HasCompactSupport (I.sup' hI θ) :=
    finite_sup_prime_compact_support_source I hI θ (fun j hj => (hsites j hj).2.2.1.2.1)
  have hts : tsupport (max (I.sup' hI ψ) (I.sup' hI θ)) ⊆
      tsupport (I.sup' hI ψ) ∪ tsupport (I.sup' hI θ) := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    exact (Function.support_sup _ _).trans (union_subset_union (subset_tsupport _) (subset_tsupport _))
  have hts' : tsupport (max (I.sup' hI ψ) (I.sup' hI θ)) ⊆
      PParabolic.euclideanBall (3*R) ×ˢ Icc t₁ t₂ := hts.trans (union_subset hfs hgs)
  have hsuper := (pinned_continuous_obstacle_whole_space_superparabolic hn p
    (3*R) b t₁ t₂ (a/A) (mul_pos (by norm_num) (hR₀.trans hR)) hbt htt ht0.le
    (div_nonneg ha.le (le_of_lt (lt_trans zero_lt_one hA)))
    (max (I.sup' hI ψ) (I.sup' hI θ)) U (hcontψ.max hcontθ)
    (hcompψ.sup hcompθ) hmaxbound hts' hpinU).2
  refine ⟨R,b,t₁,t₂,U,hR,hbt,htt,ht0,?_,hheight,hsuper,?_,?_,?_⟩
  · intro H z hz
    simpa only [dif_pos hI'] using (hpin H z hz).2
  · rw [hsumeq] at hbound
    exact hbound
  · rw [hsumeq] at hbound
    have hh := hbound.trans (mul_le_mul_of_nonneg_left (hsum I) hC.le)
    simpa only [mul_add] using hh
  · intro hK F
    have hboundψ : ∀ j ∈ I, ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a/A := by
      intro j hj'
      exact (hsites j hj').2.1.2.2.2.1
    have hboundθ : ∀ j ∈ I, ∀ z, 0 ≤ θ j z ∧ θ j z ≤ a/A := by
      intro j hj'
      exact (hsites j hj').2.2.1.2.2.2.1
    have hnear : ∀ j ∈ I, ∀ z ∈ T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ
        Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)),
      ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧
        (EqOn (ψ j) (fun _ => a/A) V ∨ EqOn (θ j) (fun _ => a/A) V) := by
      intro j hj' z hz
      have hs := hsites j hj'
      obtain ⟨V,hV,hFV,hψV⟩ := hs.2.1.2.2.2.2
      obtain ⟨W,hW,hKW,hθW⟩ := hs.2.2.1.2.2.2.2
      by_cases hv : z ∈ V
      · exact ⟨V,hV,hv,Or.inl hψV⟩
      · have hw : z ∈ W := by
          apply hKW
          refine ⟨hz, ?_⟩
          change PParabolic.spatialLength z.1 ≤ _
          by_contra hlt
          apply hv
          apply hFV
          refine ⟨hz, ?_⟩
          change _ ≤ PParabolic.spatialLength z.1
          exact le_of_not_ge hlt
        exact ⟨W,hW,hw,Or.inr hθW⟩
    have hKend : ∀ z ∈ ⋃ j ∈ I, T.thetaᶜ ∩
        (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)), z.2 < 0 := by
      intro z hz
      simp only [mem_iUnion] at hz
      obtain ⟨j,hj',hz⟩ := hz
      have ht : 0 < PParabolic.intrinsicTime j := by dsimp [PParabolic.intrinsicTime]; positivity
      linarith [hz.2.2.2]
    have hpinU : ∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
            (max (I.sup' hI ψ) (I.sup' hI θ)) (x,z.2)).toReal) z.1) := by
      intro H
      dsimp only
      intro z hz
      exact (hpin H z hz).2
    have hh : 0 < a/A := div_pos ha (lt_trans zero_lt_one hA)
    have hc := PParabolic.Boundary.Internal.Necessity.paired_obstacle_majorant_comparison hn p I hI (a/A) hh
      (fun j => T.thetaᶜ ∩ (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)))
      hK F hKend R b t₁ t₂ (hR₀.trans hR) hbt htt ht0 ψ θ U hboundψ hboundθ hnear hfs hgs hpinU
    exact hc


private theorem upper_main_source_prefix_admissible_and_limit {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let hW := PParabolic.Boundary.Necessity.remainder_waiting_to_staged_statement hn p
    let L := PParabolic.Boundary.Necessity.upperMainGrowthScale hn p hW
    let Cstar := PParabolic.Boundary.Necessity.upperMainGrowthThreshold hn p hW
    ∃ (A : ℝ) (hA : 1 < A) (C : ℝ) (_hC : 0 < C),
    (∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L →
      T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ N : ℕ, 1 ≤ N → ∀ η : ℝ, 0 < η →
    ∃ (q : ℕ → ℝ) (_hq : ∀ j, 0 < q j),
    (∀ I : Finset ℕ, (∑ j ∈ I, q j) ≤
      (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + η) ∧
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ (ψ θ : ℕ → PParabolic.Space n × ℝ → ℝ),
    ∀ m : ℕ, N ≤ m →
    (∀ j ∈ Finset.Icc N m, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j < a) →
    let I := Finset.Icc N m
    ∃ (R b t₁ t₂ : ℝ) (U : PParabolic.Space n × ℝ → ℝ),
      R₀ < R ∧ b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < 0 ∧
      (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (3*R) (a/A) b (max H t₂ + 1) + 3
        ∀ z, z.2 ≤ H → U z = (if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
          (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
            (max (if hI : I.Nonempty then I.sup' hI ψ else 0)
              (if hI : I.Nonempty then I.sup' hI θ else 0)) (x,z.2)).toReal) z.1)) ∧
      (∀ z, 0 ≤ U z ∧ U z ≤ a/A) ∧
      PParabolic.IsSuperparabolic p.val Set.univ (fun z => (U z : EReal)) ∧
      U (0,0) ≤ C * ∑ j ∈ I, q j ∧
      U (0,0) ≤ C * (∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j) + C*η ∧
      ∀ (hK : IsCompact (⋃ j ∈ I, E j))
        (F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/A) hK
          (div_pos ha (lt_trans zero_lt_one hA))),
        F.potential 0 (0,0) ≤ U (0,0) ∧
        ∀ z ∈ ⋃ j ∈ I, E j, ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ z ∈ W ∧
          EqOn U (fun _ => a/A) W) ∧
    (∀ (T : PParabolic.IntrinsicData n p.val), T.scale = L → T.threshold = Cstar →
    ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
    ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
    let I := Finset.Icc N m
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
    ∃ hK : IsCompact (⋃ j ∈ I, E j),
      Nonempty (PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/A) hK
        (div_pos ha (lt_trans zero_lt_one hA))) ∧
      ∀ F : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (⋃ j ∈ I, E j) (a/A) hK
        (div_pos ha (lt_trans zero_lt_one hA)),
      F.potential 0 (0,0) ≤ min (a/A)
        (max C 1 * ∑ j ∈ I, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha j)) := by
  classical
  have h := upper_main_source_prefix_admissible hn p
  dsimp only at h
  obtain ⟨A,hA,C,hC,hmain⟩ := h
  refine ⟨A,hA,C,hC,hmain,?_⟩
  intro T hTL hTC a R₀ ha hR₀ N m hN hm
  dsimp only
  let I := Finset.Icc N m
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => T.thetaᶜ ∩
    (closure (PParabolic.euclideanBall R₀) ×ˢ Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j))
  have hcompact (j : ℕ) : IsCompact (E j) := by
    have hbox : IsCompact (closure (PParabolic.euclideanBall (n := n) R₀) ×ˢ
        Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j)) :=
      (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n R₀).prod isCompact_Icc
    have hclosed : IsClosed (E j) := T.isOpen.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)
    exact hbox.of_isClosed_subset hclosed inter_subset_right
  have hK : IsCompact (⋃ j ∈ I, E j) := I.isCompact_biUnion (fun j _ => hcompact j)
  have hh : 0 < a/A := div_pos ha (lt_trans zero_lt_one hA)
  refine ⟨hK,PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_exists hn p _ _ hK hh,?_⟩
  intro F
  let w : ℕ → ℝ := PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p.val (Or.inr p.property) T a ha
  have hw (j : ℕ) : 0 ≤ w j ∧ w j ≤ a := by
    let S := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p.val (Or.inr p.property) T a ha j
    have hB : BddAbove (S ∪ {0}) := by
      refine ⟨a, ?_⟩
      rintro x (hx | hx)
      · exact hx.2.2.1
      · have : x = 0 := Set.mem_singleton_iff.mp hx
        linarith
    constructor
    · change 0 ≤ sSup (S ∪ {0})
      exact le_csSup hB (Or.inr (Set.mem_singleton 0))
    · change sSup (S ∪ {0}) ≤ a
      apply csSup_le (s := S ∪ {0}) ⟨0,Or.inr (Set.mem_singleton 0)⟩
      rintro x (hx | hx)
      · exact hx.2.2.1
      · have : x = 0 := Set.mem_singleton_iff.mp hx
        linarith
  have hsum0 : 0 ≤ ∑ j ∈ I, w j := Finset.sum_nonneg (fun j _ => (hw j).1)
  have hCbig : 1 ≤ (max C 1) := le_max_right C 1
  have hCC : C ≤ (max C 1) := le_max_left C 1
  have hheight := (F.potential_bounds 0 (0,0)).2
  apply le_min hheight
  by_cases hsat : ∃ j ∈ I, w j = a
  · obtain ⟨j,hj,hja⟩ := hsat
    have hsum : a ≤ ∑ i ∈ I, w i := by
      rw [← hja]
      exact Finset.single_le_sum (fun i _ => (hw i).1) hj
    have hheighta : a/A ≤ a := by
      apply (div_le_iff₀ (lt_trans zero_lt_one hA)).2
      nlinarith
    have hmul : (∑ i ∈ I, w i) ≤ (max C 1) * (∑ i ∈ I, w i) := by nlinarith
    exact hheight.trans (hheighta.trans (hsum.trans hmul))
  · have hsmall : ∀ j ∈ I, w j < a := by
      intro j hj
      have hne : w j ≠ a := by intro he; exact hsat ⟨j,hj,he⟩
      exact lt_of_le_of_ne (hw j).2 hne
    have hseries : F.potential 0 (0,0) ≤ C * ∑ j ∈ I, w j := by
      apply PParabolic.Boundary.Internal.Necessity.le_of_all_positive_linear_errors _ _ C hC.le
      intro η hη
      have hres := hmain T hTL hTC a R₀ ha hR₀ N hN η hη
      obtain ⟨q,hq,hqsum,ψ,θ,hprefix⟩ := hres
      obtain ⟨R,b,t₁,t₂,U,hR,hbt,htt,ht0,hpin,hheight,hsuper,hqbound,hU,hcompare⟩ := hprefix m hm hsmall
      exact ((hcompare hK F).1).trans hU
    have hmul : C * (∑ j ∈ I, w j) ≤ (max C 1) * (∑ j ∈ I, w j) :=
      mul_le_mul_of_nonneg_right hCC hsum0
    exact hseries.trans hmul


end Wiener.Necessity
