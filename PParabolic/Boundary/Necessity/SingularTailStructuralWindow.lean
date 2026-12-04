/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.SingularTailFixedSmallness
public import PParabolic.Boundary.Necessity.IterationTimeIdentities
public import PParabolic.Capacity.Limits.FiniteMaxPotentialConvergence
public import PParabolic.Boundary.Necessity.RegularizedNeighboringBounds
public import PParabolic.Boundary.Necessity.SingularLocalBudgetParagraph
public import PParabolic.Boundary.Necessity.SingularTailFixedSmallness
public import PParabolic.Boundary.Reception.CapacitaryReception
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Wiener MeasureTheory Wiener.Evolution Wiener.Evolution.Penalty Wiener.Capacity Wiener.Sufficiency
open scoped Topology
namespace Wiener.Necessity

/-- All enlarged tail bands start strictly after the initial iteration time. -/
private theorem singular_tail_initial_time_before_bands (N i : ℕ) :
    PParabolic.Boundary.Necessity.iterationTime ((N : ℤ)-2) < -9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2 ∧
    -9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2 < 0 := by
  have hmono : PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) ≤ PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) := by
    unfold PParabolic.Capacity.Necessity.dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -((N+i : ℕ):ℤ) ≤ -(N:ℤ) by omega)
  have h1 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (N:ℤ)
  have h2 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor ((N:ℤ)-1)
  have hn : 0 < PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)
  have hi : 0 < PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _
  have he : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) = -8 * PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) := by
    unfold PParabolic.Boundary.Necessity.iterationTime
    have ht : (N:ℤ)-1-1 = (N:ℤ)-2 := by omega
    rw [ht] at h2
    linarith
  rw [he]
  constructor <;> linarith

/-- Cutting the outer neighborhoods by a ball keeps every source obstacle
support while preserving the outer separation. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_bounded_outer_support {n : ℕ}
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ)) (R : ℝ)
    (hcover : ∀ i, tsupport (ψ i) ⊆ O i ∪ L i)
    (hball : ∀ i, tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) :
    ∀ i, tsupport (ψ i) ⊆ O i ∪ (L i ∩ (closure (PParabolic.euclideanBall R) ×ˢ univ)) := by
  intro i z hz
  rcases hcover i hz with hO | hL
  · exact Or.inl hO
  · exact Or.inr ⟨hL, ⟨subset_closure (hball i hz).1, mem_univ _⟩⟩
/-- Every finite source maximum vanishes through the first iteration time. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_max_zero_at_initial_time {n : ℕ} (N : ℕ)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (I : Finset ℕ) (hI : I.Nonempty)
    (hband : ∀ i ∈ I, ∀ z ∈ tsupport (ψ i),
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)) :
    ∀ x t, t ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) → (I.sup' hI ψ) (x,t) = 0 := by
  classical
  intro x t ht
  have hz (i : ℕ) (hi : i ∈ I) : ψ i (x,t) = 0 := by
    have hnot : (x,t) ∉ tsupport (ψ i) := by
      intro hs
      have hl := (hband i hi (x,t) hs).1
      have hm := (Wiener.Necessity.singular_tail_initial_time_before_bands N i).1
      linarith
    by_contra hn
    exact hnot (subset_tsupport (ψ i) (by simpa only [Function.mem_support] using hn))
  rw [Finset.sup'_apply]
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hI (fun i => ψ i (x,t))
  exact he.trans (hz i hi)

/-- Actual finite-maximum penalty paths have zero initial iteration trace. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_penalty_initial_trace {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (N : ℕ) (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (hb : b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (I : Finset ℕ) (hI : I.Nonempty)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
    (hψdata : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a)
    (href : ∀ i ∈ I, O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hband : ∀ i ∈ I, ∀ z ∈ tsupport (ψ i),
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)) :
    let ψmax := I.sup' hI ψ
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) w → w = paths j T hT) ∧
      ∀ j T (hT : b < T) (ht : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ T),
        paths j T hT ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2), ⟨hb.le,ht⟩⟩ = 0 := by
  classical
  obtain ⟨_hψ, _hcψ, _hsψ, _hψbounds, hpE, paths, _u, _f, _U, _G, _H, _μ, _ν,
    _B, _C, hwhole, _hpot⟩ :=
    PParabolic.Capacity.Internal.Necessity.necessity_finite_max_potentials_use_source hn p (Or.inl ⟨hpc,hp2⟩) R hR b c a hbc ha
      I hI ψ O L hψdata href
  obtain ⟨hsol,huniq,_hucont,_hsections,_hubounds,_hmon,_hf,_huniform,_hUcont,
    _hU,_hbal,hpre,_hrest⟩ := hwhole
  refine ⟨hpE,paths,hsol,huniq,?_⟩
  intro j T hT ht
  apply hpre j T hT
  intro x t ht'
  exact PParabolic.Boundary.Internal.Necessity.singular_tail_max_zero_at_initial_time N ψ I hI hband x t ht'.2

/-- All wider source radii are controlled by the first iteration radius. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_wider_radii_uniform_bound (base : ℤ) (p K : ℝ)
    (hp : 0 < p) (hp2 : p < 2) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) :
    let r : ℕ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d j) (base+j)
    0 < r 0 ∧ ∀ i, 0 < PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i ∧
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i ≤ 2 * r 0 := by
  let α := PParabolic.Capacity.Necessity.regularizationAlpha p
  have hα : 0 < α := by dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]; positivity
  have hα1 : α < 1 := by
    dsimp [α, PParabolic.Capacity.Necessity.regularizationAlpha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  have hb := (PParabolic.Capacity.Internal.Necessity.regularized_sequence_ratio_positive α K hα hα1 hK d hd hs hne).1
  have hm := (PParabolic.Boundary.Internal.Necessity.regularized_outer_remainders_avoid_later_balls_source (n := 0)
    base p K hp hp2 hK d hd hs hne (fun _ => ∅) (by simp)).1
  refine ⟨PParabolic.Capacity.Necessity.intrinsicRadius_pos p _ _ (hb 0), ?_⟩
  intro i
  have hr : 0 < PParabolic.Capacity.Necessity.intrinsicRadius p (PParabolic.Capacity.Necessity.regularizedSequence α K d i) (base+i) :=
    PParabolic.Capacity.Necessity.intrinsicRadius_pos p _ _ (hb i)
  change 0 < 2 * PParabolic.Capacity.Necessity.intrinsicRadius p (PParabolic.Capacity.Necessity.regularizedSequence α K d i) (base+i) ∧
    2 * PParabolic.Capacity.Necessity.intrinsicRadius p (PParabolic.Capacity.Necessity.regularizedSequence α K d i) (base+i) ≤ _
  exact ⟨mul_pos (by norm_num) hr, mul_le_mul_of_nonneg_left (hm (Nat.zero_le i)) (by norm_num)⟩

/-- One larger spatial reference contains every inner neighborhood, each
clipped outer neighborhood, and all source capacity reference balls. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_common_spatial_reference {n : ℕ} (base : ℤ) (p K : ℝ)
    (hp : 0 < p) (hp2 : p < 2) (hK : 0 < K)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) (Rψ : ℝ) (hRψ : 0 < Rψ)
    (O L : ℕ → Set (PParabolic.Space n × ℝ))
    (hO : ∀ i z, z ∈ O i → PParabolic.spatialLength z.1 < 2 * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i) :
    ∃ R : ℝ, 0 < R ∧ Rψ < R ∧
      (∀ i, O i ∪ (L i ∩ (closure (PParabolic.euclideanBall Rψ) ×ˢ univ)) ⊆
        PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) ∧
      ∀ i, closure (PParabolic.euclideanBall (n := n) (64 * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i)) ⊆ PParabolic.euclideanBall R := by
  let r0 : ℝ := PParabolic.Capacity.Necessity.intrinsicRadius p (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p) K d 0) (base+0)
  let R : ℝ := Rψ + 129*r0 + 1
  have hr := PParabolic.Boundary.Internal.Necessity.singular_tail_wider_radii_uniform_bound base p K hp hp2 hK d hd hs hne
  have hr0 : 0 < r0 := hr.1
  have hR : 0 < R := by dsimp [R]; linarith
  have hRψ' : Rψ < R := by dsimp [R]; linarith
  refine ⟨R,hR,hRψ',?_,?_⟩
  · intro i z hz
    refine ⟨?_,mem_univ _⟩
    change PParabolic.spatialLength z.1 < R
    rcases hz with hzO | ⟨_hzL,hzball⟩
    · have hspace := hO i z hzO
      have hw := (hr.2 i).2
      change PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i ≤ 2*r0 at hw
      dsimp [R]
      linarith
    · have hc := PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source (n := n) Rψ hRψ
      rw [hc] at hzball
      have hx : PParabolic.spatialLength z.1 ≤ Rψ := hzball.1
      linarith
  · intro i x hx
    have hwpos := (hr.2 i).1
    have hw := (hr.2 i).2
    rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source _ (by positivity)] at hx
    change PParabolic.spatialLength x ≤ 64 * PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i at hx
    change PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p K d i ≤ 2*r0 at hw
    change PParabolic.spatialLength x < R
    dsimp [R]
    linarith

/-- A common time window contains the enlarged bands, capacity cylinders,
and all iteration intervals, with a strict initial-time margin. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_common_time_reference (N : ℕ) :
    let b : ℝ := PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) - 1
    let c : ℝ := PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) + 1
    b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
    (∀ i, b < -5*PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) ∧ PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) < c+1) ∧
    (∀ i t, t ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ)/2)
      (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ)/2) → t ∈ Ioo b c) ∧
    (∀ (k : ℕ) t, t ∈ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k))
      (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) → t ∈ Ioo b c) := by
  let s := PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)
  let t0 := PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)
  let b := t0-1
  let c := s+1
  have hs : 0 < s := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)
  have h1 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (N:ℤ)
  have h2 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor ((N:ℤ)-1)
  have ht0 : t0 = -8*s := by
    dsimp [t0,s,PParabolic.Boundary.Necessity.iterationTime]
    have hi : (N:ℤ)-1-1 = (N:ℤ)-2 := by omega
    rw [hi] at h2
    linarith
  have hmono (a z : ℤ) (haz : a ≤ z) : PParabolic.Capacity.Necessity.dyadicTime z ≤ PParabolic.Capacity.Necessity.dyadicTime a := by
    unfold PParabolic.Capacity.Necessity.dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -z ≤ -a by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change b < t0
    dsimp [b]
    linarith
  · change b < c
    dsimp [b,c]
    linarith
  · change 0 < c
    dsimp [c]
    linarith
  · intro i
    have hi := hmono (N:ℤ) ((N+i : ℕ):ℤ) (by omega)
    have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N+i : ℕ):ℤ)
    change PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) ≤ s at hi
    push_cast at hi hp
    change b < -5*PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) ∧ PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) < c+1
    dsimp [b,c]
    constructor <;> linarith
  · intro i t ht
    have hi := hmono (N:ℤ) ((N+i : ℕ):ℤ) (by omega)
    have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N+i : ℕ):ℤ)
    change PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) ≤ s at hi
    change t ∈ Ioo b c
    dsimp [b,c]
    constructor <;> linarith [ht.1,ht.2]
  · intro k t ht
    have hk := hmono ((N:ℤ)-1) ((N:ℤ)-1+k) (by omega)
    have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N:ℤ)-1+k)
    change t ∈ Ioo b c
    dsimp [b,c]
    constructor <;> linarith [ht.1,ht.2]

/-- The two iteration endpoints lie inside the fixed reference window. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_time_margin (N k : ℕ) :
    let b := PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)-1
    let c := PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)+1
    b < -4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k) ∧
      -2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k) < c := by
  let s := PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)
  let t0 := PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)
  have hs : 0 < s := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)
  have h1 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (N:ℤ)
  have h2 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor ((N:ℤ)-1)
  have ht0 : t0 = -8*s := by
    dsimp [t0,s,PParabolic.Boundary.Necessity.iterationTime]
    have hi : (N:ℤ)-1-1 = (N:ℤ)-2 := by omega
    rw [hi] at h2
    linarith
  have hk : PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k) ≤ PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1) := by
    unfold PParabolic.Capacity.Necessity.dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -((N:ℤ)-1+k) ≤ -((N:ℤ)-1) by omega)
  have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N:ℤ)-1+k)
  change t0-1 < -4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k) ∧ -2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k) < s+1
  constructor <;> linarith

/-- Apply the local source budget to the fixed source-tail data on one common
reference cylinder and to every finite initial segment of that tail. -/
private theorem singular_tail_actual_local_budget_structural {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (Cstar : ℝ) (hCstar : 0 < Cstar)
    (T : PParabolic.IntrinsicData n p) (hthreshold : T.threshold = Cstar) (a : ℝ) (ha : 0 < a) :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let C0 := Classical.choose (PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph hn p hpc hp2 Cstar hCstar)
    0 < C0 ∧ ∀ (N : ℕ) (K : ℝ), 0 < K →
    ∀ (d : ℕ → ℝ), (∀ i, 0 ≤ d i) → Summable d → (∃ i, 0 < d i) →
    ∀ (Rψ : ℝ), 0 < Rψ →
    ∀ (O L : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧ tsupport (ψ i) ⊆ O i ∪ L i ∧
      tsupport (ψ i) ⊆ PParabolic.euclideanBall Rψ ×ˢ (univ : Set ℝ)) →
    (∀ i, let base : ℤ := (N:ℤ)-1
      let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i
      ∃ (hq : 0 < q) (hO : IsCompact (O i))
        (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq)),
      let ρ := PParabolic.intrinsicRadius p (N+i) q hq
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i = ρ ∧
      O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)
        (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) ∧
      L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧ z.2 ∈ Icc
        (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)} ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding
        { (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq) with
          compactSet := O i, isCompact := hO, subset := hOQ }).toReal ≤
        2*T.threshold*q*ρ^n) →
    ∃ R b c : ℝ, 0 < R ∧ Rψ < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      (∀ i, tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
        {z : PParabolic.Space n × ℝ | z.2 < 0}) ∧
      let base : ℤ := (N:ℤ)-1
      let r : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val
        (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) (base+k)
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base+k-1)) (PParabolic.Boundary.Necessity.iterationTime (base+k)) ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r (k+1))) ×ˢ {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      ∀ m : ℕ, let I := Finset.range (m+1)
        let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
        let ψmax := I.sup' hI ψ
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ u f : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
            hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j S hS)) ∧
          (∀ j S (hS : b < S) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hS 0
              (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) w → w = paths j S hS) ∧
          (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ j, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u j z ∧ u j z ≤ a) ∧
          (∀ j S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j S hS).interior t) ∧
          (∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
            (ht : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
            paths j S hS ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2), ⟨ht0,ht⟩⟩ = 0) ∧
          (∀ j k, ∀ z ∈ PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            f j z = ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0) ∧
          ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
            (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤
            C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n := by
  classical
  let C0 := Classical.choose (PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph hn p hpc hp2 Cstar hCstar)
  obtain ⟨hC0,hbudget⟩ := Classical.choose_spec (PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph hn p hpc hp2 Cstar hCstar)
  refine ⟨hC0,?_⟩
  intro N K hK d hd hs hne Rψ hRψ O L ψ hψ hgeo
  let base : ℤ := (N:ℤ)-1
  let q : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i
  choose hq hO hOQ hrest using hgeo
  let ρ : ℕ → ℝ := fun i => PParabolic.intrinsicRadius p (N+i) (q i) (hq i)
  have hwide (i : ℕ) : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i = ρ i := (hrest i).1
  have hOt (i : ℕ) : O i ⊆ PParabolic.euclideanBall (2*ρ i) ×ˢ
      Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) := (hrest i).2.1
  have hLt (i : ℕ) : L i ⊆ {z | 3*ρ i/4 < PParabolic.spatialLength z.1 ∧ z.2 ∈ Icc
      (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)} := (hrest i).2.2.1
  have hp : 0 < p.val := by linarith [p.one_lt]
  have hOspace : ∀ i z, z ∈ O i → PParabolic.spatialLength z.1 < 2*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i := by
    intro i z hz
    rw [hwide i]
    exact (hOt i hz).1
  obtain ⟨R,hR,hRψR,hspace,hDspace⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_common_spatial_reference
    base p.val K hp hp2 hK d hd hs hne Rψ hRψ O L hOspace
  let b : ℝ := PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)-1
  let c : ℝ := PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)+1
  have ht := PParabolic.Boundary.Internal.Necessity.singular_tail_common_time_reference N
  have hb : b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) := ht.1
  have hbc : b < c := ht.2.1
  have hc : 0 < c := ht.2.2.1
  let L' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => L i ∩ (closure (PParabolic.euclideanBall Rψ) ×ˢ univ)
  have hψcover : ∀ i, tsupport (ψ i) ⊆ O i ∪ L' i :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_bounded_outer_support ψ O L Rψ (fun i => (hψ i).2.2.2.1)
      (fun i => (hψ i).2.2.2.2)
  have htimeO (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ O i) : z.2 ∈ Ioo b c := by
    have hztime := (hOt i hz).2
    exact ht.2.2.2.2.1 i z.2 ⟨hztime.1.le,hztime.2.le⟩
  have htimeL (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ L' i) : z.2 ∈ Ioo b c :=
    ht.2.2.2.2.1 i z.2 (hLt i hz.1).2
  have href (i : ℕ) : O i ∪ L' i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz
    have hsp := hspace i hz
    rcases hz with hzO | hzL
    · exact ⟨hsp.1,htimeO i z hzO⟩
    · exact ⟨hsp.1,htimeL i z hzL⟩
  have hOt' (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ O i) :
      z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) := by
    have hztime := (hOt i hz).2
    have hidx : base+((i:ℤ)+1) = ((N+i:ℕ):ℤ) := by dsimp [base]; ring
    rw [hidx]
    exact ⟨hztime.1.le,hztime.2.le⟩
  have hLt' (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ L' i) :
      3*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i/4 < PParabolic.spatialLength z.1 ∧
      z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) := by
    have hh := hLt i hz.1
    rw [hwide i]
    have hidx : base+((i:ℤ)+1) = ((N+i:ℕ):ℤ) := by dsimp [base]; ring
    rw [hidx]
    exact hh
  let D : ℕ → PParabolic.CapacityDatum n := fun i =>
    { (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) (q i) (hq i)) with
      compactSet := O i, isCompact := hO i, subset := hOQ i }
  have hdspace (i : ℕ) : closure (PParabolic.euclideanBall (n := n) (D i).radius) ⊆ PParabolic.euclideanBall R := by
    change closure (PParabolic.euclideanBall (n := n) (8*T.scale*ρ i)) ⊆ PParabolic.euclideanBall R
    rw [T.singular_scale hp2, ← hwide i]
    convert hDspace i using 1
    ring
  have htimeeq0 (j : ℕ) : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j:ℤ) := by
    simp [PParabolic.intrinsicTime, PParabolic.Capacity.Necessity.dyadicTime]
  have htimeeq (i : ℕ) : PParabolic.intrinsicTime (N+i) = PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) := htimeeq0 (N+i)
  have hdbottom (i : ℕ) : b < (D i).bottom := by
    change b < -5 * PParabolic.intrinsicTime (N+i)
    rw [htimeeq]
    exact (ht.2.2.2.1 i).1
  have hdtop (i : ℕ) : (D i).top < c+1 := by
    change PParabolic.intrinsicTime (N+i) < c+1
    rw [htimeeq]
    exact (ht.2.2.2.1 i).2
  have hdcap (i : ℕ) : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inl ⟨hpc,hp2⟩) (D i)).toReal ≤
      2*T.threshold*(q i*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n) := by
    have hh := (hrest i).2.2.2
    change (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inl ⟨hpc,hp2⟩) (D i)).toReal ≤ 2*T.threshold*q i*ρ i^n at hh
    rw [hwide i]
    nlinarith [hh]
  let r : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val
    (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) (base+k)
  have hwpos := PParabolic.Boundary.Internal.Necessity.singular_tail_wider_radii_uniform_bound base p.val K hp hp2 hK d hd hs hne
  have hQ (k : ℕ) : PParabolic.euclideanBall (n := n) (r k) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    have hzbig : z.1 ∈ PParabolic.euclideanBall (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d k) := by
      change PParabolic.spatialLength z.1 < 64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d k
      have hzsmall : PParabolic.spatialLength z.1 < r k := hz.1
      have hwp := (hwpos.2 k).1
      change 0 < 2*r k at hwp
      change PParabolic.spatialLength z.1 < 64*(2*r k)
      linarith
    have hspacez := hDspace k (subset_closure hzbig)
    have htz := ht.2.2.2.2.2 k z.2 hz.2
    exact ⟨hspacez, htz.1⟩
  refine ⟨R,b,c,hR,hRψR,hb,hbc,hc,?_,?_⟩
  · intro i z hz
    have hzOL := hψcover i hz
    have hzQ := href i hzOL
    have hst : z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) := by
      rcases hzOL with hzO | hzL
      · have hh := (hOt i hzO).2
        exact ⟨hh.1.le,hh.2.le⟩
      · exact (hLt i hzL.1).2
    have htimepos := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N+i:ℕ):ℤ)
    refine ⟨hzQ, ?_⟩
    change z.2 < 0
    linarith [hst.2]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro k z hz
    have hwp := (hwpos.2 k).1
    have hball : PParabolic.euclideanBall (n := n) (r k) ⊆
        PParabolic.euclideanBall (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d k) := by
      intro x hx
      change PParabolic.spatialLength x < 64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d k
      have hx' : PParabolic.spatialLength x < r k := hx
      change 0 < 2*r k at hwp
      change PParabolic.spatialLength x < 64*(2*r k)
      linarith
    have hx := hDspace k (closure_mono hball hz.1)
    have hm := PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_time_margin N k
    have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities (base+k)
    change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo b c
    refine ⟨hx,?_,?_⟩
    · have hlow : b < PParabolic.Boundary.Necessity.iterationTime (base+k-1) := by rw [hid.1]; exact hm.1
      exact hlow.trans_le hz.2.1
    · have hhigh : PParabolic.Boundary.Necessity.iterationTime (base+k) < c := by rw [hid.2.1]; exact hm.2
      exact hz.2.2.trans_lt hhigh
  · intro k z hz
    have hwp := (hwpos.2 (k+1)).1
    have hball : PParabolic.euclideanBall (n := n) (r (k+1)) ⊆
        PParabolic.euclideanBall (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d (k+1)) := by
      intro x hx
      change PParabolic.spatialLength x < 64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d (k+1)
      have hx' : PParabolic.spatialLength x < r (k+1) := hx
      change 0 < 2*r (k+1) at hwp
      change PParabolic.spatialLength x < 64*(2*r (k+1))
      linarith
    have hx := hDspace (k+1) (closure_mono hball hz.1)
    have htime := PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_time_margin N k
    have hspos := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (base+k)
    have hztime : z.2 = PParabolic.Boundary.Necessity.iterationTime (base+k) := by simpa using hz.2
    change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo b c
    refine ⟨hx, ?_, ?_⟩
    · rw [hztime]
      change b < -2*PParabolic.Capacity.Necessity.dyadicTime (base+k)
      exact lt_trans htime.1 (by linarith)
    · rw [hztime]
      change -2*PParabolic.Capacity.Necessity.dyadicTime (base+k) < c
      exact htime.2
  intro m
  let I := Finset.range (m+1)
  have hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
  have hψdata : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ L' i ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := by
    intro i _
    exact ⟨(hψ i).1,(hψ i).2.1,hψcover i,(hψ i).2.2.1⟩
  have hres := hbudget base K hK d hd hs hne R b c a hR hbc ha I ψ O L' hψdata
    (fun i _ => href i) (fun i => (hO i).measurableSet) hOt'
    (fun i z hz => (hLt' i z hz).1) (fun i z hz => (hLt' i z hz).2) hQ D
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i _ => hdspace i)
    (fun i _ => hdbottom i) (fun i _ => hdtop i) (fun i _ => by simpa only [hthreshold] using hdcap i)
  simp only [dif_pos hI] at hres
  obtain ⟨paths,u,f,hsol,huniq,hucont,hubounds,hrep,_hfQ,hsource,_hsupport,_hempty,
    _hsep,_htime,_hradius,_hcover,_hcapfilter,_hcapfull,_hid,_hpoint,hbudget'⟩ := hres
  have hband : ∀ i ∈ I, ∀ z ∈ tsupport (ψ i),
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2) := by
    intro i _ z hz
    rcases hψcover i hz with hO | hL
    · exact ⟨(hOt i hO).2.1.le,(hOt i hO).2.2.le⟩
    · exact (hLt i hL.1).2
  obtain ⟨hpE,paths0,hsol0,_huniq0,hzero⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_penalty_initial_trace
    hn p hpc hp2 N R b c a hR hbc ha.le hb I hI ψ O L' hψdata (fun i _ => href i) hband
  have htrace : ∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
      (ht : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
      paths j S hS ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2), ⟨ht0,ht⟩⟩ = 0 := by
    intro j S hS ht0 ht
    have heq := huniq j S hS (paths0 j S hS) (hsol0 j S hS)
    rw [← heq]
    exact hzero j S hS ht
  exact ⟨paths,u,f,hsol,huniq,hucont,hubounds,hrep,htrace,hsource,hbudget'⟩

private theorem intrinsic_omega_bounds_for_tail {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a := by
  classical
  let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j
  have hB : BddAbove (A ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  constructor
  · change 0 ≤ sSup (A ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  · change sSup (A ∪ {0}) ≤ a
    apply csSup_le (s := A ∪ {0}) (by exact ⟨0, Or.inr (Set.mem_singleton 0)⟩)
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le


/-- The actual fixed source tail has a uniform local budget for all its
finite maxima, while retaining the small-tail bound for the same index. -/
private theorem singular_tail_fixed_source_budget_structural {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (T : PParabolic.IntrinsicData n p), T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ ε C : ℝ, 0 < ε → 0 ≤ C →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let r : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)
      Summable bseq ∧ (∀ k, 0 < bseq k ∧
        PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
        bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k) ∧
      C*(∑' k, bseq k) < ε*a/2 ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
          {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ z ∈ V, ψ i z = a) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base+k-1)) (PParabolic.Boundary.Necessity.iterationTime (base+k)) ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r (k+1))) ×ˢ {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      ∀ m : ℕ, let I := Finset.range (m+1)
        let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
        let ψmax := I.sup' hI ψ
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ u f : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
            hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j S hS)) ∧
          (∀ j S (hS : b < S) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hS 0
              (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) w → w = paths j S hS) ∧
          (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ j, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u j z ∧ u j z ≤ a) ∧
          (∀ j S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j S hS).interior t) ∧
          (∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
            (ht : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
            paths j S hS ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2), ⟨ht0,ht⟩⟩ = 0) ∧
          (∀ j k, ∀ z ∈ PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            f j z = ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0) ∧
          ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
            (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤ C0*bseq k*r k^n := by
  classical
  let C0 := Classical.choose (PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph hn p hpc hp2 Cstar hCstar)
  have hC0 : 0 < C0 := (Classical.choose_spec (PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph hn p hpc hp2 Cstar hCstar)).1
  refine ⟨C0,hC0,?_⟩
  intro T hthreshold a R0 ha hR0 hω ε C hε hC
  have happly := (singular_tail_actual_local_budget_structural hn p hpc hp2 Cstar hCstar T hthreshold a ha).2
  obtain ⟨N,hN,_hsmall,hseq,Oraw,Lraw,Rψ,ψraw,hRψ,hgeo,hobs⟩ :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_fixed_data_with_smallness hn p hpc hp2 T a ha hω ε C hε hC R0 hR0
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
  let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
  let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let base : ℤ := (N:ℤ)-1
  let O : ℕ → Set (PParabolic.Space n × ℝ) := fun i => Oraw (N+i)
  let L : ℕ → Set (PParabolic.Space n × ℝ) := fun i => Lraw (N+i)
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => ψraw (N+i)
  have hK : 0 < K := by dsimp [K, PParabolic.Capacity.Necessity.regularizationAlpha, PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  have hdpos (i : ℕ) : 0 < d i := by
    dsimp [d]
    exact add_pos_of_nonneg_of_pos (intrinsic_omega_bounds_for_tail hn p hpStanding T a ha (i+N)).1
      (pow_pos (by norm_num : (0:ℝ)<1/2) (i+N))
  have hgeom : Summable (fun j : ℕ => (1/2:ℝ)^j) := summable_geometric_of_abs_lt_one (by norm_num)
  have hdsum : Summable d := (summable_nat_add_iff N).2 (hω.add hgeom)
  have hψ (i : ℕ) := hobs (N+i) (Nat.le_add_right N i)
  have hψdata : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧ tsupport (ψ i) ⊆ O i ∪ L i ∧
      tsupport (ψ i) ⊆ PParabolic.euclideanBall Rψ ×ˢ (univ : Set ℝ) := by
    intro i
    exact ⟨(hψ i).1,(hψ i).2.1,(hψ i).2.2.1,(hψ i).2.2.2.2.1,(hψ i).2.2.2.2.2⟩
  have hgeometry : ∀ i, let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i
      ∃ (hq : 0 < q) (hO : IsCompact (O i))
        (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq)),
      let ρ := PParabolic.intrinsicRadius p (N+i) q hq
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i = ρ ∧
      O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)
        (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) ∧
      L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧ z.2 ∈ Icc
        (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)} ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding
        { (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq) with
          compactSet := O i, isCompact := hO, subset := hOQ }).toReal ≤
        2*T.threshold*q*ρ^n := by
    intro i
    have hi := hgeo (N+i) (Nat.le_add_right N i)
    dsimp only at hi
    rw [show N+i-N=i by omega] at hi
    obtain ⟨_hωq,_hqa,hqi,hwide,hO,hOQ,_hLc,_hcore,_hOempty,hOt,_hout,_hLempty,hLt,_hfinite,hcap⟩ := hi
    refine ⟨hqi,hO,hOQ,hwide,hOt,hLt,?_⟩
    simpa only [PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, Nat.add_sub_cancel_left] using hcap
  obtain ⟨R,b,c,hR,hRψR,hb,hbc,hc,hψQ,hbud⟩ :=
    happly N K hK d (fun i => (hdpos i).le) hdsum ⟨0,hdpos 0⟩ Rψ
      (lt_trans hR0 hRψ) O L ψ hψdata hgeometry
  refine ⟨N,R,b,c,ψ,hN,hRψ.trans hRψR,hb,hbc,hc,?_,?_,?_,?_,hbud.1,hbud.2⟩
  · exact hseq.1
  · exact hseq.2.2.2
  · exact hseq.2.1
  · intro i
    exact ⟨(hψ i).1,(hψ i).2.1,hψQ i,(hψ i).2.2.1,(hψ i).2.2.2.1⟩

private theorem singular_tail_fixed_budget_reception_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    :
    let Cstar := Classical.choose (Classical.choose_spec
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (T : PParabolic.IntrinsicData n p), T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ ε C : ℝ, 0 < ε → 0 ≤ C →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let r : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)
      Summable bseq ∧ (∀ k, 0 < bseq k ∧
        PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
        bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k) ∧
      C*(∑' k, bseq k) < ε*a/2 ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
          {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ z ∈ V, ψ i z = a) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base+k-1)) (PParabolic.Boundary.Necessity.iterationTime (base+k)) ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r (k+1))) ×ˢ {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      ∀ m : ℕ, let I := Finset.range (m+1)
        let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
        let ψmax := I.sup' hI ψ
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ u f : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
            hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j S hS)) ∧
          (∀ j S (hS : b < S) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hS 0
              (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) w → w = paths j S hS) ∧
          (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ j, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u j z ∧ u j z ≤ a) ∧
          (∀ j S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j S hS).interior t) ∧
          (∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
            (ht : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
            paths j S hS ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2), ⟨ht0,ht⟩⟩ = 0) ∧
          (∀ j k, ∀ z ∈ PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            f j z = ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0) ∧
          ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
            (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤ C0*bseq k*r k^n := by
  classical
  let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
  let Cstar := Classical.choose (Classical.choose_spec hrec)
  have hCstar : 0 < Cstar := by
    obtain ⟨_c, _η, _hL, hpos, _rest⟩ := Classical.choose_spec (Classical.choose_spec hrec)
    exact hpos
  exact singular_tail_fixed_source_budget_structural hn p hpc hp2 Cstar hCstar

end Wiener.Necessity
end
