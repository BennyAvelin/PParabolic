/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.SingularTailBudgetIterationPotential
public import PParabolic.Boundary.Necessity.PotentialSingularBudget
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltyRepresentativeUniqueness
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Capacity Wiener.Evolution Wiener.LocalEnergy.Weak
open Wiener.Sufficiency Wiener.Evolution.Penalty Wiener.Replacement Wiener.LocalEnergy.Weak.Trace Wiener.LocalEnergy.Singular.Comparison
open Filter
open scoped Topology ENNReal BigOperators

/-- A finite family supported in the source bands vanishes on one common
terminal strip, with an endpoint determined by its last index. -/
private theorem singular_finite_source_terminal_strip {n : ℕ} (N m : ℕ)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hband : ∀ i, i ≤ m → ∀ z ∈ tsupport (ψ i),
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)) :
    let I := Finset.range (m+1)
    let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    ∃ δ : ℝ, 0 < δ ∧ ∀ x t, -δ < t → (I.sup' hI ψ) (x,t) = 0 := by
  classical
  let I := Finset.range (m+1)
  let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  change ∃ δ : ℝ, 0 < δ ∧ ∀ x t, -δ < t → (I.sup' hI ψ) (x,t) = 0
  let δ := 3 * PParabolic.Capacity.Necessity.dyadicTime ((N+m : ℕ):ℤ) / 2
  have hδ : 0 < δ := by dsimp [δ]; have := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N+m : ℕ):ℤ); positivity
  refine ⟨δ, hδ, ?_⟩
  intro x t ht
  have hz (i : ℕ) (hi : i ∈ Finset.range (m+1)) : ψ i (x,t) = 0 := by
    have him : i ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
    have hmono : PParabolic.Capacity.Necessity.dyadicTime ((N+m : ℕ):ℤ) ≤ PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) := by
      unfold PParabolic.Capacity.Necessity.dyadicTime
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact_mod_cast (show -((N+m : ℕ):ℤ) ≤ -((N+i : ℕ):ℤ) by omega)
    have hnot : (x,t) ∉ tsupport (ψ i) := by
      intro hs
      have h := (hband i him (x,t) hs).2
      dsimp only [δ] at ht
      push_cast at hmono h ht
      linarith
    by_contra hn
    exact hnot (subset_tsupport (ψ i) (by simpa only [Function.mem_support] using hn))
  rw [Finset.sup'_apply]
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hI (fun i => ψ i (x,t))
  exact he.trans (hz i hi)

/-- On the terminal strip, the actual penalty source vanishes wherever the
penalty representative is nonnegative. -/
private theorem singular_finite_penalty_source_terminal_strip {n : ℕ} (N m : ℕ)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hband : ∀ i, i ≤ m → ∀ z ∈ tsupport (ψ i),
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)) :
    let I := Finset.range (m+1)
    let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ) (q : ℕ) x t,
      -δ < t → 0 ≤ u (x,t) →
      ((q+1:ℕ):ℝ) * max ((I.sup' hI ψ) (x,t) - u (x,t)) 0 = 0 := by
  obtain ⟨δ,hδ,hzero⟩ := singular_finite_source_terminal_strip N m ψ hband
  refine ⟨δ,hδ,?_⟩
  intro u q x t ht hu
  rw [hzero x t ht]
  simp only [zero_sub, max_eq_right (neg_nonpos.mpr hu), mul_zero]
/-- The fixed family’s inner and outer bands supply one common terminal strip. -/
private theorem singular_finite_source_strip_of_neighborhoods {n : ℕ} (N m : ℕ)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
    (hcover : ∀ i, i ≤ m → tsupport (ψ i) ⊆ O i ∪ L i)
    (hbands : ∀ i, i ≤ m → ∀ z ∈ O i ∪ L i,
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)) :
    let I := Finset.range (m+1)
    let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    (∀ x t, t ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) → (I.sup' hI ψ) (x,t) = 0) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ) (q : ℕ) x t,
      -δ < t → 0 ≤ u (x,t) →
      ((q+1:ℕ):ℝ) * max ((I.sup' hI ψ) (x,t) - u (x,t)) 0 = 0 := by
  have hb : ∀ i, i ≤ m → ∀ z ∈ tsupport (ψ i),
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2) := by
    intro i hi z hz
    exact hbands i hi z (hcover i hi hz)
  constructor
  · apply PParabolic.Boundary.Internal.Necessity.singular_tail_max_zero_at_initial_time
    intro i hi
    exact hb i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)
  · exact singular_finite_penalty_source_terminal_strip N m ψ hb

/-- Any actual penalty path for this finite family has zero trace at the
first iteration time; uniqueness identifies it with the zero path. -/
private theorem singular_finite_penalty_path_initial_trace {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (N m : ℕ) (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (hb : b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
    (hψdata : ∀ i, i ≤ m → ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a)
    (href : ∀ i, i ≤ m → O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hband : ∀ i, i ≤ m → ∀ z ∈ O i ∪ L i,
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2))
    (hpE : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (q : ℕ) (T : ℝ) (hT : b < T) (ht : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hsol : let I := Finset.range (m+1)
      let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) (I.sup' hI ψ)) P) :
    P ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2), ⟨hb.le,ht⟩⟩ = 0 := by
  classical
  let I := Finset.range (m+1)
  let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hdata : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := by
    intro i hi
    exact hψdata i (by simpa only [I, Finset.mem_range, Nat.lt_succ_iff] using hi)
  have hwindow : ∀ i ∈ I, O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro i hi
    exact href i (by simpa only [I, Finset.mem_range, Nat.lt_succ_iff] using hi)
  have htimes : ∀ i ∈ I, ∀ z ∈ tsupport (ψ i),
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2) := by
    intro i hi z hz
    have him : i ≤ m := by simpa only [I, Finset.mem_range, Nat.lt_succ_iff] using hi
    exact hband i him z ((hψdata i him).2.2.1 hz)
  obtain ⟨_hpE',paths,_hsol,huniq,hzero⟩ :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_penalty_initial_trace hn p hpc hp2 N R b c a hR hbc ha hb I hI ψ O L hdata hwindow htimes
  have heq : P = paths q T hT := huniq q T hT P hsol
  rw [heq]
  exact hzero q T hT ht

private theorem singular_finite_forcing_mass_with_identity {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (N : ℕ) (R b c a C0 : ℝ) (hbc : b < c)
    (bseq : ℕ → ℝ) (hbseq : ∀ k, 0 < bseq k)
    (hwin : ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Icc (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1)) (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k)) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (j : ℕ) (u g : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbc 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) P)
    (hu : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hubound : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u y ∧ u y ≤ a)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] P.interior t)
    (hsource : ∀ k, ∀ z ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g z = ((j+1:ℕ):ℝ)*max (ψ z-u z) 0)
    (hbudget : ∀ k, (∫ z in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g z ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))^n) :
    ∃ (f : PParabolic.Space n × ℝ → ℝ)
      (z : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
      (d : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)),
      Measurable f ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
        (fun y => f (y.1,y.2.val)) z d ∧
      (∀ᵐ y ∂(volume.prod volume), y ∈ PParabolic.euclideanBall R ×ˢ Ioo b c →
        0 ≤ f y ∧ f y ≤ ((j+1:ℕ):ℝ)*a) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) ∧
      (∀ y ∈ PParabolic.euclideanBall R ×ˢ Ioo b c,
        f y = ((j+1:ℕ):ℝ) * max (ψ y-u y) 0) ∧
      ∀ k, (∫ y, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)))
        (PParabolic.Boundary.Necessity.iterationTime (((N:ℤ)-1+k)-1))
        (PParabolic.Boundary.Necessity.iterationTime (((N:ℤ)-1+k)-1)+2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k))) ≤
        C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))^n := by
  obtain ⟨f,z,d,hfm,hfb,hW,he,hpb,hfeq⟩ :=
    PParabolic.Obstacle.Internal.Necessity.penalty_actual_forcing_energy_witness hn p hp R b c a hbc ψ hψ hψbound j u P hsol hu hubound hrep
  refine ⟨f,z,d,hfm,hW,he,hfb,hpb,hfeq,?_⟩
  intro k
  let i : ℤ := (N:ℤ)-1+k
  let r : ℝ := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) i
  have hi : (N:ℤ)-1 ≤ i := by dsimp [i]; omega
  have hk : (i-((N:ℤ)-1)).toNat = k := by dsimp [i]; omega
  have hw := PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_window_geometry N p R b c bseq hbseq hwin i hi
  simp only [hk] at hw
  have hfg : ∀ y ∈ PParabolic.euclideanBall (n := n) r ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime i) (-2*PParabolic.Capacity.Necessity.dyadicTime i), f y = g y := by
    intro y hy
    have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities i
    have ht : PParabolic.Boundary.Necessity.iterationTime (i-1)+2*PParabolic.Capacity.Necessity.dyadicTime i = PParabolic.Boundary.Necessity.iterationTime i := by rw [hid.1,hid.2.1]; ring
    have hy' : y ∈ closure (PParabolic.euclideanBall (n := n) r) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (i-1)) (PParabolic.Boundary.Necessity.iterationTime (i-1)+2*PParabolic.Capacity.Necessity.dyadicTime i) := by
      refine ⟨subset_closure hy.1,?_,?_⟩
      · rw [hid.1]; exact hy.2.1.le
      · rw [ht,hid.2.1]; exact hy.2.2.le
    have hQ := hw.2.2.2.2.1 hy'
    rw [hfeq y hQ, hsource k y hy]
  exact PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_mass_transport (PParabolic.euclideanBall (n := n) r)
    (PParabolic.Analysis.isOpen_euclideanBall r).measurableSet i f g _ hfg (hbudget k)


private theorem singular_finite_penalty_origin_estimate_from_budget {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (N : ℕ) (R b c a C0 : ℝ) (hbc : b < c) (hR : 0 < R) (hbneg : b < 0)
    (hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c)
    (bseq : ℕ → ℝ)
    (hbseq : ∀ k, 0 < bseq k ∧ PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
      bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k)
    (hsum : Summable bseq)
    (hwin : ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Icc (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1)) (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k)) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hterminal : ∃ δ : ℝ, 0 < δ ∧ ∀ x t, -δ < t → ψ (x,t) = 0)
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (q : ℕ) (u g : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbc 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) ψ) P)
    (hu : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hubound : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u y ∧ u y ≤ a)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] P.interior t)
    (hzero : P ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0)
    (hsource : ∀ k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g y = ((q+1:ℕ):ℝ)*max (ψ y-u y) 0)
    (hbudget : ∀ k, (∫ y in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g y ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))^n) :
    let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
    let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
    let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
    let Cθ := Classical.choose hstep
    u (0,0) ≤ (Cθ * (C0 ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) +
      (2 : ℝ) ^ (1 / (2 - p.val)))) * (∑' k, bseq k) := by
  classical
  let base : ℤ := (N:ℤ)-1
  let β : ℤ → ℝ := fun j => bseq (j-base).toNat
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
  have hβ := PParabolic.Boundary.Internal.Necessity.singular_tail_integer_reindex N bseq (PParabolic.Capacity.Necessity.regularizationAlpha p.val) hbseq hsum
  have hb : ∀ j, base ≤ j → 0 < β j := hβ.1
  have hratio : ∀ j, base ≤ j → PParabolic.Capacity.Necessity.regularizationAlpha p.val*β j ≤ β (j+1) ∧
      β (j+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*β j := hβ.2.1
  have hs : Summable (fun j : {j : ℤ // base ≤ j} => β j.val) := hβ.2.2.1
  have hbp : ∀ k, 0 < bseq k := fun k => (hbseq k).1
  obtain ⟨f,z,d,hfm,hW,he,hfglobal,hPglobal,hfeq,hMassNat⟩ :=
    singular_finite_forcing_mass_with_identity hn p hp N R b c a C0 hbc bseq hbp hwin ψ hψ hψbound q u g P hsol hu hubound hrep hsource hbudget
  have hGeo (j : ℤ) (hj : base ≤ j) :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_window_geometry N p R b c bseq hbp hwin j hj
  let w (j : ℤ) : ℝ := PParabolic.Boundary.Necessity.iterationTime (j-1)+2*PParabolic.Capacity.Necessity.dyadicTime j
  let Pj (j : ℤ) (hj : base ≤ j) : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (hGeo j hj).2.2.2.2.2 (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P (hGeo j hj).2.2.1.le (hGeo j hj).2.2.2.1.le)
  have hlocal : ∀ (j : ℤ) (hj : base ≤ j),
      ∃ (z' : PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (r j)))
        (d' : PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall (r j)) (PParabolic.Analysis.isBounded_euclideanBall (r j))),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (r j)) (PParabolic.Analysis.isBounded_euclideanBall (r j)) hp (Pj j hj) z' d' ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (r j)) (PParabolic.Analysis.isBounded_euclideanBall (r j)) hp
        (fun y => f (y.1,y.2.val)) z' d' ∧
      ((Pj j hj) (PParabolic.FunctionSpaces.Evolution.initialTime (hGeo j hj).2.1) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r j))]
        (fun x => u (x,PParabolic.Boundary.Necessity.iterationTime (j-1))) ∧
      ((Pj j hj) (PParabolic.FunctionSpaces.Evolution.terminalTime (hGeo j hj).2.1) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r j))]
        (fun x => u (x,PParabolic.Boundary.Necessity.iterationTime j)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r j)),
        0 ≤ (Pj j hj).interior t x ∧ (Pj j hj).interior t x ≤ a := by
    intro j hj
    have hgeo := hGeo j hj
    have hcont : ContinuousOn u (closure (PParabolic.euclideanBall (n := n) (r j)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j)) := by
      apply hu.mono
      intro y hy
      have hy' := hgeo.2.2.2.2.1 hy
      exact ⟨hy'.1,hy'.2.1⟩
    have hbound : ∀ y ∈ PParabolic.euclideanBall (n := n) (r j) ×ˢ Ioo (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j),
        0 ≤ u y ∧ u y ≤ a := by
      intro y hy
      have hy' := hgeo.2.2.2.2.1 ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
      exact hubound y ⟨hy'.1,hy'.2.1⟩
    have hrep' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t.val) :=
      hrep.mono (fun _ h => h.symm)
    have hw := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_forced_window hn p hp R b c (r j) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) a
      hgeo.2.2.2.2.2 hgeo.2.2.1.le hgeo.2.1 hgeo.2.2.2.1.le u f P z d hW he hrep' hcont hbound
    have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities j
    have ht : w j = PParabolic.Boundary.Necessity.iterationTime j := by dsimp [w]; rw [hid.1,hid.2.1]; ring
    simpa only [Pj,ht] using hw
  choose z' d' hW' he' hinit hterm hPbound using hlocal
  have hfacts : ∀ (j : ℤ) (hj : base ≤ j),
      AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) => f (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j)) ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j), 0 ≤ f (y.1,y.2.val)) ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j), |f (y.1,y.2.val)| ≤ ((q+1:ℕ):ℝ)*a) := by
    intro j hj
    have hgeo := hGeo j hj
    apply PParabolic.Boundary.Internal.Necessity.singular_tail_window_forcing_facts (PParabolic.euclideanBall R) (PParabolic.euclideanBall (r j))
      (PParabolic.Analysis.isOpen_euclideanBall (r j)).measurableSet b c _ _ _ ?_ f hfm hfglobal
    intro y hy
    have h := hgeo.2.2.2.2.1 ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    exact h
  have hMass : ∀ (j : ℤ) (_hj : base ≤ j),
      (∫ y, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j)) ≤
        C0*β j*(r j)^(n:ℝ) := by
    intro j hj
    let k := (j-base).toNat
    have hk : base+(k:ℤ) = j := by dsimp [k]; omega
    have hh := hMassNat k
    rw [hk] at hh
    simpa only [r,β,k,Real.rpow_natCast] using hh
  have hzeroU : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r base)),
      u (x,PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) = 0 := by
    have hj : base ≤ base := le_rfl
    have hg := hGeo base hj
    have hindex : base-1 = (N:ℤ)-2 := by dsimp [base]; omega
    have hcont : ContinuousOn u (closure (PParabolic.euclideanBall (n := n) (r base)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base-1)) (w base)) := by
      apply hu.mono
      intro y hy
      have hh := hg.2.2.2.2.1 hy
      exact ⟨hh.1,hh.2.1⟩
    have hrep' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t.val) :=
      hrep.mono (fun _ h => h.symm)
    have hz : P ⟨PParabolic.Boundary.Necessity.iterationTime (base-1),⟨hg.2.2.1.le,hg.2.1.le.trans hg.2.2.2.1.le⟩⟩ = 0 := by
      simpa only [hindex] using hzero
    have hh := PParabolic.Boundary.Internal.Necessity.continuous_source_zero_initial_restricted
      (PParabolic.Analysis.isOpen_euclideanBall (r base)).measurableSet
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) (r base)).isCompact_closure hg.2.2.2.2.2
      hg.2.2.1.le hg.2.1 hg.2.2.2.1.le u hcont P hrep' hz
    simpa only [hindex] using hh
  have hres := PParabolic.Boundary.Internal.Necessity.iteration_nested_balls_source n N p C0 hn hpc hp2 β hb hratio u f a (((q+1:ℕ):ℝ)*a)
    Pj z' d' hW' he' hinit hterm hzeroU hPbound
    (fun j hj => (hfacts j hj).1) (fun j hj => (hfacts j hj).2.2)
    (fun j hj => (hfacts j hj).2.1) hMass hs
  obtain ⟨Cθ,hCθ,_hzero',_hmono,_hnonneg,_hexcess,_hlevel,_htime,_hlimit,hrest⟩ := hres
  obtain ⟨δ,hδ,hterminal'⟩ := hterminal
  have hvanish : ∃ δ : ℝ, 0 < δ ∧ ∀ (j : ℤ), base ≤ j →
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j),
        -δ < y.2.val → f (y.1,y.2.val) = 0 := by
    refine ⟨δ,hδ,?_⟩
    intro j hj
    have hg := hGeo j hj
    have hAE : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j),
        -δ < y.2 → f y = 0 := by
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) =
          (volume.prod volume).restrict (PParabolic.euclideanBall (r j) ×ˢ Ioo (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j)) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      rw [hμ]
      filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall (n := n) (r j)).measurableSet.prod measurableSet_Ioo)] with y hy
      intro ht
      have hy' := hg.2.2.2.2.1 ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
      have hu0 := (hubound y ⟨hy'.1,hy'.2.1⟩).1
      rw [hfeq y hy', hterminal' y.1 y.2 ht]
      simp only [zero_sub, max_eq_right (neg_nonpos.mpr hu0), mul_zero]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := PParabolic.euclideanBall (r j)) (b := PParabolic.Boundary.Necessity.iterationTime (j-1)) (T := w j)).mpr hAE
  have hcont : ∃ D : Set (PParabolic.Space n × ℝ), IsOpen D ∧ (0,0) ∈ D ∧ ContinuousOn u D := by
    refine ⟨PParabolic.Analysis.Comparison.continuationCylinder R b, ?_, ?_, hu⟩
    · exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
    · refine ⟨?_, hbneg⟩
      change PParabolic.spatialLength (0 : PParabolic.Space n) < R
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec, WithLp.toLp_zero, norm_zero] using hR
  have hbound := ((hrest hvanish).2 hcont).2
  rw [hCθ] at hbound
  rw [hβ.2.2.2] at hbound
  exact hbound

/-- The source regularization controls the entire iteration tail by the
original zero-extended finite increment family, with a uniform multiplier. -/
private theorem singular_finite_regularized_sum_bound (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (N : ℕ) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d)
    (hne : ∃ i, 0 < d i) (C : ℝ) (hC : 0 ≤ C) :
    let α := PParabolic.Capacity.Necessity.regularizationAlpha p.val
    let K := 2 / (α * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let b : ℕ → ℝ := fun j => PParabolic.Capacity.Necessity.regularizedSequence α K d j
    Summable b ∧
    (∑' j, b j) ≤ K * ((1+α)/(1-α)) * (∑' i, d i) ∧
    C * (∑' j, b j) ≤ (C * (K * ((1+α)/(1-α)))) * (∑' i, d i) := by
  let α := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let K := 2 / (α * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  have hK : 0 < K := by dsimp [K,α,PParabolic.Capacity.Necessity.regularizationAlpha,PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  have hreg := PParabolic.Boundary.Internal.Necessity.sequence_regularization_source ((N:ℤ)-1) p.val K p.one_lt hp2 hK d hd hs hne
  refine ⟨hreg.2.2.1, hreg.2.2.2.1, ?_⟩
  have h := mul_le_mul_of_nonneg_left hreg.2.2.2.1 hC
  simpa only [mul_assoc] using h

/-- The open iteration cylinders in the fixed reference construction provide
closed interior windows, using its earlier initial time and positive final time. -/
private theorem singular_finite_closed_iteration_windows {n : ℕ} (N : ℕ) (p : PParabolic.Exponent)
    (R b c : ℝ) (bseq : ℕ → ℝ)
    (hb : b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (hc : 0 < c)
    (hopen : ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) :
    ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Icc (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1)) (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k)) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
  intro k z hz
  let j : ℤ := (N:ℤ)-1+k
  have ht0 : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ PParabolic.Boundary.Necessity.iterationTime (j-1) := by
    have hmono : PParabolic.Capacity.Necessity.dyadicTime (j-1) ≤ PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-2) := by
      unfold PParabolic.Capacity.Necessity.dyadicTime
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact_mod_cast (show -(j-1) ≤ -((N:ℤ)-2) by dsimp [j]; omega)
    dsimp only [PParabolic.Boundary.Necessity.iterationTime]
    linarith
  have htn : PParabolic.Boundary.Necessity.iterationTime j < 0 := by
    dsimp [PParabolic.Boundary.Necessity.iterationTime]
    have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j
    linarith
  have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j
  have hmid : -4*PParabolic.Capacity.Necessity.dyadicTime j < -3*PParabolic.Capacity.Necessity.dyadicTime j ∧ -3*PParabolic.Capacity.Necessity.dyadicTime j < -2*PParabolic.Capacity.Necessity.dyadicTime j := by
    constructor <;> linarith
  have hmid' : (z.1, -3*PParabolic.Capacity.Necessity.dyadicTime j) ∈ closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) := ⟨hz.1,hmid⟩
  have hsp := (hopen k) hmid'
  have htime0 : b < PParabolic.Boundary.Necessity.iterationTime (j-1) := hb.trans_le ht0
  have htime1 : PParabolic.Boundary.Necessity.iterationTime j < c := htn.trans hc
  exact ⟨hsp.1,htime0.trans_le hz.2.1,hz.2.2.trans_lt htime1⟩

/-- The fixed-reference initial time lies before the first iteration slice. -/
private theorem singular_reference_initial_time_margin (N : ℕ) (b : ℝ)
    (hb : b < -10 * PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) :
    b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < 0 := by
  have h1 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor (N:ℤ)
  have h2 := PParabolic.Capacity.Internal.Necessity.dyadicTime_predecessor ((N:ℤ)-1)
  have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (N:ℤ)
  have he : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) = -8 * PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) := by
    unfold PParabolic.Boundary.Necessity.iterationTime
    have ht : (N:ℤ)-1-1 = (N:ℤ)-2 := by omega
    rw [ht] at h2
    linarith
  rw [he]
  constructor <;> linarith

/-- Internal assembly for a fixed family; the local budget is supplied by the
source estimates, giving the singular iteration bound. -/
private theorem singular_finite_fixed_family_estimate_from_budget {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (N M : ℕ) (R b c a C0 : ℝ) (hR : 0 < R) (ha : 0 < a) (hc : 0 < c)
    (hb : b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) (hC0 : 0 ≤ C0)
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d) (hne : ∃ i, 0 < d i)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
    (hψdata : ∀ i, i ≤ M → ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a)
    (href : ∀ i, i ≤ M → O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hband : ∀ i, i ≤ M → ∀ z ∈ O i ∪ L i,
      z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2))
    (hopen : let K := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      ∀ (k : ℕ), closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val
        (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) ((N:ℤ)-1+k))) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (q : ℕ) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hubound : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u y ∧ u y ≤ a)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c)
    (hsol : let I := Finset.range (M+1)
      let hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inl ⟨hpc,hp2⟩))
        (show b < c from lt_trans (singular_reference_initial_time_margin N b hb).2 hc)
        0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) (I.sup' hI ψ)) P)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] P.interior t)
    (hbudget : let K := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let I := Finset.range (M+1)
      let hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      ∀ (k : ℕ), let r := PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) ((N:ℤ)-1+k)
        (∫ y in PParabolic.euclideanBall r ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
          ((q+1:ℕ):ℝ)*max ((I.sup' hI ψ) y-u y) 0 ∂(volume.prod volume)) ≤
          C0*(PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k)*r^n) :
    let α := PParabolic.Capacity.Necessity.regularizationAlpha p.val
    let K := 2/(α * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence α K d k
    let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
    let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
    let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let Cθ := Classical.choose (PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1)
    let C := Cθ*(C0^(p.val/(p.val+(n:ℝ)*(p.val-2)))+(2:ℝ)^(1/(2-p.val)))
    u (0,0) ≤ C*(∑' k, bseq k) ∧
      C*(∑' k, bseq k) ≤ (C*(K*((1+α)/(1-α))))*(∑' i, d i) := by
  classical
  let α := PParabolic.Capacity.Necessity.regularizationAlpha p.val
  let K := 2/(α*PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence α K d k
  let I := Finset.range (M+1)
  let hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let ψmax := I.sup' hI ψ
  have hK : 0 < K := by dsimp [K,α,PParabolic.Capacity.Necessity.regularizationAlpha,PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  have hreg := PParabolic.Boundary.Internal.Necessity.sequence_regularization_source ((N:ℤ)-1) p.val K p.one_lt hp2 hK d hd hs hne
  have hbseq : ∀ k, 0 < bseq k ∧ α*bseq k ≤ bseq (k+1) ∧ bseq (k+1) ≤ α⁻¹*bseq k :=
    fun k => ⟨hreg.1 k,hreg.2.1 k⟩
  have hsum : Summable bseq := hreg.2.2.1
  have hmargin := singular_reference_initial_time_margin N b hb
  have hbc : b < c := hmargin.2.trans hc
  have h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c := by
    have hp := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N:ℤ)-2)
    dsimp [PParabolic.Boundary.Necessity.iterationTime]
    linarith
  have hwin := singular_finite_closed_iteration_windows N p R b c bseq hmargin.1 hc hopen
  have hψcont : Continuous ψmax := by
    refine Finset.sup'_induction hI ψ (p := fun f : PParabolic.Space n × ℝ → ℝ => Continuous f) ?_ ?_
    · intro f hf g hg; exact hf.max hg
    · intro i hi
      exact (hψdata i (by simpa only [I,Finset.mem_range,Nat.lt_succ_iff] using hi)).1.continuous
  have hψbound : ∀ y, 0 ≤ ψmax y ∧ ψmax y ≤ a := by
    refine Finset.sup'_induction hI ψ (p := fun f : PParabolic.Space n × ℝ → ℝ => ∀ y, 0 ≤ f y ∧ f y ≤ a) ?_ ?_
    · intro f hf g hg y
      exact ⟨le_max_of_le_left (hf y).1,max_le (hf y).2 (hg y).2⟩
    · intro i hi
      exact (hψdata i (by simpa only [I,Finset.mem_range,Nat.lt_succ_iff] using hi)).2.2.2
  have hterminal := singular_finite_source_terminal_strip N M ψ (by
    intro i hi z hz
    exact hband i hi z ((hψdata i hi).2.2.1 hz))
  have htrace := singular_finite_penalty_path_initial_trace hn p hpc hp2 N M R b c a hR hbc ha.le
    hmargin.1 ψ O L hψdata href hband _ q c hbc h0c P hsol
  let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
  let C := (Classical.choose hstep)*(C0^(p.val/(p.val+(n:ℝ)*(p.val-2)))+(2:ℝ)^(1/(2-p.val)))
  have hC : 0 ≤ C := by
    have hθ := (Classical.choose_spec hstep).1
    dsimp [C]
    positivity
  have hsumle := singular_finite_regularized_sum_bound p hp2 N d hd hs hne C hC
  have hbound := singular_finite_penalty_origin_estimate_from_budget hn p hpc hp2
    (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inl ⟨hpc,hp2⟩)) N R b c a C0 hbc hR hmargin.2
    hmargin.1.le h0c bseq hbseq hsum hwin ψmax hψcont hterminal hψbound q u
    (fun y => ((q+1:ℕ):ℝ)*max (ψmax y-u y) 0) P hsol hu hubound hrep htrace
    (by intros; rfl) hbudget
  exact ⟨hbound,hsumle.2.2⟩

private theorem singular_fixed_family_local_raw_energy {n : ℕ} (N : ℕ) (p : PParabolic.Exponent)
    (R b c : ℝ) (bseq : ℕ → ℝ) (hbseq : ∀ k, 0 < bseq k)
    (hb : b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (hc : 0 < c)
    (hopen : ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) u G)
    (heq : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall R) b (c+1) u f G) :
    ∀ k : ℕ, let j : ℤ := (N:ℤ)-1+k
      let r := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) j
      let s := PParabolic.Boundary.Necessity.iterationTime (j-1)
      let t := PParabolic.Boundary.Necessity.iterationTime (j-1)+2*PParabolic.Capacity.Necessity.dyadicTime j
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall r) s t u G ∧
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall r) s t u f G := by
  have hwin := singular_finite_closed_iteration_windows N p R b c bseq hb hc hopen
  intro k
  let j : ℤ := (N:ℤ)-1+k
  have hj : (N:ℤ)-1 ≤ j := by dsimp [j]; omega
  have hgeo := PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_window_geometry N p R b c bseq hbseq hwin j hj
  have hk : (j-((N:ℤ)-1)).toNat = k := by dsimp [j]; omega
  simp only [hk] at hgeo
  let r := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) j
  let s := PParabolic.Boundary.Necessity.iterationTime (j-1)
  let t := s + 2*PParabolic.Capacity.Necessity.dyadicTime j
  have hst : s < t := hgeo.2.1
  have hclose : closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) s t) =
      closure (PParabolic.euclideanBall (n := n) r) ×ˢ Icc s t := by
    rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hst.ne]
  have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) s t)) := by
    rw [hclose]
    exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).isCompact_closure.prod isCompact_Icc
  have hsubset : closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) s t) ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1) := by
    rw [hclose]
    intro z hz
    have hh := hgeo.2.2.2.2.1 hz
    exact ⟨hh.1,hh.2.1,by linarith [hh.2.2]⟩
  refine ⟨hG.2 (PParabolic.euclideanBall r) (PParabolic.Analysis.isOpen_euclideanBall r) s t hst hcompact hsubset,?_⟩
  exact heq.restrict hgeo.2.2.2.2.2 hgeo.2.2.1.le (by linarith [hgeo.2.2.2.1])

/-- For any reference carrying the fixed source family, the ambient penalty
construction supplies the actual paths and continuous representatives, with
zero initial trace and a source-free terminal weak equation. -/
private theorem singular_fixed_family_actual_trace_and_equation {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (T : PParabolic.IntrinsicData n p)
    (hscale : T.scale = Classical.choose
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))
    (hthreshold : T.threshold = Classical.choose (Classical.choose_spec
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩))))
    (a : ℝ) (ha : 0 < a) (N m : ℕ) (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hs : Summable d) (hne : ∃ i, 0 < d i)
    (O L : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hdata : ∀ i, i ≤ m-N → ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a)
    (hband : ∀ i, i ≤ m-N → ∀ z ∈ O i ∪ L i,
      z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2))
    (Rmin bmax c : ℝ) (hRmin : 0 < Rmin) (hbmax : bmax < 0) (hc : 0 < c)
    (hwindow : let K := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
      let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
        (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
      ∀ R b : ℝ, Rmin ≤ R → b ≤ bmax →
        b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧ T.theta ⊆ PParabolic.euclideanBall R ×ˢ Ioi b ∧
        (∀ i, i ≤ m-N → O i ∪ L i ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ i, i ≤ m-N → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ i, i ≤ m-N → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
          Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
            PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ k : ℕ, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
          Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
            PParabolic.euclideanBall R ×ˢ Ioo b c)) :
    ∀ (R b : ℝ) (hRref : Rmin ≤ R) (hbref : b ≤ bmax),
      let I := Finset.range (m-N+1)
      let hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      let ψmax := I.sup' hI ψ
      ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        (∀ q t (ht : b < t), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE ht 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) ψmax) (paths q t ht)) ∧
        (∀ q, ContinuousOn (u q) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
        (∀ q t (ht : b < t), ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t,
          (fun x => u q (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths q t ht).interior s) ∧
        (∀ q z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u q z ∧ u q z ≤ a) ∧
        (∀ q, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) (u q) (G q)) ∧
        (∀ q k : ℕ, let j : ℤ := (N:ℤ)-1+k
          let r := PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val)
            (2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)) d k) j
          let s := PParabolic.Boundary.Necessity.iterationTime (j-1)
          let t := s+2*PParabolic.Capacity.Necessity.dyadicTime j
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall r) s t (u q) (G q) ∧
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall r) s t (u q)
            (fun z => ((q+1:ℕ):ℝ)*max (ψmax z-u q z) 0) (G q)) ∧
        (∃ t0 : ℝ, b ≤ t0 ∧ t0 < 0 ∧ ∀ q,
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall R) t0 (c+1) (u q) (fun _ => 0) (G q)) ∧
        (∀ q t (ht : b < t) (h0 : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ t),
          (paths q t ht) ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),
            ⟨(singular_reference_initial_time_margin N b ((hwindow R b hRref hbref).1)).1.le,h0⟩⟩ = 0) := by
  classical
  intro R b hRref hbmax'
  have hR : 0 < R := hRmin.trans_le hRref
  have hbneg : b < 0 := hbmax'.trans_lt hbmax
  obtain ⟨hb10,hbc,_hΘ,href,hsupport,_hcap,hopen⟩ := hwindow R b hRref hbmax'
  have hfamily : ∀ i, i ≤ m-N → ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧
      HasCompactSupport (ψ i) ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := by
    intro i hi
    exact ⟨(hdata i hi).1,(hdata i hi).2.1,(hdata i hi).2.2.2⟩
  obtain ⟨hpE,paths,u,G,hsol,hcont,hrep,hbound,hG,hweak⟩ :=
    PParabolic.Boundary.Internal.Necessity.potential_singular_ambient_penalty_for_family hn p hpc hp2 T hscale hthreshold a ha N m d O L ψ
      hfamily Rmin bmax c hRmin hbmax hc hwindow R b hRref hbmax' c hc hsupport
  have hraw (q : ℕ) : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall R) b (c+1) (u q)
      (fun z => ((q+1:ℕ):ℝ)*max ((Finset.range (m-N+1)).sup'
        ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ z-u q z) 0) (G q) := by
    intro φ
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b (c+1) =
        volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    rw [hμ]
    exact hweak q φ
  let K : ℝ := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
  have hK : 0 < K := by dsimp [K,PParabolic.Capacity.Necessity.regularizationAlpha,PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  have hseq := PParabolic.Boundary.Internal.Necessity.sequence_regularization_source ((N:ℤ)-1) p.val K p.one_lt hp2 hK d hd hs hne
  have hlocal (q : ℕ) := singular_fixed_family_local_raw_energy N p R b c bseq
    hseq.1 (singular_reference_initial_time_margin N b hb10).1 hc hopen (u q)
    (fun z => ((q+1:ℕ):ℝ)*max ((Finset.range (m-N+1)).sup'
      ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ z-u q z) 0) (G q) (hG q) (hraw q)
  refine ⟨hpE,paths,u,G,hsol,hcont,(fun q t ht => (hrep q t ht).2),hbound,hG,hlocal,?_,?_⟩
  · obtain ⟨_hstart,δ,hδ,hzero⟩ := singular_finite_source_strip_of_neighborhoods N (m-N) ψ O L
      (fun i hi => (hdata i hi).2.2.1) hband
    let t0 := max b (-δ/2)
    have hbt : b ≤ t0 := le_max_left _ _
    have ht0 : t0 < 0 := max_lt hbneg (by linarith)
    have hδt : -δ < t0 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    refine ⟨t0,hbt,ht0,?_⟩
    intro q
    let I := Finset.range (m-N+1)
    let hI : I.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    have heq := hraw q
    let f : PParabolic.Space n × ℝ → ℝ := fun z => ((q+1:ℕ):ℝ)*max ((I.sup' hI ψ) z-u q z) 0
    have hlocal : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall R) t0 (c+1) (u q) f (G q) :=
      heq.restrict Subset.rfl hbt le_rfl
    intro φ
    have hsource : (∫ z, f z * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) t0 (c+1)) = 0 := by
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) t0 (c+1) =
          (volume.prod volume).restrict (PParabolic.euclideanBall R ×ˢ Ioo t0 (c+1)) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      rw [hμ]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet.prod measurableSet_Ioo)] with z hz
      have hzQ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := ⟨hz.1,hbt.trans_lt hz.2.1⟩
      have hf := hzero (u q) q z.1 z.2 (hδt.trans hz.2.1) (hbound q z hzQ).1
      have hf' : f z = 0 := by simpa only [f,I,Prod.mk.eta] using hf
      change f z * φ.val z = 0
      rw [hf',zero_mul]
    rw [hlocal φ,hsource]
    simp
  · intro q t ht h0
    exact singular_finite_penalty_path_initial_trace hn p hpc hp2 N (m-N) R b c a hR hbc ha.le
      (singular_reference_initial_time_margin N b hb10).1 ψ O L hdata href hband hpE q t ht h0
      (paths q t ht) (hsol q t ht)

/-- Singular-range iteration for the whole finite source interval, with the
same fixed family and constants for every admissible reference. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_singular_fixed_family_iteration {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    :
    let hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let recp := PParabolic.exists_capacitaryReception n hn p hp
    let Lrec := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    let K := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (T : PParabolic.IntrinsicData n p), T.scale = Lrec → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a) (N M : ℕ)
      (d : ℕ → ℝ) (O L : ℕ → Set (PParabolic.Space n × ℝ))
      (Rψ : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
    (∀ i, 0 ≤ d i) → Summable d → (∃ i, 0 < d i) →
    (∀ i, M < i → d i = 0) →
    (∀ i, i ≤ M →
      let j := N+i
      let ρ := PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i
      let E := T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
      IsCompact (O i) ∧ IsCompact (L i) ∧
      PParabolic.Capacity.Internal.Necessity.innerCore E ρ ⊆ interior (O i) ∧ PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ ⊆ interior (L i) ∧
      E ⊆ interior (O i) ∪ interior (L i) ∧
      L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧
        z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2)} ∧
      (PParabolic.Capacity.Internal.Necessity.outerRemainder E ρ = ∅ → L i = ∅) ∧
      O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)/2) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E ⊆ V ∧ ∀ z ∈ V, ψ i z = a) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧
      tsupport (ψ i) ⊆ PParabolic.euclideanBall Rψ ×ˢ (univ : Set ℝ) ∧
      let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ ((N:ℤ)-1) p.val K d i
      ∃ (hq : 0 < q) (hOc : IsCompact (O i))
        (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq)),
        let dO : PParabolic.CapacityDatum n := { PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq with
          compactSet := O i, isCompact := hOc, subset := hOQ }
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i) < ⊤ ∧
        ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO) (Subtype.val ⁻¹' O i)).toReal ≤
          2*T.threshold*q*ρ^n) →
    let base : ℤ := (N:ℤ)-1
    let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
    let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
    ∃ Rmin bmax c : ℝ, 0 < Rmin ∧ bmax < 0 ∧ 0 < c ∧
    bmax < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧
    (∀ i, i ≤ M → ∃ hq : 0 < PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i,
      ρ i = PParabolic.intrinsicRadius p (N+i)
        (PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i) hq) ∧
    (∀ Rref b : ℝ, Rmin ≤ Rref → b ≤ bmax →
      b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧
      T.theta ⊆ PParabolic.euclideanBall Rref ×ˢ Ioi b ∧
      (∀ i, i ≤ M → O i ∪ L i ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
      (∀ i, i ≤ M → tsupport (ψ i) ⊆ PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
      (∀ i, i ≤ M → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
        Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
          PParabolic.euclideanBall Rref ×ˢ Ioo b c) ∧
      (∀ k : ℕ, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
          PParabolic.euclideanBall Rref ×ˢ Ioo b c)) ∧
    ∀ Rref b : ℝ, Rmin ≤ Rref → b ≤ bmax →
    let I := Finset.range (M+1)
    let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    let ψmax := I.sup' hI ψ
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n Rref b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall Rref)
        (PParabolic.Analysis.isBounded_euclideanBall Rref) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp)
        hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j S hS)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder Rref b)) ∧
      (∀ j S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall Rref)]
          (paths j S hS).interior t) ∧
      (∀ j (P : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n Rref b) (v : PParabolic.Space n × ℝ → ℝ),
        (∀ S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall Rref)
          (PParabolic.Analysis.isBounded_euclideanBall Rref) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp)
          hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (P S hS)) →
        ContinuousOn v (PParabolic.Analysis.Comparison.continuationCylinder Rref b) →
        (∀ S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall Rref)] (P S hS).interior t) →
        EqOn (u j) v (PParabolic.Analysis.Comparison.continuationCylinder Rref b)) ∧
      (∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
        ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0 ∂(volume.prod volume)) ≤
          C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n) ∧
      let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
      let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
      let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
      let Cθ := Classical.choose (PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1)
      let C := Cθ*(C0^(p.val/(p.val+(n:ℝ)*(p.val-2)))+(2:ℝ)^(1/(2-p.val)))
      (∀ j, u j (0,0) ≤ C*(∑' k : ℕ, PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k)) ∧
      (C*(∑' k : ℕ, PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) ≤
        (C*(K*((1+PParabolic.Capacity.Necessity.regularizationAlpha p.val)/(1-PParabolic.Capacity.Necessity.regularizationAlpha p.val))))*(∑' i, d i)) ∧
      (C*(∑' k : ℕ, PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) ≤
          (C*(K*((1+PParabolic.Capacity.Necessity.regularizationAlpha p.val)/(1-PParabolic.Capacity.Necessity.regularizationAlpha p.val)))) *
            (∑ i ∈ Finset.range (M+1), d i)) ∧
      ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Rref) b (c+1)) (u j) (G j)) ∧
        (∀ j k : ℕ, let i : ℤ := (N:ℤ)-1+k
          let rr := PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) i
          let s := PParabolic.Boundary.Necessity.iterationTime (i-1)
          let t := s+2*PParabolic.Capacity.Necessity.dyadicTime i
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall rr) s t (u j) (G j) ∧
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall rr) s t (u j)
            (fun z => ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0) (G j)) ∧
        (∃ t0 : ℝ, b ≤ t0 ∧ t0 < 0 ∧ ∀ j,
          PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p (PParabolic.euclideanBall Rref) t0 (c+1) (u j) (fun _ => 0) (G j)) ∧
        (∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
            (h0 : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
          (paths j S hS) ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨ht0,h0⟩⟩ = 0) := by
  classical
  have hbudget := PParabolic.Boundary.Internal.Necessity.potential_singular_fixed_family_budget hn p hpc hp2
  dsimp only at hbudget ⊢
  obtain ⟨C0,hC0,hsource⟩ := hbudget
  refine ⟨C0,hC0,?_⟩
  intro T hL hC a R0 ha N M d O L Rψ ψ hd hs hne hfinite hfamily
  obtain ⟨Rmin,bmax,c,hRm,hbm,hc,hbm10,hradius,href,hbudget⟩ :=
    hsource T hL hC a R0 ha N M d O L Rψ ψ hd hs hne hfamily
  refine ⟨Rmin,bmax,c,hRm,hbm,hc,hbm10,hradius,href,?_⟩
  intro Rref b hRref hb
  let m : ℕ := M
  have hm : m ≤ M := le_rfl
  obtain ⟨paths,u,hsol,hcont,hrep,huniq,hbud⟩ := hbudget m hm Rref b hRref hb
  obtain ⟨hb10,hbc,hΘ,hsets,hsupp,hcyl,hiter⟩ := href Rref b hRref hb
  let K : ℝ := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
  have hdata : ∀ i, i ≤ m → ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ L i ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := by
    intro i hi
    obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,_hband,_hempty,_hgeom,hsm,hcompact,
      hbound,_hnear,hsupport,_hspatial,_hcap⟩ := hfamily i (le_trans hi hm)
    exact ⟨hsm,hcompact,hsupport,hbound⟩
  have hband : ∀ i, i ≤ m → ∀ z ∈ O i ∪ L i,
      z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) := by
    intro i hi z hz
    obtain ⟨_hO,_hLc,_hci,_hfo,_hcover,hband,_hempty,hgeom,_hrest⟩ := hfamily i (le_trans hi hm)
    rcases hz with hzO | hzL
    · exact ⟨(hgeom hzO).2.1.le,(hgeom hzO).2.2.le⟩
    · exact (hband hzL).2
  have hwindow : let K := 2/(PParabolic.Capacity.Necessity.regularizationAlpha p.val*PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let ρ : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i
      let r : ℕ → ℝ := fun i => PParabolic.Capacity.Necessity.intrinsicRadius p.val
        (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d i) (base+i)
      ∀ R b : ℝ, Rmin ≤ R → b ≤ bmax →
        b < -10*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) ∧ b < c ∧ T.theta ⊆ PParabolic.euclideanBall R ×ˢ Ioi b ∧
        (∀ i, i ≤ m → O i ∪ L i ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ i, i ≤ m → tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ i, i ≤ m → closure (PParabolic.euclideanBall (n := n) (64*ρ i)) ×ˢ
          Ioo (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) ∧
        (∀ k : ℕ, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
          Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c) := by
    dsimp only
    intro R' b' hR' hb'
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := href R' b' hR' hb'
    exact ⟨h1,h2,h3,fun i hi => h4 i (le_trans hi hm),
      fun i hi => h5 i (le_trans hi hm),fun i hi => h6 i (le_trans hi hm),h7⟩
  obtain ⟨_hpE,pathsA,uA,G,hsolA,hcontA,hrepA,hboundsA,hG,hlocal,hhom,htrace⟩ :=
    Wiener.Necessity.singular_fixed_family_actual_trace_and_equation hn p hpc hp2 T hL hC a ha N (N+m) d hd hs hne O L ψ
      (by simpa only [show N+m-N=m by omega] using hdata)
      (by simpa only [show N+m-N=m by omega] using hband) Rmin bmax c hRm hbm hc
      (by simpa only [show N+m-N=m by omega] using hwindow) Rref b hRref hb
  simp only [show N+m-N=m by omega] at hsolA
  have huEq (j : ℕ) : EqOn (u j) (uA j) (PParabolic.Analysis.Comparison.continuationCylinder Rref b) :=
    huniq j (pathsA j) (uA j) (fun S hS => hsolA j S hS) (hcontA j)
      (fun S hS => hrepA j S hS)
  have huniqA (j : ℕ) (P : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n Rref b) (v : PParabolic.Space n × ℝ → ℝ)
      (hP : ∀ S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall Rref)
        (PParabolic.Analysis.isBounded_euclideanBall Rref) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inl ⟨hpc,hp2⟩))
        hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ((Finset.range (m+1)).sup'
          ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ)) (P S hS))
      (hv : ContinuousOn v (PParabolic.Analysis.Comparison.continuationCylinder Rref b))
      (hvrep : ∀ S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
        (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall Rref)] (P S hS).interior t) :
      EqOn (uA j) v (PParabolic.Analysis.Comparison.continuationCylinder Rref b) :=
    (huEq j).symm.trans (huniq j P v hP hv hvrep)
  have hbudA (j k : ℕ) :
      (∫ z in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val
          (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) ((N:ℤ)-1+k)) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
        ((j+1:ℕ):ℝ)*max (((Finset.range (m+1)).sup'
          ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ) z-uA j z) 0 ∂(volume.prod volume)) ≤
        C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k *
          (PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) ((N:ℤ)-1+k))^n := by
    let B : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val
      (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) ((N:ℤ)-1+k)) ×ˢ
        Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k))
    have hB : MeasurableSet B := (PParabolic.Analysis.isOpen_euclideanBall _).measurableSet.prod measurableSet_Ioo
    have heq := MeasureTheory.setIntegral_congr_fun (μ := (volume : Measure (PParabolic.Space n)).prod volume) hB
      (show ∀ z ∈ B, ((j+1:ℕ):ℝ)*max (((Finset.range (m+1)).sup'
        ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ) z-uA j z) 0 =
        ((j+1:ℕ):ℝ)*max (((Finset.range (m+1)).sup'
        ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ) z-u j z) 0 from by
          intro z hz
          have hz' := hiter k ⟨subset_closure hz.1,hz.2⟩
          rw [huEq j ⟨hz'.1,hz'.2.1⟩])
    exact heq.le.trans (hbud j k)
  refine ⟨pathsA,uA,hsolA,hcontA,hrepA,huniqA,hbudA,?_⟩
  let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
  let C := (Classical.choose hstep)*(C0^(p.val/(p.val+(n:ℝ)*(p.val-2)))+(2:ℝ)^(1/(2-p.val)))
  have hCnonneg : 0 ≤ C := by
    have hθ := (Classical.choose_spec hstep).1
    dsimp [C]
    positivity
  have hsumbound := Wiener.Necessity.singular_finite_regularized_sum_bound p hp2 N d hd hs hne C hCnonneg
  refine ⟨?_,hsumbound.2.2,?_,G,hG,?_,hhom,?_⟩
  · intro j
    have hbound := Wiener.Necessity.singular_finite_fixed_family_estimate_from_budget hn p hpc hp2 N (m)
      Rref b c a C0 (hRm.trans_le hRref) ha hc hb10 hC0.le d hd hs hne ψ O L hdata (fun i hi => hsets i (le_trans hi hm)) hband hiter
      j (uA j) (hcontA j) (hboundsA j) (pathsA j c hbc) (hsolA j c hbc) (hrepA j c hbc) (hbudA j)
    exact hbound.1
  · have htsum : (∑' i, d i) = ∑ i ∈ Finset.range (M+1), d i := by
      apply tsum_eq_sum
      intro i hi
      apply hfinite
      have hi' : ¬ i < M+1 := by simpa only [Finset.mem_range] using hi
      omega
    rw [← htsum]
    exact hsumbound.2.2
  · intro q k
    refine ⟨(hlocal q k).1,?_⟩
    have hh := (hlocal q k).2
    change PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p
      (PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) ((N:ℤ)-1+k)))
      (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1))
      (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1)+2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (uA q)
      (fun z => ((q+1:ℕ):ℝ)*max (((Finset.range (N+m-N+1)).sup'
        ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ψ) z-uA q z) 0) (G q) at hh
    let I1 := Finset.range (N+m-N+1)
    let I2 := Finset.range (m+1)
    let h1 : I1.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    let h2 : I2.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    have heq : I1 = I2 := by dsimp [I1,I2]; congr 1; omega
    have hsup : I1.sup' h1 ψ = I2.sup' h2 ψ :=
      Finset.sup'_congr h1 heq (fun _ _ => rfl)
    change PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p
      (PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) ((N:ℤ)-1+k)))
      (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1))
      (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1)+2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (uA q)
      (fun z => ((q+1:ℕ):ℝ)*max ((I1.sup' h1 ψ) z-uA q z) 0) (G q) at hh
    rw [hsup] at hh
    exact hh
  · intro j S hS _ht0 h0
    exact htrace j S hS h0

end Wiener.Necessity
end
