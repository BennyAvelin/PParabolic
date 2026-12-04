/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.SingularTailBudgetIterationPotential
public import PParabolic.Boundary.Necessity.SingularTailCompleteParagraph
public import PParabolic.Capacity.WholeSpace.WholeSpaceFamilyExistence
public import PParabolic.Boundary.Necessity.SingularTailApplication
public import PParabolic.Boundary.Necessity.SingularTailSelectedAmbient
public import PParabolic.Boundary.Necessity.ContinuousObstacleWholeSpaceCompactHorizon
import PParabolic.Boundary.Necessity.IntrinsicNecessityComplementDyadicCover
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Degenerate Wiener.LocalEnergy.Weak Wiener.Sufficiency Wiener.Capacity Wiener.Evolution Wiener.Evolution.Penalty Wiener.Replacement
open scoped Topology ENNReal

private theorem singular_tail_actual_local_budget_with_auxiliary {n : ℕ} (hn : 2 ≤ n)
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
      (∀ z ∈ closure T.theta, z.2 ≤ 0 → z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ i, tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
        {z : PParabolic.Space n × ℝ | z.2 < 0}) ∧
      (∀ i, PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall (n := n) (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius ((N:ℤ)-1) p.val K d i))
        (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
          PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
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
  obtain ⟨Rold,hRold,hRψold,hspaceOld,hDspaceOld⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_common_spatial_reference
    base p.val K hp hp2 hK d hd hs hne Rψ hRψ O L hOspace
  obtain ⟨Rθ,bθ,hRθ,hbθ,hθ⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_closed_past_bounds T
  let R : ℝ := max Rold Rθ + 1
  have hRoldR : Rold < R := by dsimp [R]; linarith [le_max_left Rold Rθ]
  have hRθR : Rθ < R := by dsimp [R]; linarith [le_max_right Rold Rθ]
  have hR : 0 < R := hRold.trans hRoldR
  have hRψR : Rψ < R := hRψold.trans hRoldR
  have hspace : ∀ i, O i ∪ (L i ∩ (closure (PParabolic.euclideanBall Rψ) ×ˢ univ)) ⊆
      PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) := by
    intro i z hz
    have hh := hspaceOld i hz
    exact ⟨(show PParabolic.spatialLength z.1 < Rold from hh.1).trans hRoldR,hh.2⟩
  have hDspace : ∀ i, closure (PParabolic.euclideanBall (n := n) (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i)) ⊆ PParabolic.euclideanBall R := by
    intro i x hx
    exact (show PParabolic.spatialLength x < Rold from hDspaceOld i hx).trans hRoldR
  let b0 : ℝ := PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)-1
  let b : ℝ := min b0 bθ - 1
  let c : ℝ := PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)+1
  have hb0 : b < b0 := by dsimp [b]; linarith [min_le_left b0 bθ]
  have hbθ' : b < bθ := by dsimp [b]; linarith [min_le_right b0 bθ]
  have ht := PParabolic.Boundary.Internal.Necessity.singular_tail_common_time_reference N
  have hb : b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) := hb0.trans ht.1
  have hbc : b < c := hb0.trans ht.2.1
  have hc : 0 < c := ht.2.2.1
  have hΘ : ∀ z ∈ closure T.theta, z.2 ≤ 0 → z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz hzt
    have hh := hθ z hz hzt
    exact ⟨hh.1.trans hRθR,hbθ'.trans hh.2,hzt.trans_lt hc⟩
  let L' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => L i ∩ (closure (PParabolic.euclideanBall Rψ) ×ˢ univ)
  have hψcover : ∀ i, tsupport (ψ i) ⊆ O i ∪ L' i :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_bounded_outer_support ψ O L Rψ (fun i => (hψ i).2.2.2.1)
      (fun i => (hψ i).2.2.2.2)
  have htimeO (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ O i) : z.2 ∈ Ioo b c := by
    have hztime := (hOt i hz).2
    have hh := ht.2.2.2.2.1 i z.2 ⟨hztime.1.le,hztime.2.le⟩
    exact ⟨hb0.trans hh.1,hh.2⟩
  have htimeL (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ L' i) : z.2 ∈ Ioo b c :=
    ⟨hb0.trans (ht.2.2.2.2.1 i z.2 (hLt i hz.1).2).1,
      (ht.2.2.2.2.1 i z.2 (hLt i hz.1).2).2⟩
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
    exact hb0.trans (ht.2.2.2.1 i).1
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
    exact ⟨hspacez, hb0.trans htz.1⟩
  refine ⟨R,b,c,hR,hRψR,hb,hbc,hc,hΘ,?_,?_⟩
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
  constructor
  · intro i z hz
    have hzR := hDspace i (subset_closure hz.1)
    have hlow : b < -5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) := by
      simpa only [D, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, htimeeq] using hdbottom i
    exact ⟨hzR, hlow.trans hz.2.1⟩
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
    · have hlow : b0 < PParabolic.Boundary.Necessity.iterationTime (base+k-1) := by rw [hid.1]; exact hm.1
      exact (hb0.trans hlow).trans_le hz.2.1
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
      exact hb0.trans (lt_trans htime.1 (by linarith))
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

private theorem intrinsic_omega_bounds_for_tail_aux {n : ℕ} (hn : 2 ≤ n)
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
private theorem singular_tail_fixed_source_budget_full_reference_aux {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (T : PParabolic.IntrinsicData n p), T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ ε C : ℝ, 0 < ε → 0 ≤ C →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      (∀ z ∈ closure T.theta, z.2 ≤ 0 → z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let r : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)
      (∀ i, PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall (n := n) (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i))
        (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
          PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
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
  have happly := (singular_tail_actual_local_budget_with_auxiliary hn p hpc hp2 Cstar hCstar T hthreshold a ha).2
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
    exact add_pos_of_nonneg_of_pos (intrinsic_omega_bounds_for_tail_aux hn p hpStanding T a ha (i+N)).1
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
  obtain ⟨R,b,c,hR,hRψR,hb,hbc,hc,hΘ,hψQ,haux,hbud⟩ :=
    happly N K hK d (fun i => (hdpos i).le) hdsum ⟨0,hdpos 0⟩ Rψ
      (lt_trans hR0 hRψ) O L ψ hψdata hgeometry
  refine ⟨N,R,b,c,ψ,hN,hRψ.trans hRψR,hb,hbc,hc,hΘ,?_,?_,?_,?_,?_,hbud.1,hbud.2⟩
  · exact haux
  · exact hseq.1
  · exact hseq.2.2.2
  · exact hseq.2.1
  · intro i
    exact ⟨(hψ i).1,(hψ i).2.1,hψQ i,(hψ i).2.2.1,(hψ i).2.2.2.1⟩

private theorem singular_tail_fixed_budget_full_reference_source_aux {n : ℕ} (hn : 2 ≤ n)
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
      (∀ z ∈ closure T.theta, z.2 ≤ 0 → z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let r : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)
      (∀ i, PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall (n := n) (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i))
        (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
          PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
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
  exact singular_tail_fixed_source_budget_full_reference_aux hn p hpc hp2 Cstar hCstar



private theorem singular_tail_source_budget_iteration_with_auxiliary {n : ℕ} (hn : 2 ≤ n)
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
      (∀ i, PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall (n := n) (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i))
        (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
          PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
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
  obtain ⟨C0,hC0,hbudget⟩ := singular_tail_fixed_budget_full_reference_source_aux hn p hpc hp2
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
  obtain ⟨N,R,b,c,ψ,hN,hR0R,hb,hbc,hc,hΘ,haux,hsum,hseq,hsmall,hψ,hwin,hslice,hpaths⟩ :=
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
  refine ⟨N,R,b,c,ψ,hbc,hN,hR0R,hb,hbc,hc,hcompact,hΘsub,haux,hsum,hseq,hψ,hmono,hnonneg,hlevels,?_⟩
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

private theorem singular_tail_source_budget_iteration_slices_aux {n : ℕ} (hn : 2 ≤ n)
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
      (∀ i, PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall (n := n) (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i))
        (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
          PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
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
  obtain ⟨C0,hC0,hbudget⟩ := singular_tail_fixed_budget_full_reference_source_aux hn p hpc hp2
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
  obtain ⟨N,R,b,c,ψ,hN,hR0R,hb,hbc,hc,hΘ,haux,hsum,hseq,hsmall,hψ,hwin,hslice,hpaths⟩ :=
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
  refine ⟨N,R,b,c,ψ,hbc,hN,hR0R,hb,hbc,hc,hcompact,hΘsub,haux,hsum,hseq,hψ,hwin,hslice,hmono,hnonneg,hlevels,?_⟩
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


private theorem singular_tail_actual_supremum_aux {n : ℕ} (hn : 2 ≤ n)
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
      (∀ i, PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall (n := n) (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i))
        (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
          PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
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
  obtain ⟨C0,hC0,hmain⟩ := singular_tail_source_budget_iteration_slices_aux hn p hpc hp2
  refine ⟨C0,hC0,?_⟩
  intro T hscale hthreshold a R0 ha hR0 hω ε hε
  obtain ⟨N,R,b,c,ψ,hbc,hN,hR,hb,_hbc2,hc,_hcpt,_hΘ,haux,hsum,hratio,hψ,hwin,hslice,hmon,hnon,hlevels,hper⟩ :=
    hmain T hscale hthreshold a R0 ha hR0 hω ε hε
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hbounds : ∀ i z, 0 ≤ ψ i z ∧ ψ i z ≤ a := fun i z => (hψ i).2.2.2.1 z
  have hsup := generic_bounded_reduction_step2_source hn p (Or.inl ⟨hpc,hp2⟩) Q hQ 0 a ha.le ψ hbounds
  dsimp only at hsup
  refine ⟨N,R,b,c,ψ,hbc,hN,hR,hb,hbc,hc,_hcpt,_hΘ,hψ,?_,?_⟩
  · refine ⟨haux,hsum,hratio,?_,?_,?_,hψ,hwin,hslice,?_,?_,?_,hmon,hnon,hlevels,hper⟩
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
      have hid := pen1g_real_coe_sup_range v hvbdd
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
  


private theorem singular_tail_complete_paragraph_aux {n : ℕ} (hn : 2 ≤ n)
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
      (∀ i, PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall (n := n) (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i))
        (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
          PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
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
  obtain ⟨_C0,_hC0,hmain⟩ := singular_tail_actual_supremum_aux hn p hpc hp2
  refine ⟨_C0,_hC0,?_⟩
  intro T hscale hthreshold a R0 ha hR0 hω ε hε hε1
  obtain ⟨N,R,b,c,ψ,hbc,hN,_hR,_hb,_hbc2,_hc,_hcompact,_hTheta,_hψ,hfields,
    hsuper,_hbound,_hmonU,_hUbound,_hidentity,_hconv,hcontact⟩ :=
    hmain T hscale hthreshold a R0 ha hR0 hω ε hε
  have hfieldsSaved := hfields
  obtain ⟨_haux,_hsum,hratio,_hrpos,hradlim,_hradanti,_hψ2,_hwin,_hslice,_hmeas,havg,hlate,_hmon,_hnon,_hlevels,_hper⟩ := hfields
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

theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_cumulative_discussion_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (_hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    (∀ (Θ : Set (PParabolic.Space n × ℝ)), IsOpen Θ → ∀ (R0 : ℝ) (N m : ℕ),
      let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => Θᶜ ∩
        ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
          Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
      ∃ (Ej : ℕ → Set (PParabolic.Space n × ℝ)) (ENm : Set (PParabolic.Space n × ℝ)),
        Ej = E ∧ ENm = ⋃ j ∈ Finset.Icc N m, Ej j ∧
        (∀ j, IsCompact (Ej j)) ∧
        ∃ hENm : IsCompact ENm,
          ∀ hp2 : 2 < p.val, ∀ a : ℝ, ∀ ha : 0 < a,
            Nonempty (PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn ⟨p,hp2⟩ ENm a hENm ha)) ∧
    (∀ (_hp2 : 2 < p.val) (R a b t₁ t₂ : ℝ) (_hR : 0 < R)
      (_hbt₁ : b < t₁) (_ht₁t₂ : t₁ ≤ t₂)
      (ψ : PParabolic.Space n × ℝ → ℝ), Continuous ψ →
      (∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) →
      tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ →
      ∃ U : PParabolic.Space n × ℝ → ℝ,
        (∀ z, z.2 ≤ b → U z = 0) ∧
        (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max T t₂ + 1) + 3
          PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max T t₂ + 1) + 2 < L ∧
          ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
            (PParabolic.euclideanBall L).indicator
              (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1)) ∧
    (∀ (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2),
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
      (∀ i, PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall (n := n) (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i))
        (-5*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) ⊆
          PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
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
        Tendsto z atTop (𝓝 (0,0))) := by
  constructor
  · intro Θ hΘ R0 N m
    dsimp only
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j => Θᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (j : ℤ)))
    have heq : {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} =
        (PParabolic.HilbertVec.continuousLinearEquivVec n) '' Metric.closedBall (0 : PParabolic.HilbertVec n) R0 := by
      ext x
      constructor
      · intro hx
        change PParabolic.spatialLength x ≤ R0 at hx
        refine ⟨PParabolic.HilbertVec.ofVec x, ?_, PParabolic.HilbertVec.toVec_ofVec x⟩
        simpa only [Metric.mem_closedBall, dist_zero_right, PParabolic.Analysis.spatialLength_eq_norm,
          PParabolic.HilbertVec.ofVec_toVec] using hx
      · rintro ⟨x,hx,rfl⟩
        change PParabolic.spatialLength (PParabolic.HilbertVec.toVec x) ≤ R0
        simpa only [Metric.mem_closedBall, dist_zero_right, PParabolic.Analysis.spatialLength_eq_norm,
          PParabolic.HilbertVec.ofVec_toVec] using hx
    have hball : IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} := by
      rw [heq]
      exact (isCompact_closedBall (0 : PParabolic.HilbertVec n) R0).image
        (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
    have hE (j : ℕ) : IsCompact (E j) := by
      have hband := hball.prod (isCompact_Icc (a := -4*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ))
        (b := -2*PParabolic.Capacity.Necessity.dyadicTime (j:ℤ)))
      exact hband.of_isClosed_subset (hΘ.isClosed_compl.inter hband.isClosed) inter_subset_right
    have htail : IsCompact (⋃ j ∈ Finset.Icc N m, E j) :=
      (Finset.Icc N m).isCompact_biUnion fun j _ => hE j
    refine ⟨E,_,rfl,rfl,hE,htail,?_⟩
    intro hp2 a ha
    exact PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_exists hn ⟨p,hp2⟩ _ a htail ha
  constructor
  · intro hp2 R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψc hψb hψs
    obtain ⟨U,hzero,hpin,_⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_compact_horizon_convergence
      hn ⟨p,hp2⟩ R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψc hψb hψs
    exact ⟨U,hzero,hpin⟩
  · intro hpc hp2
    exact Wiener.Necessity.singular_tail_complete_paragraph_aux hn p hpc hp2


end Wiener.Necessity
