/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.SingularTailFixedSmallness
public import PParabolic.Boundary.Reception.CapacitaryReception
public import PParabolic.Boundary.Necessity.SingularAmbientPenalties
public import PParabolic.Boundary.Necessity.SingularTailStructuralWindow
import Mathlib.Tactic
public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.Comparison Wiener.Sufficiency
open scoped Topology

/-- The regularized fixed tail with the reception constants fixed before the domain data. -/
private theorem singular_tail_fixed_reception_constants {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (C : ℝ) (hC : 0 ≤ C) :
    let recp := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a),
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ (ε : ℝ), 0 < ε → ∀ (R0 : ℝ), 0 < R0 →
    (∀ i : ℕ, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i <
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i + (1/2:ℝ)^i) ∧
    (let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inl ⟨hpc, hp2⟩
    let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
    let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let dSource : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ N0 : ℕ, 1 ≤ N0 ∧ (∑' j : ℕ, dSource (j + N0)) < ε*a ∧
      (let dseq : ℕ → ℝ := fun k => dSource (k + N0)
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq k
       Summable bseq ∧
       C * (∑' k : ℕ, bseq k) < ε*a/2 ∧
       (∑' k : ℕ, bseq k) ≤
         K * ((1 + PParabolic.Capacity.Necessity.regularizationAlpha p.val) / (1 - PParabolic.Capacity.Necessity.regularizationAlpha p.val)) *
           (∑' k : ℕ, dseq k) ∧
       ∀ k : ℕ, 0 < bseq k ∧
         PParabolic.Capacity.Necessity.regularizationAlpha p.val * bseq k ≤ bseq (k + 1) ∧
         bseq (k + 1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹ * bseq k) ∧
      ∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)) (R : ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ), R0 < R ∧
        (∀ i (_hi : N0 ≤ i),
          let dseq : ℕ → ℝ := fun k => dSource (k + N0)
          let base : ℤ := (N0 : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dseq (i - N0)
          ω i < qi ∧ qi < a ∧
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i qi hqi
            PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dseq (i - N0) = ρ ∧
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
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * qi * ρ ^ n) ∧
        (∀ i, N0 ≤ i →
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
            ∀ z ∈ V, ψ i z = a) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) ) := by
  dsimp only
  intro T _hscale _hthreshold a ha hω ε hε R0 hR0
  constructor
  · intro i
    exact lt_add_of_pos_right _ (pow_pos (by norm_num : (0 : ℝ) < 1/2) i)
  · exact PParabolic.Boundary.Internal.Necessity.singular_tail_fixed_data_with_smallness hn p hpc hp2 T a ha hω ε C hε hC R0 hR0

/-- Clip an outer neighborhood while preserving its covered set and the same obstacle support. -/
private theorem singular_tail_clip_outer_neighborhood {n : ℕ}
    (E O L : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ)
    (R0 R : ℝ) (hR : R0 < R) (hL : IsCompact L)
    (hE : ∀ z ∈ E, PParabolic.spatialLength z.1 ≤ R0)
    (hcover : E ⊆ interior L)
    (hψ : tsupport ψ ⊆ O ∪ L)
    (hspace : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) :
    let L' := L ∩ (closure (PParabolic.euclideanBall R) ×ˢ (univ : Set ℝ))
    IsCompact L' ∧ E ⊆ interior L' ∧ tsupport ψ ⊆ O ∪ L' ∧
      L' ⊆ L ∧ L' ⊆ closure (PParabolic.euclideanBall R) ×ˢ (univ : Set ℝ) := by
  dsimp only
  have ho : IsOpen (interior L ∩ (PParabolic.euclideanBall R ×ˢ (univ : Set ℝ))) :=
    isOpen_interior.inter ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_univ)
  have hsub : interior L ∩ (PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) ⊆
      L ∩ (closure (PParabolic.euclideanBall R) ×ˢ (univ : Set ℝ)) := by
    intro z hz
    exact ⟨interior_subset hz.1, subset_closure hz.2.1, trivial⟩
  refine ⟨hL.inter_right (isClosed_closure.prod isClosed_univ), ?_, ?_, inter_subset_left, inter_subset_right⟩
  · intro z hz
    apply interior_maximal hsub ho
    exact ⟨hcover hz, by change PParabolic.spatialLength z.1 < R; linarith [hE z hz], trivial⟩
  · intro z hz
    rcases hψ hz with hzO | hzL
    · exact Or.inl hzO
    · exact Or.inr ⟨hzL, subset_closure (hspace hz).1, trivial⟩

/-- Clip the outer neighborhoods in one ball without changing the fixed obstacles. -/
private theorem singular_tail_clipped_family_band {n : ℕ}
    (N : ℕ) (E O L : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (R0 Rψ rmax t0 : ℝ) (hR : R0 < Rψ) (_hrmax : 0 ≤ rmax)
    (hE : ∀ i, N ≤ i → ∀ z ∈ E i, PParabolic.spatialLength z.1 ≤ R0)
    (hL : ∀ i, N ≤ i → IsCompact (L i))
    (hcover : ∀ i, N ≤ i → E i ⊆ interior (L i))
    (hOspace : ∀ i, N ≤ i → ∀ z ∈ O i, PParabolic.spatialLength z.1 < 2*rmax)
    (htime : ∀ i, N ≤ i → O i ∪ L i ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc t0 0)
    (hsupport : ∀ i, N ≤ i → tsupport (ψ i) ⊆ O i ∪ L i ∧
      tsupport (ψ i) ⊆ PParabolic.euclideanBall Rψ ×ˢ (univ : Set ℝ)) :
    let L' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => L i ∩
      (closure (PParabolic.euclideanBall Rψ) ×ˢ (univ : Set ℝ))
    let Rband := max (2*rmax) Rψ + 1
    (∀ i, N ≤ i → IsCompact (L' i) ∧ E i ⊆ interior (L' i) ∧
      tsupport (ψ i) ⊆ O i ∪ L' i) ∧
    (∀ i, N ≤ i → O i ∪ L' i ⊆ PParabolic.euclideanBall Rband ×ˢ Icc t0 0) := by
  dsimp only
  let L' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => L i ∩
    (closure (PParabolic.euclideanBall Rψ) ×ˢ (univ : Set ℝ))
  let Rband := max (2*rmax) Rψ + 1
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hcl : closure (PParabolic.euclideanBall (n := n) Rψ) ⊆ {x | PParabolic.spatialLength x ≤ Rψ} :=
    closure_minimal (fun _ hx => (show PParabolic.spatialLength _ < Rψ from hx).le) (isClosed_Iic.preimage hlen)
  constructor
  · intro i hi
    have h := singular_tail_clip_outer_neighborhood (E i) (O i) (L i) (ψ i)
      R0 Rψ hR (hL i hi) (hE i hi) (hcover i hi) (hsupport i hi).1 (hsupport i hi).2
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro i hi z hz
    have ht : z.2 ∈ Icc t0 0 := by
      apply (htime i hi ?_).2
      rcases hz with h | h
      · exact Or.inl h
      · exact Or.inr h.1
    refine ⟨?_,ht⟩
    change PParabolic.spatialLength z.1 < Rband
    rcases hz with h | h
    · have hspace := hOspace i hi z h
      dsimp [Rband]
      linarith [le_max_left (2*rmax) Rψ]
    · have hspace := hcl h.2.1
      change PParabolic.spatialLength z.1 ≤ Rψ at hspace
      dsimp [Rband]
      linarith [le_max_right (2*rmax) Rψ]

/-- The ambient singular-tail estimate for the clipped fixed family. -/
private theorem singular_tail_clipped_ambient_application {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : Bornology.IsBounded Θ)
    (N : ℕ) (sN a : ℝ) (ha : 0 < a)
    (r : ℕ → ℝ) (rmax : ℝ) (hr : ∀ i, N ≤ i → 0 ≤ r i ∧ r i ≤ rmax)
    (E O Lraw : ℕ → Set (PParabolic.Space n × ℝ)) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (R0 Rψ t0 : ℝ) (hR : R0 < Rψ) (hrmax : 0 ≤ rmax)
    (hE : ∀ i, N ≤ i → ∀ z ∈ E i, PParabolic.spatialLength z.1 ≤ R0)
    (hL : ∀ i, N ≤ i → IsCompact (Lraw i))
    (hcover : ∀ i, N ≤ i → E i ⊆ interior (Lraw i))
    (hOspace : ∀ i, N ≤ i → ∀ z ∈ O i, PParabolic.spatialLength z.1 < 2*rmax)
    (htime : ∀ i, N ≤ i → O i ∪ Lraw i ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Icc t0 0)
    (hψ : ∀ i, N ≤ i → ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ HasCompactSupport (ψi i) ∧
      tsupport (ψi i) ⊆ O i ∪ Lraw i ∧ (∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a) ∧
      tsupport (ψi i) ⊆ PParabolic.euclideanBall Rψ ×ˢ (univ : Set ℝ)) :
    let L : ℕ → Set (PParabolic.Space n × ℝ) := fun i => Lraw i ∩
      (closure (PParabolic.euclideanBall Rψ) ×ˢ (univ : Set ℝ))
    (∀ i, N ≤ i → IsCompact (L i) ∧ E i ⊆ interior (L i) ∧
      tsupport (ψi i) ⊆ O i ∪ L i) ∧
    (∃ R b c : ℝ, 0 < R ∧ b < c ∧
      (∃ ε : ℝ, 0 < ε ∧
        (∀ z ∈ Θ, PParabolic.spatialLength z.1 ≤ R-ε) ∧
        (∀ i, N ≤ i → ∀ x ∈ closure (PParabolic.euclideanBall (n := n) (64*r i)),
          PParabolic.spatialLength x ≤ R-ε) ∧
        (∀ i, N ≤ i → ∀ z ∈ O i ∪ L i, PParabolic.spatialLength z.1 ≤ R-ε)) ∧
      (∀ z ∈ Θ, PParabolic.spatialLength z.1 < R ∧ b < z.2) ∧ b < -10*sN ∧ 0 < c ∧
      (∀ i, N ≤ i → closure (PParabolic.euclideanBall (n := n) (64*r i)) ⊆ PParabolic.euclideanBall R) ∧
      (∀ i, N ≤ i → O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      ∀ (I : Finset ℕ) (hI : I.Nonempty), (∀ i ∈ I, N ≤ i) →
        let ψ := I.sup' hI ψi
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ U : PParabolic.Space n × ℝ → ℝ,
          Continuous ψ ∧ HasCompactSupport ψ ∧
          tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
          (∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
            PParabolic.balayage p R b ψ z = (U z : EReal)) ∧
          (∀ j T (hT : b < T),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
          (∀ j T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (paths j T hT).interior t) ∧
          (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a) ∧
          (∀ j T (_hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.Time b T) x, x ∈ PParabolic.euclideanBall R →
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ x t (u j (x,t.val)) =
              ((j+1:ℕ):ℝ) * max (ψ (x,t.val)-u j (x,t.val)) 0) ) := by
  dsimp only
  let L : ℕ → Set (PParabolic.Space n × ℝ) := fun i => Lraw i ∩
    (closure (PParabolic.euclideanBall Rψ) ×ˢ (univ : Set ℝ))
  let Rband := max (2*rmax) Rψ + 1
  have h := singular_tail_clipped_family_band N E O Lraw ψi R0 Rψ rmax t0 hR hrmax
    hE hL hcover hOspace htime (fun i hi => ⟨(hψ i hi).2.2.1, (hψ i hi).2.2.2.2⟩)
  refine ⟨h.1, ?_⟩
  apply PParabolic.Boundary.Internal.Necessity.necessity_singular_ambient_penalties_source hn p hpc hp2 Θ hΘ N sN a ha r rmax hr
    O L ψi Rband t0 h.2
  intro i hi
  exact ⟨(hψ i hi).1,(hψ i hi).2.1,(h.1 i hi).2.2,(hψ i hi).2.2.2.1⟩

/-- Every fixed-tail neighborhood lies in the common past-time band. -/
private theorem singular_tail_neighborhood_common_time {n : ℕ} (N : ℕ)
    (O L : ℕ → Set (PParabolic.Space n × ℝ))
    (hband : ∀ i, N ≤ i → ∃ ρ : ℝ,
      O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)/2) ∧
      L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧
        z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)/2)}) :
    ∀ i, N ≤ i → O i ∪ L i ⊆ (univ : Set (PParabolic.Space n)) ×ˢ
      Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)/2) 0 := by
  intro i hi z hz
  obtain ⟨ρ,hO,hL⟩ := hband i hi
  have hmono : PParabolic.Capacity.Necessity.dyadicTime (i:ℤ) ≤ PParabolic.Capacity.Necessity.dyadicTime (N:ℤ) := by
    unfold PParabolic.Capacity.Necessity.dyadicTime
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast (show -(i:ℤ) ≤ -(N:ℤ) by omega)
  have hs := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i:ℤ)
  refine ⟨trivial,?_⟩
  rcases hz with hzO | hzL
  · have ht := (hO hzO).2
    constructor <;> linarith [ht.1,ht.2]
  · have ht := (hL hzL).2
    constructor <;> linarith [ht.1,ht.2]

private theorem singular_tail_selected_common_time_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (C : ℝ) (hC : 0 ≤ C) :
    let recp := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a),
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ (ε : ℝ), 0 < ε → ∀ (R0 : ℝ), 0 < R0 →
    (∀ i : ℕ, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i <
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i + (1/2:ℝ)^i) ∧
    (let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inl ⟨hpc, hp2⟩
    let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
    let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let dSource : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ N0 : ℕ, 1 ≤ N0 ∧ (∑' j : ℕ, dSource (j + N0)) < ε*a ∧
      (let dseq : ℕ → ℝ := fun k => dSource (k + N0)
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq k
       Summable bseq ∧
       C * (∑' k : ℕ, bseq k) < ε*a/2 ∧
       (∑' k : ℕ, bseq k) ≤
         K * ((1 + PParabolic.Capacity.Necessity.regularizationAlpha p.val) / (1 - PParabolic.Capacity.Necessity.regularizationAlpha p.val)) *
           (∑' k : ℕ, dseq k) ∧
       ∀ k : ℕ, 0 < bseq k ∧
         PParabolic.Capacity.Necessity.regularizationAlpha p.val * bseq k ≤ bseq (k + 1) ∧
         bseq (k + 1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹ * bseq k) ∧
      ∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)) (R : ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ), R0 < R ∧
        (∀ i (_hi : N0 ≤ i),
          let dseq : ℕ → ℝ := fun k => dSource (k + N0)
          let base : ℤ := (N0 : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dseq (i - N0)
          ω i < qi ∧ qi < a ∧
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i qi hqi
            PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dseq (i - N0) = ρ ∧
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
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * qi * ρ ^ n) ∧
        (∀ i, N0 ≤ i →
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
            ∀ z ∈ V, ψ i z = a) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) ∧
        (∀ i, N0 ≤ i → O i ∪ L i ⊆ (univ : Set (PParabolic.Space n)) ×ˢ
          Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (N0:ℤ)/2) 0) ) := by
  dsimp only
  intro T hscale hthreshold a ha hω ε hε R0 hR0
  have hfixed := singular_tail_fixed_reception_constants hn p hpc hp2 C hC
    T hscale hthreshold a ha hω ε hε R0 hR0
  obtain ⟨hstrict,N,hN,hsmall,hseq,O,L,R,ψ,hR,hgeo,hobs⟩ := hfixed
  refine ⟨hstrict,N,hN,hsmall,hseq,O,L,R,ψ,hR,hgeo,hobs,?_⟩
  apply singular_tail_neighborhood_common_time N O L
  intro i hi
  have hv := hgeo i hi
  dsimp only at hv
  obtain ⟨_hωq,_hqa,hqi,_hwide,_hO,_hOQ,_hLc,_hcore,_hOempty,hOt,_hout,_hLempty,hLt,_hfinite,_hcap⟩ := hv
  exact ⟨_,hOt,hLt⟩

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


private theorem singular_tail_selected_ambient_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2) (C : ℝ) (hC : 0 ≤ C) :
    let recp := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose recp
    let Cstar := Classical.choose (Classical.choose_spec recp)
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a : ℝ) (ha : 0 < a),
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ (ε : ℝ), 0 < ε → ∀ (R0 : ℝ), 0 < R0 →
    (∀ i : ℕ, PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i <
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha i + (1/2:ℝ)^i) ∧
    (let hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      Or.inl ⟨hpc, hp2⟩
    let ω : ℕ → ℝ := fun j => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
    let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
    let dSource : ℕ → ℝ := fun j => ω j + (1 / 2 : ℝ) ^ j
    let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
      ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
        Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)) (-2 * PParabolic.Capacity.Necessity.dyadicTime (i : ℤ)))
    ∃ N0 : ℕ, 1 ≤ N0 ∧ (∑' j : ℕ, dSource (j + N0)) < ε*a ∧
      (let dseq : ℕ → ℝ := fun k => dSource (k + N0)
       let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq k
       Summable bseq ∧
       C * (∑' k : ℕ, bseq k) < ε*a/2 ∧
       (∑' k : ℕ, bseq k) ≤
         K * ((1 + PParabolic.Capacity.Necessity.regularizationAlpha p.val) / (1 - PParabolic.Capacity.Necessity.regularizationAlpha p.val)) *
           (∑' k : ℕ, dseq k) ∧
       ∀ k : ℕ, 0 < bseq k ∧
         PParabolic.Capacity.Necessity.regularizationAlpha p.val * bseq k ≤ bseq (k + 1) ∧
         bseq (k + 1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹ * bseq k) ∧
      ∃ (O L : ℕ → Set (PParabolic.Space n × ℝ)) (R : ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ), R0 < R ∧
        (∀ i (_hi : N0 ≤ i),
          let dseq : ℕ → ℝ := fun k => dSource (k + N0)
          let base : ℤ := (N0 : ℤ) - 1
          let qi := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K dseq (i - N0)
          ω i < qi ∧ qi < a ∧
          ∃ hqi : 0 < qi,
            let ρ := PParabolic.intrinsicRadius p i qi hqi
            let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha i qi hqi
            PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dseq (i - N0) = ρ ∧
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
              (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i) < ⊤ ∧
              ((PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp dO)
                  (Subtype.val ⁻¹' O i)).toReal ≤ 2 * T.threshold * qi * ρ ^ n) ∧
        (∀ i, N0 ≤ i →
          ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
          (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
          (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ E i ⊆ V ∧
            ∀ z ∈ V, ψ i z = a) ∧
          tsupport (ψ i) ⊆ O i ∪ L i ∧
          tsupport (ψ i) ⊆ PParabolic.euclideanBall R ×ˢ (univ : Set ℝ)) ∧
        (∀ i, N0 ≤ i → O i ∪ L i ⊆ (univ : Set (PParabolic.Space n)) ×ˢ
          Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (N0:ℤ)/2) 0) ∧
        (∀ i, N0 ≤ i → O i ∪ L i ⊆ {z | z.2 < 0}) ∧
        (let dseq : ℕ → ℝ := fun k => dSource (k+N0)
         let base : ℤ := (N0:ℤ)-1
         let r : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dseq (i-N0)
         let rtilde : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val
           (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq k) (base+k)
         let tj : ℕ → ℝ := fun k => PParabolic.Boundary.Necessity.iterationTime (base+k)
         let Lclip : ℕ → Set (PParabolic.Space n × ℝ) := fun i => L i ∩ (closure (PParabolic.euclideanBall R) ×ˢ (univ : Set ℝ))
         let Eout : ℕ → Set (PParabolic.Space n × ℝ) := fun i => PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (r i)
         let Θ := closure T.theta
         let sN := PParabolic.Capacity.Necessity.dyadicTime (N0:ℤ)
         let N := N0
         let ψi := ψ
         let L := Lclip
         (∀ k : ℕ, rtilde k =
           ((PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq k) ^ (p.val-2) *
             PParabolic.Capacity.Necessity.dyadicTime (base+k)) ^ (1/p.val) ∧
           tj k = -2 * PParabolic.Capacity.Necessity.dyadicTime (base+k) ∧ r (N0+k) = 2*rtilde k) ∧
         (∀ i, N0 ≤ i → IsCompact (L i) ∧ Eout i ⊆ interior (L i) ∧ tsupport (ψ i) ⊆ O i ∪ L i) ∧
         (∃ R b c : ℝ, 0 < R ∧ b < c ∧
      (∃ ε : ℝ, 0 < ε ∧
        (∀ z ∈ Θ, PParabolic.spatialLength z.1 ≤ R-ε) ∧
        (∀ i, N ≤ i → ∀ x ∈ closure (PParabolic.euclideanBall (n := n) (64*r i)),
          PParabolic.spatialLength x ≤ R-ε) ∧
        (∀ i, N ≤ i → ∀ z ∈ O i ∪ L i, PParabolic.spatialLength z.1 ≤ R-ε)) ∧
      (∀ z ∈ Θ, PParabolic.spatialLength z.1 < R ∧ b < z.2) ∧ b < -10*sN ∧ 0 < c ∧
      (∀ i, N ≤ i → closure (PParabolic.euclideanBall (n := n) (64*r i)) ⊆ PParabolic.euclideanBall R) ∧
      (∀ i, N ≤ i → O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      ∀ (I : Finset ℕ) (hI : I.Nonempty), (∀ i ∈ I, N ≤ i) →
        let ψ := I.sup' hI ψi
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ U : PParabolic.Space n × ℝ → ℝ,
          Continuous ψ ∧ HasCompactSupport ψ ∧
          tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
          (∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
            PParabolic.balayage p R b ψ z = (U z : EReal)) ∧
          (∀ j T (hT : b < T),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
          (∀ j T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (paths j T hT).interior t) ∧
          (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a) ∧
          (∀ j T (_hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.Time b T) x, x ∈ PParabolic.euclideanBall R →
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ x t (u j (x,t.val)) =
              ((j+1:ℕ):ℝ) * max (ψ (x,t.val)-u j (x,t.val)) 0))) ) := by
  dsimp only
  intro T hscale hthreshold a ha hω ε hε R0 hR0
  have hfixed := singular_tail_selected_common_time_source hn p hpc hp2 C hC
    T hscale hthreshold a ha hω ε hε R0 hR0
  obtain ⟨hstrict,N,hN,hsmall,hseq,O,Lraw,Rψ,ψ,hRψ,hgeo,hobs,htime⟩ := hfixed
  have hneg : ∀ i, N ≤ i → O i ∪ Lraw i ⊆ {z | z.2 < 0} := by
    intro i hi z hz
    have hv := hgeo i hi
    dsimp only at hv
    obtain ⟨_hωq,_hqa,_hqi,_hwide,_hO,_hOQ,_hLc,_hcore,_hOempty,hOt,_hout,_hLempty,hLt,_hfinite,_hcap⟩ := hv
    have hs := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (i:ℤ)
    change z.2 < 0
    rcases hz with hzO | hzL
    · have ht := (hOt hzO).2.2
      linarith
    · have ht := (hLt hzL).2.2
      linarith
  refine ⟨hstrict,N,hN,hsmall,hseq,O,Lraw,Rψ,ψ,hRψ,hgeo,hobs,htime,hneg,?_⟩
  let hp : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
  let dseq : ℕ → ℝ := fun k => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha (k+N) + (1/2:ℝ)^(k+N)
  let K := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let base : ℤ := (N:ℤ)-1
  let r : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K dseq (i-N)
  let rmax := 2 * PParabolic.Capacity.Necessity.intrinsicRadius p.val (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K dseq 0) (base+0)
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun i => T.thetaᶜ ∩
    ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ Icc (-4*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime (i:ℤ)))
  let Eout : ℕ → Set (PParabolic.Space n × ℝ) := fun i => PParabolic.Capacity.Internal.Necessity.outerRemainder (E i) (r i)
  have hK : 0 < K := by dsimp [K,PParabolic.Capacity.Necessity.regularizationAlpha,PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  have hdpos (i : ℕ) : 0 < dseq i := by
    dsimp [dseq]
    exact add_pos_of_nonneg_of_pos (intrinsic_omega_bounds_for_tail hn p hp T a ha (i+N)).1
      (pow_pos (by norm_num : (0:ℝ)<1/2) (i+N))
  have hdsum : Summable dseq := (summable_nat_add_iff N).2 (hω.add (summable_geometric_of_abs_lt_one (by norm_num)))
  have hwide := PParabolic.Boundary.Internal.Necessity.singular_tail_wider_radii_uniform_bound base p.val K p.pos hp2 hK dseq
    (fun i => (hdpos i).le) hdsum ⟨0,hdpos 0⟩
  have hrmax : 0 ≤ rmax := by
    dsimp only [rmax]
    exact mul_nonneg (by norm_num) (le_of_lt hwide.1)
  have hr : ∀ i, N ≤ i → 0 ≤ r i ∧ r i ≤ rmax := by
    intro i _hi
    exact ⟨(hwide.2 (i-N)).1.le,(hwide.2 (i-N)).2⟩
  have hE : ∀ i, N ≤ i → ∀ z ∈ Eout i, PParabolic.spatialLength z.1 ≤ R0 := by
    intro i _hi z hz
    exact hz.1.2.1
  have hL : ∀ i, N ≤ i → IsCompact (Lraw i) := by
    intro i hi
    have hv := hgeo i hi
    dsimp only at hv
    rcases hv with ⟨_,_,_,_,_,_,hLc,_⟩
    exact hLc
  have hcover : ∀ i, N ≤ i → Eout i ⊆ interior (Lraw i) := by
    intro i hi
    have hv := hgeo i hi
    dsimp only at hv
    rcases hv with ⟨_,_,hqi,hwidei,_,_,_,_,_,_,hout,_⟩
    dsimp [Eout,r]
    rw [hwidei]
    exact hout
  have hOspace : ∀ i, N ≤ i → ∀ z ∈ O i, PParabolic.spatialLength z.1 < 2*rmax := by
    intro i hi z hz
    have hv := hgeo i hi
    dsimp only at hv
    rcases hv with ⟨_,_,hqi,hwidei,_,_,_,_,_,hOt,_⟩
    have hh := (hOt hz).1
    change PParabolic.spatialLength z.1 < 2 * PParabolic.intrinsicRadius p i _ hqi at hh
    have hr' := (hr i hi).2
    dsimp [r] at hr'
    rw [hwidei] at hr'
    linarith
  have hψ : ∀ i, N ≤ i → ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ Lraw i ∧ (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
      tsupport (ψ i) ⊆ PParabolic.euclideanBall Rψ ×ˢ (univ : Set ℝ) := by
    intro i hi
    exact ⟨(hobs i hi).1,(hobs i hi).2.1,(hobs i hi).2.2.2.2.1,(hobs i hi).2.2.1,(hobs i hi).2.2.2.2.2⟩
  refine ⟨?_, ?_⟩
  · intro k
    simp only [PParabolic.Capacity.Necessity.intrinsicRadius, PParabolic.Boundary.Necessity.iterationTime, PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius, Nat.add_sub_cancel_left, true_and]
  · exact singular_tail_clipped_ambient_application hn p hpc hp2 (closure T.theta)
      T.isBounded.closure N (PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)) a ha r rmax hr Eout O Lraw ψ R0 Rψ
      (-9*PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)/2) hRψ hrmax hE hL hcover hOspace htime hψ
end Wiener.Necessity
