/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RemovalRetainedObstacleComposition
import PParabolic.Boundary.Necessity.RemovalWholePenaltyConstruction
public import PParabolic.Capacity.WholeSpace.WholeSpaceCapacity
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltyRepresentativeUniqueness
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped ENNReal Topology CompactlySupported
open Wiener.LocalEnergy.Degenerate Filter

/-- On every sufficiently large ball, the source mass is bounded by the
capacity of the original compact support in the whole-space reference. -/
private theorem removal_ball_source_whole_capacity_bound {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a) :
    ∃ L₀ : ℝ, ∀ (L c : ℝ), L₀ ≤ L → t₂ < c →
      ∃ (_hL : 0 < L) (_hbc : b < c)
        (_hsφQ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
      ∀ j : ℕ, ∃ u : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder L b) ∧
        (∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder L b, 0 ≤ u y ∧ u y ≤ a) ∧
        (∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
          ∃ path : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
            (∀ T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L)
              (PParabolic.Analysis.isBounded_euclideanBall L) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) (path T hT)) ∧
            (∀ T (hT : b < T),
              ContinuousOn u (closure (PParabolic.euclideanBall L) ×ˢ Icc b T) ∧
              ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
                (PParabolic.FunctionSpaces.Evolution.HPath.interior (path T hT) t : PParabolic.Space n → ℝ)) ∧
            (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (u y) 0) 0)
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b c) ≤
                PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha) := by
  obtain ⟨L₀,hL₀,hlarge⟩ := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData hn ⟨p,hp2⟩
    R a b t₁ t₂ hR ha hbt₁ ht₁t₂ (tsupport φ) hcφ hsφ
  let L₁ := max L₀ (R+1)
  refine ⟨L₁, ?_⟩
  intro L c hLL hc
  have hRL : R < L := by dsimp [L₁] at hLL; linarith [le_max_right L₀ (R+1)]
  have hL : 0 < L := hR.trans hRL
  have hbc : b < c := (hbt₁.trans_le ht₁t₂).trans hc
  have hsφQ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
    intro y hy
    have h := hsφ hy
    exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,h.2.2.trans_lt hc⟩
  refine ⟨hL,hbc,hsφQ,?_⟩
  intro j
  obtain ⟨u,hcont,hbound,hpE,path,hsol,hrep,hmass⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_actual_penalty_source_capacity_mass_bound hn p hp2 L b c a hL hbc ha
      φ hφ hcφ hsφQ hφa j
  have hcap := hlarge ⟨L,b,c,a,tsupport φ,hL,hbc,ha,hcφ,hsφQ⟩ rfl rfl rfl
    (le_trans (le_max_left L₀ (R+1)) hLL) hc
  refine ⟨u,hcont,hbound,hpE,path,hsol,hrep,?_⟩
  change (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (u y) 0) 0)
    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b c) ≤
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
        ⟨L,b,c,a,tsupport φ,hL,hbc,ha,hcφ,hsφQ⟩ at hmass
  rw [hcap.1]
  exact hmass
/-- Continuous representatives of the same penalty problem have the same
reaction on the entire ball cylinder, and hence the same source mass. -/
private theorem penalty_reaction_transport_on_ball {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (L b T a : ℝ) (hbt : b < T) (ha : 0 ≤ a)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ)
    (hφb : ∀ y, 0 ≤ φ y ∧ φ y ≤ a) (N : ℕ)
    (P Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b T) (u v : PParabolic.Space n × ℝ → ℝ)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
      hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) P)
    (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
      hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) Q)
    (hu : ContinuousOn u (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T))
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T))
    (hurep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (P.interior t : PParabolic.Space n → ℝ))
    (hvrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (Q.interior t : PParabolic.Space n → ℝ)) :
    (∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T,
      ((N : ℝ) * max (φ y - max (u y) 0) 0) =
      ((N : ℝ) * max (φ y - max (v y) 0) 0)) ∧
    (∫⁻ y, ENNReal.ofReal ((N : ℝ) * max (φ y - max (u y) 0) 0)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) =
    (∫⁻ y, ENNReal.ofReal ((N : ℝ) * max (φ y - max (v y) 0) 0)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) := by
  have he := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hp (PParabolic.euclideanBall L)
    (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) b T a hbt ha φ hφ hφb N
    P Q u v hP hQ hu hv hurep hvrep
  have hpoint : ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T,
      ((N : ℝ) * max (φ y - max (u y) 0) 0) =
      ((N : ℝ) * max (φ y - max (v y) 0) 0) := by
    intro y hy
    rw [he hy]
  refine ⟨hpoint, ?_⟩
  apply lintegral_congr_ae
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L) b T =
      volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T) := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, PParabolic.spaceTimeCylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [hμ]
  filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall (n := n) L).measurableSet.prod measurableSet_Ioo)] with y hy
  rw [hpoint y hy]

/-- A penalty reaction vanishes outside the original obstacle support, so
its whole-space mass is its mass on any cylinder containing that support. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.penalty_reaction_mass_on_containing_cylinder {n : ℕ}
    (L b T : ℝ) (φ u : PParabolic.Space n × ℝ → ℝ) (N : ℕ)
    (hs : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) :
    (∫⁻ y, ENNReal.ofReal ((N : ℝ) * max (φ y - max (u y) 0) 0) ∂volume) =
    (∫⁻ y, ENNReal.ofReal ((N : ℝ) * max (φ y - max (u y) 0) 0)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T) := by
  let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T
  have hQ : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet.prod measurableSet_Ioo
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L) b T = volume.restrict Q := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Q,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  rw [hμ, ← lintegral_indicator hQ]
  apply lintegral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Q
  · simp [hy]
  · have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
    have hh : max (φ y - max (u y) 0) 0 = 0 := by
      apply max_eq_right
      rw [hz]
      linarith [le_max_right (u y) (0 : ℝ)]
    simp [hy,hh]

/-- The whole-space source mass bound for the zero-data penalty on each
sufficiently large ball, with the physical path and its representative. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_large_ball_global_reaction_mass {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a) :
    ∃ L₀ : ℝ, ∀ (L c : ℝ), L₀ ≤ L → t₂ < c →
      ∃ (_hL : 0 < L) (_hbc : b < c)
        (_hsφQ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
      ∀ j : ℕ, ∃ u : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder L b) ∧
        (∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder L b, 0 ≤ u y ∧ u y ≤ a) ∧
        (∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
          ∃ path : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
            (∀ T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L)
              (PParabolic.Analysis.isBounded_euclideanBall L) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) (path T hT)) ∧
            (∀ T (hT : b < T),
              ContinuousOn u (closure (PParabolic.euclideanBall L) ×ˢ Icc b T) ∧
              ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
                (PParabolic.FunctionSpaces.Evolution.HPath.interior (path T hT) t : PParabolic.Space n → ℝ)) ∧
            (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (u y) 0) 0) ∂volume) ≤
              PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha) := by
  obtain ⟨L₀,hlarge⟩ := Wiener.Necessity.removal_ball_source_whole_capacity_bound hn p hp2 R a b t₁ t₂
    hR ha hbt₁ ht₁t₂ φ hφ hcφ hsφ hφa
  refine ⟨L₀, ?_⟩
  intro L c hL hc
  obtain ⟨hLp,hbc,hs,hm⟩ := hlarge L c hL hc
  refine ⟨hLp,hbc,hs,?_⟩
  intro j
  obtain ⟨u,hcont,hbound,hpE,path,hsol,hrep,hmass⟩ := hm j
  refine ⟨u,hcont,hbound,hpE,path,hsol,hrep,?_⟩
  rw [PParabolic.Boundary.Internal.Necessity.penalty_reaction_mass_on_containing_cylinder L b c φ u (j+1) hs]
  exact hmass

/-- Reactions have the same whole-space mass when the underlying functions
agree on the compact obstacle support. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.penalty_reaction_mass_transport_on_support {n : ℕ}
    (φ u v : PParabolic.Space n × ℝ → ℝ) (N : ℕ)
    (heq : EqOn u v (tsupport φ)) :
    (∫⁻ y, ENNReal.ofReal ((N : ℝ) * max (φ y - max (u y) 0) 0) ∂volume) =
    (∫⁻ y, ENNReal.ofReal ((N : ℝ) * max (φ y - max (v y) 0) 0) ∂volume) := by
  apply lintegral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ tsupport φ
  · rw [heq hy]
  · have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hu : max (φ y - max (u y) 0) 0 = 0 := by
      apply max_eq_right
      rw [hz]
      linarith [le_max_right (u y) (0 : ℝ)]
    have hv : max (φ y - max (v y) 0) 0 = 0 := by
      apply max_eq_right
      rw [hz]
      linarith [le_max_right (v y) (0 : ℝ)]
    rw [hu,hv]

theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_whole_space_added_source_mass
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (b T a tstar : ℝ) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hsφ : tsupport φ ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hφbounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) :
    ∃ S : ℝ, T < S ∧
    ∃ R t₁ t₂ : ℝ, ∃ _hR : 0 < R, ∃ hbt₁ : b < t₁,
      ∃ ht₁t₂ : t₁ ≤ t₂, ∃ _ht₂S : t₂ < S,
      tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      tsupport φ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
    let Global := fun (ξ P : PParabolic.Space n × ℝ → ℝ) =>
      (∀ y, y.2 ≤ b → P y = 0) ∧
    (∀ H : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max H t₂ + 1) + 3
        ∀ y, y.2 ≤ H → P y = if y.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p
              (PParabolic.Analysis.Comparison.continuationCylinder L b) ξ (x,y.2)).toReal) y.1) ∧
      ∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ (paths : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
            TendstoUniformlyOn
              (fun j z => (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1)
              P atTop K
    let Coherent := fun (ξ P : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ) =>
      (
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
          ∀ (ht₂T : t₂ < T) (L₀ : ℝ) (_hL₀ : 0 < L₀) (j : ℕ)
            (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L₀) b T),
            (∀ (K : ℝ) (hLK : L₀ ≤ K),
              PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall K) (PParabolic.Analysis.isBounded_euclideanBall K)
                hpE (hbt₁.trans (ht₁t₂.trans_lt ht₂T)) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ξ)
                (P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L₀) (fun _ hx => lt_of_lt_of_le hx hLK))) →
            P.spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall L₀)
              (fun _ hx => lt_of_lt_of_le hx (le_max_left L₀ L)) =
            (paths j T (hbt₁.trans (ht₁t₂.trans_lt ht₂T))).spatialZeroExtension
              (PParabolic.Analysis.isOpen_euclideanBall L) (fun _ hx => lt_of_lt_of_le hx (le_max_right L₀ L))) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u P atTop K)
    ∃ Pψ Pφ Pmax : PParabolic.Space n × ℝ → ℝ,
    ∃ uψ uφ umax : ℕ → PParabolic.Space n × ℝ → ℝ,
      Global ψ Pψ ∧ Global φ Pφ ∧ Global (fun y => max (ψ y) (φ y)) Pmax ∧
      Coherent ψ Pψ uψ ∧ Coherent φ Pφ uφ ∧ Coherent (fun y => max (ψ y) (φ y)) Pmax umax ∧
    (∀ j : ℕ, ∀ y, 0 ≤ uφ j y ∧ uφ j y ≤ a) ∧
    (∀ j : ℕ, ∀ y, 0 ≤ ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 ∧
      ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 ≤ ((j+1:ℕ):ℝ) * a) ∧
    (∀ j : ℕ, ∀ y ∉ tsupport φ,
      ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 = 0) ∧
    (∀ j : ℕ,
      Integrable (fun y => ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0) volume ∧
      (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0) ∂volume) ≤
        PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha ∧
      (∫ y, ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0 ∂volume) ≤
        (PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).toReal) := by
  obtain ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,uψ,uφ,umax,hGψ,hGφ,hGmax,hCψ,hCφ,hCmax,_⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_whole_source_coherent_pointwise_penalty_construction hn p hp2 b T a tstar hbT ha
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψbounds hφbounds hend
  refine ⟨S,hTS,R,t₁,t₂,hR,hbt₁,ht₁t₂,ht₂S,hsψS,hsφS,
    Pψ,Pφ,Pmax,uψ,uφ,umax,hGψ,hGφ,hGmax,hCψ,hCφ,hCmax,?_⟩
  obtain ⟨L₀,hlarge⟩ := PParabolic.Boundary.Internal.Necessity.removal_large_ball_global_reaction_mass hn p hp2 R a b t₁ t₂
    hR ha hbt₁ ht₁t₂ φ hφ hcφ hsφS hφbounds
  let L := max L₀ (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 3)
  have hL₀ : L₀ ≤ L := le_max_left _ _
  have hLprop : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 2 < L := by
    dsimp [L]; linarith [le_max_right L₀ (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 3)]
  obtain ⟨hL,hbS,hsource,hball⟩ := hlarge L S hL₀ ht₂S
  obtain ⟨hpE,paths,v,hsol,hcompat,hrep,hpoint,huniq⟩ := hCφ.2.1 S
  let M := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max S t₂ + 1) + 3
  have hMprop : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S + 2 < M := by
    dsimp [M]
    have hm : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b S ≤
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max S t₂ + 1) := by
      exact PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p hp2 R a b ha.le (by linarith [le_max_left S t₂])
    linarith
  have hglobal (j : ℕ) (y : PParabolic.Space n × ℝ) : 0 ≤ uφ j y ∧ uφ j y ≤ a := by
    by_cases hyb : y.2 ≤ b
    · rw [hCφ.1 j y hyb]
      exact ⟨le_rfl,ha.le⟩
    · have hby : b < y.2 := lt_of_not_ge hyb
      let C := max y.2 t₂ + 1
      have hCy : y.2 < C := by dsimp [C]; linarith [le_max_left y.2 t₂]
      have htC : t₂ < C := by dsimp [C]; linarith [le_max_right y.2 t₂]
      have hbC : b < C := hby.trans hCy
      let B := max L₀ (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b C + 3)
      have hB₀ : L₀ ≤ B := le_max_left _ _
      have hBprop : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b C + 2 < B := by
        dsimp [B]; linarith [le_max_right L₀ (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b C + 3)]
      obtain ⟨_hB,_hbC,_hsource,hballC⟩ := hlarge B C hB₀ htC
      obtain ⟨zC,hcontC,hboundC,_hpEC,pathC,hsolC,hrepC,_hmassC⟩ := hballC j
      obtain ⟨hpEC,pathsC,vC,hsolCoh,_hcompatC,hrepCoh,hpointC,_huniqC⟩ := hCφ.2.1 C
      let Mᵤ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b (max C t₂ + 1) + 3
      have hMᵤ : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p R a b C + 2 < Mᵤ := by
        dsimp [Mᵤ]
        have hm := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p hp2 R a b ha.le
          (show C ≤ max C t₂ + 1 by linarith [le_max_left C t₂])
        linarith
      have hvC : ContinuousOn (vC j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Mᵤ) b C) := by
        apply ((hrepCoh j C hbC).1).mono
        intro w hw
        exact ⟨subset_closure hw.1,hw.2.1.le,hw.2.2.le⟩
      have hzC : ContinuousOn zC (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall B) b C) := by
        apply hcontC.mono
        intro w hw
        exact ⟨hw.1,hw.2.1⟩
      have hmatchC := PParabolic.Boundary.Internal.Necessity.removal_any_stabilized_representatives_match hn p hp2 R Mᵤ B a b t₁ t₂ C
        hR hbt₁ ht₁t₂ htC hMᵤ hBprop φ hφ hφbounds hsφS j hpEC
        (pathsC j C hbC) (pathC C hbC) (hsolCoh j C hbC) (hsolC C hbC)
        (vC j) zC hvC hzC (hrepCoh j C hbC).2 (hrepC C hbC).2
      have hid := (hpointC j y ⟨hby,hCy⟩).trans (hmatchC y ⟨mem_univ _,hby,hCy⟩)
      by_cases hx : y.1 ∈ PParabolic.euclideanBall B
      · rw [indicator_of_mem hx] at hid
        rw [hid]
        exact hboundC y ⟨hx,hby⟩
      · rw [indicator_of_notMem hx] at hid
        rw [hid]
        exact ⟨le_rfl,ha.le⟩
  refine ⟨hglobal, ?_, ?_, ?_⟩
  · intro j y
    have hj : 0 ≤ ((j+1:ℕ):ℝ) := Nat.cast_nonneg _
    refine ⟨mul_nonneg hj (le_max_right _ _), mul_le_mul_of_nonneg_left ?_ hj⟩
    exact max_le (by linarith [(hφbounds y).2,(hglobal j y).1]) ha.le
  · intro j y hy
    have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hm : max (φ y - uφ j y) 0 = 0 := by
      apply max_eq_right
      rw [hz]
      linarith [(hglobal j y).1]
    rw [hm,mul_zero]
  · intro j
    obtain ⟨z,hzcont,hzbound,hpE',zpath,hzsol,hzrep,hmass⟩ := hball j
    have hvcont : ContinuousOn (v j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall M) b S) := by
      apply ((hrep j S hbS).1).mono
      intro y hy
      exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    have hzcont' : ContinuousOn z (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S) := by
      apply hzcont.mono
      intro y hy
      exact ⟨hy.1,hy.2.1⟩
    have hmatch := PParabolic.Boundary.Internal.Necessity.removal_any_stabilized_representatives_match hn p hp2 R M L a b t₁ t₂ S
      hR hbt₁ ht₁t₂ ht₂S hMprop hLprop φ hφ hφbounds hsφS j hpE
      (paths j S hbS) (zpath S hbS) (hsol j S hbS) (hzsol S hbS)
      (v j) z hvcont hzcont' (hrep j S hbS).2 (hzrep S hbS).2
    have heq : EqOn (uφ j) z (tsupport φ) := by
      intro y hy
      have hyQ := hsource hy
      have hm := hmatch y ⟨mem_univ _,hyQ.2⟩
      have hp := hpoint j y hyQ.2
      rw [indicator_of_mem hyQ.1] at hm
      exact hp.trans hm
    have hclip : (fun y => ENNReal.ofReal (((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0)) =
        (fun y => ENNReal.ofReal (((j+1:ℕ):ℝ) * max (φ y - max (uφ j y) 0) 0)) := by
      funext y
      rw [max_eq_left (hglobal j y).1]
    have hmass' : (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0) ∂volume) ≤
        PParabolic.wholeSpaceCapacity hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha := by
      rw [hclip, PParabolic.Boundary.Internal.Necessity.penalty_reaction_mass_transport_on_support φ (uφ j) z (j+1) heq]
      exact hmass
    let f : PParabolic.Space n × ℝ → ℝ := fun y => ((j+1:ℕ):ℝ) * max (φ y - uφ j y) 0
    let g : PParabolic.Space n × ℝ → ℝ := fun y => ((j+1:ℕ):ℝ) * max (φ y - z y) 0
    have hgcont : ContinuousOn g (tsupport φ) := by
      exact continuousOn_const.mul (continuous_max.comp_continuousOn
        ((hφ.continuousOn.sub (hzcont'.mono hsource)).prodMk continuousOn_const))
    have hgint : IntegrableOn g (tsupport φ) volume := hgcont.integrableOn_compact hcφ.isCompact
    have hfg : EqOn g f (tsupport φ) := by
      intro y hy
      simp only [f,g,heq hy]
    have hfK : IntegrableOn f (tsupport φ) volume :=
      (integrableOn_congr_fun hfg (isClosed_tsupport φ).measurableSet).mp hgint
    have hfi : Integrable f volume := by
      have hi := hfK.integrable_indicator (isClosed_tsupport φ).measurableSet
      apply hi.congr
      filter_upwards with y
      by_cases hy : y ∈ tsupport φ
      · simp [hy]
      · have hzφ : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        have hz : max (φ y - uφ j y) 0 = 0 := by
          apply max_eq_right
          rw [hzφ]
          linarith [(hglobal j y).1]
        simp [hy,f,hz]
    have hf0 : ∀ᵐ y ∂volume, 0 ≤ f y :=
      ae_of_all _ (fun y => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    have hfinite := (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn ⟨p,hp2⟩ (tsupport φ) a hcφ ha).2.2
    have hreal := ENNReal.toReal_mono hfinite.ne hmass'
    have hlin := ofReal_integral_eq_lintegral_ofReal hfi hf0
    change (∫⁻ y, ENNReal.ofReal (f y) ∂volume) ≤ _ at hmass'
    rw [← hlin, ENNReal.toReal_ofReal (integral_nonneg_of_ae hf0)] at hreal
    exact ⟨hfi,hmass',hreal⟩
end Wiener.Necessity
