/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpacePenaltyLimit
public import PParabolic.Capacity.Necessity.RemovalPenaltyConvergence
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.Comparison
open Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem ae_cylinder_le_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm hs
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod

/-- Two continuous physical representatives of one energy path agree at
all interior points, not merely almost everywhere. -/
private theorem continuous_representatives_of_same_energy_path_private {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : ContinuousOn u (PParabolic.spaceTimeCylinder D b T))
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder D b T))
    (hurep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ))
    (hvrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ)) :
    EqOn u v (PParabolic.spaceTimeCylinder D b T) := by
  let Q := PParabolic.spaceTimeCylinder D b T
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hum : AEStronglyMeasurable u (volume.restrict Q) := hu.aestronglyMeasurable hQ.measurableSet
  have hvm : AEStronglyMeasurable v (volume.restrict Q) := hv.aestronglyMeasurable hQ.measurableSet
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u (x,t.val) = v (x,t.val) := by
    filter_upwards [hurep,hvrep] with t ht ht'
    exact ht.trans ht'.symm
  have hlo := ae_cylinder_le_of_sections D b T u v hum hvm (hs.mono fun _ h => h.mono fun _ he => he.le)
  have hhi := ae_cylinder_le_of_sections D b T v u hvm hum (hs.mono fun _ h => h.mono fun _ he => he.ge)
  have he : u =ᵐ[volume.restrict Q] v := by
    filter_upwards [hlo,hhi] with z hz hz'
    exact le_antisymm hz hz'
  exact Measure.eqOn_open_of_ae_eq he hQ hu hv

/-- Original all-horizon penalty sequences on two nested stabilizing balls
agree pointwise after zero extension on the earlier source horizon. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.continuous_obstacle_two_ball_penalty_sequences_agree {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R L L' a b t₁ t₂ T : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂) (ht₂T : t₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L) (hLL : L ≤ L')
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
    ∃ (P : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (Q : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L' b)
      (u v : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
        (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j S hS)) ∧
      (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
        (PParabolic.Analysis.isBounded_euclideanBall L') hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (Q j S hS)) ∧
      (∀ j S (hS : b < S), ContinuousOn (u j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
          ((P j S hS).interior t : PParabolic.Space n → ℝ)) ∧
      (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L') ×ˢ Icc b S) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
          ((Q j S hS).interior t : PParabolic.Space n → ℝ)) ∧
      ∀ j t, t ∈ Ioo b T →
        (PParabolic.euclideanBall L).indicator (fun x => u j (x,t)) =
          (PParabolic.euclideanBall L').indicator (fun x => v j (x,t)) := by
  classical
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hbT : b < T := hbt₁.trans (ht₁t₂.trans_lt ht₂T)
  have hr := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b T ha hbT.le
  have hRL : R < L := by linarith
  have hLpos : 0 < L := hR.trans hRL
  have hL'pos : 0 < L' := hLpos.trans_le hLL
  let c := (t₂+T)/2
  have hbc : b < c := by dsimp [c]; linarith [hbt₁,ht₁t₂,ht₂T]
  have hcT : c < T := by dsimp [c]; linarith
  have hcψ : HasCompactSupport ψ := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).prod (Metric.isBounded_Icc t₁ t₂)).subset hψs
  have hs : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
    intro z hz
    have h := hψs hz
    exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,by dsimp [c]; linarith [h.2.2,ht₂T]⟩
  have hs' : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b c := by
    intro z hz
    have h := hs hz
    exact ⟨lt_of_lt_of_le h.1 hLL,h.2⟩
  obtain ⟨hpP,P,u,_U,hP,hu,_hconv,_hred⟩ :=
    PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction hn p.val p.property L hLpos b c a
      hbc ha ψ hψc hcψ hs hψb
  obtain ⟨hpQ,Q,v,_V,hQ,hv,_hconv',_hred'⟩ :=
    PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction hn p.val p.property L' hL'pos b c a
      hbc ha ψ hψc hcψ hs' hψb
  obtain ⟨hp0,P0,Q0,u0,v0,_U0,_V0,hP0,hQ0,hu0,hv0,_hUc,_hVc,_hconv0,_hconv0',
    _hg,_hg',_hred0,_hred0',_hsp,_hsp',heq,_heqU⟩ :=
    PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p R L L' a b t₁ t₂ T
      hR hbt₁ ht₁t₂ ht₂T hL hLL ψ hψc hψb hψs
  refine ⟨hp0,P,Q,u,v,hP,hQ,hu,hv,?_⟩
  intro j t ht
  have hgP := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L) (b := b) (T := T)
    (j+1) a ha ψ hψc hψb
  have hgQ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L') (b := b) (T := T)
    (j+1) a ha ψ hψc hψb
  have hPeq : P j T hbT = P0 j := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp0 hbT hgP (hP j T hbT) (hP0 j)
  have hQeq : Q j T hbT = Q0 j := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp0 hbT hgQ (hQ j T hbT) (hQ0 j)
  have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T ⊆ closure (PParabolic.euclideanBall L) ×ˢ Icc b T := by
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hsub' : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L') b T ⊆ closure (PParabolic.euclideanBall L') ×ˢ Icc b T := by
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hsame : EqOn (u j) (u0 j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T) := by
    apply Wiener.Necessity.continuous_representatives_of_same_energy_path_private (PParabolic.euclideanBall L) (PParabolic.Analysis.isOpen_euclideanBall L) b T (P0 j)
      (u j) (u0 j) ((hu j T hbT).1.mono hsub) ((hu0 j).1.mono hsub)
    · simpa only [hPeq] using (hu j T hbT).2
    · exact (hu0 j).2
  have hsame' : EqOn (v j) (v0 j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
    apply Wiener.Necessity.continuous_representatives_of_same_energy_path_private (PParabolic.euclideanBall L') (PParabolic.Analysis.isOpen_euclideanBall L') b T (Q0 j)
      (v j) (v0 j) ((hv j T hbT).1.mono hsub') ((hv0 j).1.mono hsub')
    · simpa only [hQeq] using (hv j T hbT).2
    · exact (hv0 j).2
  have hi : (PParabolic.euclideanBall L).indicator (fun x => u j (x,t)) =
      (PParabolic.euclideanBall L).indicator (fun x => u0 j (x,t)) := by
    apply Set.indicator_congr
    intro x hx
    exact hsame ⟨hx,ht⟩
  have hi' : (PParabolic.euclideanBall L').indicator (fun x => v0 j (x,t)) =
      (PParabolic.euclideanBall L').indicator (fun x => v j (x,t)) := by
    apply Set.indicator_congr
    intro x hx
    exact (hsame' ⟨hx,ht⟩).symm
  exact hi.trans ((heq j t ht).trans hi')
end Wiener.Necessity
