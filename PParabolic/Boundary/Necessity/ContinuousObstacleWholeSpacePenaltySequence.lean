/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.WholeSpace.WholeSpacePenaltyLimit
import PParabolic.Boundary.Necessity.ContinuousObstacleGlobalGluing
import PParabolic.Capacity.WholeSpace.WholeSpacePotentialUse
public import PParabolic.Capacity.Necessity.RemovalPenaltyConvergence
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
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
private theorem continuous_obstacle_two_ball_penalty_sequences_agree_private {n : ℕ} (hn : 2 ≤ n)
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
    apply continuous_representatives_of_same_energy_path_private (PParabolic.euclideanBall L) (PParabolic.Analysis.isOpen_euclideanBall L) b T (P0 j)
      (u j) (u0 j) ((hu j T hbT).1.mono hsub) ((hu0 j).1.mono hsub)
    · simpa only [hPeq] using (hu j T hbT).2
    · exact (hu0 j).2
  have hsame' : EqOn (v j) (v0 j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b T) := by
    apply continuous_representatives_of_same_energy_path_private (PParabolic.euclideanBall L') (PParabolic.Analysis.isOpen_euclideanBall L') b T (Q0 j)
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

private theorem continuous_penalty_representatives_unique_private {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T a : ℝ) (hbt : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) (N : ℕ)
    (P Q : PParabolic.FunctionSpaces.Evolution.HPath D b T) (u v : PParabolic.Space n × ℝ → ℝ)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P)
    (hQ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) Q)
    (hu : ContinuousOn u (PParabolic.spaceTimeCylinder D b T))
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder D b T))
    (hurep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ))
    (hvrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Q.interior t : PParabolic.Space n → ℝ)) :
    EqOn u v (PParabolic.spaceTimeCylinder D b T) := by
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T) N a ha ψ hψ hψb
  have he : P = Q := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hbt hg hP hQ
  apply continuous_representatives_of_same_energy_path_private D hD b T Q u v hu hv
  · simpa only [he] using hurep
  · exact hvrep

private theorem continuous_obstacle_fixed_ball_coherent_penalty_sequence_private {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, z.2 ≤ b → U z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      ∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T →
            TendstoUniformlyOn v U atTop K := by
  classical
  obtain ⟨U,hzero,hpin⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,hpin,?_⟩
  intro T
  dsimp only
  let H := max T t₂ + 1
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
  let c := (t₂ + H) / 2
  have ht₂H : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
  have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
  have hbc : b < c := by dsimp [c]; linarith [hbt₁,ht₁t₂,ht₂H]
  have hcH : c < H := by dsimp [c]; linarith
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hbH : b ≤ H := le_of_lt (hbc.trans hcH)
  have hrad := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b H ha hbH
  have hRL : R < L := by dsimp [L]; linarith
  have hL : 0 < L := hR.trans hRL
  have hcψ : HasCompactSupport ψ := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).prod (Metric.isBounded_Icc t₁ t₂)).subset hψs
  have hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
    intro z hz
    have h := hψs hz
    exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,by dsimp [c]; linarith [h.2.2,ht₂H]⟩
  obtain ⟨hpE,paths,v,V,hsol,hrep,hconv,hred⟩ :=
    PParabolic.Capacity.Internal.Legacy.Necessity.continuous_obstacle_penalties_converge_to_reduction hn p.val p.property L hL b c a
      hbc ha ψ hψc hcψ hsψ hψb
  obtain ⟨W,_hcont,_hweak,_hbounds,_hbottom,_hlat,_htrace,_hcontact,_hoff,_hweakmin,
    _hsuper,_hmin,_hfinite,hcontred,_hlarger⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_whole_space_continuous_stabilized_potential_use_site_source hn p R b t₁ t₂ H a
      hR hbt₁ ht₁t₂ ht₂H ψ hψc hψb hψs
  refine ⟨hpE,paths,v,hsol,hrep,?_⟩
  intro K hK hKT
  have hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder L b := by
    intro z hz
    have h := hKT hz
    exact ⟨h.1,h.2.1⟩
  apply (hconv K hK hKΩ).congr_right
  intro z hz
  have hzT := hKT hz
  have hzH : z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H := ⟨hzT.1,hzT.2.1,hzT.2.2.le.trans hTH.le⟩
  have hzΩ := hKΩ hz
  have he := (hpin T).2 z hzT.2.2.le
  change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
    (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at he
  have hx : z.1 ∈ PParabolic.euclideanBall L := hzT.1
  rw [he]
  simp only [not_le.mpr hzT.2.1,if_false,Set.indicator_of_mem hx]
  change V z = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z).toReal
  have hVe : (V z : EReal) = (W z : EReal) := (hred z hzΩ).symm.trans (hcontred z hzH).2.1
  have hVW := EReal.coe_injective hVe
  rw [(hcontred z hzH).1]
  simp [hVW]

/-- One zero-extended sequence of actual penalizations works on every horizon
and converges locally uniformly to the global obstacle potential. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_penalty_sequence {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψc : Continuous ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    ∃ (U : PParabolic.Space n × ℝ → ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ z, z.2 ≤ b → U z = 0) ∧
      (∀ T : ℝ, let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 3
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (max T t₂ + 1) + 2 < L ∧
        ∀ z, z.2 ≤ T → U z = if z.2 ≤ b then 0 else
          (PParabolic.euclideanBall L).indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1) ∧
      (∀ j z, z.2 ≤ b → u j z = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b,
        ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
              hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S₁ S₂ (hS₁ : b < S₁) (hS₂ : b < S₂) (hST : S₁ ≤ S₂)
            (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S₁),
              paths j S₁ hS₁ t = paths j S₂ hS₂ ⟨t.val,t.property.1,t.property.2.trans hST⟩) ∧
          (∀ j S (hS : b < S),
            ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K := by
  classical
  obtain ⟨U,hzero,hpin,hfixed⟩ := Wiener.Necessity.continuous_obstacle_fixed_ball_coherent_penalty_sequence_private hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  let H : ℝ → ℝ := fun T => max T t₂ + 1
  let L : ℝ → ℝ := fun T => PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (H T) + 3
  have hht (T : ℝ) : T < H T := by dsimp [H]; linarith [le_max_left T t₂]
  have hht₂ (T : ℝ) : t₂ < H T := by dsimp [H]; linarith [le_max_right T t₂]
  have hbH (T : ℝ) : b < H T := hbt₁.trans (ht₁t₂.trans_lt (hht₂ T))
  have hL (T : ℝ) : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b (H T) + 2 < L T := by dsimp [L]; linarith
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  have hHm : Monotone H := by intro s t hst; dsimp [H]; have hh := max_le_max hst (le_rfl : t₂ ≤ t₂); linarith
  have hLm : Monotone L := by intro s t hst; dsimp [L]; have hh := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property R a b ha (hHm hst); linarith
  dsimp only at hfixed
  choose hp paths v hsol hrep hconv using hfixed
  have hcross (S T : ℝ) (hST : S ≤ T) (j : ℕ) (t : ℝ) (ht : t ∈ Ioo b (H S)) :
      (PParabolic.euclideanBall (L S)).indicator (fun x => v S j (x,t)) =
        (PParabolic.euclideanBall (L T)).indicator (fun x => v T j (x,t)) := by
    have hb := hbH S
    obtain ⟨hp0,P,Q,u0,v0,hP,hQ,hu0,hv0,heq⟩ :=
      Wiener.Necessity.continuous_obstacle_two_ball_penalty_sequences_agree_private hn p R (L S) (L T) a b t₁ t₂ (H S)
        hR hbt₁ ht₁t₂ (hht₂ S) (hL S) (hLm hST) ψ hψc hψb hψs
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (L S)) b (H S) ⊆
        closure (PParabolic.euclideanBall (L S)) ×ˢ Icc b (H S) := by
      intro z hz; exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
    have hsub' : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (L T)) b (H S) ⊆
        closure (PParabolic.euclideanBall (L T)) ×ˢ Icc b (H S) := by
      intro z hz; exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
    have hsame : EqOn (v S j) (u0 j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L S)) b (H S)) := by
      apply Wiener.Necessity.continuous_penalty_representatives_unique_private hn p.val hp0 (PParabolic.euclideanBall (L S))
        (PParabolic.Analysis.isOpen_euclideanBall (L S)) (PParabolic.Analysis.isBounded_euclideanBall (L S)) b (H S) a hb ha ψ hψc hψb (j+1)
        (paths S j (H S) hb) (P j (H S) hb) (v S j) (u0 j)
        (hsol S j (H S) hb) (hP j (H S) hb)
        ((hrep S j (H S) hb).1.mono hsub) ((hu0 j (H S) hb).1.mono hsub)
        (hrep S j (H S) hb).2 (hu0 j (H S) hb).2
    have hsame' : EqOn (v T j) (v0 j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L T)) b (H S)) := by
      apply Wiener.Necessity.continuous_penalty_representatives_unique_private hn p.val hp0 (PParabolic.euclideanBall (L T))
        (PParabolic.Analysis.isOpen_euclideanBall (L T)) (PParabolic.Analysis.isBounded_euclideanBall (L T)) b (H S) a hb ha ψ hψc hψb (j+1)
        (paths T j (H S) hb) (Q j (H S) hb) (v T j) (v0 j)
        (hsol T j (H S) hb) (hQ j (H S) hb)
        ((hrep T j (H S) hb).1.mono hsub') ((hv0 j (H S) hb).1.mono hsub')
        (hrep T j (H S) hb).2 (hv0 j (H S) hb).2
    have hi : (PParabolic.euclideanBall (L S)).indicator (fun x => v S j (x,t)) =
        (PParabolic.euclideanBall (L S)).indicator (fun x => u0 j (x,t)) := by
      apply Set.indicator_congr; intro x hx; exact hsame ⟨hx,ht⟩
    have hi' : (PParabolic.euclideanBall (L T)).indicator (fun x => v0 j (x,t)) =
        (PParabolic.euclideanBall (L T)).indicator (fun x => v T j (x,t)) := by
      apply Set.indicator_congr; intro x hx; exact (hsame' ⟨hx,ht⟩).symm
    exact hi.trans ((heq j t ht).trans hi')
  let u : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => if z.2 ≤ b then 0 else
    (PParabolic.euclideanBall (L z.2)).indicator (fun x => v z.2 j (x,z.2)) z.1
  have hu (T : ℝ) (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z.2 ∈ Ioo b T) :
      u j z = (PParabolic.euclideanBall (L T)).indicator (fun x => v T j (x,z.2)) z.1 := by
    have he := congrFun (hcross z.2 T hz.2.le j z.2 ⟨hz.1,hht z.2⟩) z.1
    simpa only [u,not_le.mpr hz.1,if_false] using he
  refine ⟨U,u,hzero,hpin,?_,?_,?_⟩
  · intro j z hz; simp [u,hz]
  · intro T
    dsimp only
    refine ⟨hp T,paths T,v T,hsol T,?_,hrep T,fun j z hz => hu T j z hz⟩
    intro j S₁ S₂ hS₁ hS₂ hST t
    have hrad := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b (H T) ha (hbH T).le
    have hLpos : 0 < L T := by dsimp [L]; linarith
    have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall (L T)) (b := b) (T := S₂)
      (j+1) a ha ψ hψc hψb
    have hfirst := hsol T j S₁ hS₁
    have hsecond := hsol T j S₂ hS₂
    apply PParabolic.Existence.Internal.Evolution.HorizonCompatibilityProvider.reaction_evolution_horizon_compatible n hn p.val (hp T)
      (PParabolic.euclideanBall (L T)) (PParabolic.Analysis.isOpen_euclideanBall (L T)) (PParabolic.Analysis.isBounded_euclideanBall (L T))
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hLpos)
      b S₁ S₂ hS₁ hST (((j+1 : ℕ) : ℝ) * a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) hg 0
      (paths T j S₁ hS₁) (paths T j S₂ hS₂) ?_ hsecond t
    exact hfirst
  · intro K hK hKb
    have hbdd : BddAbove (Prod.snd '' K) := (hK.image continuous_snd).bddAbove
    obtain ⟨B,hB⟩ := hbdd
    let T := B+1
    have hKT : K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T := by
      intro z hz
      have hzB : z.2 ≤ B := hB ⟨z,hz,rfl⟩
      exact ⟨trivial,(hKb hz).2,by dsimp [T]; linarith⟩
    obtain ⟨hp0,P0,_Q0,v0,_v0,V0,_V0,hP0,_hQ0,hv0,_hv0,_hV0,_hV0',_hc,_hc',
      hg,_hg',hred,_hred',_hsp,_hsp',_heq,_heqU⟩ :=
      PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_limit_step_source hn p R (L T) (L T) a b t₁ t₂ (H T)
        hR hbt₁ ht₁t₂ (hht₂ T) (hL T) le_rfl ψ hψc hψb hψs
    have hKH : K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b (H T) := by
      intro z hz; have h := hKT hz; exact ⟨trivial,h.2.1,h.2.2.trans (hht T)⟩
    have hlim := hg K hK hKH
    have htarget : EqOn (fun z => (PParabolic.euclideanBall (L T)).indicator (fun x => V0 (x,z.2)) z.1) U K := by
      intro z hz
      have hzT := (hKT hz).2
      have hpz := (hpin T).2 z hzT.2.le
      change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall (L T)).indicator
        (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder (L T) b) ψ (x,z.2)).toReal) z.1 at hpz
      rw [hpz]
      simp only [not_le.mpr hzT.1,if_false]
      by_cases hx : z.1 ∈ PParabolic.euclideanBall (L T)
      · simp only [Set.indicator_of_mem hx]
        change V0 z = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder (L T) b) ψ z).toReal
        rw [(hred z ⟨hx,hzT.1,hzT.2.le.trans (hht T).le⟩).1]
        simp
      · simp [hx]
    apply (hlim.congr_right htarget).congr
    apply Eventually.of_forall
    intro j z hz
    have hzT := (hKT hz).2
    rw [hu T j z hzT]
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (L T)) b (H T) ⊆
        closure (PParabolic.euclideanBall (L T)) ×ˢ Icc b (H T) := by
      intro y hy; exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    have heq : EqOn (v T j) (v0 j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L T)) b (H T)) := by
      apply Wiener.Necessity.continuous_penalty_representatives_unique_private hn p.val hp0 (PParabolic.euclideanBall (L T))
        (PParabolic.Analysis.isOpen_euclideanBall (L T)) (PParabolic.Analysis.isBounded_euclideanBall (L T)) b (H T) a (hbH T) ha ψ hψc hψb (j+1)
        (paths T j (H T) (hbH T)) (P0 j) (v T j) (v0 j)
        (hsol T j (H T) (hbH T)) (hP0 j)
        ((hrep T j (H T) (hbH T)).1.mono hsub) ((hv0 j).1.mono hsub)
        (hrep T j (H T) (hbH T)).2 (hv0 j).2
    have hi : (PParabolic.euclideanBall (L T)).indicator (fun x => v0 j (x,z.2)) =
        (PParabolic.euclideanBall (L T)).indicator (fun x => v T j (x,z.2)) := by
      apply Set.indicator_congr
      intro x hx
      have hz' : (x,z.2) ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (L T)) b (H T) :=
        ⟨hx,hzT.1,hzT.2.trans (hht T)⟩
      exact (heq hz').symm
    exact congrFun hi z.1
end Wiener.Necessity
