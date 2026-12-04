/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ContinuousObstacleWholeSpaceAnyBall
import PParabolic.Boundary.Necessity.RemovalWholeAddedSourceMass
import PParabolic.Capacity.Necessity.ContinuousPenalization
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem whole_penalty_mass_bound {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R a b t₁ t₂ : ℝ)
    (hR : 0 < R) (ha : 0 < a) (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hballs : ∀ T : ℝ, t₂ < T → ∀ L : ℝ,
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L →
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
      ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        ∀ j z, z.2 ∈ Ioo b T → u j z =
          (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ j,
      (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - max (u j z) 0) 0)) ≤ C := by
  obtain ⟨L₀,hlarge⟩ := PParabolic.Boundary.Internal.Necessity.removal_large_ball_global_reaction_mass hn p.val p.property R a b t₁ t₂
    hR ha hbt₁ ht₁t₂ ψ hψ hcψ hψs hψb
  let T := t₂ + 1
  have htT : t₂ < T := by dsimp [T]; linarith
  let L := max L₀ (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 3)
  have hL₀ : L₀ ≤ L := le_max_left _ _
  have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L := by
    dsimp [L]; linarith [le_max_right L₀ (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 3)]
  obtain ⟨_hLpos,hbT,hsQ,hbound⟩ := hlarge L T hL₀ htT
  obtain ⟨hpE,paths,v,hsol,hrep,hpoint⟩ := hballs T htT L hL
  refine ⟨PParabolic.wholeSpaceCapacity hn p (tsupport ψ) a hcψ ha, ?_, ?_⟩
  · exact (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p (tsupport ψ) a hcψ ha).2.2
  intro j
  obtain ⟨w,_hwcont,_hwbound,_hpE',q,hq,hqrep,hmass⟩ := hbound j
  have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T ⊆
      closure (PParabolic.euclideanBall L) ×ˢ Icc b T := by
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have heq := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p.val hpE
    (PParabolic.euclideanBall L) (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
    b T a hbT ha.le ψ hψ hψb (j+1) (paths j T hbT) (q T hbT) (v j) w
    (hsol j T hbT) (hq T hbT) ((hrep j T hbT).1.mono hsub)
    ((hqrep T hbT).1.mono hsub) (hrep j T hbT).2 (hqrep T hbT).2
  have hus : EqOn (u j) w (tsupport ψ) := by
    intro z hz
    have hzQ := hsQ hz
    rw [hpoint j z hzQ.2, indicator_of_mem hzQ.1]
    exact heq hzQ
  rw [PParabolic.Boundary.Internal.Necessity.penalty_reaction_mass_transport_on_support ψ (u j) w (j+1) hus]
  exact hmass


private theorem finite_penalty_energy_from_mass {n : ℕ} (p : PParabolic.Exponent)
    (L b T a : ℝ) (ha : 0 ≤ a) (N : ℕ)
    (ψ v : PParabolic.Space n × ℝ → ℝ) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T))
    (hUm : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T))
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
      fun x => v (x,t.val))
    (hUn : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T, 0 ≤ U y)
    (hfi : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T))
    (henergy : (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a * (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T))
    (hmass : (∫⁻ y, ENNReal.ofReal ((N : ℝ) * max (ψ y - max (v y) 0) 0)) ≤ C) :
    (∫ y, (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T) ≤ C.toReal ∧
    (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a * C.toReal := by
  let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T
  have hQ : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet.prod measurableSet_Ioo
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) L) b T = volume.restrict Q := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Q,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hvTime : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv.aestronglyMeasurable hQ
  have hvalues : U =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T]
      (fun y => v (y.1,y.2.val)) := by
    have hle := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) U (fun y => v (y.1,y.2.val)) hUm hvTime
      (hU.mono fun _ ht => ht.mono fun _ h => h.le)
    have hge := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun y => v (y.1,y.2.val)) U hvTime hUm
      (hU.mono fun _ ht => ht.mono fun _ h => h.symm.le)
    filter_upwards [hle,hge] with y hy hy'
    exact le_antisymm hy hy'
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => (N : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
  let g : PParabolic.Space n × ℝ → ℝ := fun y => (N : ℝ) * max (ψ y - max (v y) 0) 0
  have hfg : (fun y => ENNReal.ofReal (f y)) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T]
      fun y => ENNReal.ofReal (g (y.1,y.2.val)) := by
    filter_upwards [hvalues,hUn] with y hy hn
    simp only [f,g]
    rw [← hy, max_eq_left hn]
  have hfgint : (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T) =
      ∫⁻ y, ENNReal.ofReal (g y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b T := by
    calc
      _ = ∫⁻ y, ENNReal.ofReal (g (y.1,y.2.val)) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T :=
        lintegral_congr_ae hfg
      _ = _ := by rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]; exact ((PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).lintegral_map (fun y => ENNReal.ofReal (g y))).symm
  have hle : (∫⁻ y, ENNReal.ofReal (f y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T) ≤ C := by
    rw [hfgint,hμ]
    exact (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans hmass
  have hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T, 0 ≤ f y :=
    ae_of_all _ (fun _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  have heq := ofReal_integral_eq_lintegral_ofReal hfi hf0
  have hint : (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b T) ≤ C.toReal := by
    have hh := ENNReal.toReal_mono hC.ne hle
    rw [← heq, ENNReal.toReal_ofReal (integral_nonneg_of_ae hf0)] at hh
    exact hh
  exact ⟨hint,henergy.trans (mul_le_mul_of_nonneg_left hint ha)⟩


private theorem whole_penalty_ball_energy {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R a b t₁ t₂ : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hmass : ∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) *
      max (ψ z - max (u j z) 0) 0)) ≤ C)
    (T L : ℝ) (htT : t₂ < T)
    (hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L)
    (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val)
    (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hsol : ∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
      (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS))
    (hrep : ∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
        ((paths j S hS).interior t : PParabolic.Space n → ℝ))
    (hpoint : ∀ j z, z.2 ∈ Ioo b T → u j z =
      (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) :
    ∀ j S (hS : b < S),
      ∃ z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.DirichletSpace hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
      ∃ d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
      ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → ℝ, ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          hpE (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS) z d ∧
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          (paths j S hS) z U G ∧
        (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S, 0 ≤ U y) ∧
        Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => ((j+1 : ℕ) : ℝ) *
          max (ψ (y.1,y.2.val) - U y) 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ∧
        (∫ y, ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val) - U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ≤ C.toReal ∧
        (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) ≤ a * C.toReal := by
  have hbT : b < T := hbt₁.trans (ht₁t₂.trans_lt htT)
  have hr := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b T ha hbT.le
  have hRL : R < L := by linarith
  have hLpos : 0 < L := hR.trans hRL
  let c := t₂+1
  have hbc : b < c := by dsimp [c]; linarith [hbt₁,ht₁t₂]
  have hs : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
    intro y hy
    have h := hψs hy
    exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,by dsimp [c]; linarith [h.2.2]⟩
  have hsT : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b T := by
    intro y hy
    have h := hψs hy
    exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,h.2.2.trans_lt htT⟩
  have hstep := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_source_penalty_step_four_uniform_bounds n hn p.val hpE L hLpos b c hbc
    a ha ψ hψ hcψ hs hψb
  obtain ⟨_B,_hB,_CP,_hCP,hdata⟩ := hstep.2
  intro j S hS
  obtain ⟨data,_V,_G,_hV,_hG,_hVm,_hVLp,_hGm,_hGLp,_hGb,_hVb,_hEnergy⟩ := hdata (j+1)
  let q := data S hS
  have hpath : q.u = paths j S hS := by
    apply PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hpE hS
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := PParabolic.euclideanBall L) (b := b) (T := S)
        (j+1) a ha ψ hψ hψb)
    · exact q.hsol
    · exact hsol j S hS
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
      (fun x => q.U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] fun x => v j (x,t.val) := by
    filter_upwards [q.hrep.2.2,(hrep j S hS).2] with t ht hv
    filter_upwards [ht.1,hv] with x hx hy
    rw [hpath] at hx
    exact hx.trans hy.symm
  have hvs : EqOn (v j) (u j) (tsupport ψ) := by
    intro y hy
    have hyQ := hsT hy
    have hp := hpoint j y hyQ.2
    rw [indicator_of_mem hyQ.1] at hp
    exact hp.symm
  have hmassv : (∫⁻ y, ENNReal.ofReal (((j+1 : ℕ) : ℝ) *
      max (ψ y - max (v j y) 0) 0)) ≤ C := by
    rw [PParabolic.Boundary.Internal.Necessity.penalty_reaction_mass_transport_on_support ψ (v j) (u j) (j+1) hvs]
    exact hmass j
  have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b S ⊆
      closure (PParabolic.euclideanBall L) ×ˢ Icc b S := by
    intro y hy
    exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
  have hgrad := finite_penalty_energy_from_mass p.val L b S a ha (j+1) ψ (v j) q.U q.G C hC
    ((hrep j S hS).1.mono hsub) q.hrep.1 hsections (q.hclip.mono fun _ h => h.1) q.hfi
    (le_trans (le_add_of_nonneg_left (by positivity : 0 ≤ ‖q.u (PParabolic.FunctionSpaces.Evolution.terminalTime hS)‖ ^ 2 / 2)) q.henergy) hmassv
  refine ⟨q.z,q.d,q.U,q.G,?_,?_,q.hclip.mono (fun _ h => h.1),q.hfi,hgrad.1,hgrad.2⟩
  · simpa only [← hpath] using q.hw
  · simpa only [← hpath] using q.hrep


private theorem continuous_obstacle_whole_space_potential_uniform_ball_energy {n : ℕ} (hn : 2 ≤ n)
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
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ V : PParabolic.Space n × ℝ → ℝ,
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧

      ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
      PParabolic.IsWeakSupersolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) V ∧
      (∀ z ∈ closure (PParabolic.euclideanBall L) ×ˢ Icc b H,
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall L), V (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall L), ∀ t ∈ Icc b H, V (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p.val (PParabolic.Analysis.isOpen_euclideanBall (n := n) L),
        MemLp w p.val.q (volume.restrict (Ioo b H)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b H),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall L)]
            fun x => V (x,t)) ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H ∩ {z | ψ z < V z}) V ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H \ tsupport ψ) V ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) v →
        (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val (PParabolic.euclideanBall L) b H v G) →
        ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          V z ≤ v z) ∧
      PParabolic.IsSuperparabolic p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) (fun z => (V z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ,
        ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H, (V z : EReal) ≤ v z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            ψ z = (V z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ) z = (V z : EReal)) ∧
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z =
          (V z : EReal) ∧
        PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      ∀ L' : ℝ, L ≤ L' →
        ∃ Z : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn Z (closure (PParabolic.euclideanBall L') ×ˢ Icc b H) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ z = (Z z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H)
                (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ) z = (Z z : EReal)) ∧
          (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (Z z : EReal) ∧
            PParabolic.balayage p.val L' b ψ z = (Z z : EReal) ∧
            0 ≤ Z z ∧ Z z ≤ a ∧ ψ z ≤ Z z) ∧
          ∀ t ∈ Icc b H,
            (PParabolic.euclideanBall L).indicator (fun x => V (x,t)) =
              (PParabolic.euclideanBall L').indicator (fun x => Z (x,t))) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H)
          (v : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q → TendstoUniformlyOn v V atTop K) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z = (V z : EReal) ∧
            PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
            0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧
          (∀ j z, z ∈ Q → PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 1 < PParabolic.spatialLength z.1 → v j z = 0) ∧
          ∀ j z, z ∉ tsupport ψ →
            ((j+1 : ℕ) : ℝ) * max (ψ z - max (v j z) 0) 0 = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
          IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
          closure (PParabolic.spaceTimeCylinder D s t) ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T →
          ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞),
            C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
            ∀ L' : ℝ, L ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
              (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
                PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
              eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ (T : ℝ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
        IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
        closure (PParabolic.spaceTimeCylinder D s t) ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
        ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞) (L₀ : ℝ),
          C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
          eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
          ∀ L' : ℝ, L₀ ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
            (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b (max T t₂ + 1),
              PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
            TendstoUniformlyOn
              (fun j z => (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1)
              U atTop K) ∧
      (∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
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
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∀ L' : ℝ,
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L' →
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L' b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
            (PParabolic.Analysis.isBounded_euclideanBall L') hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L') ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ z, z.2 ∈ Ioo b T → U z = (PParabolic.euclideanBall L').indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ (x,z.2)).toReal) z.1) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L').indicator (fun x => v j (x,z.2)) z.1) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - max (u j z) 0) 0)) ≤ C) ∧
        ∀ T : ℝ, t₂ < T → ∀ L : ℝ,
          PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L →
          ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
          ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
            (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
              (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
            (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
              ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
                ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
            (∀ j z, z.2 ∈ Ioo b T → u j z =
              (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
            ∀ j S (hS : b < S),
              ∃ z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.DirichletSpace hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
              ∃ d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
              ∃ V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → ℝ, ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                  hpE (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS) z d ∧
                PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                  (paths j S hS) z V G ∧
                (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S, 0 ≤ V y) ∧
                Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => ((j+1 : ℕ) : ℝ) *
                  max (ψ (y.1,y.2.val) - V y) 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ∧
                (∫ y, ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val) - V y) 0
                  ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ≤ C.toReal ∧
                (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) ≤ a * C.toReal)) := by
  obtain ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv,hballs⟩ :=
    PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_potential_any_ball hn p R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv,hballs,?_⟩
  have hcψ : HasCompactSupport ψ := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).prod (Metric.isBounded_Icc t₁ t₂)).subset hψs
  have hMass : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ j,
      (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - max (u j z) 0) 0)) ≤ C := by
    by_cases ha : 0 < a
    · have hballs' : ∀ T : ℝ, t₂ < T → ∀ L : ℝ,
          PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L →
          ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
          ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
            (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
              (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
            (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
              ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
                ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
            ∀ j z, z.2 ∈ Ioo b T → u j z =
              (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1 := by
        intro T ht L hL
        obtain ⟨hpE,paths,v,hs,hr,_hU,hu⟩ := hballs T ht L hL
        exact ⟨hpE,paths,v,hs,hr,hu⟩
      exact whole_penalty_mass_bound hn p R a b t₁ t₂ hR ha hbt₁ ht₁t₂ ψ hψc hcψ hψb hψs u hballs'
    · have ha0 : a = 0 := by linarith [(hψb (0,0)).1, (hψb (0,0)).2]
      have hψzero (z : PParabolic.Space n × ℝ) : ψ z = 0 := by
        have hz := hψb z
        rw [ha0] at hz
        linarith
      refine ⟨0, by simp, ?_⟩
      intro j
      have hzero' (z : PParabolic.Space n × ℝ) : max (ψ z - max (u j z) 0) 0 = 0 := by
        rw [hψzero z]
        exact max_eq_right (by linarith [le_max_right (u j z) (0 : ℝ)])
      simp only [hzero',mul_zero, ENNReal.ofReal_zero, lintegral_zero, le_refl]
  obtain ⟨C,hC,hmass⟩ := hMass
  refine ⟨C,hC,hmass,?_⟩
  intro T htT L hL
  obtain ⟨hpE,paths,v,hsol,hrep,_hU,hpoint⟩ := hballs T htT L hL
  refine ⟨hpE,paths,v,hsol,hrep,hpoint,?_⟩
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  exact whole_penalty_ball_energy hn p R a b t₁ t₂ hR ha hbt₁ ht₁t₂
    ψ hψc hcψ hψb hψs u C hC hmass T L htT hL hpE paths v hsol hrep hpoint

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem penalty_finite_raw_energy {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (L b S : ℝ) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S) (N : ℕ) (ψ v : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L))
    (d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L))
    (V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.HilbertVec n)
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
      hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P z d)
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) P z V G)
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S))
    (hvrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
      (P.interior t : PParabolic.Space n → ℝ)) (C : ℝ)
    (hbudget : (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) ≤ C) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b S v H ∧
      Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S)) ∧
      (∫ y in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S, ‖H y‖ ^ p.val) ≤ C := by
  let zSob := fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hzSob : MemLp zSob p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b S) :=
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' hw.1
  obtain ⟨W,H,henergy,hsections⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile (PParabolic.Analysis.isOpen_euclideanBall L)
      (PParabolic.Analysis.isBounded_euclideanBall L) zSob hzSob
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S = volume.restrict Q := by
    simp only [Q,PParabolic.spaceTimeCylinder,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hsectionsG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
      (fun x => H (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] fun x => G (x,t) := by
    filter_upwards [hsections,hrep.2.2] with t hs hq
    exact hs.2.trans hq.2.symm
  have hsectionsV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
      (fun x => W (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] fun x => v (x,t.val) := by
    filter_upwards [hsections,hw.2.2.1,hvrep] with t hs hz hu
    have hzv : ((zSob t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := by
      change ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] _
      exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t)).symm.trans (by rw [hz])
    exact hs.1.trans (hzv.trans hu.symm)
  have hWeq : W =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S] v := by
    exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      henergy.value_memLp.aestronglyMeasurable (by
        change AEStronglyMeasurable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall L) b S)
        rw [hμ]; exact hv.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioo).measurableSet)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsectionsV)
  have henergyV := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := henergy) hWeq EventuallyEq.rfl)
  have hHint : Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict Q) := by
    rw [← hμ]
    simpa only [PParabolic.Exponent.q_toReal] using henergy.gradient_memLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hHtime : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => H (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b S).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
    exact henergy.gradient_memLp.aestronglyMeasurable
  have hGjoint : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => H (y.1,y.2.val)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S] G := by
    apply PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hHtime hrep.2.1
    exact hsectionsG
  have hGmem : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) := by
    have hHmem : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => H (y.1,y.2.val)) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).mpr henergy.gradient_memLp
    refine ⟨hrep.2.1, ?_⟩
    rw [← eLpNorm_congr_ae hGjoint]
    exact hHmem.2
  have henergyEq : (∫ y in Q, ‖H y‖ ^ p.val) =
      ∫ t, ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S := by
    have hi : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => ‖G y‖ ^ p.val)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) := by
      simpa only [PParabolic.Exponent.q_toReal] using hGmem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    calc
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S, ‖H (y.1,y.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S := by
        rw [← hμ]
        exact (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure (PParabolic.euclideanBall L) b S (fun y => ‖H y‖ ^ p.val)).symm
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S, ‖G y‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S := by
        apply integral_congr_ae
        filter_upwards [hGjoint] with y hy
        rw [hy]
      _ = _ := by simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using integral_prod_symm _ hi
  exact ⟨H,henergyV,hHint,henergyEq.le.trans hbudget⟩


private theorem penalty_ball_coherent_energy {n : ℕ} (p : PParabolic.Exponent)
    (L b C : ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ S, b < S → ContinuousOn v (closure (PParabolic.euclideanBall L) ×ˢ Icc b S))
    (hfinite : ∀ S, b < S → ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall L) b S v H ∧
      Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S)) ∧
      (∫ y in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b S, ‖H y‖ ^ p.val) ≤ C) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall L ×ˢ Ioi b) v G ∧
      (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val) ∂volume.restrict (PParabolic.euclideanBall L ×ˢ Ioi b)) ≤ ENNReal.ofReal C ∧
      Integrable (fun y => ‖G y‖ ^ p.val) (volume.restrict (PParabolic.euclideanBall L ×ˢ Ioi b)) ∧
      (∫ y in PParabolic.euclideanBall L ×ˢ Ioi b, ‖G y‖ ^ p.val) ≤ C := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall L ×ˢ Ioi b
  let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun j => PParabolic.euclideanBall L ×ˢ Ioo b (b + (j:ℝ) + 1)
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioi
  have hQ (j : ℕ) : IsOpen (Q j) := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioo
  have hQΩ (j : ℕ) : Q j ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hQm (j : ℕ) : MeasurableSet (Q j) := (hQ j).measurableSet
  have hQmono : Monotone Q := by
    intro i j hij y hy
    refine ⟨hy.1,hy.2.1,?_⟩
    have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact hy.2.2.trans_le (by linarith)
  have hcover : (⋃ j, Q j) = Ω := by
    ext y; simp only [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩; exact hQΩ j hj
    · intro hy
      obtain ⟨j,hj⟩ := exists_nat_gt (y.2-b)
      exact ⟨j,hy.1,hy.2,by linarith⟩
  have hvm : AEStronglyMeasurable v (volume.restrict Ω) := by
    rw [← hcover]
    apply aestronglyMeasurable_iUnion_iff.mpr
    intro j
    have hj : b < b + (j:ℝ) + 1 := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    apply ((hcont _ hj).mono ?_).aestronglyMeasurable (hQm j)
    intro y hy
    exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω v := by
    refine ⟨hvm,?_⟩
    intro D hD s t hst hcompact hsub
    let S := max b t + 1
    have hbS : b < S := by dsimp [S]; linarith [le_max_left b t]
    have htS : t < S := by dsimp [S]; linarith [le_max_right b t]
    obtain ⟨H,hE,_hI,_hB⟩ := hfinite S hbS
    have hcl : closure (PParabolic.spaceTimeCylinder D s t) = closure D ×ˢ Icc s t := by
      rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hst.ne]
    have hDsub : D ⊆ PParabolic.euclideanBall L := by
      intro x hx
      have hxΩ := hsub (subset_closure (show (x,(s+t)/2) ∈ PParabolic.spaceTimeCylinder D s t from
        ⟨hx,by constructor <;> linarith⟩))
      exact hxΩ.1
    by_cases hDempty : D = ∅
    · subst D
      refine ⟨0, MemLp.zero, ?_⟩
      filter_upwards with τ
      filter_upwards [ae_restrict_mem (μ := volume) (MeasurableSet.empty : MeasurableSet (∅ : Set (PParabolic.Space n)))] with x hx
      exact False.elim hx
    have ⟨x,hx⟩ : D.Nonempty := Set.nonempty_iff_ne_empty.mpr hDempty
    have hbs : b ≤ s := by
      have hxΩ := hsub (show (x,s) ∈ closure (PParabolic.spaceTimeCylinder D s t) from by
        rw [hcl]; exact ⟨subset_closure hx,left_mem_Icc.mpr hst.le⟩)
      exact hxΩ.2.le
    have htime : Ioo s t ⊆ Ioo b S := fun x hx => ⟨hbs.trans_lt hx.1,hx.2.trans htS⟩
    have hE' := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) hDsub htime)
    have hDb : Bornology.IsBounded D := (hcompact.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hst)
    obtain ⟨z,hz,he⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE') hD hDb)
    exact ⟨z,hz,by filter_upwards [he] with τ hτ; exact hτ.1⟩
  obtain ⟨G,hGm,hGE,_hI,huniqΩ⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩ v hlocal
  have hGcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v G := ⟨hGm,fun D hD s t hst hc hs => (hGE D hD s t hst hc hs).1⟩
  refine ⟨G,hGcoh,?_⟩
  let f : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (‖G y‖ ^ p.val)
  have hfm : AEMeasurable f (volume.restrict Ω) :=
    ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hGm.norm).aemeasurable.ennreal_ofReal
  have hfiniteQ (j : ℕ) : (∫⁻ y, f y ∂volume.restrict (Q j)) ≤ ENNReal.ofReal C := by
    have hbT : b < b + (j:ℝ) + 1 := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    obtain ⟨H,hE,hI,hB⟩ := hfinite _ hbT
    have hH : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q j) v H := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hE)).open_carriers.2
    have hGloc : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q j) v G := by
      refine ⟨hGm.mono_measure (Measure.restrict_mono (hQΩ j) le_rfl),?_⟩
      intro D hD s t hst hc hs
      exact (hGE D hD s t hst hc (hs.trans (hQΩ j))).1
    have hlocalQ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hE)).open_carriers.1
    obtain ⟨_J,_hJm,_hJE,_hJI,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hQ j) v hlocalQ
    have heq := ((huniq G hGloc.1 hGloc.2).1).symm.trans (huniq H hH.1 hH.2).1
    calc
      _ = ∫⁻ y, ENNReal.ofReal (‖H y‖ ^ p.val) ∂volume.restrict (Q j) :=
        lintegral_congr_ae (heq.mono fun _ h => by simp [f,h])
      _ = ENNReal.ofReal (∫ y in Q j, ‖H y‖ ^ p.val) :=
        (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hB
  let q : ℕ → PParabolic.Space n × ℝ → ℝ≥0∞ := fun j y => (Q j).indicator f y
  have hqm (j : ℕ) : AEMeasurable (q j) (volume.restrict Ω) := hfm.indicator (hQm j)
  have hqmono : ∀ x, Monotone (fun j => q j x) := by
    intro x i j hij
    by_cases hx : x ∈ Q i
    · have hxj := hQmono hij hx
      simp [q,hx,hxj]
    · simp only [q,Set.indicator_of_notMem hx]
      exact bot_le
  have hqeq : (fun x => ⨆ j, q j x) =ᵐ[volume.restrict Ω] f := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    have hx' : x ∈ ⋃ j, Q j := by rw [hcover]; exact hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
    apply le_antisymm
    · apply iSup_le; intro k; by_cases hk : x ∈ Q k <;> simp [q,hk]
    · exact le_iSup_of_le j (by simp [q,hj])
  have hglobal : (∫⁻ y, f y ∂volume.restrict Ω) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ y, ⨆ j, q j y ∂volume.restrict Ω := lintegral_congr_ae hqeq.symm
      _ = ⨆ j, ∫⁻ y, q j y ∂volume.restrict Ω := lintegral_iSup' hqm (Eventually.of_forall hqmono)
      _ = ⨆ j, ∫⁻ y, f y ∂volume.restrict (Q j) := by
        congr 1; funext j
        rw [lintegral_indicator (hQm j), Measure.restrict_restrict_of_subset (hQΩ j)]
      _ ≤ _ := iSup_le hfiniteQ
  have hC : 0 ≤ C := by
    obtain ⟨H,_hH,_hi,hE⟩ := hfinite (b+1) (by linarith)
    exact (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans hE
  have hfin : (∫⁻ y, f y ∂volume.restrict Ω) ≠ ⊤ := ne_of_lt (hglobal.trans_lt ENNReal.ofReal_lt_top)
  have hnonneg : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ ‖G y‖ ^ p.val :=
    Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hmeas : AEStronglyMeasurable (fun y => ‖G y‖ ^ p.val) (volume.restrict Ω) :=
    (hGm.norm.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hint := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hmeas hnonneg hfin
  have hreal : (∫ y in Ω, ‖G y‖ ^ p.val) ≤ C := by
    have hl := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [← hl] at hglobal
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hglobal
  exact ⟨hglobal,hint,hreal⟩


private theorem continuous_obstacle_whole_space_potential_ball_energy_all_time {n : ℕ} (hn : 2 ≤ n)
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
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ V : PParabolic.Space n × ℝ → ℝ,
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧

      ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
      PParabolic.IsWeakSupersolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) V ∧
      (∀ z ∈ closure (PParabolic.euclideanBall L) ×ˢ Icc b H,
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall L), V (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall L), ∀ t ∈ Icc b H, V (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p.val (PParabolic.Analysis.isOpen_euclideanBall (n := n) L),
        MemLp w p.val.q (volume.restrict (Ioo b H)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b H),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall L)]
            fun x => V (x,t)) ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H ∩ {z | ψ z < V z}) V ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H \ tsupport ψ) V ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) v →
        (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val (PParabolic.euclideanBall L) b H v G) →
        ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          V z ≤ v z) ∧
      PParabolic.IsSuperparabolic p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) (fun z => (V z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ,
        ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H, (V z : EReal) ≤ v z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            ψ z = (V z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ) z = (V z : EReal)) ∧
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z =
          (V z : EReal) ∧
        PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      ∀ L' : ℝ, L ≤ L' →
        ∃ Z : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn Z (closure (PParabolic.euclideanBall L') ×ˢ Icc b H) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ z = (Z z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H)
                (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ) z = (Z z : EReal)) ∧
          (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (Z z : EReal) ∧
            PParabolic.balayage p.val L' b ψ z = (Z z : EReal) ∧
            0 ≤ Z z ∧ Z z ≤ a ∧ ψ z ≤ Z z) ∧
          ∀ t ∈ Icc b H,
            (PParabolic.euclideanBall L).indicator (fun x => V (x,t)) =
              (PParabolic.euclideanBall L').indicator (fun x => Z (x,t))) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H)
          (v : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q → TendstoUniformlyOn v V atTop K) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z = (V z : EReal) ∧
            PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
            0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧
          (∀ j z, z ∈ Q → PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 1 < PParabolic.spatialLength z.1 → v j z = 0) ∧
          ∀ j z, z ∉ tsupport ψ →
            ((j+1 : ℕ) : ℝ) * max (ψ z - max (v j z) 0) 0 = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
          IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
          closure (PParabolic.spaceTimeCylinder D s t) ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T →
          ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞),
            C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
            ∀ L' : ℝ, L ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
              (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
                PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
              eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ (T : ℝ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
        IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
        closure (PParabolic.spaceTimeCylinder D s t) ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
        ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞) (L₀ : ℝ),
          C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
          eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
          ∀ L' : ℝ, L₀ ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
            (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b (max T t₂ + 1),
              PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
            TendstoUniformlyOn
              (fun j z => (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1)
              U atTop K) ∧
      (∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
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
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∀ L' : ℝ,
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L' →
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L' b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
            (PParabolic.Analysis.isBounded_euclideanBall L') hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L') ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ z, z.2 ∈ Ioo b T → U z = (PParabolic.euclideanBall L').indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ (x,z.2)).toReal) z.1) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L').indicator (fun x => v j (x,z.2)) z.1) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - max (u j z) 0) 0)) ≤ C) ∧
        ∀ T : ℝ, t₂ < T → ∀ L : ℝ,
          PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L →
          ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
          ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
            (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
              (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
            (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
              ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
                ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
            (∀ j z, z.2 ∈ Ioo b T → u j z =
              (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
            (∀ j S (hS : b < S),
              ∃ z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.DirichletSpace hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
              ∃ d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
              ∃ V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → ℝ, ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                  hpE (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS) z d ∧
                PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                  (paths j S hS) z V G ∧
                (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S, 0 ≤ V y) ∧
                Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => ((j+1 : ℕ) : ℝ) *
                  max (ψ (y.1,y.2.val) - V y) 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ∧
                (∫ y, ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val) - V y) 0
                  ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ≤ C.toReal ∧
                (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) ≤ a * C.toReal) ∧
            (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val (PParabolic.euclideanBall L ×ˢ Ioi b) (v j) G ∧
              (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
                ∂volume.restrict (PParabolic.euclideanBall L ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal) ∧
              Integrable (fun y => ‖G y‖ ^ p.val.val) (volume.restrict (PParabolic.euclideanBall L ×ˢ Ioi b)) ∧
              (∫ y in PParabolic.euclideanBall L ×ˢ Ioi b, ‖G y‖ ^ p.val.val) ≤ a*C.toReal))) := by
  obtain ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv,hballs,
    C,hC,hmass,hballEnergy⟩ :=
    continuous_obstacle_whole_space_potential_uniform_ball_energy hn p R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv,hballs,C,hC,hmass,?_⟩
  intro T htT L hL
  obtain ⟨hpE,paths,v,hsol,hrep,hpoint,hfinite⟩ := hballEnergy T htT L hL
  refine ⟨hpE,paths,v,hsol,hrep,hpoint,hfinite,?_⟩
  intro j
  apply penalty_ball_coherent_energy p.val L b (a*C.toReal) (v j)
  · intro S hS
    exact (hrep j S hS).1
  · intro S hS
    obtain ⟨z,d,V,G,hw,hjoint,_hpos,_hfi,_hM,hB⟩ := hfinite j S hS
    have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b S ⊆
        closure (PParabolic.euclideanBall L) ×ˢ Icc b S := by
      intro y hy
      exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    exact penalty_finite_raw_energy hn p.val L b S hpE (paths j S hS) (j+1) ψ (v j)
      z d V G hw hjoint ((hrep j S hS).1.mono hsub) (hrep j S hS).2 (a*C.toReal) hB

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem whole_coherent_gradient_from_balls {n : ℕ} (p : PParabolic.Exponent) (b : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (B : ℝ≥0∞)
    (L : ℕ → ℝ) (v : ℕ → PParabolic.Space n × ℝ → ℝ) (H : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsub : ∀ (k : ℕ), PParabolic.euclideanBall (n := n) ((k:ℝ)+1) ×ˢ Ioo b (b+(k:ℝ)+1) ⊆
      PParabolic.euclideanBall (L k) ×ˢ Ioi b)
    (hv : ∀ k, ContinuousOn (v k) (PParabolic.euclideanBall ((k:ℝ)+1) ×ˢ Ioo b (b+(k:ℝ)+1)))
    (heq : ∀ k, EqOn u (v k) (PParabolic.euclideanBall ((k:ℝ)+1) ×ˢ Ioo b (b+(k:ℝ)+1)))
    (hH : ∀ k, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall (L k) ×ˢ Ioi b) (v k) (H k))
    (hbound : ∀ k, (∫⁻ y, ENNReal.ofReal (‖H k y‖ ^ p.val)
      ∂volume.restrict (PParabolic.euclideanBall (L k) ×ˢ Ioi b)) ≤ B) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) u G ∧
      (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val)
        ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ B := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := (univ : Set (PParabolic.Space n)) ×ˢ Ioi b
  let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun k => PParabolic.euclideanBall ((k:ℝ)+1) ×ˢ Ioo b (b+(k:ℝ)+1)
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioi
  have hQ (k : ℕ) : IsOpen (Q k) := (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
  have hQΩ (k : ℕ) : Q k ⊆ Ω := fun _ hz => ⟨mem_univ _,hz.2.1⟩
  have hmono : Monotone Q := by
    intro i j hij x hx
    have hh : (i:ℝ) ≤ j := by exact_mod_cast hij
    change PParabolic.spatialLength x.1 < (i:ℝ)+1 ∧ b < x.2 ∧ x.2 < b+(i:ℝ)+1 at hx
    change PParabolic.spatialLength x.1 < (j:ℝ)+1 ∧ b < x.2 ∧ x.2 < b+(j:ℝ)+1
    exact ⟨hx.1.trans_le (by linarith),hx.2.1,hx.2.2.trans_le (by linarith)⟩
  have hcover : (⋃ k, Q k) = Ω := by
    ext y; simp only [mem_iUnion]
    constructor
    · rintro ⟨k,hk⟩; exact hQΩ k hk
    · intro hy
      obtain ⟨k,hk⟩ := exists_nat_gt (max (PParabolic.spatialLength y.1) (y.2-b))
      refine ⟨k,?_,hy.2,?_⟩
      · change PParabolic.spatialLength y.1 < (k:ℝ)+1
        linarith [lt_of_le_of_lt (le_max_left (PParabolic.spatialLength y.1) (y.2-b)) hk]
      · linarith [lt_of_le_of_lt (le_max_right (PParabolic.spatialLength y.1) (y.2-b)) hk]
  have hcompact (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∃ k, K ⊆ Q k := by
    have hKcover : K ⊆ ⋃ k, Q k := by rw [hcover]; exact hKΩ
    obtain ⟨F,hF⟩ := hK.elim_finite_subcover Q hQ hKcover
    refine ⟨F.sup id,?_⟩
    intro x hx
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (hF hx)
    exact hmono (Finset.le_sup (f := id) hk) hxk
  have hum (k : ℕ) : AEStronglyMeasurable u (volume.restrict (Q k)) := by
    have he : v k =ᵐ[volume.restrict (Q k)] u := by
      filter_upwards [ae_restrict_mem (hQ k).measurableSet] with y hy
      exact (heq k hy).symm
    exact ((hv k).aestronglyMeasurable (hQ k).measurableSet).congr he
  have huΩ : AEStronglyMeasurable u (volume.restrict Ω) := by
    rw [← hcover]; exact aestronglyMeasurable_iUnion_iff.mpr hum
  have hcoh (k : ℕ) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q k) u (H k) := by
    refine ⟨(hH k).1.mono_measure (Measure.restrict_mono (hsub k) le_rfl),?_⟩
    intro D hD s t hst hc hDq
    have hE := (hH k).2 D hD s t hst hc (hDq.trans (hsub k))
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) _ EventuallyEq.rfl)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with y hy
    exact (heq k (hDq (subset_closure hy))).symm
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω u := by
    refine ⟨huΩ,?_⟩
    intro D hD s t hst hc hs
    obtain ⟨k,hk⟩ := hcompact (closure (PParabolic.spaceTimeCylinder D s t)) hc hs
    have hE := (hcoh k).2 D hD s t hst hc hk
    have hDb : Bornology.IsBounded D := (hc.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hst)
    obtain ⟨z,hz,hzu⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hD hDb)
    exact ⟨z,hz,by filter_upwards [hzu] with τ hτ; exact hτ.1⟩
  obtain ⟨G,hGm,hGE,_hI,_huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩ u hlocal
  have hGcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G := ⟨hGm,fun D hD s t hst hc hs => (hGE D hD s t hst hc hs).1⟩
  refine ⟨G,hGcoh,?_⟩
  let f : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (‖G y‖ ^ p.val)
  have hfm : AEMeasurable f (volume.restrict Ω) :=
    ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hGm.norm).aemeasurable.ennreal_ofReal
  have hfinite (k : ℕ) : (∫⁻ y, f y ∂volume.restrict (Q k)) ≤ B := by
    have hGk : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q k) u G := by
      refine ⟨hGm.mono_measure (Measure.restrict_mono (hQΩ k) le_rfl),?_⟩
      intro D hD s t hst hc hs
      exact (hGE D hD s t hst hc (hs.trans (hQΩ k))).1
    have hlocalQ : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (Q k) u := by
      refine ⟨hum k,?_⟩
      intro D hD s t hst hc hs
      have hE := (hcoh k).2 D hD s t hst hc hs
      have hbD : Bornology.IsBounded D := (hc.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hst)
      obtain ⟨z,hz,he⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hD hbD)
      exact ⟨z,hz,by filter_upwards [he] with τ ht; exact ht.1⟩
    obtain ⟨_J,_hJm,_hJE,_hJI,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hQ k) u hlocalQ
    have he := ((huniq G hGk.1 hGk.2).1).symm.trans (huniq (H k) (hcoh k).1 (hcoh k).2).1
    calc
      _ = ∫⁻ y, ENNReal.ofReal (‖H k y‖ ^ p.val) ∂volume.restrict (Q k) :=
        lintegral_congr_ae (he.mono fun _ hh => by simp [f,hh])
      _ ≤ ∫⁻ y, ENNReal.ofReal (‖H k y‖ ^ p.val) ∂volume.restrict (PParabolic.euclideanBall (L k) ×ˢ Ioi b) :=
        lintegral_mono' (Measure.restrict_mono (hsub k) le_rfl) (fun _ => le_rfl)
      _ ≤ B := hbound k
  let q : ℕ → PParabolic.Space n × ℝ → ℝ≥0∞ := fun k y => (Q k).indicator f y
  have hqm (k : ℕ) : AEMeasurable (q k) (volume.restrict Ω) := hfm.indicator (hQ k).measurableSet
  have hqmono : ∀ x, Monotone (fun k => q k x) := by
    intro x i j hij
    by_cases hx : x ∈ Q i
    · have hxj := hmono hij hx
      simp [q,hx,hxj]
    · simp only [q,Set.indicator_of_notMem hx]; exact bot_le
  have hqeq : (fun x => ⨆ k, q k x) =ᵐ[volume.restrict Ω] f := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    have hx' : x ∈ ⋃ k, Q k := by rw [hcover]; exact hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx'
    apply le_antisymm
    · apply iSup_le; intro j; by_cases hj : x ∈ Q j <;> simp [q,hj]
    · exact le_iSup_of_le k (by simp [q,hk])
  calc
    _ = ∫⁻ y, ⨆ k, q k y ∂volume.restrict Ω := lintegral_congr_ae hqeq.symm
    _ = ⨆ k, ∫⁻ y, q k y ∂volume.restrict Ω := lintegral_iSup' hqm (Eventually.of_forall hqmono)
    _ = ⨆ k, ∫⁻ y, f y ∂volume.restrict (Q k) := by
      congr 1; funext k
      rw [lintegral_indicator (hQ k).measurableSet, Measure.restrict_restrict_of_subset (hQΩ k)]
    _ ≤ B := iSup_le hfinite


private theorem whole_penalty_nonnegative {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R a b t₁ t₂ : ℝ)
    (hR : 0 < R) (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ) (huzero : ∀ j y, y.2 ≤ b → u j y = 0)
    (hballs : ∀ T : ℝ, t₂ < T → ∀ L : ℝ,
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L →
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
      ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        ∀ j z, z.2 ∈ Ioo b T → u j z =
          (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) :
    ∀ j y, 0 ≤ u j y := by
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  intro j y
  by_cases hy : y.2 ≤ b
  · rw [huzero j y hy]
  · have hby : b < y.2 := lt_of_not_ge hy
    let T := max (t₂+1) (y.2+1)
    have htT : t₂ < T := by dsimp [T]; linarith [le_max_left (t₂+1) (y.2+1)]
    have hyT : y.2 < T := by dsimp [T]; linarith [le_max_right (t₂+1) (y.2+1)]
    have hbT : b < T := hby.trans hyT
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 3
    have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L := by dsimp [L]; linarith
    have hr := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b T ha hbT.le
    have hRL : R < L := by dsimp [L]; linarith
    have hLp : 0 < L := hR.trans hRL
    let c := t₂+1
    have hbc : b < c := by dsimp [c]; linarith [hbt₁,ht₁t₂]
    have hs : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
      intro z hz
      have h := hψs hz
      exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,by dsimp [c]; linarith [h.2.2]⟩
    obtain ⟨hpE,paths,v,hsol,hrep,hpoint⟩ := hballs T htT L hL
    have hpRange : (2*(n:ℝ)/((n:ℝ)+1) < p.val.val ∧ p.val.val < 2) ∨ 2 < p.val.val := Or.inr p.property
    obtain ⟨hpE',q,w,f,W,G,H,μ,ν,B,C,hq,_huq,_hcq,hwrep,hwbound,_rest⟩ :=
      PParabolic.Capacity.Internal.Necessity.nproof_continuous_penalization_source_complete hn p.val hpRange L hLp b c a hbc ha
        ψ hψ hcψ hs hψb (fun hp => (not_lt_of_gt p.property hp).elim)
    by_cases hx : y.1 ∈ PParabolic.euclideanBall L
    · have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T ⊆
          closure (PParabolic.euclideanBall L) ×ˢ Icc b T := by
        intro z hz
        exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
      have heq := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p.val hpE (PParabolic.euclideanBall L)
        (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) b T a hbT ha ψ hψ hψb (j+1)
        (paths j T hbT) (q j T hbT) (v j) (w j) (hsol j T hbT) (hq j T hbT)
        ((hrep j T hbT).1.mono hsub) ((hwrep j T hbT).1.mono hsub)
        (hrep j T hbT).2 (hwrep j T hbT).2
      have hu := hpoint j y ⟨hby,hyT⟩
      rw [indicator_of_mem hx] at hu
      rw [hu,heq ⟨hx,hby,hyT⟩]
      exact (hwbound j y ⟨hx,hby⟩).1
    · rw [hpoint j y ⟨hby,hyT⟩,indicator_of_notMem hx]


private theorem continuous_obstacle_whole_space_potential_complete_energy {n : ℕ} (hn : 2 ≤ n)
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
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ V : PParabolic.Space n × ℝ → ℝ,
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧

      ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
      PParabolic.IsWeakSupersolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) V ∧
      (∀ z ∈ closure (PParabolic.euclideanBall L) ×ˢ Icc b H,
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall L), V (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall L), ∀ t ∈ Icc b H, V (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p.val (PParabolic.Analysis.isOpen_euclideanBall (n := n) L),
        MemLp w p.val.q (volume.restrict (Ioo b H)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b H),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall L)]
            fun x => V (x,t)) ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H ∩ {z | ψ z < V z}) V ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H \ tsupport ψ) V ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) v →
        (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val (PParabolic.euclideanBall L) b H v G) →
        ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          V z ≤ v z) ∧
      PParabolic.IsSuperparabolic p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) (fun z => (V z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ,
        ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H, (V z : EReal) ≤ v z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            ψ z = (V z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ) z = (V z : EReal)) ∧
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z =
          (V z : EReal) ∧
        PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      ∀ L' : ℝ, L ≤ L' →
        ∃ Z : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn Z (closure (PParabolic.euclideanBall L') ×ˢ Icc b H) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ z = (Z z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H)
                (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ) z = (Z z : EReal)) ∧
          (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (Z z : EReal) ∧
            PParabolic.balayage p.val L' b ψ z = (Z z : EReal) ∧
            0 ≤ Z z ∧ Z z ≤ a ∧ ψ z ≤ Z z) ∧
          ∀ t ∈ Icc b H,
            (PParabolic.euclideanBall L).indicator (fun x => V (x,t)) =
              (PParabolic.euclideanBall L').indicator (fun x => Z (x,t))) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H)
          (v : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q → TendstoUniformlyOn v V atTop K) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z = (V z : EReal) ∧
            PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
            0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧
          (∀ j z, z ∈ Q → PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 1 < PParabolic.spatialLength z.1 → v j z = 0) ∧
          ∀ j z, z ∉ tsupport ψ →
            ((j+1 : ℕ) : ℝ) * max (ψ z - max (v j z) 0) 0 = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
          IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
          closure (PParabolic.spaceTimeCylinder D s t) ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T →
          ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞),
            C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
            ∀ L' : ℝ, L ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
              (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
                PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
              eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ (T : ℝ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
        IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
        closure (PParabolic.spaceTimeCylinder D s t) ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
        ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞) (L₀ : ℝ),
          C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
          eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
          ∀ L' : ℝ, L₀ ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
            (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b (max T t₂ + 1),
              PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
            TendstoUniformlyOn
              (fun j z => (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1)
              U atTop K) ∧
      (∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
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
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∀ L' : ℝ,
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L' →
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L' b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
            (PParabolic.Analysis.isBounded_euclideanBall L') hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L') ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ z, z.2 ∈ Ioo b T → U z = (PParabolic.euclideanBall L').indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ (x,z.2)).toReal) z.1) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L').indicator (fun x => v j (x,z.2)) z.1) ∧
      (∀ j y, 0 ≤ u j y) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ (C + ENNReal.ofReal (a*C.toReal)) < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)) ≤ C) ∧
        (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
          (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
            ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal) ∧
          (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)) +
            (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
              ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ C + ENNReal.ofReal (a*C.toReal)) ∧
        ∀ T : ℝ, t₂ < T → ∀ L : ℝ,
          PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L →
          ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
          ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
            (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
              (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
            (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
              ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
                ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
            (∀ j z, z.2 ∈ Ioo b T → u j z =
              (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
            (∀ j S (hS : b < S),
              ∃ z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.DirichletSpace hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
              ∃ d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
              ∃ V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → ℝ, ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                  hpE (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS) z d ∧
                PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                  (paths j S hS) z V G ∧
                (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S, 0 ≤ V y) ∧
                Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => ((j+1 : ℕ) : ℝ) *
                  max (ψ (y.1,y.2.val) - V y) 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ∧
                (∫ y, ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val) - V y) 0
                  ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ≤ C.toReal ∧
                (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) ≤ a * C.toReal) ∧
            (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val (PParabolic.euclideanBall L ×ˢ Ioi b) (v j) G ∧
              (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
                ∂volume.restrict (PParabolic.euclideanBall L ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal) ∧
              Integrable (fun y => ‖G y‖ ^ p.val.val) (volume.restrict (PParabolic.euclideanBall L ×ˢ Ioi b)) ∧
              (∫ y in PParabolic.euclideanBall L ×ˢ Ioi b, ‖G y‖ ^ p.val.val) ≤ a*C.toReal))) := by
  classical
  obtain ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv,hballs,
    C,hC,hmass,hballEnergy⟩ :=
    continuous_obstacle_whole_space_potential_ball_energy_all_time hn p R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  have hcψ : HasCompactSupport ψ := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).prod (Metric.isBounded_Icc t₁ t₂)).subset hψs
  have hballs' : ∀ T : ℝ, t₂ < T → ∀ L : ℝ,
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L →
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
      ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        ∀ j z, z.2 ∈ Ioo b T → u j z =
          (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1 := by
    intro T ht L hL
    obtain ⟨hpE,paths,v,hs,hr,_hU,hu⟩ := hballs T ht L hL
    exact ⟨hpE,paths,v,hs,hr,hu⟩
  have hpos := whole_penalty_nonnegative hn p R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψc hcψ hψb hψs u huzero hballs'
  have hmass' (j : ℕ) :
      (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)) ≤ C := by
    have he : (fun z => ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)) =
        (fun z => ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - max (u j z) 0) 0)) := by
      funext z
      rw [max_eq_left (hpos j z)]
    rw [he]
    exact hmass j
  have hsum : C + ENNReal.ofReal (a*C.toReal) < ⊤ := ENNReal.add_lt_top.mpr ⟨hC,ENNReal.ofReal_lt_top⟩
  refine ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv,hballs,hpos,C,hC,hsum,hmass',?_,hballEnergy⟩
  intro j
  have hd (k : ℕ) : ∃ L : ℝ, ∃ v : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (PParabolic.euclideanBall (n := n) ((k:ℝ)+1) ×ˢ Ioo b (b+(k:ℝ)+1) ⊆ PParabolic.euclideanBall L ×ˢ Ioi b) ∧
      ContinuousOn v (PParabolic.euclideanBall ((k:ℝ)+1) ×ˢ Ioo b (b+(k:ℝ)+1)) ∧
      EqOn (u j) v (PParabolic.euclideanBall ((k:ℝ)+1) ×ˢ Ioo b (b+(k:ℝ)+1)) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val (PParabolic.euclideanBall L ×ˢ Ioi b) v H ∧
      (∫⁻ y, ENNReal.ofReal (‖H y‖ ^ p.val.val) ∂volume.restrict (PParabolic.euclideanBall L ×ˢ Ioi b)) ≤
        ENNReal.ofReal (a*C.toReal) := by
    let T := max (t₂+1) (b+(k:ℝ)+2)
    let L := max ((k:ℝ)+2) (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+3)
    have htT : t₂ < T := by dsimp [T]; linarith [le_max_left (t₂+1) (b+(k:ℝ)+2)]
    have htop : b+(k:ℝ)+1 < T := by dsimp [T]; linarith [le_max_right (t₂+1) (b+(k:ℝ)+2)]
    have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L := by
      dsimp [L]; linarith [le_max_right ((k:ℝ)+2) (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+3)]
    have hkL : (k:ℝ)+1 < L := by
      dsimp [L]; linarith [le_max_left ((k:ℝ)+2) (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T+3)]
    have hbT : b < T := hbt₁.trans (ht₁t₂.trans_lt htT)
    obtain ⟨hpE,paths,v,hsol,hrep,hpoint,hfinite,hG⟩ := hballEnergy T htT L hL
    obtain ⟨H,hcoh,hbound,_hi,_hr⟩ := hG j
    have hsub : PParabolic.euclideanBall (n := n) ((k:ℝ)+1) ×ˢ Ioo b (b+(k:ℝ)+1) ⊆
        PParabolic.euclideanBall L ×ˢ Ioi b := by
      intro y hy
      exact ⟨hy.1.trans hkL,hy.2.1⟩
    refine ⟨L,v j,H,hsub,?_,?_,hcoh,hbound⟩
    · apply ((hrep j T hbT).1).mono
      intro y hy
      exact ⟨subset_closure (hsub hy).1,hy.2.1.le,(hy.2.2.trans htop).le⟩
    · intro y hy
      have hh := hpoint j y ⟨hy.2.1,hy.2.2.trans htop⟩
      rw [indicator_of_mem (hsub hy).1] at hh
      exact hh
  choose L v H hsub hv heq hcoh hbound using hd
  obtain ⟨G,hG,hglobal⟩ := whole_coherent_gradient_from_balls p.val b (u j)
    (ENNReal.ofReal (a*C.toReal)) L v H hsub hv heq hcoh hbound
  exact ⟨G,hG,hglobal,add_le_add (hmass' j) hglobal⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal

private theorem whole_penalty_order_and_bound {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R a b t₁ t₂ : ℝ)
    (hR : 0 < R) (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψb : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ) (huzero : ∀ j y, y.2 ≤ b → u j y = 0)
    (hballs : ∀ T : ℝ, t₂ < T → ∀ L : ℝ,
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L →
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
      ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        ∀ j z, z.2 ∈ Ioo b T → u j z =
          (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) :
    ∀ j y, 0 ≤ u j y ∧ u j y ≤ u (j+1) y ∧ u (j+1) y ≤ a := by
  have ha : 0 ≤ a := (hψb (0,0)).1.trans (hψb (0,0)).2
  intro j y
  by_cases hy : y.2 ≤ b
  · simp only [huzero j y hy, huzero (j+1) y hy, le_refl, true_and]
    exact ha
  · have hby : b < y.2 := lt_of_not_ge hy
    let T := max (t₂+1) (y.2+1)
    have htT : t₂ < T := by dsimp [T]; linarith [le_max_left (t₂+1) (y.2+1)]
    have hyT : y.2 < T := by dsimp [T]; linarith [le_max_right (t₂+1) (y.2+1)]
    have hbT : b < T := hby.trans hyT
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 3
    have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L := by dsimp [L]; linarith
    have hr := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R a b T ha hbT.le
    have hRL : R < L := by dsimp [L]; linarith
    have hLp : 0 < L := hR.trans hRL
    let c := t₂+1
    have hbc : b < c := by dsimp [c]; linarith [hbt₁,ht₁t₂]
    have hs : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
      intro z hz
      have h := hψs hz
      exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,by dsimp [c]; linarith [h.2.2]⟩
    obtain ⟨hpE,paths,v,hsol,hrep,hpoint⟩ := hballs T htT L hL
    have hpRange : (2*(n:ℝ)/((n:ℝ)+1) < p.val.val ∧ p.val.val < 2) ∨ 2 < p.val.val := Or.inr p.property
    obtain ⟨hpE',q,w,f,W,G,H,μ,ν,B,C,hq,_huq,_hcq,hwrep,hwbound,hwmon,_rest⟩ :=
      PParabolic.Capacity.Internal.Necessity.nproof_continuous_penalization_source_complete hn p.val hpRange L hLp b c a hbc ha
        ψ hψ hcψ hs hψb (fun hp => (not_lt_of_gt p.property hp).elim)
    by_cases hx : y.1 ∈ PParabolic.euclideanBall L
    · have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) L) b T ⊆
          closure (PParabolic.euclideanBall L) ×ˢ Icc b T := by
        intro z hz
        exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
      have heq (i : ℕ) := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p.val hpE (PParabolic.euclideanBall L)
        (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L) b T a hbT ha ψ hψ hψb (i+1)
        (paths i T hbT) (q i T hbT) (v i) (w i) (hsol i T hbT) (hq i T hbT)
        ((hrep i T hbT).1.mono hsub) ((hwrep i T hbT).1.mono hsub)
        (hrep i T hbT).2 (hwrep i T hbT).2
      have hu (i : ℕ) : u i y = w i y := by
        have hh := hpoint i y ⟨hby,hyT⟩
        rw [indicator_of_mem hx] at hh
        exact hh.trans (heq i ⟨hx,hby,hyT⟩)
      rw [hu j,hu (j+1)]
      exact ⟨(hwbound j y ⟨hx,hby⟩).1,hwmon y ⟨hx,hby⟩ (Nat.le_succ j),
        (hwbound (j+1) y ⟨hx,hby⟩).2⟩
    · have hu (i : ℕ) : u i y = 0 := by
        rw [hpoint i y ⟨hby,hyT⟩,indicator_of_notMem hx]
      simp only [hu j,hu (j+1),le_refl,true_and]
      exact ha


private theorem continuous_obstacle_whole_space_potential_complete_energy_order {n : ℕ} (hn : 2 ≤ n)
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
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ V : PParabolic.Space n × ℝ → ℝ,
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧

      ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
      PParabolic.IsWeakSupersolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) V ∧
      (∀ z ∈ closure (PParabolic.euclideanBall L) ×ˢ Icc b H,
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall L), V (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall L), ∀ t ∈ Icc b H, V (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p.val (PParabolic.Analysis.isOpen_euclideanBall (n := n) L),
        MemLp w p.val.q (volume.restrict (Ioo b H)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b H),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall L)]
            fun x => V (x,t)) ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H ∩ {z | ψ z < V z}) V ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H \ tsupport ψ) V ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) v →
        (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val (PParabolic.euclideanBall L) b H v G) →
        ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          V z ≤ v z) ∧
      PParabolic.IsSuperparabolic p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) (fun z => (V z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ,
        ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H, (V z : EReal) ≤ v z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            ψ z = (V z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ) z = (V z : EReal)) ∧
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z =
          (V z : EReal) ∧
        PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      ∀ L' : ℝ, L ≤ L' →
        ∃ Z : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn Z (closure (PParabolic.euclideanBall L') ×ˢ Icc b H) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ z = (Z z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H)
                (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ) z = (Z z : EReal)) ∧
          (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (Z z : EReal) ∧
            PParabolic.balayage p.val L' b ψ z = (Z z : EReal) ∧
            0 ≤ Z z ∧ Z z ≤ a ∧ ψ z ≤ Z z) ∧
          ∀ t ∈ Icc b H,
            (PParabolic.euclideanBall L).indicator (fun x => V (x,t)) =
              (PParabolic.euclideanBall L').indicator (fun x => Z (x,t))) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H)
          (v : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q → TendstoUniformlyOn v V atTop K) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z = (V z : EReal) ∧
            PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
            0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧
          (∀ j z, z ∈ Q → PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 1 < PParabolic.spatialLength z.1 → v j z = 0) ∧
          ∀ j z, z ∉ tsupport ψ →
            ((j+1 : ℕ) : ℝ) * max (ψ z - max (v j z) 0) 0 = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
          IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
          closure (PParabolic.spaceTimeCylinder D s t) ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T →
          ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞),
            C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
            ∀ L' : ℝ, L ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
              (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
                PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
              eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ (T : ℝ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
        IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
        closure (PParabolic.spaceTimeCylinder D s t) ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
        ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞) (L₀ : ℝ),
          C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
          eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
          ∀ L' : ℝ, L₀ ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
            (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b (max T t₂ + 1),
              PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
            TendstoUniformlyOn
              (fun j z => (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1)
              U atTop K) ∧
      (∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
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
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∀ L' : ℝ,
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L' →
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L' b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
            (PParabolic.Analysis.isBounded_euclideanBall L') hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L') ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ z, z.2 ∈ Ioo b T → U z = (PParabolic.euclideanBall L').indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ (x,z.2)).toReal) z.1) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L').indicator (fun x => v j (x,z.2)) z.1) ∧
      (∀ j y, 0 ≤ u j y) ∧
      (∀ j y, 0 ≤ u j y ∧ u j y ≤ u (j+1) y ∧ u (j+1) y ≤ a) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ (C + ENNReal.ofReal (a*C.toReal)) < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)) ≤ C) ∧
        (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
          (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
            ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal) ∧
          (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)) +
            (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
              ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ C + ENNReal.ofReal (a*C.toReal)) ∧
        ∀ T : ℝ, t₂ < T → ∀ L : ℝ,
          PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L →
          ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
          ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
            (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
              (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
            (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
              ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
                ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
            (∀ j z, z.2 ∈ Ioo b T → u j z =
              (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
            (∀ j S (hS : b < S),
              ∃ z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.DirichletSpace hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
              ∃ d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
              ∃ V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → ℝ, ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                  hpE (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS) z d ∧
                PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                  (paths j S hS) z V G ∧
                (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S, 0 ≤ V y) ∧
                Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => ((j+1 : ℕ) : ℝ) *
                  max (ψ (y.1,y.2.val) - V y) 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ∧
                (∫ y, ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val) - V y) 0
                  ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ≤ C.toReal ∧
                (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) ≤ a * C.toReal) ∧
            (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val (PParabolic.euclideanBall L ×ˢ Ioi b) (v j) G ∧
              (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
                ∂volume.restrict (PParabolic.euclideanBall L ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal) ∧
              Integrable (fun y => ‖G y‖ ^ p.val.val) (volume.restrict (PParabolic.euclideanBall L ×ˢ Ioi b)) ∧
              (∫ y in PParabolic.euclideanBall L ×ˢ Ioi b, ‖G y‖ ^ p.val.val) ≤ a*C.toReal))) := by
  obtain ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv,hballs,hpos,
    C,hC,hsum,hmass,hG,hballEnergy⟩ :=
    continuous_obstacle_whole_space_potential_complete_energy hn p R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  have hcψ : HasCompactSupport ψ := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact ((PParabolic.Analysis.isBounded_euclideanBall (n := n) R).prod (Metric.isBounded_Icc t₁ t₂)).subset hψs
  have hballs' : ∀ T : ℝ, t₂ < T → ∀ L : ℝ,
      PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L →
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
      ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
          (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
        (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
            ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
        ∀ j z, z.2 ∈ Ioo b T → u j z =
          (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1 := by
    intro T ht L hL
    obtain ⟨hpE,paths,v,hs,hr,_hU,hu⟩ := hballs T ht L hL
    exact ⟨hpE,paths,v,hs,hr,hu⟩
  have horder := whole_penalty_order_and_bound hn p R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψc hcψ hψb hψs u huzero hballs'
  exact ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv,hballs,hpos,horder,
    C,hC,hsum,hmass,hG,hballEnergy⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.Evolution
open Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate Wiener.Evolution.Penalty
open scoped Topology ENNReal

theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_obstacle_whole_space_potential_complete_source {n : ℕ} (hn : 2 ≤ n)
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
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ V : PParabolic.Space n × ℝ → ℝ,
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧

      ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
      PParabolic.IsWeakSupersolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) V ∧
      (∀ z ∈ closure (PParabolic.euclideanBall L) ×ˢ Icc b H,
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall L), V (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall L), ∀ t ∈ Icc b H, V (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p.val (PParabolic.Analysis.isOpen_euclideanBall (n := n) L),
        MemLp w p.val.q (volume.restrict (Ioo b H)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b H),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall L)]
            fun x => V (x,t)) ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H ∩ {z | ψ z < V z}) V ∧
      PParabolic.IsWeakSolution p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H \ tsupport ψ) V ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) v →
        (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val (PParabolic.euclideanBall L) b H v G) →
        ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
          V z ≤ v z) ∧
      PParabolic.IsSuperparabolic p.val
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) (fun z => (V z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p.val
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ,
        ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H, (V z : EReal) ≤ v z) ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            ψ z = (V z : EReal) ∧
        PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
            (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
              (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H) ψ) z = (V z : EReal)) ∧
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z =
          (V z : EReal) ∧
        PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
        0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      ∀ L' : ℝ, L ≤ L' →
        ∃ Z : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn Z (closure (PParabolic.euclideanBall L') ×ˢ Icc b H) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ z = (Z z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H)
                (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                  (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H) ψ) z = (Z z : EReal)) ∧
          (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val
                (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (Z z : EReal) ∧
            PParabolic.balayage p.val L' b ψ z = (Z z : EReal) ∧
            0 ≤ Z z ∧ Z z ≤ a ∧ ψ z ≤ Z z) ∧
          ∀ t ∈ Icc b H,
            (PParabolic.euclideanBall L).indicator (fun x => V (x,t)) =
              (PParabolic.euclideanBall L').indicator (fun x => Z (x,t))) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H)
          (v : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ContinuousOn V (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Q → TendstoUniformlyOn v V atTop K) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z = (V z : EReal) ∧
            PParabolic.balayage p.val L b ψ z = (V z : EReal) ∧
            0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
          (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioc b T, U z = V z) ∧
          (∀ j z, z ∈ Q → PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 1 < PParabolic.spatialLength z.1 → v j z = 0) ∧
          ∀ j z, z ∉ tsupport ψ →
            ((j+1 : ℕ) : ℝ) * max (ψ z - max (v j z) 0) 0 = 0) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
          IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
          closure (PParabolic.spaceTimeCylinder D s t) ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T →
          ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞),
            C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
            ∀ L' : ℝ, L ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
              (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b H,
                PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
              eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ (T : ℝ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (s t : ℝ), s < t →
        IsCompact (closure (PParabolic.spaceTimeCylinder D s t)) →
        closure (PParabolic.spaceTimeCylinder D s t) ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
        ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (C : ℝ≥0∞) (L₀ : ℝ),
          C < ⊤ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t U G ∧
          eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C ∧
          ∀ L' : ℝ, L₀ ≤ L' → ∃ V' : PParabolic.Space n × ℝ → ℝ,
            (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioc b (max T t₂ + 1),
              PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ z = (V' z : EReal)) ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V' G ∧
            eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C) ∧
      (∀ T : ℝ,
        let H := max T t₂ + 1
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b H) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
            (PParabolic.Analysis.isBounded_euclideanBall L) hpE (by
              have hm : t₂ < max T t₂ + 1 := by linarith [le_max_right T t₂]
              exact hbt₁.trans (ht₁t₂.trans_lt hm)) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (P j)) ∧
          (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b H) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
              ((P j).interior t : PParabolic.Space n → ℝ)) ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
            K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioo b T →
            TendstoUniformlyOn
              (fun j z => (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1)
              U atTop K) ∧
      (∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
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
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ (univ : Set (PParabolic.Space n)) ×ˢ Ioi b →
        TendstoUniformlyOn u U atTop K) ∧
      (∀ T : ℝ, t₂ < T → ∀ L' : ℝ,
        PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L' →
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
        ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L' b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L')
            (PParabolic.Analysis.isBounded_euclideanBall L') hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
          (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L') ×ˢ Icc b S) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L')]
              ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
          (∀ z, z.2 ∈ Ioo b T → U z = (PParabolic.euclideanBall L').indicator
            (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψ (x,z.2)).toReal) z.1) ∧
          ∀ j z, z.2 ∈ Ioo b T → u j z =
            (PParabolic.euclideanBall L').indicator (fun x => v j (x,z.2)) z.1) ∧
      (∀ j y, 0 ≤ u j y) ∧
      (∀ j y, 0 ≤ u j y ∧ u j y ≤ u (j+1) y ∧ u (j+1) y ≤ a) ∧
      (∀ j y, u j y ≤ U y) ∧
      (∀ j T x (t : PParabolic.FunctionSpaces.Evolution.Time b T), PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ x t (u j (x,t.val)) =
        ((j+1 : ℕ) : ℝ) * max (ψ (x,t.val) - u j (x,t.val)) 0) ∧
      (∀ j y, y ∉ tsupport ψ → ((j+1 : ℕ) : ℝ) * max (ψ y - u j y) 0 = 0) ∧
      (∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y - u j y) 0) ⊆ tsupport ψ) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ (C + ENNReal.ofReal (a*C.toReal)) < ⊤ ∧
        (∀ j, (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)) ≤ C) ∧
        (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b) (u j) G ∧
          (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
            ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal) ∧
          (∫⁻ z, ENNReal.ofReal (((j+1 : ℕ) : ℝ) * max (ψ z - u j z) 0)) +
            (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
              ∂volume.restrict ((univ : Set (PParabolic.Space n)) ×ˢ Ioi b)) ≤ C + ENNReal.ofReal (a*C.toReal)) ∧
        ∀ T : ℝ, t₂ < T → ∀ L : ℝ,
          PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b T + 2 < L →
          ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val.val,
          ∃ (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n L b) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
            (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall L)
              (PParabolic.Analysis.isBounded_euclideanBall L) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS)) ∧
            (∀ j S (hS : b < S), ContinuousOn (v j) (closure (PParabolic.euclideanBall L) ×ˢ Icc b S) ∧
              ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
                ((paths j S hS).interior t : PParabolic.Space n → ℝ)) ∧
            (∀ j z, z.2 ∈ Ioo b T → u j z =
              (PParabolic.euclideanBall L).indicator (fun x => v j (x,z.2)) z.1) ∧
            (∀ j S (hS : b < S),
              ∃ z : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.DirichletSpace hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
              ∃ d : PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L),
              ∃ V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → ℝ, ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S → PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                  hpE (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j S hS) z d ∧
                PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p.val (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
                  (paths j S hS) z V G ∧
                (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S, 0 ≤ V y) ∧
                Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => ((j+1 : ℕ) : ℝ) *
                  max (ψ (y.1,y.2.val) - V y) 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ∧
                (∫ y, ((j+1 : ℕ) : ℝ) * max (ψ (y.1,y.2.val) - V y) 0
                  ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S) ≤ C.toReal ∧
                (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S) ≤ a * C.toReal) ∧
            (∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.val (PParabolic.euclideanBall L ×ˢ Ioi b) (v j) G ∧
              (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val.val)
                ∂volume.restrict (PParabolic.euclideanBall L ×ˢ Ioi b)) ≤ ENNReal.ofReal (a*C.toReal) ∧
              Integrable (fun y => ‖G y‖ ^ p.val.val) (volume.restrict (PParabolic.euclideanBall L ×ˢ Ioi b)) ∧
              (∫ y in PParabolic.euclideanBall L ×ˢ Ioi b, ‖G y‖ ^ p.val.val) ≤ a*C.toReal))) := by
  obtain ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv,hballs,hpos,horder,
    C,hC,hsum,hmass,hG,hballEnergy⟩ :=
    Wiener.Necessity.continuous_obstacle_whole_space_potential_complete_energy_order hn p R a b t₁ t₂ hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  have hle : ∀ j y, u j y ≤ U y := by
    intro j y
    by_cases hy : y.2 ≤ b
    · rw [huzero j y hy,hzero y hy]
    · have hyb : b < y.2 := lt_of_not_ge hy
      have ht : Tendsto (fun k => u k y) atTop (𝓝 (U y)) :=
        (hconv {y} isCompact_singleton (singleton_subset_iff.mpr ⟨mem_univ _,hyb⟩)).tendsto_at (mem_singleton y)
      apply ge_of_tendsto ht
      filter_upwards [eventually_ge_atTop j] with k hk
      exact (monotone_nat_of_le_succ (fun i => (horder i y).2.1)) hk
  have hreaction : ∀ j T x (t : PParabolic.FunctionSpaces.Evolution.Time b T), PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ x t (u j (x,t.val)) =
      ((j+1 : ℕ) : ℝ) * max (ψ (x,t.val) - u j (x,t.val)) 0 := by
    intro j T x t
    simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, max_eq_left (hpos j (x,t.val))]
  have hs : ∀ j y, y ∉ tsupport ψ → ((j+1 : ℕ) : ℝ) * max (ψ y - u j y) 0 = 0 := by
    intro j y hy
    have hψzero : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hmax : max (ψ y - u j y) 0 = 0 := by
      apply max_eq_right
      rw [hψzero]
      linarith [hpos j y]
    rw [hmax,mul_zero]
  have hts : ∀ j, tsupport (fun y => ((j+1 : ℕ) : ℝ) * max (ψ y - u j y) 0) ⊆ tsupport ψ := by
    intro j
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro y hy
    by_contra hnot
    exact hy (hs j y hnot)
  exact ⟨U,hzero,hpin,hE9,hpen,hlocal,henergy,hconvH,u,huzero,hpaths,hconv,hballs,hpos,horder,hle,hreaction,hs,hts,
    C,hC,hsum,hmass,hG,hballEnergy⟩

end Wiener.Necessity
