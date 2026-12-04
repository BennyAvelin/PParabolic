/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.CompactObstacleGlobalEnergy
public import PParabolic.Capacity.Necessity.SmoothPenaltyContinuationMass
import PParabolic.Obstacle.Penalty.Sufficiency.UniformBounds
import PParabolic.Capacity.Necessity.SmoothPenaltyGlobalWeakReaction
import PParabolic.Obstacle.Penalty.Necessity.SmoothPenaltyHorizonIdentification
import PParabolic.Boundary.Necessity.CoherentReactionEnergyExhaustion
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCommonBounds
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Obstacle.Penalty.SpatialTranslation
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Necessity

private theorem compact_carrier_inner_radius {n : ℕ} (R b : ℝ) (hR : 0 < R)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S) (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ y ∈ S, y.1 ∈ PParabolic.euclideanBall r := by
  have hΩ : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨χ,_hχ,hcχ,hsχ,_hbχ,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hS hΩ hSΩ
  obtain ⟨M,hM⟩ := (hcχ.isCompact.image continuous_snd).bddAbove
  let T := max b M + 1
  have hsT : tsupport χ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
    intro y hy
    exact ⟨(hsχ hy).1,(hsχ hy).2,by
      have ht := hM (mem_image_of_mem Prod.snd hy)
      dsimp [T]; linarith [le_max_right b M]⟩
  obtain ⟨r,hr,hrR,hsr⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_inner_support_radius R b T hR χ hcχ hsT
  refine ⟨r,hr,hrR,?step1⟩
  intro y hy
  apply (hsr _).1
  apply subset_tsupport
  change χ y ≠ 0
  rw [hχone.self_of_nhdsSet y hy]
  norm_num

private theorem coherent_gradient_congr_on {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V)
    (f g : PParabolic.Space n × ℝ → ℝ) (hfg : EqOn f g V)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V f G) :
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V g G := by
  have hAE : f =ᵐ[volume.restrict V] g := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hfg hz
  refine ⟨hG.1, ?step2⟩
  intro D hD a c hac hc hsub
  have hC : PParabolic.spaceTimeCylinder D a c ⊆ V := by
    intro z hz
    exact hsub (subset_closure hz)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict V := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a c hac hc hsub)) (ae_mono hmeasure hAE) EventuallyEq.rfl)

/-- Full-future energy of the actual smooth-obstacle penalty family. -/
private theorem smooth_penalty_full_future_energy_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (R b c a r : ℝ)
    (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a) (hrR : r < R)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b)
      (u : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j, ContinuousOn (u j) Ω ∧ PParabolic.IsWeakSupersolutionWith p Ω (u j) (G j)) ∧
      (∀ j z, z ∈ Ω → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T), ContinuousOn (u j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
      (∀ j, Integrable (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) (volume.restrict Ω)) ∧
      (∀ j, Integrable (fun z => ‖G j z‖ ^ p.val) (volume.restrict Ω) ∧
        (∫ z in Ω, ‖G j z‖ ^ p.val) ≤
          a * (∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0)) := by
  have hsψR : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz
    exact ⟨(hsψ hz).1.trans hrR,(hsψ hz).2⟩
  obtain ⟨hpE,paths,u,G,hsol,hraw,hbounds,hrep,hreaction,_hsupport⟩ :=
    PParabolic.Capacity.Internal.Necessity.smooth_penalty_global_weak_reaction_source hn p hp R b c a hR hbc ha ψ hψ.continuous hcψ hsψR hψbounds
  refine ⟨hpE,paths,u,G,hsol,hraw,hbounds,hrep,hreaction,?globalEnergyBound⟩
  intro j
  apply PParabolic.Boundary.Internal.Necessity.coherent_energy_reaction_all_horizons p R b a ha (u j) (G j)
    (fun z => ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) (hraw j).2 (hreaction j)
    (ae_of_all _ fun _ => mul_nonneg (by positivity) (le_max_right _ _))
  intro T hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    have ht : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 :=
      (div_lt_iff₀ (by positivity : 0 < (n:ℝ) + 1)).2 (by nlinarith)
    exact ht.trans hp
  have hstep := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_source_penalty_step_four_uniform_bounds n hn p hpE R hR b c hbc
    a ha ψ hψ.continuous hcψ hsψR hψbounds
  obtain ⟨_C,_hC,_CP,_hCP,hdata⟩ := hstep.2
  obtain ⟨d,_Ug,_Gg,_hUg,_hGg,_hUgm,_hUgLp,_hGgm,_hGgLp,_hGgbound,
    _hUgBound,_hEnergy⟩ := hdata (j+1)
  let q := d T hT
  obtain ⟨_hpE',_hg,v,_hv,huniq⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon n hn p hpc
    R hR b c hbc a ha ψ hψ.continuous hcψ hsψR hψbounds (j+1) (by omega) T hT
  have hpath : q.u = paths j T hT :=
    (huniq q.u q.hsol).trans (huniq (paths j T hT) (hsol j T hT)).symm
  have hvalueSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => q.U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun x => u j (x,t.val)) := by
    filter_upwards [q.hrep.2.2,(hrep j T hT).2] with t ht hu
    filter_upwards [ht.1,hu] with x hx hy
    rw [hpath] at hx
    exact hx.trans hy.symm
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b T
  have hQΩ : Q ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hum : AEStronglyMeasurable (u j) (volume.restrict Q) :=
    (hraw j).2.1.1.mono_measure (Measure.restrict_mono hQΩ le_rfl)
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T = volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have huTime : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => u j (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hum
  have hvalues : q.U =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T]
      (fun y => u j (y.1,y.2.val)) := by
    have hle := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) q.U (fun y => u j (y.1,y.2.val)) q.hrep.1 huTime
      (hvalueSections.mono fun _ ht => ht.mono fun _ h => h.le)
    have hge := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun y => u j (y.1,y.2.val)) q.U huTime q.hrep.1
      (hvalueSections.mono fun _ ht => ht.mono fun _ h => h.symm.le)
    filter_upwards [hle,hge] with y hy hy'
    exact le_antisymm hy hy'
  have hreactionEq :
      (∫ y in Q, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0) =
        ∫ y, ((j+1:ℕ):ℝ) * max (ψ (y.1,y.2.val)-q.U y) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T := by
    calc
      _ = ∫ y, ((j+1:ℕ):ℝ) * max (ψ (y.1,y.2.val)-u j (y.1,y.2.val)) 0
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T := by
            rw [← hμ]
            exact (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure (PParabolic.euclideanBall R) b T
              (fun y => ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hvalues] with y hy
        rw [hy]
  have hgradBudget :
      (∫ t, ∫ x, ‖q.G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a * (∫ y in Q, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0) := by
    have hend : 0 ≤ ‖q.u (PParabolic.FunctionSpaces.Evolution.terminalTime hT)‖ ^ 2 / 2 := by positivity
    rw [hreactionEq]
    exact (le_add_of_nonneg_left hend).trans q.henergy
  let zSob := fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (q.z t)
  have hzSob : MemLp zSob p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' q.hw.1
  obtain ⟨V,H,henergy,hsections⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) zSob hzSob
  have hsectionsG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => H (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => q.G (x,t) := by
    filter_upwards [hsections,q.hrep.2.2] with t hs hq
    exact hs.2.trans hq.2.symm
  have hsectionsV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u j (x,t.val) := by
    filter_upwards [hsections,q.hw.2.2.1,(hrep j T hT).2] with t hs hz hu
    have hzv : ((zSob t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior q.u t : PParabolic.Space n → ℝ) := by
      change ((q.z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] _
      exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hpE (q.z t)).symm.trans (by rw [hz])
    rw [hpath] at hzv
    exact hs.1.trans (hzv.trans hu.symm)
  have hVeq : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T] u j := by
    exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      henergy.value_memLp.aestronglyMeasurable (by
        change AEStronglyMeasurable (u j) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T)
        rw [hμ]; exact hum)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsectionsV)
  have henergyU := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := henergy) hVeq EventuallyEq.rfl)
  have hHcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (u j) H := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := henergyU)).open_carriers.2
  have hHint : Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict Q) := by
    rw [← hμ]
    simpa only [PParabolic.Exponent.q_toReal] using henergy.gradient_memLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hHtime : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => H (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
    exact henergy.gradient_memLp.aestronglyMeasurable
  have hGjoint : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => H (y.1,y.2.val)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T] q.G := by
    apply PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hHtime q.hrep.2.1
    exact hsectionsG
  have henergyEq : (∫ y in Q, ‖H y‖ ^ p.val) =
      ∫ t, ∫ x, ‖q.G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hi : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ‖q.G y‖ ^ p.val)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
      simpa only [PParabolic.Exponent.q_toReal] using q.hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    calc
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, ‖H (y.1,y.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T := by
        rw [← hμ]
        exact (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure (PParabolic.euclideanBall R) b T (fun y => ‖H y‖ ^ p.val)).symm
      _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, ‖q.G y‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T := by
        apply integral_congr_ae
        filter_upwards [hGjoint] with y hy
        rw [hy]
      _ = _ := by simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using integral_prod_symm _ hi
  exact ⟨H,hHcoh,hHint,henergyEq.le.trans hgradBudget⟩

theorem _root_.PParabolic.Boundary.Internal.Necessity.cylinder_compact_potential_energy_paragraph {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R s a b t₁ c : ℝ) (hR : 0 < R) (hs : 0 < s) (ha : 0 < a)
    (hbt : b < t₁) (htc : t₁ + s < c) :
    ∃ d : PParabolic.CapacityDatum n,
      d.radius = 2 * R ∧ d.bottom = b ∧ d.top = c ∧ d.height = a ∧
      d.compactSet = {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc t₁ (t₁+s) ∧
    let Ω := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp
    let M := (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d).toReal
    ∃ (S : Set (PParabolic.Space n × ℝ)) (ψ U : ℕ → PParabolic.Space n × ℝ → ℝ)
      (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω)
      (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω) (r T₀ : ℝ),
      0 < r ∧ r < d.radius ∧ d.bottom < T₀ ∧
      IsCompact S ∧ S ⊆ PParabolic.euclideanBall r ×ˢ Ioo d.bottom T₀ ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧
        ∃ V, IsOpen V ∧ d.compactSet ⊆ V ∧ ∀ z ∈ V, ψ j z = a) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) ∧
      (∀ j z, z ∈ Ω →
        PParabolic.balayage p d.radius d.bottom (ψ j) z = (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
        (ν j).support ⊆ {z : Ω | z.val ∈ S} ∧
        (ν j) univ < ⊤ ∧
        Integrable (fun z => ‖G j z‖ ^ p.val) (volume.restrict Ω) ∧
        (∫ z in Ω, ‖G j z‖ ^ p.val) ≤ a * ((ν j) univ).toReal ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z) = ∫ z : Ω, φ.val z.val ∂ν j) ∧
      (∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => U j z) atTop (𝓝 (P z))) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
          (𝓝 (∫ z : Ω, φ.val z.val ∂μ))) ∧
      Tendsto (fun j => (ν j) univ) atTop (𝓝 (μ univ)) ∧
      PParabolic.IsWeakSupersolutionWith p Ω P H ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
      μ univ = μ (Subtype.val ⁻¹' d.compactSet) ∧ μ univ < ⊤ ∧
      μ (Subtype.val ⁻¹' d.compactSet) = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d ∧
      (∀ z ∈ Ω, 0 ≤ P z ∧ P z ≤ a) ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ z in Ω, ‖H z‖ ^ p.val) ≤ a * M ∧
      (∫ t in Ioi b, ∫ x in PParabolic.euclideanBall (2*R), ‖H (x,t)‖ ^ p.val) =
        (∫ z in Ω, ‖H z‖ ^ p.val) ∧
      (∀ j, ∃ (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
        (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n d.radius d.bottom)
        (u : ℕ → PParabolic.Space n × ℝ → ℝ) (Z : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        (∀ k T (hT : d.bottom < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
          (PParabolic.Analysis.isBounded_euclideanBall d.radius) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) (ψ j)) (paths k T hT)) ∧
        (∀ k, ContinuousOn (u k) Ω ∧ PParabolic.IsWeakSupersolutionWith p Ω (u k) (Z k)) ∧
        (∀ k z, z ∈ Ω → 0 ≤ u k z ∧ u k z ≤ a) ∧
        (∀ k T (hT : d.bottom < T), ContinuousOn (u k) (closure (PParabolic.euclideanBall d.radius) ×ˢ Icc d.bottom T) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T, (fun x => u k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths k T hT) t : PParabolic.Space n → ℝ))) ∧
        (∀ k, Integrable (fun z => ((k+1:ℕ):ℝ) * max (ψ j z-u k z) 0) (volume.restrict Ω)) ∧
        (∀ k, Integrable (fun z => ‖Z k z‖ ^ p.val) (volume.restrict Ω) ∧
          (∫ z in Ω, ‖Z k z‖ ^ p.val) ≤
            a * (∫ z in Ω, ((k+1:ℕ):ℝ) * max (ψ j z-u k z) 0)) ∧
      (∀ T, T₀ < T →
        ∃ (hbt' : d.bottom < T) (hp' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
          (uF : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall d.radius) d.bottom T)
          (vF : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
          (zF : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.Time d.bottom T → PParabolic.FunctionSpaces.DirichletSpace hn p
            (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius))
          (JF : {N : ℕ // 1 ≤ N} → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T → PParabolic.HilbertVec n)
          (νPenalty : {N : ℕ // 1 ≤ N} → Measure (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)),
          PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p d.radius a r d.bottom T hbt' hp' (ψ j) uF vF ∧
          (∀ i, PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
            (PParabolic.Analysis.isBounded_euclideanBall d.radius) (uF i) (zF i)
            (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T => vF i (y.1,y.2.val)) (JF i) ∧
            (∫ t, ∫ x, ‖JF i (x,t)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T) ≤
              a * (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
                (i.val : ℝ) * max (ψ j y-vF i y) 0) ∧
            IsLocallyFiniteMeasure (νPenalty i) ∧ Measure.Regular (νPenalty i) ∧
            (νPenalty i).support ⊆ {z : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T |
              z.val ∈ tsupport (ψ j)} ∧
            ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T),
              (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
                (i.val : ℝ) * max (ψ j y-vF i y) 0 * φ.val y) =
                ∫ z : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, φ.val z.val ∂νPenalty i) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T),
            Tendsto (fun k => ∫ z : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
              φ.val z.val ∂νPenalty ⟨k+1,by omega⟩) atTop
                (𝓝 (∫ z : Ω, φ.val z.val ∂ν j))) ∧
          Tendsto (fun k => (νPenalty ⟨k+1,by omega⟩) univ) atTop
            (𝓝 ((ν j) univ)) ∧
          (∀ k, uF ⟨k+1,by omega⟩ = paths k T hbt' ∧
            EqOn (vF ⟨k+1,by omega⟩) (u k) (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)))) ∧
      (∀ j T, T₀ < T →
        ∃ (hbt' : d.bottom < T) (hp' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
          (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall d.radius) d.bottom T)
          (v : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
          (Z : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.Time d.bottom T → PParabolic.FunctionSpaces.DirichletSpace hn p
            (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius))
          (F : {N : ℕ // 1 ≤ N} → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T → PParabolic.HilbertVec n)
          (νPenalty : {N : ℕ // 1 ≤ N} → Measure (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)),
          PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p d.radius a r d.bottom T hbt' hp' (ψ j) u v ∧
          (∀ i, PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
            (PParabolic.Analysis.isBounded_euclideanBall d.radius) (u i) (Z i)
            (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T => v i (y.1,y.2.val)) (F i) ∧
            (∫ t, ∫ x, ‖F i (x,t)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T) ≤
              a * (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
                (i.val : ℝ) * max (ψ j y-v i y) 0) ∧
            IsLocallyFiniteMeasure (νPenalty i) ∧ Measure.Regular (νPenalty i) ∧
            (νPenalty i).support ⊆ {z : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T |
              z.val ∈ tsupport (ψ j)} ∧
            ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T),
              (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
                (i.val : ℝ) * max (ψ j y-v i y) 0 * φ.val y) =
                ∫ z : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, φ.val z.val ∂νPenalty i) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T),
            Tendsto (fun k => ∫ z : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
              φ.val z.val ∂νPenalty ⟨k+1,by omega⟩) atTop
                (𝓝 (∫ z : Ω, φ.val z.val ∂ν j))) ∧
          Tendsto (fun k => (νPenalty ⟨k+1,by omega⟩) univ) atTop
            (𝓝 ((ν j) univ))) := by
  classical
  have hKcompact : IsCompact ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc t₁ (t₁+s)) := by
    have hball : IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} := by
      rw [← PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R hR]
      exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).isCompact_closure
    exact hball.prod isCompact_Icc
  let d : PParabolic.CapacityDatum n :=
    { radius := 2*R
      bottom := b
      top := c
      height := a
      compactSet := {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc t₁ (t₁+s)
      radius_pos := by linarith
      bottom_lt_top := by linarith
      height_pos := ha
      isCompact := hKcompact
      subset := by
        intro z hz
        change z.1 ∈ PParabolic.euclideanBall (2*R) ∧ z.2 ∈ Ioo b c
        have hx : PParabolic.spatialLength z.1 ≤ R := hz.1
        have ht : z.2 ∈ Icc t₁ (t₁+s) := hz.2
        exact ⟨by change PParabolic.spatialLength z.1 < 2*R; linarith,
          hbt.trans_le ht.1,ht.2.trans_lt htc⟩ }
  have hdR : d.radius = 2*R := rfl
  have hdb : d.bottom = b := rfl
  have hda : d.height = a := rfl
  refine ⟨d,rfl,rfl,rfl,rfl,rfl,?step3⟩
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨S,ψ,U,G,ν,H,μ,hS,hSΩ,hψ,hψanti,hψnear,hU,hraw,hν,hlim,hWeak,hMass,
    hH,hμloc,hμreg,hμrep,hμsupp,hμcap,hμfinite,hHInt,hHE⟩ :=
      PParabolic.Boundary.Internal.Necessity.compact_obstacle_global_energy_source hn p hpStanding d
  obtain ⟨r,hr,hrR,hSr⟩ := Wiener.Necessity.compact_carrier_inner_radius d.radius d.bottom d.radius_pos S hS hSΩ
  obtain ⟨M,hM⟩ := (hS.image continuous_snd).bddAbove
  let T₀ : ℝ := max d.bottom M + 1
  have hbT₀ : d.bottom < T₀ := by dsimp [T₀]; linarith [le_max_left d.bottom M]
  have hSbox : S ⊆ PParabolic.euclideanBall r ×ˢ Ioo d.bottom T₀ := by
    intro z hz
    refine ⟨hSr z hz,(hSΩ hz).2,?step4⟩
    have hzM := hM (mem_image_of_mem Prod.snd hz)
    dsimp [T₀]
    linarith [le_max_right d.bottom M]
  have hμK : μ univ = μ (Subtype.val ⁻¹' d.compactSet) := by
    let : Measure.Regular μ := hμreg
    apply measure_congr
    filter_upwards [μ.support_mem_ae_of_regular] with z hz
    exact propext (iff_of_true trivial (hμsupp hz))
  have hμKcap : μ (Subtype.val ⁻¹' d.compactSet) = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d :=
    hμK.symm.trans hμcap
  have hPbounds : ∀ z ∈ Ω, 0 ≤ P z ∧ P z ≤ a := by
    intro z hz
    have hh := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hpStanding d).2.1 z hz
    simpa only [hda] using hh
  have hFubini :
      (∫ t in Ioi b, ∫ x in PParabolic.euclideanBall (2*R), ‖H (x,t)‖ ^ p.val) =
        (∫ z in Ω, ‖H z‖ ^ p.val) := by
    have hi : Integrable (fun z : PParabolic.Space n × ℝ => ‖H z‖ ^ p.val)
        ((volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioi d.bottom))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hHInt
    have hiEq := integral_prod_symm (fun z : PParabolic.Space n × ℝ => ‖H z‖ ^ p.val) hi
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hiEq
    simpa only [Ω,PParabolic.Capacity.continuation,PParabolic.Analysis.Comparison.continuationCylinder,hdR,hdb] using hiEq.symm
  have hνS (j : ℕ) : (ν j).support ⊆ {z : Ω | z.val ∈ S} := by
    intro z hz
    exact (hψ j).2.2.1 ((hν j).2.2.1 hz)
  have hνrep (j : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val) (volume.restrict Ω) ∧
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z) = ∫ z : Ω, φ.val z.val ∂ν j := by
    exact ⟨((PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := (hraw j)) hΩ)).1 φ,(hν j).2.2.2.2.1 φ⟩
  have hψa (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
      tsupport (ψ j) ⊆ S ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧
      ∃ V, IsOpen V ∧ d.compactSet ⊆ V ∧ ∀ z ∈ V, ψ j z = a := by
    refine ⟨(hψ j).1,(hψ j).2.1,(hψ j).2.2.1,?step5,?step6⟩
    · simpa only [hda] using (hψ j).2.2.2.1
    · refine ⟨interior {z | ψ j z = d.height},isOpen_interior,(hψ j).2.2.2.2,?step7⟩
      intro z hz
      have hz' : z ∈ {z | ψ j z = d.height} := interior_subset hz
      change ψ j z = d.height at hz'
      simpa only [hda] using hz'
  have hPen (j : ℕ) (T : ℝ) (hT : T₀ < T) :
      ∃ (hbt' : d.bottom < T) (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
        (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall d.radius) d.bottom T)
        (v : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
        (z : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.Time d.bottom T → PParabolic.FunctionSpaces.DirichletSpace hn p
          (PParabolic.Analysis.isOpen_euclideanBall d.radius) (PParabolic.Analysis.isBounded_euclideanBall d.radius))
        (J : {N : ℕ // 1 ≤ N} → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T → PParabolic.HilbertVec n)
        (νPenalty : {N : ℕ // 1 ≤ N} → Measure (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)),
        PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p d.radius a r d.bottom T hbt' hpE (ψ j) u v ∧
        (∀ i, PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall d.radius)
          (PParabolic.Analysis.isBounded_euclideanBall d.radius) (u i) (z i)
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T => v i (y.1,y.2.val)) (J i) ∧
          (∫ t, ∫ x, ‖J i (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T) ≤ a * (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
              (i.val : ℝ) * max (ψ j y - v i y) 0) ∧
          IsLocallyFiniteMeasure (νPenalty i) ∧ Measure.Regular (νPenalty i) ∧
          (νPenalty i).support ⊆ {z : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T | z.val ∈ tsupport (ψ j)} ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T),
            (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
              (i.val : ℝ) * max (ψ j y - v i y) 0 * φ.val y) =
              ∫ z : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, φ.val z.val ∂νPenalty i) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T),
          Tendsto (fun k => ∫ z : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
            φ.val z.val ∂νPenalty ⟨k+1,by omega⟩) atTop (𝓝 (∫ z : Ω, φ.val z.val ∂ν j))) ∧
        Tendsto (fun k => (νPenalty ⟨k+1,by omega⟩) univ) atTop (𝓝 ((ν j) univ)) := by
    have hbT : d.bottom < T := hbT₀.trans hT
    have hsψ : tsupport (ψ j) ⊆ PParabolic.euclideanBall r ×ˢ Ioo d.bottom T := by
      intro z hz
      have hzS := hSbox ((hψ j).2.2.1 hz)
      exact ⟨hzS.1,hzS.2.1,hzS.2.2.trans hT⟩
    obtain ⟨V,ρ,G',F',hV,hρloc,hρreg,hF',hρrep,_hρsupp,_hρfin,_hG',_hGint,_hGE,
      hpE,u,v,z,J,νPenalty,hOriginal,hjoint,_hvalues,hsource,hνPenalty,hEνPenalty,_hνPenaltymass,hνPenaltyweak,hνPenaltyMass⟩ :=
      PParabolic.Capacity.Internal.Necessity.smooth_penalty_continuation_mass_source hn p hpStanding d.radius a r d.bottom T
        d.radius_pos (by rw [← hda]; exact d.height_pos.le) hr hrR hbT (ψ j)
        (hψ j).1 (hψ j).2.1 hsψ (hψa j).2.2.2.1
    have hVU : EqOn V (U j) Ω := by
      intro y hy
      apply EReal.coe_injective
      exact ((hV y hy).2.2.2).symm.trans (hU j y hy)
    have hF'U : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (U j) F' :=
      Wiener.Necessity.coherent_gradient_congr_on p Ω hΩ V (U j) hVU F' hF'
    have hρrepU (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) F' φ.val) (volume.restrict Ω) ∧
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) F' φ.val y) = ∫ y : Ω, φ.val y.val ∂ρ := by
      have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V F' φ.val =ᵐ[volume.restrict Ω]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) F' φ.val := by
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hVU hy]
      exact ⟨(hρrep φ).1.congr he,(integral_congr_ae he).symm.trans (hρrep φ).2⟩
    obtain ⟨τ,_hτ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ (U j) (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := (hraw j)))
    have hρν : ρ = ν j :=
      (huniq ρ ⟨hρloc,hρreg,F',hF'U,hρrepU⟩).trans
        (huniq (ν j) ⟨(hν j).1,(hν j).2.1,G j,(hraw j).1.hasCoherentSpatialGradient,hνrep j⟩).symm
    refine ⟨hbT,hpE,u,v,z,J,νPenalty,hOriginal,?step8,?step9,?step10⟩
    · intro i
      exact ⟨hjoint i,hEνPenalty i,(hνPenalty i).1,(hνPenalty i).2.1,(hνPenalty i).2.2.1,hsource i⟩
    · intro φ
      rw [← hρν]
      exact hνPenaltyweak φ
    · rw [← hρν]
      exact hνPenaltyMass
  have hGlobal (j : ℕ) := Wiener.Necessity.smooth_penalty_full_future_energy_source hn p hp d.radius d.bottom T₀ a r
    d.radius_pos hbT₀ ha.le hrR (ψ j) (hψ j).1 (hψ j).2.1
    ((hψ j).2.2.1.trans hSbox) (hψa j).2.2.2.1
  refine ⟨S,ψ,U,G,ν,H,μ,r,T₀,hr,hrR,hbT₀,hS,hSbox,hψa,hψanti,hψnear,
    hU,hraw,?step11,hlim,hWeak,hMass,hH,hμloc,hμreg,hμrep,hμsupp,hμK,hμfinite,
    hμKcap,hPbounds,hHInt,?step12,hFubini,?stepNew,hPen⟩
  · intro j
    exact ⟨(hν j).1,(hν j).2.1,hνS j,(hν j).2.2.2.1,
      (hν j).2.2.2.2.2.1, by simpa only [hda] using (hν j).2.2.2.2.2.2, hνrep j⟩
  · simpa only [hda,← hμcap] using hHE
  · intro j
    obtain ⟨hpE,paths,u,Z,hsol,hrawG,hboundsG,hrepG,hreactionG,henergyG⟩ := hGlobal j
    refine ⟨hpE,paths,u,Z,hsol,hrawG,hboundsG,hrepG,hreactionG,henergyG,?stepJoin⟩
    intro T hT
    obtain ⟨hbT,hpE',uF,vF,zF,JF,νF,hOriginal,hfinite,hweak,hMass⟩ := hPen j T hT
    have hsame : hpE' = hpE := Subsingleton.elim _ _
    subst hpE'
    refine ⟨hbT,hpE,uF,vF,zF,JF,νF,hOriginal,hfinite,hweak,hMass,?stepEq⟩
    intro k
    have hsψ : tsupport (ψ j) ⊆ PParabolic.euclideanBall r ×ˢ Ioo d.bottom T := by
      intro y hy
      have h := hSbox ((hψ j).2.2.1 hy)
      exact ⟨h.1,h.2.1,h.2.2.trans hT⟩
    let i : {N : ℕ // 1 ≤ N} := ⟨k+1,by omega⟩
    have hpath := PParabolic.Obstacle.Internal.Necessity.smooth_obstacle_penalty_path_eq_clipped hn p hp d.radius a r d.bottom T
      d.radius_pos ha.le hrR hbT hpE (ψ j) (hψ j).1.continuous (hψ j).2.1 hsψ
      (hψa j).2.2.2.1 uF vF hOriginal i (paths k T hbT) (hsol k T hbT)
    have hvalue := PParabolic.Obstacle.Internal.Necessity.smooth_obstacle_penalty_representative_eq hn p hp d.radius a r d.bottom T
      d.radius_pos ha.le hrR hbT hpE (ψ j) (hψ j).1.continuous (hψ j).2.1 hsψ
      (hψa j).2.2.2.1 uF vF hOriginal i (paths k T hbT) (hsol k T hbT)
      (u k) (hrepG k T hbT).1 (hrepG k T hbT).2
    exact ⟨hpath,hvalue⟩

end Wiener.Necessity
