/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ContinuousObstacleGlobalGluing
public import PParabolic.Capacity.WholeSpace.WholeSpacePotentialUse
public import PParabolic.Equation.Weak.Basic.Restriction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal

/-- On any compactly contained cylinder, one actual gradient and one finite
energy norm work for the global potential and every larger stabilizing ball. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_obstacle_uniform_local_energy {n : ℕ} (hn : 2 ≤ n)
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
              eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ≤ C := by
  classical
  obtain ⟨U,hzero,hpin⟩ := PParabolic.Boundary.Internal.Necessity.continuous_obstacle_global_gluing hn p R a b t₁ t₂
    hR hbt₁ ht₁t₂ ψ hψc hψb hψs
  refine ⟨U,hzero,hpin,?_⟩
  intro T
  dsimp only
  let H := max T t₂ + 1
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R a b H + 3
  have ht₂H : t₂ < H := by dsimp [H]; linarith [le_max_right T t₂]
  have hTH : T < H := by dsimp [H]; linarith [le_max_left T t₂]
  obtain ⟨V,_hcont,hweak,_hbound,_hbottom,_hlat,_htrace,_hcontact,_hoff,_hmin,
    _hsuper,_hpoint,_hred,hcontred,hlarger⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_whole_space_continuous_stabilized_potential_use_site_source hn p R b t₁ t₂ H a
      hR hbt₁ ht₁t₂ ht₂H ψ hψc hψb hψs
  intro D hD s t hst hcompact hsub
  have hsubH : closure (PParabolic.spaceTimeCylinder D s t) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H := by
    intro z hz
    have hz' := hsub hz
    exact ⟨hz'.1,hz'.2.1,hz'.2.2.trans hTH⟩
  obtain ⟨G,hG,_hineq⟩ := hweak.2
  have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val D s t V G := hG.2 D hD s t hst hcompact hsubH
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t = volume.restrict (PParabolic.spaceTimeCylinder D s t) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hAE : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, z ∈ PParabolic.spaceTimeCylinder D s t := by
    rw [hμ]
    exact ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet
  have hVU : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t] U := by
    filter_upwards [hAE] with z hz
    have hzT := hsub (subset_closure hz)
    have hzH : z ∈ PParabolic.euclideanBall L ×ˢ Ioc b H := ⟨hzT.1,hzT.2.1,hzT.2.2.le.trans hTH.le⟩
    have he := (hpin T).2 z hzT.2.2.le
    change U z = if z.2 ≤ b then 0 else (PParabolic.euclideanBall L).indicator
      (fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ (x,z.2)).toReal) z.1 at he
    have hx : z.1 ∈ PParabolic.euclideanBall L := hzT.1
    rw [he]
    simp only [not_le.mpr hzT.2.1, if_false, Set.indicator_of_mem hx]
    change V z = (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b) ψ z).toReal
    rw [(hcontred z hzH).1]
    simp
  refine ⟨G,eLpNorm G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t),henergy.gradient_memLp.eLpNorm_lt_top,
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := henergy) hVU EventuallyEq.rfl),le_rfl,?_⟩
  intro L' hLL
  obtain ⟨V',_hc',_hr',hcr',hstable⟩ := hlarger L' hLL
  refine ⟨V', (fun z hz => (hcr' z hz).1), ?_, le_rfl⟩
  have hVV' : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t] V' := by
    filter_upwards [hAE] with z hz
    have hzT := hsub (subset_closure hz)
    have ht : z.2 ∈ Icc b H := ⟨hzT.2.1.le,hzT.2.2.le.trans hTH.le⟩
    have hx' : z.1 ∈ PParabolic.euclideanBall L' := lt_of_lt_of_le hzT.1 hLL
    have hx : z.1 ∈ PParabolic.euclideanBall L := hzT.1
    have he := congrFun (hstable z.2 ht) z.1
    change (PParabolic.euclideanBall L).indicator (fun x => V (x,z.2)) z.1 =
      (PParabolic.euclideanBall L').indicator (fun x => V' (x,z.2)) z.1 at he
    simpa [hx,hx'] using he
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := henergy) hVV' EventuallyEq.rfl)
end Wiener.Necessity
