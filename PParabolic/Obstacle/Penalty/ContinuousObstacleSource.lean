/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.ContinuousObstacle
public import PParabolic.Obstacle.Penalty.SourceStep
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Evolution

private theorem continuous_obstacle_operator_and_evolution
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hboundary : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ) (hbt : b < T)
    (N a : ℝ) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hcontinuous : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ψ y.1 y.2))
    (hψ : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ ψ y.1 y.2 ∧ ψ y.1 y.2 ≤ a) :
    let hpH : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hd1 : (0 : ℝ) < (n : ℝ)+1 := by positivity
      have hd2 : (0 : ℝ) < (n : ℝ)+2 := by positivity
      have hcmp : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) :=
        (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
      exact hcmp.trans hp
    
    DenseRange (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hpH) ∧
    IsCompactOperator (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hpH) ∧
    (∀ u v w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Continuous (fun t : ℝ => PParabolic.FunctionSpaces.DirichletSpace.fluxDual (u + t • v) w)) ∧
    (∀ u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      0 ≤ (PParabolic.FunctionSpaces.DirichletSpace.fluxDual u - PParabolic.FunctionSpaces.DirichletSpace.fluxDual v) (u-v)) ∧
    (∀ u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      PParabolic.FunctionSpaces.DirichletSpace.fluxDual u u = ‖u‖ ^ p.val) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D),
      ‖PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb) f‖ ≤ C * ‖f‖) ∧
    (∀ f : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D),
      MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →
      MemLp (fun t => PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual
        (hn := hn) (p := p) (ho := ho) (hb := hb) (f t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T (N*a)
      (fun x t s => N * max (ψ x t - max s 0) 0) ∧
    (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ∀ s : ℝ,
      0 ≤ N * max (ψ y.1 y.2 - max s 0) 0 ∧
      N * max (ψ y.1 y.2 - max s 0) 0 ≤ N*a ∧
      (N * max (ψ y.1 y.2 - max s 0) 0)*s ≤ N*a^2) ∧
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hpH hbt 0
        (fun x t s => N * max (ψ x t - max s 0) 0) u ∧
      (∀ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hpH hbt 0
          (fun x t s => N * max (ψ x t - max s 0) 0) v → v = u) := by
  dsimp only
  have hpH : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hd1 : (0 : ℝ) < (n : ℝ)+1 := by positivity
    have hd2 : (0 : ℝ) < (n : ℝ)+2 := by positivity
    exact ((div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)).trans hp
  obtain ⟨hd, hk, hh, hm, hc, hf⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_energy_frame hn p D ho hb hpH
  refine ⟨hd, hk, hh, hm, hc, hf, ?_, ?_⟩
  · intro f hf
    exact (PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual
      (hn := hn) (p := p) (ho := ho) (hb := hb)).comp_memLp' hf
  · exact PParabolic.Obstacle.Internal.Evolution.continuous_obstacle_clipped_evolution n hn p hp D ho hb hboundary b T hbt
      N a hN ha ψ hcontinuous hψ

/-- The bounded original clipped forcing, on every finite horizon, in the actual V dual. -/
private theorem continuous_obstacle_penalty_dual_forcing
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T N a : ℝ) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hψm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ψ y.1 y.2)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hψ : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ ψ y.1 y.2 ∧ ψ y.1 y.2 ≤ a)
    (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hz : AEStronglyMeasurable z (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    ∃ F : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x => (N * max (ψ x t - max (z (x,t)) 0) 0) * v.scalarLp x)
          (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        F t v = ∫ x, (N * max (ψ x t - max (z (x,t)) 0) 0) * v.scalarLp x
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    unfold PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
    infer_instance
  let r : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => N * max (ψ y.1 y.2 - max (z y) 0) 0
  have hrm : AEStronglyMeasurable r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (aemeasurable_const.mul
      ((hψm.aemeasurable.sub (hz.aemeasurable.max aemeasurable_const)).max aemeasurable_const)).aestronglyMeasurable
  have hrb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖r y‖ ≤ N*a := by
    filter_upwards [hψ] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hN (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (le_max_right (z y) 0)).trans hy.2) ha) hN
  have hr : MemLp r p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := MemLp.of_bound hrm (N*a) hrb
  let R := hr.toLp r
  obtain ⟨AF, AR, _hAF, _hAR, hphys⟩ :=
    PParabolic.Equation.Internal.Evolution.exists_spaceTimeDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := T)
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, R (x,t) = r (x,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hr.coeFn_toLp)
  refine ⟨AR R, ?_⟩
  filter_upwards [(hphys (0 : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) R).2, hsec]
    with t ht hs
  intro v
  have heq : (fun x => R (x,t) * v.scalarLp x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => r (x,t) * v.scalarLp x) := by
    filter_upwards [hs] with x hx
    rw [hx]
  exact ⟨((ht v).2.1).congr heq, (ht v).2.2.2.1.trans (integral_congr_ae heq)⟩

end Wiener.Evolution
