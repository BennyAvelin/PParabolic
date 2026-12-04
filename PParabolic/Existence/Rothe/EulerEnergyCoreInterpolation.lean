/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerEnergyPathEstimates
public import PParabolic.Existence.Rothe.EulerDualBudgetAverages
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Affine-path and interpolation energy estimates for an abstract Euler evolution. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyCoreInterpolationGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerEnergyCoreInterpolationGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The source mixed-graph inclusion does not increase the norm. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerInclusionNorm_le {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤ ‖v‖ := by
  change ‖v.val.snd‖ ≤ ‖v‖
  rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- The p-power of the affine graph interpolant is controlled by its right
knots when the initial knot vanishes. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceHatHIntegralBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hu0 : u 0 = 0) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let F : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T → ℝ := fun t =>
    ‖j (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u t)‖ ^ p.val
  have hcont : Continuous F := by
    dsimp [F]
    exact (j.continuous.comp
      (PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineProfile d.T_pos hN u)).norm.rpow_const
        (fun _ => Or.inr p.pos.le)
  have hI := PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed F hcont
  have hHat : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    apply hI.congr
    exact Filter.Eventually.of_forall fun t => by
      change ‖j (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ^ p.val = _
      exact congrArg (fun x : d.H => ‖x‖ ^ p.val)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine d N hN u t).symm
  have hG := PParabolic.FunctionSpaces.Internal.Evolution.integrable_rpow_affineProfile p d.T_pos hN u
  have hcomp :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
    apply integral_mono_ae hHat hG
    filter_upwards [] with t
    calc
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val‖ ^ p.val =
          ‖j (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ^ p.val :=
        congrArg (fun x : d.H => ‖x‖ ^ p.val)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine d N hN u t)
      _ ≤ _ := Real.rpow_le_rpow (norm_nonneg _)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerInclusionNorm_le d _) p.pos.le
  exact hcomp.trans
    (PParabolic.Existence.Internal.Existence.Rothe.eulerGraphAffineBoundByRightKnots d N hN u hu0)

set_option maxHeartbeats 3000000 in
/-- Uniform affine and piecewise-affine source energy estimates, with the
coercivity and growth constants of the record made explicit. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceAffineEnergy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ cp Cp K B C : ℝ, cp = d.c ∧ Cp = d.C ∧ 0 < cp ∧ 0 < Cp ∧
      0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        ∃ u : Fin (N + 1) → d.V, u 0 = 0 ∧
        (∀ k : Fin N,
          PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) k) ∧
        (∀ j : Fin (N + 1),
          PParabolic.Existence.Internal.Existence.Rothe.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
        (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
        (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) ∧
        (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          C * ((d.T * (B + K)) / (cp / 2) +
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) := by
  obtain ⟨K, B, C, hK, hB, hC, hfamily⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceGraphEnergy d
  refine ⟨d.c, d.C, K, B, C, rfl, rfl, d.c_pos, d.C_pos,
    hK, hB, hC, ?_⟩
  intro epsilon he N hN
  obtain ⟨s, hgraph⟩ := hfamily epsilon he N hN
  refine ⟨s.u, s.initial, s.step, s.knotBudget, s.jumpBudget,
    s.gradientBudget, hgraph, ?_, ?_⟩
  · exact (PParabolic.Existence.Internal.Existence.Rothe.eulerGraphAffineBoundByRightKnots d N hN s.u s.initial).trans hgraph
  · exact (PParabolic.Existence.Internal.Existence.Rothe.eulerSourceHatHIntegralBound d N hN s.u s.initial).trans hgraph

/-- The interpolation error between the affine and right-continuous paths has
an exact squared-integral formula. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceInterpolationIdentity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ^ 2
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3 * ∑ k : Fin N,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖ ^ 2 := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hi := PParabolic.Existence.Internal.Evolution.affine_step_squared_integral 0 d.T d.T_pos N hN
    (fun k => j (u k))
  have heq :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val -
          j (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ^ 2
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN (fun k => j (u k))
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
            (fun k => j (u k.succ)) t‖ ^ 2
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    apply integral_congr_ae
    filter_upwards [] with t
    have ha := PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine d N hN u t
    have hb := PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBar_eq_step d N hN u t
    have hc := PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile j d.T_pos hN u
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hs : j (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val) =
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
          (fun k => j (u k.succ)) t := by
      rw [hb]
      rfl
    exact congrArg₂ (fun a b : d.H => ‖a - b‖ ^ 2) (ha.trans hc) hs
  rw [heq]
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Existence.Rothe.eulerTau] using hi

/-- The p-power integral of the right-continuous Euler path equals its
right-knot sum. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarGraphIntegral {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val := by
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
          (fun k => u k.succ) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t =>
        congrArg (fun v : d.V => ‖v‖ ^ p.val)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBar_eq_step d N hN u t)
    _ = _ := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero,
        ← Finset.mul_sum, PParabolic.Existence.Internal.Existence.Rothe.eulerTau]

/-- The squared interpolation error is bounded by the time step times the
Euler jump budget. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceInterpolationBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (B : ℝ)
    (hB : (∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k) ≤ B) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)‖ ^ 2
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3 * (2 * B) := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerSourceInterpolationIdentity d N hN u]
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg (div_pos d.T_pos (by exact_mod_cast hN)).le (by norm_num))
  have heq :
      (∑ k : Fin N,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc)‖ ^ 2) =
      2 * ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf d N u k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [PParabolic.Existence.Internal.Existence.Rothe.eulerJumpHalf]
    ring_nf
    rfl
  rw [heq]
  linarith

/-- The right-continuous source Euler path belongs to the expected time
`Lᵖ` space. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarGraphMemLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) :=
    Filter.Eventually.of_forall (PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBar_eq_step d N hN u)
  exact (memLp_congr_ae he).mpr
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile d.T_pos hN
      (fun k => u k.succ) p.q)

end Wiener.Existence.Rothe
end
