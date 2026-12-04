/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
import PParabolic.Obstacle.Shifted.EulerProductFields
import PParabolic.Obstacle.Shifted.EulerTimeTransport
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
import PParabolic.Existence.Rothe.Variational.AffineInterpolantBudget
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceNormsGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceNormsGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d

private theorem eulerSourceBarXNormBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∫ t, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val ∂PParabolic.FunctionSpaces.timeMeasure d.T) ≤ B) :
    ∃ hf : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hf.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u)‖ ≤ B ^ (1 / p.val) := by
  let hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarTime_memLp d N hN u
  exact ⟨hf, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerTimeLpNormBound _ p _ hf B hB⟩

private theorem eulerSourceBar_eq_step {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) t := by
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN t
  have hcell : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc).val < t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ).val := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
      zero_add, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell, Set.mem_Ioc] using hk
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos hN _ k t hcell]
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k ⟨t.val, ⟨t.property.1, t.property.2.le⟩⟩ hk

private theorem eulerSourceBarGraphIntegral {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val := by
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t =>
        congrArg (fun v : d.V => ‖v‖ ^ p.val) (eulerSourceBar_eq_step d N hN u t)
    _ = _ := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, ← Finset.mul_sum, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau]


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarEnergyIdentity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    (∫ t, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val := by
  change (∫ t in Set.Ioo (0 : ℝ) d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val) = _
  rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
  exact Wiener.Resolutivity.Obstacle.eulerSourceBarGraphIntegral d N hN u


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarXNormFromBudget {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤ B) :
    ∃ hf : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hf.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u)‖ ≤ B ^ (1 / p.val) := by
  apply Wiener.Resolutivity.Obstacle.eulerSourceBarXNormBound d N hN u B
  rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarEnergyIdentity]
  exact hB

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceFluxEnergyBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      K * (d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) := by
  obtain ⟨K, hK, hflux⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceFluxProduct_uniform d
  refine ⟨K, hK, ?_⟩
  intro N hN u
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hb : Integrable (fun t => ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    simpa only [PParabolic.Exponent.q_toReal] using (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarTime_memLp d N hN u).integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hconst : (∫ _t : ℝ, (1 : ℝ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) = d.T := by
    simp [PParabolic.FunctionSpaces.timeMeasure, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal d.T_pos.le]
  have heq : (∫ t, (1 + ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t‖ ^ p.val) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val := by
    rw [integral_add (integrable_const 1) hb, hconst, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceBarEnergyIdentity]
  rw [← heq]
  exact hflux N hN u


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceHatXNormFromSubtype {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B) :
    ∃ f : ℝ → d.V, ∃ hf : MemLp f p.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        f t.val = PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
      ‖hf.toLp f‖ ≤ B ^ (1 / p.val) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerTimeSubtypeExtensionBound d.T p
    (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (PParabolic.Existence.Internal.Evolution.memLp_affineProfile d.T_pos hN u p.q) B hB

end Wiener.Resolutivity.Obstacle
end
