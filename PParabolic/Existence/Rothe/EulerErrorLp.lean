/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerEnergy
import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
import PParabolic.Existence.Rothe.Variational.AffineInterpolantBudget
import PParabolic.Analysis.LpSections
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Source-time integrability and the exact squared Euler interpolation error. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerErrorLpGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerErrorLpGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

private theorem eulerErrorLpTimeNormTransport {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (q : ℝ≥0∞) (f : ℝ → E)
    (hf : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    ∃ hg : MemLp f q (PParabolic.FunctionSpaces.timeMeasure T),
      ‖hg.toLp f‖ = ‖hf.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val)‖ := by
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    change Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = volume.restrict (Set.Ioo 0 T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hg : MemLp f q (PParabolic.FunctionSpaces.timeMeasure T) := by
    rw [← hmap, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    exact hf
  refine ⟨hg, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_toLp, ← hmap,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
  rfl

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.bar_eq_step {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V)
    (t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN (fun k => u k.succ) t := by
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN t
  have hcell : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.castSucc).val < t.val ∧
      t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime d.T_pos hN k.succ).val := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_val, Fin.val_castSucc, Fin.val_succ,
      zero_add, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep, sub_zero, PParabolic.Existence.Internal.Existence.Rothe.eulerTau, PParabolic.Existence.Internal.Existence.Rothe.eulerCell,
      Set.mem_Ioc] using hk
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell d.T_pos hN _ k t hcell]
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource_cell d N hN u k
    ⟨t.val, ⟨t.property.1, t.property.2.le⟩⟩ hk

/-- The actual affine-minus-step error has a source-time L2 representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerError_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t)) 2 (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have ha : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN (fun k => j (u k))
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
      filter_upwards [] with t
      exact (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPath_eq_graphAffine d N hN u t).trans
        (PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile j d.T_pos hN u _)
    exact (memLp_congr_ae he).mpr
      (PParabolic.Existence.Internal.Evolution.memLp_affineProfile d.T_pos hN
        (fun k => j (u k)) 2)
  have hb : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
      j (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
    have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
        j (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile d.T_pos hN
          (fun k => j (u k.succ)) := by
      filter_upwards [] with t
      rw [PParabolic.Existence.Internal.Existence.Rothe.bar_eq_step d N hN u t]
      rfl
    exact (memLp_congr_ae he).mpr
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile d.T_pos hN
        (fun k => j (u k.succ)) 2)
  let f : ℝ → d.H := fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
    j (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t)
  have hf : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f t.val) 2
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := ha.sub hb
  obtain ⟨h, _⟩ := Wiener.Existence.Rothe.eulerErrorLpTimeNormTransport d.T 2 f hf
  exact h

/-- The source L2 error norm is exactly the discrete interpolation error. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerError_norm_sq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    let f := fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t)
    ‖(PParabolic.Existence.Internal.Existence.Rothe.eulerError_memLp d N hN u).toLp f‖ ^ 2 =
      PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3 * ∑ k : Fin N,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ - u k.castSucc)‖ ^ 2 := by
  let f := fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t)
  let hf := PParabolic.Existence.Internal.Existence.Rothe.eulerError_memLp d N hN u
  have hn : ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht]
    exact real_inner_self_eq_norm_sq _
  change ‖hf.toLp f‖ ^ 2 = _
  rw [hn]
  change (∫ t in Set.Ioo (0 : ℝ) d.T, ‖f t‖ ^ 2) = _
  rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
  have hid := PParabolic.Existence.Internal.Existence.Rothe.eulerSourceInterpolationIdentity d N hN u
  simpa only [f, map_sub] using hid

end Wiener.Existence.Rothe
end
