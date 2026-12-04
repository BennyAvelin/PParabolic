/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerUniformFluxGrowth
public import PParabolic.Existence.Rothe.EulerJointFieldIntegrability
public import PParabolic.Existence.Rothe.EulerDualBudgetAverages
public import PParabolic.Existence.Rothe.EulerSourceNorms
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Product-space growth estimates for the actual abstract Euler family. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformFluxProductGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformFluxProductGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The product-space flux integral is controlled by the time integral of the
`p`-power of the actual Euler bar path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceFluxProduct {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ y, ‖PParabolic.RotheData.fullF d y
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
        ∂PParabolic.Existence.Rothe.productMeasure d) ≤
      J * ∫ t, (1 + ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t‖ ^ p.val)
        ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  obtain ⟨K, hK, hflux⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceFluxGrowth d
  let J := K ^ p.conjugate * (2 : ℝ) ^ p.conjugate
  have hJ : 0 ≤ J :=
    mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨J, hJ, ?_⟩
  intro N hN u
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1)
  have hF : MemLp F p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := by
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerSourceFluxProduct_memLp d N hN u
  have hFi : Integrable (fun y => ‖F y‖ ^ p.conjugate) (PParabolic.Existence.Rothe.productMeasure d) := by
    simpa only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] using
      hF.integrable_norm_rpow (PParabolic.Exponent.q_ne_zero p.dual) p.dual.q_lt_top.ne
  have houter : Integrable
      (fun t => ∫ x, ‖F (x,t)‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.spatialMeasure d.D)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    change Integrable _ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) at hFi
    refine hFi.integral_norm_prod_right.congr ?_
    filter_upwards [] with t
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hbar : Integrable
      (fun t => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t‖ ^ p.val)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    simpa only [PParabolic.Exponent.q_toReal] using
      (PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarTime_memLp d N hN u).integrable_norm_rpow
        (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hrhs : Integrable
      (fun t => J * (1 + ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t‖ ^ p.val))
      (PParabolic.FunctionSpaces.timeMeasure d.T) := ((integrable_const 1).add hbar).const_mul J
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      (∫ x, ‖F (x,t)‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
        J * (1 + ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t‖ ^ p.val) := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae d] with t ht
    let v := PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t
    have hb := hflux t ht v
    have hp := Real.rpow_le_rpow (norm_nonneg _) hb
      (le_of_lt (lt_trans zero_lt_one p.one_lt_conjugate))
    have hp' := hp.trans (PParabolic.Existence.Internal.Existence.Rothe.eulerGrowthConjugateBound p K ‖v‖ hK (norm_nonneg v))
    have hsection := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_ae d t ht v
    have heq : (∫ x, ‖F (x,t)‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.spatialMeasure d.D) =
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v‖ ^ p.conjugate := by
      have hn := PParabolic.Analysis.Internal.lp_norm_rpow_integral p.dual
        (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v)
      rw [PParabolic.Exponent.dual_val] at hn
      rw [hn]
      apply integral_congr_ae
      filter_upwards [hsection] with x hx
      change ‖F (x,t)‖ ^ p.conjugate =
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v x‖ ^ p.conjugate
      rw [hx]
    rw [heq]
    exact hp'
  have hm := integral_mono_ae houter hrhs hpoint
  rw [integral_const_mul] at hm
  change (∫ y, ‖F y‖ ^ p.conjugate
    ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))) ≤ _
  rw [integral_prod_symm _ hFi]
  exact hm

/-- The product-space flux integral is bounded by the physical Euler energy. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceFluxEnergyBound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
      (∫ y, ‖PParabolic.RotheData.fullF d y
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
        ∂PParabolic.Existence.Rothe.productMeasure d) ≤
      J * (d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val) := by
  obtain ⟨J, hJ, hflux⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceFluxProduct d
  refine ⟨J, hJ, ?_⟩
  intro N hN u
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hb : Integrable (fun t => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t‖ ^ p.val)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    simpa only [PParabolic.Exponent.q_toReal] using
      (PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarTime_memLp d N hN u).integrable_norm_rpow
        (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hconst : (∫ _t : ℝ, (1 : ℝ) ∂PParabolic.FunctionSpaces.timeMeasure d.T) = d.T := by
    simp [PParabolic.FunctionSpaces.timeMeasure, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal d.T_pos.le]
  have heq :
      (∫ t, (1 + ‖PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t‖ ^ p.val) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val := by
    rw [integral_add (integrable_const 1) hb, hconst, PParabolic.Existence.Internal.Existence.Rothe.eulerSourceBarEnergyIdentity]
  rw [← heq]
  exact hflux N hN u

end Wiener.Existence.Rothe
end
