/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellContinuity
import PParabolic.Existence.Rothe.EulerCellAverageContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Fixed-time growth and continuity bundles for the generic Euler operator. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 2000000

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellContinuityT43HolderConjugate (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellContinuityT43GraphNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellContinuityT43GraphNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellContinuityT43DualNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ d.V ℝ
    (inferInstance : NormedAddCommGroup d.V) inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellContinuityT43DualNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ d.V ℝ
    (inferInstance : SeminormedAddCommGroup d.V)
    inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

/-- Structural field growth gives a graph-space flux bound at every common good time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_growth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v‖ ≤ K * (1 + ‖v‖ ^ (p.val - 1)) := by
  obtain ⟨K, hK, hbound⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_uniform_growth d
  exact ⟨K, hK, fun v => hbound t ht v⟩

private theorem euler_clm_uniform_growth_T43 {V X Y Z : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Z) (P : Y →L[ℝ] Z) (r K H : ℝ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : V → X) (q : V → Y),
      (∀ v, ‖f v‖ ≤ K * (1 + ‖v‖ ^ r)) →
      (∀ v, ‖q v‖ ≤ H) →
      ∀ v, ‖F (f v) + P (q v)‖ ≤ M * (1 + ‖v‖ ^ r) := by
  refine ⟨‖F‖ * K + ‖P‖ * H, by positivity, ?_⟩
  intro f q hf hp v
  have hv : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have hh : H ≤ H * (1 + ‖v‖ ^ r) := by nlinarith [mul_nonneg hH hv]
  calc
    _ ≤ ‖F (f v)‖ + ‖P (q v)‖ := norm_add_le _ _
    _ ≤ ‖F‖ * (K * (1 + ‖v‖ ^ r)) +
        ‖P‖ * (H * (1 + ‖v‖ ^ r)) := by
      exact add_le_add
        ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf v) (norm_nonneg F)))
        ((P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hp v).trans hh) (norm_nonneg P)))
    _ = _ := by ring

/-- The fixed-time source Euler operator has polynomial graph-norm growth. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_growth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤
        K * (1 + ‖v‖ ^ (p.val - 1)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let PValue := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let P : Lp ℝ p.dual.q μ →L[ℝ] StrongDual ℝ d.V :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerDualPrecomposition PValue).comp
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q)
  let F : Lp (PParabolic.HilbertVec n) p.dual.q μ →L[ℝ] StrongDual ℝ d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMap d
  obtain ⟨K₀, hK₀, hflux⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_growth d t ht
  let coeff : PParabolic.Space n → ℝ := fun x => d.coefficient (x,t)
  have hcoeff : MemLp coeff ∞ μ := ht.2.1
  let H : ℝ := lpNorm coeff ∞ μ
  have hH : 0 ≤ H := lpNorm_nonneg
  have hcoeffBound : ∀ᵐ x ∂μ, ‖coeff x‖ ≤ H := by
    simpa only [H] using ae_le_lpNorm_exponent_top hcoeff
  have hpen := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_uniform_bound d epsilon he t ht
    H hH hcoeffBound
  let H' : ℝ := H * μ.real Set.univ ^ (1 / p.dual.val)
  have hH' : 0 ≤ H' := by
    dsimp [H']
    exact mul_nonneg hH (Real.rpow_nonneg (by positivity) _)
  obtain ⟨K, hK, hcombine⟩ := @Wiener.Existence.Rothe.euler_clm_uniform_growth_T43 d.V
    (Lp (PParabolic.HilbertVec n) p.dual.q μ) (Lp ℝ p.dual.q μ) (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
    F P (p.val - 1) K₀ H' hK₀ hH'
  refine ⟨K, hK, ?_⟩
  intro v
  have hflux' : ∀ v, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v‖ ≤
      K₀ * (1 + ‖v‖ ^ (p.val - 1)) := hflux
  have hpen' : ∀ v, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v‖ ≤ H' := hpen
  change ‖F (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v) +
      P (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v)‖ ≤ _
  exact hcombine _ _ hflux' hpen' v

/-- Every fixed-time graph ball has bounded image under the source Euler operator. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_bounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V, ‖v‖ ≤ R →
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤ M := by
  obtain ⟨K, hK, hbound⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_growth d epsilon he t ht
  refine ⟨K * (1 + R ^ (p.val - 1)), by positivity, ?_⟩
  intro v hv
  have hr : 0 ≤ p.val - 1 := sub_nonneg.mpr p.one_lt.le
  have hp := Real.rpow_le_rpow (norm_nonneg v) hv hr
  exact (hbound v).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) hK)

/-- Fixed-time and cell-average continuity and graph-ball boundedness. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_continuity_and_bounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    (∀ t : ℝ, ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
      Continuous (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht) ∧
      ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V,
        ‖v‖ ≤ R → ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤ M) ∧
    (∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
      Continuous (fun v : d.V =>
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k) ∧
      ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V,
        ‖v‖ ≤ R →
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k‖ ≤ M) := by
  constructor
  · intro t ht
    exact ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_continuous d epsilon he t ht,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_bounded d epsilon he t ht⟩
  · intro N hN k
    exact ⟨PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_continuous_actual d epsilon he N hN k,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_bounded d epsilon he N hN k⟩

end Wiener.Existence.Rothe
end
