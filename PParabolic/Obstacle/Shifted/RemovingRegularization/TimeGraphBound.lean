/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Resolutivity.Obstacle

local notation "C24Parameter" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24RN203gXNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24RN203gXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24RN203gXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology d

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24RN203gXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private noncomputable def c24GradientTimeMap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _ : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let g : d.V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  exact g.compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T)

private theorem c24LpNormSumBound {α E F H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup H]
    {μ : Measure α} (p : PParabolic.Exponent) (u : Lp E p.q μ) (g : Lp F p.q μ)
    (h : Lp H p.q μ) (A : ℝ) (hA : 0 ≤ A)
    (hpoint : ∀ᵐ t ∂μ, ‖u t‖ ≤ A * ‖g t‖ + ‖h t‖) :
    ‖u‖ ≤ A * ‖g‖ + ‖h‖ := by
  let gn : Lp ℝ p.q μ := (Lp.memLp g).norm.toLp (fun t => ‖g t‖)
  let hn : Lp ℝ p.q μ := (Lp.memLp h).norm.toLp (fun t => ‖h t‖)
  let w : Lp ℝ p.q μ := A • gn + hn
  have hw : ∀ᵐ t ∂μ, ‖u t‖ ≤ ‖w t‖ := by
    filter_upwards [hpoint, Lp.coeFn_add (A • gn) hn, Lp.coeFn_smul A gn,
      (Lp.memLp g).norm.coeFn_toLp, (Lp.memLp h).norm.coeFn_toLp] with t ht hwadd hwsm hg hh
    have hwval : w t = A * ‖g t‖ + ‖h t‖ := by
      change (A • gn + hn) t = _
      rw [hwadd, Pi.add_apply, hwsm, Pi.smul_apply, hg, hh]
      rfl
    have hnonneg : 0 ≤ A * ‖g t‖ + ‖h t‖ :=
      add_nonneg (mul_nonneg hA (norm_nonneg _)) (norm_nonneg _)
    calc
      ‖u t‖ ≤ A * ‖g t‖ + ‖h t‖ := ht
      _ = ‖w t‖ := by rw [hwval, Real.norm_of_nonneg hnonneg]
  have hgn : ‖gn‖ = ‖g‖ := by
    change ‖(Lp.memLp g).norm.toLp (fun t => ‖g t‖)‖ = ‖g‖
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  have hhn : ‖hn‖ = ‖h‖ := by
    change ‖(Lp.memLp h).norm.toLp (fun t => ‖h t‖)‖ = ‖h‖
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable h), ← Lp.norm_def]
  calc
    ‖u‖ ≤ ‖w‖ := Lp.norm_le_norm_of_ae_le hw
    _ ≤ ‖A • gn‖ + ‖hn‖ := norm_add_le _ _
    _ = A * ‖g‖ + ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg hA, hgn, hhn]

/-- The joint gradient sections give the exact product norm of the
source time gradient. -/
private theorem c24GradientTimeNorm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) :
    ‖c24GradientTimeMap d u‖ = ‖G‖ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _ : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let g : d.V →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  have hmap : ∀ᵐ t ∂ν, (c24GradientTimeMap d u) t = g (u.1 t) := by
    change ∀ᵐ t ∂ν, (g.compLpL p.q ν u) t = g (u.1 t)
    exact g.coeFn_compLpL u
  have hsec : ∀ᵐ t ∂ν,
      ((c24GradientTimeMap d u) t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
        fun x => G (x,t) := by
    filter_upwards [hmap, hG] with t ht hGt
    rw [ht]
    filter_upwards [hGt] with x hx
    exact hx.symm
  exact PParabolic.FunctionSpaces.Internal.norm_eq_of_lp_sections p G (c24GradientTimeMap d u) hsec

/-- Poincare controls the time graph norm by the product gradient and the
continuous-H representative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_time_graph_norm_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (A : ℝ) (hA : 0 ≤ A)
    (hpoint : ∀ v : d.V, ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖)
    (u : d.X) (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) :
    ‖u‖ ≤ A * ‖G‖ + ‖(PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) u‖ := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  let _ : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  have hpointAe : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ‖u.1 t‖ ≤ A * ‖(Wiener.Resolutivity.Obstacle.c24GradientTimeMap d u) t‖ +
        ‖((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) u) t‖ := by
    have hgrad : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (Wiener.Resolutivity.Obstacle.c24GradientTimeMap d u) t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) := by
      change ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T) u) t = _
      exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d).coeFn_compLpL u
    have hval : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) u) t = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) := by
      change ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).compLpL
          p.q (PParabolic.FunctionSpaces.timeMeasure d.T) u) t = _
      exact (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).coeFn_compLpL u
    filter_upwards [hgrad, hval] with t hg hv
    calc
      ‖u.1 t‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t)‖ +
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t)‖ :=
            hpoint (u.1 t)
      _ = A * ‖(Wiener.Resolutivity.Obstacle.c24GradientTimeMap d u) t‖ + ‖((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) u) t‖ :=
        congrArg₂ (fun x y : ℝ => A * x + y)
          (congrArg norm hg.symm) (congrArg norm hv.symm)
  have hnorm := Wiener.Resolutivity.Obstacle.c24LpNormSumBound p u (Wiener.Resolutivity.Obstacle.c24GradientTimeMap d u)
    ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) u) A hA hpointAe
  have hGnorm := Wiener.Resolutivity.Obstacle.c24GradientTimeNorm d u G hG
  exact hnorm.trans_eq (congrArg (fun x : ℝ => A * x + ‖(PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) u‖) hGnorm)

end Wiener.Resolutivity.Obstacle
end
