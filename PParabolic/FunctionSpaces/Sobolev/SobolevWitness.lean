/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.FunctionSpaces.Sobolev.WeakGradient
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.W1pFunction
end Wiener.W1pFunction


/-! Sobolev witnesses and the literal compact-smooth definition of zero trace. -/

@[expose] public section

open scoped ENNReal Topology

namespace Wiener

/-- Lp membership on a spatial domain. -/
abbrev _root_.PParabolic.FunctionSpaces.Internal.MemLpOn {d : ℕ} (U : Set (PParabolic.Space d)) (p : ENNReal) (u : PParabolic.Space d → ℝ) : Prop :=
  MeasureTheory.MemLp u p (MeasureTheory.volume.restrict U)

/-- Coordinate Lp membership of a weak gradient. -/
def _root_.PParabolic.FunctionSpaces.Internal.GradMemLpOn {d : ℕ} (U : Set (PParabolic.Space d)) (p : ENNReal) (Du : PParabolic.Space d → PParabolic.Space d) : Prop :=
  ∀ i : Fin d, PParabolic.FunctionSpaces.Internal.MemLpOn U p (fun x => Du x i)

/-- A representative and a weak gradient, with their actual Lp bounds. -/
structure _root_.PParabolic.FunctionSpaces.W1pFunction {d : ℕ} (U : Set (PParabolic.Space d)) (p : ENNReal) where
  toFun : PParabolic.Space d → ℝ
  grad : PParabolic.Space d → PParabolic.Space d
  memLp : PParabolic.FunctionSpaces.Internal.MemLpOn U p toFun
  gradMemLp : PParabolic.FunctionSpaces.Internal.GradMemLpOn U p grad
  hasWeakGradient : PParabolic.FunctionSpaces.HasWeakGradientOn U toFun grad

instance _root_.PParabolic.FunctionSpaces.Internal.instSobolevWitness09366d2c {d : ℕ} {U : Set (PParabolic.Space d)} {p : ENNReal} :
    CoeFun (PParabolic.FunctionSpaces.W1pFunction U p) (fun _ => PParabolic.Space d → ℝ) where
  coe u := u.toFun

/-- A function admits a genuine W1p witness. -/
def _root_.PParabolic.FunctionSpaces.Internal.MemW1p {d : ℕ} (U : Set (PParabolic.Space d)) (p : ENNReal) (u : PParabolic.Space d → ℝ) : Prop :=
  ∃ v : PParabolic.FunctionSpaces.W1pFunction U p, v.toFun = u

/-- The exact supported smooth approximation data needed to upgrade a
`W1pFunction` witness to `W10pFunction`.

This is intentionally a separate zero-trace hypothesis: bounded open convexity
gives a natural smooth approximation mechanism for bare `W^{1,p}` functions,
but it does not imply compactly supported approximation inside `U` for every
Sobolev function. -/
structure _root_.PParabolic.FunctionSpaces.W1pFunction.SupportedSmoothApproximation {d : ℕ} {U : Set (PParabolic.Space d)}
    {p : ENNReal} (u : PParabolic.FunctionSpaces.W1pFunction U p) where
  approx : ℕ → PParabolic.Space d → ℝ
  approx_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (approx n)
  approx_hasCompactSupport : ∀ n, HasCompactSupport (approx n)
  approx_support_subset : ∀ n, tsupport (approx n) ⊆ U
  tendsto_approx :
    Filter.Tendsto
      (fun n => MeasureTheory.eLpNorm (fun x => approx n x - u.toFun x) p
        (MeasureTheory.volume.restrict U))
      Filter.atTop (nhds 0)
  tendsto_approx_grad :
    ∀ i : Fin d,
      Filter.Tendsto
        (fun n => MeasureTheory.eLpNorm
          (fun x => (fderiv ℝ (approx n) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - u.grad x i) p
          (MeasureTheory.volume.restrict U))
        Filter.atTop (nhds 0)

/-- Proposition-valued form of `SupportedSmoothApproximation`, useful when the
actual approximating sequence should remain hidden. -/
def _root_.PParabolic.FunctionSpaces.W1pFunction.Internal.HasSupportedSmoothApproximation {d : ℕ} {U : Set (PParabolic.Space d)}
    {p : ENNReal} (u : PParabolic.FunctionSpaces.W1pFunction U p) : Prop :=
  Nonempty u.SupportedSmoothApproximation

/-- A W1p witness with compactly supported smooth approximation inside the domain. -/
structure _root_.PParabolic.FunctionSpaces.W10pFunction {d : ℕ} (U : Set (PParabolic.Space d)) (p : ENNReal) extends PParabolic.FunctionSpaces.W1pFunction U p where
  approx : ℕ → PParabolic.Space d → ℝ
  approx_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (approx n)
  approx_hasCompactSupport : ∀ n, HasCompactSupport (approx n)
  approx_support_subset : ∀ n, tsupport (approx n) ⊆ U
  tendsto_approx :
    Filter.Tendsto
      (fun n => MeasureTheory.eLpNorm (fun x => approx n x - toW1pFunction.toFun x) p
        (MeasureTheory.volume.restrict U))
      Filter.atTop (nhds 0)
  tendsto_approx_grad :
    ∀ i : Fin d,
      Filter.Tendsto
        (fun n => MeasureTheory.eLpNorm
          (fun x => (fderiv ℝ (approx n) x) (PParabolic.FunctionSpaces.Internal.basisVec i) - toW1pFunction.grad x i) p
          (MeasureTheory.volume.restrict U))
        Filter.atTop (nhds 0)

instance _root_.PParabolic.FunctionSpaces.Internal.instSobolevWitness66734998 {d : ℕ} {U : Set (PParabolic.Space d)} {p : ENNReal} :
    CoeFun (PParabolic.FunctionSpaces.W10pFunction U p) (fun _ => PParabolic.Space d → ℝ) where
  coe u := u.toW1pFunction.toFun

/-- A function admits a genuine zero-trace W1p witness. -/
def _root_.PParabolic.FunctionSpaces.Internal.MemW10p {d : ℕ} (U : Set (PParabolic.Space d)) (p : ENNReal) (u : PParabolic.Space d → ℝ) : Prop :=
  ∃ v : PParabolic.FunctionSpaces.W10pFunction U p, v.toW1pFunction.toFun = u

end Wiener
