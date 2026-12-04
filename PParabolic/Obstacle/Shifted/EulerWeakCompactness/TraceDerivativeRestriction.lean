/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Obstacle.Shifted.RotheExtractionRestriction
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11TimeBridgeGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11TimeBridgeGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11TimeBridgeDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11TimeBridgeDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

/-- Weak convergence of the given time classes is preserved by restriction to
open-time subtypes. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_weak_restriction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ)
    (x : ℕ → Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) (x0 : Lp E q (PParabolic.FunctionSpaces.timeMeasure T))
    (hx : ∀ L : StrongDual ℝ (Lp E q (PParabolic.FunctionSpaces.timeMeasure T)),
      Tendsto (fun j => L (x j)) atTop (𝓝 (L x0))) :
    ∀ L : StrongDual ℝ (Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T (x j))) atTop
        (𝓝 (L (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T x0))) := by
  intro L
  let Lcomp : StrongDual ℝ (Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :=
    L.comp (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimeRestrictionLp q T)
  have h := hx Lcomp
  convert h using 1 <;> rfl

private theorem c11C10DerivativeToC3 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (du : d.XStar)
    (hderiv : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du := by
  intro v φ hφ hc hs
  have hGiven := hderiv v φ hφ hc hs
  have hInt : (∫ t, inner ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
      deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u] with t ht
    exact congrArg (fun z : d.H => inner ℝ z
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t) ht
  exact hGiven.trans (congrArg Neg.neg hInt)

/-- Transfer the actual source derivative and the identified representatives to
the open-time classes used by the evolution trace theorem. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_derivative_restriction {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (du : d.XStar)
    (us : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (fs : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hu : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => u.1 t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => us t))
    (hf : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => du.1 t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => fs t))
    (hderiv : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fs t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (us t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  have hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du := Wiener.Resolutivity.Obstacle.c11C10DerivativeToC3 d u du hderiv
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_derivative_to_subtype d u du us fs hu hf hC3

end Wiener.Resolutivity.Obstacle
end
