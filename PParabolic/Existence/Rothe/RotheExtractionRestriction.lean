/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheExtractionMaps
public import PParabolic.Existence.Rothe.TimeSpaces
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Transfer source-time weak derivative identities to the time subtype. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionRestrictionGraphAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionRestrictionGraphSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionRestrictionDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.extractionRestrictionDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- Integrals over the subtype interval and the source-time measure agree. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_integral_to_subtype {T : ℝ} (g : ℝ → ℝ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, g t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      ∫ t : ℝ, g t ∂PParabolic.FunctionSpaces.timeMeasure T := by
  exact (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving T).integral_comp
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo) g

/-- A weak derivative identity on source time also holds on the time subtype. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_derivative_to_subtype {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (u : d.X) (f : d.XStar)
    (us : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (fs : Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T))
    (hu : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => u.1 t.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      fun t => us.1 t)
    (hf : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => f.1 t.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      fun t => fs t)
    (hder : PParabolic.Existence.Internal.Existence.Rothe.evolutionDerivativeIdentity d u f) :
    ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fs t v * φ t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (us.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  intro v φ hφ hcompact hsupp
  have hsource :
      (∫ t : ℝ, f.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t : ℝ, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := hder v φ hφ hcompact hsupp
  have hleftAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => fs t v * φ t.1) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => f.1 t.1 v * φ t.1 := by
    filter_upwards [hf] with t ht
    have hv := congrArg (fun g : StrongDual ℝ d.V => g v) ht
    exact congrArg (fun x : ℝ => x * φ t.1) hv.symm
  have hleft :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fs t v * φ t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        ∫ t : ℝ, f.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, f.1 t.1 v * φ t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T :=
        integral_congr_ae hleftAE
      _ = _ := PParabolic.Existence.Internal.Existence.Rothe.rothe_source_integral_to_subtype (fun t => f.1 t v * φ t)
  have hrightAE :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (us t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] fun t => inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.1))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t.1 := by
    filter_upwards [hu] with t ht
    have hJ : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (us t) =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.1) :=
      congrArg (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ht.symm
    exact congrArg (fun x : ℝ => x * deriv φ t.1)
      (congrArg (fun z => inner ℝ z
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)) hJ)
  have hright :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (us t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        ∫ t : ℝ, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t.1))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
            deriv φ t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T := integral_congr_ae hrightAE
      _ = _ := PParabolic.Existence.Internal.Existence.Rothe.rothe_source_integral_to_subtype (fun t => inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t)
  calc
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, fs t v * φ t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
        ∫ t : ℝ, f.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T := hleft
    _ = -(∫ t : ℝ, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) := hsource
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (us t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) *
          deriv φ t.1 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := congrArg (fun x : ℝ => -x) hright.symm

end Wiener.Existence.Rothe
end
