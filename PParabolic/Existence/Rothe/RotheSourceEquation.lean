/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesQ
public import PParabolic.Existence.Rothe.RotheSourceTimeTransport
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Source restriction identities for the generic evolution problem. -/

@[expose] public section
noncomputable section
open MeasureTheory
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle
open scoped ENNReal

namespace Wiener.Existence.Rothe

/-- The generic forcing class is the restriction of its source-time dual representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_q_restriction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    (@PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) p.dual.q ⟨p.dual.q_one_lt.le⟩ d.T)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection d)) =
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d := rfl

/-- Restriction detects equality of source-time classes from the corresponding
open-time equality of their representatives. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_balance_of_restrictions {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ)
    (a b c : Lp E q (PParabolic.FunctionSpaces.timeMeasure T))
    (f g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (ha : PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T a = f)
    (hb : PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T b = g)
    (hbalance : f + g = PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T c) : a + b = c := by
  apply PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeRestrictionLp_injective q T
  calc
    PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T (a + b) =
        PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T a + PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T b :=
      PParabolic.Existence.Internal.Existence.Rothe.rotheSourceTimeRestrictionLp_add q T a b
    _ = f + g := congrArg₂ (fun x y => x + y) ha hb
    _ = PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T c := hbalance

/-- Combine the identified source-time operator with the restriction balance. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_equation_after_identification {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : ℝ)
    (a b c : Lp E q (PParabolic.FunctionSpaces.timeMeasure T))
    (f g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (F : X → Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) (u : X)
    (ha : PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T a = f)
    (hb : PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T b = g)
    (hbalance : f + g = PParabolic.Existence.Internal.Existence.Rothe.sourceTimeRestrictionLp q T c)
    (hid : b = F u) : a + F u = c := by
  have hs := PParabolic.Existence.Internal.Existence.Rothe.rothe_source_balance_of_restrictions q T a b c f g ha hb hbalance
  exact (congrArg (fun z => a + z) hid.symm).trans hs

end Wiener.Existence.Rothe
end
