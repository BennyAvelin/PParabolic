/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.RotheMintySourceActual
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

namespace Wiener.Resolutivity.Obstacle

open MeasureTheory

noncomputable section

/-- Integrating the common-time source operator gives its literal product
pairing for the same two time-dependent graph paths. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7RotheMintySourceActual_productPairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (B : d.X → d.XStar)
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C7RotheMintySourceActual d epsilon he B) (v w : d.X)
    (R : PParabolic.Space n × ℝ → ℝ) (hprod : Integrable R (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      R (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon (v.1 t) (w.1 t) t x) :
    (∫ t, (B v).1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, R y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hp := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7RotheMintySourceActual_aePairing d epsilon he B h v w
  calc
    (∫ t, (B v).1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        ∫ t, ∫ x, R (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
      apply integral_congr_ae
      filter_upwards [hp, hsections] with t ht hs
      have hsymm : (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon
          (v.1 t) (w.1 t) t x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D] (fun x => R (x,t)) := by
        filter_upwards [hs] with x hx
        exact hx.symm
      exact ht.2.trans (integral_congr_ae hsymm)
    _ = ∫ y, R y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
      change Integrable R ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)) at hprod
      exact (integral_prod_symm _ hprod).symm

end
end Wiener.Resolutivity.Obstacle
