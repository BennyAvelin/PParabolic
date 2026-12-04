/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakFluxProfileBridge
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakLpRepresentative
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The fixed weak-limit flux class has the literal source profile. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Identify the weak-limit flux class with the actual averaged source flux. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_flux_class_eq {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hg : ∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t)
    (N : ℕ) (w : Fin (N + 2) → PParabolic.MixedGraph p hD)
    (bN : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hbN : (fun t => bN t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab N g w) :
    ∃ hbn : MemLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
      (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
      a b hab (N + 1) (Nat.zero_lt_succ N) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k => w k.succ) t))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
      hbn.toLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
        (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
        a b hab (N + 1) (Nat.zero_lt_succ N) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k => w k.succ) t))) = bN := by
  let _ : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  have he := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_source_flux_profile_eq hn p hD hDb hab F g hg N w
  have hh := hbN.trans (Filter.Eventually.of_forall (fun t => congrFun he t))
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_lp_rep (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD)) inferInstance
    (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.dual.q
    ⟨p.dual.q_one_lt.le⟩ bN _ hh
end Wiener.Resolutivity.Dirichlet
end
