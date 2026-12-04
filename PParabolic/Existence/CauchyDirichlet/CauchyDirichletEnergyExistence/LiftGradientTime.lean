/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftData
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The actual lift gradient is a time Bochner class. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- The spatial Lp gradient of the fixed source lift belongs to time Lp. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_liftGradientLp_time_memLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨g, hgc, hg, C, _hC, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_lift_gradient_profile p hD hDb F
  have hgeq (t : PParabolic.FunctionSpaces.Evolution.Time a b) : g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t := by
    apply Lp.ext
    exact (hg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).trans (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).coeFn_toLp.symm
  let _ : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a b)
      (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := ⟨Or.inl inferInstance⟩
  have hc : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :=
    hgc.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b)
  have hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    MemLp.of_bound hc.aestronglyMeasurable C (Filter.Eventually.of_forall fun t => hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  exact hm.ae_eq (Filter.Eventually.of_forall hgeq)
end Wiener.Resolutivity.Dirichlet
end
