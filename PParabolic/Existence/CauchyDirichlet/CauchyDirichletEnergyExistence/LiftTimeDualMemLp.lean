/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftTimeDual
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftTimeLpBound
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyNormBound
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Time Bochner membership of the actual lift derivative dual. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The lift derivative dual belongs to the conjugate time Bochner space. -/
private theorem dd12_lift_time_dual_bounded {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) : ∃ K : ℝ, ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDual p hD hDb F t‖ ≤ K := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD
  let _ : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD
  obtain ⟨M, _hM, hMbound⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lift_time_Lp_uniform hn p hD hDb F
  let S := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ScalarDensityToDualLinearMap p hD
  have hb := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_clm_uniform_norm_bound (PParabolic.FunctionSpaces.Evolution.Time a b) (Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (StrongDual ℝ (PParabolic.MixedGraph p hD)) inferInstance inferInstance
    (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD)
    S (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivativeLp p hD hDb F) M hMbound
  exact ⟨‖S‖ * M, hb⟩

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lift_time_dual_memLp {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDual p hD hDb F) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD
  let _ : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD
  obtain ⟨C, hbound⟩ := Wiener.Resolutivity.Dirichlet.dd12_lift_time_dual_bounded hn p hD hDb F
  let _ : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
    ⟨Or.inl (inferInstance : SecondCountableTopology (PParabolic.FunctionSpaces.Evolution.Time a b))⟩
  exact @MemLp.of_bound (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD)
    inferInstance (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDual p hD hDb F)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.continuous_dd12LiftTimeDual p hD hDb F).aestronglyMeasurable C
    (Filter.Eventually.of_forall hbound)
end Wiener.Resolutivity.Dirichlet
end
