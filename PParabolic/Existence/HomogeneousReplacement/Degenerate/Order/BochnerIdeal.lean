/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.MonotonicityPairings
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Order
end Wiener.Replacement.Order


/-! Continuous Dirichlet-valued lower truncation from the original full
Sobolev background and lateral difference. Bochner measurability is a conclusion. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
namespace Wiener.Replacement.Order

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

def _root_.PParabolic.Existence.Internal.Replacement.Order.lowerTest (u : PParabolic.Sobolev p ho) (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  PParabolic.FunctionSpaces.DirichletSpace.fromClass
    ⟨(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (-w) - PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u)).val,
      PParabolic.Existence.Internal.Replacement.Order.positivePart_sub_positivePart_mem_zeroTrace u
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (-w)) (-w).toClass.property⟩

theorem _root_.PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev (u : PParabolic.Sobolev p ho) (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (PParabolic.Existence.Internal.Replacement.Order.lowerTest u w) =
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (-w) - PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u) := rfl

theorem _root_.PParabolic.Existence.Internal.Replacement.Order.continuous_lowerTest :
    Continuous (fun a : PParabolic.Sobolev p ho × PParabolic.FunctionSpaces.DirichletSpace hn p ho hb => PParabolic.Existence.Internal.Replacement.Order.lowerTest a.1 a.2) := by
  have hF : Continuous (fun a : PParabolic.Sobolev p ho × PParabolic.FunctionSpaces.DirichletSpace hn p ho hb =>
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (-a.2) - PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass a.1)) :=
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass (p := p) (ho := ho)).comp
      ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.continuous.comp continuous_snd.neg).sub
        ((PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass (p := p) (ho := ho)).comp continuous_fst))
  have hC : Continuous (fun a : PParabolic.Sobolev p ho × PParabolic.FunctionSpaces.DirichletSpace hn p ho hb =>
      (PParabolic.Existence.Internal.Replacement.Order.lowerTest a.1 a.2).toClass) :=
    (continuous_subtype_val.comp hF).subtype_mk _
  exact PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv.symm.continuous.comp hC

theorem _root_.PParabolic.Existence.Internal.Replacement.Order.norm_lowerTest_le (u : PParabolic.Sobolev p ho) (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ‖PParabolic.Existence.Internal.Replacement.Order.lowerTest u w‖ ≤ ‖w‖ + ‖u‖ := by
  change ‖(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
    (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (-w) - PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u)).val.snd‖ ≤ _
  calc
    _ ≤ ‖(PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (-w) - PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u).val.snd‖ :=
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_norm_le _
    _ ≤ ‖(-w).gradientLp‖ + ‖(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass u).val.snd‖ := norm_sub_le _ _
    _ ≤ ‖w‖ + ‖u.val.snd‖ := by
      simpa only [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_neg, norm_neg, PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient] using
        add_le_add (le_refl ‖(-w).gradientLp‖) (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_norm_le u)
    _ ≤ ‖w‖ + ‖u‖ := add_le_add le_rfl (WithLp.norm_snd_le _ u.val)

/-- Bochner lower truncation is constructed for all raw profiles. The
background is truncated internally; on nonnegative backgrounds it is unchanged. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Order.memLp_lowerTest {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → PParabolic.Sobolev p ho} {w : α → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hu : MemLp u p.q μ) (hw : MemLp w p.q μ) :
    MemLp (fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (u t) (w t)) p.q μ := by
  apply (hw.norm.add hu.norm).of_le
    (PParabolic.Existence.Internal.Replacement.Order.continuous_lowerTest.comp_aestronglyMeasurable (hu.aestronglyMeasurable.prodMk hw.aestronglyMeasurable))
  filter_upwards with t
  simpa only [Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using
    PParabolic.Existence.Internal.Replacement.Order.norm_lowerTest_le (u t) (w t)

/-- On the exact source nonnegative background, this is the positive part of
the negative full candidate. Both full Sobolev gradients remain literal. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev_of_nonneg (u v : PParabolic.Sobolev p ho)
    (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hu : ∀ᵐ x ∂volume.restrict D, 0 ≤ u.val.fst x)
    (hvu : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap w = v - u) :
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (PParabolic.Existence.Internal.Replacement.Order.lowerTest u w) = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (-v) := by
  rw [PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev, PParabolic.Existence.Internal.Replacement.Order.positivePartClass_eq_of_nonneg u hu, map_neg, hvu]
  congr 1
  abel

end Wiener.Replacement.Order
