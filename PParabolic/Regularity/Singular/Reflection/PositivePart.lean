/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.BochnerIdeal
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! The literal positive-part projection on the original Dirichlet carrier.
It is defined by the existing total order-ideal truncation, with no default branch. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Replacement.Order

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The genuine source positive part, defined on the whole Dirichlet carrier. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  PParabolic.Existence.Internal.Replacement.Order.lowerTest (0 : PParabolic.Sobolev p ho) (-v)

private theorem positivePartClass_zero : PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (0 : PParabolic.Sobolev p ho) = 0 := by
  apply PParabolic.Existence.Internal.Replacement.Order.positivePartClass_eq_of_nonneg
  filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
  exact hx.symm ▸ le_rfl

private theorem dirichletPositivePart_toSobolev (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v) =
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap v) := by
  rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart,PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev,neg_neg,positivePartClass_zero,sub_zero]

private theorem dirichletPositivePart_value_ae (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ((PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (v.scalarLp x) 0) := by
  have h := congrArg (fun a : PParabolic.Sobolev p ho => a.val.fst) (dirichletPositivePart_toSobolev v)
  rw [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst] at h
  rw [h]
  exact PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae _

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.continuous_dirichletPositivePart :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart (hn := hn) (p := p) (ho := ho) (hb := hb)) := by
  have hmap : Continuous (fun v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb => ((0 : PParabolic.Sobolev p ho),-v)) :=
    continuous_const.prodMk continuous_id.neg
  let F : PParabolic.Sobolev p ho × PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun a => PParabolic.Existence.Internal.Replacement.Order.lowerTest a.1 a.2
  have hF : Continuous F := PParabolic.Existence.Internal.Replacement.Order.continuous_lowerTest
  have hcont := hF.comp hmap
  have heq : F ∘ (fun v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb => ((0 : PParabolic.Sobolev p ho),-v)) =
      PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart := rfl
  rw [heq] at hcont
  exact hcont

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.norm_dirichletPositivePart_le (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ‖PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v‖ ≤ ‖v‖ := by
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart,norm_neg,norm_zero,add_zero] using
    PParabolic.Existence.Internal.Replacement.Order.norm_lowerTest_le (0 : PParabolic.Sobolev p ho) (-v)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart_nonneg (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v).scalarLp x :=
  (Wiener.LocalEnergy.Singular.dirichletPositivePart_value_ae v).mono (fun _ hx => hx.symm ▸ le_max_right _ _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart_eq_of_nonneg (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v.scalarLp x) : PParabolic.Regularity.Internal.LocalEnergy.Singular.dirichletPositivePart v = v := by
  apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
  apply Lp.ext
  filter_upwards [Wiener.LocalEnergy.Singular.dirichletPositivePart_value_ae v,hv] with x hx hnonneg
  rw [hx,max_eq_left hnonneg]

end Wiener.LocalEnergy.Singular
