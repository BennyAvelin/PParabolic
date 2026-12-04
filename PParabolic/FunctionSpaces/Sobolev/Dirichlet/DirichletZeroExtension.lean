/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletL1
import Mathlib.MeasureTheory.Integral.Bochner.Set
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! The literal ambient L1 zero extension of the source Dirichlet value. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Integrability is produced from the actual scalar class, without a value cap. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.integrable_zeroExtension (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (D.indicator (v.scalarLp : PParabolic.Space n → ℝ)) volume :=
  (integrable_indicator_iff ho.measurableSet).2 v.integrable_scalarLp

/-- The ambient L1 class of the literal zero extension. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.toZeroExtensionL1 (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : Lp ℝ 1 (volume : Measure (PParabolic.Space n)) :=
  v.integrable_zeroExtension.toL1 _

theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toZeroExtensionL1_ae (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (v.toZeroExtensionL1 : PParabolic.Space n → ℝ) =ᵐ[volume]
      D.indicator (v.scalarLp : PParabolic.Space n → ℝ) :=
  v.integrable_zeroExtension.coeFn_toL1

/-- The complete ambient norm is the original domain L1 norm. -/
private theorem norm_toZeroExtensionL1 (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ‖v.toZeroExtensionL1‖ = ∫ x, |v.scalarLp x| ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [L1.norm_eq_integral_norm]
  calc
    (∫ x, ‖v.toZeroExtensionL1 x‖) = ∫ x, ‖D.indicator (v.scalarLp : PParabolic.Space n → ℝ) x‖ :=
      integral_congr_ae (v.toZeroExtensionL1_ae.fun_comp norm)
    _ = ∫ x, D.indicator (fun x => |v.scalarLp x|) x := by
      congr 1
      funext x
      by_cases hx : x ∈ D <;> simp [hx, Real.norm_eq_abs]
    _ = _ := integral_indicator ho.measurableSet

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toZeroExtensionL1_add (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (u + v).toZeroExtensionL1 = u.toZeroExtensionL1 + v.toZeroExtensionL1 := by
  apply Lp.ext
  have hi := (ae_eq_restrict_iff_indicator_ae_eq ho.measurableSet).1
    (Lp.coeFn_add u.scalarLp v.scalarLp)
  filter_upwards [(u + v).toZeroExtensionL1_ae, u.toZeroExtensionL1_ae,
    v.toZeroExtensionL1_ae, Lp.coeFn_add u.toZeroExtensionL1 v.toZeroExtensionL1, hi]
    with x huv hu hv hadd hi
  rw [huv, hadd, Pi.add_apply, hu, hv, PParabolic.FunctionSpaces.DirichletSpace.scalarLp_add, hi]
  exact congrFun (Set.indicator_add D _ _) x

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toZeroExtensionL1_smul (a : ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (a • u).toZeroExtensionL1 = a • u.toZeroExtensionL1 := by
  apply Lp.ext
  have hi := (ae_eq_restrict_iff_indicator_ae_eq ho.measurableSet).1
    (Lp.coeFn_smul a u.scalarLp)
  filter_upwards [(a • u).toZeroExtensionL1_ae, u.toZeroExtensionL1_ae,
    Lp.coeFn_smul a u.toZeroExtensionL1, hi] with x hau hu hsmul hi
  rw [hau, hsmul, Pi.smul_apply, hu, PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul, hi]
  by_cases hx : x ∈ D <;> simp [hx]

/-- The zero extension changes neither linear operations nor the value class. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1Linear : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ]
    Lp ℝ 1 (volume : Measure (PParabolic.Space n)) where
  toFun := PParabolic.FunctionSpaces.DirichletSpace.toZeroExtensionL1
  map_add' := PParabolic.FunctionSpaces.DirichletSpace.toZeroExtensionL1_add
  map_smul' := PParabolic.FunctionSpaces.DirichletSpace.toZeroExtensionL1_smul

/-- One source constant bounds all ambient zero extensions. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_norm_zeroExtensionL1_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      ‖v.toZeroExtensionL1‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC, hbound⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_integral_abs_scalarLp_le hn p ho hb
  exact ⟨C, hC, fun v => ((Wiener.DirichletSpace.norm_toZeroExtensionL1 (v := v))).trans_le (hbound v)⟩

/-- The actual bounded ambient L1 inclusion; the chosen bound affects only its proof. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
    Lp ℝ 1 (volume : Measure (PParabolic.Space n)) :=
  PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1Linear.mkContinuousOfExistsBound (by
    obtain ⟨C, _, hC⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_norm_zeroExtensionL1_le (hn := hn) (p := p) (ho := ho) (hb := hb)
    exact ⟨C, hC⟩)

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap_apply
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionL1ContinuousLinearMap v = v.toZeroExtensionL1 := rfl

/-- Ambient equality of the extensions determines the actual Dirichlet state. -/
private theorem toZeroExtensionL1_injective : Function.Injective
    (PParabolic.FunctionSpaces.DirichletSpace.toZeroExtensionL1 : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → Lp ℝ 1 (volume : Measure (PParabolic.Space n))) := by
  intro u v huv
  apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
  apply Lp.ext
  apply (ae_eq_restrict_iff_indicator_ae_eq ho.measurableSet).2
  exact u.toZeroExtensionL1_ae.symm.trans
    ((by rw [huv] : (u.toZeroExtensionL1 : PParabolic.Space n → ℝ) =ᵐ[volume]
      (v.toZeroExtensionL1 : PParabolic.Space n → ℝ)).trans v.toZeroExtensionL1_ae)

/-- The entire class vanishes outside the original domain. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toZeroExtensionL1_zero_off_domain (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ∀ᵐ x ∂volume, x ∉ D → v.toZeroExtensionL1 x = 0 := by
  filter_upwards [v.toZeroExtensionL1_ae] with x hx hxD
  rw [hx, Set.indicator_of_notMem hxD]


/-- The H value map has exactly the same ambient zero extension. -/
private theorem toZeroExtensionL1_ae_toValueLp
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (v.toZeroExtensionL1 : PParabolic.Space n → ℝ) =ᵐ[volume]
      D.indicator ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) : PParabolic.Space n → ℝ) :=
  v.toZeroExtensionL1_ae.trans
    ((ae_eq_restrict_iff_indicator_ae_eq ho.measurableSet).1 (v.toValueLp_ae hp).symm)

/-- A genuine zero-trace witness represents both the ambient extension and the gradient. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_witness_zeroExtension (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      ((v.toZeroExtensionL1 : PParabolic.Space n → ℝ) =ᵐ[volume]
        D.indicator w.toW1pFunction.toFun) ∧
      ((v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) := by
  obtain ⟨w, hv, hg⟩ := v.toClass.property
  exact ⟨w, v.toZeroExtensionL1_ae.trans
    ((ae_eq_restrict_iff_indicator_ae_eq ho.measurableSet).1 hv), hg⟩

end Wiener.DirichletSpace
end
