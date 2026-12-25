/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The zero-trace Sobolev class with the gradient norm used for the evolution equation. -/
module

public import PParabolic.FunctionSpaces.Sobolev.Energy.SourceSpaces
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.NormedSpace
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! A distinct copy of W₀¹ᵖ with norm equal to its Euclidean gradient Lp norm.
The existing Sobolev class keeps its p-product norm. No embedding, compactness,
reflexivity or evolution theorem is included in this definition. -/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Wiener

/-- The source Dirichlet space, retaining exactly the existing zero-trace AE classes.
The dimension and bounded-domain assumptions make the gradient norm a genuine norm. -/
structure _root_.PParabolic.FunctionSpaces.DirichletSpace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) where
  toClass : PParabolic.FunctionSpaces.ZeroTraceClass p ho

namespace DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Regard an actual zero-trace class as an element of the gradient-norm copy. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.fromClass (u : PParabolic.FunctionSpaces.ZeroTraceClass p ho) : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := ⟨u⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toClass_fromClass (u : PParabolic.FunctionSpaces.ZeroTraceClass p ho) :
    (PParabolic.FunctionSpaces.DirichletSpace.fromClass (hn := hn) (hb := hb) u).toClass = u := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.fromClass_toClass (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.fromClass u.toClass = u := rfl

/-- The copy changes no underlying mathematical class. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.classEquiv : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb ≃ PParabolic.FunctionSpaces.ZeroTraceClass p ho where
  toFun := PParabolic.FunctionSpaces.DirichletSpace.toClass
  invFun := PParabolic.FunctionSpaces.DirichletSpace.fromClass
  left_inv := PParabolic.FunctionSpaces.DirichletSpace.fromClass_toClass
  right_inv := PParabolic.FunctionSpaces.DirichletSpace.toClass_fromClass

instance _root_.PParabolic.FunctionSpaces.DirichletSpace.instAddCommGroup : AddCommGroup (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) := PParabolic.FunctionSpaces.DirichletSpace.classEquiv.addCommGroup

def _root_.PParabolic.FunctionSpaces.Internal.DirichletSpace.classAddEquiv :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb ≃+
      PParabolic.FunctionSpaces.ZeroTraceClass p ho :=
  { PParabolic.FunctionSpaces.DirichletSpace.classEquiv with
    map_add' := fun _ _ => rfl }

instance _root_.PParabolic.FunctionSpaces.DirichletSpace.instModuleReal : Module ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :=
  (PParabolic.FunctionSpaces.Internal.DirichletSpace.classAddEquiv (hn := hn) (p := p) (ho := ho) (hb := hb)).module ℝ

/-- The class identification preserves every real linear combination. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.classLinearEquiv : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb ≃ₗ[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p ho :=
  (PParabolic.FunctionSpaces.Internal.DirichletSpace.classAddEquiv (hn := hn) (p := p) (ho := ho) (hb := hb)).linearEquiv ℝ

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.classLinearEquiv_apply (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.classLinearEquiv u = u.toClass := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.classLinearEquiv_symm_apply (u : PParabolic.FunctionSpaces.ZeroTraceClass p ho) :
    PParabolic.FunctionSpaces.DirichletSpace.classLinearEquiv.symm u = (PParabolic.FunctionSpaces.DirichletSpace.fromClass u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toClass_zero : (0 : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb).toClass = 0 := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toClass_add (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (u + v).toClass = u.toClass + v.toClass := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toClass_smul (c : ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (c • u).toClass = c • u.toClass := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toClass_sub (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (u - v).toClass = u.toClass - v.toClass := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toClass_neg (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (-u).toClass = -u.toClass := rfl

instance _root_.PParabolic.FunctionSpaces.DirichletSpace.instNorm : Norm (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) := ⟨fun u => PParabolic.FunctionSpaces.vNorm u.toClass⟩

/-- Norm axioms for the literal source gradient norm. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.normCore : NormedSpace.Core ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) where
  norm_nonneg u := PParabolic.FunctionSpaces.Internal.sourceVNorm_nonneg u.toClass
  norm_smul c u := PParabolic.FunctionSpaces.Internal.sourceVNorm_smul c u.toClass
  norm_triangle u v := PParabolic.FunctionSpaces.Internal.sourceVNorm_add_le u.toClass v.toClass
  norm_eq_zero_iff u := by
    let : NeZero n := ⟨by omega⟩
    exact (PParabolic.FunctionSpaces.Internal.sourceVNorm_eq_zero_iff hb u.toClass).trans
      (PParabolic.FunctionSpaces.DirichletSpace.classEquiv.injective.eq_iff (a := u) (b := 0))

instance _root_.PParabolic.FunctionSpaces.DirichletSpace.instNormedAddCommGroup : NormedAddCommGroup (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :=
  NormedAddCommGroup.ofCore PParabolic.FunctionSpaces.DirichletSpace.normCore

instance _root_.PParabolic.FunctionSpaces.DirichletSpace.instNormedSpaceReal : NormedSpace ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) := NormedSpace.ofCore PParabolic.FunctionSpaces.DirichletSpace.normCore

/-- The norm is exactly the source gradient norm, not the Sobolev p-product norm. -/
@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.Internal.norm_eq_sourceVNorm (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ‖u‖ = PParabolic.FunctionSpaces.vNorm u.toClass := rfl

/-- The scalar Lp value class is unchanged. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLp (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
  u.toClass.val.fst

/-- The Euclidean-vector Lp weak-gradient class is unchanged. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : PParabolic.FunctionSpaces.GradientLp p D := u.toClass.val.snd

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ‖u‖ = ‖u.gradientLp‖ := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLp_zero : PParabolic.FunctionSpaces.DirichletSpace.scalarLp (0 : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) = 0 :=
  WithLp.zero_fst

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLp_add (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.scalarLp (u + v) = PParabolic.FunctionSpaces.DirichletSpace.scalarLp u + PParabolic.FunctionSpaces.DirichletSpace.scalarLp v := WithLp.add_fst _ _

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul (c : ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.scalarLp (c • u) = c • PParabolic.FunctionSpaces.DirichletSpace.scalarLp u := WithLp.smul_fst _ _

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_zero : PParabolic.FunctionSpaces.DirichletSpace.gradientLp (0 : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) = 0 :=
  WithLp.zero_snd

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_add (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.gradientLp (u + v) = PParabolic.FunctionSpaces.DirichletSpace.gradientLp u + PParabolic.FunctionSpaces.DirichletSpace.gradientLp v := WithLp.add_snd _ _

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_smul (c : ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.gradientLp (c • u) = c • PParabolic.FunctionSpaces.DirichletSpace.gradientLp u := WithLp.smul_snd _ _

/-- The literal scalar-value projection as a linear map. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) where
  toFun := PParabolic.FunctionSpaces.DirichletSpace.scalarLp
  map_add' := PParabolic.FunctionSpaces.DirichletSpace.scalarLp_add
  map_smul' := PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul

/-- The literal Euclidean-gradient projection as a linear map. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLinear : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ] PParabolic.FunctionSpaces.GradientLp p D where
  toFun := PParabolic.FunctionSpaces.DirichletSpace.gradientLp
  map_add' := PParabolic.FunctionSpaces.DirichletSpace.gradientLp_add
  map_smul' := PParabolic.FunctionSpaces.DirichletSpace.gradientLp_smul

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLp_sub (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.scalarLp (u - v) = PParabolic.FunctionSpaces.DirichletSpace.scalarLp u - PParabolic.FunctionSpaces.DirichletSpace.scalarLp v := PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear.map_sub u v

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLp_neg (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.scalarLp (-u) = -PParabolic.FunctionSpaces.DirichletSpace.scalarLp u := PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear.map_neg u

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.gradientLp (u - v) = PParabolic.FunctionSpaces.DirichletSpace.gradientLp u - PParabolic.FunctionSpaces.DirichletSpace.gradientLp v := PParabolic.FunctionSpaces.DirichletSpace.gradientLinear.map_sub u v

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_neg (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.gradientLp (-u) = -PParabolic.FunctionSpaces.DirichletSpace.gradientLp u := PParabolic.FunctionSpaces.DirichletSpace.gradientLinear.map_neg u

/-- The gradient has trivial kernel on the actual source Dirichlet space. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_eq_zero_iff (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    u.gradientLp = 0 ↔ u = 0 := by
  rw [← norm_eq_zero, ← PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient]
  exact norm_eq_zero

/-- The actual Euclidean gradient class determines the Dirichlet element. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_injective : Function.Injective
    (PParabolic.FunctionSpaces.DirichletSpace.gradientLp : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → PParabolic.FunctionSpaces.GradientLp p D) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply (PParabolic.FunctionSpaces.DirichletSpace.gradientLp_eq_zero_iff (u - v)).mp
  rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub, huv, sub_self]

/-- Equality of scalar-value classes determines the underlying source class. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective : Function.Injective
    (PParabolic.FunctionSpaces.DirichletSpace.scalarLp : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := by
  intro u v huv
  apply PParabolic.FunctionSpaces.DirichletSpace.classEquiv.injective
  exact PParabolic.FunctionSpaces.ZeroTraceClass.value_injective p ho huv

/-- The source exponent threshold supplies actual L2 membership. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.scalarLp_memLp_two (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    MemLp (u.scalarLp : PParabolic.Space n → ℝ) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
  PParabolic.FunctionSpaces.ZeroTraceClass.value_memLp_two hn ho hb p hp u.toClass

/-- The actual H=L2 value map, retaining the original scalar AE class. -/
def _root_.PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : PParabolic.FunctionSpaces.ValueLp D :=
  (PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace hn ho hb p hp u.toClass).value

/-- The H value is the original scalar Lp value almost everywhere. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.scalarLp : PParabolic.Space n → ℝ) :=
  PParabolic.FunctionSpaces.ZeroTraceClass.toEnergySpace_value_ae hn ho hb p hp u.toClass

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toValueLp_add (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u + v)) hp) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) + (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) := by
  apply Lp.ext
  filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (u + v), PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp u, PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp v,
    Lp.coeFn_add ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp)) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)), Lp.coeFn_add u.scalarLp v.scalarLp]
    with x huv hu hv hsum hscalar
  simp only [Pi.add_apply] at hsum hscalar
  rw [huv, hsum, hu, hv, PParabolic.FunctionSpaces.DirichletSpace.scalarLp_add]
  exact hscalar

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toValueLp_smul (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (c : ℝ) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (c • u)) hp) = c • (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) := by
  apply Lp.ext
  filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (c • u), PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp u,
    Lp.coeFn_smul c ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp)), Lp.coeFn_smul c u.scalarLp]
    with x hcu hu hsmul hscalar
  rw [hcu, hsmul, Pi.smul_apply, hu, PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul]
  exact hscalar

/-- The source H value map is linear on the entire Dirichlet space. -/
def _root_.PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLinear (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ] PParabolic.FunctionSpaces.ValueLp D where
  toFun := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
  map_add' := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_add hp
  map_smul' := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_smul hp

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toValueLp_zero (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (0 : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) = 0 := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLinear hp).map_zero

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (u - v)) hp) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) :=
  (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLinear hp).map_sub u v

/-- Changing the integrability exponent retains the scalar mathematical class. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toValueLp_injective (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    Function.Injective (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → PParabolic.FunctionSpaces.ValueLp D) := by
  intro u v huv
  apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
  apply Lp.ext
  exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp u).symm.trans ((Filter.EventuallyEq.of_eq
    (congrArg (fun z : PParabolic.FunctionSpaces.ValueLp D => (z : PParabolic.Space n → ℝ)) huv)).trans (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp v))

end DirichletSpace

end Wiener
end
