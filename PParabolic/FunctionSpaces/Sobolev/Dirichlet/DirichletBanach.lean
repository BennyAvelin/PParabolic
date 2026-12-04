/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Equivalence of the source gradient norm and the complete zero-trace product norm.
No integrability threshold relative to L² is needed. -/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Forgetting the scalar component decreases the product norm. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.norm_le_norm_toClass (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ‖u‖ ≤ ‖u.toClass‖ :=
  WithLp.norm_snd_le _ u.toClass.val

/-- A domain-dependent constant compares both norms uniformly over all classes. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_norm_toClass_le :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, ‖u.toClass‖ ≤ C * ‖u‖ := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C, hC, hP⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p ho hb
  refine ⟨C + 1, by positivity, ?_⟩
  intro u
  have hsplit : u.toClass.val =
      WithLp.toLp p.q (u.toClass.val.fst, (0 : PParabolic.FunctionSpaces.GradientLp p D)) +
        WithLp.toLp p.q ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)), u.toClass.val.snd) := by
    apply (WithLp.equiv p.q _).injective
    change (u.toClass.val.fst, u.toClass.val.snd) =
      (u.toClass.val.fst, 0) + (0, u.toClass.val.snd)
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  calc
    ‖u.toClass‖ ≤ ‖u.toClass.val.fst‖ + ‖u.toClass.val.snd‖ := by
      change ‖u.toClass.val‖ ≤ _
      conv_lhs => rw [hsplit]
      simpa only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd] using
        norm_add_le (WithLp.toLp p.q (u.toClass.val.fst, (0 : PParabolic.FunctionSpaces.GradientLp p D)))
          (WithLp.toLp p.q ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)), u.toClass.val.snd))
    _ ≤ C * ‖u‖ + ‖u‖ := add_le_add (hP u.toClass) le_rfl
    _ = (C + 1) * ‖u‖ := by rw [add_mul, one_mul]

/-- The literal class identification, continuous in both directions. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb ≃L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p ho :=
  PParabolic.FunctionSpaces.DirichletSpace.classLinearEquiv.toContinuousLinearEquivOfBounds
    (Classical.choose (PParabolic.FunctionSpaces.DirichletSpace.exists_norm_toClass_le (hn := hn) (p := p) (ho := ho) (hb := hb))) 1
    (Classical.choose_spec PParabolic.FunctionSpaces.DirichletSpace.exists_norm_toClass_le).2
    (fun u => by simpa only [one_mul, PParabolic.FunctionSpaces.DirichletSpace.classLinearEquiv_symm_apply, PParabolic.FunctionSpaces.DirichletSpace.toClass_fromClass] using
      PParabolic.FunctionSpaces.DirichletSpace.norm_le_norm_toClass (PParabolic.FunctionSpaces.DirichletSpace.fromClass (hn := hn) (hb := hb) u))

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_toLinearEquiv :
    (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := ho) (hb := hb)).toLinearEquiv =
      PParabolic.FunctionSpaces.DirichletSpace.classLinearEquiv := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_apply (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv u = u.toClass := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply (u : PParabolic.FunctionSpaces.ZeroTraceClass p ho) :
    PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv.symm u = (PParabolic.FunctionSpaces.DirichletSpace.fromClass u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) := rfl

/-- Completeness is transported from the actual closed zero-trace graph. -/
instance _root_.PParabolic.FunctionSpaces.DirichletSpace.instCompleteSpace : CompleteSpace (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) := by
  let e := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := ho) (hb := hb)
  let ue : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb ≃ᵤ PParabolic.FunctionSpaces.ZeroTraceClass p ho :=
    ⟨e.toLinearEquiv.toEquiv, e.toContinuousLinearMap.uniformContinuous,
      e.symm.toContinuousLinearMap.uniformContinuous⟩
  exact ue.completeSpace_iff.mpr inferInstance

/-- The gradient realizes the source norm exactly. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗᵢ[ℝ] PParabolic.FunctionSpaces.GradientLp p D :=
  { PParabolic.FunctionSpaces.DirichletSpace.gradientLinear with norm_map' := fun _ => rfl }

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry_apply (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry u = u.gradientLp := rfl

/-- The literal gradient projection as a bounded linear map. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientContinuousLinearMap : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.GradientLp p D :=
  PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry.toContinuousLinearMap

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientContinuousLinearMap_apply (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.gradientContinuousLinearMap u = u.gradientLp := rfl

/-- The scalar Lp projection is continuous in the source gradient norm. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.continuous_scalarLp : Continuous
    (PParabolic.FunctionSpaces.DirichletSpace.scalarLp : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :=
  (WithLp.continuous_fst p.q _ _).comp
    (continuous_subtype_val.comp PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv.continuous)

/-- The actual L² value map is continuous by the closed graph theorem. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.continuous_toValueLinear (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    Continuous (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLinear (hn := hn) (ho := ho) (hb := hb) hp) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro us u v hu hv
  have hs := tendstoInMeasure_of_tendsto_Lp
    ((PParabolic.FunctionSpaces.DirichletSpace.continuous_scalarLp.tendsto u).comp hu)
  have ht := tendstoInMeasure_of_tendsto_Lp hv
  apply Lp.ext
  exact ((PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp u).trans
    (tendstoInMeasure_ae_unique hs
      (TendstoInMeasure.congr_left (fun k => PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (us k)) ht))).symm

/-- The original H value projection, upgraded continuously without changing its values. -/
def _root_.PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
  ⟨PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLinear hp, PParabolic.FunctionSpaces.DirichletSpace.continuous_toValueLinear hp⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp u = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) := rfl

end Wiener.DirichletSpace
end
