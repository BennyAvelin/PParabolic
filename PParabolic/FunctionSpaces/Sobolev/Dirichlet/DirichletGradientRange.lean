/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! The literal Euclidean-gradient image of the source Dirichlet space is closed.
Its canonical range equivalence preserves the source gradient norm exactly.
No Sobolev threshold, bidual surjectivity or compactness assertion is needed. -/

@[expose] public section

noncomputable section

namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Completeness of the source gradient norm makes the actual gradient image closed. -/
private theorem isClosed_range_gradientLp :
    IsClosed (Set.range (PParabolic.FunctionSpaces.DirichletSpace.gradientLp : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → PParabolic.FunctionSpaces.GradientLp p D)) :=
  (Isometry.isClosedEmbedding
    (PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry (hn := hn) (p := p) (ho := ho) (hb := hb)).isometry).isClosed_range

/-- The range submodule of the literal Euclidean-gradient projection. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule : Submodule ℝ (PParabolic.FunctionSpaces.GradientLp p D) :=
  (PParabolic.FunctionSpaces.DirichletSpace.gradientLinear (hn := hn) (p := p) (ho := ho) (hb := hb)).range

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.mem_gradientRangeSubmodule (g : PParabolic.FunctionSpaces.GradientLp p D) :
    g ∈ PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule (hn := hn) (p := p) (ho := ho) (hb := hb) ↔
      ∃ u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, u.gradientLp = g := Iff.rfl

/-- Completeness of the source gradient-norm space makes the gradient image closed. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.isClosed_gradientRangeSubmodule :
    IsClosed (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule (hn := hn) (p := p) (ho := ho) (hb := hb) :
      Set (PParabolic.FunctionSpaces.GradientLp p D)) := Wiener.DirichletSpace.isClosed_range_gradientLp

/-- The canonical isometry onto the actual range of the source gradient.
The inverse is uniquely determined because the source gradient is injective. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb ≃ₗᵢ[ℝ]
      PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule (hn := hn) (p := p) (ho := ho) (hb := hb) :=
  PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry.equivRange

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv_apply_coe (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv u : PParabolic.FunctionSpaces.GradientLp p D) = u.gradientLp := rfl

/-- On every range element the inverse recovers exactly its given gradient. -/
@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientLp_gradientRangeLinearIsometryEquiv_symm
    (g : PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule (hn := hn) (p := p) (ho := ho) (hb := hb)) :
    (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv.symm g).gradientLp = (g : PParabolic.FunctionSpaces.GradientLp p D) := by
  exact congrArg Subtype.val (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv.apply_symm_apply g)

/-- The inverse is characterized by the whole source gradient, with no selected extra data. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv_symm_eq_iff
    (g : PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule (hn := hn) (p := p) (ho := ho) (hb := hb))
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv.symm g = u ↔ (g : PParabolic.FunctionSpaces.GradientLp p D) = u.gradientLp := by
  constructor
  · intro h
    rw [← h, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_gradientRangeLinearIsometryEquiv_symm]
  · intro h
    apply PParabolic.FunctionSpaces.DirichletSpace.gradientLp_injective
    rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_gradientRangeLinearIsometryEquiv_symm, h]

end Wiener.DirichletSpace
end
