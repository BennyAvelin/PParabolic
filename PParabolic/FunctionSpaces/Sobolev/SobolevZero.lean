/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
namespace Wiener
end Wiener
namespace Wiener.SobolevZero
end Wiener.SobolevZero
namespace Wiener.W10pFunction
end Wiener.W10pFunction


/-!
# The Sobolev space `W₀^{1,p}(D)`

`SobolevZero p hD` is the canonical carrier for first-order Sobolev functions with zero
boundary values on an open set `D`: pairs of a.e. classes `(u, ∇u)` in `Lᵖ(D) × Lᵖ(D; ℝⁿ)`
that are represented by a function with compactly supported smooth approximations in `D`,
normed by the `p`-product of the two `Lᵖ` norms. It is a closed subspace of the product and
hence a Banach space.

`MemSobolevZero p D u G` says that the function `u` lies in `W₀^{1,p}(D)` with weak gradient
`G`. The other carriers of the library (`EnergySpace`, `DirichletSpace`) are views of
`SobolevZero`; see `PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews`.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Wiener

variable {n : ℕ}

/-- The Sobolev space `W₀^{1,p}(D)` of zero-trace value/gradient classes on an open set. -/
abbrev _root_.PParabolic.SobolevZero (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :=
  PParabolic.FunctionSpaces.ZeroTraceClass p hD

/-- The function `u` lies in `W₀^{1,p}(D)` with weak gradient `G`: one zero-trace witness
represents both almost everywhere on `D`. -/
def _root_.PParabolic.MemSobolevZero (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (u : PParabolic.Space n → ℝ)
    (G : PParabolic.Space n → PParabolic.HilbertVec n) : Prop :=
  ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
    u =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
    G =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)

/-- The gradient of a zero-trace witness, as an `ℝⁿ`-valued function, is in `Lᵖ(D)`. -/
theorem _root_.PParabolic.FunctionSpaces.W10pFunction.Internal.memLp_grad (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (w : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    MemLp (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) p.q (volume.restrict D) :=
  MemLp.of_eval_piLp w.gradMemLp

/-- The `W₀^{1,p}` class of a zero-trace witness. -/
def _root_.PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (w : PParabolic.FunctionSpaces.W10pFunction D p.q) : PParabolic.SobolevZero p hD :=
  ⟨WithLp.toLp p.q (w.memLp.toLp w.toFun,
      ((PParabolic.FunctionSpaces.W10pFunction.Internal.memLp_grad (w := w) p)).toLp (fun x => PParabolic.HilbertVec.ofVec (w.grad x))),
    ⟨w, w.memLp.coeFn_toLp, ((PParabolic.FunctionSpaces.W10pFunction.Internal.memLp_grad (w := w) p)).coeFn_toLp⟩⟩

theorem _root_.PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero_fst_ae (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (w : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    (((PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero (w := w) p hD)).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
      w.toW1pFunction.toFun :=
  w.memLp.coeFn_toLp

theorem _root_.PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero_snd_ae (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (w : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    (((PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero (w := w) p hD)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
      fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x) :=
  ((PParabolic.FunctionSpaces.W10pFunction.Internal.memLp_grad (w := w) p)).coeFn_toLp

/-- Every element of `W₀^{1,p}(D)` is the class of a zero-trace witness. -/
theorem _root_.PParabolic.SobolevZero.Internal.exists_witness (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (z : PParabolic.SobolevZero p hD) : ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q, (PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero (w := w) p hD) = z := by
  obtain ⟨w, hv, hg⟩ := z.property
  refine ⟨w, Subtype.ext (WithLp.ofLp_injective p.q (Prod.ext (Lp.ext ?_) (Lp.ext ?_)))⟩
  · exact ((PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero_fst_ae (w := w) p hD)).trans hv.symm
  · exact ((PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero_snd_ae (w := w) p hD)).trans hg.symm

/-- Membership in `W₀^{1,p}(D)` is represented by an element of `SobolevZero`. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.memSobolevZero_iff (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (u : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n) :
    PParabolic.MemSobolevZero p D u G ↔ ∃ z : PParabolic.SobolevZero p hD,
      (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] u ∧
      (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] G := by
  constructor
  · rintro ⟨w, hu, hG⟩
    exact ⟨(PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero (w := w) p hD), ((PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero_fst_ae (w := w) p hD)).trans hu.symm,
      ((PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero_snd_ae (w := w) p hD)).trans hG.symm⟩
  · rintro ⟨z, hzu, hzG⟩
    obtain ⟨w, hv, hg⟩ := z.property
    exact ⟨w, hzu.symm.trans hv, hzG.symm.trans hg⟩

/-- A zero-trace witness lies in `W₀^{1,p}(D)` with its own weak gradient. -/
theorem _root_.PParabolic.FunctionSpaces.W10pFunction.Internal.memSobolevZero (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (w : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    PParabolic.MemSobolevZero p D w.toW1pFunction.toFun
      (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) :=
  ⟨w, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩

end Wiener
