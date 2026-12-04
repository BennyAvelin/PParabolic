/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
import Mathlib.MeasureTheory.Group.Integral
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

/-! Transport of the actual distributional gradient by a spatial translation. -/
public section
open MeasureTheory Set
open scoped Topology
namespace Wiener.BoundaryTrace

/-- Translating the domain and representatives translates the physical gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.weakGradient_translate {n : ℕ} {D : Set (PParabolic.Space n)}
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn D u g) (s : PParabolic.Space n) :
    PParabolic.FunctionSpaces.HasWeakGradientOn ((fun x => x + s) ⁻¹' D)
      (fun x => u (x + s)) (fun x => g (x + s)) := by
  intro i φ hφ hc hs
  let ψ : PParabolic.Space n → ℝ := fun x => φ (x - s)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subRight s)
  have hsψ : tsupport ψ ⊆ D := by
    rw [show ψ = φ ∘ Homeomorph.subRight s from rfl, tsupport_comp_eq_preimage]
    intro y hy
    have hy' := hs hy
    simpa only [mem_preimage, Homeomorph.subRight_apply, sub_add_cancel] using hy'
  have hdψ (y : PParabolic.Space n) : fderiv ℝ ψ y = fderiv ℝ φ (y - s) := by
    have h := ((hφ.differentiable (by norm_num)).differentiableAt (x := y - s)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const s)
    simpa only [Function.comp_def, id_eq, ψ, ContinuousLinearMap.comp_id] using h.fderiv
  have hi := hw i ψ hψ hcψ hsψ
  have hleft := (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) s).setIntegral_preimage_emb
    (Homeomorph.addRight s).measurableEmbedding
    (fun y => u y * fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i)) D
  have hright := (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) s).setIntegral_preimage_emb
    (Homeomorph.addRight s).measurableEmbedding (fun y => g y i * ψ y) D
  simp only [hdψ, add_sub_cancel_right] at hleft
  simp only [ψ, add_sub_cancel_right] at hright
  rw [hleft, hright]
  simpa only [hdψ, ψ] using hi

end Wiener.BoundaryTrace
