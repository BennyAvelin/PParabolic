/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Degenerate.ReplacementFlux.PowerBalance
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.FunctionSpaces.API.DirichletValueMaps
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Evolution.CommonTimeEquation
import PParabolic.Equation.Evolution.ResidualRepresentation

/-! Proof of theorem `PParabolic.ae_homogeneous_dual_equation_of_distribution` (manuscript, `nproof:homogeneous-replacement`).-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic
open FunctionSpaces FunctionSpaces.Evolution

namespace Internal.TierA

/-- (manuscript, `nproof:homogeneous-replacement`): Assemble the residual,
integrated-density, and common-time lemmas into the theorem.
-/
theorem ae_homogeneous_dual_equation_of_distribution
    (p : Exponent) (hp2 : 2 < p.val)
    {n : ℕ} (hn : 2 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → DirichletDual hn p ho hb)
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : DirichletSpace hn p ho hb, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, inner ℝ (U.interior t)
        (DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) φ) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0) :
    ∀ᵐ t ∂timeMeasure δ τ, ∀ φ : DirichletSpace hn p ho hb,
      d t φ + (∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
        (φ.gradientLp x) ∂spatialMeasure D) = 0 := by
  obtain ⟨_AF, _F, _R, R0, _hFsections, _hRformula, _hR0strong,
      hR0mem, _hR0ae, hR0pair⟩ :=
    PParabolic.Equation.Internal.Evolution.exists_homogeneous_residual_representation p hp2 hn ho hb δ τ hδτ u d hu hd G hG hGu
  have hIntegrated :=
    PParabolic.Equation.Internal.Evolution.integral_homogeneous_residual_eq_zero p hp2 hn ho hb δ τ hδτ U u d hu hd huU hderiv
      v G hv hG hvu hGu heq R0 hR0mem hR0pair
  have hcommon :=
    PParabolic.Equation.Internal.Evolution.ae_homogeneous_equation_of_integral_residual p hn ho hb δ τ hδτ u d R0 hR0mem hIntegrated hR0pair
  filter_upwards [hcommon] with t ht
  exact ht.2

end Internal.TierA
end PParabolic

end
