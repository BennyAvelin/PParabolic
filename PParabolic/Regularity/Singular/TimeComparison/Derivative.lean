/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.TimeComparison.TimeTransport
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Distributional derivative of the literal time-amplitude dilated energy path. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {c T : ℝ}

private theorem integrable_mul_continuous {f : PParabolic.FunctionSpaces.Evolution.Time 0 (c*T) → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (c*T))) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun t => f t * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (c*T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact hf.mul_bdd (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

/-- Both the actual L² path and its genuine dual distributional derivative
are transported; no equation or order assertion is an input to this calculus lemma. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.derivative_scaledEnergyPath
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hc : 0 < c) (A : ℝ)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D 0 (c*T)} {d : PParabolic.FunctionSpaces.Evolution.Time 0 (c*T) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (c*T)))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (PParabolic.Regularity.Internal.LocalEnergy.Singular.scaledEnergyPath hc A u)
      (fun t => (A*c) • d (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t)) := by
  intro v φ hφ hφc hφs
  let ψ : ℝ → ℝ := fun r => φ (r/c)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_id.div_const c)
  have hψeq : ψ = φ ∘ (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph 0 hc).symm := by
    funext r
    simp only [ψ, Function.comp_apply, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph_symm_apply, sub_zero]
  have hψc : HasCompactSupport ψ := by
    rw [hψeq]
    exact hφc.comp_homeomorph _
  have hψs : tsupport ψ ⊆ Ioo 0 (c*T) := by
    rw [hψeq, tsupport_comp_eq_preimage]
    intro r hr
    have h := hφs hr
    simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph_symm_apply, sub_zero] at h
    exact ⟨(div_pos_iff_of_pos_right hc).mp h.1,
      by simpa only [mul_comm T c] using (div_lt_iff₀ hc).mp h.2⟩
  have hψder (r : ℝ) : deriv ψ r = deriv φ (r/c) / c := by
    simpa only [ψ, Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using
      (((hφ.differentiable (by simp)) (r/c)).hasDerivAt.comp r
        ((hasDerivAt_id r).div_const c)).deriv
  have hleft : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 (c*T) =>
      inner ℝ (u.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv ψ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (c*T)) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
      ((u.continuous.inner continuous_const).mul
        ((hψ.continuous_deriv (by simp)).comp continuous_subtype_val))
  have hright : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 (c*T) => d t v * ψ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (c*T)) :=
    Wiener.LocalEnergy.Singular.integrable_mul_continuous ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hd) hψ.continuous
  have hl := PParabolic.Regularity.Internal.LocalEnergy.Singular.integral_dilateTime hc hleft
  have hr := PParabolic.Regularity.Internal.LocalEnergy.Singular.integral_dilateTime hc hright
  have heq := congrArg (fun r : ℝ => c⁻¹*r) (hweak v ψ hψ hψc hψs)
  rw [← hl, mul_neg, ← hr] at heq
  have hder (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) : deriv ψ (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t).val = deriv φ t.val / c := by
    rw [hψder]
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime, mul_div_cancel_left₀ _ hc.ne']
  have hval (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) : ψ (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime hc t).val = φ t.val := by
    dsimp only [ψ, PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime]
    rw [mul_div_cancel_left₀ _ hc.ne']
  simp_rw [hder, hval, ← mul_div_assoc] at heq
  rw [integral_div] at heq
  have hm := congrArg (fun r : ℝ => (A*c)*r) heq
  have hcancel (r : ℝ) : (A*c)*(r/c) = A*r := by field_simp
  rw [hcancel, mul_neg] at hm
  change (∫ t, inner ℝ (A • u (PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateClosedTime hc (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = _
  simp only [real_inner_smul_left, smul_apply, smul_eq_mul]
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateTime, PParabolic.Regularity.Internal.LocalEnergy.Singular.dilateClosedTime, PParabolic.FunctionSpaces.Evolution.Time.toClosed, mul_assoc] using hm

end Wiener.LocalEnergy.Singular
