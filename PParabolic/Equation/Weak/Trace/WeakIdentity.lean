/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Trace.TestDensity
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
public import PParabolic.Equation.Operator.Reaction.ReactionPrimitive
public import PParabolic.Equation.Operator.Euler.FluxPairing
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace


/-! Extension of the compact-smooth derivative identity by genuine V density.
The integrated duals are actual Bochner integrals, so continuity is proved,
rather than imposed on the identity as an additional solution condition. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The raw H/dual identity on compact smooth spatial tests extends to all V. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.weakIdentity_of_supportedSmooth
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {H : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ValueLp D} {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hH : MemLp H ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
      (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (H t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ)) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ) *
          φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (H t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro v φ hφ hcφ hsφ
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
  have hiH : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => deriv φ t.val • J (H t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((J.comp_memLp' hH).integrable (by simp)).smul_of_top_right
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (hφ.continuous_deriv (by simp)) ∞)
  have hid : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => φ t.val • d t) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (hd.integrable p.dual.q_one_lt.le).smul_of_top_right
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hφ.continuous ∞)
  let L : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
    deriv φ t.val • J (H t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let R : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
    φ t.val • d t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  have hL (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : L w =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (H t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [ContinuousLinearMap.integral_apply hiH]
    apply integral_congr_ae
    filter_upwards with t
    change deriv φ t.val * inner ℝ (H t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) = _
    exact mul_comm _ _
  have hR (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : R w =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t w * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change -((∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val • d t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) w) = _
    rw [ContinuousLinearMap.integral_apply hid]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    change φ t.val * d t w = _
    exact mul_comm _ _
  have heq : (L : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → ℝ) = R :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.eq_on_dirichlet_of_eq_on_supportedSmooth L.continuous R.continuous
      (fun ψ hψ hcψ hsψ => by
        rw [hL, hR]
        exact hweak ψ hψ hcψ hsψ φ hφ hcφ hsφ)
  exact (hL v).symm.trans ((congrFun heq v).trans (hR v))

end Wiener.LocalEnergy.Weak.Trace
end
