/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.PhysicalBalance
public import PParabolic.Regularity.Entropy.Estimate.CoherentTrace
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! The actual coherent open-time entropy trace and its local physical balances. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate
open Evolution

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_open_entropy_balance {n : ℕ} (hn : 2 ≤ n) {p : PParabolic.Exponent}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hp2 : p.val < 2)
    {D : Set (PParabolic.Space n)} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D 0 1 V G)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, |V y| ≤ M)
    (hnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, 0 ≤ V y)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D)
    (ξ : PParabolic.Space n → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hcξ : HasCompactSupport ξ) (hsξ : tsupport ξ ⊆ U)
    (hξ01 : ∀ x, ξ x ∈ Icc 0 1)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ U)
    (hφ01 : ∀ x, φ x ∈ Icc 0 1)
    (hplateau : ∀ᶠ x in 𝓝ˢ (tsupport φ), ξ x = 1) :
    ∃ P : C(PParabolic.FunctionSpaces.Evolution.Time 0 1, PParabolic.FunctionSpaces.ValueLp U),
      ∀ w : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1},
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure w.val.1 w.val.2,
        (P ⟨t.val, w.property.1.trans t.property.1,
          t.property.2.trans w.property.2.2⟩ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
            fun x => ξ x * V (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime w.val.1 w.val.2, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
        0 ≤ P ⟨t.val, w.property.1.trans_le t.property.1,
          t.property.2.trans_lt w.property.2.2⟩ x ∧
        P ⟨t.val, w.property.1.trans_le t.property.1,
          t.property.2.trans_lt w.property.2.2⟩ x ≤ M) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time w.val.1 w.val.2 =>
        PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (y.1,y.2.val)) * ‖G (y.1,y.2.val)‖ ^ p.val * φ y.1)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure U w.val.1 w.val.2) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time w.val.1 w.val.2 =>
        PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (y.1,y.2.val)) * inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure U w.val.1 w.val.2) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime w.val.1 w.val.2, s.val ≤ t.val →
        (∫ x, φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val)
          (P ⟨t.val, w.property.1.trans_le t.property.1,
            t.property.2.trans_lt w.property.2.2⟩ x) ∂PParabolic.FunctionSpaces.spatialMeasure U) -
          (∫ x, φ x * PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val)
            (P ⟨s.val, w.property.1.trans_le s.property.1,
              s.property.2.trans_lt w.property.2.2⟩ x) ∂PParabolic.FunctionSpaces.spatialMeasure U) =
        -(∫ τ, (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) *
            ‖G (x,τ.val)‖ ^ p.val * φ x ∂PParabolic.FunctionSpaces.spatialMeasure U) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) -
          (∫ τ, (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,τ.val)) *
            inner ℝ (PParabolic.Equation.pFlux p (G (x,τ.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
              ∂PParabolic.FunctionSpaces.spatialMeasure U) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  classical
  have hex (w : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1}) :=
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_local_entropy_physical_balance hn hp hp2 h hM hbound hnonneg U hU hcU hUD
      w.val.1 w.val.2 w.property.1 w.property.2.1 w.property.2.2
      ξ hξ hcξ hsξ hξ01 φ hφ hcφ hsφ hφ01 hplateau
  choose Q hraw hrange hpri hcross hbalance using hex
  have hcompat : ∀ w₁ w₂ (ha : w₂.val.1 ≤ w₁.val.1) (hc : w₁.val.2 ≤ w₂.val.2)
      (t : PParabolic.FunctionSpaces.Evolution.ClosedTime w₁.val.1 w₁.val.2),
      Q w₂ ⟨t.val, ha.trans t.property.1, t.property.2.trans hc⟩ = Q w₁ t := by
    intro w₁ w₂ ha hc t
    exact congrArg (fun R : PParabolic.FunctionSpaces.Evolution.HPath U w₁.val.1 w₁.val.2 => R t)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictPath_eq_of_raw (R := fun y => ξ y.1 * V y)
        w₁.property.2.1 ha hc (Q w₂) (Q w₁) (hraw w₂) (hraw w₁))
  obtain ⟨P, hagree⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_open_path_of_coherent_windows Q hcompat
  refine ⟨P, fun w => ⟨?_, ?_, hpri w, hcross w, ?_⟩⟩
  · filter_upwards [hraw w] with t ht
    have heq : P ⟨t.val, w.property.1.trans t.property.1,
        t.property.2.trans w.property.2.2⟩ = (Q w).interior t :=
      hagree w (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    exact (EventuallyEq.of_eq (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp U => (v : PParabolic.Space n → ℝ)) heq)).trans ht
  · intro t
    rw [hagree w t]
    exact hrange w t
  · intro s t hst
    rw [hagree w t, hagree w s]
    exact hbalance w s t hst

end Wiener.LocalEnergy.Entropy.Estimate
