/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.Rothe.Variational.EulerEnergyLimits
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletReflexivity
public import PParabolic.Existence.Rothe.Limits.ExistsWeakDerivativeOfBoundedLimits.LimitIdentification
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem

/-! Proof module for `PParabolic.Existence.Rothe.exists_weak_derivative_of_bounded_limits`. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.FunctionSpaces.Internal.Evolution
open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace
variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)
local notation "V" => DirichletSpace hn p ho hb
local notation "Vstar" => StrongDual ℝ V
local notation "H" => ValueLp D

namespace PParabolic.Internal.TierA

/-- In dimension at least two, with bounded open base and p > 2*n/(n+2), the supplied weak
derivative identities, uniform bounds, affine-step gap and weak and strong value limits give a
weakly convergent derivative subsequence with the common value limit as its primitive. -/
theorem exists_weak_derivative_of_bounded_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T)
    (Vbar Vhat : ℕ → Lp V p.q (timeMeasure b T))
    (Uhat : ℕ → HPath D b T)
    (ds : ℕ → Lp Vstar p.dual.q (timeMeasure b T))
    (z : Lp V p.q (timeMeasure b T))
    (hvalues : ∀ j, ∀ᵐ t ∂timeMeasure b T,
      toValueLp hp (Vhat j t) = (Uhat j).interior t)
    (hfinite : ∀ j, HasDistributionalTimeDerivative hn p ho hb hp (Uhat j)
      (fun t => ds j t))
    (hbound : ∃ B : ℝ, ∀ j,
      ‖Vbar j‖ ≤ B ∧ ‖Vhat j‖ ≤ B ∧
      eLpNorm (fun t => toValueLp hp (Vbar j t)) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Uhat j).interior ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧ ‖ds j‖ ≤ B)
    (hgap : Tendsto (fun j => eLpNorm (fun t =>
      hToDual (hn := hn) (ho := ho) (hb := hb) hp
        ((Uhat j).interior t - toValueLp hp (Vbar j t)))
          p.dual.q (timeMeasure b T)) atTop (𝓝 0))
    (hweak : ∀ L : StrongDual ℝ (Lp V p.q (timeMeasure b T)),
      Tendsto (fun j => L (Vbar j)) atTop (𝓝 (L z)))
    (hstrong : Tendsto (fun j => eLpNorm (fun t =>
      toValueLp hp (Vbar j t) - toValueLp hp (z t)) p.q (timeMeasure b T))
        atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (d : Lp Vstar p.dual.q (timeMeasure b T)),
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
        Tendsto (fun j => L (ds (σ j))) atTop (𝓝 (L d))) ∧
      ‖d‖ ≤ liminf (fun j => ‖ds j‖) atTop ∧
      MemLp (fun t => hToDual (hn := hn) (ho := ho) (hb := hb) hp (toValueLp hp (z t)))
        p.dual.q (timeMeasure b T) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo b T →
        (∫ t : Time b T, deriv φ t.val •
          hToDual (hn := hn) (ho := ho) (hb := hb) hp (toValueLp hp (z t))
            ∂timeMeasure b T) =
        -(∫ t : Time b T, φ t.val • d t ∂timeMeasure b T)) := by
  have _hvalues := hvalues
  have _hweak := hweak
  obtain ⟨B, hB⟩ := hbound
  have hcommonBound : ∃ B : ℝ, ∀ j,
      eLpNorm (fun t => toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
        (Vbar j t)) ∞ (timeMeasure b T) ≤ ENNReal.ofReal B ∧
      eLpNorm (Uhat j).interior ∞ (timeMeasure b T) ≤ ENNReal.ofReal B := by
    refine ⟨B, fun j => ?_⟩
    refine ⟨?_, (hB j).2.2.2.1⟩
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply] using
      (hB j).2.2.1
  have hcommon := PParabolic.Internal.TierA.ExistsWeakDerivativeOfBoundedLimits.exists_value_limit_bound_and_affine_dual_convergence (hn := hn) (p := p) (ho := ho) (hb := hb)
    (hp := hp) (_hbt := hbt) Vbar Uhat z hcommonBound hgap hstrong
  obtain ⟨_, _, _, hAffineTop, hzDual, hAffineDual, hAffineLimit⟩ := hcommon
  have hderivativeBound : ∃ C : ℝ, ∀ j, ‖ds j‖ ≤ C := by
    exact ⟨B, fun j => (hB j).2.2.2.2⟩
  have hVstar : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ V)) :=
    PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual_strongDual
  obtain ⟨d, σ, hσ, _hdStronglyMeasurable, hweak', hliminf⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence
      (b := b) (T := T) hbt p.dual hVstar ds hderivativeBound
  have hidentified := PParabolic.Internal.TierA.ExistsWeakDerivativeOfBoundedLimits.is_distributional_derivative_of_joint_limits (hn := hn) (p := p) (ho := ho) (hb := hb)
    (hp := hp) (_hbt := hbt) z Uhat ds hfinite hzDual hAffineDual hAffineLimit
      d σ hσ hweak'
  refine ⟨σ, d, hσ, hweak', hliminf, ?_, ?_⟩
  · simpa only [PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply]
      using hidentified.1
  · intro φ hφ hc hs
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply]
      using hidentified.2 φ hφ hc hs

end PParabolic.Internal.TierA

end
