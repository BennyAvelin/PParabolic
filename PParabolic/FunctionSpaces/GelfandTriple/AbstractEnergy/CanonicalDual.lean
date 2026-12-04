/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
public import Mathlib.Analysis.InnerProductSpace.Dual
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.AbstractEnergy
end Wiener.Evolution.AbstractEnergy


@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution.AbstractEnergy


private theorem integrable_weight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b T : ℝ} {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ψ t.val • f t) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact hf.bdd_smul C (hψ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

/-- The literal canonical inclusion induced by the given dense embedding. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : V →L[ℝ] H) :
    H →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip j).comp (innerSL ℝ)

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : V →L[ℝ] H) (h : H) (v : V) :
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j h v = inner ℝ h (j v) := by
  rfl

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_injective {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : V →L[ℝ] H) (hdense : DenseRange j) : Function.Injective (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j) := by
  intro h₁ h₂ he
  apply (innerSL_inj (𝕜 := ℝ)).mp
  apply ContinuousLinearMap.ext
  have hforms := hdense.equalizer (innerSL ℝ h₁).continuous (innerSL ℝ h₂).continuous
    (funext fun v => congrArg (fun d : StrongDual ℝ V => d v) he)
  exact congrFun hforms

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.vector_distributional_identity {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : V →L[ℝ] H) {b T : ℝ} (p : PParabolic.Exponent)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → V} {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (z t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv φ t.val • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (z t)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val • d t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro φ hφ hc hs
  have hzi : Integrable (fun t => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (z t))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).integrable_comp (j.integrable_comp (hz.integrable p.q_one_lt.le))
  have hdi := hd.integrable p.dual.q_one_lt.le
  have h₁ := Wiener.Evolution.AbstractEnergy.integrable_weight hzi (hφ.continuous_deriv (by simp))
  have h₂ := Wiener.Evolution.AbstractEnergy.integrable_weight hdi hφ.continuous
  apply ContinuousLinearMap.ext
  intro v
  let E : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  change E (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv φ t.val • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (z t)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
    E (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val • d t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
  rw [map_neg, ← E.integral_comp_comm h₁, ← E.integral_comp_comm h₂]
  simpa only [E, ContinuousLinearMap.apply_apply, map_smul, smul_eq_mul,
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, mul_comm] using hweak v φ hφ hc hs

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.exists_dual_absolutelyContinuous_representative {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : V →L[ℝ] H) {b T : ℝ} (hbt : b < T) (p : PParabolic.Exponent)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → V} {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (j (z t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ U : ℝ → StrongDual ℝ V, AbsolutelyContinuousOnInterval U b T ∧
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (z t))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => U t.val) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, HasDerivAt U (d t) t.val) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        U t.val - U s.val = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hzi : Integrable (fun t => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (z t))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).integrable_comp (j.integrable_comp (hz.integrable p.q_one_lt.le))
  have hdi := hd.integrable p.dual.q_one_lt.le
  apply PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative hbt hzi hdi
  intro L φ hφ hc hs
  have h₁ := Wiener.Evolution.AbstractEnergy.integrable_weight hzi (hφ.continuous_deriv (by simp))
  have h₂ := Wiener.Evolution.AbstractEnergy.integrable_weight hdi hφ.continuous
  have he := congrArg L (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.vector_distributional_identity j p hz hd hweak φ hφ hc hs)
  rw [map_neg, ← L.integral_comp_comm h₁, ← L.integral_comp_comm h₂] at he
  simpa only [map_smul, smul_eq_mul, mul_comm] using he

end Wiener.Evolution.AbstractEnergy
end
