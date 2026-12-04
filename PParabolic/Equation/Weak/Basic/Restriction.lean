/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Profiles
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
import Mathlib.MeasureTheory.Integral.IntegrableOn
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn
namespace Wiener.LocalEnergy.Weak.HasLocalEnergy
end Wiener.LocalEnergy.Weak.HasLocalEnergy
namespace Wiener.LocalEnergy.Weak.IsLocalWeakSolution
end Wiener.LocalEnergy.Weak.IsLocalWeakSolution
namespace Wiener.LocalEnergy.Weak.IsLocalWeakSubsolution
end Wiener.LocalEnergy.Weak.IsLocalWeakSubsolution


/-! Restriction and raw representative invariance of literal local weak data. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Weak

/-- Cylinder restriction is monotone in both spatial and temporal regions. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono {n : ℕ} {D U : Set (PParabolic.Space n)} {b T a c : ℝ}
    (hUD : U ⊆ D) (ht : Ioo a c ⊆ Ioo b T) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
  Measure.prod_mono (Measure.restrict_mono hUD le_rfl) (Measure.restrict_mono ht le_rfl)

/-- Full raw membership restricts without imposing boundary values. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict {n : ℕ} {p : PParabolic.Exponent} {D U : Set (PParabolic.Space n)}
    {b T a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) (hUD : U ⊆ D) (ht : Ioo a c ⊆ Ioo b T) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p U a c V G where
  value_memLp := h.value_memLp.mono_measure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hUD ht)
  gradient_memLp := h.gradient_memLp.mono_measure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hUD ht)
  weakGradient := by
    filter_upwards [ae_mono (Measure.restrict_mono ht le_rfl) h.weakGradient] with t hwt
    exact PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hUD hwt

/-- Product-AE changes preserve full raw energy membership and its gradient. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T : ℝ} {V W : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    (hv : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] W) (hg : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] H) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T W H where
  value_memLp := h.value_memLp.ae_eq hv
  gradient_memLp := h.gradient_memLp.ae_eq hg
  weakGradient := by
    filter_upwards [h.weakGradient, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hv, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hg]
      with t ht hvt hgt
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := ht) hvt)
    intro i
    filter_upwards [hgt] with x hx
    exact congrArg (fun z : PParabolic.HilbertVec n => z i) hx

/-- Local raw membership restricts to arbitrary spatial/time subcylinders. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy.restrict {n : ℕ} {p : PParabolic.Exponent} {D U : Set (PParabolic.Space n)}
    {b T a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G) (hUD : U ⊆ D) (hba : b ≤ a) (hcT : c ≤ T) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p U a c V G where
  value_aestronglyMeasurable := h.value_aestronglyMeasurable.mono_measure
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hUD (fun _ ht => ⟨hba.trans_lt ht.1, ht.2.trans_le hcT⟩))
  gradient_aestronglyMeasurable := h.gradient_aestronglyMeasurable.mono_measure
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hUD (fun _ ht => ⟨hba.trans_lt ht.1, ht.2.trans_le hcT⟩))
  localEnergy := fun W hW hc hWU d e had hde hec =>
    h.localEnergy W hW hc (hWU.trans hUD) d e (hba.trans_lt had) hde (hec.trans_le hcT)

/-- Local membership is invariant under product-AE representative changes. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy.congr_ae {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T : ℝ} {V W : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G)
    (hv : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] W) (hg : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] H) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T W H where
  value_aestronglyMeasurable := h.value_aestronglyMeasurable.congr hv
  gradient_aestronglyMeasurable := h.gradient_aestronglyMeasurable.congr hg
  localEnergy := by
    intro U hU hc hUD a c hba hac hcT
    have hm := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (h.localEnergy U hU hc hUD a c hba hac hcT))
      (ae_mono hm hv) (ae_mono hm hg))

/-- Outside a test's topological support both physical derivatives vanish. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport {n : ℕ} (p : PParabolic.Exponent)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Space n × ℝ → ℝ) {y : PParabolic.Space n × ℝ} (hy : y ∉ tsupport φ) :
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y = 0 := by
  have hd := fderiv_of_notMem_tsupport ℝ hy
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y = 0 := by
    apply PiLp.ext
    intro i
    simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hd, zero_apply,
      PParabolic.HilbertVec.ofVec, PiLp.toLp_apply, PiLp.zero_apply]
  simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd, zero_apply,
    mul_zero, hg, inner_zero_right, add_zero]

/-- Compactly supported test integrals agree on every surrounding cylinder. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral {n : ℕ} (p : PParabolic.Exponent)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {D : Set (PParabolic.Space n)} {b T : ℝ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder D b T) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y ∂(volume.prod volume) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V G φ (fun hm => hy (hφ hm))

/-- Literal weak solutions restrict to spatial/time subcylinders. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict {n : ℕ} {p : PParabolic.Exponent} {D U : Set (PParabolic.Space n)}
    {b T a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G) (hUD : U ⊆ D) (hba : b ≤ a) (hcT : c ≤ T) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p U a c V G where
  toHasLocalEnergy := h.toHasLocalEnergy.restrict hUD hba hcT
  equation := by
    intro φ
    have hs : tsupport (φ : PParabolic.Space n × ℝ → ℝ) ⊆ PParabolic.spaceTimeCylinder D b T := fun y hy =>
      let hm := φ.property.2.2 hy
      ⟨hUD hm.1, hba.trans_lt hm.2.1, hm.2.2.trans_le hcT⟩
    let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hs⟩
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p V G φ.property.2.2,
      ← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p V G hs]
    exact h.equation ψ

/-- Literal weak subsolutions restrict without any upper-time vanishing premise. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.restrict {n : ℕ} {p : PParabolic.Exponent} {D U : Set (PParabolic.Space n)}
    {b T a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G) (hUD : U ⊆ D) (hba : b ≤ a) (hcT : c ≤ T) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p U a c V G where
  toHasLocalEnergy := h.toHasLocalEnergy.restrict hUD hba hcT
  inequality := by
    intro φ hφ
    have hs : tsupport (φ : PParabolic.Space n × ℝ → ℝ) ⊆ PParabolic.spaceTimeCylinder D b T := fun y hy =>
      let hm := φ.property.2.2 hy
      ⟨hUD hm.1, hba.trans_lt hm.2.1, hm.2.2.trans_le hcT⟩
    let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hs⟩
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p V G φ.property.2.2,
      ← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p V G hs]
    exact h.inequality ψ hφ

/-- Product-AE raw changes preserve the literal solution equation. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.congr_ae {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T : ℝ} {V W : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G)
    (hv : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] W) (hg : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] H) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T W H where
  toHasLocalEnergy := h.toHasLocalEnergy.congr_ae hv hg
  equation := by
    intro φ
    rw [← h.equation φ]
    apply integral_congr_ae
    filter_upwards [hv, hg] with y hy hgy
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy, hgy]

/-- Product-AE raw changes preserve the literal subsolution inequality. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.congr_ae {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T : ℝ} {V W : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (hv : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] W) (hg : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] H) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T W H where
  toHasLocalEnergy := h.toHasLocalEnergy.congr_ae hv hg
  inequality := by
    intro φ hφ
    have hi : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      apply integral_congr_ae
      filter_upwards [hv, hg] with y hy hgy
      rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy, hgy]
    rw [hi]
    exact h.inequality φ hφ

end Wiener.LocalEnergy.Weak
