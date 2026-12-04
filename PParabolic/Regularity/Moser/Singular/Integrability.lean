/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.EnergySlices
public import PParabolic.Regularity.Power.CutoffMeasurability
import PParabolic.Equation.Weak.Basic.Restriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! Integrability of singular power testing from original local data. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Moser.Singular
open Wiener.LocalEnergy.Power

/-- Actual source integrability, with the solution height used only in a
proved slice-energy bound. There is no supplied weighted energy estimate,
full energy witness, time derivative or nonlinear test. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.source_power_integrability {n : ℕ} {p : PParabolic.Exponent}
    {D U : Set (PParabolic.Space n)} {b T a c eps M : ℝ}
    {v phi : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hp : p.val ≤ 2)
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (hU : IsOpen U) (hc : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (hba : b < a) (hac : a < c) (hcT : c < T) (heps : 0 < eps)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (hphi : ContDiffOn ℝ 1 phi (univ ×ˢ Ioo a c))
    (hphi01 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, 0 ≤ phi y ∧ phi y ≤ 1)
    (hR : (∫⁻ y, ENNReal.ofReal (v y ^ (1 + eps) *
      (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≠ ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧
      Integrable (fun y => v y ^ (1+eps) * phi y ^ p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ∧
      Integrable (fun t => ∫ x in U, v (x,t) ^ (1+eps) * phi (x,t) ^ p.val)
        (volume.restrict (Ioo a c)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a c),
        0 ≤ (∫ x in U, v (x,t) ^ (1+eps) * phi (x,t) ^ p.val) ∧
        ‖∫ x in U, v (x,t) ^ (1+eps) * phi (x,t) ^ p.val‖ ≤ B) ∧
      Integrable (fun y => v y ^ (eps-1) * ‖g y‖ ^ p.val * phi y ^ p.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ∧
      Integrable (fun y => v y ^ (1+eps) *
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ∧
      MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ∧
      Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) := by
  have he := h.toHasLocalEnergy.localEnergy U hU hc hUD a c hba hac hcT
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)
  have hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c, 1 ≤ v y ∧ v y ≤ M := ae_mono hm hrange
  obtain ⟨hpm, hdpm, hdtpm⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.cutoff_aestronglyMeasurable hU.measurableSet hphi
  have heps' : 0 < 2 + eps - p.val := by linarith only [hp, heps]
  have hexp : p.val - 1 + (2 + eps - p.val) = 1 + eps := by ring
  have hR' : (∫⁻ y, ENNReal.ofReal (v y ^ (p.val - 1 + (2 + eps - p.val)) *
      (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c) ≠ ⊤ := by
    simpa only [hexp] using hR
  obtain ⟨hRi, hdpi, hdtpi⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_cutoff_of_finite_power_rhs p heps'
    he.value_memLp.aestronglyMeasurable hdpm hdtpm (hr.mono (fun _ hy => hy.1)) hR'
  rw [hexp] at hRi
  have hGi := PParabolic.Regularity.Internal.LocalEnergy.Power.integrable_power_gradient p (eps := eps) he.value_memLp.aestronglyMeasurable
    he.gradient_memLp hpm (hr.mono (fun _ hy => hy.1)) (hr.mono (fun _ hy => hy.2))
    (hphi01.mono (fun _ hy => hy.1)) (hphi01.mono (fun _ hy => hy.2))
  let mu : Measure (PParabolic.Space n) := volume.restrict U
  let nu : Measure ℝ := volume.restrict (Ioo a c)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨hprod, hslice, hsliceb⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.power_energy_slices (μ := mu) (ν := nu) p (eps := eps)
    he.value_memLp.aestronglyMeasurable hpm hr hphi01
  refine ⟨max 1 (M ^ (1+eps)) * mu.real univ,
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) ENNReal.toReal_nonneg,
    hprod, hslice, hsliceb, hGi, hRi, hdpi, hdtpi⟩

end Wiener.LocalEnergy.Moser.Singular
