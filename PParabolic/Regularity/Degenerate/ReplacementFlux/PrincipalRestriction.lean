/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.ProductSupport
public import PParabolic.Analysis.Exponent
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution

/-- Restrict the actual nonnegative cutoff principal density to its unit
region, deriving bare weighted-gradient membership from cutoff membership. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.restrict_power_principal {n : ℕ} (p : PParabolic.Exponent)
    {D B : Set (PParabolic.Space n)} (hB : MeasurableSet B) (hBD : B ⊆ D) (b T beta gamma : ℝ)
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (g : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hn : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ v y)
    (chi : PParabolic.Space n → ℝ) (hchi : ∀ x, 0 ≤ chi x)
    (hone : ∀ x ∈ B, chi x = 1)
    (hi : Integrable (fun y => (y.2.val-b)^gamma*(v y)^(beta-1)*‖g y‖^p.val*(chi y.1)^p.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    Integrable (fun y => (v y)^(beta-1)*‖g y‖^p.val*(y.2.val-b)^gamma) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
    (∫ y, (v y)^(beta-1)*‖g y‖^p.val*(y.2.val-b)^gamma ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ≤
      (∫ y, (y.2.val-b)^gamma*(v y)^(beta-1)*‖g y‖^p.val*(chi y.1)^p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  have hle : PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T ≤ PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
    Measure.prod_mono (Measure.restrict_mono hBD le_rfl) le_rfl
  have he : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^gamma*(v y)^(beta-1)*‖g y‖^p.val*(chi y.1)^p.val)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T] (fun y => (v y)^(beta-1)*‖g y‖^p.val*(y.2.val-b)^gamma) := by
    have hm : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T, y.1 ∈ B :=
      (Measure.ae_prod_iff_ae_ae (hB.preimage measurable_fst)).mpr
        ((ae_restrict_mem hB).mono fun _ hx => ae_of_all _ (fun _ => hx))
    filter_upwards [hm] with y hy
    rw [hone y.1 hy,Real.one_rpow,mul_one]
    ring
  refine ⟨(hi.mono_measure hle).congr he,?_⟩
  rw [← integral_congr_ae he]
  apply integral_mono_measure hle _ hi
  filter_upwards [hn] with y hy
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (sub_nonneg.mpr y.2.property.1.le) _)
    (Real.rpow_nonneg hy _)) (Real.rpow_nonneg (norm_nonneg _) _))
    (Real.rpow_nonneg (hchi y.1) _)
end Wiener.Necessity
