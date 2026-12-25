/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
public import PParabolic.Equation.Weak.Trace.LocalPath
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wiener.Necessity
open Evolution

/-- The SAME raw replacement used for weighted energy has the original
product order and original mass bound, including the genuine forcing integral. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.raw_source_order_and_mass {n : ℕ} (p : PParabolic.Exponent) (R b T : ℝ) (hbt : b < T)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (4*R)) b T)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hcont : ContinuousOn U (PParabolic.euclideanBall (4*R) ×ˢ univ))
    (hbound : ∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ PParabolic.euclideanBall (4*R) → |U y| ≤ M)
    (hf : MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (4*R)) b T))
    (hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (4*R)) b T, 0 ≤ f y)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (4*R)) b T V G)
    (hweak : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall (4*R)) b T V G)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))] (P.interior t : PParabolic.Space n → ℝ))
    (horder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R)),
      0 ≤ P.interior t x ∧ P.interior t x ≤ U (x,t)) :
    Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (4*R)) b T) ∧
    (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (4*R)) b T, 0 ≤ V (y.1,y.2.val) ∧ V (y.1,y.2.val) ≤ U y) ∧
    essSup (fun t : ℝ => ∫ x in PParabolic.euclideanBall (4*R), V (x,t)) (volume.restrict (Ioo b T)) ≤
      essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (4*R)) b T) := by
  let D := PParabolic.euclideanBall (n := n) (4*R)
  have ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall _
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hmem : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y ∈ D ×ˢ univ := by
    apply (Measure.ae_prod_iff_ae_ae (ho.measurableSet.prod MeasurableSet.univ)).mpr
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact Eventually.of_forall fun _ => ⟨hx,mem_univ _⟩
  have hU : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hm := hcont.aestronglyMeasurable (μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) (ho.measurableSet.prod MeasurableSet.univ)
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hm
  have hV := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hraw.value_memLp).aestronglyMeasurable
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,t.val) ∧ V (x,t.val) ≤ U (x,t) := by
    filter_upwards [hshare,horder] with t ht hto
    filter_upwards [ht,hto] with x hx hxo
    rwa [hx]
  have hlo := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun _ => 0)
    (fun y => V (y.1,y.2.val)) aestronglyMeasurable_const hV (hs.mono fun _ h => h.mono fun _ k => k.1)
  have hhi := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (fun y => V (y.1,y.2.val)) U
    hV hU (hs.mono fun _ h => h.mono fun _ k => k.2)
  have hm := PParabolic.Regularity.Internal.Necessity.raw_replacement_mass_bound n p R b T hbt U V G hcont hbound hweak (hlo.and hhi)
  exact ⟨hf.integrable (by simp),hlo.and hhi,hm.trans (le_add_of_nonneg_right (integral_nonneg_of_ae hf0))⟩
end Wiener.Necessity
