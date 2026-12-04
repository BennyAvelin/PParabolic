/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Lp membership, seminorms and joint measurability under the literal affine maps. -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Wiener.LocalEnergy.Scaling

private theorem memLp_smul_iff {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ∞) (f : α → E) (q : ℝ≥0∞) :
    MemLp f q (c • μ) ↔ MemLp f q μ := by
  constructor
  · intro h
    have hi := h.smul_measure (ENNReal.inv_ne_top.mpr hc)
    simpa only [smul_smul, ENNReal.inv_mul_cancel hc hct, one_smul] using hi
  · exact fun h => h.smul_measure hct

private theorem aestronglyMeasurable_smul_iff {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] {μ : Measure α} {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ∞)
    (f : α → E) : AEStronglyMeasurable f (c • μ) ↔ AEStronglyMeasurable f μ := by
  constructor
  · intro h
    have hi := h.smul_measure c⁻¹
    simpa only [smul_smul, ENNReal.inv_mul_cancel hc hct, one_smul] using hi
  · exact fun h => h.smul_measure c

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n))
    (f : PParabolic.Space n → E) (q : ℝ≥0∞) :
    MemLp (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) q (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) ↔
      MemLp f q (volume.restrict D) := by
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv x0 hR).memLp_map_measure_iff
    (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) (g := f) (p := q)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceEquiv, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict x0 hR] at hm
  exact hm.symm.trans (Wiener.LocalEnergy.Scaling.memLp_smul_iff (by positivity) ENNReal.ofReal_ne_top f q)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n))
    (f : PParabolic.Space n → E) (q : ℝ≥0∞) :
    eLpNorm (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) q (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) =
      ENNReal.ofReal ((R ^ n)⁻¹) ^ (1 / q.toReal) * eLpNorm f q (volume.restrict D) := by
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv x0 hR).measurableEmbedding.eLpNorm_map_measure
    (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) (g := f) (p := q)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceEquiv, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict x0 hR] at hm
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity)] at hm
  simpa only [ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using hm.symm

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpaceTime_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (D : Set (PParabolic.Space n)) (I : Set ℝ) (f : PParabolic.Space n × ℝ → E) (q : ℝ≥0∞) :
    MemLp (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T) q
      ((volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) ↔
      MemLp f q ((volume.restrict D).prod (volume.restrict I)) := by
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv x0 t0 hR hT).memLp_map_measure_iff
    (μ := (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) (g := f) (p := q)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict x0 t0 hR hT] at hm
  exact hm.symm.trans (Wiener.LocalEnergy.Scaling.memLp_smul_iff (by positivity) ENNReal.ofReal_ne_top f q)

private theorem eLpNorm_affineSpaceTime {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (D : Set (PParabolic.Space n)) (I : Set ℝ) (f : PParabolic.Space n × ℝ → E) (q : ℝ≥0∞) :
    eLpNorm (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T) q
      ((volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) =
      ENNReal.ofReal ((R ^ n * T)⁻¹) ^ (1 / q.toReal) *
        eLpNorm f q ((volume.restrict D).prod (volume.restrict I)) := by
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv x0 t0 hR hT).measurableEmbedding.eLpNorm_map_measure
    (μ := (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) (g := f) (p := q)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict x0 t0 hR hT] at hm
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity)] at hm
  simpa only [ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using hm.symm

private theorem aestronglyMeasurable_affineSpace_iff {n : ℕ} {E : Type*} [TopologicalSpace E]
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n)) (f : PParabolic.Space n → E) :
    AEStronglyMeasurable (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) ↔
      AEStronglyMeasurable f (volume.restrict D) := by
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceEquiv x0 hR).measurableEmbedding.aestronglyMeasurable_map_iff
    (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) (g := f)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceEquiv, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict x0 hR] at hm
  exact hm.symm.trans (aestronglyMeasurable_smul_iff (by positivity) ENNReal.ofReal_ne_top f)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.aestronglyMeasurable_affineSpaceTime_iff {n : ℕ} {E : Type*} [TopologicalSpace E]
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (D : Set (PParabolic.Space n)) (I : Set ℝ) (f : PParabolic.Space n × ℝ → E) :
    AEStronglyMeasurable (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T)
      ((volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) ↔
      AEStronglyMeasurable f ((volume.restrict D).prod (volume.restrict I)) := by
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv x0 t0 hR hT).measurableEmbedding.aestronglyMeasurable_map_iff
    (μ := (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)).prod
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' I))) (g := f)
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv, PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict x0 t0 hR hT] at hm
  exact hm.symm.trans (Wiener.LocalEnergy.Scaling.aestronglyMeasurable_smul_iff (by positivity) ENNReal.ofReal_ne_top f)

end Wiener.LocalEnergy.Scaling
