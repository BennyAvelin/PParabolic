/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Scalar reaction energy on actual L2 value classes. -/
module

public import PParabolic.Equation.Operator.Reaction.ReactionPrimitive
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace Wiener
end Wiener
namespace Wiener.IsBoundedNonincreasingReaction
end Wiener.IsBoundedNonincreasingReaction


/-! Integrability, quantitative continuity, and midpoint concavity of the reaction energy. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

/-- Finite-measure Cauchy--Schwarz for the absolute integral of an L2 representative. -/
theorem _root_.PParabolic.Equation.Internal.integral_abs_le_measure_rpow_mul_norm_toLp
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} (hu : MemLp u 2 μ) :
    (∫ x, |u x| ∂μ) ≤ (μ Set.univ).toReal ^ (1 / 2 : ℝ) * ‖hu.toLp u‖ := by
  have hcompare : eLpNorm u 1 μ ≤ eLpNorm u 2 μ * μ Set.univ ^ (1 / 2 : ℝ) := by
    convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hu.aestronglyMeasurable using 1
    norm_num
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hu.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (measure_ne_top μ Set.univ))) hcompare
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  rw [Lp.norm_toLp, mul_comm]
  simpa only [Real.norm_eq_abs, eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hu.aestronglyMeasurable] using hreal

/-- The literal primitive is integrable for every actual L2 value. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {u : PParabolic.Space n → ℝ} (hu : MemLp u 2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    Integrable (fun x => PParabolic.Equation.Internal.reactionPrimitive f x (u x)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  refine ((hu.integrable (by norm_num)).norm.const_mul |M|).mono'
    ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_comp_aestronglyMeasurable (hf := hf) hu.aestronglyMeasurable)) ?_
  filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_primitive_abs_le (hf := hf))] with x hx
  exact (hx (u x)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg (u x)))

/-- The integral primitive has the finite-measure L2 growth bound. -/
private theorem IsBoundedNonincreasingReaction.abs_integral_primitive_le {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {u : PParabolic.Space n → ℝ} (hu : MemLp u 2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    |∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (u x) ∂PParabolic.FunctionSpaces.spatialMeasure D| ≤
      |M| * (PParabolic.FunctionSpaces.spatialMeasure D Set.univ).toReal ^ (1 / 2 : ℝ) * ‖hu.toLp u‖ := by
  have hiu := hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  calc
    |∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (u x) ∂PParabolic.FunctionSpaces.spatialMeasure D| ≤
        ∫ x, ‖PParabolic.Equation.Internal.reactionPrimitive f x (u x)‖ ∂PParabolic.FunctionSpaces.spatialMeasure D :=
      by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := PParabolic.FunctionSpaces.spatialMeasure D)
          (fun x => PParabolic.Equation.Internal.reactionPrimitive f x (u x))
    _ ≤ ∫ x, |M| * |u x| ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_mono_ae ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) hu)).norm (hiu.norm.const_mul |M|)
      filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_primitive_abs_le (hf := hf))] with x hx
      exact (hx (u x)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg (u x)))
    _ = |M| * ∫ x, |u x| ∂PParabolic.FunctionSpaces.spatialMeasure D := integral_const_mul _ _
    _ ≤ |M| * ((PParabolic.FunctionSpaces.spatialMeasure D Set.univ).toReal ^ (1 / 2 : ℝ) * ‖hu.toLp u‖) :=
      mul_le_mul_of_nonneg_left (PParabolic.Equation.Internal.integral_abs_le_measure_rpow_mul_norm_toLp hu) (abs_nonneg M)
    _ = _ := (mul_assoc _ _ _).symm

/-- The reaction primitive integral is Lipschitz in the actual L2 representatives. -/
private theorem IsBoundedNonincreasingReaction.abs_integral_primitive_sub_le {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {u v : PParabolic.Space n → ℝ} (hu : MemLp u 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hv : MemLp v 2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    |(∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (u x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (v x) ∂PParabolic.FunctionSpaces.spatialMeasure D| ≤
      |M| * (PParabolic.FunctionSpaces.spatialMeasure D Set.univ).toReal ^ (1 / 2 : ℝ) *
        ‖(hu.sub hv).toLp (fun x => u x - v x)‖ := by
  rw [← integral_sub ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) hu)) ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) hv))]
  have hiuv := (hu.sub hv).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  calc
    |∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (u x) - PParabolic.Equation.Internal.reactionPrimitive f x (v x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D| ≤
        ∫ x, ‖PParabolic.Equation.Internal.reactionPrimitive f x (u x) - PParabolic.Equation.Internal.reactionPrimitive f x (v x)‖
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := PParabolic.FunctionSpaces.spatialMeasure D) (fun x => PParabolic.Equation.Internal.reactionPrimitive f x (u x) - PParabolic.Equation.Internal.reactionPrimitive f x (v x))
    _ ≤ ∫ x, |M| * |u x - v x| ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_mono_ae (((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) hu)).sub
        ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) hv))).norm (hiuv.norm.const_mul |M|)
      filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_primitive_lipschitz (hf := hf))] with x hx
      exact (hx (u x) (v x)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg _))
    _ = |M| * ∫ x, |u x - v x| ∂PParabolic.FunctionSpaces.spatialMeasure D := integral_const_mul _ _
    _ ≤ |M| * ((PParabolic.FunctionSpaces.spatialMeasure D Set.univ).toReal ^ (1 / 2 : ℝ) *
        ‖(hu.sub hv).toLp (fun x => u x - v x)‖) :=
      mul_le_mul_of_nonneg_left (PParabolic.Equation.Internal.integral_abs_le_measure_rpow_mul_norm_toLp (hu.sub hv))
        (abs_nonneg M)
    _ = _ := (mul_assoc _ _ _).symm

/-- Concavity passes to the actual integrable primitive midpoint. -/
private theorem IsBoundedNonincreasingReaction.integral_primitive_midpoint_concave {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    {u v : PParabolic.Space n → ℝ} (hu : MemLp u 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hv : MemLp v 2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ((∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (u x) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
        ∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (v x) ∂PParabolic.FunctionSpaces.spatialMeasure D) / 2 ≤
      ∫ x, PParabolic.Equation.Internal.reactionPrimitive f x ((u x + v x) / 2) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  have hmid : MemLp (fun x => (u x + v x) / 2) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply ((hu.add hv).const_smul (2 : ℝ)⁻¹).ae_eq
    exact ae_of_all _ fun x => by
      change (2 : ℝ)⁻¹ * (u x + v x) = (u x + v x) / 2
      exact (div_eq_inv_mul _ _).symm
  have him := (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) hmid)
  have hib := (((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) hu)).add ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) hv))).div_const (2 : ℝ)
  rw [← integral_add ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) hu)) ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_integrable (hf := hf) hv)),
    ← integral_div]
  apply integral_mono_ae hib him
  filter_upwards [(PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_primitive_concaveOn (hf := hf))] with x hx
  have h := hx.2 (Set.mem_univ (u x)) (Set.mem_univ (v x))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simpa only [smul_eq_mul, Pi.div_apply, Pi.add_apply, div_eq_mul_inv, add_mul, one_mul,
    mul_comm (2 : ℝ)⁻¹] using h

/-- The spatial primitive energy evaluated on the actual L2 class representative. -/
noncomputable def _root_.PParabolic.Equation.Internal.reactionEnergy {n : ℕ} {D : Set (PParabolic.Space n)}
    (f : PParabolic.Space n → ℝ → ℝ) (u : PParabolic.FunctionSpaces.ValueLp D) : ℝ :=
  ∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (u x) ∂PParabolic.FunctionSpaces.spatialMeasure D

/-- Actual value classes obey the same quantitative growth bound. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.reactionEnergy_abs_le {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    (u : PParabolic.FunctionSpaces.ValueLp D) :
    |PParabolic.Equation.Internal.reactionEnergy f u| ≤ |M| * (PParabolic.FunctionSpaces.spatialMeasure D Set.univ).toReal ^ (1 / 2 : ℝ) * ‖u‖ := by
  simpa only [PParabolic.Equation.Internal.reactionEnergy, Lp.toLp_coeFn] using (Wiener.IsBoundedNonincreasingReaction.abs_integral_primitive_le (hf := hf) (Lp.memLp u))

/-- Quantitative continuity on actual L2 classes, independent of representatives. -/
private theorem IsBoundedNonincreasingReaction.reactionEnergy_abs_sub_le {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    (u v : PParabolic.FunctionSpaces.ValueLp D) :
    |PParabolic.Equation.Internal.reactionEnergy f u - PParabolic.Equation.Internal.reactionEnergy f v| ≤
      |M| * (PParabolic.FunctionSpaces.spatialMeasure D Set.univ).toReal ^ (1 / 2 : ℝ) * ‖u - v‖ := by
  have heq : ((Lp.memLp u).sub (Lp.memLp v)).toLp (fun x => u x - v x) = u - v := by
    apply Lp.ext
    exact ((Lp.memLp u).sub (Lp.memLp v)).coeFn_toLp.trans (Lp.coeFn_sub u v).symm
  simpa only [PParabolic.Equation.Internal.reactionEnergy, heq] using (Wiener.IsBoundedNonincreasingReaction.abs_integral_primitive_sub_le (hf := hf) (Lp.memLp u) (Lp.memLp v))

/-- The actual reaction energy is Lipschitz on the value space. -/
private theorem IsBoundedNonincreasingReaction.reactionEnergy_lipschitzWith {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    LipschitzWith ⟨|M| * (PParabolic.FunctionSpaces.spatialMeasure D Set.univ).toReal ^ (1 / 2 : ℝ),
      mul_nonneg (abs_nonneg M) (Real.rpow_nonneg ENNReal.toReal_nonneg _)⟩ (PParabolic.Equation.Internal.reactionEnergy f : PParabolic.FunctionSpaces.ValueLp D → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk] using! (Wiener.IsBoundedNonincreasingReaction.reactionEnergy_abs_sub_le (hf := hf) u v)

/-- Strong L2 convergence preserves the reaction energy. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.reactionEnergy_continuous {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    Continuous (PParabolic.Equation.Internal.reactionEnergy f : PParabolic.FunctionSpaces.ValueLp D → ℝ) :=
  (Wiener.IsBoundedNonincreasingReaction.reactionEnergy_lipschitzWith (hf := hf)).continuous

/-- Midpoint concavity for the canonical L2 midpoint. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.reactionEnergy_midpoint_concave {n : ℕ}
    {D : Set (PParabolic.Space n)} [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    (u v : PParabolic.FunctionSpaces.ValueLp D) :
    (PParabolic.Equation.Internal.reactionEnergy f u + PParabolic.Equation.Internal.reactionEnergy f v) / 2 ≤
      PParabolic.Equation.Internal.reactionEnergy f ((2 : ℝ)⁻¹ • (u + v)) := by
  have hae : (((2 : ℝ)⁻¹ • (u + v) : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => (u x + v x) / 2) := by
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (u + v), Lp.coeFn_add u v] with x hx hy
    rw [hx, Pi.smul_apply, hy, Pi.add_apply]
    exact (div_eq_inv_mul _ _).symm
  have heq : PParabolic.Equation.Internal.reactionEnergy f ((2 : ℝ)⁻¹ • (u + v)) =
      ∫ x, PParabolic.Equation.Internal.reactionPrimitive f x ((u x + v x) / 2) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
    integral_congr_ae ((PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.primitive_comp_congr_ae (_hf := hf) hae))
  rw [heq]
  exact (Wiener.IsBoundedNonincreasingReaction.integral_primitive_midpoint_concave (hf := hf) (Lp.memLp u) (Lp.memLp v))

end Wiener
