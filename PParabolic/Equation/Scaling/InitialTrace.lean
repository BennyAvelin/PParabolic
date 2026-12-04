/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Norms
public import PParabolic.Equation.Weak.TraceFilter
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! The actual essential initial L1 trace is preserved by affine normalization. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Scaling

/-- Positive time rescaling preserves the essential one-sided trace filter. -/
private theorem tendsto_affineTime_initialTrace (t0 : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1)
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T)) := by
  have hmaps : MapsTo (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T) (Ioo (0 : ℝ) 1) (Ioo t0 (t0+T)) := by
    intro s hs
    constructor
    · exact lt_add_of_pos_right t0 (mul_pos hT hs.1)
    · have hsT : T*s < T := by simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 hT
      change t0+T*s < t0+T
      linarith only [hsT]
  have hc : Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T) := by
    unfold PParabolic.Equation.LocalEnergy.Scaling.affineTime
    fun_prop
  have ht : Tendsto (PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T) (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝[Ioo t0 (t0+T)] t0) := by
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineTime, mul_zero, add_zero] using
      (hc.continuousAt (x := 0)).continuousWithinAt.tendsto_nhdsWithin hmaps
  have hae := Measure.tendsto_ae_map (PParabolic.Equation.Internal.LocalEnergy.Scaling.measurable_affineTime t0 T).aemeasurable
    (μ := (volume : Measure ℝ))
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_volume t0 hT,
    Measure.ae_ennreal_smul_measure_eq (by positivity)] at hae
  apply tendsto_inf.mpr
  constructor
  · exact ht.mono_left (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin 0 1)
  · exact hae.mono_left (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae 0 1)

/-- No trace path is introduced: this is the original raw L1 trace with its
essential time filter and the exact spatial/amplitude change of variables. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.initial_trace_affine {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (K : ℝ)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (htrace : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1 (volume.restrict D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T)) (𝓝 0)) :
    Tendsto (fun s => eLpNorm
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u (y,s)-K⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y)) 1
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) (𝓝 0) := by
  have he (s : ℝ) :
      eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u (y,s)-K⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y)) 1
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) =
      ‖K⁻¹‖ₑ * (ENNReal.ofReal ((R^n)⁻¹) *
        eLpNorm (fun x => u (x,PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T s)-u0 x) 1 (volume.restrict D)) := by
    have hfun :
        (fun y => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u (y,s)-K⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y)) =
        K⁻¹ • ((fun x => u (x,PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T s)-u0 x) ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime, mul_sub]
    rw [hfun, eLpNorm_const_smul, PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace x0 hR]
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
  have hh := ENNReal.Tendsto.const_mul (htrace.comp (Wiener.LocalEnergy.Scaling.tendsto_affineTime_initialTrace t0 hT))
    (Or.inr ENNReal.ofReal_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal ((R^n)⁻¹) ≠ ∞)
  have hhh := ENNReal.Tendsto.const_mul hh
    (Or.inr enorm_ne_top : ENNReal.ofReal ((R^n)⁻¹)*(0 : ℝ≥0∞) ≠ 0 ∨ ‖K⁻¹‖ₑ ≠ ∞)
  simp_rw [he]
  simpa only [Function.comp_apply, mul_zero] using hhh

end Wiener.LocalEnergy.Scaling
