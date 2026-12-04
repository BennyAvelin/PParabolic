/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Order.Filter.Defs
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Geometry
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PParabolic.Equation.Weak.JointTest
import PParabolic.Regularity.Continuity.StrictBandEnergy.StrictSliceVectorBands
import Mathlib.Tactic
namespace Wiener
end Wiener


public section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Wiener

/-- Compare the two source cutoff-energy right sides and the two displayed bounds. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_k8_energy_rhs_comparison {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (m j : ℕ) (hjm : j ≤ m) (L0 S C Cdr1 : ℝ)
    (hL0 : 0 < L0) (hS : S = 8*(L0/(2:ℝ)^m)^(2-p.val)) (hC : 0 ≤ C)
    (a b : ℝ) (Z w : PParabolic.Space n × ℝ → ℝ) :
    let kj : ℝ := L0/(2:ℝ)^j
    let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 8}
    let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
    let F : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
      ((max (kj-w z) 0)^p.val * Z z^(p.val-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
        (max (kj-w z) 0)^2 * Z z^(p.val-1) *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
    ENNReal.ofReal Cdr1 * (∫⁻ z, F z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 a b) ≤
      ENNReal.ofReal Cdr1 * (∫⁻ z, F z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K16 a b) ∧
    kj^2 ≤ kj^p.val*S ∧
    C*(kj^p.val*S+kj^2) ≤ (2*C)*(kj^p.val*S) := by
  dsimp only
  constructor
  · have hInt :
        (∫⁻ z, ENNReal.ofReal
          ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
            (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < 8} a b) ≤
        (∫⁻ z, ENNReal.ofReal
          ((max (L0/(2:ℝ)^j-w z) 0)^p.val * Z z^(p.val-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
            (max (L0/(2:ℝ)^j-w z) 0)^2 * Z z^(p.val-1) *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < 16} a b) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod]
      apply lintegral_mono_set
      intro z hz
      refine ⟨?_,hz.2⟩
      intro i
      exact lt_trans (hz.1 i) (by norm_num : (8:ℝ)<16)
    simpa only [mul_comm] using (mul_le_mul_left hInt (ENNReal.ofReal Cdr1))
  · have hlevel := PParabolic.Regularity.Internal.dr64_level_scale_export p.val L0 hp hL0 j m hjm
    have hscale : (L0/(2:ℝ)^j)^2 ≤ (L0/(2:ℝ)^j)^p.val*S := by
      rw [hS]
      simpa [Real.rpow_natCast] using hlevel.2.2
    refine ⟨hscale,?_⟩
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hscale)]

end Wiener

namespace Wiener

/-- The local energy estimate on `K8` for the given cutoff and raw gradient. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_dr1_k8_fixed_cutoff {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Cdr1 : ℝ, 0 < Cdr1 ∧
    ∀ (S a b k : ℝ), 0 < S → 0 < a → a < S/16 → S/8 < b → b < S → 0 < k →
    ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U) →
    ∀ (w : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U w G →
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
    ∀ (Z : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L Z →
      (∀ z, 0 ≤ Z z ∧ Z z ≤ 1) →
      (∀ t ∈ Icc a b, tsupport (fun x : PParabolic.Space n => Z (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < 8}) →
      (∀ x, Z (x,a) = 0) →
      let K8 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 8}
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 a b, max (k-w z) 0 ≤ k) ∧
      (essSup (fun t => ∫⁻ x in K8,
        ENNReal.ofReal (Z (x,t)^p.val * (max (k-w (x,t)) 0)^2))
          (volume.restrict (Ioo a b)) +
       ∫⁻ z, ENNReal.ofReal (Z z^p.val * ‖if w z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 a b ≤
       ENNReal.ofReal Cdr1 * ∫⁻ z, ENNReal.ofReal
        ((max (k-w z) 0)^p.val * Z z^(p.val-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
          (max (k-w z) 0)^2 * Z z^(p.val-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure K8 a b) := by
  obtain ⟨C,hC,hDR1⟩ := PParabolic.Regularity.Internal.dr64_dr1_application_q_eq_p hn p hp
  refine ⟨C,hC,?_⟩
  intro S a b k hS ha ha16 hb8 hbS hk U hU hcontain w G hRaw hnon Z L hLip hZ hSupp hBottom
  have hab : a < b := by linarith
  have hsub : {x : PParabolic.Space n | ∀ i, |x i - (0:PParabolic.Space n) i| < 8} ×ˢ Ioo a b ⊆ U := by
    intro z hz
    apply hcontain
    refine ⟨?_,⟨lt_trans ha hz.2.1,lt_trans hz.2.2 hbS⟩⟩
    intro i
    have hi := hz.1 i
    simp only [Pi.zero_apply, sub_zero] at hi
    exact lt_trans hi (by norm_num : (8:ℝ)<16)
  have hfloor : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      {x : PParabolic.Space n | ∀ i, |x i - (0:PParabolic.Space n) i| < 8} a b, 0 ≤ w z := by
    have hSmall : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | ∀ i, |x i - (0:PParabolic.Space n) i| < 8} a b =
        volume.restrict ({x : PParabolic.Space n | ∀ i, |x i - (0:PParabolic.Space n) i| < 8} ×ˢ Ioo a b) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hBig : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S =
        volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hSmall]
    rw [hBig] at hnon
    apply hnon.filter_mono
    apply ae_mono
    apply Measure.restrict_mono _ le_rfl
    intro z hz
    refine ⟨?_,⟨lt_trans ha hz.2.1,lt_trans hz.2.2 hbS⟩⟩
    intro i
    have hi := hz.1 i
    simp only [Pi.zero_apply,sub_zero] at hi
    exact lt_trans hi (by norm_num : (8:ℝ)<16)
  have hSupp' : ∀ t ∈ Icc a b, tsupport (fun x : PParabolic.Space n => Z (x,t)) ⊆
      closure {x : PParabolic.Space n | ∀ i, |x i - (0:PParabolic.Space n) i| < 8} := by
    simpa only [Pi.zero_apply,sub_zero] using hSupp
  have h := hDR1 U hU w G hRaw (0:PParabolic.Space n) 8 a b k (by norm_num) hab hk
    hsub Z L hLip hZ hSupp' hBottom hfloor
  exact ⟨by simpa only [Pi.zero_apply,sub_zero] using h.1,
    by simpa only [Pi.zero_apply,sub_zero] using h.2.2.2⟩

end Wiener
