/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.AffineSourcePaths
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

/-! Scalar affine shifts preserve the prescribed averaged L2 trace. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak

/-- Affine scalar changes of the value and time preserve a supplied forward
averaged L2 trace. The original slices need only be measurable almost everywhere. -/
private theorem averaged_l2_trace_timeAffine
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s T : ℝ} (hsT : s < T) (u : α × ℝ → ℝ) (g : α → ℝ)
    (hsm : ∀ᵐ t ∂volume.restrict (Ioo s T), AEStronglyMeasurable (fun x => u (x,t)) μ)
    (hg : MemLp g 2 μ)
    (havg : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-g x) 2 μ) (𝓝[>] 0) (𝓝 0))
    (a c F : ℝ) :
    MemLp (fun x => a*g x+c) 2 μ ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ t in Ioo s (s+h), eLpNorm
        (fun x => a*u (x,t)+c+F*(t-s)-(a*g x+c)) 2 μ) (𝓝[>] 0) (𝓝 0) := by
  let C : ℝ≥0∞ := eLpNorm (fun _ : α => (1:ℝ)) 2 μ
  have hC : C ≠ ⊤ := (memLp_const (μ := μ) (p := (2:ℝ≥0∞)) (1:ℝ)).eLpNorm_ne_top
  let A : ℝ → ℝ≥0∞ := fun h => ENNReal.ofReal h⁻¹ *
    ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-g x) 2 μ
  let B : ℝ → ℝ≥0∞ := fun h => ENNReal.ofReal (|F| *h)*C
  have hupper (h : ℝ) (hh : 0 < h) (hhT : h < T-s) :
      ENNReal.ofReal h⁻¹ * ∫⁻ t in Ioo s (s+h), eLpNorm
        (fun x => a*u (x,t)+c+F*(t-s)-(a*g x+c)) 2 μ ≤ ‖a‖ₑ*A h+B h := by
    have hsub : Ioo s (s+h) ⊆ Ioo s T := by
      intro t ht
      exact ⟨ht.1,by linarith only [ht.2,hhT]⟩
    have hpoint : ∀ᵐ t ∂volume.restrict (Ioo s (s+h)),
        eLpNorm (fun x => a*u (x,t)+c+F*(t-s)-(a*g x+c)) 2 μ ≤
          ‖a‖ₑ*eLpNorm (fun x => u (x,t)-g x) 2 μ+B h := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hsm,
        ae_restrict_mem measurableSet_Ioo] with t ht hmem
      have hdiff := (ht.sub hg.aestronglyMeasurable).const_smul a
      have heq : (fun x => a*u (x,t)+c+F*(t-s)-(a*g x+c)) =
          a • (fun x => u (x,t)-g x) + (fun _ : α => F*(t-s)) := by
        funext x
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      have hconst : eLpNorm (fun _ : α => F*(t-s)) 2 μ ≤ B h := by
        have heqconst : (fun _ : α => F*(t-s)) = (F*(t-s)) • (fun _ : α => (1:ℝ)) := by
          funext x
          simp only [Pi.smul_apply,smul_eq_mul,mul_one]
        rw [heqconst,eLpNorm_const_smul]
        change ‖F*(t-s)‖ₑ*C ≤ ENNReal.ofReal (|F| * h)*C
        apply mul_le_mul' _ le_rfl
        rw [Real.enorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        rw [abs_mul,abs_of_pos (sub_pos.mpr hmem.1)]
        exact mul_le_mul_of_nonneg_left (by linarith only [hmem.2]) (abs_nonneg F)
      calc
        _ = eLpNorm (a • (fun x => u (x,t)-g x) + (fun _ : α => F*(t-s))) 2 μ := by rw [heq]
        _ ≤ eLpNorm (a • (fun x => u (x,t)-g x)) 2 μ +
            eLpNorm (fun _ : α => F*(t-s)) 2 μ :=
          eLpNorm_add_le hdiff aestronglyMeasurable_const (by norm_num)
        _ ≤ ‖a‖ₑ*eLpNorm (fun x => u (x,t)-g x) 2 μ+B h := by
          rw [eLpNorm_const_smul]
          exact add_le_add le_rfl hconst
    have hi := lintegral_mono_ae hpoint
    rw [lintegral_add_right _ measurable_const,lintegral_const_mul' _ _ enorm_ne_top,
      lintegral_const,Measure.restrict_apply_univ] at hi
    have hm : ENNReal.ofReal h⁻¹*volume (Ioo s (s+h)) = 1 := by
      rw [Real.volume_Ioo,add_sub_cancel_left,← ENNReal.ofReal_mul (inv_pos.mpr hh).le,
        inv_mul_cancel₀ hh.ne',ENNReal.ofReal_one]
    calc
      _ ≤ ENNReal.ofReal h⁻¹*(‖a‖ₑ*(∫⁻ t in Ioo s (s+h),
          eLpNorm (fun x => u (x,t)-g x) 2 μ)+B h*volume (Ioo s (s+h))) :=
        mul_le_mul' le_rfl hi
      _ = ‖a‖ₑ*A h+B h*(ENNReal.ofReal h⁻¹*volume (Ioo s (s+h))) := by
        dsimp only [A]
        rw [mul_add]
        congr 1 <;> ac_rfl
      _ = ‖a‖ₑ*A h+B h := by rw [hm,mul_one]
  have hreal : Tendsto (fun h : ℝ => |F| *h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => |F|) (𝓝[>] 0) (𝓝 |F|)).mul
        (nhdsWithin_le_nhds : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0))
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have hl := ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0 |>.comp hreal)
      (Or.inr hC)
    simpa only [B,Function.comp_apply,ENNReal.ofReal_zero,zero_mul] using hl
  have hA : Tendsto (fun h => ‖a‖ₑ*A h) (𝓝[>] 0) (𝓝 0) := by
    have hl := ENNReal.Tendsto.const_mul havg (Or.inr (show ‖a‖ₑ ≠ ⊤ from enorm_ne_top))
    simpa only [mul_zero] using hl
  have hsum : Tendsto (fun h => ‖a‖ₑ*A h+B h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add] using hA.add hB
  refine ⟨(hg.const_smul a).add (memLp_const c),?_⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hsum ε hε,Ioo_mem_nhdsGT (sub_pos.mpr hsT)] with h hh hsmall
  exact (hupper h hsmall.1 hsmall.2).trans hh


/-- The prescribed good bottom passes to both literal source transforms,
including the added scalar forcing clock. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_initial_traces {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) {s H : ℝ} (hH : 0 < H)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s (s+H) u G) (m M F : ℝ)
    (hgood : MemLp (fun x => u (x,s)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2
          (PParabolic.FunctionSpaces.spatialMeasure D)) (𝓝[>] 0) (𝓝 0)) :
    (MemLp (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s (x,s)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm
          (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s (x,t)-PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s (x,s)) 2
          (PParabolic.FunctionSpaces.spatialMeasure D)) (𝓝[>] 0) (𝓝 0)) ∧
    (MemLp (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s (x,s)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm
          (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s (x,t)-PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s (x,s)) 2
          (PParabolic.FunctionSpaces.spatialMeasure D)) (𝓝[>] 0) (𝓝 0)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hsm : ∀ᵐ t ∂volume.restrict (Ioo s (s+H)),
      AEStronglyMeasurable (fun x => u (x,t)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp).mono (fun _ ht => ht.aestronglyMeasurable)
  have hs := Wiener.LocalEnergy.Weak.averaged_l2_trace_timeAffine (PParabolic.FunctionSpaces.spatialMeasure D) (lt_add_of_pos_right s hH)
    u (fun x => u (x,s)) hsm hgood.1 hgood.2 1 (-m) F
  have hc := Wiener.LocalEnergy.Weak.averaged_l2_trace_timeAffine (PParabolic.FunctionSpaces.spatialMeasure D) (lt_add_of_pos_right s hH)
    u (fun x => u (x,s)) hsm hgood.1 hgood.2 (-1) M F
  constructor
  · constructor
    · apply hs.1.ae_eq
      exact Eventually.of_forall fun x => by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift]; ring
    · apply hs.2.congr'
      refine Eventually.of_forall fun h => congrArg (fun q : ℝ≥0∞ => ENNReal.ofReal h⁻¹*q) ?_
      apply lintegral_congr_ae
      exact Eventually.of_forall fun t => eLpNorm_congr_ae (Eventually.of_forall fun x => by
        dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift]
        ring)
  · constructor
    · apply hc.1.ae_eq
      exact Eventually.of_forall fun x => by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement]; ring
    · apply hc.2.congr'
      refine Eventually.of_forall fun h => congrArg (fun q : ℝ≥0∞ => ENNReal.ofReal h⁻¹*q) ?_
      apply lintegral_congr_ae
      exact Eventually.of_forall fun t => eLpNorm_congr_ae (Eventually.of_forall fun x => by
        dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement]
        ring)

end Wiener.LocalEnergy.Weak
