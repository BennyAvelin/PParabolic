/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.Geometry.EuclideanBall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exteriorWave {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R : {r : ℝ // 0 < r}) (b : ℝ) (T : {T : ℝ // b < T})
    (z : {z : PParabolic.Space n × ℝ // R.val < PParabolic.spatialLength z.1 ∧ z.2 ∈ Ioo b T.val}) : ℝ :=
  min a.val (a.val * (max 0 (R.val+1+((p.val.val-1)/(p.val.val-2))^(p.val.val-1)*
    a.val^(p.val.val-2)*(z.val.2-b)-PParabolic.spatialLength z.val.1))^((p.val.val-1)/(p.val.val-2)))

/-- Exponents governing the exterior wave's transition flux. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities (p : {p : PParabolic.Exponent // 2 < p.val}) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    1 < q ∧ q - 1 = 1 / (p.val.val - 2) ∧ (q - 1) * (p.val.val - 1) = q := by
  have hp : 0 < p.val.val - 2 := sub_pos.mpr p.property
  dsimp only
  refine ⟨(lt_div_iff₀ hp).mpr (by linarith), ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

private theorem clipped_power_eq_transition {a q y : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hy : y ∈ Ioo 0 1) : min a (a * (max 0 y) ^ q) = a * y ^ q := by
  rw [max_eq_right hy.1.le, min_eq_right]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left (Real.rpow_lt_one hy.1.le hy.2 hq).le ha.le)

private theorem clipped_power_hasDerivAt {a q t f' : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hq : 0 < q) (hf : HasDerivAt f f' t) (ht : f t ∈ Ioo 0 1) :
    HasDerivAt (fun u => min a (a * (max 0 (f u)) ^ q))
      (a * (f' * q * (f t) ^ (q - 1))) t := by
  have hd := (hf.rpow_const (p := q) (Or.inl ht.1.ne')).const_mul a
  apply hd.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)] with u hu
  exact clipped_power_eq_transition ha hq hu

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_continuous {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b : ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b)
    Continuous (fun z : PParabolic.Space n × ℝ => min a (a * (max 0 (d z.2 - PParabolic.spatialLength z.1)) ^ q)) := by
  dsimp only
  have hq : 0 ≤ (p.val.val - 1) / (p.val.val - 2) :=
    (div_pos (by linarith [p.property]) (sub_pos.mpr p.property)).le
  have hr : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, Function.comp_def] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
  apply continuous_const.min
  apply continuous_const.mul
  apply Continuous.rpow_const _ (fun _ => Or.inr hq)
  exact continuous_const.max ((continuous_const.add
    (continuous_const.mul (continuous_snd.sub continuous_const))).sub hr)

private theorem exterior_profile_time_derivative (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b r t : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun u : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (u - b)
    0 < d t - r → d t - r < 1 →
    HasDerivAt (fun u => min a (a * (max 0 (d u - r)) ^ q))
      (a * q * (deriv d t) * (d t - r) ^ (q - 1)) t := by
  intro q d h0 h1
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hd : HasDerivAt d (q ^ (p.val.val - 1) * a ^ (p.val.val - 2)) t := by
    dsimp [d]
    simpa only [mul_one, zero_add, Pi.add_def, id_eq] using
      (hasDerivAt_const t (R + 1)).add
        (((hasDerivAt_id t).sub_const b).const_mul
          (q ^ (p.val.val - 1) * a ^ (p.val.val - 2)))
  have h := clipped_power_hasDerivAt ha hq (hd.sub_const r) ⟨h0, h1⟩
  rw [hd.deriv]
  convert h using 1
  ring

private theorem exterior_transition_speed_identity (p : {p : PParabolic.Exponent // 2 < p.val})
    (a y : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    a * q * (q ^ (p.val.val - 1) * a ^ (p.val.val - 2)) * y ^ (q - 1) =
      a ^ (p.val.val - 1) * q ^ p.val.val * y ^ (1 / (p.val.val - 2)) := by
  intro q
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have he : q - 1 = 1 / (p.val.val - 2) := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).2.1
  have hA : a ^ (p.val.val - 2) * a = a ^ (p.val.val - 1) := by
    rw [← Real.rpow_add_one ha.ne']
    congr 1
    ring
  have hQ : q ^ (p.val.val - 1) * q = q ^ p.val.val := by
    rw [← Real.rpow_add_one hq.ne']
    congr 1
    ring
  rw [he]
  calc
    _ = (a ^ (p.val.val - 2) * a) * (q ^ (p.val.val - 1) * q) *
      y ^ (1 / (p.val.val - 2)) := by ring
    _ = _ := by rw [hA, hQ]

private theorem exterior_radius_hasDerivAt (p : {p : PParabolic.Exponent // 2 < p.val}) (a R b t : ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    HasDerivAt (fun u => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (u - b))
      (q ^ (p.val.val - 1) * a ^ (p.val.val - 2)) t := by
  intro q
  simpa only [mul_one, zero_add, Pi.add_def, id_eq] using
    (hasDerivAt_const t (R + 1)).add
      (((hasDerivAt_id t).sub_const b).const_mul
        (q ^ (p.val.val - 1) * a ^ (p.val.val - 2)))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.clipped_power_eq_zero {a q y : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hy : y < 0) : min a (a * (max 0 y) ^ q) = 0 := by
  rw [max_eq_left hy.le, Real.zero_rpow hq.ne', mul_zero, min_eq_right ha.le]

private theorem clipped_power_eq_constant {a q y : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hy : 1 < y) : min a (a * (max 0 y) ^ q) = a := by
  rw [max_eq_right (lt_trans zero_lt_one hy).le, min_eq_left]
  have h := mul_le_mul_of_nonneg_left (Real.one_le_rpow hy.le hq.le) ha.le
  simpa only [mul_one] using h

private theorem clipped_power_hasDerivAt_zero {a q t : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hq : 0 < q) (hf : ContinuousAt f t) (ht : f t < 0 ∨ 1 < f t) :
    HasDerivAt (fun u => min a (a * (max 0 (f u)) ^ q)) 0 t := by
  rcases ht with ht | ht
  · apply (hasDerivAt_const t 0).congr_of_eventuallyEq
    filter_upwards [hf.preimage_mem_nhds (isOpen_Iio.mem_nhds ht)] with u hu
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.clipped_power_eq_zero ha hq hu
  · apply (hasDerivAt_const t a).congr_of_eventuallyEq
    filter_upwards [hf.preimage_mem_nhds (isOpen_Ioi.mem_nhds ht)] with u hu
    exact clipped_power_eq_constant ha hq hu

private theorem exterior_radial_hasDerivAt (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) (hy : D - r ∈ Ioo 0 1) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    HasDerivAt (fun ρ => min a (a * (max 0 (D - ρ)) ^ q))
      (-(a * q * (D - r) ^ (q - 1))) r := by
  intro q
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have h := clipped_power_hasDerivAt ha hq
    ((hasDerivAt_const r D).sub (hasDerivAt_id r)) hy
  simp only [Pi.sub_def, id_eq] at h
  convert h using 1
  ring

private theorem exterior_scalar_flux_identity (p : {p : PParabolic.Exponent // 2 < p.val})
    (a y : ℝ) (ha : 0 < a) (hy : 0 < y) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    |-(a * q * y ^ (q - 1))| ^ (p.val.val - 2) * (-(a * q * y ^ (q - 1))) =
      -(a * q) ^ (p.val.val - 1) * y ^ q := by
  intro q
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hu : 0 < a * q * y ^ (q - 1) := mul_pos (mul_pos ha hq) (Real.rpow_pos_of_pos hy _)
  rw [abs_neg, abs_of_pos hu, mul_neg, ← Real.rpow_add_one hu.ne']
  have he : p.val.val - 2 + 1 = p.val.val - 1 := by ring
  rw [he, Real.mul_rpow (mul_pos ha hq).le (Real.rpow_pos_of_pos hy _).le,
    ← Real.rpow_mul hy.le, (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).2.2]
  ring

private theorem exterior_radial_flux_transition (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) (hy : D - r ∈ Ioo 0 1) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ => min a (a * (max 0 (D - ρ)) ^ q)
    |deriv w r| ^ (p.val.val - 2) * deriv w r =
      -(a * q) ^ (p.val.val - 1) * (D - r) ^ q := by
  intro q w
  rw [(exterior_radial_hasDerivAt p a D r ha hy).deriv]
  exact exterior_scalar_flux_identity p a (D - r) ha hy.1

private theorem exterior_flux_power_hasDerivAt (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) (hy : 0 < D - r) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    HasDerivAt (fun ρ => -(a * q) ^ (p.val.val - 1) * (D - ρ) ^ q)
      (a ^ (p.val.val - 1) * q ^ p.val.val * (D - r) ^ (1 / (p.val.val - 2))) r := by
  intro q
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have h := (((hasDerivAt_const r D).sub (hasDerivAt_id r)).rpow_const
    (p := q) (Or.inl hy.ne')).const_mul (-(a * q) ^ (p.val.val - 1))
  simp only [Pi.sub_def, id_eq] at h
  have he : q - 1 = 1 / (p.val.val - 2) := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).2.1
  have hQ : q ^ (p.val.val - 1) * q = q ^ p.val.val := by
    rw [← Real.rpow_add_one hq.ne']
    congr 1
    ring
  rw [Real.mul_rpow ha.le hq.le, he] at h
  rw [Real.mul_rpow ha.le hq.le]
  apply h.congr_deriv
  calc
    _ = a ^ (p.val.val - 1) * (q ^ (p.val.val - 1) * q) *
      (D - r) ^ (1 / (p.val.val - 2)) := by ring
    _ = _ := by rw [hQ]

private theorem exterior_actual_flux_hasDerivAt (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) (hy : D - r ∈ Ioo 0 1) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ => min a (a * (max 0 (D - ρ)) ^ q)
    HasDerivAt (fun ρ => |deriv w ρ| ^ (p.val.val - 2) * deriv w ρ)
      (a ^ (p.val.val - 1) * q ^ p.val.val * (D - r) ^ (1 / (p.val.val - 2))) r := by
  intro q w
  apply (exterior_flux_power_hasDerivAt p a D r ha hy.1).congr_of_eventuallyEq
  have hc : ContinuousAt (fun ρ : ℝ => D - ρ) r := continuousAt_const.sub continuousAt_id
  filter_upwards [hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy)] with ρ hρ
  exact exterior_radial_flux_transition p a D ρ ha hρ

private theorem exterior_transition_curvature {n : ℕ} (hn : 1 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a D r : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hy : D - r ∈ Ioo 0 1) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ => min a (a * (max 0 (D - ρ)) ^ q)
    ((n : ℝ) - 1) * (|deriv w r| ^ (p.val.val - 2) * deriv w r) / r ≤ 0 := by
  intro q w
  rw [exterior_radial_flux_transition p a D r ha hy]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hJ : -(a * q) ^ (p.val.val - 1) * (D - r) ^ q ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg (mul_pos ha hq).le _))
      (Real.rpow_nonneg hy.1.le _)
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn') hJ) hr.le

private theorem exterior_actual_flux_zero (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) (hr : D - r < 0 ∨ 1 < D - r) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ => min a (a * (max 0 (D - ρ)) ^ q)
    |deriv w r| ^ (p.val.val - 2) * deriv w r = 0 := by
  intro q w
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hd := clipped_power_hasDerivAt_zero ha hq
    (continuousAt_const.sub continuousAt_id) hr
  simp only [Pi.sub_def, id_eq] at hd
  change |deriv w r| ^ (p.val.val - 2) * deriv w r = 0
  rw [hd.deriv, mul_zero]

private theorem exterior_flux_left_corner (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ => min a (a * (max 0 (D - ρ)) ^ q)
    Tendsto (fun r => |deriv w r| ^ (p.val.val - 2) * deriv w r)
      (𝓝[<] (D - 1)) (𝓝 0) := by
  intro q w
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (exterior_actual_flux_zero p a D r ha (Or.inr (by change r < D - 1 at hr; linarith))).symm

private theorem exterior_flux_right_corner (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ => min a (a * (max 0 (D - ρ)) ^ q)
    Tendsto (fun r => |deriv w r| ^ (p.val.val - 2) * deriv w r)
      (𝓝[>] (D - 1)) (𝓝 (-(a * q) ^ (p.val.val - 1))) := by
  intro q w
  have hq : 0 ≤ q := (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1).le
  have hc : Continuous (fun r : ℝ => -(a * q) ^ (p.val.val - 1) * (D - r) ^ q) :=
    continuous_const.mul ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hq))
  have ht : Tendsto (fun r : ℝ => -(a * q) ^ (p.val.val - 1) * (D - r) ^ q)
      (𝓝[>] (D - 1)) (𝓝 (-(a * q) ^ (p.val.val - 1))) := by
    simpa only [sub_sub_cancel, Real.one_rpow, mul_one] using
      (hc.tendsto (D - 1)).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] (D - 1), r < D :=
    (eventually_lt_nhds (by linarith : D - 1 < D)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlt] with r hr hD
  exact (exterior_radial_flux_transition p a D r ha
    ⟨by linarith, by change D - 1 < r at hr; linarith⟩).symm

private theorem positive_part_power_derivative_zero {q : ℝ} (hq : 1 < q) :
    HasDerivAt (fun x : ℝ => (max 0 x) ^ q) 0 0 := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hn := (hasDerivAt_abs_rpow (0 : ℝ) hq).isLittleO
  simp only [abs_zero, Real.zero_rpow hq0.ne', mul_zero, sub_zero, smul_zero] at hn
  have hb : (fun x : ℝ => (max 0 x) ^ q) =O[𝓝 0] (fun x : ℝ => |x| ^ q) := by
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (le_max_left 0 x) q),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q)]
    exact Real.rpow_le_rpow (le_max_left 0 x)
      (max_le (abs_nonneg x) (le_abs_self x)) hq0.le
  apply HasDerivAt.of_isLittleO
  simpa only [max_self, Real.zero_rpow hq0.ne', sub_zero, smul_zero] using hb.trans_isLittleO hn

private theorem exterior_front_hasDerivAt (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    HasDerivAt (fun r => min a (a * (max 0 (D - r)) ^ q)) 0 D := by
  intro q
  have hq : 1 < q := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hinner : HasDerivAt (fun r : ℝ => D - r) (-1) D := by
    simpa only [Pi.sub_def, id_eq, zero_sub] using
      (hasDerivAt_const D D).sub (hasDerivAt_id D)
  have hz : HasDerivAt (fun x : ℝ => (max 0 x) ^ q) 0 (D - D) := by
    simpa only [sub_self] using positive_part_power_derivative_zero hq
  have hp : HasDerivAt (fun r => (max 0 (D - r)) ^ q) 0 D := by
    simpa only [Pi.sub_def, id_eq, Function.comp_def, sub_self, zero_mul] using
      hz.comp D hinner
  have hc : HasDerivAt (fun r => a * (max 0 (D - r)) ^ q) 0 D := by
    simpa only [mul_zero] using hp.const_mul a
  apply hc.congr_of_eventuallyEq
  have hcont : ContinuousAt (fun r : ℝ => D - r) D := continuousAt_const.sub continuousAt_id
  have hlt : ∀ᶠ r : ℝ in 𝓝 D, D - r < 1 :=
    hcont.preimage_mem_nhds
      (isOpen_Iio.mem_nhds (by simp only [sub_self]; norm_num : D - D < (1 : ℝ)))
  filter_upwards [hlt] with r hr
  apply min_eq_right
  have hb : (max 0 (D - r)) ^ q ≤ 1 :=
    Real.rpow_le_one (le_max_left 0 _) (max_le zero_le_one hr.le) (lt_trans zero_lt_one hq).le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hb ha.le

private theorem exterior_flux_near_front (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) (hr : D - 1 < r) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ => min a (a * (max 0 (D - ρ)) ^ q)
    |deriv w r| ^ (p.val.val - 2) * deriv w r =
      -(a * q) ^ (p.val.val - 1) * (max 0 (D - r)) ^ q := by
  intro q w
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  rcases lt_trichotomy r D with hlt | heq | hgt
  · rw [exterior_radial_flux_transition p a D r ha ⟨by linarith, by linarith⟩,
      max_eq_right (by linarith : 0 ≤ D - r)]
  · subst r
    rw [(exterior_front_hasDerivAt p a D ha).deriv, mul_zero,
      sub_self, max_self, Real.zero_rpow hq.ne', mul_zero]
  · rw [exterior_actual_flux_zero p a D r ha (Or.inl (by linarith)),
      max_eq_left (by linarith : D - r ≤ 0), Real.zero_rpow hq.ne', mul_zero]

private theorem exterior_flux_front_limit (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ => min a (a * (max 0 (D - ρ)) ^ q)
    Tendsto (fun r => |deriv w r| ^ (p.val.val - 2) * deriv w r) (𝓝 D) (𝓝 0) := by
  intro q w
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hc : Continuous (fun r : ℝ => -(a * q) ^ (p.val.val - 1) * (max 0 (D - r)) ^ q) :=
    continuous_const.mul ((continuous_const.max (continuous_const.sub continuous_id)).rpow_const
      (fun _ => Or.inr hq.le))
  have ht : Tendsto (fun r : ℝ => -(a * q) ^ (p.val.val - 1) * (max 0 (D - r)) ^ q)
      (𝓝 D) (𝓝 0) := by
    simpa only [sub_self, max_self, Real.zero_rpow hq.ne', mul_zero] using hc.tendsto D
  apply ht.congr'
  filter_upwards [eventually_gt_nhds (by linarith : D - 1 < D)] with r hr
  exact (exterior_flux_near_front p a D r ha hr).symm

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_vector_flux {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.Space n)
    (α : ℝ) (hr : 0 < PParabolic.spatialLength x) :
    PParabolic.Equation.pFlux p ((α / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x) =
      (|α| ^ (p.val - 2) * α / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x := by
  rw [PParabolic.Equation.pFlux, norm_smul, Real.norm_eq_abs, ← PParabolic.Analysis.spatialLength_eq_norm,
    abs_div, abs_of_pos hr, div_mul_cancel₀ _ hr.ne', smul_smul]
  congr 1
  ring

private theorem exterior_classical_density_formula {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ => min a (a * (max 0 (D - ρ)) ^ q)
    let J := fun ρ => |deriv w ρ| ^ (p.val.val - 2) * deriv w ρ
    (if 0 < D - r ∧ D - r < 1 then deriv J r + ((n : ℝ) - 1) * J r / r else 0) =
      (if 0 < D - r ∧ D - r < 1 then
        a ^ (p.val.val - 1) * q ^ p.val.val * (D - r) ^ (1 / (p.val.val - 2)) +
        ((n : ℝ) - 1) * (-(a * q) ^ (p.val.val - 1) * (D - r) ^ q) / r else 0) := by
  intro q w J
  by_cases hy : 0 < D - r ∧ D - r < 1
  · have hj : J r = -(a * q) ^ (p.val.val - 1) * (D - r) ^ q :=
      exterior_radial_flux_transition p a D r ha hy
    rw [if_pos hy, if_pos hy, (exterior_actual_flux_hasDerivAt p a D r ha hy).deriv, hj]
  · rw [if_neg hy, if_neg hy]

private theorem exterior_classical_density_bound {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R r y : ℝ) (ha : 0 < a) (hR : 0 < R) (hr : R < r) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let A := a ^ (p.val.val - 1) * q ^ p.val.val
    let c := (a * q) ^ (p.val.val - 1)
    |if 0 < y ∧ y < 1 then A * y ^ (1 / (p.val.val - 2)) +
      ((n : ℝ) - 1) * (-c * y ^ q) / r else 0| ≤ A + |(n : ℝ) - 1| * c / R := by
  intro q A c
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hγ : 0 < 1 / (p.val.val - 2) := one_div_pos.mpr (sub_pos.mpr p.property)
  have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hq _)
  have hc : 0 < c := Real.rpow_pos_of_pos (mul_pos ha hq) _
  have hr0 : 0 < r := lt_trans hR hr
  by_cases hy : 0 < y ∧ y < 1
  · rw [if_pos hy]
    have hγ0 : 0 ≤ y ^ (1 / (p.val.val - 2)) := Real.rpow_nonneg hy.1.le _
    have hγ1 : y ^ (1 / (p.val.val - 2)) ≤ 1 := (Real.rpow_lt_one hy.1.le hy.2 hγ).le
    have hq0 : 0 ≤ y ^ q := Real.rpow_nonneg hy.1.le _
    have hq1 : y ^ q ≤ 1 := (Real.rpow_lt_one hy.1.le hy.2 hq).le
    have htime : |A * y ^ (1 / (p.val.val - 2))| ≤ A := by
      rw [abs_of_nonneg (mul_nonneg hA.le hγ0)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hγ1 hA.le
    have hcurv : |((n : ℝ) - 1) * (-c * y ^ q) / r| ≤ |(n : ℝ) - 1| * c / R := by
      rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos hc, abs_of_nonneg hq0, abs_of_pos hr0]
      have hnum : |(n : ℝ) - 1| * (c * y ^ q) ≤ |(n : ℝ) - 1| * c := by
        simpa only [mul_one, mul_assoc] using
          mul_le_mul_of_nonneg_left hq1 (mul_nonneg (abs_nonneg _) hc.le)
      exact (div_le_div_of_nonneg_right hnum hr0.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hc.le) hR hr.le)
    exact (abs_add_le _ _).trans (add_le_add htime hcurv)
  · rw [if_neg hy, abs_zero]
    exact add_nonneg hA.le (div_nonneg (mul_nonneg (abs_nonneg _) hc.le) hR.le)

private theorem exterior_classical_density_integrable {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b T : ℝ) (ha : 0 < a) (hR : 0 < R)
    (phi : PParabolic.Analysis.smoothTestSubmodule ({x : PParabolic.Space n | R < PParabolic.spatialLength x} ×ˢ Ioo b T)) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b)
    let E := fun z : PParabolic.Space n × ℝ => if 0 < d z.2 - PParabolic.spatialLength z.1 ∧ d z.2 - PParabolic.spatialLength z.1 < 1 then
      a ^ (p.val.val - 1) * q ^ p.val.val * (d z.2 - PParabolic.spatialLength z.1) ^ (1 / (p.val.val - 2)) +
      ((n : ℝ) - 1) * (-(a * q) ^ (p.val.val - 1) * (d z.2 - PParabolic.spatialLength z.1) ^ q) / PParabolic.spatialLength z.1 else 0
    Integrable (fun z => E z * phi.val z)
      (volume.restrict ({x : PParabolic.Space n | R < PParabolic.spatialLength x} ×ˢ Ioo b T)) := by
  intro q d E
  let U := {x : PParabolic.Space n | R < PParabolic.spatialLength x} ×ˢ Ioo b T
  let M := a ^ (p.val.val - 1) * q ^ p.val.val +
    |(n : ℝ) - 1| * (a * q) ^ (p.val.val - 1) / R
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hγ : 0 < 1 / (p.val.val - 2) := one_div_pos.mpr (sub_pos.mpr p.property)
  have hlen : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, Function.comp_def] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
  have hy : Continuous (fun z : PParabolic.Space n × ℝ => d z.2 - PParabolic.spatialLength z.1) :=
    (continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_const))).sub hlen
  have hpowγ := hy.rpow_const (p := 1 / (p.val.val - 2)) (fun _ => Or.inr hγ.le)
  have hpowq := hy.rpow_const (p := q) (fun _ => Or.inr hq.le)
  have hm : Measurable E := by
    apply Measurable.ite ((isOpen_Ioo.preimage hy).measurableSet)
    · exact (continuous_const.mul hpowγ).measurable.add
        (((continuous_const.mul (continuous_const.mul hpowq)).measurable).div hlen.measurable)
    · exact measurable_const
  have hU : MeasurableSet U := by
    have hspace : IsOpen {x : PParabolic.Space n | R < PParabolic.spatialLength x} := by
      have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
      exact isOpen_Ioi.preimage hc
    exact (hspace.prod isOpen_Ioo).measurableSet
  have hφ : Integrable (phi.val) volume :=
    phi.property.1.continuous.integrable_of_hasCompactSupport phi.property.2.1
  have hdom : Integrable (fun z => M * ‖phi.val z‖) (volume.restrict U) :=
    (hφ.norm.const_mul M).restrict
  apply hdom.mono' (hm.mul phi.property.1.continuous.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hU] with z hz
  have hbound : |E z| ≤ M := exterior_classical_density_bound p a R
    (PParabolic.spatialLength z.1) (d z.2 - PParabolic.spatialLength z.1) ha hR hz.1
  change ‖E z * phi.val z‖ ≤ M * ‖phi.val z‖
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_profile_continuous (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b : ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b)
    Continuous (fun z : ℝ × ℝ => min a (a * (max 0 (d z.1 - z.2)) ^ q)) := by
  intro q d
  have hq : 0 ≤ q := (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1).le
  apply continuous_const.min
  apply continuous_const.mul
  apply Continuous.rpow_const _ (fun _ => Or.inr hq)
  exact continuous_const.max ((continuous_const.add
    (continuous_const.mul (continuous_fst.sub continuous_const))).sub continuous_snd)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_gradient_measurable {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b : ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b)
    let w := fun z : ℝ × ℝ => min a (a * (max 0 (d z.2 - z.1)) ^ q)
    Measurable (fun z : PParabolic.Space n × ℝ =>
      (deriv (fun r => w (r,z.2)) (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1) := by
  intro q d w
  let f := fun t r : ℝ => w (r,t)
  have hc : Continuous f.uncurry := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_profile_continuous p a R b
  have hd : Measurable (fun z : ℝ × ℝ => deriv (f z.1) z.2) :=
    measurable_deriv_with_param (f := f) hc
  have hlen : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, Function.comp_def] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
  have hpair : Measurable (fun z : PParabolic.Space n × ℝ => (z.2, PParabolic.spatialLength z.1)) :=
    measurable_snd.prodMk hlen.measurable
  have hder : Measurable (fun z : PParabolic.Space n × ℝ =>
      deriv (fun r => w (r,z.2)) (PParabolic.spatialLength z.1)) := by
    simpa only [Function.comp_def, f] using hd.comp hpair
  have hvec : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec z.1) := by
    simpa only [Function.comp_def, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst
  exact (hder.div hlen.measurable).smul hvec.measurable

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_bounds {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b : ℝ) (ha : 0 < a) (z : PParabolic.Space n × ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b)
    let B := fun y : PParabolic.Space n × ℝ => min a (a * (max 0 (d y.2 - PParabolic.spatialLength y.1)) ^ q)
    0 ≤ B z ∧ B z ≤ a := by
  intro q d B
  exact ⟨le_min ha.le (mul_nonneg ha.le (Real.rpow_nonneg (le_max_left 0 _) _)), min_le_left _ _⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_value_memLp {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b : ℝ) (ha : 0 < a) (D : Set (PParabolic.Space n)) (hcD : IsCompact (closure D)) (c e : ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b)
    let B := fun y : PParabolic.Space n × ℝ => min a (a * (max 0 (d y.2 - PParabolic.spatialLength y.1)) ^ q)
    MemLp B p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c e) := by
  intro q d B
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hcD.measure_lt_top).ne
  have : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c e) := by
    dsimp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    infer_instance
  have hB : Continuous B := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_continuous p a R b
  apply MemLp.of_bound hB.aestronglyMeasurable a
  filter_upwards with z
  have hb := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_bounds p a R b ha z
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

private theorem exterior_clipped_power_constant_closed {a q y : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hy : 1 ≤ y) : min a (a * (max 0 y) ^ q) = a := by
  rw [max_eq_right (zero_le_one.trans hy), min_eq_left]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow hy hq.le) ha.le

private theorem exterior_clipped_power_transition_closed {a q y : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hy : y ∈ Icc 0 1) : min a (a * (max 0 y) ^ q) = a * y ^ q := by
  rw [max_eq_right hy.1, min_eq_right]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.rpow_le_one hy.1 hy.2 hq.le) ha.le

private theorem exterior_cap_not_differentiable (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun r => min a (a * (max 0 (D - r)) ^ q)
    ¬DifferentiableAt ℝ w (D - 1) := by
  intro q w hd
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hleft : HasDerivWithinAt w 0 (Iic (D - 1)) (D - 1) := by
    have h0 : HasDerivWithinAt (fun _ : ℝ => a) 0 (Iic (D - 1)) (D - 1) :=
      (hasDerivAt_const (D - 1) a).hasDerivWithinAt
    apply h0.congr
    · intro r hr
      exact exterior_clipped_power_constant_closed ha hq (by change r ≤ D - 1 at hr; linarith)
    · exact exterior_clipped_power_constant_closed ha hq (by linarith : 1 ≤ D - (D - 1))
  have hright : HasDerivWithinAt w (-a * q) (Icc (D - 1) D) (D - 1) := by
    have hinner : HasDerivAt (fun r : ℝ => D - r) (-1) (D - 1) := by
      simpa only [Pi.sub_def, id_eq, zero_sub] using
        (hasDerivAt_const (D - 1) D).sub (hasDerivAt_id (D - 1))
    have hp := (hinner.rpow_const (p := q) (Or.inl (by norm_num : D - (D - 1) ≠ 0))).const_mul a
    have hp' : HasDerivAt (fun r : ℝ => a * (D - r) ^ q) (-a * q) (D - 1) := by
      simp only [sub_sub_cancel, Real.one_rpow, mul_one, neg_one_mul] at hp
      apply hp.congr_deriv
      ring
    have h0 : HasDerivWithinAt (fun r : ℝ => a * (D - r) ^ q) (-a * q) (Icc (D - 1) D) (D - 1) := hp'.hasDerivWithinAt
    apply h0.congr
    · intro r hr
      exact exterior_clipped_power_transition_closed ha hq ⟨by linarith [hr.2], by linarith [hr.1]⟩
    · exact exterior_clipped_power_transition_closed ha hq ⟨by linarith, by linarith⟩
  have hu0 := uniqueDiffWithinAt_Iic (D - 1)
  have hu1 := uniqueDiffOn_Icc (by linarith : D - 1 < D) (D - 1) ⟨le_rfl, by linarith⟩
  have he0 : deriv w (D - 1) = 0 :=
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin hu0).symm.trans (hleft.derivWithin hu0)
  have he1 : deriv w (D - 1) = -a * q :=
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin hu1).symm.trans (hright.derivWithin hu1)
  have haQ : 0 < a * q := mul_pos ha hq
  linarith

private theorem exterior_radial_derivative_bound (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ => min a (a * (max 0 (D - ρ)) ^ q)
    |deriv w r| ≤ a * q := by
  intro q w
  have hq1 : 1 < q := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hq : 0 < q := lt_trans zero_lt_one hq1
  rcases lt_trichotomy (D - r) 0 with hneg | hzero | hpos
  · have hd : HasDerivAt w 0 r :=
      clipped_power_hasDerivAt_zero (f := fun ρ : ℝ => D - ρ) ha hq
        (continuousAt_const.sub continuousAt_id) (Or.inl hneg)
    rw [hd.deriv, abs_zero]
    exact (mul_pos ha hq).le
  · have hr : r = D := by linarith
    subst r
    rw [(exterior_front_hasDerivAt p a D ha).deriv, abs_zero]
    exact (mul_pos ha hq).le
  · rcases lt_trichotomy (D - r) 1 with hsmall | hone | hlarge
    · rw [(exterior_radial_hasDerivAt p a D r ha ⟨hpos,hsmall⟩).deriv,
        abs_neg, abs_of_pos (mul_pos (mul_pos ha hq) (Real.rpow_pos_of_pos hpos _))]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_lt_one hpos.le hsmall (sub_pos.mpr hq1)).le (mul_pos ha hq).le
    · have hr : r = D - 1 := by linarith
      subst r
      rw [deriv_zero_of_not_differentiableAt (exterior_cap_not_differentiable p a D ha), abs_zero]
      exact (mul_pos ha hq).le
    · have hd : HasDerivAt w 0 r :=
        clipped_power_hasDerivAt_zero (f := fun ρ : ℝ => D - ρ) ha hq
          (continuousAt_const.sub continuousAt_id) (Or.inr hlarge)
      rw [hd.deriv, abs_zero]
      exact (mul_pos ha hq).le

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_gradient_bound {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b : ℝ) (ha : 0 < a) (z : PParabolic.Space n × ℝ) (hr : 0 < PParabolic.spatialLength z.1) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b)
    let w := fun y : ℝ × ℝ => min a (a * (max 0 (d y.2 - y.1)) ^ q)
    ‖(deriv (fun r => w (r,z.2)) (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1‖ ≤ a * q := by
  intro q d w
  rw [norm_smul, Real.norm_eq_abs, ← PParabolic.Analysis.spatialLength_eq_norm, abs_div,
    abs_of_pos hr, div_mul_cancel₀ _ hr.ne']
  exact Wiener.LocalEnergy.Degenerate.exterior_radial_derivative_bound p a (d z.2) (PParabolic.spatialLength z.1) ha

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_gradient_memLp {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b : ℝ) (ha : 0 < a) (hR : 0 < R) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hcD : IsCompact (closure D))
    (hDR : ∀ x ∈ D, R < PParabolic.spatialLength x) (c e : ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b)
    let w := fun y : ℝ × ℝ => min a (a * (max 0 (d y.2 - y.1)) ^ q)
    let G := fun z : PParabolic.Space n × ℝ =>
      (deriv (fun r => w (r,z.2)) (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1
    MemLp G p.val.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c e) := by
  intro q d w G
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hcD.measure_lt_top).ne
  have : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c e) := by dsimp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]; infer_instance
  have hG : Measurable G := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_gradient_measurable p a R b
  apply MemLp.of_bound hG.aestronglyMeasurable (a * q)
  have hmem : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c e, z ∈ D ×ˢ Ioo c e := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)
  filter_upwards [hmem] with z hz
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_gradient_bound p a R b ha z (lt_trans hR (hDR z.1 hz.1))

private theorem exterior_clipped_power_lipschitz (a q : ℝ) (ha : 0 < a) (hq : 1 < q) :
    LipschitzWith ⟨a * q, (mul_pos ha (lt_trans zero_lt_one hq)).le⟩
      (fun y : ℝ => min a (a * (max 0 y) ^ q)) := by
  let K : ℝ≥0 := ⟨a * q, (mul_pos ha (lt_trans zero_lt_one hq)).le⟩
  have hp : LipschitzOnWith K (fun y : ℝ => a * y ^ q) (Icc 0 1) := by
    apply (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun y => a * (q * y ^ (q - 1)))
    · intro y hy
      exact ((Real.hasDerivAt_rpow_const (Or.inr hq.le)).const_mul a).hasDerivWithinAt
    · intro y hy
      change ‖a * (q * y ^ (q - 1))‖ ≤ a * q
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le (mul_nonneg (by linarith) (Real.rpow_nonneg hy.1 _)))]
      calc
        a * (q * y ^ (q - 1)) = (a * q) * y ^ (q - 1) := by ring
        _ ≤ (a * q) * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one hy.1 hy.2 (sub_pos.mpr hq).le) (mul_pos ha (by linarith)).le
        _ = a * q := mul_one _
  let c := fun y : ℝ => min (max 0 y) 1
  have hc : LipschitzWith 1 c := (LipschitzWith.id.const_max 0).min_const 1
  have hcm (y : ℝ) : c y ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (le_max_left _ _) zero_le_one, min_le_right _ _⟩
  have he (y : ℝ) : min a (a * (max 0 y) ^ q) = a * (c y) ^ q := by
    by_cases hy : y ≤ 1
    · have hm : max 0 y ≤ 1 := max_le zero_le_one hy
      dsimp [c]
      rw [min_eq_left hm, min_eq_right]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (le_max_left _ _) hm (by linarith)) ha.le
    · have hy1 : 1 ≤ y := (lt_of_not_ge hy).le
      have h0 : 0 ≤ y := zero_le_one.trans hy1
      simp only [c, max_eq_right h0, min_eq_right hy1, Real.one_rpow, mul_one]
      exact min_eq_left (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.one_le_rpow hy1 (by linarith)) ha.le)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [he x, he y]
  exact (hp.dist_le_mul (c x) (hcm x) (c y) (hcm y)).trans (by
    change a * q * dist (c x) (c y) ≤ a * q * dist x y
    exact mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using hc.dist_le_mul x y)
      (mul_pos ha (by linarith)).le)

private theorem exterior_radial_profile_lipschitz (a q D : ℝ) (ha : 0 < a) (hq : 1 < q) :
    LipschitzWith ⟨a * q, (mul_pos ha (lt_trans zero_lt_one hq)).le⟩
      (fun r : ℝ => min a (a * (max 0 (D - r)) ^ q)) := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  simpa only [dist_sub_left] using
    (exterior_clipped_power_lipschitz a q ha hq).dist_le_mul (D - r) (D - s)

private theorem exterior_profile_spatial_difference {n : ℕ} (a q D : ℝ)
    (ha : 0 < a) (hq : 1 < q) (x y : PParabolic.Space n) :
    |min a (a * (max 0 (D - PParabolic.spatialLength x)) ^ q) -
      min a (a * (max 0 (D - PParabolic.spatialLength y)) ^ q)| ≤
        (a * q) * ‖PParabolic.HilbertVec.ofVec x - PParabolic.HilbertVec.ofVec y‖ := by
  have h := (exterior_radial_profile_lipschitz a q D ha hq).dist_le_mul
    (PParabolic.spatialLength x) (PParabolic.spatialLength y)
  simp only [Real.dist_eq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (mul_pos ha (lt_trans zero_lt_one hq)).le
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  exact abs_norm_sub_norm_le _ _

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_time_difference (a q D v b t u : ℝ)
    (ha : 0 < a) (hq : 1 < q) :
    |min a (a * (max 0 (D + v * (t - b))) ^ q) -
      min a (a * (max 0 (D + v * (u - b))) ^ q)| ≤
        (a * q) * |v| * |t - u| := by
  have h := (Wiener.LocalEnergy.Degenerate.exterior_clipped_power_lipschitz a q ha hq).dist_le_mul
    (D + v * (t - b)) (D + v * (u - b))
  simp only [Real.dist_eq] at h
  change |min a (a * (max 0 (D + v * (t - b))) ^ q) -
    min a (a * (max 0 (D + v * (u - b))) ^ q)| ≤
      (a * q) * |D + v * (t - b) - (D + v * (u - b))| at h
  have he : D + v * (t - b) - (D + v * (u - b)) = v * (t - u) := by ring
  simpa only [he, abs_mul, mul_assoc] using h

/-- The actual derivative representative respects radial reflection even at the cap. -/
private theorem exterior_radial_derivative_reflection (a q D r : ℝ) :
    deriv (fun ρ : ℝ => min a (a * (max 0 (D - ρ)) ^ q)) r =
      -deriv (fun y : ℝ => min a (a * (max 0 y) ^ q)) (D - r) :=
  deriv_comp_const_sub (fun y : ℝ => min a (a * (max 0 y) ^ q)) D r

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_spatial_memLp_of_continuous {n : ℕ} (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hcD : IsCompact (closure D)) (f : PParabolic.Space n → ℝ)
    (hf : ContinuousOn f (closure D)) (e : ℝ≥0∞) :
    MemLp f e (volume.restrict D) := by
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hcD.measure_lt_top).ne
  obtain ⟨C,hC⟩ := hcD.exists_bound_of_continuousOn hf
  apply MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hD.measurableSet) C
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  exact hC x (subset_closure hx)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_radial_weak_gradient {n : ℕ} (p : PParabolic.Exponent)
    (a q D0 : ℝ) (ha : 0 < a) (hq : 1 < q) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hcD : IsCompact (closure D))
    (hr : ∀ x ∈ closure D, 0 < PParabolic.spatialLength x) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => min a (a * (max 0 (D0 - PParabolic.spatialLength x)) ^ q))
      (fun x i => ((deriv (fun r : ℝ => min a (a * (max 0 (D0 - r)) ^ q))
        (PParabolic.spatialLength x) / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x) i) := by
  let f := fun x : PParabolic.Space n => D0 - PParabolic.spatialLength x
  have hc (x : PParabolic.Space n) (hx : x ∈ closure D) : ContDiffAt ℝ 1 f x := by
    have hv : ContDiffAt ℝ 1 (fun y : PParabolic.Space n => PParabolic.spatialLength y) x := by
      have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_joint_spatialLength (t := (0 : ℝ)) (hr x hx)
      exact ContDiffAt.comp (f := fun y : PParabolic.Space n => (y, (0 : ℝ)))
        (g := fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) x hh ((contDiffAt_id.prodMk contDiffAt_const) :
        ContDiffAt ℝ 1 (fun y : PParabolic.Space n => (y, (0 : ℝ))) x)
    exact contDiffAt_const.sub hv
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := f
    grad := fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)
    memLp := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_spatial_memLp_of_continuous D hD hcD f
      (fun x hx => (hc x hx).continuousAt.continuousWithinAt) p.q
    gradMemLp := fun i => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_spatial_memLp_of_continuous D hD hcD _
      (fun x hx => ((hc x hx).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const |>.continuousWithinAt) p.q
    hasWeakGradient := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasWeakGradient D f
      (fun x hx => hc x (subset_closure hx)) }
  have hw := PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient D hD (hcD.isBounded.subset subset_closure) p u
    (fun y : ℝ => min a (a * (max 0 y) ^ q))
    ⟨a * q, (mul_pos ha (lt_trans zero_lt_one hq)).le⟩
    (Wiener.LocalEnergy.Degenerate.exterior_clipped_power_lipschitz a q ha hq)
  apply PParabolic.FunctionSpaces.Internal.weakGradient_congr_ae (Eventually.of_forall fun _ => rfl) _ hw
  intro i
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  have hx0 := hr x (subset_closure hx)
  have hd : fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) = -(x i / PParabolic.spatialLength x) := by
    dsimp only [f]
    rw [fderiv_const_sub D0]
    change -fderiv ℝ (fun y : PParabolic.Space n => PParabolic.spatialLength y) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.fderiv_spatialLength_basis hx0 i]
  change deriv (fun y : ℝ => min a (a * (max 0 y) ^ q)) (D0 - PParabolic.spatialLength x) *
    fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [hd, Wiener.LocalEnergy.Degenerate.exterior_radial_derivative_reflection]
  change _ = (-deriv (fun y : ℝ => min a (a * (max 0 y) ^ q))
    (D0 - PParabolic.spatialLength x) / PParabolic.spatialLength x) * x i
  ring

private theorem exterior_wave_raw_energy {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R : {r : ℝ // 0 < r}) (b T : ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R.val + 1 + q ^ (p.val.val - 1) * a.val ^ (p.val.val - 2) * (t - b)
    let w := fun z : ℝ × ℝ => min a.val (a.val * (max 0 (d z.2 - z.1)) ^ q)
    let B := fun z : PParabolic.Space n × ℝ => w (PParabolic.spatialLength z.1,z.2)
    let G := fun z : PParabolic.Space n × ℝ =>
      (deriv (fun r => w (r,z.2)) (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p.val
      ({x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T) B G := by
  intro q d w B G
  have hB : Measurable B := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_continuous p a.val R.val b).measurable
  have hG : Measurable G := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_gradient_measurable p a.val R.val b
  refine ⟨hB.aestronglyMeasurable, hG.aestronglyMeasurable, ?_⟩
  intro D hD hcD c e hce hQ
  have hDR : ∀ x ∈ D, R.val < PParabolic.spatialLength x := by
    intro x hx
    have hz : (x,c) ∈ closure D ×ˢ Icc c e := ⟨subset_closure hx, le_rfl, hce.le⟩
    exact (hQ hz).1
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_value_memLp p a.val R.val b a.property D hcD c e,
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_gradient_memLp p a.val R.val b a.property R.property D hD hcD hDR c e, ?_⟩
  apply Eventually.of_forall
  intro t
  apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_radial_weak_gradient p.val a.val q (d t) a.property
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1 D hD hcD
  intro x hx
  have hz : (x,c) ∈ closure D ×ˢ Icc c e := ⟨hx, le_rfl, hce.le⟩
  exact lt_trans R.property (hQ hz).1

private theorem exterior_scalar_flux_piecewise (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ : ℝ => min a (a * (max 0 (D - ρ)) ^ q)
    |deriv w r| ^ (p.val.val - 2) * deriv w r =
      if D - 1 < r then -(a * q) ^ (p.val.val - 1) * (max 0 (D - r)) ^ q else 0 := by
  intro q w
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  by_cases hr : D - 1 < r
  · rw [if_pos hr]
    rcases lt_trichotomy (D - r) 0 with hy | hy | hy
    · rw [(exterior_actual_flux_zero p a D r ha (Or.inl hy)), max_eq_left hy.le,
        Real.zero_rpow hq.ne', mul_zero]
    · have he : r = D := by linarith
      subst r
      rw [(exterior_front_hasDerivAt p a D ha).deriv, mul_zero, sub_self,
        max_self, Real.zero_rpow hq.ne', mul_zero]
    · rw [exterior_radial_flux_transition p a D r ha ⟨hy, by linarith⟩,
        max_eq_right hy.le]
  · rw [if_neg hr]
    rcases eq_or_lt_of_le (le_of_not_gt hr) with he | he
    · have he' : r = D - 1 := he
      subst r
      rw [deriv_zero_of_not_differentiableAt (exterior_cap_not_differentiable p a D ha), mul_zero]
    · exact exterior_actual_flux_zero p a D r ha (Or.inr (by linarith))

private theorem exterior_uncapped_flux_hasDerivAt (C q D r : ℝ) (hq : 1 < q) :
    HasDerivAt (fun ρ : ℝ => -C * (max 0 (D - ρ)) ^ q)
      (C * q * (max 0 (D - r)) ^ (q - 1)) r := by
  have hi : HasDerivAt (fun ρ : ℝ => D - ρ) (-1) r := by
    simpa only [id_eq, Pi.sub_def, zero_sub] using
      (hasDerivAt_const r D).sub (hasDerivAt_id r)
  have hp := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_positive_rpow (v := D - r) hq).comp r hi
  have hh := hp.const_mul (-C)
  have he : -C * (q * (max (D - r) 0) ^ (q - 1) * -1) =
      C * q * (max (D - r) 0) ^ (q - 1) := by ring
  rw [he] at hh
  simpa only [Function.comp_def, max_comm] using hh

private theorem exterior_uncapped_flux_contDiff (C q D : ℝ) (hq : 1 < q) :
    ContDiff ℝ 1 (fun r : ℝ => -C * (max 0 (D - r)) ^ q) := by
  have hh : ContDiff ℝ 1 (fun r : ℝ => (max (D - r) 0) ^ q) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_positive_rpow hq).comp
      ((contDiff_const (c := D)).sub (contDiff_id : ContDiff ℝ 1 (fun x : ℝ => x)))
  have hm : ContDiff ℝ 1 (fun r : ℝ => -C * (max (D - r) 0) ^ q) :=
    contDiff_const.mul hh
  simpa only [max_comm] using hm

/-- The cap boundary term is explicit; it has the favorable sign for nonnegative tests. -/
private theorem exterior_cap_integration_by_parts (C q D : ℝ) (hq : 1 < q)
    (psi : ℝ → ℝ) (hpsi : ContDiff ℝ 1 psi) (hcpsi : HasCompactSupport psi) :
    (∫ r : ℝ, (if D - 1 < r then -C * (max 0 (D - r)) ^ q else 0) * deriv psi r) =
      C * psi (D - 1) -
        ∫ r in Ioi (D - 1), (C * q * (max 0 (D - r)) ^ (q - 1)) * psi r := by
  let J := fun r : ℝ => -C * (max 0 (D - r)) ^ q
  let Jd := fun r : ℝ => C * q * (max 0 (D - r)) ^ (q - 1)
  have hJ : ContDiff ℝ 1 J := exterior_uncapped_flux_contDiff C q D hq
  have hJd : Continuous Jd := by
    have he : deriv J = Jd := funext fun r => (exterior_uncapped_flux_hasDerivAt C q D r hq).deriv
    rw [← he]
    exact hJ.continuous_deriv le_rfl
  have hpd : Continuous (deriv psi) := hpsi.continuous_deriv le_rfl
  have hi1 : Integrable (fun r => J r * deriv psi r) volume :=
    (hJ.continuous.mul hpd).integrable_of_hasCompactSupport hcpsi.deriv.mul_left
  have hi2 : Integrable (fun r => Jd r * psi r) volume :=
    (hJd.mul hpsi.continuous).integrable_of_hasCompactSupport hcpsi.mul_left
  have hz : Tendsto (J * psi) (𝓝[>] (D - 1)) (𝓝 (-C * psi (D - 1))) := by
    have hh := (hJ.continuous.mul hpsi.continuous).continuousAt (x := D - 1)
    have he : D - (D - 1) = 1 := by ring
    simpa only [J, Pi.mul_apply, he, max_eq_right zero_le_one, Real.one_rpow, mul_one] using
      hh.tendsto.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (J * psi) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop D] with r hr
    change (0 : ℝ) = J r * psi r
    dsimp only [J]
    rw [max_eq_left (sub_nonpos.mpr hr.le), Real.zero_rpow (lt_trans zero_lt_one hq).ne', mul_zero, zero_mul]
  have hh := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun r _ => exterior_uncapped_flux_hasDerivAt C q D r hq)
    (fun r _ => (hpsi.differentiable one_ne_zero r).hasDerivAt)
    hi1.integrableOn hi2.integrableOn hz ht
  have he : (fun r : ℝ => (if D - 1 < r then J r else 0) * deriv psi r) =
      (Ioi (D - 1)).indicator (fun r => J r * deriv psi r) := by
    funext r
    by_cases hr : D - 1 < r
    · simp only [Set.indicator_apply, mem_Ioi, hr, if_true]
    · simp only [Set.indicator_apply, mem_Ioi, hr, if_false, zero_mul]
  change (∫ r : ℝ, (if D - 1 < r then J r else 0) * deriv psi r) = _
  rw [he, integral_indicator measurableSet_Ioi, hh]
  ring

private theorem exterior_cap_interface_inequality (C q D : ℝ) (hC : 0 ≤ C) (hq : 1 < q)
    (psi : ℝ → ℝ) (hpsi : ContDiff ℝ 1 psi) (hcpsi : HasCompactSupport psi)
    (hn : 0 ≤ psi (D - 1)) :
    -(∫ r in Ioi (D - 1), (C * q * (max 0 (D - r)) ^ (q - 1)) * psi r) ≤
      ∫ r : ℝ, (if D - 1 < r then -C * (max 0 (D - r)) ^ q else 0) * deriv psi r := by
  rw [exterior_cap_integration_by_parts C q D hq psi hpsi hcpsi]
  linarith only [mul_nonneg hC hn]

private theorem exterior_actual_cap_integration_by_parts (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D : ℝ) (ha : 0 < a) (psi : ℝ → ℝ)
    (hpsi : ContDiff ℝ 1 psi) (hcpsi : HasCompactSupport psi) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun r : ℝ => min a (a * (max 0 (D - r)) ^ q)
    (∫ r : ℝ, (|deriv w r| ^ (p.val.val - 2) * deriv w r) * deriv psi r) =
      (a * q) ^ (p.val.val - 1) * psi (D - 1) -
        ∫ r in Ioi (D - 1),
          ((a * q) ^ (p.val.val - 1) * q * (max 0 (D - r)) ^ (q - 1)) * psi r := by
  intro q w
  have he : (fun r : ℝ => |deriv w r| ^ (p.val.val - 2) * deriv w r) =
      fun r => if D - 1 < r then -(a * q) ^ (p.val.val - 1) * (max 0 (D - r)) ^ q else 0 :=
    funext fun r => exterior_scalar_flux_piecewise p a D r ha
  change (∫ r : ℝ, (fun r => |deriv w r| ^ (p.val.val - 2) * deriv w r) r * deriv psi r) = _
  rw [he]
  exact exterior_cap_integration_by_parts _ q D (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1 psi hpsi hcpsi

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_vector_flux_piecewise {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D : ℝ) (ha : 0 < a) (x : PParabolic.Space n) (hx : 0 < PParabolic.spatialLength x) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun r : ℝ => min a (a * (max 0 (D - r)) ^ q)
    PParabolic.Equation.pFlux p.val ((deriv w (PParabolic.spatialLength x) / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x) =
      if D - 1 < PParabolic.spatialLength x then
        (-(a * q) ^ (p.val.val - 1) * (max 0 (D - PParabolic.spatialLength x)) ^ q / PParabolic.spatialLength x) •
          PParabolic.HilbertVec.ofVec x else 0 := by
  intro q w
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_vector_flux p.val x _ hx, Wiener.LocalEnergy.Degenerate.exterior_scalar_flux_piecewise p a D _ ha]
  split_ifs
  · rfl
  · simp only [zero_div, zero_smul]

private theorem exterior_cut_flux_integration_by_parts (c : ℝ) (F psi : ℝ → ℝ)
    (hF : ContDiff ℝ 1 F) (hpsi : ContDiff ℝ 1 psi) (hcpsi : HasCompactSupport psi) :
    (∫ r : ℝ, (if c < r then F r else 0) * deriv psi r) =
      -F c * psi c - ∫ r in Ioi c, deriv F r * psi r := by
  have hi1 : Integrable (fun r => F r * deriv psi r) volume :=
    (hF.continuous.mul (hpsi.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hcpsi.deriv.mul_left
  have hi2 : Integrable (fun r => deriv F r * psi r) volume :=
    ((hF.continuous_deriv le_rfl).mul hpsi.continuous).integrable_of_hasCompactSupport hcpsi.mul_left
  have hz : Tendsto (F * psi) (𝓝[>] c) (𝓝 (F c * psi c)) :=
    ((hF.continuous.mul hpsi.continuous).continuousAt (x := c)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨M,hM⟩ := hcpsi.isCompact.bddAbove
  have ht : Tendsto (F * psi) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop M] with r hr
    have hp : psi r = 0 := image_eq_zero_of_notMem_tsupport (fun hs => (not_le_of_gt hr) (hM hs))
    simp only [Pi.mul_apply, hp, mul_zero]
  have hh := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun r _ => (hF.differentiable one_ne_zero r).hasDerivAt)
    (fun r _ => (hpsi.differentiable one_ne_zero r).hasDerivAt)
    hi1.integrableOn hi2.integrableOn hz ht
  have he : (fun r : ℝ => (if c < r then F r else 0) * deriv psi r) =
      (Ioi c).indicator (fun r => F r * deriv psi r) := by
    funext r
    by_cases hr : c < r
    · simp only [Set.indicator_apply, mem_Ioi, hr, if_true]
    · simp only [Set.indicator_apply, mem_Ioi, hr, if_false, zero_mul]
  rw [he, integral_indicator measurableSet_Ioi, hh]
  ring

private theorem exterior_weighted_cap_integration_by_parts (C q D : ℝ) (k : ℕ) (hq : 1 < q)
    (psi : ℝ → ℝ) (hpsi : ContDiff ℝ 1 psi) (hcpsi : HasCompactSupport psi) :
    (∫ r : ℝ, (if D - 1 < r then -C * (max 0 (D - r)) ^ q * r ^ k else 0) * deriv psi r) =
      C * (D - 1) ^ k * psi (D - 1) -
        ∫ r in Ioi (D - 1),
          ((C * q * (max 0 (D - r)) ^ (q - 1)) * r ^ k +
            (-C * (max 0 (D - r)) ^ q) * ((k : ℝ) * r ^ (k - 1))) * psi r := by
  let F := fun r : ℝ => -C * (max 0 (D - r)) ^ q * r ^ k
  have hF : ContDiff ℝ 1 F :=
    (exterior_uncapped_flux_contDiff C q D hq).mul (contDiff_id.pow k)
  have he : deriv F = fun r : ℝ =>
      (C * q * (max 0 (D - r)) ^ (q - 1)) * r ^ k +
        (-C * (max 0 (D - r)) ^ q) * ((k : ℝ) * r ^ (k - 1)) := by
    funext r
    exact ((exterior_uncapped_flux_hasDerivAt C q D r hq).mul (hasDerivAt_pow k r)).deriv
  change (∫ r : ℝ, (if D - 1 < r then F r else 0) * deriv psi r) = _
  rw [exterior_cut_flux_integration_by_parts (D - 1) F psi hF hpsi hcpsi, he]
  have hy : D - (D - 1) = 1 := by ring
  dsimp only [F]
  rw [hy, max_eq_right zero_le_one, Real.one_rpow, mul_one]
  ring

private theorem exterior_weighted_cap_interface_inequality (C q D : ℝ) (k : ℕ)
    (hC : 0 ≤ C) (hq : 1 < q) (hD : 0 ≤ D - 1)
    (psi : ℝ → ℝ) (hpsi : ContDiff ℝ 1 psi) (hcpsi : HasCompactSupport psi)
    (hn : ∀ r, 0 ≤ psi r) :
    -(∫ r in Ioi (D - 1),
      ((C * q * (max 0 (D - r)) ^ (q - 1)) * r ^ k +
        (-C * (max 0 (D - r)) ^ q) * ((k : ℝ) * r ^ (k - 1))) * psi r) ≤
      ∫ r : ℝ, (if D - 1 < r then -C * (max 0 (D - r)) ^ q * r ^ k else 0) * deriv psi r := by
  rw [exterior_weighted_cap_integration_by_parts C q D k hq psi hpsi hcpsi]
  linarith only [mul_nonneg (mul_nonneg hC (pow_nonneg hD k)) (hn (D - 1))]

private theorem exterior_cap_radius_gt (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b t : ℝ) (ha : 0 < a) (ht : b < t) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    R < (R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b)) - 1 := by
  intro q
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hv : 0 < q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos ha _)) (sub_pos.mpr ht)
  linarith only [hv]

private theorem exterior_flux_coefficient_identity (p : {p : PParabolic.Exponent // 2 < p.val})
    (a : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    (a * q) ^ (p.val.val - 1) * q = a ^ (p.val.val - 1) * q ^ p.val.val := by
  intro q
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  rw [Real.mul_rpow ha.le hq.le, mul_assoc, ← Real.rpow_add_one hq.ne']
  congr 2
  ring

private theorem exterior_radial_weight_derivative_identity (k : ℕ) (r : ℝ) (hr : 0 < r) :
    (k : ℝ) * r ^ (k - 1) = (k : ℝ) * r ^ k / r := by
  cases k with
  | zero => simp only [Nat.cast_zero, zero_mul, zero_div]
  | succ k =>
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp

private theorem exterior_weighted_density_formula (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (k : ℕ) (ha : 0 < a) (hr : 0 < r) (hcap : D - 1 < r) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let C := (a * q) ^ (p.val.val - 1)
    (C * q * (max 0 (D - r)) ^ (q - 1)) * r ^ k +
      (-C * (max 0 (D - r)) ^ q) * ((k : ℝ) * r ^ (k - 1)) =
      r ^ k * (if 0 < D - r ∧ D - r < 1 then
        a ^ (p.val.val - 1) * q ^ p.val.val * (D - r) ^ (1 / (p.val.val - 2)) +
          (k : ℝ) * (-C * (D - r) ^ q) / r else 0) := by
  intro q C
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hqm : 0 < q - 1 := sub_pos.mpr (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  by_cases hy : 0 < D - r
  · have hy1 : D - r < 1 := by linarith only [hcap]
    rw [if_pos ⟨hy,hy1⟩, max_eq_right hy.le,
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).2.1,
      exterior_radial_weight_derivative_identity k r hr]
    have he : C * q = a ^ (p.val.val - 1) * q ^ p.val.val :=
      exterior_flux_coefficient_identity p a ha
    rw [he]
    ring
  · rw [if_neg (fun h => hy h.1), max_eq_left (le_of_not_gt hy),
      Real.zero_rpow hqm.ne', Real.zero_rpow hq.ne', mul_zero, mul_zero,
      zero_mul, zero_mul, zero_add, mul_zero]

private theorem exterior_actual_weighted_cap_identity (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D : ℝ) (k : ℕ) (ha : 0 < a) (hD : 0 ≤ D - 1)
    (psi : ℝ → ℝ) (hpsi : ContDiff ℝ 1 psi) (hcpsi : HasCompactSupport psi) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let C := (a * q) ^ (p.val.val - 1)
    let w := fun r : ℝ => min a (a * (max 0 (D - r)) ^ q)
    let E := fun r : ℝ => if 0 < D - r ∧ D - r < 1 then
      a ^ (p.val.val - 1) * q ^ p.val.val * (D - r) ^ (1 / (p.val.val - 2)) +
        (k : ℝ) * (-C * (D - r) ^ q) / r else 0
    (∫ r : ℝ, (|deriv w r| ^ (p.val.val - 2) * deriv w r) * r ^ k * deriv psi r) =
      C * (D - 1) ^ k * psi (D - 1) - ∫ r in Ioi (D - 1), r ^ k * E r * psi r := by
  intro q C w E
  have hF : (fun r : ℝ => (|deriv w r| ^ (p.val.val - 2) * deriv w r) * r ^ k) =
      fun r => if D - 1 < r then -C * (max 0 (D - r)) ^ q * r ^ k else 0 := by
    funext r
    rw [exterior_scalar_flux_piecewise p a D r ha]
    split_ifs
    · rfl
    · exact zero_mul _
  change (∫ r : ℝ, (fun r => (|deriv w r| ^ (p.val.val - 2) * deriv w r) * r ^ k) r * deriv psi r) = _
  rw [hF, exterior_weighted_cap_integration_by_parts C q D k
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1 psi hpsi hcpsi]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact congrArg (fun z : ℝ => z * psi r)
    (exterior_weighted_density_formula p a D r k ha (lt_of_le_of_lt hD hr) hr)

private theorem exterior_actual_weighted_cap_inequality (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D : ℝ) (k : ℕ) (ha : 0 < a) (hD : 0 ≤ D - 1)
    (psi : ℝ → ℝ) (hpsi : ContDiff ℝ 1 psi) (hcpsi : HasCompactSupport psi)
    (hn : ∀ r, 0 ≤ psi r) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let C := (a * q) ^ (p.val.val - 1)
    let w := fun r : ℝ => min a (a * (max 0 (D - r)) ^ q)
    let E := fun r : ℝ => if 0 < D - r ∧ D - r < 1 then
      a ^ (p.val.val - 1) * q ^ p.val.val * (D - r) ^ (1 / (p.val.val - 2)) +
        (k : ℝ) * (-C * (D - r) ^ q) / r else 0
    (-(∫ r in Ioi (D - 1), r ^ k * E r * psi r) ≤
      ∫ r : ℝ, (|deriv w r| ^ (p.val.val - 2) * deriv w r) * r ^ k * deriv psi r) := by
  intro q C w E
  rw [exterior_actual_weighted_cap_identity p a D k ha hD psi hpsi hcpsi]
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hC : 0 ≤ C := Real.rpow_nonneg (mul_pos ha hq).le _
  linarith only [mul_nonneg (mul_nonneg hC (pow_nonneg hD k)) (hn (D - 1))]

private theorem exterior_smooth_cap_bounds (m : ℕ) (c r : ℝ) :
    Real.smoothTransition (((m : ℝ) + 1) * (r - c)) ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem exterior_smooth_cap_hasDerivAt (m : ℕ) (c r : ℝ) :
    HasDerivAt (fun ρ : ℝ => Real.smoothTransition (((m : ℝ) + 1) * (ρ - c)))
      (deriv Real.smoothTransition (((m : ℝ) + 1) * (r - c)) * ((m : ℝ) + 1)) r := by
  have hi : HasDerivAt (fun ρ : ℝ => ((m : ℝ) + 1) * (ρ - c)) ((m : ℝ) + 1) r := by
    simpa only [mul_one, id_eq] using! ((hasDerivAt_id r).sub_const c).const_mul ((m : ℝ) + 1)
  have hs : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable one_ne_zero
  exact (hs _).hasDerivAt.comp r hi

private theorem exterior_smooth_cap_derivative_nonneg (m : ℕ) (c r : ℝ) :
    0 ≤ deriv Real.smoothTransition (((m : ℝ) + 1) * (r - c)) * ((m : ℝ) + 1) :=
  mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity)

private theorem exterior_smooth_cap_contDiff (m : ℕ) (c : ℝ) :
    ContDiff ℝ 1 (fun r : ℝ => Real.smoothTransition (((m : ℝ) + 1) * (r - c))) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private theorem exterior_smooth_cap_tendsto (c r : ℝ) :
    Tendsto (fun m : ℕ => Real.smoothTransition (((m : ℝ) + 1) * (r - c))) atTop
      (𝓝 (if c < r then (1 : ℝ) else 0)) := by
  by_cases hr : c < r
  · rw [if_pos hr]
    apply tendsto_const_nhds.congr'
    have hm : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (r - c)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const (sub_pos.mpr hr)
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with m hmr
    exact (Real.smoothTransition.one_of_one_le hmr).symm
  · rw [if_neg hr]
    apply tendsto_const_nhds.congr'
    filter_upwards with m
    exact (Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt hr)))).symm

private theorem exterior_smooth_radial_divergence {n : ℕ} (C q D : ℝ) (m : ℕ)
    (hq : 1 < q) (x : PParabolic.Space n) (hx : 0 < PParabolic.spatialLength x) :
    let K := fun r : ℝ => Real.smoothTransition (((m : ℝ) + 1) * (r - (D - 1)))
    let Kd := fun r : ℝ => deriv Real.smoothTransition (((m : ℝ) + 1) * (r - (D - 1))) * ((m : ℝ) + 1)
    let J := fun r : ℝ => -C * (max 0 (D - r)) ^ q
    let Jd := fun r : ℝ => C * q * (max 0 (D - r)) ^ (q - 1)
    (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
      (K (PParabolic.spatialLength y) * J (PParabolic.spatialLength y) / PParabolic.spatialLength y) * y i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      K (PParabolic.spatialLength x) * (Jd (PParabolic.spatialLength x) + ((n : ℝ) - 1) * J (PParabolic.spatialLength x) / PParabolic.spatialLength x) +
        Kd (PParabolic.spatialLength x) * J (PParabolic.spatialLength x) := by
  intro K Kd J Jd
  let r := PParabolic.spatialLength x
  let A := fun r : ℝ => K r * J r / r
  have hK : HasDerivAt K (Kd r) r := exterior_smooth_cap_hasDerivAt m (D - 1) r
  have hJ : HasDerivAt J (Jd r) r := exterior_uncapped_flux_hasDerivAt C q D r hq
  have hA : HasDerivAt A (((Kd r * J r + K r * Jd r) * r - K r * J r) / r ^ 2) r := by
    simpa only [A, Pi.div_def, Pi.mul_def, id_eq, mul_one] using
      (hK.mul hJ).div (hasDerivAt_id r) hx.ne'
  have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.divergence_radial_coefficient (A := A) hx hA
  change (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n => A (PParabolic.spatialLength y) * y i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
  rw [hh]
  change (((Kd r * J r + K r * Jd r) * r - (K r * J r)) / r ^ 2) * r +
    (n : ℝ) * (K r * J r / r) = _
  change _ = K r * (Jd r + ((n : ℝ) - 1) * J r / r) + Kd r * J r
  field_simp [show r ≠ 0 from hx.ne']
  ring

private theorem exterior_smooth_radial_divergence_le {n : ℕ} (C q D : ℝ) (m : ℕ)
    (hC : 0 ≤ C) (hq : 1 < q) (x : PParabolic.Space n) (hx : 0 < PParabolic.spatialLength x) :
    let K := fun r : ℝ => Real.smoothTransition (((m : ℝ) + 1) * (r - (D - 1)))
    let J := fun r : ℝ => -C * (max 0 (D - r)) ^ q
    let Jd := fun r : ℝ => C * q * (max 0 (D - r)) ^ (q - 1)
    (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
      (K (PParabolic.spatialLength y) * J (PParabolic.spatialLength y) / PParabolic.spatialLength y) * y i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) ≤
      K (PParabolic.spatialLength x) * (Jd (PParabolic.spatialLength x) + ((n : ℝ) - 1) * J (PParabolic.spatialLength x) / PParabolic.spatialLength x) := by
  intro K J Jd
  rw [exterior_smooth_radial_divergence C q D m hq x hx]
  have hJ : J (PParabolic.spatialLength x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (Real.rpow_nonneg (le_max_left _ _) _)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (exterior_smooth_cap_derivative_nonneg m (D - 1) (PParabolic.spatialLength x)) hJ)

private theorem exterior_smooth_joint_flux_contDiffAt {n : ℕ} (C q : ℝ) (d : ℝ → ℝ)
    (hd : ContDiff ℝ 1 d) (m : ℕ) (hq : 1 < q) (z : PParabolic.Space n × ℝ)
    (hz : 0 < PParabolic.spatialLength z.1) :
    ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ =>
      (Real.smoothTransition (((m : ℝ) + 1) * (PParabolic.spatialLength y.1 - (d y.2 - 1))) *
        (-C * (max 0 (d y.2 - PParabolic.spatialLength y.1)) ^ q) / PParabolic.spatialLength y.1) •
          PParabolic.HilbertVec.ofVec y.1) z := by
  have hr := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_joint_spatialLength (t := z.2) hz
  have hdt : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => d y.2) z :=
    hd.contDiffAt.comp z contDiffAt_snd
  have hy : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => d y.2 - PParabolic.spatialLength y.1) z := hdt.sub hr
  have hJ : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => -C * (max 0 (d y.2 - PParabolic.spatialLength y.1)) ^ q) z := by
    have hp := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_positive_rpow hq).contDiffAt.comp z hy
    have hm : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => -C * (max (d y.2 - PParabolic.spatialLength y.1) 0) ^ q) z :=
      contDiffAt_const.mul hp
    simpa only [max_comm] using hm
  have hK : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ =>
      Real.smoothTransition (((m : ℝ) + 1) * (PParabolic.spatialLength y.1 - (d y.2 - 1)))) z :=
    Real.smoothTransition.contDiffAt.comp z (contDiffAt_const.mul (hr.sub (hdt.sub contDiffAt_const)))
  have hv : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec y.1) z :=
    ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
  exact ((hK.mul hJ).div hr hz.ne').smul hv

private theorem exterior_smooth_vector_flux_tendsto {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D : ℝ) (ha : 0 < a) (x : PParabolic.Space n) (hx : 0 < PParabolic.spatialLength x) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let C := (a * q) ^ (p.val.val - 1)
    let w := fun r : ℝ => min a (a * (max 0 (D - r)) ^ q)
    Tendsto (fun m : ℕ =>
      (Real.smoothTransition (((m : ℝ) + 1) * (PParabolic.spatialLength x - (D - 1))) *
        (-C * (max 0 (D - PParabolic.spatialLength x)) ^ q) / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x) atTop
      (𝓝 (PParabolic.Equation.pFlux p.val ((deriv w (PParabolic.spatialLength x) / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x))) := by
  intro q C w
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_vector_flux_piecewise p a D ha x hx]
  have hh := (((exterior_smooth_cap_tendsto (D - 1) (PParabolic.spatialLength x)).mul_const
    (-C * (max 0 (D - PParabolic.spatialLength x)) ^ q)).div_const (PParabolic.spatialLength x)).smul_const (PParabolic.HilbertVec.ofVec x)
  split_ifs at hh ⊢ <;> simpa only [one_mul, zero_mul, zero_div, zero_smul] using hh

private theorem exterior_density_indicator_formula {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let C := (a * q) ^ (p.val.val - 1)
    (if D - 1 < r then (1 : ℝ) else 0) *
      (C * q * (max 0 (D - r)) ^ (q - 1) +
        ((n : ℝ) - 1) * (-C * (max 0 (D - r)) ^ q) / r) =
      if 0 < D - r ∧ D - r < 1 then
        a ^ (p.val.val - 1) * q ^ p.val.val * (D - r) ^ (1 / (p.val.val - 2)) +
          ((n : ℝ) - 1) * (-C * (D - r) ^ q) / r else 0 := by
  intro q C
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hqm : 0 < q - 1 := sub_pos.mpr (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  by_cases hc : D - 1 < r
  · rw [if_pos hc, one_mul]
    by_cases hy : 0 < D - r
    · rw [if_pos ⟨hy, by linarith only [hc]⟩, max_eq_right hy.le,
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).2.1,
        exterior_flux_coefficient_identity p a ha]
    · rw [if_neg (fun h => hy h.1), max_eq_left (le_of_not_gt hy),
        Real.zero_rpow hqm.ne', Real.zero_rpow hq.ne']
      ring
  · rw [if_neg hc, zero_mul, if_neg (fun h => hc (by linarith only [h.2]))]

private theorem exterior_smooth_density_tendsto {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let C := (a * q) ^ (p.val.val - 1)
    Tendsto (fun m : ℕ => Real.smoothTransition (((m : ℝ) + 1) * (r - (D - 1))) *
      (C * q * (max 0 (D - r)) ^ (q - 1) +
        ((n : ℝ) - 1) * (-C * (max 0 (D - r)) ^ q) / r)) atTop
      (𝓝 (if 0 < D - r ∧ D - r < 1 then
        a ^ (p.val.val - 1) * q ^ p.val.val * (D - r) ^ (1 / (p.val.val - 2)) +
          ((n : ℝ) - 1) * (-C * (D - r) ^ q) / r else 0)) := by
  intro q C
  rw [← exterior_density_indicator_formula (n := n) p a D r ha]
  exact (exterior_smooth_cap_tendsto (D - 1) r).mul_const _

private theorem exterior_integral_smooth_cap_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c r f : α → ℝ) (hc : Measurable c) (hr : Measurable r)
    (hf : Integrable f μ) :
    Tendsto (fun m : ℕ => ∫ z, Real.smoothTransition (((m : ℝ) + 1) * (r z - c z)) * f z ∂μ)
      atTop (𝓝 (∫ z, (if c z < r z then (1 : ℝ) else 0) * f z ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
  · intro m
    have hk : Measurable (fun z => Real.smoothTransition (((m : ℝ) + 1) * (r z - c z))) :=
      Real.smoothTransition.continuous.measurable.comp (measurable_const.mul (hr.sub hc))
    exact hk.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact hf.norm
  · intro m
    filter_upwards with z
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (exterior_smooth_cap_bounds m (c z) (r z)).1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (exterior_smooth_cap_bounds m (c z) (r z)).2 (norm_nonneg (f z))
  · filter_upwards with z
    exact (exterior_smooth_cap_tendsto (c z) (r z)).mul_const (f z)

/-- Spatial integration by parts on compact joint tests using local C1 flux only. -/
private theorem exterior_joint_spatial_ibp {n : ℕ} (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hcphi : HasCompactSupport phi)
    (hF : ∀ z ∈ tsupport phi, ContDiffAt ℝ 1 F z) :
    Integrable (fun z => inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) volume ∧
    Integrable (fun z => (∑ i : Fin n, fderiv ℝ (fun y => F y i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) * phi z) volume ∧
    (∫ z, inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) =
      -(∫ z, (∑ i : Fin n, fderiv ℝ (fun y => F y i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) * phi z) := by
  have hi (i : Fin n) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.compact_test_local_integration_by_parts (fun z => F z i) phi
    (fun z hz => (contDiffAt_piLp 2).mp (hF z hz) i) hphi hcphi (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have he (z : PParabolic.Space n × ℝ) : inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) =
      ∑ i : Fin n, F z i * fderiv ℝ phi z (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hleft : Integrable (fun z => ∑ i : Fin n, F z i * fderiv ℝ phi z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (hi i).1)
  have hright : Integrable (fun z => ∑ i : Fin n, fderiv ℝ (fun y => F y i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) * phi z) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (hi i).2.1)
  simp_rw [he, Finset.sum_mul]
  refine ⟨hleft, hright, ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).1), integral_finsetSum _ (fun i _ => (hi i).2.1)]
  simp_rw [(hi _).2.2]
  exact Finset.sum_neg_distrib _

private theorem exterior_smooth_spatial_test_inequality {n : ℕ} (C q : ℝ) (d : ℝ → ℝ)
    (hd : ContDiff ℝ 1 d) (m : ℕ) (hC : 0 ≤ C) (hq : 1 < q)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hcphi : HasCompactSupport phi) (hn : ∀ z, 0 ≤ phi z)
    (hs : ∀ z ∈ tsupport phi, 0 < PParabolic.spatialLength z.1) :
    let K := fun z : PParabolic.Space n × ℝ => Real.smoothTransition
      (((m : ℝ) + 1) * (PParabolic.spatialLength z.1 - (d z.2 - 1)))
    let E := fun z : PParabolic.Space n × ℝ =>
      C * q * (max 0 (d z.2 - PParabolic.spatialLength z.1)) ^ (q - 1) +
        ((n : ℝ) - 1) * (-C * (max 0 (d z.2 - PParabolic.spatialLength z.1)) ^ q) / PParabolic.spatialLength z.1
    let F := fun z : PParabolic.Space n × ℝ =>
      (K z * (-C * (max 0 (d z.2 - PParabolic.spatialLength z.1)) ^ q) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1
    (-(∫ z, K z * E z * phi z) ≤ ∫ z, inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) := by
  intro K E F
  have hF (z : PParabolic.Space n × ℝ) (hz : z ∈ tsupport phi) : ContDiffAt ℝ 1 F z :=
    exterior_smooth_joint_flux_contDiffAt C q d hd m hq z (hs z hz)
  have hi := exterior_joint_spatial_ibp F phi hphi hcphi hF
  have hr : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, Function.comp_def] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
  have hy : Continuous (fun z : PParabolic.Space n × ℝ => max 0 (d z.2 - PParabolic.spatialLength z.1)) :=
    continuous_const.max ((hd.continuous.comp continuous_snd).sub hr)
  have hK : Continuous K := Real.smoothTransition.continuous.comp
    (continuous_const.mul (hr.sub ((hd.continuous.comp continuous_snd).sub continuous_const)))
  have hE (z : PParabolic.Space n × ℝ) (hz : z ∈ tsupport phi) : ContinuousAt E z := by
    have hp1 := hy.rpow_const (p := q - 1) (fun _ => Or.inr (sub_pos.mpr hq).le)
    have hp2 := hy.rpow_const (p := q) (fun _ => Or.inr (lt_trans zero_lt_one hq).le)
    exact ((continuous_const.mul hp1).continuousAt).add
      (((continuous_const.mul (continuous_const.mul hp2)).continuousAt).div
        hr.continuousAt (hs z hz).ne')
  have hbase : Integrable (fun z => K z * E z * phi z) volume :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_mul_of_continuousAt_tsupport (fun z => K z * E z) phi hphi.continuous
      (fun z hz => hK.continuousAt.mul (hE z hz))).integrable_of_hasCompactSupport hcphi.mul_left
  have hbound : ∀ z : PParabolic.Space n × ℝ,
      (∑ i : Fin n, fderiv ℝ (fun y => F y i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0)) * phi z ≤ K z * E z * phi z := by
    intro z
    by_cases hz : z ∈ tsupport phi
    · apply mul_le_mul_of_nonneg_right _ (hn z)
      have he (i : Fin n) : fderiv ℝ (fun y => F y i) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
          fderiv ℝ (fun x : PParabolic.Space n => F (x,z.2) i) z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) :=
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.fderiv_spatial_section_apply (((contDiffAt_piLp 2).mp (hF z hz) i).differentiableAt one_ne_zero)
          (PParabolic.FunctionSpaces.Internal.basisVec i)).symm
      simp_rw [he]
      exact exterior_smooth_radial_divergence_le C q (d z.2) m hC hq z.1 (hs z hz)
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  rw [hi.2.2]
  exact neg_le_neg (integral_mono hi.2.1 hbase hbound)

private theorem exterior_uncapped_joint_flux_contDiffAt {n : ℕ} (C q : ℝ) (d : ℝ → ℝ)
    (hd : ContDiff ℝ 1 d) (hq : 1 < q) (z : PParabolic.Space n × ℝ)
    (hz : 0 < PParabolic.spatialLength z.1) :
    ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ =>
      ((-C * (max 0 (d y.2 - PParabolic.spatialLength y.1)) ^ q) / PParabolic.spatialLength y.1) •
        PParabolic.HilbertVec.ofVec y.1) z := by
  have hr := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_joint_spatialLength (t := z.2) hz
  have hdt : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => d y.2) z :=
    hd.contDiffAt.comp z contDiffAt_snd
  have hp := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_positive_rpow hq).contDiffAt.comp z (hdt.sub hr)
  have hJ : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => -C * (max 0 (d y.2 - PParabolic.spatialLength y.1)) ^ q) z := by
    have hm : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => -C * (max (d y.2 - PParabolic.spatialLength y.1) 0) ^ q) z :=
      contDiffAt_const.mul hp
    simpa only [max_comm] using hm
  exact (hJ.div hr hz.ne').smul (((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt)

private theorem exterior_uncapped_joint_density_continuousAt {n : ℕ} (C q : ℝ) (d : ℝ → ℝ)
    (hd : Continuous d) (hq : 1 < q) (z : PParabolic.Space n × ℝ) (hz : 0 < PParabolic.spatialLength z.1) :
    ContinuousAt (fun y : PParabolic.Space n × ℝ =>
      C * q * (max 0 (d y.2 - PParabolic.spatialLength y.1)) ^ (q - 1) +
        ((n : ℝ) - 1) * (-C * (max 0 (d y.2 - PParabolic.spatialLength y.1)) ^ q) / PParabolic.spatialLength y.1) z := by
  have hr : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, Function.comp_def] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
  have hy : Continuous (fun y : PParabolic.Space n × ℝ => max 0 (d y.2 - PParabolic.spatialLength y.1)) :=
    continuous_const.max ((hd.comp continuous_snd).sub hr)
  have hp1 := hy.rpow_const (p := q - 1) (fun _ => Or.inr (sub_pos.mpr hq).le)
  have hp2 := hy.rpow_const (p := q) (fun _ => Or.inr (lt_trans zero_lt_one hq).le)
  exact (continuous_const.mul hp1).continuousAt.add
    (((continuous_const.mul (continuous_const.mul hp2)).continuousAt).div hr.continuousAt hz.ne')

private theorem exterior_cap_spatial_test {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a : ℝ) (ha : 0 < a) (d : ℝ → ℝ) (hd : ContDiff ℝ 1 d)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hcphi : HasCompactSupport phi) (hn : ∀ z, 0 ≤ phi z)
    (hs : ∀ z ∈ tsupport phi, 0 < PParabolic.spatialLength z.1) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let C := (a * q) ^ (p.val.val - 1)
    let w := fun r t : ℝ => min a (a * (max 0 (d t - r)) ^ q)
    let G := fun z : PParabolic.Space n × ℝ =>
      (deriv (fun r => w r z.2) (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1
    let E := fun z : PParabolic.Space n × ℝ => if 0 < d z.2 - PParabolic.spatialLength z.1 ∧ d z.2 - PParabolic.spatialLength z.1 < 1 then
      a ^ (p.val.val - 1) * q ^ p.val.val * (d z.2 - PParabolic.spatialLength z.1) ^ (1 / (p.val.val - 2)) +
        ((n : ℝ) - 1) * (-C * (d z.2 - PParabolic.spatialLength z.1) ^ q) / PParabolic.spatialLength z.1 else 0
    (-(∫ z, E z * phi z) ≤ ∫ z, inner ℝ (PParabolic.Equation.pFlux p.val (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) := by
  intro q C w G E
  let c := fun z : PParabolic.Space n × ℝ => d z.2 - 1
  let r := fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1
  let K := fun m : ℕ => fun z : PParabolic.Space n × ℝ => Real.smoothTransition (((m : ℝ) + 1) * (r z - c z))
  let E0 := fun z : PParabolic.Space n × ℝ => C * q * (max 0 (d z.2 - r z)) ^ (q - 1) +
    ((n : ℝ) - 1) * (-C * (max 0 (d z.2 - r z)) ^ q) / r z
  let F0 := fun z : PParabolic.Space n × ℝ => ((-C * (max 0 (d z.2 - r z)) ^ q) / r z) • PParabolic.HilbertVec.ofVec z.1
  have hq := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hC : 0 ≤ C := Real.rpow_nonneg (mul_pos ha (lt_trans zero_lt_one hq)).le _
  have hr : Continuous r := by
    simpa only [r, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, Function.comp_def] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
  have hc : Continuous c := (hd.continuous.comp continuous_snd).sub continuous_const
  have hE : Integrable (fun z => E0 z * phi z) volume :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_mul_of_continuousAt_tsupport E0 phi hphi.continuous
      (fun z hz => exterior_uncapped_joint_density_continuousAt C q d hd.continuous hq z (hs z hz))).integrable_of_hasCompactSupport hcphi.mul_left
  have hF0 (z : PParabolic.Space n × ℝ) (hz : z ∈ tsupport phi) : ContDiffAt ℝ 1 F0 z :=
    exterior_uncapped_joint_flux_contDiffAt C q d hd hq z (hs z hz)
  have hFi : Integrable (fun z => inner ℝ (F0 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) volume :=
    (exterior_joint_spatial_ibp F0 phi hphi hcphi hF0).1
  have hleft := exterior_integral_smooth_cap_tendsto volume c r (fun z => E0 z * phi z) hc.measurable hr.measurable hE
  have hright := exterior_integral_smooth_cap_tendsto volume c r
    (fun z => inner ℝ (F0 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) hc.measurable hr.measurable hFi
  have heleft : (fun z => (if c z < r z then (1 : ℝ) else 0) * (E0 z * phi z)) =
      fun z => E z * phi z := by
    funext z
    rw [← mul_assoc]
    exact congrArg (fun v : ℝ => v * phi z) (exterior_density_indicator_formula (n := n) p a (d z.2) (r z) ha)
  have heright : (fun z => (if c z < r z then (1 : ℝ) else 0) *
      inner ℝ (F0 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) =
      fun z => inner ℝ (PParabolic.Equation.pFlux p.val (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) := by
    funext z
    by_cases hz : z ∈ tsupport phi
    · rw [← real_inner_smul_left]
      congr 1
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_vector_flux_piecewise p a (d z.2) ha z.1 (hs z hz)]
      change (if c z < r z then (1 : ℝ) else 0) • F0 z = _
      split_ifs
      · rw [one_smul]
      · exact zero_smul ℝ _
    · have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ phi z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
        rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
      rw [hg, inner_zero_right, inner_zero_right, mul_zero]
  rw [heleft] at hleft
  rw [heright] at hright
  have hm (m : ℕ) : -(∫ z, K m z * (E0 z * phi z)) ≤
      ∫ z, K m z * inner ℝ (F0 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) := by
    have hh := exterior_smooth_spatial_test_inequality C q d hd m hC hq phi hphi hcphi hn hs
    convert hh using 1
    · congr 1
      apply integral_congr_ae
      filter_upwards with z
      exact (mul_assoc _ _ _).symm
    · congr 1
      funext z
      rw [← real_inner_smul_left, smul_smul]
      congr 1
      change (K m z * (-C * (max 0 (d z.2 - r z)) ^ q / r z)) • PParabolic.HilbertVec.ofVec z.1 =
        (K m z * (-C * (max 0 (d z.2 - r z)) ^ q) / r z) • PParabolic.HilbertVec.ofVec z.1
      apply congrArg (fun v : ℝ => v • PParabolic.HilbertVec.ofVec z.1)
      ring
  exact le_of_tendsto_of_tendsto hleft.neg hright (Eventually.of_forall hm)

private theorem exterior_affine_time_profile_lipschitz (a q D v b : ℝ) (ha : 0 < a) (hq : 1 < q) :
    LipschitzWith ⟨a * q * |v|, mul_nonneg (mul_pos ha (lt_trans zero_lt_one hq)).le (abs_nonneg v)⟩
      (fun t : ℝ => min a (a * (max 0 (D + v * (t - b))) ^ q)) := by
  apply LipschitzWith.of_dist_le_mul
  intro t u
  change |min a (a * (max 0 (D + v * (t - b))) ^ q) -
    min a (a * (max 0 (D + v * (u - b))) ^ q)| ≤ a * q * |v| * dist t u
  rw [Real.dist_eq]
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_time_difference a q D v b t u ha hq

private theorem exterior_affine_time_integration_by_parts (a q D v b T : ℝ)
    (ha : 0 < a) (hq : 1 < q) (hbT : b < T)
    (psi : ℝ → ℝ) (hpsi : ContDiff ℝ 1 psi) (hs : tsupport psi ⊆ Ioo b T) :
    let f := fun t : ℝ => min a (a * (max 0 (D + v * (t - b))) ^ q)
    (∫ t in Ioo b T, f t * deriv psi t) = -(∫ t in Ioo b T, deriv f t * psi t) := by
  intro f
  have hf : AbsolutelyContinuousOnInterval f b T :=
    (exterior_affine_time_profile_lipschitz a q D v b ha hq).lipschitzOnWith.absolutelyContinuousOnInterval
  have hp : AbsolutelyContinuousOnInterval psi b T :=
    hpsi.contDiffOn.absolutelyContinuousOnInterval
  have hh := hf.integral_mul_deriv_eq_deriv_mul hp
  have hb : psi b = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (lt_irrefl b) (hs ht).1)
  have hT : psi T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (lt_irrefl T) (hs ht).2)
  rw [hb, hT, mul_zero, mul_zero, sub_self, zero_sub,
    intervalIntegral.integral_of_le hbT.le, intervalIntegral.integral_of_le hbT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hh
  exact hh

private theorem exterior_radial_derivative_piecewise (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D r : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun ρ : ℝ => min a (a * (max 0 (D - ρ)) ^ q)
    deriv w r = if 0 < D - r ∧ D - r < 1 then -a * q * (D - r) ^ (q - 1) else 0 := by
  intro q w
  by_cases hy : 0 < D - r ∧ D - r < 1
  · rw [if_pos hy]
    simpa only [neg_mul] using (exterior_radial_hasDerivAt p a D r ha hy).deriv
  · rw [if_neg hy]
    rcases lt_trichotomy (D - r) 0 with hneg | hzero | hpos
    · exact (clipped_power_hasDerivAt_zero ha (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1)
        (continuousAt_const.sub continuousAt_id) (Or.inl hneg)).deriv
    · have he : r = D := by linarith only [hzero]
      subst r
      exact (exterior_front_hasDerivAt p a D ha).deriv
    · have hge : 1 ≤ D - r := le_of_not_gt (fun h => hy ⟨hpos,h⟩)
      rcases eq_or_lt_of_le hge with he | he
      · have he' : r = D - 1 := by linarith only [he]
        subst r
        exact deriv_zero_of_not_differentiableAt (exterior_cap_not_differentiable p a D ha)
      · exact (clipped_power_hasDerivAt_zero ha (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1)
          (continuousAt_const.sub continuousAt_id) (Or.inr he)).deriv

private theorem exterior_scalar_derivative_piecewise (p : {p : PParabolic.Exponent // 2 < p.val})
    (a y : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    deriv (fun z : ℝ => min a (a * (max 0 z) ^ q)) y =
      if 0 < y ∧ y < 1 then a * q * y ^ (q - 1) else 0 := by
  intro q
  have hh := exterior_radial_derivative_reflection a q 0 (-y)
  rw [exterior_radial_derivative_piecewise p a 0 (-y) ha] at hh
  simp only [zero_sub, neg_neg] at hh
  split_ifs at hh ⊢ <;> linarith only [hh]

private theorem exterior_affine_deriv (f : ℝ → ℝ) (D v b t : ℝ) :
    deriv (fun u : ℝ => f (D + v * (u - b))) t = v * deriv f (D + v * (t - b)) := by
  rw [deriv_comp_sub_const (fun u : ℝ => f (D + v * u)) b t,
    deriv_comp_mul_left v (fun u : ℝ => f (D + u)) (t - b),
    deriv_comp_const_add f D (v * (t - b))]
  rfl

private theorem exterior_affine_time_derivative (p : {p : PParabolic.Exponent // 2 < p.val})
    (a D v b t : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    deriv (fun u : ℝ => min a (a * (max 0 (D + v * (u - b))) ^ q)) t =
      if 0 < D + v * (t - b) ∧ D + v * (t - b) < 1 then
        a * q * v * (D + v * (t - b)) ^ (q - 1) else 0 := by
  intro q
  rw [exterior_affine_deriv (fun y : ℝ => min a (a * (max 0 y) ^ q)) D v b t,
    exterior_scalar_derivative_piecewise p a _ ha]
  split_ifs <;> ring

private theorem exterior_source_time_derivative (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b r t : ℝ) (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun u : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (u - b)
    deriv (fun u : ℝ => min a (a * (max 0 (d u - r)) ^ q)) t =
      if 0 < d t - r ∧ d t - r < 1 then
        a ^ (p.val.val - 1) * q ^ p.val.val * (d t - r) ^ (1 / (p.val.val - 2)) else 0 := by
  intro q d
  let v := q ^ (p.val.val - 1) * a ^ (p.val.val - 2)
  have he (u : ℝ) : d u - r = (R + 1 - r) + v * (u - b) := by dsimp only [d,v]; ring
  simp_rw [he]
  rw [exterior_affine_time_derivative p a (R + 1 - r) v b t ha]
  split_ifs
  · exact exterior_transition_speed_identity p a _ ha
  · rfl

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_source_time_test (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b T r : ℝ) (ha : 0 < a) (hbT : b < T)
    (psi : ℝ → ℝ) (hpsi : ContDiff ℝ 1 psi) (hs : tsupport psi ⊆ Ioo b T) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun u : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (u - b)
    let H := fun t : ℝ => if 0 < d t - r ∧ d t - r < 1 then
      a ^ (p.val.val - 1) * q ^ p.val.val * (d t - r) ^ (1 / (p.val.val - 2)) else 0
    (∫ t in Ioo b T, min a (a * (max 0 (d t - r)) ^ q) * deriv psi t) =
      -(∫ t in Ioo b T, H t * psi t) := by
  intro q d H
  let v := q ^ (p.val.val - 1) * a ^ (p.val.val - 2)
  have he (u : ℝ) : d u - r = (R + 1 - r) + v * (u - b) := by dsimp only [d,v]; ring
  have hh := Wiener.LocalEnergy.Degenerate.exterior_affine_time_integration_by_parts a q (R + 1 - r) v b T ha
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1 hbT psi hpsi hs
  have hp : (fun u : ℝ => min a (a * (max 0 (d u - r)) ^ q)) =
      fun u : ℝ => min a (a * (max 0 ((R + 1 - r) + v * (u - b))) ^ q) := by
    funext u
    rw [he]
  rw [← hp] at hh
  have hd : deriv (fun u : ℝ => min a (a * (max 0 (d u - r)) ^ q)) = H :=
    funext fun t => Wiener.LocalEnergy.Degenerate.exterior_source_time_derivative p a R b r t ha
  dsimp only at hh
  rw [hd] at hh
  exact hh

private theorem exterior_classical_density_le_time {n : ℕ} (hn : 1 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a D r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let A := a ^ (p.val.val - 1) * q ^ p.val.val
    let C := (a * q) ^ (p.val.val - 1)
    (if 0 < D - r ∧ D - r < 1 then A * (D - r) ^ (1 / (p.val.val - 2)) +
      ((n : ℝ) - 1) * (-C * (D - r) ^ q) / r else 0) ≤
      if 0 < D - r ∧ D - r < 1 then A * (D - r) ^ (1 / (p.val.val - 2)) else 0 := by
  intro q A C
  split_ifs with hy
  · have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
    have hC : 0 ≤ C := Real.rpow_nonneg (mul_pos ha hq).le _
    have hn' : 0 ≤ (n : ℝ) - 1 := by exact sub_nonneg.mpr (by exact_mod_cast hn)
    have hcurv : ((n : ℝ) - 1) * (-C * (D - r) ^ q) / r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hn'
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (Real.rpow_nonneg hy.1.le _))) hr.le
    exact add_le_of_nonpos_right hcurv
  · exact le_rfl

private theorem exterior_smooth_test_time_derivative {n : ℕ} (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (x : PParabolic.Space n) (t : ℝ) :
    deriv (fun u : ℝ => phi (x,u)) t = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi (x,t) := by
  have hi : HasDerivAt (fun u : ℝ => (x,u)) (0,1) t := by
    simpa only [id_eq] using! (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hh := ((hphi.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt t hi
  exact hh.deriv

private theorem exterior_time_pairing_integrable {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b : ℝ) (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hcphi : HasCompactSupport phi) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b)
    Integrable (fun z : PParabolic.Space n × ℝ => min a (a * (max 0 (d z.2 - PParabolic.spatialLength z.1)) ^ q) *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z) volume := by
  intro q d
  have hB := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_continuous (n := n) p a R b
  have hdt : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z) :=
    (hphi.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hB.mul hdt).integrable_of_hasCompactSupport
    (hcphi.fderiv_apply (𝕜 := ℝ) (0,1)).mul_left

private theorem exterior_time_density_pairing_integrable {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a R b : ℝ) (ha : 0 < a) (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : Continuous phi) (hcphi : HasCompactSupport phi) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t - b)
    let A := a ^ (p.val.val - 1) * q ^ p.val.val
    let H := fun z : PParabolic.Space n × ℝ => if 0 < d z.2 - PParabolic.spatialLength z.1 ∧ d z.2 - PParabolic.spatialLength z.1 < 1 then
      A * (d z.2 - PParabolic.spatialLength z.1) ^ (1 / (p.val.val - 2)) else 0
    Integrable (fun z => H z * phi z) volume := by
  intro q d A H
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hq.le _)
  have hg : 0 < 1 / (p.val.val - 2) := one_div_pos.mpr (sub_pos.mpr p.property)
  have hr : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, Function.comp_def] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
  have hy : Continuous (fun z : PParabolic.Space n × ℝ => d z.2 - PParabolic.spatialLength z.1) :=
    (continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_const))).sub hr
  have hm : Measurable H := Measurable.ite (isOpen_Ioo.preimage hy).measurableSet
    (continuous_const.mul (hy.rpow_const (fun _ => Or.inr hg.le))).measurable measurable_const
  have hi : Integrable (fun z => A * ‖phi z‖) volume :=
    ((hphi.integrable_of_hasCompactSupport hcphi).norm).const_mul A
  apply hi.mono' (hm.mul hphi.measurable).aestronglyMeasurable
  filter_upwards with z
  change ‖H z * phi z‖ ≤ A * ‖phi z‖
  rw [norm_mul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  dsimp only [H]
  split_ifs with hz
  · rw [abs_of_nonneg (mul_nonneg hA (Real.rpow_nonneg hz.1.le _))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one hz.1.le hz.2.le hg.le) hA
  · simpa only [abs_zero] using hA

private theorem exterior_cap_flux_pairing_integrable {n : ℕ} (p : {p : PParabolic.Exponent // 2 < p.val})
    (a : ℝ) (ha : 0 < a) (d : ℝ → ℝ) (hd : ContDiff ℝ 1 d)
    (phi : PParabolic.Space n × ℝ → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hcphi : HasCompactSupport phi) (hs : ∀ z ∈ tsupport phi, 0 < PParabolic.spatialLength z.1) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let w := fun r t : ℝ => min a (a * (max 0 (d t - r)) ^ q)
    let G := fun z : PParabolic.Space n × ℝ =>
      (deriv (fun r => w r z.2) (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1
    Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p.val (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) volume := by
  intro q w G
  let C := (a * q) ^ (p.val.val - 1)
  let F0 := fun z : PParabolic.Space n × ℝ =>
    ((-C * (max 0 (d z.2 - PParabolic.spatialLength z.1)) ^ q) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1
  have hF0 (z : PParabolic.Space n × ℝ) (hz : z ∈ tsupport phi) : ContDiffAt ℝ 1 F0 z :=
    exterior_uncapped_joint_flux_contDiffAt C q d hd (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1 z (hs z hz)
  have hi := (exterior_joint_spatial_ibp F0 phi hphi hcphi hF0).1
  have hr : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, Function.comp_def] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
  have hset : MeasurableSet {z : PParabolic.Space n × ℝ | d z.2 - 1 < PParabolic.spatialLength z.1} :=
    (isOpen_lt ((hd.continuous.comp continuous_snd).sub continuous_const) hr).measurableSet
  have he : {z : PParabolic.Space n × ℝ | d z.2 - 1 < PParabolic.spatialLength z.1}.indicator
      (fun z => inner ℝ (F0 z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)) =
      fun z => inner ℝ (PParabolic.Equation.pFlux p.val (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z) := by
    funext z
    by_cases hz : z ∈ tsupport phi
    · rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_vector_flux_piecewise p a (d z.2) ha z.1 (hs z hz)]
      by_cases hcap : d z.2 - 1 < PParabolic.spatialLength z.1
      · simp only [Set.indicator_apply, mem_ofPred_eq, hcap, if_true]
        rfl
      · simp only [Set.indicator_apply, mem_ofPred_eq, hcap, if_false, inner_zero_left]
    · have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ phi z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
        rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
      simp only [Set.indicator_apply, hg, inner_zero_right, ite_self]
  rw [← he]
  exact hi.indicator hset
/-- Radial calculus and corner signs belong to the same clipped profile. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_is_weak_supersolution {n : ℕ} (hn : 1 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (a R : {r : ℝ // 0 < r})
    (b T : ℝ) (hbT : b < T) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R.val+1+q^(p.val.val-1)*a.val^(p.val.val-2)*(t-b)
    ∃ (B : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (w J : ℝ × ℝ → ℝ) (L : PParabolic.Space n × ℝ → ℝ),
      (∀ z (hz : R.val < PParabolic.spatialLength z.1 ∧ z.2 ∈ Ioo b T),
        B z = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exteriorWave p a R b ⟨T,hbT⟩ ⟨z,hz⟩) ∧
      (∀ r t, R.val < r → t ∈ Ioo b T →
        w (r,t) = min a.val (a.val*(max 0 (d t-r))^q)) ∧
      (∀ x t, R.val < PParabolic.spatialLength x → t ∈ Ioo b T → B (x,t) = w (PParabolic.spatialLength x,t)) ∧
      (∀ r t, R.val < r → t ∈ Ioo b T → 0 < d t-r → d t-r < 1 →
        HasDerivAt (fun τ => w (r,τ)) (a.val*q*(deriv d t)*(d t-r)^(q-1)) t ∧
        a.val*q*(deriv d t)*(d t-r)^(q-1) = a.val^(p.val.val-1)*q^p.val.val*(d t-r)^(1/(p.val.val-2)) ∧
        J (r,t) = |deriv (fun ρ => w (ρ,t)) r|^(p.val.val-2)*deriv (fun ρ => w (ρ,t)) r ∧
        J (r,t) = -(a.val*q)^(p.val.val-1)*(d t-r)^q ∧
        HasDerivAt (fun ρ => J (ρ,t)) (a.val^(p.val.val-1)*q^p.val.val*(d t-r)^(1/(p.val.val-2))) r ∧
        ((n : ℝ)-1)*J (r,t)/r ≤ 0 ∧
        0 ≤ deriv (fun τ => w (r,τ)) t -
          (deriv (fun ρ => J (ρ,t)) r + ((n : ℝ)-1)*J (r,t)/r)) ∧
      (∀ r t, R.val < r → t ∈ Ioo b T → (d t-r < 0 ∨ 1 < d t-r) →
        HasDerivAt (fun τ => w (r,τ)) 0 t ∧ HasDerivAt (fun ρ => w (ρ,t)) 0 r ∧ J (r,t) = 0) ∧
      (∀ t ∈ Ioo b T,
        Tendsto (fun r => J (r,t)) (𝓝[<] (d t-1)) (𝓝 0) ∧
        Tendsto (fun r => J (r,t)) (𝓝[>] (d t-1)) (𝓝 (-(a.val*q)^(p.val.val-1))) ∧
        -(a.val*q)^(p.val.val-1) ≤ 0 ∧
        Tendsto (fun r => J (r,t)) (𝓝 (d t)) (𝓝 0)) ∧
      ContinuousOn B ({x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T) ∧
      (∀ x t, R.val < PParabolic.spatialLength x → t ∈ Ioo b T →
        PParabolic.Equation.pFlux p.val (G (x,t)) =
          (J (PParabolic.spatialLength x,t)/PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x ∧
        L (x,t) = (if 0 < d t-PParabolic.spatialLength x ∧ d t-PParabolic.spatialLength x < 1 then
          deriv (fun r => J (r,t)) (PParabolic.spatialLength x) + ((n : ℝ)-1)*J (PParabolic.spatialLength x,t)/PParabolic.spatialLength x else 0)) ∧
      (∀ phi : PParabolic.Analysis.smoothTestSubmodule ({x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T),
        (∀ y, 0 ≤ phi.val y) →
        Integrable (fun y => L y*phi.val y) (volume.restrict ({x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T)) ∧
        -(∫ y, L y*phi.val y ∂volume.restrict ({x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T)) ≤
          (∫ y, inner ℝ (PParabolic.Equation.pFlux p.val (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y)
            ∂volume.restrict ({x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T))) ∧
      PParabolic.IsWeakSupersolutionWith p.val
        ({x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T) B G := by
  intro q d
  let w := fun z : ℝ × ℝ => min a.val (a.val * (max 0 (d z.2 - z.1)) ^ q)
  let B := fun z : PParabolic.Space n × ℝ => w (PParabolic.spatialLength z.1, z.2)
  let G := fun z : PParabolic.Space n × ℝ =>
    (deriv (fun r => w (r,z.2)) (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1
  let J := fun z : ℝ × ℝ => |deriv (fun r => w (r, z.2)) z.1| ^ (p.val.val - 2) *
    deriv (fun r => w (r, z.2)) z.1
  let L := fun z : PParabolic.Space n × ℝ =>
    if 0 < d z.2 - PParabolic.spatialLength z.1 ∧ d z.2 - PParabolic.spatialLength z.1 < 1 then
      deriv (fun r => J (r,z.2)) (PParabolic.spatialLength z.1) +
        ((n : ℝ) - 1) * J (PParabolic.spatialLength z.1,z.2) / PParabolic.spatialLength z.1 else 0
  refine ⟨B, G, w, J, L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rfl
  · intro r t hr ht
    rfl
  · intro x t hx ht
    rfl
  · intro r t hr ht h0 h1
    refine ⟨Wiener.LocalEnergy.Degenerate.exterior_profile_time_derivative p a.val R.val b r t a.property h0 h1, ?_⟩
    have hd := Wiener.LocalEnergy.Degenerate.exterior_radius_hasDerivAt p a.val R.val b t
    refine ⟨?_, rfl, ?_⟩
    · rw [hd.deriv]
      exact Wiener.LocalEnergy.Degenerate.exterior_transition_speed_identity p a.val (d t - r) a.property
    · have hJ := Wiener.LocalEnergy.Degenerate.exterior_radial_flux_transition p a.val (d t) r a.property ⟨h0, h1⟩
      have hJD := Wiener.LocalEnergy.Degenerate.exterior_actual_flux_hasDerivAt p a.val (d t) r a.property ⟨h0, h1⟩
      have hcurv := Wiener.LocalEnergy.Degenerate.exterior_transition_curvature hn p a.val (d t) r a.property
        (lt_trans R.property hr) ⟨h0, h1⟩
      refine ⟨hJ, hJD, hcurv, ?_⟩
      have htime := Wiener.LocalEnergy.Degenerate.exterior_profile_time_derivative p a.val R.val b r t a.property h0 h1
      rw [htime.deriv, hJD.deriv, hd.deriv]
      rw [Wiener.LocalEnergy.Degenerate.exterior_transition_speed_identity p a.val (d t - r) a.property]
      linarith only [hcurv]
  · intro r t hr ht hcase
    have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
    have hd := Wiener.LocalEnergy.Degenerate.exterior_radius_hasDerivAt p a.val R.val b t
    have ht0 : HasDerivAt (fun τ => w (r,τ)) 0 t :=
      Wiener.LocalEnergy.Degenerate.clipped_power_hasDerivAt_zero a.property hq
        (hd.continuousAt.sub continuousAt_const) hcase
    have hr0 : HasDerivAt (fun ρ => w (ρ,t)) 0 r :=
      Wiener.LocalEnergy.Degenerate.clipped_power_hasDerivAt_zero a.property hq
        (continuousAt_const.sub continuousAt_id) hcase
    refine ⟨ht0, hr0, ?_⟩
    change |deriv (fun ρ => w (ρ,t)) r| ^ (p.val.val - 2) * deriv (fun ρ => w (ρ,t)) r = 0
    rw [hr0.deriv, mul_zero]
  · intro t ht
    have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
    exact ⟨Wiener.LocalEnergy.Degenerate.exterior_flux_left_corner p a.val (d t) a.property,
      Wiener.LocalEnergy.Degenerate.exterior_flux_right_corner p a.val (d t) a.property,
      neg_nonpos.mpr (Real.rpow_nonneg (mul_pos a.property hq).le _),
      Wiener.LocalEnergy.Degenerate.exterior_flux_front_limit p a.val (d t) a.property⟩
  · exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_continuous p a.val R.val b).continuousOn
  · intro x t hx ht
    refine ⟨?_, rfl⟩
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_vector_flux p.val x
      (deriv (fun r => w (r,t)) (PParabolic.spatialLength x)) (lt_trans R.property hx)
  · intro phi hphi
    refine ⟨?_, ?_⟩
    · have hLfun : L = fun z : PParabolic.Space n × ℝ =>
          if 0 < d z.2 - PParabolic.spatialLength z.1 ∧ d z.2 - PParabolic.spatialLength z.1 < 1 then
            a.val ^ (p.val.val - 1) * q ^ p.val.val *
                (d z.2 - PParabolic.spatialLength z.1) ^ (1 / (p.val.val - 2)) +
              ((n : ℝ) - 1) * (-(a.val * q) ^ (p.val.val - 1) *
                (d z.2 - PParabolic.spatialLength z.1) ^ q) / PParabolic.spatialLength z.1 else 0 := by
        funext z
        exact Wiener.LocalEnergy.Degenerate.exterior_classical_density_formula p a.val (d z.2) (PParabolic.spatialLength z.1) a.property
      rw [hLfun]
      exact Wiener.LocalEnergy.Degenerate.exterior_classical_density_integrable p a.val R.val b T a.property R.property phi
    · have hLfun : L = fun z : PParabolic.Space n × ℝ =>
          if 0 < d z.2 - PParabolic.spatialLength z.1 ∧ d z.2 - PParabolic.spatialLength z.1 < 1 then
            a.val ^ (p.val.val - 1) * q ^ p.val.val *
                (d z.2 - PParabolic.spatialLength z.1) ^ (1 / (p.val.val - 2)) +
              ((n : ℝ) - 1) * (-(a.val * q) ^ (p.val.val - 1) *
                (d z.2 - PParabolic.spatialLength z.1) ^ q) / PParabolic.spatialLength z.1 else 0 := by
        funext z
        exact Wiener.LocalEnergy.Degenerate.exterior_classical_density_formula p a.val (d z.2) (PParabolic.spatialLength z.1) a.property
      have hrestrictL : (∫ y, L y * phi.val y ∂volume.restrict
          ({x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T)) = ∫ y, L y * phi.val y := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        rw [image_eq_zero_of_notMem_tsupport (fun hz => hy (phi.property.2.2 hz)), mul_zero]
      have hrestrictF : (∫ y, inner ℝ (PParabolic.Equation.pFlux p.val (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y)
          ∂volume.restrict ({x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T)) =
          ∫ y, inner ℝ (PParabolic.Equation.pFlux p.val (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y = 0 := by
          apply PiLp.ext
          intro i
          change fderiv ℝ phi.val y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
          rw [fderiv_of_notMem_tsupport ℝ (fun hz => hy (phi.property.2.2 hz)), zero_apply]
        rw [hg, inner_zero_right]
      rw [hrestrictL, hrestrictF, hLfun]
      have hd : ContDiff ℝ 1 d :=
        contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
      exact Wiener.LocalEnergy.Degenerate.exterior_cap_spatial_test p a.val a.property d hd phi.val phi.property.1 phi.property.2.1 hphi
        (fun z hz => lt_trans R.property (phi.property.2.2 hz).1)
  · refine ⟨?_, ?_⟩
    · exact Wiener.LocalEnergy.Degenerate.exterior_wave_raw_energy p a R b T
    · intro phi hphi
      let H := fun z : PParabolic.Space n × ℝ => if 0 < d z.2 - PParabolic.spatialLength z.1 ∧ d z.2 - PParabolic.spatialLength z.1 < 1 then
        a.val ^ (p.val.val - 1) * q ^ p.val.val * (d z.2 - PParabolic.spatialLength z.1) ^ (1 / (p.val.val - 2)) else 0
      have htime_slices (x : PParabolic.Space n) :
          (∫ t in Ioo b T, B (x,t) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val (x,t)) =
            -(∫ t in Ioo b T, H (x,t) * phi.val (x,t)) := by
        let psi := fun t : ℝ => phi.val (x,t)
        have hpsi : ContDiff ℝ (⊤ : ℕ∞) psi :=
          phi.property.1.comp (contDiff_const.prodMk contDiff_id)
        have hs : tsupport psi ⊆ Ioo b T := by
          intro t ht
          have hz : (x,t) ∈ tsupport phi.val :=
            tsupport_comp_subset_preimage (f := fun u : ℝ => (x,u)) phi.val
              (continuous_const.prodMk continuous_id) ht
          exact (phi.property.2.2 hz).2
        have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_source_time_test p a.val R.val b T (PParabolic.spatialLength x)
          a.property hbT psi (hpsi.of_le (by simp)) hs
        have he : deriv psi = fun t : ℝ => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val (x,t) :=
          funext fun t => Wiener.LocalEnergy.Degenerate.exterior_smooth_test_time_derivative phi.val phi.property.1 x t
        dsimp only at hh
        rw [he] at hh
        exact hh
      have hLH (z : PParabolic.Space n × ℝ) (hz : z ∈ {x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T) :
          L z ≤ H z := by
        have he : L z = if 0 < d z.2 - PParabolic.spatialLength z.1 ∧ d z.2 - PParabolic.spatialLength z.1 < 1 then
            a.val ^ (p.val.val - 1) * q ^ p.val.val *
                (d z.2 - PParabolic.spatialLength z.1) ^ (1 / (p.val.val - 2)) +
              ((n : ℝ) - 1) * (-(a.val * q) ^ (p.val.val - 1) *
                (d z.2 - PParabolic.spatialLength z.1) ^ q) / PParabolic.spatialLength z.1 else 0 :=
          Wiener.LocalEnergy.Degenerate.exterior_classical_density_formula p a.val (d z.2) (PParabolic.spatialLength z.1) a.property
        rw [he]
        exact Wiener.LocalEnergy.Degenerate.exterior_classical_density_le_time hn p a.val (d z.2) (PParabolic.spatialLength z.1)
          a.property (lt_trans R.property hz.1)
      have hd : ContDiff ℝ 1 d :=
        contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
      have hBi : Integrable (fun z => B z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val z) volume :=
        Wiener.LocalEnergy.Degenerate.exterior_time_pairing_integrable p a.val R.val b phi.val phi.property.1 phi.property.2.1
      have hHi : Integrable (fun z => H z * phi.val z) volume :=
        Wiener.LocalEnergy.Degenerate.exterior_time_density_pairing_integrable p a.val R.val b a.property phi.val
          phi.property.1.continuous phi.property.2.1
      have hFi : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p.val (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val z)) volume :=
        Wiener.LocalEnergy.Degenerate.exterior_cap_flux_pairing_integrable p a.val a.property d hd phi.val phi.property.1
          phi.property.2.1 (fun z hz => lt_trans R.property (phi.property.2.2 hz).1)
      have htime : (∫ z, B z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val z) = -(∫ z, H z * phi.val z) := by
        have hf := hBi
        have hg := hHi
        rw [Measure.volume_eq_prod] at hf hg
        calc
          (∫ z, B z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val z) =
              ∫ x : PParabolic.Space n, ∫ t : ℝ, B (x,t) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val (x,t) := by
            rw [Measure.volume_eq_prod]
            exact integral_prod _ hf
          _ = ∫ x : PParabolic.Space n, -(∫ t : ℝ, H (x,t) * phi.val (x,t)) := by
            apply integral_congr_ae
            filter_upwards with x
            have hzB (t : ℝ) (ht : t ∉ Ioo b T) : B (x,t) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val (x,t) = 0 := by
              have hnot : (x,t) ∉ tsupport phi.val := fun hz => ht (phi.property.2.2 hz).2
              have he : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val (x,t) = 0 := by
                change fderiv ℝ phi.val (x,t) (0,1) = 0
                rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply]
              rw [he, mul_zero]
            have hzH (t : ℝ) (ht : t ∉ Ioo b T) : H (x,t) * phi.val (x,t) = 0 := by
              rw [image_eq_zero_of_notMem_tsupport (fun hz => ht (phi.property.2.2 hz).2), mul_zero]
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzB,
              ← setIntegral_eq_integral_of_forall_compl_eq_zero hzH]
            exact htime_slices x
          _ = -(∫ z, H z * phi.val z) := by
            rw [integral_neg]
            congr 1
            rw [Measure.volume_eq_prod]
            exact (integral_prod _ hg).symm
      have hLfun : L = fun z : PParabolic.Space n × ℝ =>
          if 0 < d z.2 - PParabolic.spatialLength z.1 ∧ d z.2 - PParabolic.spatialLength z.1 < 1 then
            a.val ^ (p.val.val - 1) * q ^ p.val.val *
                (d z.2 - PParabolic.spatialLength z.1) ^ (1 / (p.val.val - 2)) +
              ((n : ℝ) - 1) * (-(a.val * q) ^ (p.val.val - 1) *
                (d z.2 - PParabolic.spatialLength z.1) ^ q) / PParabolic.spatialLength z.1 else 0 := by
        funext z
        exact Wiener.LocalEnergy.Degenerate.exterior_classical_density_formula p a.val (d z.2) (PParabolic.spatialLength z.1) a.property
      have hLrestricted : Integrable (fun z => L z * phi.val z)
          (volume.restrict ({x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T)) := by
        rw [hLfun]
        exact Wiener.LocalEnergy.Degenerate.exterior_classical_density_integrable p a.val R.val b T a.property R.property phi
      have hLi : Integrable (fun z => L z * phi.val z) volume := by
        apply (integrableOn_iff_integrable_of_support_subset (s := {x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T) ?_).mp hLrestricted
        intro z hz
        exact phi.property.2.2 (subset_tsupport phi.val (right_ne_zero_of_mul hz))
      have hcompare : (∫ z, L z * phi.val z) ≤ ∫ z, H z * phi.val z := by
        apply integral_mono hLi hHi
        intro z
        change L z * phi.val z ≤ H z * phi.val z
        by_cases hz : z ∈ tsupport phi.val
        · exact mul_le_mul_of_nonneg_right (hLH z (phi.property.2.2 hz)) (hphi z)
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
      have hspatial : -(∫ z, L z * phi.val z) ≤
          ∫ z, inner ℝ (PParabolic.Equation.pFlux p.val (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val z) := by
        rw [hLfun]
        exact Wiener.LocalEnergy.Degenerate.exterior_cap_spatial_test p a.val a.property d hd phi.val phi.property.1 phi.property.2.1 hphi
          (fun z hz => lt_trans R.property (phi.property.2.2 hz).1)
      have hzero : ∀ z : PParabolic.Space n × ℝ, z ∉ ({x : PParabolic.Space n | R.val < PParabolic.spatialLength x} ×ˢ Ioo b T) →
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val B G phi.val z = 0 := by
        intro z hz
        have hnot : z ∉ tsupport phi.val := fun ht => hz (phi.property.2.2 ht)
        have he : fderiv ℝ phi.val z = 0 := fderiv_of_notMem_tsupport ℝ hnot
        have ht : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val z = 0 := by
          change fderiv ℝ phi.val z (0,1) = 0
          rw [he, zero_apply]
        have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val z = 0 := by
          apply PiLp.ext
          intro i
          change fderiv ℝ phi.val z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
          rw [he, zero_apply]
        rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, ht, hg, mul_zero, inner_zero_right, zero_add]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      change 0 ≤ ∫ z, -B z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val z +
        inner ℝ (PParabolic.Equation.pFlux p.val (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val z)
      simp_rw [neg_mul]
      have hnegBi : Integrable (fun z => -(B z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val z)) volume := by
        simpa only [Pi.neg_def] using hBi.neg
      rw [integral_add hnegBi hFi, integral_neg, htime, neg_neg]
      linarith only [hcompare, hspatial]
end Wiener.LocalEnergy.Degenerate
