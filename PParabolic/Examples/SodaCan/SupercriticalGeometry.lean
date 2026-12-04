/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.SingularRatio
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import Mathlib.Topology.Basic
import Mathlib.Tactic
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples

open Wiener.Sufficiency Filter
open scoped Topology

private theorem soda_can_intrinsic_radius_rpow (p : PParabolic.Exponent)
    (j : ℕ) (q : ℝ) (hq : 0 < q) (l : ℝ) :
    PParabolic.intrinsicRadius p j q hq ^ l =
      q ^ (l * (p.val - 2) / p.val) *
        PParabolic.intrinsicTime j ^ (l / p.val) := by
  have ht := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hbase : 0 < q ^ (p.val - 2) * PParabolic.intrinsicTime j :=
    mul_pos (Real.rpow_pos_of_pos hq _) ht
  calc
    PParabolic.intrinsicRadius p j q hq ^ l =
        (q ^ (p.val - 2) * PParabolic.intrinsicTime j) ^ (1 / p.val * l) := by
      dsimp [PParabolic.intrinsicRadius]
      exact (Real.rpow_mul hbase.le (1 / p.val) l).symm
    _ = (q ^ (p.val - 2)) ^ (1 / p.val * l) *
        PParabolic.intrinsicTime j ^ (1 / p.val * l) :=
      Real.mul_rpow (Real.rpow_nonneg hq.le _) ht.le
    _ = q ^ (l * (p.val - 2) / p.val) *
        PParabolic.intrinsicTime j ^ (l / p.val) := by
      rw [← Real.rpow_mul hq.le (p.val - 2) (1 / p.val * l)]
      congr 2 <;> ring

private theorem soda_can_supercritical_ratio_identity (p : PParabolic.Exponent)
    (j : ℕ) (q : ℝ) (hq : 0 < q) (l theta : ℝ) :
    theta * PParabolic.intrinsicRadius p j q hq ^ l / PParabolic.intrinsicTime j =
      theta * q ^ (l * (p.val - 2) / p.val) *
        PParabolic.intrinsicTime j ^ ((l - p.val) / p.val) := by
  have ht := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  rw [soda_can_intrinsic_radius_rpow]
  calc
    theta * (q ^ (l * (p.val - 2) / p.val) *
        PParabolic.intrinsicTime j ^ (l / p.val)) / PParabolic.intrinsicTime j =
      theta * q ^ (l * (p.val - 2) / p.val) *
        (PParabolic.intrinsicTime j ^ (l / p.val) / PParabolic.intrinsicTime j) := by ring
    _ = theta * q ^ (l * (p.val - 2) / p.val) *
        PParabolic.intrinsicTime j ^ (l / p.val - 1) := by
      congr 2
      calc
        PParabolic.intrinsicTime j ^ (l / p.val) / PParabolic.intrinsicTime j =
            PParabolic.intrinsicTime j ^ (l / p.val) / PParabolic.intrinsicTime j ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = PParabolic.intrinsicTime j ^ (l / p.val - 1) :=
          (Real.rpow_sub ht _ _).symm
    _ = theta * q ^ (l * (p.val - 2) / p.val) *
        PParabolic.intrinsicTime j ^ ((l - p.val) / p.val) := by
      congr 2
      field_simp [p.pos.ne']

private theorem intrinsic_time_tendsto_zero :
    Tendsto PParabolic.intrinsicTime atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) atTop (𝓝 0)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- In the supercritical case l>p, the soda-can profile is eventually above
the tested intrinsic ball radius. -/
theorem _root_.PParabolic.Examples.Internal.Examples.soda_can_regular_supercritical_geometry {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2 < p.val) (hpn : p.val < n)
    (l theta a Cstar : ℝ) (hlp : p.val < l) (_htheta : 0 < theta)
    (ha : 0 < a) (hCstar : 0 < Cstar) :
    ∃ q0 : ℝ, ∃ hq0 : 0 < q0,
      q0 = PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar * a ∧
      q0 ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar * a ∧
      PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar * a ≤ a ∧
      (∀ j : ℕ,
        theta * PParabolic.intrinsicRadius p j q0 hq0 ^ l / PParabolic.intrinsicTime j =
          theta * q0 ^ (l * (p.val - 2) / p.val) *
            PParabolic.intrinsicTime j ^ ((l - p.val) / p.val)) ∧
      Tendsto (fun j : ℕ =>
        theta * PParabolic.intrinsicRadius p j q0 hq0 ^ l / PParabolic.intrinsicTime j)
        atTop (𝓝 0) ∧
      ∃ j0 : ℕ, 1 ≤ j0 ∧
        ∀ j : ℕ, j0 ≤ j →
          theta * PParabolic.intrinsicRadius p j q0 hq0 ^ l ≤ PParabolic.intrinsicTime j := by
  let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
    (by norm_num) (by norm_num) hCstar
  let q0 := eta * a
  have heta := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 2) Cstar hn p.one_lt hpn
    (by norm_num) (by norm_num) hCstar
  have hq0 : 0 < q0 := mul_pos heta.2.1 ha
  have hq0a : q0 ≤ a := by
    dsimp [q0]
    have : eta ≤ 1 := by linarith [heta.2.2]
    nlinarith [ha]
  have hα : 0 < (l - p.val) / p.val :=
    div_pos (sub_pos.mpr hlp) p.pos
  have hpow : Tendsto
      (fun j : ℕ => PParabolic.intrinsicTime j ^ ((l - p.val) / p.val)) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) ^ ((l - p.val) / p.val) = 0 :=
      Real.zero_rpow (ne_of_gt hα)
    change Tendsto ((fun x : ℝ => x ^ ((l - p.val) / p.val)) ∘ PParabolic.intrinsicTime)
      atTop (𝓝 0)
    simpa only [Function.comp_apply, hzero] using
      (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp
        Wiener.Examples.intrinsic_time_tendsto_zero
  have hratio : Tendsto (fun j : ℕ =>
      theta * PParabolic.intrinsicRadius p j q0 hq0 ^ l / PParabolic.intrinsicTime j)
      atTop (𝓝 0) := by
    have hformula (j : ℕ) :=
      Wiener.Examples.soda_can_supercritical_ratio_identity p j q0 hq0 l theta
    have hfun :
        (fun j : ℕ => theta * PParabolic.intrinsicRadius p j q0 hq0 ^ l / PParabolic.intrinsicTime j) =
          fun j : ℕ => theta * q0 ^ (l * (p.val - 2) / p.val) *
            PParabolic.intrinsicTime j ^ ((l - p.val) / p.val) := by
      funext j
      exact hformula j
    rw [hfun]
    simpa only [mul_zero] using
      hpow.const_mul (theta * q0 ^ (l * (p.val - 2) / p.val))
  have hratio_formula (j : ℕ) :=
    Wiener.Examples.soda_can_supercritical_ratio_identity p j q0 hq0 l theta
  have hlt : ∀ᶠ j : ℕ in atTop,
      theta * PParabolic.intrinsicRadius p j q0 hq0 ^ l / PParabolic.intrinsicTime j < 1 :=
    hratio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨j1, hj1⟩ := Filter.eventually_atTop.1 hlt
  let j0 := max 1 j1
  refine ⟨q0, hq0, ?_, ?_, ?_, hratio_formula, hratio, j0, ?_, ?_⟩
  · rfl
  · rfl
  ·
    have : PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 2) Cstar hn p.one_lt hpn
        (by norm_num) (by norm_num) hCstar ≤ 1 := by linarith [heta.2.2]
    nlinarith [ha]
  · dsimp [j0]
    omega
  · intro j hj
    have hj1' : j1 ≤ j := by dsimp [j0] at hj; omega
    have hs : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q0 hq0).1
    have hratio1 := hj1 j hj1'
    have hnum := (div_lt_iff₀ hs).mp hratio1
    nlinarith

end Wiener.Examples
