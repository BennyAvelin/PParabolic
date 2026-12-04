/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.PowerDomain.GeometricBounds
public import PParabolic.Examples.Geometry.ClosedBall
public import PParabolic.Examples.BallBand.SingularRatio
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Capacity.IntrinsicCapacity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Set
open scoped Topology

private theorem singular_power_spatial_add_le {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x + y) ≤ PParabolic.spatialLength x + PParabolic.spatialLength y := by
  have hxy : PParabolic.HilbertVec.ofVec (x + y) = PParabolic.HilbertVec.ofVec x + PParabolic.HilbertVec.ofVec y := by
    ext i
    rfl
  rw [PParabolic.Analysis.spatialLength_eq_norm, hxy]
  calc
    ‖PParabolic.HilbertVec.ofVec x + PParabolic.HilbertVec.ofVec y‖ ≤
        ‖PParabolic.HilbertVec.ofVec x‖ + ‖PParabolic.HilbertVec.ofVec y‖ := norm_add_le _ _
    _ = PParabolic.spatialLength x + PParabolic.spatialLength y := by
      rw [← PParabolic.Analysis.spatialLength_eq_norm, ← PParabolic.Analysis.spatialLength_eq_norm]

private theorem singular_power_spatial_sub_symm {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x - y) = PParabolic.spatialLength (y - x) := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  have hxy : PParabolic.HilbertVec.ofVec (x - y) = -PParabolic.HilbertVec.ofVec (y - x) := by
    ext i
    simp [PParabolic.HilbertVec.ofVec]
  rw [hxy, norm_neg]

private theorem singular_power_first_unit_length {n : ℕ} (hn : 2 ≤ n) :
    PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn) = 1 := by
  rw [PParabolic.Analysis.spatialLength_eq_norm]
  simp [PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector, PParabolic.HilbertVec.ofVec]

private theorem singular_power_offset_bounds {n : ℕ} (hn : 2 ≤ n) (r : ℝ)
    (hr : 0 < r) (x : PParabolic.Space n) (hx : x ∈ PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r) :
    3 * r / 8 ≤ PParabolic.spatialLength x ∧ PParabolic.spatialLength x ≤ 5 * r / 8 := by
  let center : PParabolic.Space n := (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
  change PParabolic.spatialLength (x - center) ≤ r / 8 at hx
  have hunit : PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn) = 1 :=
    singular_power_first_unit_length hn
  have hcenter : PParabolic.spatialLength center = r / 2 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    change ‖PParabolic.HilbertVec.ofVecL n ((r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn)‖ = r / 2
    rw [map_smul, norm_smul, PParabolic.HilbertVec.ofVecL_apply,
      ← PParabolic.Analysis.spatialLength_eq_norm (PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn), hunit]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  have hxsum : x = (x - center) + center := by abel
  have hupper := singular_power_spatial_add_le (x - center) center
  rw [← hxsum] at hupper
  have hcentersum : center = (center - x) + x := by abel
  have hlow := singular_power_spatial_add_le (center - x) x
  rw [← hcentersum, singular_power_spatial_sub_symm center x] at hlow
  constructor <;> rw [hcenter] at * <;> nlinarith

private theorem singular_power_offset_closed_ball_eq {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    closure (PParabolic.Examples.euclideanBallAt ((r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn) (r / 8)) =
      PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
  rw [PParabolic.Examples.closure_euclideanBallAt_eq ((r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn)
    (by positivity)]
  rfl

/-- For a critical-radius domain, the fixed intrinsic increment gives the
offset closed ball in every sufficiently late test compact.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.singular_power_critical_radius_ball_inclusion
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (_hΘopen : IsOpen Θ)
    (_hΘbounded : Bornology.IsBounded Θ)
    (_hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
    (C t₀ : ℝ) (hC : 0 < C) (_ht₀ : 0 < t₀)
    (hsections : ∀ t : ℝ, -t₀ < t → t < 0 →
      ∀ x : PParabolic.Space n, (x, t) ∈ Θ →
        PParabolic.spatialLength x ≤ C * (-t) ^ (1 / p.val))
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = Θ) :
    ∀ (a : ℝ) (ha : 0 < a),
      let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold
        hn p.one_lt (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
        (by norm_num : 0 < (1 / 8 : ℝ)) (by norm_num : (1 / 8 : ℝ) < 1)
        T.threshold_pos
      let c₁ := (4 ^ p.val * C ^ p.val * 4) ^ (-1 / (2 - p.val))
      let q := min (eta * a) c₁
      0 < q ∧ q ≤ eta * a ∧
        ∀ j : ℕ, 4 * PParabolic.intrinsicTime j < t₀ →
          let hq : 0 < q := lt_min
            (mul_pos
              (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn p.one_lt
                (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
                (by norm_num) (by norm_num) T.threshold_pos).2.1
              (by assumption))
            (Real.rpow_pos_of_pos
              (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
                (Real.rpow_pos_of_pos hC _)) (by norm_num)) _)
          let r := PParabolic.intrinsicRadius p j q hq
          let y := (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
          C * (4 * PParabolic.intrinsicTime j) ^ (1 / p.val) ≤ r / 4 ∧
          (∀ x ∈ closure (PParabolic.Examples.euclideanBallAt y (r / 8)),
            3 * r / 8 ≤ PParabolic.spatialLength x ∧ PParabolic.spatialLength x ≤ 5 * r / 8) ∧
          closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ⊆ PParabolic.euclideanBall r ∧
          closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ×ˢ
            Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
              PParabolic.intrinsicTestSet T j q hq := by
  intro a ha
  dsimp only
  have hpone : 1 < p.val := by
    have hN : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hpc : 1 < 2 * (n : ℝ) / ((n : ℝ) + 1) := by
      rw [lt_div_iff₀ hden]
      nlinarith
    exact lt_trans hpc hp.1
  have hpUpper : p.val < n := lt_of_lt_of_le hp.2 (by exact_mod_cast hn)
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn hpone
    hpUpper (by norm_num) (by norm_num) T.threshold_pos
  let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4) ^ (-1 / (2 - p.val))
  let q : ℝ := min (eta * a) c₁
  have heta : 0 < eta := by
    exact (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn hpone hpUpper
      (by norm_num) (by norm_num) T.threshold_pos).2.1
  have hbase : 0 < 4 ^ p.val * C ^ p.val * 4 := by
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) 
      (Real.rpow_pos_of_pos hC _)) (by norm_num)
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos hbase _
  have hq : 0 < q := lt_min (mul_pos heta ha) hc₁
  have hqa : q ≤ eta * a := min_le_left _ _
  refine ⟨hq, ?_, ?_⟩
  · simpa [eta] using hqa
  · intro j hj
    let s : ℝ := PParabolic.intrinsicTime j
    let r : ℝ := PParabolic.intrinsicRadius p j q hq
    let y : PParabolic.Space n := (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
    have hs : 0 < s := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
    have hr : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
    have hqbound : q ^ (p.val - 2) ≥ 4 ^ p.val * C ^ p.val * 4 := by
      have hqc₁ : q ≤ c₁ := min_le_right _ _
      have hc₁pow : c₁ ^ (p.val - 2) = 4 ^ p.val * C ^ p.val * 4 := by
        dsimp [c₁]
        rw [← Real.rpow_mul hbase.le]
        have hexp : (-1 / (2 - p.val)) * (p.val - 2) = 1 := by
          field_simp [ne_of_gt (sub_pos.mpr hp.2)]
          ring
        rw [hexp, Real.rpow_one]
      have hdec : c₁ ^ (p.val - 2) ≤ q ^ (p.val - 2) := by
        exact Real.rpow_le_rpow_of_nonpos hq hqc₁
          (sub_nonpos.mpr (by linarith [hp.2]))
      exact calc
        4 ^ p.val * C ^ p.val * 4 = c₁ ^ (p.val - 2) := hc₁pow.symm
        _ ≤ q ^ (p.val - 2) := hdec
    have hradpow : r ^ p.val = q ^ (p.val - 2) * s := by
      have hid := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.2
      have hcancel : q ^ (2 - p.val) * q ^ (p.val - 2) = 1 := by
        rw [← Real.rpow_add hq, show (2 - p.val) + (p.val - 2) = 0 by ring,
          Real.rpow_zero]
      calc
        r ^ p.val = 1 * r ^ p.val := by ring
        _ = (q ^ (2 - p.val) * q ^ (p.val - 2)) * r ^ p.val := by rw [hcancel]
        _ = q ^ (p.val - 2) * (q ^ (2 - p.val) * r ^ p.val) := by ring
        _ = q ^ (p.val - 2) * s := by rw [hid]
    have htargetpow : (4 * C * (4 * s) ^ (1 / p.val)) ^ p.val =
        (4 ^ p.val * C ^ p.val * 4) * s := by
      have hexp : (1 / p.val) * p.val = 1 := by field_simp [p.pos.ne']
      rw [Real.mul_rpow (by positivity : 0 ≤ 4 * C)
        (Real.rpow_nonneg (by positivity : 0 ≤ 4 * s) _)]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hC.le]
      rw [← Real.rpow_mul (by positivity : 0 ≤ 4 * s), hexp, Real.rpow_one]
      ring
    have htargetle : (4 * C * (4 * s) ^ (1 / p.val)) ^ p.val ≤ r ^ p.val := by
      rw [htargetpow, hradpow]
      exact mul_le_mul_of_nonneg_right hqbound hs.le
    have hrootle : 4 * C * (4 * s) ^ (1 / p.val) ≤ r :=
      (Real.rpow_le_rpow_iff (by positivity) hr.le p.pos).1 htargetle
    have hrmargin : C * (4 * s) ^ (1 / p.val) ≤ r / 4 := by
      linarith
    have hclosed : closure (PParabolic.Examples.euclideanBallAt y (r / 8)) =
        PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
      dsimp [y, r]
      exact Wiener.Examples.singular_power_offset_closed_ball_eq hn hr
    have hbounds : ∀ x ∈ closure (PParabolic.Examples.euclideanBallAt y (r / 8)),
        3 * r / 8 ≤ PParabolic.spatialLength x ∧ PParabolic.spatialLength x ≤ 5 * r / 8 := by
      intro x hx
      rw [hclosed] at hx
      exact Wiener.Examples.singular_power_offset_bounds hn r hr x hx
    have hopenball : closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ⊆ PParabolic.euclideanBall r := by
      rw [hclosed]
      intro x hx
      change PParabolic.spatialLength x < r
      exact lt_of_le_of_lt (Wiener.Examples.singular_power_offset_bounds hn r hr x hx).2
        (by nlinarith [hr])
    have hcompl : closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ×ˢ
        Icc (-4 * s) (-2 * s) ⊆ T.thetaᶜ := by
      intro z hz
      rcases hz with ⟨hx, ht⟩
      have hxbounds := hbounds z.1 hx
      have htpos : 0 < -z.2 := by nlinarith [hs, ht.2]
      have htupper : -z.2 ≤ 4 * s := by linarith [ht.1]
      have htsec : -t₀ < z.2 ∧ z.2 < 0 := by
        constructor
        · have : -t₀ < -4 * s := by linarith [hj]
          linarith [ht.1]
        · linarith
      intro hzt
      have hΘz : (z.1, z.2) ∈ Θ := by simpa [hT] using hzt
      have hxsection := hsections z.2 htsec.1 htsec.2 z.1 hΘz
      have hpow := Real.rpow_le_rpow htpos.le htupper (one_div_pos.mpr p.pos).le
      have hsectionBound : PParabolic.spatialLength z.1 ≤ C * (4 * s) ^ (1 / p.val) :=
        hxsection.trans (mul_le_mul_of_nonneg_left hpow hC.le)
      linarith [hxbounds.1, hrmargin]
    have hK : closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ×ˢ
        Icc (-4 * s) (-2 * s) ⊆ PParabolic.intrinsicTestSet T j q hq := by
      intro z hz
      rcases hz with ⟨hx, ht⟩
      change z ∈ T.thetaᶜ ∩
        (closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j))
      refine ⟨hcompl ⟨hx, ht⟩, ?_⟩
      exact ⟨subset_closure (hopenball hx), by simpa [s] using ht⟩
    exact ⟨hrmargin, hbounds, hopenball,
      by simpa only [s, r, y, q, eta, c₁] using hK⟩

end Wiener.Examples
