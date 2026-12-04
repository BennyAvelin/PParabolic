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

/-
The ratio-admissibility statement at sigma = 1/8.
   The implication retains the height ratio premise, both geometric premises,
   and the complete conclusion.
-/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.singularPowerRatioAdmissibilityClaim
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 1 ≤ j)
    (q : ℝ) (hq : 0 < q) (r : ℝ) (y : PParabolic.Space n) : Prop :=
  q ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
      (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
      (by norm_num : 0 < (1 / 8 : ℝ)) (by norm_num : (1 / 8 : ℝ) < 1)
      T.threshold_pos * a →
  closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ⊆ PParabolic.euclideanBall r →
  closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ×ˢ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
    PParabolic.intrinsicTestSet T j q hq →
  q ∈ Ioc (0 : ℝ) a ∧
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inl hp) T a ha j q hq > T.threshold * q * r ^ n ∧
    q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inl hp) T a ha j ∧
    q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j

private theorem singular_power_cutoff_identity
    (p C beta s : ℝ) (hp2 : p < 2) (hC : 0 < C) (hs : 0 < s) :
    (((4 ^ p * C ^ p * 4 ^ (p * beta)) ^ (-1 / (2 - p))) *
      s ^ ((1 - p * beta) / (2 - p))) ^ (p - 2) * s =
        (4 * C * (4 * s) ^ beta) ^ p := by
  let c₁ : ℝ := (4 ^ p * C ^ p * 4 ^ (p * beta)) ^ (-1 / (2 - p))
  let alpha : ℝ := (1 - p * beta) / (2 - p)
  have hbase : 0 < 4 ^ p * C ^ p * 4 ^ (p * beta) := by
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos hC _)) (Real.rpow_pos_of_pos (by norm_num) _)
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos hbase _
  have hc₁pow : c₁ ^ (p - 2) = 4 ^ p * C ^ p * 4 ^ (p * beta) := by
    dsimp [c₁]
    rw [← Real.rpow_mul hbase.le]
    have hexp : (-1 / (2 - p)) * (p - 2) = 1 := by
      field_simp [ne_of_gt (sub_pos.mpr (by linarith : p < 2))]
      ring
    rw [hexp, Real.rpow_one]
  have halpha : alpha * (p - 2) = p * beta - 1 := by
    dsimp [alpha]
    field_simp [ne_of_gt (sub_pos.mpr (by linarith : p < 2))]
    ring
  have hleft : (c₁ * s ^ alpha) ^ (p - 2) * s =
      c₁ ^ (p - 2) * s ^ (alpha * (p - 2) + 1) := by
    calc
      (c₁ * s ^ alpha) ^ (p - 2) * s =
          c₁ ^ (p - 2) * (s ^ (alpha * (p - 2)) * s) := by
        rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hs.le alpha),
          ← Real.rpow_mul hs.le alpha (p - 2)]
        ring
      _ = c₁ ^ (p - 2) * s ^ (alpha * (p - 2) + 1) := by
        rw [← Real.rpow_add_one hs.ne' (alpha * (p - 2))]
  have htarget : (4 * C * (4 * s) ^ beta) ^ p =
      4 ^ p * C ^ p * 4 ^ (p * beta) * s ^ (p * beta) := by
    have hfourC : (4 * C) ^ p = 4 ^ p * C ^ p := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hC.le]
    have hfourS : (4 * s) ^ (beta * p) =
        4 ^ (p * beta) * s ^ (p * beta) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hs.le]
      rw [show beta * p = p * beta by ring]
    calc
      (4 * C * (4 * s) ^ beta) ^ p =
          (4 * C) ^ p * ((4 * s) ^ beta) ^ p := by
        rw [Real.mul_rpow (by positivity : 0 ≤ 4 * C)
          (Real.rpow_nonneg (by positivity : 0 ≤ 4 * s) beta)]
      _ = 4 ^ p * C ^ p * (4 * s) ^ (beta * p) := by
        rw [hfourC, Real.rpow_mul (by positivity : 0 ≤ 4 * s)]
      _ = 4 ^ p * C ^ p * 4 ^ (p * beta) * s ^ (p * beta) := by
        rw [hfourS]
        ring
  calc
    (c₁ * s ^ alpha) ^ (p - 2) * s =
        c₁ ^ (p - 2) * s ^ (alpha * (p - 2) + 1) := hleft
    _ = 4 ^ p * C ^ p * 4 ^ (p * beta) * s ^ (p * beta) := by
      rw [hc₁pow, halpha]
      congr 2
      ring
    _ = (4 * C * (4 * s) ^ beta) ^ p := htarget.symm

private theorem singular_power_radius_lower_bound
    {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) (j : ℕ) (q : ℝ) (hq : 0 < q)
    (hcut : q ≤
      (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val)) *
        PParabolic.intrinsicTime j ^ ((1 - p.val * beta) / (2 - p.val))) :
    C * (4 * PParabolic.intrinsicTime j) ^ beta ≤
      PParabolic.intrinsicRadius p j q hq / 4 := by
  let s : ℝ := PParabolic.intrinsicTime j
  let alpha : ℝ := (1 - p.val * beta) / (2 - p.val)
  let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
  let cutoff : ℝ := c₁ * s ^ alpha
  let r : ℝ := PParabolic.intrinsicRadius p j q hq
  have hs : 0 < s := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hr : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hbase : 0 < 4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta) := by
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos hC _)) (Real.rpow_pos_of_pos (by norm_num) _)
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos hbase _
  have hcutpos : 0 < cutoff := mul_pos hc₁ (Real.rpow_pos_of_pos hs _)
  have hcut' : q ≤ cutoff := by simpa [cutoff, c₁, s, alpha] using hcut
  have hqpow : cutoff ^ (p.val - 2) ≤ q ^ (p.val - 2) :=
    Real.rpow_le_rpow_of_nonpos hq hcut' (sub_nonpos.mpr (by linarith [hp.2]))
  have hrpow : r ^ p.val = q ^ (p.val - 2) * s := by
    have hid := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.2
    have hcancel : q ^ (2 - p.val) * q ^ (p.val - 2) = 1 := by
      rw [← Real.rpow_add hq, show (2 - p.val) + (p.val - 2) = 0 by ring,
        Real.rpow_zero]
    calc
      r ^ p.val = 1 * r ^ p.val := by ring
      _ = (q ^ (2 - p.val) * q ^ (p.val - 2)) * r ^ p.val := by rw [hcancel]
      _ = q ^ (p.val - 2) * (q ^ (2 - p.val) * r ^ p.val) := by ring
      _ = q ^ (p.val - 2) * s := by rw [hid]
  have htargetpow : (4 * C * (4 * s) ^ beta) ^ p.val ≤ r ^ p.val := by
    calc
      (4 * C * (4 * s) ^ beta) ^ p.val = cutoff ^ (p.val - 2) * s := by
        dsimp [cutoff, c₁, s, alpha]
        exact (singular_power_cutoff_identity p.val C beta (PParabolic.intrinsicTime j)
          hp.2 hC hs).symm
      _ ≤ q ^ (p.val - 2) * s := mul_le_mul_of_nonneg_right hqpow hs.le
      _ = r ^ p.val := hrpow.symm
  have hroot : 4 * C * (4 * s) ^ beta ≤ r :=
    (Real.rpow_le_rpow_iff (by positivity) hr.le p.pos).1 htargetpow
  have hmargin : 4 * C * (4 * s) ^ beta / 4 ≤ r / 4 := by
    exact div_le_div_of_nonneg_right hroot (by norm_num)
  calc
    C * (4 * PParabolic.intrinsicTime j) ^ beta = (4 * C * (4 * s) ^ beta) / 4 := by
      dsimp [s]
      ring
    _ ≤ r / 4 := hmargin

private theorem singular_power_offset_closed_ball_eq {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    closure (PParabolic.Examples.euclideanBallAt ((r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn) (r / 8)) =
      PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
  rw [PParabolic.Examples.closure_euclideanBallAt_eq ((r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn)
    (by positivity)]
  rfl

/-- The fixed witness in the singular lower bound is admissible and places its
offset closed ball in the intrinsic test compact. Its admissibility assumes the
ratio-admissibility statement `staged_eq_g_singular_ratio_admissibility`. -/
theorem _root_.PParabolic.Examples.Internal.Examples.singular_power_lower_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (C beta : ℝ) (hC : 0 < C) (hbeta : 0 < beta)
    (T : PParabolic.IntrinsicData n p) (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C beta) :
    let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
    ∀ (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 3 ≤ j),
      let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt
        (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
        (by norm_num : 0 < (1 / 8 : ℝ)) (by norm_num : (1 / 8 : ℝ) < 1)
        T.threshold_pos
      let s := PParabolic.intrinsicTime j
      let q := min (eta * a) (c₁ * s ^ ((1 - p.val * beta) / (2 - p.val)))
      let hq : 0 < q := by
        have heta : 0 < eta :=
          (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn p.one_lt
            (lt_of_lt_of_le hp.2 (by exact_mod_cast hn))
            (by norm_num) (by norm_num) T.threshold_pos).2.1
        have hc₁ : 0 < c₁ := by
          dsimp [c₁]
          exact Real.rpow_pos_of_pos
            (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_pos_of_pos hC _)) (Real.rpow_pos_of_pos (by norm_num) _)) _
        have hs : 0 < s := by
          dsimp [s, PParabolic.intrinsicTime]
          positivity
        exact lt_min (mul_pos heta ha) (mul_pos hc₁ (Real.rpow_pos_of_pos hs _))
      let r := PParabolic.intrinsicRadius p j q hq
      let y := (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
      let hj₁ : 1 ≤ j := by omega
      (staged_eq_g_singular_ratio_admissibility :
        PParabolic.Examples.Internal.Examples.singularPowerRatioAdmissibilityClaim hn p hp T a ha j hj₁ q hq r y) →
      0 < q ∧
      q ≤ eta * a ∧
      C * (4 * s) ^ beta ≤ r / 4 ∧
      closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ×ˢ Icc (-4 * s) (-2 * s) ⊆
        PParabolic.intrinsicTestSet T j q hq ∧
      q ∈ Ioc (0 : ℝ) a ∧
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inl hp) T a ha j q hq > T.threshold * q * r ^ n ∧
        q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inl hp) T a ha j ∧
        q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j := by
  dsimp only
  intro a ha j _hj staged_eq_g_singular_ratio_admissibility
  have hpUpper : p.val < n := lt_of_lt_of_le hp.2 (by exact_mod_cast hn)
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt hpUpper
    (by norm_num) (by norm_num) T.threshold_pos
  let s : ℝ := PParabolic.intrinsicTime j
  let c₁ : ℝ := (4 ^ p.val * C ^ p.val * 4 ^ (p.val * beta)) ^ (-1 / (2 - p.val))
  let alpha : ℝ := (1 - p.val * beta) / (2 - p.val)
  let q : ℝ := min (eta * a) (c₁ * s ^ alpha)
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    exact Real.rpow_pos_of_pos
      (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos hC _)) (Real.rpow_pos_of_pos (by norm_num) _)) _
  have hs : 0 < s := by
    dsimp [s, PParabolic.intrinsicTime]
    positivity
  have heta : 0 < PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / 8) T.threshold hn p.one_lt hpUpper
      (by norm_num) (by norm_num) T.threshold_pos :=
    (PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val (1 / 8) T.threshold hn p.one_lt hpUpper
      (by norm_num) (by norm_num) T.threshold_pos).2.1
  have hq : 0 < q := lt_min (mul_pos heta ha)
    (mul_pos hc₁ (Real.rpow_pos_of_pos hs _))
  have hqEta : q ≤ eta * a := min_le_left _ _
  have hcut : q ≤ c₁ * s ^ alpha := min_le_right _ _
  have hradius := Wiener.Examples.singular_power_radius_lower_bound p hp C beta hC j q hq (by
    simpa [c₁, s, alpha] using hcut)
  let r : ℝ := PParabolic.intrinsicRadius p j q hq
  let y : PParabolic.Space n := (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
  have hclosed : closure (PParabolic.Examples.euclideanBallAt y (r / 8)) = PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
    dsimp [y, r]
    exact Wiener.Examples.singular_power_offset_closed_ball_eq hn (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hoffset := PParabolic.Examples.Internal.Examples.power_domain_offset_ball_in_test_set hn p C beta hC hbeta j
    (by omega) q hq hradius
  have hopen : PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ⊆ PParabolic.euclideanBall r := by
    simpa [r] using hoffset.2.1
  have hball : closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ⊆ PParabolic.euclideanBall r := by
    rw [hclosed]
    exact hopen
  have hoffsetK : closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ×ˢ Icc (-4 * s) (-2 * s) ⊆
      (PParabolic.Examples.powerDomain (n := n) C beta)ᶜ := by
    intro z hz
    have hz' : z ∈ PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r ×ˢ Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) := by
      rw [hclosed] at hz
      simpa [s, r] using hz
    exact (hoffset.2.2 hz').1
  have hK : closure (PParabolic.Examples.euclideanBallAt y (r / 8)) ×ˢ Icc (-4 * s) (-2 * s) ⊆
      PParabolic.intrinsicTestSet T j q hq := by
    intro z hz
    change z ∈ T.thetaᶜ ∩
      (closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j))
    rw [hT]
    refine ⟨hoffsetK hz, ?_⟩
    rcases hz with ⟨hx, ht⟩
    have hx' : z.1 ∈ PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by simpa [hclosed] using hx
    exact ⟨subset_closure (hopen hx'), by simpa [s] using ht⟩
  have hstage := staged_eq_g_singular_ratio_admissibility
    (by simpa [eta] using hqEta) hball hK
  refine ⟨hq, hqEta, hradius, hK, ?_⟩
  simpa [eta, s, c₁, alpha, q, r, y] using hstage

end Wiener.Examples
