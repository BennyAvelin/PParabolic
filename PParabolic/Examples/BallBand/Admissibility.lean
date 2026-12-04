/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.Normalized
public import PParabolic.Examples.BallBand.SingularRatio
import PParabolic.Boundary.Necessity.CapacityMonotonicityUse
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples
namespace Wiener.Examples.BallBand
end Wiener.Examples.BallBand

public section
noncomputable section
open MeasureTheory Set Wiener.Sufficiency
open scoped ENNReal Topology
namespace Wiener.Examples.BallBand

/-- Every intrinsic increment lies between zero and its height.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.ballBand_omega_bounds {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a := by
  have hbound : BddAbove (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0}) := by
    refine ⟨a,?_⟩
    rintro q (hq | hq)
    · exact hq.2.choose_spec.1
    · simpa only [mem_singleton_iff.mp hq] using ha.le
  constructor
  · exact le_csSup hbound (Or.inr (mem_singleton 0))
  · change sSup (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0}) ≤ a
    apply csSup_le (s := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j ∪ {0}) ⟨0,Or.inr (mem_singleton 0)⟩
    rintro q (hq | hq)
    · exact hq.2.choose_spec.1
    · simpa only [mem_singleton_iff.mp hq] using ha.le

/-- Assuming the radial-profile properties (`staged_radial_profile`), the source
ratio makes a geometric ball-band test admissible for every intrinsic scale
and every positive threshold on the domain. -/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.g_singular_ratio_admissibility
    (staged_radial_profile :
      ∀ {n : ℕ}, 2 ≤ n → (p : PParabolic.Exponent) → 1 < p.val → p.val < n →
      (r sigma g : ℝ) → 0 < r → 0 < sigma → sigma < 1 → 0 < g →
      (y : PParabolic.Space n) →
      (∀ x : PParabolic.Space n, IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma*r))
        (Set.Ioi (PParabolic.spatialLength (x-y)))) ∧
      (∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      (∀ x x', PParabolic.spatialLength (x-y) ≤ PParabolic.spatialLength (x'-y) →
        PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x' ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g))
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j)
    (q : ℝ) (hq : 0 < q)
    (hqeta : q ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpUpper
      hsigma hsigma1 T.threshold_pos * a) (y : PParabolic.Space n)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ⊆
      PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq))
    (hK : closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ×ˢ
      Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q hq) :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      (lt_or_gt_of_ne hneq2).elim (fun h => Or.inl ⟨hpc,h⟩) Or.inr
    q ∈ Ioc (0:ℝ) a ∧
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpStanding T a ha j q hq > T.threshold*q*(PParabolic.intrinsicRadius p j q hq)^n ∧
    q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hpStanding T a ha j ∧
    q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha j := by
  classical
  dsimp only
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    (lt_or_gt_of_ne hneq2).elim (fun h => Or.inl ⟨hpc,h⟩) Or.inr
  let c := PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val sigma hn p.one_lt hpUpper hsigma hsigma1
  let eta := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpUpper hsigma hsigma1 T.threshold_pos
  let r := PParabolic.intrinsicRadius p j q hq
  let s := PParabolic.intrinsicTime j
  have hc : 0 < c := (PParabolic.Examples.Internal.Examples.g_ball_band_mass_constant p.val sigma hn p.one_lt hpUpper hsigma hsigma1).2.1
  have heta := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val sigma T.threshold hn p.one_lt hpUpper hsigma hsigma1 T.threshold_pos
  have hqa : q ≤ a := by
    have he : eta ≤ 1/2 := heta.2.2
    have hhalf : q ≤ (1/2)*a := hqeta.trans (mul_le_mul_of_nonneg_right he ha.le)
    linarith
  have hroot : q/a ≤ (c/T.threshold) ^ (1/(p.val-1)) := by
    apply (div_le_iff₀ ha).mpr
    exact hqeta.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
  have hpone : 0 < p.val-1 := sub_pos.mpr p.one_lt
  have hpow := Real.rpow_le_rpow (div_pos hq ha).le hroot hpone.le
  have hcancel : ((c/T.threshold) ^ (1/(p.val-1))) ^ (p.val-1) = c/T.threshold := by
    rw [← Real.rpow_mul (div_pos hc T.threshold_pos).le]
    have he : (1/(p.val-1))*(p.val-1) = 1 := by field_simp
    rw [he,Real.rpow_one]
  rw [hcancel,Real.div_rpow hq.le ha.le] at hpow
  have hcore : q ^ (p.val-1) * T.threshold ≤ c * a ^ (p.val-1) :=
    (div_le_div_iff₀ (Real.rpow_pos_of_pos ha _) T.threshold_pos).mp hpow
  have hratio : T.threshold ≤ c*(a/q) ^ (p.val-1) := by
    rw [Real.div_rpow ha.le hq.le,← mul_div_assoc]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hq _)).mpr (by simpa only [mul_comm] using hcore)
  obtain ⟨hs,hr,_hid⟩ := PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq
  have hJ : Icc (-4*s) (-2*s) ⊆ Ioo (-5*s) s := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  let dK := PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData T.scale r s sigma a y (-4*s) (-2*s)
    T.four_lt_scale hr hs ha hball hJ
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  have hmono : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dK ≤
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d := by
    exact (PParabolic.Boundary.Internal.Legacy.Necessity.necessity_capacity_monotonicity_use hn p hpStanding d
      dK.compactSet dK.isCompact hK).1
  have hfinite : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d < ⊤ :=
    (PParabolic.Capacity.Internal.Sufficiency.capc_a_finite_cylinder_mass hn p hpStanding T a ha j q hq).1
  have hmonoReal : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dK).toReal ≤
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpStanding T a ha j q hq :=
    ENNReal.toReal_mono hfinite.ne hmono
  have hnorm := PParabolic.Examples.Internal.Examples.BallBand.g_normalized_ball_band staged_radial_profile hn p hpc hpUpper hneq2
    sigma hsigma hsigma1 T a ha j hj q hq hqa y hball
  dsimp only at hnorm
  have hden : 0 < q*r^n := mul_pos hq (pow_pos hr n)
  have hnormd : 2*T.threshold ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpStanding T a ha j q hq / (q*r^n) := by
    calc
      2*T.threshold ≤ 2*(c*(a/q) ^ (p.val-1)) := mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = 2*c*(a/q) ^ (p.val-1) := by ring
      _ ≤ _ := hnorm.trans (div_le_div_of_nonneg_right hmonoReal hden.le)
  have hstrict : T.threshold*q*r^n < PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpStanding T a ha j q hq := by
    have hlt : T.threshold*(q*r^n) < 2*T.threshold*(q*r^n) := by
      have hpos := mul_pos T.threshold_pos hden
      linarith
    simpa only [mul_assoc] using hlt.trans_le ((le_div_iff₀ hden).mp hnormd)
  have hmem : q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hpStanding T a ha j :=
    ⟨hj,hq,hqa,hstrict⟩
  have hbound : BddAbove (PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hpStanding T a ha j ∪ {0}) := by
    refine ⟨a,?_⟩
    rintro x (hx | hx)
    · exact hx.2.choose_spec.1
    · simpa only [mem_singleton_iff.mp hx] using ha.le
  exact ⟨⟨hq,hqa⟩,hstrict,hmem,le_csSup hbound (Or.inl hmem)⟩

end Wiener.Examples.BallBand
