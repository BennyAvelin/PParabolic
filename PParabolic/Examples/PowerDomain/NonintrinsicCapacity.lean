/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.PowerDomain.PowerDomain
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Series.SeriesDivergence
import PParabolic.Examples.PowerDomain.GeometricBounds
import PParabolic.Examples.BallBand.LowerBound
import PParabolic.Examples.BallBand.RadialWeak
import PParabolic.Examples.Geometry.ClosedBall
import PParabolic.Boundary.Necessity.CapacityMonotonicityUse
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples
namespace Wiener.Examples.PowerDomain
end Wiener.Examples.PowerDomain

public section
noncomputable section

namespace Wiener.Examples.PowerDomain
open Wiener Wiener.Sufficiency Wiener.Selection Wiener.Capacity Wiener.Examples.BallBand
open Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal

private theorem intrinsic_one_radius_eq_time_rpow (p : PParabolic.Exponent)
    (j : ℕ) :
    PParabolic.intrinsicRadius p j 1 one_pos = PParabolic.intrinsicTime j ^ (1 / p.val) := by
  simp [PParabolic.intrinsicRadius]

/-- The non-intrinsic height-one capacity bound in the power domain. Its
constant is fixed before the domain coefficient and before all intrinsic data.
The profile estimate gives the stated bound.
-/
private theorem nonintrinsic_capacity_lower {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (C : ℝ), 0 < C → C * 4 ^ (1 / p.val) ≤ 1 / 4 →
      ∀ (L Cstar : ℝ), 4 < L → 0 < Cstar →
      ∀ (T : PParabolic.IntrinsicData n p),
        T.theta = PParabolic.Examples.powerDomain (n := n) C (1 / p.val) →
        T.scale = L → T.threshold = Cstar →
      ∀ (a : ℝ) (ha : 0 < a) (j : ℕ), 3 ≤ j →
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j 1 one_pos ≥
          c * a ^ (p.val - 1) * PParabolic.intrinsicTime j ^ ((n : ℝ) / p.val) := by
  let sigma : ℝ := 1 / 8
  have hsigma : 0 < sigma := by norm_num [sigma]
  have hsigma1 : sigma < 1 := by norm_num [sigma]
  refine ⟨2 * PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val sigma hn p.one_lt hpn hsigma hsigma1,
    ?_, ?_⟩
  · have hc := (PParabolic.Examples.Internal.Examples.g_ball_band_mass_constant p.val sigma hn p.one_lt hpn hsigma hsigma1).2.1
    dsimp [sigma]
    positivity
  · intro C hC hC4 L Cstar hL hCstar T hT hTL hTCstar a ha j hj
    subst L
    let r : ℝ := PParabolic.intrinsicRadius p j 1 one_pos
    let s : ℝ := PParabolic.intrinsicTime j
    let y : PParabolic.Space n := (r / 2) • PParabolic.Examples.Internal.Examples.powerDomainFirstUnitVector hn
    have hr : 0 < r := by
      dsimp [r]
      exact (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j 1 one_pos).2.1
    have hs : 0 < s := by
      dsimp [s, PParabolic.intrinsicTime]
      positivity
    have hβ : 0 < 1 / p.val := one_div_pos.mpr p.pos
    have hβ4 : (4 * s) ^ (1 / p.val) =
        4 ^ (1 / p.val) * s ^ (1 / p.val) :=
      Real.mul_rpow (by norm_num) hs.le
    have hrFormula : r = s ^ (1 / p.val) := by
      dsimp [r, s]
      exact intrinsic_one_radius_eq_time_rpow p j
    have hrad : C * (4 * s) ^ (1 / p.val) ≤ r / 4 := by
      rw [hβ4, hrFormula]
      calc
        C * (4 ^ (1 / p.val) * s ^ (1 / p.val)) =
            (C * 4 ^ (1 / p.val)) * s ^ (1 / p.val) := by ring
        _ ≤ (1 / 4) * s ^ (1 / p.val) :=
          mul_le_mul_of_nonneg_right hC4 (Real.rpow_nonneg hs.le _)
        _ = s ^ (1 / p.val) / 4 := by ring
    have hoffset := PParabolic.Examples.Internal.Examples.power_domain_offset_ball_in_test_set hn p C (1 / p.val)
      hC hβ j (by omega) 1 one_pos (by simpa [r, s] using hrad)
    have hclosedEq :
        closure (PParabolic.Examples.euclideanBallAt y (sigma * r)) = PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
      rw [PParabolic.Examples.closure_euclideanBallAt_eq y (mul_pos hsigma hr)]
      ext x
      simp only [Set.mem_ofPred_eq, PParabolic.Examples.Internal.Examples.powerDomainOffsetBall]
      rw [show sigma * r = r / 8 by dsimp [sigma]; ring]
    have hball : closure (PParabolic.Examples.euclideanBallAt y (sigma * r)) ⊆ PParabolic.euclideanBall r := by
      rw [hclosedEq]
      exact hoffset.2.1
    have htime : -4 * s < -2 * s := by nlinarith
    have hJ : Icc (-4 * s) (-2 * s) ⊆ Ioo (-5 * s) s := by
      intro t ht
      rcases ht with ⟨ht₀, ht₁⟩
      constructor <;> nlinarith [hs]
    have hbandSubset :
        closure (PParabolic.Examples.euclideanBallAt y (sigma * r)) ×ˢ Icc (-4 * s) (-2 * s) ⊆
          PParabolic.intrinsicTestSet T j 1 one_pos := by
      intro z hz
      rcases hz with ⟨hzx, hzt⟩
      have hzx' : z.1 ∈ PParabolic.Examples.Internal.Examples.powerDomainOffsetBall hn r := by
        rw [← hclosedEq]
        exact hzx
      have hgeom := hoffset.2.2 ⟨hzx', hzt⟩
      rcases hgeom with ⟨hnot, ⟨hballOuter, htimeOuter⟩⟩
      change z ∈ T.thetaᶜ ∧
        z ∈ closure (PParabolic.euclideanBall (PParabolic.intrinsicRadius p j 1 one_pos)) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)
      constructor
      · rw [hT]
        exact hnot
      · constructor
        · simpa [r] using hballOuter
        · simpa [s] using htimeOuter
    let d : PParabolic.CapacityDatum n := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j 1 one_pos
    let dBand : PParabolic.CapacityDatum n :=
      PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData T.scale r s sigma a y (-4 * s) (-2 * s) hL hr hs ha hball hJ
    have hbandCompact : IsCompact dBand.compactSet := dBand.isCompact
    have hbandSubset : dBand.compactSet ⊆ d.compactSet := by
      simpa [dBand, d, PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData, PParabolic.Capacity.Sufficiency.intrinsicCapacityData] using hbandSubset
    have hsetMono := (PParabolic.Boundary.Internal.Legacy.Necessity.necessity_capacity_monotonicity_use
      hn p (Or.inr hp) d dBand.compactSet hbandCompact hbandSubset).1
    have hdataEq : dBand = ({d with
        compactSet := dBand.compactSet
        isCompact := hbandCompact
        subset := hbandSubset.trans d.subset} : PParabolic.CapacityDatum n) := by
      dsimp only [dBand, d, PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData, PParabolic.Capacity.Sufficiency.intrinsicCapacityData]
    have hfinite : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d < ⊤ :=
      (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization
        hn p (Or.inr hp) d).2.2.2.2.1
    have hsetMonoReal := ENNReal.toReal_mono hfinite.ne hsetMono
    have hsource := (PParabolic.Examples.Internal.Examples.BallBand.g_ball_band
      (fun {m} hm q _ hpU rr ss gg hrr hss hss1 hgg yy =>
        PParabolic.Examples.Internal.Examples.ball_band_radial_profile hm q hpU rr ss gg hrr hss hss1 hgg yy) hn p
      (by
        have hnreal : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hden : 0 < (n : ℝ) + 1 := by positivity
        apply (div_lt_iff₀ hden).2
        nlinarith)
      hpn (ne_of_gt hp) sigma hsigma hsigma1).2
        T.scale r s a y (-4 * s) (-2 * s) hL hr hs ha htime hJ hball
    dsimp only at hsource
    have hsource' :
        PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val sigma hn p.one_lt hpn hsigma hsigma1 *
          a ^ (p.val - 1) * (2 * s) * r ^ ((n : ℝ) - p.val) ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dBand).toReal := by
      simpa only [show (-2 * s) - (-4 * s) = 2 * s by ring, dBand,
        PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData] using hsource
    rw [hdataEq] at hsource'
    have hsourceToBase :
        PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val sigma hn p.one_lt hpn hsigma hsigma1 *
          a ^ (p.val - 1) * (2 * s) * r ^ ((n : ℝ) - p.val) ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal :=
      hsource'.trans hsetMonoReal
    have hradialPower :
        s * r ^ ((n : ℝ) - p.val) = s ^ ((n : ℝ) / p.val) := by
      have hexp : 1 + (1 / p.val) * ((n : ℝ) - p.val) =
          (n : ℝ) / p.val := by field_simp [p.pos.ne']; ring
      calc
        s * r ^ ((n : ℝ) - p.val) =
            s ^ (1 : ℝ) * s ^ ((1 / p.val) * ((n : ℝ) - p.val)) := by
              rw [Real.rpow_one, hrFormula, Real.rpow_mul hs.le]
        _ = s ^ (1 + (1 / p.val) * ((n : ℝ) - p.val)) :=
          (Real.rpow_add hs _ _).symm
        _ = s ^ ((n : ℝ) / p.val) := by rw [hexp]
    have hcapEq : PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j 1 one_pos =
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal := by
      rfl
    rw [hcapEq]
    calc
      (2 * PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val sigma hn p.one_lt hpn hsigma hsigma1) *
          a ^ (p.val - 1) * s ^ ((n : ℝ) / p.val) =
        PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val sigma hn p.one_lt hpn hsigma hsigma1 *
          a ^ (p.val - 1) * (2 * s) * r ^ ((n : ℝ) - p.val) := by
            rw [← hradialPower]
            ring
      _ ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal := hsourceToBase

/-- The height-one non-intrinsic capacity series diverges at every
positive height and every positive power.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.PowerDomain.nonintrinsic_capacity_series_diverges {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (C : ℝ) (hC : 0 < C) (hC4 : C * 4 ^ (1 / p.val) ≤ 1 / 4)
    (T : PParabolic.IntrinsicData n p)
    (hT : T.theta = PParabolic.Examples.powerDomain (n := n) C (1 / p.val)) :
    ∀ (a : ℝ) (ha : 0 < a) (theta : ℝ), 0 < theta →
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (fun j => if 3 ≤ j then
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j 1 one_pos /
          (a * PParabolic.intrinsicTime j ^ ((n : ℝ) / p.val))) ^ theta else 0) := by
  intro a ha theta htheta
  obtain ⟨c, hc, hcapacityForC⟩ :=
    Wiener.Examples.PowerDomain.nonintrinsic_capacity_lower hn p hp hpn
  have hcapacity := hcapacityForC C hC hC4
  let b : ℝ := c * a ^ (p.val - 2)
  have hb : 0 < b := by
    dsimp [b]
    exact mul_pos hc (Real.rpow_pos_of_pos ha _)
  have htermBound : ∀ j : ℕ, 3 ≤ j →
      b ^ theta ≤ (PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j 1 one_pos /
        (a * PParabolic.intrinsicTime j ^ ((n : ℝ) / p.val))) ^ theta := by
    intro j hj
    have hcap := hcapacity T.scale T.threshold T.four_lt_scale T.threshold_pos
      T hT rfl rfl a ha j hj
    have htime : 0 < PParabolic.intrinsicTime j := by
      dsimp [PParabolic.intrinsicTime]
      positivity
    have hden : 0 < a * PParabolic.intrinsicTime j ^ ((n : ℝ) / p.val) :=
      mul_pos ha (Real.rpow_pos_of_pos htime _)
    have hapow : a ^ (p.val - 2) * a = a ^ (p.val - 1) := by
      calc
        a ^ (p.val - 2) * a = a ^ (p.val - 2) * a ^ (1 : ℝ) := by simp
        _ = a ^ ((p.val - 2) + 1) := (Real.rpow_add ha _ _).symm
        _ = a ^ (p.val - 1) := by congr 1; ring
    have hratio : b ≤
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j 1 one_pos /
          (a * PParabolic.intrinsicTime j ^ ((n : ℝ) / p.val)) := by
      apply (le_div_iff₀ hden).2
      dsimp [b]
      calc
        (c * a ^ (p.val - 2)) *
            (a * PParabolic.intrinsicTime j ^ ((n : ℝ) / p.val)) =
          c * a ^ (p.val - 1) * PParabolic.intrinsicTime j ^ ((n : ℝ) / p.val) := by
            calc
              _ = c * (a ^ (p.val - 2) * a) *
                  PParabolic.intrinsicTime j ^ ((n : ℝ) / p.val) := by ring
              _ = c * a ^ (p.val - 1) *
                  PParabolic.intrinsicTime j ^ ((n : ℝ) / p.val) := by rw [hapow]
        _ ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j 1 one_pos := hcap
    exact Real.rpow_le_rpow hb.le hratio htheta.le
  let f : ℕ → ℝ := fun j => if 3 ≤ j then
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j 1 one_pos /
      (a * PParabolic.intrinsicTime j ^ ((n : ℝ) / p.val))) ^ theta else 0
  have htermBound' : ∀ j : ℕ, 3 ≤ j → b ^ theta ≤ f j := by
    intro j hj
    simpa only [f, if_pos hj] using htermBound j hj
  have hfnonneg : ∀ j : ℕ, 1 ≤ j → 0 ≤ f j := by
    intro j _hj
    by_cases hj : 3 ≤ j
    · simpa only [f, if_pos hj] using
        (le_trans (Real.rpow_pos_of_pos hb theta).le (htermBound j hj))
    · simp [f, hj]
  have htailUnbounded :
      ¬ BddAbove (Set.range (fun N : ℕ => ∑ j ∈ Finset.Icc 3 N, f j)) := by
    intro hbounded
    rcases hbounded with ⟨B, hB⟩
    have hpow : 0 < b ^ theta := Real.rpow_pos_of_pos hb theta
    have hBnonneg : 0 ≤ B := by
      have hzeroMem : (0 : ℝ) ∈ Set.range
          (fun N : ℕ => ∑ j ∈ Finset.Icc 3 N, f j) := by
        exact ⟨0, by simp⟩
      have hzero := hB hzeroMem
      simpa using hzero
    obtain ⟨N, hN⟩ := exists_nat_gt (B / (b ^ theta) + 3)
    have hNreal : (3 : ℝ) < N := by
      have hquot : 0 ≤ B / (b ^ theta) := div_nonneg hBnonneg hpow.le
      exact lt_of_le_of_lt (by linarith) hN
    have hN3 : 3 ≤ N := by exact_mod_cast (le_of_lt hNreal)
    have hmul : B + 3 * (b ^ theta) < (N : ℝ) * (b ^ theta) := by
      have hmul' := mul_lt_mul_of_pos_right hN hpow
      have hcancel : (B / (b ^ theta)) * (b ^ theta) = B :=
        div_mul_cancel₀ B hpow.ne'
      rw [add_mul, hcancel] at hmul'
      exact hmul'
    have hcard : (Finset.Icc 3 N).card = N - 2 := by
      rw [Nat.card_Icc]
      omega
    have hNlarge : B < ((N - 2 : ℕ) : ℝ) * (b ^ theta) := by
      have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        simp
      rw [hcast]
      nlinarith
    have hsumLower :
        ((N - 2 : ℕ) : ℝ) * (b ^ theta) ≤
          ∑ j ∈ Finset.Icc 3 N, f j := by
      calc
        ((N - 2 : ℕ) : ℝ) * (b ^ theta) =
            ∑ j ∈ Finset.Icc 3 N, b ^ theta := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Icc 3 N, f j := by
          apply Finset.sum_le_sum
          intro j hj
          exact htermBound' j (Finset.mem_Icc.mp hj).1
    have hsumMem : (∑ j ∈ Finset.Icc 3 N, f j) ∈ Set.range
        (fun N : ℕ => ∑ j ∈ Finset.Icc 3 N, f j) := ⟨N, rfl⟩
    have hsumUpper := hB hsumMem
    linarith
  have hseries : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries f :=
    (PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_tail_iff f hfnonneg 2).2 htailUnbounded
  simpa [f] using hseries

end Wiener.Examples.PowerDomain
