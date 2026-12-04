/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Series.SeriesDivergence
import PParabolic.Examples.BallBand.Final
public import PParabolic.Examples.BallBand.SingularRatio
public import PParabolic.Examples.Lipschitz.Geometry
import PParabolic.Capacity.CompactCapacity
import PParabolic.Boundary.Necessity.CapacityMonotonicityUse
import PParabolic.Examples.BallBand.FixedIncrement
import PParabolic.Examples.Lipschitz.LipschitzSupercritical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Wiener.Selection Wiener.Capacity
open Set MeasureTheory
open scoped ENNReal Topology BigOperators

/-- Unconditional capacity estimate for the Lipschitz graph test set.
-/
private theorem lipschitz_p_supercritical_hpc {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
    rw [div_lt_iff₀ hden]
    nlinarith
  linarith

/-- The normalized capacity estimate for the Lipschitz graph test set.
It holds for every intrinsic data on the domain. The radial-profile input is
the unconditional ball-band estimate.
-/
private theorem lipschitz_capacity_lower_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (Θ : Set (PParabolic.Space n × ℝ))
    (T : PParabolic.IntrinsicData n p) (_hT : T.theta = Θ)
    (M : ℝ) (hM : 0 ≤ M) (a : ℝ) (ha : 0 < a)
    (j : ℕ) (hj : 1 ≤ j) (q : ℝ) (hq : 0 < q)
    (hqη : q ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val
      (1 / (8 * (1 + M))) T.threshold hn p.one_lt hpn
      (by positivity) (by
        exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [hM])) T.threshold_pos * a)
    (y : PParabolic.Space n)
    (hball : closure (PParabolic.Examples.euclideanBallAt y
      (1 / (8 * (1 + M)) * PParabolic.intrinsicRadius p j q hq)) ⊆
        PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq))
    (hK : closure (PParabolic.Examples.euclideanBallAt y
      (1 / (8 * (1 + M)) * PParabolic.intrinsicRadius p j q hq)) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
          PParabolic.intrinsicTestSet T j q hq) :
    let cσ := PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val
      (1 / (8 * (1 + M))) hn p.one_lt hpn
      (by positivity) (by
        exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [hM]))
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq /
        (q * PParabolic.intrinsicRadius p j q hq ^ n) ≥
          2 * cσ * (a / q) ^ (p.val - 1) ∧
      2 * cσ * (a / q) ^ (p.val - 1) ≥ 2 * T.threshold ∧
      2 * T.threshold > T.threshold ∧
      q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p (Or.inr hp) T a ha j ∧
      q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j := by
  classical
  dsimp only
  let σ : ℝ := 1 / (8 * (1 + M))
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      2 < p.val := Or.inr hp
  let r : ℝ := PParabolic.intrinsicRadius p j q hq
  let s : ℝ := PParabolic.intrinsicTime j
  let cσ : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val σ hn p.one_lt hpn
    (by dsimp [σ]; positivity) (by
      dsimp [σ]
      have hden : 1 < 8 * (1 + M) := by nlinarith [hM]
      exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [hden]))
  let η : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val σ T.threshold hn
    p.one_lt hpn (by dsimp [σ]; positivity) (by
      dsimp [σ]
      have hden : 1 < 8 * (1 + M) := by nlinarith [hM]
      exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [hden])) T.threshold_pos
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ1 : σ < 1 := by
    dsimp [σ]
    have hden : 1 < 8 * (1 + M) := by nlinarith [hM]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [hden])
  have hη := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val σ T.threshold hn
    p.one_lt hpn hσ hσ1 T.threshold_pos
  have hηdef : η = PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val σ T.threshold hn
      p.one_lt hpn hσ hσ1 T.threshold_pos := rfl
  have hqa : q ≤ a := by
    have hηle : η ≤ 1 / 2 := by simpa [η] using hη.2.2
    have hhalf : q ≤ (1 / 2) * a := by
      calc
        q ≤ η * a := hqη
        _ ≤ (1 / 2) * a := mul_le_mul_of_nonneg_right hηle ha.le
    linarith
  have hhratio : T.threshold ≤ cσ * (a / q) ^ (p.val - 1) := by
    have hc : 0 < cσ := by
      dsimp [cσ]
      exact (PParabolic.Examples.Internal.Examples.g_ball_band_mass_constant p.val σ hn p.one_lt hpn hσ hσ1).2.1
    have hηbound : η ≤ (cσ / T.threshold) ^ (1 / (p.val - 1)) := by
      dsimp only [η, cσ]
      rw [hη.1]
      exact min_le_right _ _
    have hroot : q / a ≤ (cσ / T.threshold) ^ (1 / (p.val - 1)) := by
      apply (div_le_iff₀ ha).2
      calc
        q ≤ η * a := hqη
        _ ≤ (cσ / T.threshold) ^ (1 / (p.val - 1)) * a := by
          exact mul_le_mul_of_nonneg_right hηbound ha.le
    have hexp : 0 < p.val - 1 := by linarith [p.one_lt]
    have hpow := Real.rpow_le_rpow (div_pos hq ha).le hroot hexp.le
    have hcancel :
        ((cσ / T.threshold) ^ (1 / (p.val - 1))) ^ (p.val - 1) =
          cσ / T.threshold := by
      rw [← Real.rpow_mul (div_pos hc T.threshold_pos).le]
      have he : (1 / (p.val - 1)) * (p.val - 1) = 1 := by field_simp
      rw [he, Real.rpow_one]
    rw [Real.div_rpow hq.le ha.le, hcancel] at hpow
    have hcross : q ^ (p.val - 1) * T.threshold ≤
        cσ * a ^ (p.val - 1) := by
      exact (div_le_div_iff₀ (Real.rpow_pos_of_pos ha _)
        T.threshold_pos).mp hpow
    have hqpow : 0 < q ^ (p.val - 1) := Real.rpow_pos_of_pos hq _
    have hcross' : T.threshold * q ^ (p.val - 1) ≤
        cσ * a ^ (p.val - 1) := by simpa [mul_comm] using hcross
    have hmul := div_le_div_of_nonneg_right hcross' hqpow.le
    calc
      T.threshold = T.threshold * q ^ (p.val - 1) / q ^ (p.val - 1) := by
        field_simp
      _ ≤ cσ * a ^ (p.val - 1) / q ^ (p.val - 1) := hmul
      _ = cσ * (a / q) ^ (p.val - 1) := by
        rw [Real.div_rpow ha.le hq.le]
        ring
  have hnorm := PParabolic.Examples.Internal.Examples.BallBand.g_normalized_ball_band_final hn p
    (lipschitz_p_supercritical_hpc hn p hp) hpn (ne_of_gt hp) σ hσ hσ1
    T a ha j hj q hq hqa y hball
  let hd : PParabolic.CapacityDatum n :=
    PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  have hr : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hspos : 0 < s := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hJ : Icc (-4*s) (-2*s) ⊆ Ioo (-5*s) s := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2, hspos]
  let dK : PParabolic.CapacityDatum n :=
    PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData T.scale r s σ a y (-4*s) (-2*s)
      T.four_lt_scale hr hspos ha hball hJ
  have hmono : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dK ≤
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding hd := by
    apply (PParabolic.Boundary.Internal.Legacy.Necessity.necessity_capacity_monotonicity_use hn p hpStanding
      hd dK.compactSet dK.isCompact hK).1
  have hfinite : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding hd < ⊤ := by
    rw [← PParabolic.Capacity.Internal.Capacity.compactCapacity_intrinsic_consistency hn p hpStanding T a ha j q hq]
    exact ENNReal.ofReal_lt_top
  have hcapReal : PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpStanding T a ha j q hq =
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding hd).toReal := by
    have hcons := PParabolic.Capacity.Internal.Capacity.compactCapacity_intrinsic_consistency
      hn p hpStanding T a ha j q hq
    have hnonneg : 0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpStanding T a ha j q hq := by
      unfold PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a
      exact ENNReal.toReal_nonneg
    calc
      PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpStanding T a ha j q hq =
          (ENNReal.ofReal (PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpStanding T a ha j q hq)).toReal :=
            (ENNReal.toReal_ofReal hnonneg).symm
      _ = (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding hd).toReal := by
        rw [hcons]
  have hmonoReal :
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding dK).toReal ≤
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpStanding T a ha j q hq := by
    calc
      _ ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding hd).toReal :=
        ENNReal.toReal_mono hfinite.ne hmono
      _ = _ := hcapReal.symm
  have hden : 0 < q * r ^ n := mul_pos hq (pow_pos hr n)
  have hratio :
      2 * cσ * (a / q) ^ (p.val - 1) ≤
        PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpStanding T a ha j q hq / (q * r ^ n) := by
    dsimp [cσ, σ, r, s, hd] at hnorm ⊢
    calc
      _ ≤ _ := hnorm
      _ ≤ _ := div_le_div_of_nonneg_right hmonoReal hden.le
      _ = _ := by rw [hcapReal]
  have hcore :
      2 * T.threshold ≤ 2 * cσ * (a / q) ^ (p.val - 1) := by
    nlinarith [hhratio]
  have hgeoadm := PParabolic.Examples.Internal.Examples.BallBand.singular_ratio_admissible
    hn p (lipschitz_p_supercritical_hpc hn p hp) hpn (ne_of_gt hp)
    σ hσ hσ1 T a ha j hj q hq hqη y hball hK
  exact ⟨hratio, hcore, by linarith [T.threshold_pos],
    hgeoadm.2.2.1, hgeoadm.2.2.2⟩

private theorem lipschitz_positive_tail_diverges (c : ℕ → ℝ) (q : ℝ)
    (hq : 0 < q) (hc : ∀ j, 1 ≤ j → 0 ≤ c j) (j₀ : ℕ)
    (hlower : ∀ j, j₀ ≤ j → q ≤ c j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries c := by
  apply (PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_tail_iff c hc j₀).mpr
  rintro ⟨B, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (B / q)
  have hBq : B < (m : ℝ) * q := (div_lt_iff₀ hq).mp hm
  have hcard : (Finset.Icc (j₀ + 1) (j₀ + m)).card = m := by
    rw [Nat.card_Icc]
    omega
  have hsum : (m : ℝ) * q ≤
      ∑ j ∈ Finset.Icc (j₀ + 1) (j₀ + m), c j := by
    calc
      (m : ℝ) * q =
          ∑ _j ∈ Finset.Icc (j₀ + 1) (j₀ + m), q := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j hj =>
        hlower j (by have := (Finset.mem_Icc.mp hj).1; omega))
  exact (not_lt_of_ge (hsum.trans (hB ⟨j₀ + m, rfl⟩))) hBq

/-- At a supercritical graph exponent, eta is selected from n,p,M,Cstar before
any graph data. It gives a positive lower bound on a tail for every height.
-/
private theorem lipschitz_series_item_i_omega
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (M : ℝ) (hM : 0 ≤ M)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧
      ∀ (Θ : Set (PParabolic.Space n × ℝ))
        (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n) (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
        (rho duration gamma : ℝ) (hrho : 0 < rho) (hduration : 0 < duration)
        (hgamma : 1 / p.val < gamma) (hgamma1 : gamma ≤ 1)
        (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
        (hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus rho duration M gamma f)
        (hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O rho duration f),
        ∀ T : PParabolic.IntrinsicData n p, T.theta = Θ → T.threshold = Cstar →
          ∀ a : ℝ, (ha : 0 < a) → ∃ j₀ : ℕ, ∀ j ≥ j₀,
            eta * a ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j := by
  let sigma : ℝ := 1 / (8 * (1 + M))
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hsigma1 : sigma < 1 := by
    dsimp [sigma]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [hM])
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma Cstar hn
    p.one_lt hpn hsigma hsigma1 hCstar
  have heta := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val sigma Cstar hn
    p.one_lt hpn hsigma hsigma1 hCstar
  have hetaPos : 0 < eta := by simpa [eta] using heta.2.1
  have hetaLe : eta ≤ 1 / 2 := by simpa [eta] using heta.2.2
  refine ⟨eta, hetaPos, le_trans hetaLe (by norm_num), ?_⟩
  intro Θ O hO rho duration gamma hrho hduration hgamma hgamma1 f hf0 hmod hgraph
  intro T hT hthreshold a ha
  let q : ℝ := eta * a
  have htail := PParabolic.Examples.Internal.Examples.lipschitz_series_item_i_tail hn p hp hpn Θ O hO
    rho duration M gamma hrho hduration hM hgamma hgamma1 f hf0 hmod hgraph
    Cstar hCstar a ha
  dsimp only [q, eta, sigma] at htail
  obtain ⟨hq, jbase, hgeometry⟩ := htail
  let j₀ : ℕ := max jbase 1
  refine ⟨j₀, ?_⟩
  intro j hj
  have hjbase : jbase ≤ j := le_trans (le_max_left _ _) hj
  have hjpositive : 1 ≤ j := le_trans (le_max_right _ _) hj
  obtain ⟨_hdisp, _hr, _hduration, hball, hK⟩ :=
    hgeometry T hT hthreshold j hjbase
  let y : PParabolic.Space n := (-(PParabolic.intrinsicRadius p j q hq / 2)) • O (PParabolic.Examples.Internal.Examples.graphLastUnit hn)
  have heta_threshold : eta = PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn
      p.one_lt hpn hsigma hsigma1 T.threshold_pos := by
    dsimp [eta]
    cases hthreshold
    rfl
  have hqη : q ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn
      p.one_lt hpn hsigma hsigma1 T.threshold_pos * a := by
    dsimp [q]
    rw [heta_threshold]
  have hcap := lipschitz_capacity_lower_bound hn p hp hpn
    Θ T hT M hM a ha j hjpositive q hq hqη y hball hK
  simpa only [q] using hcap.2.2.2.2

/-- Item (i): the tail lower bound gives divergence at every positive height,
with eta selected before the graph data.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_series_item_i
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (M : ℝ) (hM : 0 ≤ M)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧
      ∀ (Θ : Set (PParabolic.Space n × ℝ))
        (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n) (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
        (rho duration gamma : ℝ) (hrho : 0 < rho) (hduration : 0 < duration)
        (hgamma : 1 / p.val < gamma) (hgamma1 : gamma ≤ 1)
        (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
        (hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus rho duration M gamma f)
        (hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O rho duration f),
        ∀ T : PParabolic.IntrinsicData n p, T.theta = Θ → T.threshold = Cstar →
          ∀ a : ℝ, (ha : 0 < a) → ∃ j₀ : ℕ,
            (∀ j ≥ j₀, eta * a ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j) ∧
            PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
  obtain ⟨eta, heta, heta1, htail⟩ :=
    Wiener.Examples.lipschitz_series_item_i_omega hn p hp hpn M hM Cstar hCstar
  refine ⟨eta, heta, heta1, ?_⟩
  intro Θ O hO rho duration gamma hrho hduration hgamma hgamma1 f hf0 hmod hgraph
  intro T hT hthreshold a ha
  obtain ⟨jbase, hjbase⟩ := htail Θ O hO rho duration gamma hrho hduration
    hgamma hgamma1 f hf0 hmod hgraph T hT hthreshold a ha
  let j₀ : ℕ := max jbase 1
  have hpositive : 0 < eta * a := mul_pos heta ha
  have hlower : ∀ j, j₀ ≤ j → eta * a ≤
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha j := by
    intro j hj
    exact hjbase j (le_trans (le_max_left _ _) hj)
  have hdiv : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) :=
    Wiener.Examples.lipschitz_positive_tail_diverges _ (eta * a) hpositive
      (fun j hj => (PParabolic.Examples.Internal.Examples.BallBand.ballBand_omega_bounds hn p (Or.inr hp)
        T a ha j).1) j₀ hlower
  exact ⟨j₀, hlower, hdiv⟩

/-- After choosing `qstar` from `p,M`, the cutoff `a₀=qstar/eta_sigma`
depends only on `n,p,M,Cstar`.
-/
private theorem lipschitz_series_a0_choice (p : PParabolic.Exponent) (_hp : 2 < p.val)
    (M : ℝ) (hM : 0 ≤ M) (qstar : ℝ) (hqstar : 0 < qstar)
    {n : ℕ} (hn : 2 ≤ n) (hpn : p.val < n)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    let sigma : ℝ := 1 / (8 * (1 + M))
    let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma Cstar hn p.one_lt hpn
      (by dsimp [sigma]; positivity)
      (by
        dsimp [sigma]
        have hden : 1 < 8 * (1 + M) := by nlinarith [hM]
        have hdenpos : 0 < 8 * (1 + M) := by positivity
        exact (div_lt_iff₀ hdenpos).2 (by nlinarith [hden])) hCstar
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ = qstar / eta ∧
      ∀ a : ℝ, a₀ ≤ a → qstar ≤ eta * a ∧ eta * a ≤ a := by
  dsimp only
  let sigma : ℝ := 1 / (8 * (1 + M))
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hsigma1 : sigma < 1 := by
    dsimp [sigma]
    have hden : 1 < 8 * (1 + M) := by nlinarith [hM]
    have hdenpos : 0 < 8 * (1 + M) := by positivity
    exact (div_lt_iff₀ hdenpos).2 (by nlinarith [hden])
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma Cstar hn p.one_lt hpn
    hsigma hsigma1 hCstar
  have heta := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val sigma Cstar hn
    p.one_lt hpn hsigma hsigma1 hCstar
  have hetaPos : 0 < eta := by simpa [eta] using heta.2.1
  have hetaHalf : eta ≤ 1 / 2 := by simpa [eta] using heta.2.2
  let a₀ : ℝ := qstar / eta
  have ha₀ : 0 < a₀ := by dsimp [a₀]; exact div_pos hqstar hetaPos
  refine ⟨a₀, ha₀, rfl, ?_⟩
  intro a ha
  have haPos : 0 < a := lt_of_lt_of_le ha₀ ha
  constructor
  · calc
      qstar = (qstar / eta) * eta := by field_simp [ne_of_gt hetaPos]
      _ ≤ a * eta := mul_le_mul_of_nonneg_right ha hetaPos.le
      _ = eta * a := by ring
  · calc
      eta * a ≤ (1 / 2) * a := mul_le_mul_of_nonneg_right hetaHalf haPos.le
      _ ≤ a := by linarith

/-- At the critical graph exponent, the fixed admissible increment has a
positive lower bound for every sufficiently large intrinsic index. The tail
index is selected from graph data and is uniform in intrinsic data and height.
-/
private theorem lipschitz_series_omega_lower_bound
    (p : PParabolic.Exponent) (hp : 2 < p.val) (M : ℝ) (hM : 0 ≤ M) :
    ∃ qstar : ℝ, ∃ hqstar : 0 < qstar,
      ∀ {n : ℕ} (hn : 2 ≤ n) (hpn : p.val < n)
        (Cstar : ℝ) (hCstar : 0 < Cstar),
        ∃ a₀ : ℝ, ∃ ha₀ : 0 < a₀,
          ∀ (Θ : Set (PParabolic.Space n × ℝ))
            (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n)
            (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
            (rho duration : ℝ) (hrho : 0 < rho) (hduration : 0 < duration)
            (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
            (_hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus rho duration M (1 / p.val) f)
            (_hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O rho duration f),
            ∃ j₀ : ℕ, ∀ T : PParabolic.IntrinsicData n p, T.theta = Θ → T.threshold = Cstar →
              ∀ a : ℝ, (ha : a₀ ≤ a) → ∀ j ≥ j₀,
                qstar ≤ @PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a n hn p (Or.inr hp) T a
                  (lt_of_lt_of_le ha₀ ha) j := by
  obtain ⟨qstar, hqstar, _hqCondition, hqstarGeometry⟩ :=
    PParabolic.Examples.Internal.Examples.lipschitz_series_qstar_choice p hp M hM
  refine ⟨qstar, hqstar, ?_⟩
  intro n hn hpn Cstar hCstar
  obtain ⟨_hdisplacement, hgraphGeometry⟩ := hqstarGeometry hn hpn
  let sigma : ℝ := 1 / (8 * (1 + M))
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hsigma1 : sigma < 1 := by
    dsimp [sigma]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [hM])
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma Cstar hn
    p.one_lt hpn hsigma hsigma1 hCstar
  obtain ⟨a₀, ha₀, _ha₀eq, ha₀property⟩ :=
    lipschitz_series_a0_choice p hp M hM qstar hqstar hn hpn Cstar hCstar
  refine ⟨a₀, ha₀, ?_⟩
  intro Θ O hO rho duration hrho hduration f hf0 _hmod _hgraph
  obtain ⟨jbase, hgeometry⟩ := hgraphGeometry Θ O hO rho duration
    hrho hduration f hf0 _hmod _hgraph
  let j₀ : ℕ := max jbase 1
  refine ⟨j₀, ?_⟩
  intro T hT hthreshold a ha
  have hqstarEta := ha₀property a ha
  intro j hj
  have hjbase : jbase ≤ j := le_trans (le_max_left _ _) hj
  have hjpositive : 1 ≤ j := le_trans (le_max_right _ _) hj
  obtain ⟨_hr, _hduration, hball, hK⟩ := hgeometry T hT j hjbase
  let y : PParabolic.Space n := (-(PParabolic.intrinsicRadius p j qstar hqstar / 2)) • O (PParabolic.Examples.Internal.Examples.graphLastUnit hn)
  have hetaThreshold : eta = PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn
      p.one_lt hpn hsigma hsigma1 T.threshold_pos := by
    dsimp [eta]
    cases hthreshold
    rfl
  have hqη : qstar ≤
      PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpn
        hsigma hsigma1 T.threshold_pos * a := by
    calc
      qstar ≤ eta * a := hqstarEta.1
      _ = _ := by rw [hetaThreshold]
  have hcap := lipschitz_capacity_lower_bound hn p hp hpn
    Θ T hT M hM a (lt_of_lt_of_le ha₀ ha) j hjpositive qstar hqstar hqη y hball hK
  simpa only using hcap.2.2.2.2

/-- The critical item (ii) tail bound implies divergence of the nonnegative
intrinsic Wiener series at every height above the same source threshold.
-/
private theorem lipschitz_series_divergence
    (p : PParabolic.Exponent) (hp : 2 < p.val) (M : ℝ) (hM : 0 ≤ M) :
    ∃ qstar : ℝ, ∃ hqstar : 0 < qstar,
      ∀ {n : ℕ} (hn : 2 ≤ n) (hpn : p.val < n)
        (Cstar : ℝ) (hCstar : 0 < Cstar),
        ∃ a₀ : ℝ, ∃ ha₀ : 0 < a₀,
          ∀ (Θ : Set (PParabolic.Space n × ℝ))
            (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n)
            (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
            (rho duration : ℝ) (hrho : 0 < rho) (hduration : 0 < duration)
            (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
            (_hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus rho duration M (1 / p.val) f)
            (_hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O rho duration f),
            ∀ T : PParabolic.IntrinsicData n p, T.theta = Θ → T.threshold = Cstar →
              ∀ a : ℝ, (ha : a₀ ≤ a) →
                PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (@PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a n hn p (Or.inr hp) T a
                  (lt_of_lt_of_le ha₀ ha)) := by
  obtain ⟨qstar, hqstar, hbound⟩ :=
    lipschitz_series_omega_lower_bound p hp M hM
  refine ⟨qstar, hqstar, ?_⟩
  intro n hn hpn Cstar hCstar
  obtain ⟨a₀, ha₀, hgraphBound⟩ := hbound hn hpn Cstar hCstar
  refine ⟨a₀, ha₀, ?_⟩
  intro Θ O hO rho duration hrho hduration f hf0 _hmod _hgraph T hT hthreshold a ha
  obtain ⟨jbase, hbaseT⟩ := hgraphBound Θ O hO rho duration hrho hduration
    f hf0 _hmod _hgraph
  have hbase := hbaseT T hT hthreshold a ha
  let haPos : 0 < a := lt_of_lt_of_le ha₀ ha
  let j₀ : ℕ := max jbase 1
  have hlower : ∀ j, j₀ ≤ j → qstar ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a haPos j := by
    intro j hj
    exact hbase j (le_trans (le_max_left _ _) hj)
  exact lipschitz_positive_tail_diverges _ qstar hqstar
    (fun j hj => (PParabolic.Examples.Internal.Examples.BallBand.ballBand_omega_bounds hn p (Or.inr hp) T a haPos j).1)
    j₀ hlower

/-- Item (ii), including both the eventual fixed-increment bound and the
divergence conclusion, with the same q-star and height cutoff.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_series_item_ii
    (p : PParabolic.Exponent) (hp : 2 < p.val) (M : ℝ) (hM : 0 ≤ M) :
    ∃ qstar : ℝ, ∃ hqstar : 0 < qstar,
      ∀ {n : ℕ} (hn : 2 ≤ n) (hpn : p.val < n)
        (Cstar : ℝ) (hCstar : 0 < Cstar),
        ∃ a₀ : ℝ, ∃ ha₀ : 0 < a₀,
          ∀ (Θ : Set (PParabolic.Space n × ℝ))
            (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n)
            (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
            (rho duration : ℝ) (hrho : 0 < rho) (hduration : 0 < duration)
            (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
            (_hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus rho duration M (1 / p.val) f)
            (_hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O rho duration f),
            ∀ T : PParabolic.IntrinsicData n p, T.theta = Θ → T.threshold = Cstar →
              ∀ a : ℝ, (ha : a₀ ≤ a) →
                (∃ j₀ : ℕ, ∀ j ≥ j₀, qstar ≤ @PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a n hn p (Or.inr hp) T a
                  (lt_of_lt_of_le ha₀ ha) j) ∧
                PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (@PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a n hn p (Or.inr hp) T a
                  (lt_of_lt_of_le ha₀ ha)) := by
  obtain ⟨qstar, hqstar, hbound⟩ :=
    Wiener.Examples.lipschitz_series_omega_lower_bound p hp M hM
  refine ⟨qstar, hqstar, ?_⟩
  intro n hn hpn Cstar hCstar
  obtain ⟨a₀, ha₀, hgraphBound⟩ := hbound hn hpn Cstar hCstar
  refine ⟨a₀, ha₀, ?_⟩
  intro Θ O hO rho duration hrho hduration f hf0 _hmod _hgraph T hT hthreshold a ha
  obtain ⟨jbase, hbaseT⟩ := hgraphBound Θ O hO rho duration hrho hduration
    f hf0 _hmod _hgraph
  have hbase := hbaseT T hT hthreshold a ha
  let haPos : 0 < a := lt_of_lt_of_le ha₀ ha
  let j₀ : ℕ := max jbase 1
  have hlower : ∀ j, j₀ ≤ j → qstar ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a haPos j := by
    intro j hj
    exact hbase j (le_trans (le_max_left _ _) hj)
  have hdiv : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a haPos) :=
    Wiener.Examples.lipschitz_positive_tail_diverges _ qstar hqstar
      (fun j hj => (PParabolic.Examples.Internal.Examples.BallBand.ballBand_omega_bounds hn p (Or.inr hp) T a haPos j).1)
      j₀ hlower
  exact ⟨⟨j₀, hlower⟩, hdiv⟩

end Wiener.Examples
