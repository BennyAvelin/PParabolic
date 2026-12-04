/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.Admissibility
public import PParabolic.Analysis.Series.SeriesDivergence
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples
namespace Wiener.Examples.BallBand
end Wiener.Examples.BallBand

public section
noncomputable section
open MeasureTheory Set Wiener.Sufficiency Wiener.Selection
open scoped ENNReal Topology BigOperators
namespace Wiener.Examples.BallBand

private theorem diverges_of_positive_tail (c : ℕ → ℝ) (q : ℝ) (hq : 0 < q)
    (hc : ∀ j : ℕ, 1 ≤ j → 0 ≤ c j) (j₀ : ℕ)
    (hbound : ∀ j : ℕ, j₀ ≤ j → 1 ≤ j → q ≤ c j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries c := by
  apply (PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_tail_iff c hc j₀).mpr
  rintro ⟨B,hB⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (B/q)
  have hBq : B < (m:ℝ)*q := (div_lt_iff₀ hq).mp hm
  have hcard : (Finset.Icc (j₀+1) (j₀+m)).card = m := by
    rw [Nat.card_Icc]
    omega
  have hsum : (m:ℝ)*q ≤ ∑ j ∈ Finset.Icc (j₀+1) (j₀+m), c j := by
    calc
      (m:ℝ)*q = ∑ _j ∈ Finset.Icc (j₀+1) (j₀+m), q := by
        rw [Finset.sum_const,hcard,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j hj =>
        hbound j (by have := (Finset.mem_Icc.mp hj).1; omega)
          (by have := (Finset.mem_Icc.mp hj).1; omega))
  exact (not_lt_of_ge (hsum.trans (hB ⟨j₀+m,rfl⟩))) hBq

/-- Assuming the radial integrability, nonnegativity, monotonicity, and weak
solution properties `staged_radial_profile`, and the ball-band placements
`hgeometry` on every tail index, a single positive increment forces divergence
of the positive-index intrinsic Wiener series. The corresponding theorem in
`BallBand.Final` supplies this profile using `ball_band_radial_profile` from
`BallBand.RadialWeak`.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.g_singular_ratio_fixed_q_divergence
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
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (q : ℝ) (hq : 0 < q)
    (hqeta : q ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpUpper
      hsigma hsigma1 T.threshold_pos * a)
    (j₀ : ℕ) (hj₀ : 1 ≤ j₀)
    (hgeometry : ∀ j : ℕ, j₀ ≤ j → ∃ y : PParabolic.Space n,
      closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ⊆
        PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq) ∧
      closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ×ˢ
        Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q hq) :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      (lt_or_gt_of_ne hneq2).elim (fun h => Or.inl ⟨hpc,h⟩) Or.inr
    (∀ j : ℕ, j₀ ≤ j → q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha j) ∧
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha) := by
  dsimp only
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    (lt_or_gt_of_ne hneq2).elim (fun h => Or.inl ⟨hpc,h⟩) Or.inr
  have htail : ∀ j : ℕ, j₀ ≤ j → q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha j := by
    intro j hj
    obtain ⟨y,hball,hK⟩ := hgeometry j hj
    exact (PParabolic.Examples.Internal.Examples.BallBand.g_singular_ratio_admissibility staged_radial_profile hn p hpc hpUpper hneq2
      sigma hsigma hsigma1 T a ha j (hj₀.trans hj) q hq hqeta y hball hK).2.2.2
  refine ⟨htail,?_⟩
  exact Wiener.Examples.BallBand.diverges_of_positive_tail (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha) q hq
    (fun j _hj => (PParabolic.Examples.Internal.Examples.BallBand.ballBand_omega_bounds hn p hpStanding T a ha j).1) j₀
    (fun j hj _hj1 => htail j hj)

end Wiener.Examples.BallBand
