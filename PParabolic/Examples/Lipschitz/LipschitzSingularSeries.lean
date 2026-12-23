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
public import PParabolic.Perron.Perron
public import PParabolic.Examples.BallBand.SingularRatio
public import PParabolic.Examples.Lipschitz.Geometry
import PParabolic.Examples.BallBand.Final
import PParabolic.Examples.BallBand.FixedIncrement
import PParabolic.Examples.Lipschitz.LipschitzSingular
import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection Set MeasureTheory
open scoped ENNReal Topology BigOperators

/-- Singular graph barriers give one fixed positive increment `q ≤ η_σ a` for every
exponent `1 / p ≤ γ ≤ 1`, and its Wiener terms have a positive tail lower bound.
-/
private theorem lipschitz_singular_omega
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (hpn : p.val < n) (Θ : Set (PParabolic.Space n × ℝ))
    (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n) (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
    (rho duration M gamma : ℝ) (hrho : 0 < rho) (hduration : 0 < duration)
    (hM : 0 ≤ M) (hgamma : 1 / p.val ≤ gamma) (hgamma1 : gamma ≤ 1)
    (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus rho duration M gamma f)
    (hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O rho duration f)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    ∀ T : PParabolic.IntrinsicData n p, T.theta = Θ → T.threshold = Cstar →
      ∀ a : ℝ, (ha : 0 < a) →
        ∃ q : ℝ, 0 < q ∧
          q ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val (1 / (8 * (1 + M))) Cstar hn
            (by
              have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
              have hden : 0 < (n : ℝ) + 1 := by positivity
              have hpc1 : 1 < 2 * (n : ℝ) / ((n : ℝ) + 1) := by
                rw [lt_div_iff₀ hden]
                nlinarith [hn1]
              exact lt_trans hpc1 hp.1)
            hpn (by positivity)
            (by
              apply (div_lt_iff₀ (by positivity : 0 < 8 * (1 + M))).2
              nlinarith [hM]) hCstar * a ∧
          ∃ j₀ : ℕ,
            (∀ j : ℕ, j₀ ≤ j →
              q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha j) ∧
            PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha) := by
  intro T hT hthreshold a ha
  have hpc : 1 < p.val := by
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hpc1 : 1 < 2 * (n : ℝ) / ((n : ℝ) + 1) := by
      rw [lt_div_iff₀ hden]
      nlinarith [hn1]
    exact lt_trans hpc1 hp.1
  let sigma : ℝ := 1 / (8 * (1 + M))
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hsigma1 : sigma < 1 := by
    dsimp [sigma]
    apply (div_lt_iff₀ (by positivity : 0 < 8 * (1 + M))).2
    nlinarith [hM]
  let eta : ℝ := PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma Cstar hn hpc hpn
    hsigma hsigma1 hCstar
  have heta : 0 < eta := by
    have hratio := PParabolic.Examples.Internal.Examples.g_ball_band_singular_ratio p.val sigma Cstar hn hpc hpn
      hsigma hsigma1 hCstar
    simpa [eta] using hratio.2.1
  have hetaThreshold : eta = PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn hpc
      hpn hsigma hsigma1 T.threshold_pos := by
    dsimp [eta]
    cases hthreshold
    rfl
  have hneq2 : p.val ≠ 2 := ne_of_lt hp.2
  obtain ⟨q, hq, hqetaCstar, hsmall⟩ :=
    PParabolic.Examples.Internal.Lipschitz.lipschitz_singular_exists_fixed_q
      p hp.2 M gamma (eta * a) hM (mul_pos heta ha)
  obtain ⟨j₀, hj₀, htail⟩ :=
    PParabolic.Examples.Internal.Lipschitz.lipschitz_singular_tail_conductor
      hn p hp Θ O hO rho duration M gamma hrho hduration hM hgamma hgamma1
      f hf0 hmod hgraph q hq hsmall
  have hqeta : q ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma
      T.threshold hn hpc hpn hsigma hsigma1 T.threshold_pos * a := by
    rw [← hetaThreshold]
    exact hqetaCstar
  have hfixed :=
    PParabolic.Examples.Internal.Examples.BallBand.singular_ratio_fixed_q_divergence
      hn p hp.1 hpn hneq2 sigma hsigma hsigma1 T a ha q hq hqeta j₀ hj₀ (htail T hT)
  exact ⟨q, hq, hqetaCstar, j₀, hfixed⟩

/-- A singular-range graph with intrinsic or better time regularity is Perron
regular by the intrinsic Wiener criterion and the singular series bound.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_graph_singular_regular_via_intrinsic
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘo : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
    (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n) (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
    (rho duration M gamma : ℝ) (hrho : 0 < rho) (hduration : 0 < duration)
    (hM : 0 ≤ M) (hgamma : 1 / p.val ≤ gamma) (hgamma1 : gamma ≤ 1)
    (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus rho duration M gamma f)
    (hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O rho duration f) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hzero⟩ := by
  have hpn : p.val < n := by
    exact lt_of_lt_of_le hp.2 (by exact_mod_cast hn)
  obtain ⟨L, Cstar, c₀, eta, hL, hCstar, hLs, hc₀, hc₀le, heta, heta4,
    hrec, hcriterion⟩ := PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p (Or.inl hp)
  let T : PParabolic.IntrinsicData n p :=
    ⟨Θ, L, Cstar, hΘo, hΘb, hzero, hL, hCstar, hLs⟩
  have hdiv : ∀ a : ℝ, ∀ ha : 0 < a,
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl hp) T a ha) := by
    intro a ha
    obtain ⟨_q, _hq, _hqeta, _j₀, _htail, hseries⟩ :=
      Wiener.Examples.lipschitz_singular_omega hn p hp hpn Θ O hO
        rho duration M gamma hrho hduration hM hgamma hgamma1 f hf0 hmod hgraph
        Cstar hCstar T rfl rfl a ha
    exact hseries
  exact (hcriterion Θ hΘo hΘb hzero).1.mpr hdiv

end Wiener.Examples
