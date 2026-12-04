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
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Perron.Perron
public import PParabolic.Examples.Lipschitz.Geometry
public import PParabolic.Examples.LipschitzCritical.CriticalIrregularity
import PParabolic.Examples.BallBand.Final
import PParabolic.Examples.Lipschitz.LipschitzSeries
import PParabolic.Examples.Lipschitz.LipschitzSingularSeries
import PParabolic.Examples.Lipschitz.LipschitzGraphVerification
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
open scoped Topology BigOperators

/-- The supercritical Lipschitz series divergence implies regularity through
the intrinsic Wiener criterion for every intrinsic scale and threshold.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_graph_regular_degenerate_via_intrinsic
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (Θ : Set (PParabolic.Space n × ℝ)) (hΘo : IsOpen Θ)
    (hΘb : Bornology.IsBounded Θ) (hzero : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ)
    (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n) (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
    (rho duration M gamma : ℝ) (hrho : 0 < rho) (hduration : 0 < duration)
    (hM : 0 ≤ M) (hgamma : 1 / p.val < gamma) (hgamma1 : gamma ≤ 1)
    (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus rho duration M gamma f)
    (hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O rho duration f) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hzero⟩ := by
  obtain ⟨L, Cstar, c₀, eta, hL, hCstar, hLs, hc₀, hc₀le, heta, heta4,
    hrec, hcriterion⟩ := PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p (Or.inr hp)
  let T : PParabolic.IntrinsicData n p :=
    ⟨Θ, L, Cstar, hΘo, hΘb, hzero, hL, hCstar, hLs⟩
  have hdiv : ∀ a : ℝ, ∀ ha : 0 < a,
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a ha) := by
    intro a ha
    obtain ⟨_eta, _heta, _heta1, hseries⟩ :=
      PParabolic.Examples.Internal.Examples.lipschitz_series_item_i hn p hp hpn M hM Cstar hCstar
    obtain ⟨_j₀, _hlower, hdiv⟩ := hseries Θ O hO
      rho duration gamma hrho hduration hgamma hgamma1 f hf0 hmod hgraph
      T rfl rfl a ha
    exact hdiv
  exact (hcriterion Θ hΘo hΘb hzero).1.mpr hdiv

/-- Apply item (ii) to the explicit critical Lipschitz domain; the large-height
cutoff depends on the intrinsic threshold, while the divergence is uniform in
all intrinsic data with that threshold.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_critical_large_height_divergence
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < n) (M : ℝ) (hM : 0 < M) (Cstar : ℝ) (hCstar : 0 < Cstar) :
    ∃ a₀ : ℝ, ∃ ha₀ : 0 < a₀,
      ∀ T : PParabolic.IntrinsicData n p, T.theta = PParabolic.Examples.lipschitzCriticalDomain hn p M →
        T.threshold = Cstar →
          ∀ a : ℝ, (ha : a₀ ≤ a) →
            PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inr hp) T a
              (lt_of_lt_of_le ha₀ ha)) := by
  have hpone : 1 < p.val := by linarith [p.pos]
  let f : PParabolic.Space (n - 1) → ℝ → ℝ := fun _ t => -M * |t| ^ (1 / p.val)
  rcases PParabolic.Examples.Internal.Examples.lipschitz_critical_graph_verification hn p hpone M hM with
    ⟨_hopen, _hbounded, _hzero, hgraph, hf0, _hgammaPos, _hgammaLe, hmod⟩
  obtain ⟨qstar, hqstar, hitem⟩ :=
    PParabolic.Examples.Internal.Examples.lipschitz_series_item_ii p hp M hM.le
  obtain ⟨a₀, ha₀, hitemGraph⟩ := hitem hn hpn Cstar hCstar
  have htail := hitemGraph (PParabolic.Examples.lipschitzCriticalDomain hn p M)
    (LinearEquiv.refl ℝ (PParabolic.Space n)) (by intro x; rfl)
    1 1 (by norm_num) (by norm_num) f hf0 hmod hgraph
  refine ⟨a₀, ha₀, ?_⟩
  intro T hT hthreshold a ha
  exact (htail T hT hthreshold a ha).2

/-- The explicit singular critical graph is regular by the singular graph
criterion application at gamma=1/p.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_critical_domain_singular_regular
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (M : ℝ) (hM : 0 < M) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p (PParabolic.Examples.lipschitzCriticalDomain hn p M)
      ⟨0, (PParabolic.Examples.Internal.Examples.lipschitz_critical_domain_basic hn p
        (lt_trans (by
          have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
          have hden : 0 < (n : ℝ) + 1 := by positivity
          have hpc1 : 1 < 2 * (n : ℝ) / ((n : ℝ) + 1) := by
            rw [lt_div_iff₀ hden]
            nlinarith [hn1]
          exact hpc1) hp.1) M hM).2.2⟩ := by
  have hpone : 1 < p.val := by
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hpc1 : 1 < 2 * (n : ℝ) / ((n : ℝ) + 1) := by
      rw [lt_div_iff₀ hden]
      nlinarith [hn1]
    exact lt_trans hpc1 hp.1
  rcases PParabolic.Examples.Internal.Examples.lipschitz_critical_graph_verification hn p hpone M hM with
    ⟨hopen, hbounded, hzero, hgraph, hf0, hgammaPos, hgammaLe, hmod⟩
  let f : PParabolic.Space (n - 1) → ℝ → ℝ := fun _ t => -M * |t| ^ (1 / p.val)
  have hO : ∀ x : PParabolic.Space n, PParabolic.spatialLength ((LinearEquiv.refl ℝ (PParabolic.Space n)) x) = PParabolic.spatialLength x :=
    fun _ => rfl
  exact PParabolic.Examples.Internal.Examples.lipschitz_graph_singular_regular_via_intrinsic hn p hp
    (PParabolic.Examples.lipschitzCriticalDomain hn p M) hopen hbounded hzero
    (LinearEquiv.refl ℝ (PParabolic.Space n)) hO 1 1 M (1 / p.val)
    (by norm_num) (by norm_num) hM.le le_rfl hgammaLe f hf0 hmod hgraph

end Wiener.Examples
