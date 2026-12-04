/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c26_product_measure_finiteOnCompacts {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasureOnCompacts (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  dsimp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure]
  have hsp : IsFiniteMeasureOnCompacts (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    dsimp [PParabolic.FunctionSpaces.spatialMeasure]
    infer_instance
  have ht : IsFiniteMeasureOnCompacts (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    dsimp [PParabolic.FunctionSpaces.timeMeasure]
    infer_instance
  infer_instance

/-- Every Lp coefficient admits a convergent approximation by smooth compactly
supported background fields. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_exists_smooth_approximation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a) := by
  classical
  have hμ : IsFiniteMeasureOnCompacts (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Wiener.Resolutivity.Obstacle.c26_product_measure_finiteOnCompacts d
  let S : Set (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :=
    {f | ∃ g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      f =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] g ∧ HasCompactSupport g ∧
        ContDiff ℝ (⊤ : ℕ∞) g}
  have hpFact : Fact (1 ≤ p.q) := inferInstance
  have hDense : Dense S :=
    Lp.dense_hasCompactSupport_contDiff (p := p.q) (μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      (by simp [PParabolic.Exponent.q]) (hp₂ := hpFact)
  have happrox (k : ℕ) : ∃ f ∈ S, f ∈ Metric.ball a (1 / ((k : ℝ) + 1)) :=
    hDense.exists_mem_open Metric.isOpen_ball
      ⟨a, Metric.mem_ball_self (by positivity)⟩
  let chosen (k : ℕ) : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Classical.choose (happrox k)
  have hchosen (k : ℕ) : chosen k ∈ S ∧ chosen k ∈ Metric.ball a (1 / ((k : ℝ) + 1)) :=
    Classical.choose_spec (happrox k)
  let field (k : ℕ) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    Classical.choose (hchosen k).1
  have hfield (k : ℕ) :
      chosen k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] field k ∧ HasCompactSupport (field k) ∧
        ContDiff ℝ (⊤ : ℕ∞) (field k) := Classical.choose_spec (hchosen k).1
  let back (k : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d :=
    { neighborhood := Set.univ
      isOpen_neighborhood := isOpen_univ
      field := field k
      smooth := by simpa using (hfield k).2.2.contDiffOn
      covers := Set.subset_univ _
      memLp := (hfield k).2.2.continuous.memLp_of_hasCompactSupport (hfield k).2.1 }
  have hback (k : ℕ) : (back k).coefficient = chosen k := by
    apply Lp.ext
    filter_upwards [(back k).memLp.coeFn_toLp, (hfield k).1] with y hbg hchosen
    calc
      (back k).coefficient y = (back k).field y := hbg
      _ = field k y := rfl
      _ = chosen k y := hchosen.symm
  have hdist (k : ℕ) : dist (chosen k) a < 1 / ((k : ℝ) + 1) := by
    simpa only [Metric.mem_ball] using (hchosen k).2
  have hconv : Tendsto (fun k => (back k).coefficient) atTop (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hbig : (1 : ℝ) < ε * ((k : ℝ) + 1) := by
      have hN' : (1 / ε) < (k : ℝ) + 1 := lt_of_lt_of_le hN (by linarith)
      have hN'' : (1 / ε) < (k : ℝ) + 1 := lt_of_lt_of_le hN (by linarith)
      have hprod : (1 : ℝ) < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).1 hN''
      nlinarith [hprod]
    have hsmall : 1 / ((k : ℝ) + 1) < ε := (div_lt_iff₀ (by positivity)).2 hbig
    rw [hback k]
    exact (hdist k).trans hsmall
  exact ⟨{ fields := back, tends := hconv }⟩

private theorem c26_metric_limit_unique {ι α : Type*} [MetricSpace α]
    (l : Filter ι) [NeBot l] (f : ι → α) {a b : α}
    (ha : Tendsto f l (𝓝 a)) (hb : Tendsto f l (𝓝 b)) : a = b := by
  by_contra hab
  have hdist : 0 < dist a b := dist_pos.mpr hab
  let ε : ℝ := dist a b / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have ha' := (Metric.tendsto_nhds.1 ha) ε hε
  have hb' := (Metric.tendsto_nhds.1 hb) ε hε
  obtain ⟨i, hi⟩ := (ha'.and hb').exists
  have hleft : dist a (f i) < ε := by simpa only [dist_comm] using hi.1
  have hright : dist (f i) b < ε := hi.2
  have hlt : dist a b < dist a b := by
    calc
      dist a b ≤ dist a (f i) + dist (f i) b := dist_triangle a (f i) b
      _ < ε + ε := add_lt_add hleft hright
      _ < dist a b := by dsimp [ε]; linarith
  exact (lt_irrefl (dist a b)) hlt

private theorem c26_approximation_pair_unique_of_sequence
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a)
    (out₁ out₂ : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a out₁)
    (h₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a out₂) : out₁ = out₂ := by
  rcases h₁ seq with ⟨h₁path, h₁gradient⟩
  rcases h₂ seq with ⟨h₂path, h₂gradient⟩
  have hpath₁ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      Tendsto (fun k => (smooth (seq.fields k)).U t) atTop (𝓝 (out₁.1 t)) := by
    apply (Metric.tendsto_nhds).2
    intro ε hε
    filter_upwards [h₁path ε hε] with k hk
    simpa only [dist_eq_norm, norm_sub_rev] using hk t
  have hpath₂ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      Tendsto (fun k => (smooth (seq.fields k)).U t) atTop (𝓝 (out₂.1 t)) := by
    apply (Metric.tendsto_nhds).2
    intro ε hε
    filter_upwards [h₂path ε hε] with k hk
    simpa only [dist_eq_norm, norm_sub_rev] using hk t
  have hpath : out₁.1 = out₂.1 := ContinuousMap.ext fun t =>
    c26_metric_limit_unique (ι := ℕ) (l := (atTop : Filter ℕ))
      (f := fun k => (smooth (seq.fields k)).U t)
      (a := out₁.1 t) (b := out₂.1 t) (hpath₁ t) (hpath₂ t)
  have hgradient : out₁.2 = out₂.2 :=
    c26_metric_limit_unique (ι := ℕ) (l := (atTop : Filter ℕ))
      (f := fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u)
      (a := out₁.2) (b := out₂.2) h₁gradient h₂gradient
  exact Prod.ext hpath hgradient

/-- Assuming `h₁` and `h₂` give path and gradient limits along every
smooth-background approximation, the two resulting limits agree. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_step3_interleaved_pair_agreement
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (out₁ out₂ : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h₁ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a out₁)
    (h₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a out₂) : out₁ = out₂ := by
  classical
  obtain ⟨seq₁⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_exists_smooth_approximation d a
  obtain ⟨seq₂⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_exists_smooth_approximation d a
  let fields (k : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d := if Even k then seq₁.fields k else seq₂.fields k
  have htends : Tendsto (fun k => (fields k).coefficient) atTop (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h₁event : ∀ᶠ k in atTop, dist (seq₁.fields k).coefficient a < ε :=
      Metric.tendsto_nhds.mp seq₁.tends ε hε
    have h₂event : ∀ᶠ k in atTop, dist (seq₂.fields k).coefficient a < ε :=
      Metric.tendsto_nhds.mp seq₂.tends ε hε
    filter_upwards [h₁event, h₂event] with k hk₁ hk₂
    by_cases hk : Even k
    · simpa [fields, hk] using hk₁
    · simpa [fields, hk] using hk₂
  let interleaved : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a := ⟨fields, htends⟩
  exact Wiener.Resolutivity.Obstacle.c26_approximation_pair_unique_of_sequence d smooth a interleaved out₁ out₂ h₁ h₂

end Wiener.Resolutivity.Obstacle
end
