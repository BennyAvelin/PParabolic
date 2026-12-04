/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Order.Filter.Tendsto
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

private theorem c26_initial_product_measure_finiteOnCompacts {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasureOnCompacts (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  dsimp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure]
  have hsp : IsFiniteMeasureOnCompacts (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    dsimp [PParabolic.FunctionSpaces.spatialMeasure]
    infer_instance
  have ht : IsFiniteMeasureOnCompacts (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    dsimp [PParabolic.FunctionSpaces.timeMeasure]
    infer_instance
  infer_instance

/-- Every Lp coefficient admits an approximation by smooth compactly supported
background fields whose coefficients converge to it. -/
private theorem c26_initial_smooth_approximation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a) := by
  classical
  have hμ : IsFiniteMeasureOnCompacts (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    c26_initial_product_measure_finiteOnCompacts d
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

/-- Every actual regularized path has zero initial value. -/
private theorem c26_reg_path_initial_zero {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b δ (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
  have hpath : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b δ = (r b δ).lim.U := by
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath
    rfl
  have hBaseLim : (r b δ).base.c11Limits = (r b δ).lim := by
    rw [(r b δ).base_is_selected]
    exact (r b δ).selected.base_c11Limits
  have hbase : (r b δ).base.objects.U = (r b δ).lim.U := by
    rw [(r b δ).base.objects_are_c11_limits, hBaseLim]
  rw [hpath, ← hbase]
  exact (r b δ).c14.initial.holds

/-- If `p > 2`, assuming `pin` identifies each smooth-background limit with its
regularized path, the smooth-background limit has zero initial value. -/
private theorem c26_smooth_initial_zero_of_degenerate {n : ℕ} {p : PParabolic.Exponent}
    (hp : 2 < p.val) (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
    (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) :
    (smooth b).U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
  have hnot : ¬ p.val ≤ 2 := by linarith
  let δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0, by simp [hnot]⟩
  have hpin := pin b
  have hmatch := hpin.2.2.2 δ hp
  rw [hmatch.1]
  exact c26_reg_path_initial_zero d r b δ

/-- If `p ≤ 2`, assuming `pin` gives convergence of regularized paths to the
smooth-background limit, that limit has zero initial value. -/
private theorem c26_smooth_initial_zero_of_singular {n : ℕ} {p : PParabolic.Exponent}
    (hp2 : p.val ≤ 2) (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
    (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) :
    (smooth b).U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
  let δseq (k : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p :=
    ⟨(1 : NNReal) / ((k : NNReal) + 1), by
      simp only [if_pos hp2]
      constructor
      · positivity
      · exact (div_le_one₀ (by positivity)).2 (by
          exact_mod_cast (show 1 ≤ k + 1 by omega))⟩
  have hδ : Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) := by
    change Tendsto (fun k : ℕ => (1 : NNReal) / ((k : NNReal) + 1))
      atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hpin := pin b
  rcases (hpin.2.2.1 hp2).1 δseq hδ with ⟨hconv, _hgrad⟩
  let t0 : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos
  have hpath : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b (δseq k) t0) atTop
      (𝓝 ((smooth b).U t0)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hconv ε hε] with k hk
    simpa only [dist_eq_norm, norm_sub_rev] using hk t0
  have hzero (k : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b (δseq k) t0 = 0 :=
    c26_reg_path_initial_zero d r b (δseq k)
  have hconstant : (fun k : ℕ => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.regPath d r b (δseq k) t0) = fun _ => (0 : d.H) :=
    funext hzero
  rw [hconstant] at hpath
  exact tendsto_nhds_unique hpath tendsto_const_nhds

/-- Assuming `pin` identifies the smooth-background limits with their
regularized paths in both exponent ranges, each such limit has zero initial
value. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_smooth_limit_initial_zero {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
    (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) :
    (smooth b).U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
  by_cases hp2 : p.val ≤ 2
  · exact Wiener.Resolutivity.Obstacle.c26_smooth_initial_zero_of_singular hp2 d r smooth pin b
  · exact Wiener.Resolutivity.Obstacle.c26_smooth_initial_zero_of_degenerate (lt_of_not_ge hp2) d r smooth pin b

/-- Assuming `pin` gives zero initial value for each smooth-background limit
and `hout` gives convergence along every smooth-background approximation, the
limiting path `out.1` has zero initial value. -/
private theorem c26_background_pair_initial_zero {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d)
    (smooth : (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b))
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (out : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hout : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a out) :
    out.1 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
  classical
  let seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a := Classical.choice (c26_initial_smooth_approximation d a)
  have hconv := (hout seq).1
  let t0 : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos
  have hlim : Tendsto (fun k => (smooth (seq.fields k)).U t0) atTop (𝓝 (out.1 t0)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hconv ε hε] with k hk
    simpa only [dist_eq_norm] using hk t0
  have hzero (k : ℕ) : (smooth (seq.fields k)).U t0 = 0 :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_smooth_limit_initial_zero d r smooth pin (seq.fields k)
  have hconst : (fun k : ℕ => (smooth (seq.fields k)).U t0) = fun _ => (0 : d.H) :=
    funext hzero
  rw [hconst] at hlim
  change out.1 t0 = 0
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end Wiener.Resolutivity.Obstacle
end
