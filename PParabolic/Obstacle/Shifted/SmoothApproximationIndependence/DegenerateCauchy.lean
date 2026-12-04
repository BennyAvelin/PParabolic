/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.DegenerateStability
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.DegenerateEnergyBound
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.SingularCauchy
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.BackgroundCoefficientErrorLimit
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.CauchySupport
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.Initial
import Mathlib.Tactic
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
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219bBaseModule

private theorem c26_hpath_sq_sup_eq {n : ℕ} {D : Set (PParabolic.Space n)}
    {T : ℝ} (hT : 0 ≤ T) (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) :
    sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T => ‖u t‖ ^ 2)) = ‖u‖ ^ 2 := by
  let f : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → ℝ := fun t => ‖u t‖ ^ 2
  have hBdd : BddAbove (Set.range f) := by
    refine ⟨‖u‖ ^ 2, ?_⟩
    rintro x ⟨t, rfl⟩
    have ht : ‖u t‖ ≤ ‖u‖ := (ContinuousMap.norm_le u (norm_nonneg u)).mp le_rfl t
    nlinarith [norm_nonneg (u t), norm_nonneg u]
  have hne : (Set.range f).Nonempty := ⟨f ⟨0, le_rfl, hT⟩, Set.mem_range_self _⟩
  have hupper : sSup (Set.range f) ≤ ‖u‖ ^ 2 := by
    apply csSup_le hne
    rintro x ⟨t, rfl⟩
    have ht : ‖u t‖ ≤ ‖u‖ := (ContinuousMap.norm_le u (norm_nonneg u)).mp le_rfl t
    nlinarith [norm_nonneg (u t), norm_nonneg u]
  have hlower : ‖u‖ ^ 2 ≤ sSup (Set.range f) := by
    have hsupNonneg : 0 ≤ sSup (Set.range f) := by
      have h0 := le_csSup hBdd (Set.mem_range_self (⟨0, le_rfl, hT⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T))
      dsimp [f] at h0
      nlinarith [sq_nonneg ‖u ⟨0, le_rfl, hT⟩‖]
    have hnorm : ‖u‖ ≤ Real.sqrt (sSup (Set.range f)) :=
      (ContinuousMap.norm_le u (Real.sqrt_nonneg _)).2 (by
        intro t
        have hpoint := le_csSup hBdd (Set.mem_range_self t)
        dsimp [f] at hpoint
        have hsqrt := Real.sq_sqrt hsupNonneg
        nlinarith [norm_nonneg (u t), Real.sqrt_nonneg (sSup (Set.range f))])
    calc
      ‖u‖ ^ 2 ≤ Real.sqrt (sSup (Set.range f)) ^ 2 := by
        nlinarith [hnorm, norm_nonneg u, Real.sqrt_nonneg (sSup (Set.range f))]
      _ = sSup (Set.range f) := Real.sq_sqrt hsupNonneg
  exact le_antisymm hupper hlower


private theorem c26_hpath_zero_at_limit {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (U : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D 0 T) (W : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (hU : Tendsto U atTop (𝓝 W))
    (hzero : ∀ k, U k t = 0) : W t = 0 := by
  by_contra hnot
  have hpos : 0 < ‖W t‖ := norm_pos_iff.mpr hnot
  have hevent := Metric.tendsto_nhds.mp hU (‖W t‖ / 2) (by positivity)
  obtain ⟨k, hk⟩ := hevent.exists
  have hpoint : ‖W t‖ ≤ ‖U k - W‖ := by
    have h := (U k - W).norm_coe_le_norm t
    change ‖U k t - W t‖ ≤ ‖U k - W‖ at h
    rw [hzero k, zero_sub, norm_neg] at h
    exact h
  have hnorm : ‖U k - W‖ < ‖W t‖ / 2 := by
    simpa only [dist_eq_norm] using hk
  linarith only [hpoint, hnorm, hpos]

/-- In the degenerate range, the uniform gradient bound, integrated error estimate,
and stability estimate make the
actual smooth-background path and gradient sequences Cauchy. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_degenerate_approximation_cauchy {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)) (hp : 2 < p.val)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a) :
    let U : ℕ → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := fun k => (smooth (seq.fields k)).U
    let G : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u
    let E : ℕ × ℕ → ℝ := fun ij =>
      ‖PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.1).coefficient + G ij.2) -
        PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.1).coefficient -
        PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.2).coefficient + G ij.2) +
        PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.2).coefficient‖
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧
      (∀ k, ‖(seq.fields k).coefficient‖ ≤ B) ∧
      (∀ ij, ‖U ij.1 - U ij.2‖ ^ 2 + ‖G ij.1 - G ij.2‖ ^ p.val ≤ C * E ij ^ p.dual.val) ∧
      Tendsto E (atTop ×ˢ atTop) (𝓝 0) ∧ CauchySeq U ∧ CauchySeq G ∧
      ∃ Ulim Glim, Tendsto U atTop (𝓝 Ulim) ∧ Tendsto G atTop (𝓝 Glim) ∧
        Ulim (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
        ∃ Z : ℝ, ∀ k, ‖G k‖ ≤ Z := by
  let U : ℕ → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := fun k => (smooth (seq.fields k)).U
  let G : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u
  let E : ℕ × ℕ → ℝ := fun ij =>
    ‖PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.1).coefficient + G ij.2) -
      PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.1).coefficient -
      PParabolic.Equation.Internal.pFluxLp p ((seq.fields ij.2).coefficient + G ij.2) +
      PParabolic.Equation.Internal.pFluxLp p (seq.fields ij.2).coefficient‖
  let boundResult := (Metric.isBounded_range_of_tendsto
    (fun k => (seq.fields k).coefficient) seq.tends).exists_norm_le
  let B₀ : ℝ := Classical.choose boundResult
  have hB₀ := Classical.choose_spec boundResult
  let B : ℝ := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hfields : ∀ k, ‖(seq.fields k).coefficient‖ ≤ B := by
    intro k
    exact (hB₀ _ (Set.mem_range_self k)).trans (le_max_left _ _)
  let result := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_degenerate_smooth_limit_stability d r smooth pin hp
  let C : ℝ := Classical.choose result
  have hC : 0 < C := (Classical.choose_spec result).1
  have hFor := (Classical.choose_spec result).2
  have hStable : ∀ ij : ℕ × ℕ,
      ‖U ij.1 - U ij.2‖ ^ 2 + ‖G ij.1 - G ij.2‖ ^ p.val ≤ C * E ij ^ p.dual.val := by
    intro ij
    have h := hFor (seq.fields ij.1) (seq.fields ij.2)
    have hPath : sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
        ‖U ij.1 t - U ij.2 t‖ ^ 2)) = ‖U ij.1 - U ij.2‖ ^ 2 :=
      Wiener.Resolutivity.Obstacle.c26_hpath_sq_sup_eq d.T_pos.le (U ij.1 - U ij.2)
    have hError : ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (seq.fields ij.1).coefficient (G ij.2) -
        PParabolic.Obstacle.Internal.shiftedFluxLp p (seq.fields ij.2).coefficient (G ij.2)‖ = E ij := by
      apply congrArg norm
      dsimp only [PParabolic.Obstacle.Internal.shiftedFluxLp]
      abel
    change sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
        ‖U ij.1 t - U ij.2 t‖ ^ 2)) + ‖G ij.1 - G ij.2‖ ^ p.val ≤
      C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (seq.fields ij.1).coefficient (G ij.2) -
        PParabolic.Obstacle.Internal.shiftedFluxLp p (seq.fields ij.2).coefficient (G ij.2)‖ ^ p.dual.val at h
    rw [hPath, hError] at h
    exact h
  let errorResult := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_c25_error_tendsto p
  have hErrorBody := (Classical.choose_spec errorResult).2 d a seq G
  let boundResultG := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_degenerate_smooth_gradient_bound d r smooth pin hp
  let Z : ℝ := Classical.choose boundResultG
  have hZall := (Classical.choose_spec boundResultG).2
  have hE : Tendsto E (atTop ×ˢ atTop) (𝓝 0) :=
    hErrorBody.2 hp ⟨B, hfields⟩ ⟨Z, fun k => hZall (seq.fields k)⟩
  let err : ℕ × ℕ → ℝ := fun ij => C * E ij ^ p.dual.val
  have hdual : 0 < p.dual.val := lt_trans zero_lt_one p.dual.one_lt
  have hpower : Tendsto (fun ij => E ij ^ p.dual.val) (atTop ×ˢ atTop) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hdual.le).tendsto (0 : ℝ)).comp hE
    simpa only [Function.comp_def, Real.zero_rpow hdual.ne'] using h
  have herr : Tendsto err (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [err, mul_zero] using hpower.const_mul C
  have hu : ∀ ij : ℕ × ℕ, dist (U ij.1) (U ij.2) ^ (2 : ℝ) ≤ err ij := by
    intro ij
    have h := (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg (G ij.1 - G ij.2)) p.val)).trans (hStable ij)
    simpa only [dist_eq_norm, Real.rpow_two] using h
  have hg : ∀ ij : ℕ × ℕ, dist (G ij.1) (G ij.2) ^ p.val ≤ err ij := by
    intro ij
    have h := (le_add_of_nonneg_left (sq_nonneg ‖U ij.1 - U ij.2‖)).trans (hStable ij)
    simpa only [dist_eq_norm, Real.rpow_two] using h
  have hPair := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_pair_cauchy_limits_of_vanishing_error U G err 2 p.val
    (by norm_num) (lt_trans zero_lt_one p.one_lt)
    (fun ij => mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)) herr hu hg
  let Ulim := Classical.choose hPair.2.2.1
  have hUlim := Classical.choose_spec hPair.2.2.1
  let Glim := Classical.choose hPair.2.2.2
  have hGlim := Classical.choose_spec hPair.2.2.2
  have hInit : Ulim (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 :=
    Wiener.Resolutivity.Obstacle.c26_hpath_zero_at_limit U Ulim (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) hUlim
      (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_smooth_limit_initial_zero d r smooth pin (seq.fields k))
  exact ⟨B, C, hB, hC, hfields, hStable, hE, hPair.1, hPair.2.1,
    Ulim, Glim, hUlim, hGlim, hInit, Z, fun k => hZall (seq.fields k)⟩

/-- For every source exponent, each given smooth approximation has Cauchy
path and joint-gradient families, an actual limit pair, and zero initial value.
Source-X trace and gradient identification is a separate closure step. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_approximation_cauchy_limits {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b))
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a) :
    let U : ℕ → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := fun k => (smooth (seq.fields k)).U
    let G : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u
    CauchySeq U ∧ CauchySeq G ∧
      ∃ out : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto U atTop (𝓝 out.1) ∧ Tendsto G atTop (𝓝 out.2) ∧
          out.1 (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
  by_cases hp : p.val ≤ 2
  · let result := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_singular_approximation_cauchy d r smooth pin hp a seq
    let B := Classical.choose result
    have hAfterB := Classical.choose_spec result
    let C := Classical.choose hAfterB
    have hBody := Classical.choose_spec hAfterB
    have hLimits := hBody.2.2.2.2.2.2.2
    let Ulim := Classical.choose hLimits
    have hAfterU := Classical.choose_spec hLimits
    let Glim := Classical.choose hAfterU
    have hLim := Classical.choose_spec hAfterU
    exact ⟨hBody.2.2.2.2.2.1, hBody.2.2.2.2.2.2.1,
      (Ulim, Glim), hLim.1, hLim.2.1, hLim.2.2.1⟩
  · let result := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_degenerate_approximation_cauchy d r smooth pin (lt_of_not_ge hp) a seq
    let B := Classical.choose result
    have hAfterB := Classical.choose_spec result
    let C := Classical.choose hAfterB
    have hBody := Classical.choose_spec hAfterB
    have hLimits := hBody.2.2.2.2.2.2.2
    let Ulim := Classical.choose hLimits
    have hAfterU := Classical.choose_spec hLimits
    let Glim := Classical.choose hAfterU
    have hLim := Classical.choose_spec hAfterU
    exact ⟨hBody.2.2.2.2.2.1, hBody.2.2.2.2.2.2.1,
      (Ulim, Glim), hLim.1, hLim.2.1, hLim.2.2.1⟩

end Wiener.Resolutivity.Obstacle
end
