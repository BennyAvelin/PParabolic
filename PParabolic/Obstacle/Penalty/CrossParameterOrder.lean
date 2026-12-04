/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Obstacle.Penalty.LiteralPenaltySource
public import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer
public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Regularity.Evolution.PenaltyEquation
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.UpperComparison
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty


public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
namespace Wiener.Evolution.Penalty

private def clampTime (b T t : ℝ) : ℝ := max b (min T t)

private theorem clampTime_mem_Icc (b T t : ℝ) (hbt : b < T) :
    clampTime b T t ∈ Icc b T := by
  constructor
  · exact le_max_left _ _
  · exact max_le hbt.le (min_le_left _ _)

private theorem clampTime_eq (b T t : ℝ) (ht : t ∈ Icc b T) :
    clampTime b T t = t := by
  unfold clampTime
  rw [min_eq_right ht.2, max_eq_right ht.1]

private theorem clampTime_abs_le (b T t s : ℝ) (hbt : b < T) :
    |clampTime b T t - clampTime b T s| ≤ |t-s| := by
  have hordered (t s : ℝ) (hts : t ≤ s) :
      |clampTime b T t - clampTime b T s| ≤ |t-s| := by
    have hbT : b ≤ T := hbt.le
    by_cases htb : t < b
    · have hct : clampTime b T t = b := by
        unfold clampTime
        rw [min_eq_right (le_of_lt (lt_trans htb hbt)), max_eq_left (le_of_lt htb)]
      by_cases hsb : s ≤ b
      · have hcs : clampTime b T s = b := by
          unfold clampTime
          rw [min_eq_right (hsb.trans hbT), max_eq_left hsb]
        rw [hct, hcs]
        simpa only [sub_self, abs_zero] using abs_nonneg (t-s)
      · have hbs : b < s := lt_of_not_ge hsb
        by_cases hsT : s ≤ T
        · have hcs : clampTime b T s = s := by
            unfold clampTime
            rw [min_eq_right hsT, max_eq_right (le_of_lt hbs)]
          rw [hct, hcs, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · have hTs : T < s := lt_of_not_ge hsT
          have hcs : clampTime b T s = T := by
            unfold clampTime
            rw [min_eq_left (le_of_lt hTs), max_eq_right hbT]
          rw [hct, hcs, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
    · have hbt' : b ≤ t := le_of_not_gt htb
      by_cases hTt : T < t
      · have hct : clampTime b T t = T := by
          unfold clampTime
          rw [min_eq_left (le_of_lt hTt), max_eq_right hbT]
        have hTs : T < s := lt_of_lt_of_le hTt hts
        have hcs : clampTime b T s = T := by
          unfold clampTime
          rw [min_eq_left (le_of_lt hTs), max_eq_right hbT]
        rw [hct, hcs]
        simpa only [sub_self, abs_zero] using abs_nonneg (t-s)
      · have htT : t ≤ T := le_of_not_gt hTt
        by_cases hsT : s ≤ T
        · have hcs : clampTime b T s = s := by
            unfold clampTime
            rw [min_eq_right hsT, max_eq_right (hbt'.trans hts)]
          have hct : clampTime b T t = t := by
            unfold clampTime
            rw [min_eq_right htT, max_eq_right hbt']
          rw [hct, hcs]
        · have hTs : T < s := lt_of_not_ge hsT
          have hcs : clampTime b T s = T := by
            unfold clampTime
            rw [min_eq_left (le_of_lt hTs), max_eq_right hbT]
          have hct : clampTime b T t = t := by
            unfold clampTime
            rw [min_eq_right htT, max_eq_right hbt']
          rw [hct, hcs, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
  rcases le_total t s with hts | hst
  · exact hordered t s hts
  · have h := hordered s t hst
    simpa [abs_sub_comm] using h

private theorem clamped_smooth_representative_continuous {n : ℕ}
    (b T Lx Lt : ℝ) (hbt : b < T) (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hLip : ∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
      |U (x,t) - U (y,s)| ≤ Lx * PParabolic.spatialLength (x-y) + Lt * |t-s|) :
    Continuous (fun z : PParabolic.Space n × ℝ => U (z.1, clampTime b T z.2)) := by
  let op := ‖PParabolic.HilbertVec.ofVecL n‖
  let C := Lx * op + Lt
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hLx (norm_nonneg _)) hLt
  have hLipC : LipschitzWith ⟨C, hC⟩
      (fun z : PParabolic.Space n × ℝ => U (z.1, clampTime b T z.2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rcases z with ⟨x,t⟩
    rcases w with ⟨y,s⟩
    have hclampT : clampTime b T t ∈ Icc b T := clampTime_mem_Icc b T t hbt
    have hclampS : clampTime b T s ∈ Icc b T := clampTime_mem_Icc b T s hbt
    have hU := hLip (clampTime b T s) hclampS (clampTime b T t) hclampT x y
    have hop := (PParabolic.HilbertVec.ofVecL n).le_opNorm (x-y)
    have hspace : PParabolic.spatialLength (x-y) ≤ op * dist x y := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, dist_eq_norm] using hop
    have htime : dist (clampTime b T t) (clampTime b T s) ≤ dist t s := by
      rw [Real.dist_eq, Real.dist_eq]
      exact clampTime_abs_le b T t s hbt
    have hspaceD : dist x y ≤ dist (x,t) (y,s) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have htimeD : dist (clampTime b T t) (clampTime b T s) ≤
        dist (x,t) (y,s) := by
      rw [Prod.dist_eq]
      exact le_trans htime (le_max_right _ _)
    have hsource : |U (x,clampTime b T t) - U (y,clampTime b T s)| ≤
        C * dist (x,t) (y,s) := by
      calc
        _ ≤ Lx * PParabolic.spatialLength (x-y) + Lt * |clampTime b T t-clampTime b T s| := hU
        _ ≤ Lx * (op * dist x y) + Lt * dist (clampTime b T t) (clampTime b T s) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hspace hLx)
            (mul_le_mul_of_nonneg_left (by rw [Real.dist_eq]) hLt)
        _ = (Lx*op) * dist x y + Lt * dist (clampTime b T t) (clampTime b T s) := by ring
        _ ≤ (Lx*op) * dist (x,t) (y,s) + Lt * dist (x,t) (y,s) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hspaceD (mul_nonneg hLx (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left htimeD hLt)
        _ = C * dist (x,t) (y,s) := by ring
    have hCval : ((⟨C,hC⟩ : NNReal) : ℝ) = C := rfl
    change |U (x,clampTime b T t) - U (y,clampTime b T s)| ≤
      ((⟨C,hC⟩ : NNReal) : ℝ) * dist (x,t) (y,s)
    rw [hCval]
    exact hsource
  exact hLipC.continuous

private theorem raised_obstacle_reaction_eq (N ψ U u : ℝ) (hN : 0 < N)
    (hU : U = u) (hu : 0 ≤ u) :
    N * max ((ψ + max (ψ-U) 0 / N) - max u 0) 0 =
      (N+1) * max (ψ-u) 0 := by
  rw [hU, max_eq_left hu]
  by_cases hd : ψ-u ≤ 0
  · have hres : max (ψ-u) 0 = 0 := max_eq_right hd
    rw [hres]
    have harg : ψ + 0 / N - u ≤ 0 := by simpa using hd
    rw [max_eq_right harg]
    simp
  · have hdpos : 0 < ψ-u := lt_of_not_ge hd
    have hres : max (ψ-u) 0 = ψ-u := max_eq_left hdpos.le
    rw [hres]
    have hfactor : ψ + (ψ-u) / N - u = ((N+1)/N) * (ψ-u) := by
      field_simp [hN.ne']
      ring
    rw [hfactor, max_eq_left (mul_nonneg (div_nonneg (by linarith) hN.le) hdpos.le)]
    have hprod : N * (((N+1)/N) * (ψ-u)) = (N+1) * (ψ-u) := by
      field_simp [hN.ne']
    rw [hprod]

private theorem literal_penalty_next_as_raised_obstacle {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R a r b T : ℝ) (ha : 0 ≤ a)
    (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => ((N+1:ℕ):ℝ) * max (ψ (x,t.val)-s) 0) u) :
    ∃ ψstar : PParabolic.Space n × ℝ → ℝ,
      Continuous ψstar ∧ (∀ z, 0 ≤ ψstar z ∧ ψstar z ≤ 2*a) ∧
      (∀ z, ψ z ≤ ψstar z) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψstar x t (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) =
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x)) := by
  have hNnext : 1 ≤ N+1 := by omega
  have hNreal : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N:ℝ) := lt_of_lt_of_le (by norm_num) hNreal
  have hinv_nonneg : 0 ≤ (N:ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
  have hinv_le : (N:ℝ)⁻¹ ≤ 1 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hNreal
    simpa using h
  have ⟨hLψ,hLF,_⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_smooth_penalty_spatial_translations
    hn p a r R b T ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds (N+1) hNnext u hu
  have hLt := (PParabolic.Obstacle.Internal.Evolution.Penalty.literal_smooth_penalty_time_translations
    hn p a r R b T ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds (N+1) hNnext u hu).1
  obtain ⟨U,hUcont,hUae,_hUzero,_hUb,hUrange,_hUsp,_hUt,hUjoint⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.literal_smooth_penalty_joint_lipschitz_representative
      hn p a r R b T ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds (N+1) hNnext u hu
  let Uext : PParabolic.Space n × ℝ → ℝ := fun z => U (z.1, clampTime b T z.2)
  have hUextcont : Continuous Uext := by
    apply clamped_smooth_representative_continuous b T
      (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ) hbt (add_nonneg hLψ hLF) hLt U
    intro s hs t ht x y
    exact hUjoint s hs t ht x y
  have hUextrange (z : PParabolic.Space n × ℝ) : 0 ≤ Uext z ∧ Uext z ≤ a := by
    dsimp [Uext]
    exact hUrange (clampTime b T z.2) (clampTime_mem_Icc b T z.2 hbt) z.1
  let ψstar : PParabolic.Space n × ℝ → ℝ := fun z => ψ z + max (ψ z - Uext z) 0 / (N:ℝ)
  have hψstarcont : Continuous ψstar := by
    dsimp [ψstar]
    exact hψ.continuous.add
      (((hψ.continuous.sub hUextcont).max continuous_const).div_const (N:ℝ))
  have hψstarbounds : ∀ z, 0 ≤ ψstar z ∧ ψstar z ≤ 2*a := by
    intro z
    have hψz := hψbounds z
    have hUz := hUextrange z
    have hres0 : 0 ≤ max (ψ z-Uext z) 0 := le_max_right _ _
    have hresa : max (ψ z-Uext z) 0 ≤ a :=
      max_le (by linarith only [hψz.2,hUz.1]) ha
    have hterm : max (ψ z-Uext z) 0 / (N:ℝ) ≤ a := by
      calc
        _ = max (ψ z-Uext z) 0 * (N:ℝ)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ max (ψ z-Uext z) 0 := by
          calc
            _ ≤ max (ψ z-Uext z) 0 * 1 := by
              exact mul_le_mul_of_nonneg_left hinv_le hres0
            _ = max (ψ z-Uext z) 0 := by rw [mul_one]
        _ ≤ a := hresa
    constructor
    · dsimp [ψstar]
      exact add_nonneg hψz.1 (div_nonneg hres0 hNpos.le)
    · dsimp [ψstar]
      calc
        _ ≤ a+a := add_le_add hψz.2 hterm
        _ = 2*a := by ring
  have hψle : ∀ z, ψ z ≤ ψstar z := by
    intro z
    dsimp [ψstar]
    exact le_add_of_nonneg_right (div_nonneg (le_max_right _ _) hNpos.le)
  have hclipNext := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    hp b T hbt (N+1) ψ u hu
  have hreaction (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψstar x t (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) =
          PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) := by
    let tc : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := PParabolic.FunctionSpaces.Evolution.Time.toClosed t
    have htIcc : t.val ∈ Icc b T := tc.property
    filter_upwards [hclipNext.1 tc, hUae tc] with x hux hUx
    have hUvalue : Uext (x,t.val) = PParabolic.FunctionSpaces.Evolution.HPath.interior u t x := by
      dsimp [Uext]
      rw [clampTime_eq b T t.val htIcc]
      change U (x,t.val) = u tc x
      simpa only [tc, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hUx
    have hpoint := raised_obstacle_reaction_eq (N:ℝ) (ψ (x,t.val))
      (Uext (x,t.val)) (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) hNpos hUvalue hux
    have hux' : 0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior u t x := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, tc] using hux
    have hconvert : max (ψ (x,t.val) - PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0 =
        max (ψ (x,t.val) - max (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0) 0 := by
      rw [max_eq_left hux']
    have hpoint' : (N:ℝ) * max
        ((ψ (x,t.val) + max (ψ (x,t.val)-Uext (x,t.val)) 0 / (N:ℝ)) -
          max (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0) 0 =
        ((N:ℝ)+1) * max (ψ (x,t.val)-max (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0) 0 := by
      calc
        _ = ((N:ℝ)+1) * max (ψ (x,t.val)-PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0 := hpoint
        _ = _ := by rw [hconvert]
    simpa only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, ψstar, Nat.cast_add, Nat.cast_one,
      PParabolic.FunctionSpaces.Evolution.HPath.interior] using hpoint'
  exact ⟨ψstar,hψstarcont,hψstarbounds,hψle,hreaction⟩

private theorem smooth_penalty_adjacent_order_ae {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R a r b T : ℝ) (ha : 0 ≤ a)
    (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N)
    (uN uNext : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hNsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) uN)
    (hNextSol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => ((N+1:ℕ):ℝ)*max (ψ (x,t.val)-s) 0) uNext) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), uN t x ≤ uNext t x := by
  obtain ⟨ψstar,hψstarcont,hψstarbounds,hψle,hreaction⟩ :=
    literal_penalty_next_as_raised_obstacle hn p R a r b T ha hr hrR hbt hp
      ψ hψ hcψ hsψ hψbounds N hN uNext hNextSol
  have hNclip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    hp b T hbt N ψ uN hNsol
  have hNextClip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    hp b T hbt (N+1) ψ uNext hNextSol
  rcases hNextClip.2 with ⟨hinit,z,d,hw⟩
  rcases hw with ⟨hz,hd,hvalue,hder,heq⟩
  have hRaisedSol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψstar) uNext := by
    refine ⟨hinit,z,d,⟨hz,hd,hvalue,hder,?_⟩⟩
    filter_upwards [heq] with t hEq
    intro v
    rw [hEq v]
    have hIntegrand : (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (N+1) ψ x t
        (PParabolic.FunctionSpaces.Evolution.HPath.interior uNext t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψstar x t
          (PParabolic.FunctionSpaces.Evolution.HPath.interior uNext t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x) := by
      filter_upwards [hreaction t] with x hx
      rw [← hx]
    rw [integral_congr_ae hIntegrand]
  have horder := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_evolution_le_add_of_obstacle_le_add hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    hp b T hbt N a (2*a) ha (mul_nonneg (by norm_num) ha)
    ψ ψstar hψ.continuous hψstarcont hψbounds hψstarbounds 0 le_rfl
    (fun z => by simpa using hψle z)
    uN uNext hNclip.2 hRaisedSol
  simpa only [add_zero] using horder

private theorem smooth_penalty_original_data {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R a r b T : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (_hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
        (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) u ∧
      (∀ v, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
        (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) v → v = u) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ u t x ∧ u t x ≤ a) := by
  have hsψR : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T := by
    intro z hz
    have hz' := hsψ hz
    refine ⟨?_,hz'.2⟩
    change PParabolic.spatialLength z.1 < R
    have hrz : PParabolic.spatialLength z.1 < r := by
      have hzr : z.1 ∈ PParabolic.euclideanBall r := hz'.1
      change PParabolic.spatialLength z.1 < r at hzr
      exact hzr
    linarith
  obtain ⟨u,z,d,_U,_G,hinit,hw,_hrep,_henergy,hbounds,_hweak⟩ :=
    PParabolic.Regularity.Internal.Evolution.exists_penalty_energy_solution n hn p hp R hR b T hbt a ha N hN
      ψ hψ hcψ hsψR hψbounds
  have hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) u := ⟨hinit,z,d,hw⟩
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall R) b T
      ((N:ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ
      (hψ.continuous) hψbounds
  obtain ⟨uc,huc,_hconditional,huniq⟩ :=
    PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b T hbt ((N:ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) hreaction 0
  have huclip := (PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    hp b T hbt N ψ u hu).2
  have huc_eq : u = uc := huniq u huclip
  refine ⟨u, hu, ?_, hbounds⟩
  intro v hv
  have hvclip := (PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    hp b T hbt N ψ v hv).2
  calc
    v = uc := huniq v hvclip
    _ = u := huc_eq.symm

private theorem spatialLengthContinuous {n : ℕ} :
    Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
  convert (PParabolic.HilbertVec.ofVecL n).continuous.norm using 1
  funext x
  exact PParabolic.Analysis.spatialLength_eq_norm x

private theorem spatialLength_sub_le {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength y ≤ PParabolic.spatialLength x + PParabolic.spatialLength (y-x) := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  change ‖PParabolic.HilbertVec.ofVecL n y‖ ≤
    ‖PParabolic.HilbertVec.ofVecL n x‖ + ‖PParabolic.HilbertVec.ofVecL n (y-x)‖
  have hmap : PParabolic.HilbertVec.ofVecL n y =
      PParabolic.HilbertVec.ofVecL n x + PParabolic.HilbertVec.ofVecL n (y-x) := by
    rw [← map_add]
    congr 1
    abel
  rw [hmap]
  exact norm_add_le (PParabolic.HilbertVec.ofVecL n x) (PParabolic.HilbertVec.ofVecL n (y-x))

private theorem spatialLength_sub_symm {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x-y) = PParabolic.spatialLength (y-x) := by
  rw [show x-y = -(y-x) by abel, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  have hneg : PParabolic.HilbertVec.ofVec (-(y-x)) = -PParabolic.HilbertVec.ofVec (y-x) := by
    apply PiLp.ext
    intro i
    rfl
  rw [hneg, norm_neg]

private theorem ae_le_of_global_spatial_lipschitz {n : ℕ} (R L : ℝ)
    (hL : 0 ≤ L) (f g : PParabolic.Space n → ℝ)
    (hf : ∀ x y, |f x-f y| ≤ L * PParabolic.spatialLength (x-y))
    (hg : ∀ x y, |g x-g y| ≤ L * PParabolic.spatialLength (x-y))
    (hae : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), f x ≤ g x) :
    ∀ x ∈ PParabolic.euclideanBall R, f x ≤ g x := by
  intro x hx
  by_contra hnot
  have hgap : 0 < f x-g x := by linarith
  have hrad : 0 < R-PParabolic.spatialLength x := by
    change PParabolic.spatialLength x < R at hx
    linarith
  let ε := min ((R-PParabolic.spatialLength x)/2) ((f x-g x)/(4*(L+1)))
  have hden : 0 < 4*(L+1) := by positivity
  have hε : 0 < ε := by
    dsimp [ε]
    apply lt_min
    · positivity
    · exact div_pos hgap hden
  have hεR : ε ≤ (R-PParabolic.spatialLength x)/2 := min_le_left _ _
  have hεgap : ε ≤ (f x-g x)/(4*(L+1)) := min_le_right _ _
  let S : Set (PParabolic.Space n) := {y | PParabolic.spatialLength (y-x) < ε}
  have hSopen : IsOpen S := by
    change IsOpen {y | PParabolic.spatialLength (y-x) < ε}
    have hsubcont : Continuous (fun y : PParabolic.Space n => y-x) :=
      (continuous_id : Continuous (fun y : PParabolic.Space n => y)).sub continuous_const
    exact isOpen_lt (spatialLengthContinuous.comp hsubcont) continuous_const
  have hxS : x ∈ S := by
    dsimp [S]
    have hz : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      simp
    simpa [hz] using hε
  have hSpos : 0 < volume S := hSopen.measure_pos volume ⟨x,hxS⟩
  have hSsubset : S ⊆ PParabolic.euclideanBall R := by
    intro y hy
    change PParabolic.spatialLength y < R
    have hyx : PParabolic.spatialLength (y-x) < ε := hy
    have hsum := spatialLength_sub_le x y
    have hyR : PParabolic.spatialLength y < R := by
      calc
        PParabolic.spatialLength y ≤ PParabolic.spatialLength x + PParabolic.spatialLength (y-x) := hsum
        _ < PParabolic.spatialLength x + ε := by linarith
        _ ≤ PParabolic.spatialLength x + (R-PParabolic.spatialLength x)/2 := by gcongr
        _ < R := by linarith
    exact hyR
  have hlen : ∀ y ∈ S, 2*L*PParabolic.spatialLength (y-x) < f x-g x := by
    intro y hy
    have hsmall : PParabolic.spatialLength (y-x) < ε := hy
    have hprod : ε * (4*(L+1)) ≤ f x-g x :=
      (le_div_iff₀ hden).mp hεgap
    have hcoeff : 2*L < 4*(L+1) := by linarith
    calc
      2*L*PParabolic.spatialLength (y-x) ≤ 2*L*ε :=
        mul_le_mul_of_nonneg_left hsmall.le (by positivity)
      _ < 4*(L+1)*ε := by
        have hs := mul_lt_mul_of_pos_right hcoeff hε
        nlinarith only [hs]
      _ = ε*(4*(L+1)) := by ring
      _ ≤ f x-g x := hprod
  have hbad (y : PParabolic.Space n) (hy : y ∈ S) : ¬ f y ≤ g y := by
    intro horder
    have hfyAbs : |f y-f x| ≤ L*PParabolic.spatialLength (y-x) := by
      simpa only [abs_sub_comm, spatialLength_sub_symm] using hf x y
    have hfy : -(L*PParabolic.spatialLength (y-x)) ≤ f y-f x :=
      (abs_le.mp hfyAbs).1
    have hgyAbs : |g y-g x| ≤ L*PParabolic.spatialLength (y-x) := by
      simpa only [abs_sub_comm, spatialLength_sub_symm] using hg x y
    have hgy : g y-g x ≤ L*PParabolic.spatialLength (y-x) :=
      (abs_le.mp hgyAbs).2
    have hpositive := hlen y hy
    linarith only [horder,hfy,hgy,hpositive]
  have hbadnull : PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) {y | ¬ f y ≤ g y} = 0 :=
    ae_iff.mp hae
  have hSnull : PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) S = 0 :=
    measure_mono_null (fun y hy => hbad y hy) hbadnull
  have hSrestrict : volume.restrict (PParabolic.euclideanBall R) S = 0 := by
    simpa only [PParabolic.FunctionSpaces.spatialMeasure] using hSnull
  rw [Measure.restrict_apply hSopen.measurableSet, inter_eq_left.mpr hSsubset] at hSrestrict
  exact (ne_of_gt hSpos) hSrestrict


private theorem smooth_penalty_adjacent_order_pointwise {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R a r b T : ℝ) (ha : 0 ≤ a)
    (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N)
    (uN uNext : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hNsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (N:ℝ)*max (ψ (x,t.val)-s) 0) uN)
    (hNextSol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => ((N+1:ℕ):ℝ)*max (ψ (x,t.val)-s) 0) uNext)
    (UN UNext : PParabolic.Space n × ℝ → ℝ)
    (hUNae : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      UN (x,t.val) = uN t x)
    (hUNextae : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      UNext (x,t.val) = uNext t x)
    (hUNlip : ∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
      |UN (x,t)-UN (y,s)| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|)
    (hUNextlip : ∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
      |UNext (x,t)-UNext (y,s)| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x ∈ PParabolic.euclideanBall R,
      UN (x,t.val) ≤ UNext (x,t.val) := by
  have horder := smooth_penalty_adjacent_order_ae hn p R a r b T ha hr hrR hbt hp
    ψ hψ hcψ hsψ hψbounds N hN uN uNext hNsol hNextSol
  obtain ⟨hLψ,hLF,_hTranslations⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_smooth_penalty_spatial_translations
    hn p a r R b T ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds N hN uN hNsol
  have hL : 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R :=
    add_nonneg hLψ hLF
  intro t x hx
  have hRepAE : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      UN (y,t.val) ≤ UNext (y,t.val) := by
    filter_upwards [horder t,hUNae t,hUNextae t] with y hxy hU hV
    rw [hU,hV]
    exact hxy
  have hfl : ∀ y z : PParabolic.Space n,
      |UN (y,t.val)-UN (z,t.val)| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength (y-z) := by
    intro y z
    have h := hUNlip t.val t.property t.val t.property y z
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using h
  have hgl : ∀ y z : PParabolic.Space n,
      |UNext (y,t.val)-UNext (z,t.val)| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength (y-z) := by
    intro y z
    have h := hUNextlip t.val t.property t.val t.property y z
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using h
  exact ae_le_of_global_spatial_lipschitz R
    (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R)
    hL (fun y => UN (y,t.val)) (fun y => UNext (y,t.val)) hfl hgl hRepAE x hx

/-- The original-data construction paragraph of the smooth-obstacle proof. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_bounded_evolution_paragraph {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R a r b T : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
    ∃ U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ,
      (∀ i, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
        (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) (u i)) ∧
      (∀ i v, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
        (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) v → v = u i) ∧
      (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ u i t x ∧ u i t x ≤ a) ∧
      (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        u i t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x) ∧
      (∀ i, ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          U i (x,t.val) = u i t x) ∧
        (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → U i (x,t) = 0) ∧
        (∀ x, U i (x,b) = 0) ∧
        (∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) ∧ U i (x,t) ≤ a) ∧
        (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
          |U i (x,t)-U i (y,s)| ≤
            (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
              PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|)) ∧
      (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, x ∈ PParabolic.euclideanBall R →
        U i (x,t.val) ≤ U ⟨i.val+1, by omega⟩ (x,t.val)) := by
  classical
  let Index := {N : ℕ // 1 ≤ N}
  have hdata (i : Index) :
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T, ∃ V : PParabolic.Space n × ℝ → ℝ,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
          (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) v ∧
        (∀ w, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
          (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) w → w = v) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          0 ≤ v t x ∧ v t x ≤ a) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          v t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x) ∧
        (ContinuousOn V ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
            V (x,t.val) = v t x) ∧
          (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → V (x,t) = 0) ∧
          (∀ x, V (x,b) = 0) ∧
          (∀ t ∈ Icc b T, ∀ x, 0 ≤ V (x,t) ∧ V (x,t) ≤ a) ∧
          (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
            |V (x,t)-V (y,s)| ≤
              (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
                PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|)) := by
    obtain ⟨v,hvsol,hvuniq,hvbounds⟩ := Wiener.Evolution.Penalty.smooth_penalty_original_data hn p R a r b T
      hR ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds i.val i.property
    obtain ⟨V,hVcont,hVae,hVzero,hVbottom,hVrange,_hVsp,hVt,hVjoint⟩ :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.literal_smooth_penalty_joint_lipschitz_representative hn p a r R b T
        ha hr hrR hbt hp ψ hψ hcψ (by simpa using hsψ) hψbounds i.val i.property v hvsol
    have hcap := (PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_le_boundary_cap hn p a r R b T ha hr hrR hbt hp
      ψ hψ hcψ (by simpa using hsψ) hψbounds i.val i.property v hvsol).1
    refine ⟨v,V,hvsol,hvuniq,hvbounds,hcap,?_⟩
    exact ⟨hVcont,hVae,hVzero,hVbottom,hVrange,hVjoint⟩
  choose u U hprops using hdata
  refine ⟨u,U,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact (hprops i).1
  · intro i v hv
    exact (hprops i).2.1 v hv
  · intro i t
    exact (hprops i).2.2.1 t
  · intro i t
    exact (hprops i).2.2.2.1 t
  · intro i
    exact (hprops i).2.2.2.2
  · intro i t x hx
    obtain ⟨hsol,_huniq,hbounds,_hcap,hrep⟩ := hprops i
    obtain ⟨hcont,hae,_hzero,_hbottom,_hrange,hjoint⟩ := hrep
    obtain ⟨hsolNext,_huniqNext,_hboundNext,_hcapNext,hrepNext⟩ := hprops ⟨i.val+1, by omega⟩
    obtain ⟨_hcontNext,haeNext,_hzeroNext,_hbottomNext,_hrangeNext,hjointNext⟩ := hrepNext
    exact Wiener.Evolution.Penalty.smooth_penalty_adjacent_order_pointwise hn p R a r b T ha hr hrR hbt hp
      ψ hψ hcψ (by simpa using hsψ) hψbounds i.val i.property (u i)
      (u ⟨i.val+1, by omega⟩) hsol hsolNext (U i)
      (U ⟨i.val+1, by omega⟩) hae haeNext hjoint hjointNext t x hx


end Wiener.Evolution.Penalty
end
