/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The source compact obstacle is represented on physical space-time, without
additional measurable-reaction, boundary-chart, or solution-existence assumptions. -/
module
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Regularity.Singular.Extinction.Torsion
public import PParabolic.Regularity.Singular.Extinction.BarrierEquation
public import PParabolic.Regularity.Singular.Comparison.OrderedLateral
public import PParabolic.Equation.Scaling.Definitions
import Mathlib.Analysis.Calculus.ContDiff.RCLike
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory
namespace Wiener.Evolution.Penalty

@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty {n : ℕ} (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ)
    {b T : ℝ} (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T) (s : ℝ) : ℝ :=
  (N : ℝ) * max (ψ (x,t.val) - max s 0) 0

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (T : ℝ) (hbt : b < T) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall R) b T ((N : ℝ) * a)
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) ∧
      ∃! u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u := by
  have _ := hbc
  have _ := hcψ
  have _ := hsψ
  have _ := hN
  have hdim : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    have hden : 0 < (n : ℝ) + 1 := by linarith
    have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
        2 * (n : ℝ) / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_left (by positivity) hden (by linarith)
    exact hfrac.trans hpc
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall R) b T ((N : ℝ) * a)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) := by
    constructor
    · constructor
      · intro s
        have hc : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 s) := by
          unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
          exact continuous_const.mul ((hψ.comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd))).sub continuous_const |>.max continuous_const)
        exact hc.measurable.nullMeasurable
      · exact Filter.Eventually.of_forall (fun y => continuous_const.mul
          ((continuous_const.sub (continuous_id.max continuous_const)).max continuous_const))
    · apply Filter.Eventually.of_forall
      intro y
      constructor
      · intro s
        unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        exact max_le ((sub_le_self _ (le_max_right s 0)).trans (hψbounds _).2) ha
      · intro s t hst
        unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
        exact mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_left (max_le_max hst le_rfl) _) le_rfl) (Nat.cast_nonneg N)
  obtain ⟨u, hu, _, huniq⟩ := PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution
    n hn p hp (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    b T hbt ((N : ℝ) * a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) hg 0
  exact ⟨hp, hg, u, hu, huniq⟩

/-- When the ceiling is zero, the theorem constructs the zero path as a solution
of the clipped penalty equation. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.zero_penalty_solution (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ 0)
    (N : ℕ) (hN : 1 ≤ N) (T : ℝ) (hbt : b < T) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ)
        (0 : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T) := by
  obtain ⟨hp, hg, u, hu, _⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon n hn p hpc R hR b c hbc
    0 le_rfl ψ hψ hcψ hsψ hψbounds N hN T hbt
  have hzψ (y : PParabolic.Space n × ℝ) : ψ y = 0 := le_antisymm (hψbounds y).2 (hψbounds y).1
  have hgzero (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t 0 = 0 := by
    simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, hzψ, max_self, sub_self, mul_zero]
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R)) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R)) x ≤ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R))] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R)) x = (0 : ℝ) at hx
    rw [hx]
    exact ⟨le_rfl, le_rfl⟩
  have hbnd := hu.interval_invariant hp hbt hg hi
    (Filter.Eventually.of_forall (fun y => (hgzero y.1 y.2).ge))
    (Filter.Eventually.of_forall (fun y => (hgzero y.1 y.2).le))
  have huzero : u = 0 := by
    apply ContinuousMap.ext
    intro t
    apply Lp.ext
    filter_upwards [hbnd t, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R))] with x hx hz
    change (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R)) x = (0 : ℝ) at hz
    exact (le_antisymm hx.2 hx.1).trans hz.symm
  exact ⟨hp, huzero ▸ hu⟩


@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier {n : ℕ} (p : PParabolic.Exponent) (R a : ℝ)
    (N : ℕ) (x : PParabolic.Space n) : ℝ :=
  (1 / (p.val / (p.val - 1))) *
    (((N : ℝ) * a / (n : ℝ)) ^ (1 / (p.val - 1))) *
      (R ^ (p.val / (p.val - 1)) - PParabolic.spatialLength x ^ (p.val / (p.val - 1)))



open Filter
open scoped ENNReal Topology
open Wiener.Replacement Wiener.Replacement.Order Wiener.LocalEnergy.Singular

section Comparison
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.exists_reaction_full_positivePart
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u.interior t x) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((v - u).interior t - 0)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if 0 < v.interior t x - u.interior t x then
            (zv t).gradientLp x - (zu t).val.snd x else 0) := by
  let z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv t)
  have hvf : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z dv := hv.toFullEnergyWitness hp
  let w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (zu t) (-zv t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Existence.Internal.Replacement.Order.memLp_lowerTest hu.1 hv.1.neg
  have hclass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z t - zu t) := by
    filter_upwards [hun, hu.2.2.1] with t ht hzu
    have hnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ (zu t).val.fst x := by
      filter_upwards [ht, hzu] with x hx hy
      exact hy.symm ▸ hx
    change PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (PParabolic.Existence.Internal.Replacement.Order.lowerTest (zu t) (-zv t)) = _
    rw [PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev, neg_neg, PParabolic.Existence.Internal.Replacement.Order.positivePartClass_eq_of_nonneg (zu t) hnonneg]
  refine ⟨w, hw, ?_, ?_⟩
  · filter_upwards [hclass, hvf.2.2.1, hu.2.2.1] with t ht hvval huval
    have hs : (w t).scalarLp = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z t - zu t)).val.fst :=
      congrArg (fun a : PParabolic.Sobolev p ho => a.val.fst) ht
    apply Lp.ext
    filter_upwards [(w t).toValueLp_ae hp,
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (z t - zu t),
      Lp.coeFn_sub (z t).val.fst (zu t).val.fst, hvval, huval,
      Lp.coeFn_posPart ((v - u).interior t - 0),
      Lp.coeFn_sub (v.interior t) (u.interior t)] with x hJw hpos hsub hvx hux hHpos hHsub
    rw [hJw, hs, hpos]
    change max (((z t).val.fst - (zu t).val.fst) x) 0 = _
    rw [hsub, Pi.sub_apply, hvx, hux, hHpos]
    simp only [sub_zero, PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.sub_apply] at hHsub ⊢
    rw [hHsub]
    rfl
  · filter_upwards [hclass, hvf.2.2.1, hu.2.2.1] with t ht hvval huval
    have hg : (w t).gradientLp = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z t - zu t)).val.snd :=
      congrArg (fun a : PParabolic.Sobolev p ho => a.val.snd) ht
    rw [hg]
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (z t - zu t),
      Lp.coeFn_sub (z t).val.fst (zu t).val.fst,
      Lp.coeFn_sub (z t).val.snd (zu t).val.snd, hvval, huval] with x hx hsub hgrad hvx hux
    rw [hx]
    change (if 0 < ((z t).val.fst - (zu t).val.fst) x then
      ((z t).val.snd - (zu t).val.snd) x else 0) = _
    rw [hsub, hgrad, Pi.sub_apply, Pi.sub_apply, hvx, hux]
    rfl


/-- Assuming `hv` is the zero-trace evolution, `hu` is the full-energy path,
`hun` gives its nonnegativity, `heU` gives its constant-forcing equation, and
`hbound` bounds the forcing, order is preserved from the initial inequality
(`hi`). -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.evolution_le_full_constant_forcing
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ} {M : ℝ}
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => M) zu du)
    (hbound : ∀ x t s, 0 ≤ g x t s ∧ g x t s ≤ M)
    (hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u.interior t x)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v t x ≤ u t x := by
  obtain ⟨w, hw, hwH, hwG⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_reaction_full_positivePart hp hv hu hun
  have hpair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (dv t - du t) (w t) ≤ 0 := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    filter_upwards [hv.2.2.2.2, heU, hwH, hwG] with t hV hU hH hG
    have hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) := by
      rw [hH]
      filter_upwards [Lp.coeFn_posPart ((v - u).interior t - 0)] with x hx
      rw [hx]
      exact le_max_right _ _
    have hload : (∫ x, g x t (v.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
        ∫ x, M * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_mono_of_nonneg
      · filter_upwards [hn] with x hx
        exact mul_nonneg (hbound x t _).1 hx
      · exact ((Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp))).integrable (by norm_num)).const_mul M
      · filter_upwards [hn] with x hx
        exact mul_le_mul_of_nonneg_right (hbound x t _).2 hx
    have hflux : 0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).gradientLp x))
        ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x))
          ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zv t).gradientLp) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zu t).val.snd) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [hG] with x hx
      rw [← inner_sub_left, hx]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [inner_zero_right, Pi.zero_apply, le_refl]
    have hVeq := hV (w t)
    have hUeq := hU (w t)
    change dv t (w t) - du t (w t) ≤ 0
    linarith only [hVeq, hUeq, hload, hflux]
  obtain ⟨_, hE⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (v - u) 0
    (hv.2.1.sub hu.2.1) hw
    (hv.2.2.2.1.sub hp hu.2.2.2 hv.2.1 hu.2.1) hwH
  have hzE : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v - u) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hi, Lp.coeFn_sub (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hs hz
    change (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) - u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hs, hz]
    exact sub_nonpos.mpr hx
  intro t
  have hEt := hE (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hzE, sub_zero] at hEt
  have hI : (∫ τ, (dv τ - du τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  have he0 := le_antisymm (hEt.trans_le hI)
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg ((v - u) t) 0)
  have ho := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp he0
  filter_upwards [ho, Lp.coeFn_sub (v t) (u t),
    Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hsub hzero
  change (v t - u t) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hsub, hzero] at hx
  exact sub_nonpos.mp hx

end Comparison


/-- The literal torsion coefficient has the required constant p-Laplacian load. -/
private theorem torsion_coefficient_load (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a : ℝ) (ha : 0 < a) (N : ℕ) (hN : 1 ≤ N) :
    let B := (1 / (p.val / (p.val - 1))) *
      (((N : ℝ) * a / (n : ℝ)) ^ (1 / (p.val - 1)))
    0 < B ∧ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B ^ (p.val - 1) = (N : ℝ) * a := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd : 0 < p.val / (p.val - 1) := div_pos p.pos (sub_pos.mpr p.one_lt)
  have hk : 0 < (N : ℝ) * a / n := div_pos (mul_pos hNpos ha) hnpos
  dsimp only
  constructor
  · exact mul_pos (one_div_pos.mpr hd) (Real.rpow_pos_of_pos hk _)
  · rw [Real.mul_rpow (one_div_pos.mpr hd).le (Real.rpow_nonneg hk.le _),
      ← Real.rpow_mul hk.le, one_div_mul_cancel (sub_ne_zero.mpr p.one_lt.ne'),
      Real.rpow_one, Real.div_rpow zero_le_one hd.le, Real.one_rpow]
    unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower
    field_simp [(Real.rpow_pos_of_pos hd (p.val - 1)).ne', hnpos.ne']

/-- Assuming `hu` is the supplied clipped-penalty solution and `hψbounds` bounds
the obstacle, the solution is dominated by the stationary torsion profile for
every larger radius. -/
private theorem penalty_le_larger_torsion (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R R₁ a : ℝ) (hR : 0 < R) (hRR₁ : R < R₁) (ha : 0 < a)
    (N : ℕ) (hN : 1 ≤ N) (b T : ℝ) (hbt : b < T)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R₁ a N x := by
  let B := (1 / (p.val / (p.val - 1))) *
    (((N : ℝ) * a / (n : ℝ)) ^ (1 / (p.val - 1)))
  have hB : 0 < B := (torsion_coefficient_load n hn p a ha N hN).1
  have hload : PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B ^ (p.val - 1) = (N : ℝ) * a :=
    (torsion_coefficient_load n hn p a ha N hN).2
  let F := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue (n := n) p R R₁
  let Z := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass (n := n) p hp2 R R₁ hR hRR₁
  have hZ : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] F :=
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass_value_ae p hp2 R R₁ hR hRR₁).trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue_ae p R R₁).symm
  let w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T := PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath (fun _ => B) continuous_const F
  have hwe : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp w (fun _ => B • Z)
      (fun _ => (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))) := by
    simpa only [zero_smul] using
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath_fullEnergyWitness (b := b) (T := T) hp F Z hZ continuous_const
        (fun t => hasDerivAt_const t B) (continuous_const (y := (0 : ℝ))))
  have hwpde : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (b := b) (T := T) (fun _ => (N : ℝ) * a)
      (fun _ => B • Z) (fun _ => 0) := by
    apply Eventually.of_forall
    intro t v
    simpa only [div_zero, neg_zero, zero_mul, zero_smul, zero_apply,
      sub_zero, mul_one, hload] using
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_tensor_equation hn p hp2 hp R R₁ hR hRR₁ 0 B hB.le v
  have hwval (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      (w t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R₁ a N x := by
    filter_upwards [Lp.coeFn_smul B F, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue_ae (n := n) p R R₁] with x hx hy
    change (B • F : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) x = _
    rw [hx, Pi.smul_apply, hy, smul_eq_mul]
    rfl
  have hwpos (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ w t x := by
    filter_upwards [hwval t, ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet]
      with x hx hxin
    rw [hx]
    change 0 ≤ B * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x
    have hgap : 0 ≤ R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p :=
      sub_nonneg.mpr (Real.rpow_le_rpow hR.le hRR₁.le (le_of_lt (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p))))
    exact mul_nonneg hB.le (hgap.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hRR₁ hxin).1)
  obtain ⟨hui, zu, du, hue⟩ := hu
  have hbound (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T) (s : ℝ) :
      0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t s ≤ (N : ℝ) * a := by
    constructor
    · exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      exact max_le ((sub_le_self _ (le_max_right s 0)).trans (hψbounds _).2) ha.le
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ w (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    rw [hui]
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)), hwpos (PParabolic.FunctionSpaces.Evolution.initialTime hbt)]
      with x hx hy
    change (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) x = (0 : ℝ) at hx
    rw [hx]
    exact hy
  have hcmp := PParabolic.Obstacle.Internal.Evolution.Penalty.evolution_le_full_constant_forcing hp hbt hue hwe hwpde hbound
    (Eventually.of_forall (fun t => hwpos (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) hi
  intro t
  filter_upwards [hcmp t, hwval t] with x hx hy
  exact hx.trans_eq hy



/-- Assuming `hu` is the supplied clipped-penalty solution and
`hψbounds` bounds the obstacle, the solution is nonnegative and lies below the
radius-`R` torsion profile at every closed time. -/
private theorem penalty_torsion_bounds (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (N : ℕ) (hN : 1 ≤ N) (b T : ℝ) (hbt : b < T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ u t x ∧ u t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R a N x := by
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall R) b T ((N : ℝ) * a)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) := by
    constructor
    · constructor
      · intro s
        have hc : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 s) := by
          unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
          exact continuous_const.mul ((hψ.comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd))).sub continuous_const |>.max continuous_const)
        exact hc.measurable.nullMeasurable
      · exact Filter.Eventually.of_forall (fun y => continuous_const.mul
          ((continuous_const.sub (continuous_id.max continuous_const)).max continuous_const))
    · apply Filter.Eventually.of_forall
      intro y
      constructor
      · intro s
        unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        exact max_le ((sub_le_self _ (le_max_right s 0)).trans (hψbounds _).2) ha.le
      · intro s t hst
        unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
        exact mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_left (max_le_max hst le_rfl) _) le_rfl) (Nat.cast_nonneg N)
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R)) x ∧
        (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R)) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R))] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) x = (0 : ℝ) at hx
    rw [hx]
    exact ⟨le_rfl, ha.le⟩
  have hbnd := hu.interval_invariant hp hbt hg hi
    (Eventually.of_forall fun y => mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))
    (Eventually.of_forall fun y => by
      rw [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, max_eq_left ha.le,
        max_eq_right (sub_nonpos.mpr (hψbounds _).2), mul_zero])
  intro t
  have hseq (m : ℕ) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p (R + 1 / ((m : ℝ) + 1)) a N x :=
    penalty_le_larger_torsion n hn p hp2 hp R (R + 1 / ((m : ℝ) + 1)) a hR
      (lt_add_of_pos_right R (one_div_pos.mpr (by positivity))) ha N hN b T hbt ψ hψbounds u hu t
  have hall : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), ∀ m : ℕ,
      u t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p (R + 1 / ((m : ℝ) + 1)) a N x :=
    (ae_all_iff).mpr hseq
  filter_upwards [hbnd t, hall] with x hx hlim
  refine ⟨hx.1, ?_⟩
  have hr : Tendsto (fun m : ℕ => R + 1 / ((m : ℝ) + 1)) atTop (𝓝 R) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hc : ContinuousAt (fun r : ℝ => PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p r a N x) R := by
    unfold PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier
    exact continuousAt_const.mul ((Real.continuousAt_rpow_const R _
      (Or.inl hR.ne')).sub continuousAt_const)
  exact ge_of_tendsto (hc.tendsto.comp hr) (Eventually.of_forall hlim)


/-- Assuming `hu` is the supplied clipped-penalty solution and
`hψbounds` bounds the obstacle, the solution and the singular torsion profile
satisfy the stated flux, weak equation, regularity, and pointwise bounds. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.singular_torsion_barrier (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (N : ℕ) (hN : 1 ≤ N) (b T : ℝ) (hbt : b < T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψbounds : ∀ y : PParabolic.Space n × ℝ, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    (∀ x : PParabolic.Space n, PParabolic.Equation.pFlux p (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R a N) x) =
      (-((N : ℝ) * a / (n : ℝ))) • PParabolic.HilbertVec.ofVec x) ∧
    (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ PParabolic.euclideanBall R →
      (∫ x in PParabolic.euclideanBall R,
        inner ℝ (PParabolic.Equation.pFlux p (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R a N) x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) = (N : ℝ) * a * ∫ x in PParabolic.euclideanBall R, φ x) ∧
    (∃ K : NNReal, LipschitzOnWith K (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier (n := n) p R a N)
      (closure (PParabolic.euclideanBall R))) ∧
    (∀ x ∈ frontier (PParabolic.euclideanBall (n := n) R), PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R a N x = 0) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ u t x ∧ u t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R a N x) := by
  let B := (1 / (p.val / (p.val - 1))) *
    (((N : ℝ) * a / (n : ℝ)) ^ (1 / (p.val - 1)))
  have hB : 0 < B := (Wiener.Evolution.Penalty.torsion_coefficient_load n hn p a ha N hN).1
  have hload : PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B ^ (p.val - 1) = (N : ℝ) * a :=
    (Wiener.Evolution.Penalty.torsion_coefficient_load n hn p a ha N hN).2
  have hgrad (x : PParabolic.Space n) : PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R a N) x =
      B • PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x := by
    ext i
    change fderiv ℝ (fun y : PParabolic.Space n => B * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R y) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [fderiv_const_mul ((PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one p R).differentiable one_ne_zero x) B]
    simp only [smul_apply, smul_eq_mul, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_fderiv_basis]
    rfl
  refine ⟨?_, ?_, ?_, ?_, Wiener.Evolution.Penalty.penalty_torsion_bounds n hn p hp2 hp R a hR ha N hN b T hbt ψ hψ hψbounds u hu⟩
  · intro x
    rw [hgrad, PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p hB, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_flux, smul_smul]
    congr 1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hc : B ^ (p.val - 1) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p ^ (p.val - 1) = (N : ℝ) * a / n := by
      apply (eq_div_iff hnpos.ne').mpr
      unfold PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad at hload
      nlinarith only [hload]
    simpa only [mul_neg] using congrArg Neg.neg hc
  · intro φ hφ hφc hφs
    change (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier p R a N) x))
      (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) = _
    simp_rw [hgrad, PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p hB,
      inner_smul_left, conj_trivial]
    rw [integral_const_mul, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_weak_pLaplacian p hp2 R (R + 1) hR (by linarith) φ hφ hφc hφs]
    rw [← mul_assoc, mul_comm (B ^ (p.val - 1)), hload]
  · have hf : ContDiff ℝ 1 (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier (n := n) p R a N) :=
      contDiff_const.mul (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one p R)
    have hconv : Convex ℝ (PParabolic.euclideanBall (n := n) R) := by
      have he : PParabolic.euclideanBall (n := n) R = (PParabolic.HilbertVec.ofVecL n) ⁻¹' Metric.ball 0 R := by
        ext x
        simp only [PParabolic.euclideanBall, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball,
          dist_zero_right, PParabolic.HilbertVec.ofVecL_apply, PParabolic.Analysis.spatialLength_eq_norm]
      rw [he]
      exact (convex_ball (0 : PParabolic.HilbertVec n) R).linear_preimage (PParabolic.HilbertVec.ofVecL n).toLinearMap
    exact hf.contDiffOn.exists_lipschitzOnWith one_ne_zero hconv.closure
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).isCompact_closure
  · intro x hx
    have hc : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength y) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hxR : PParabolic.spatialLength x = R := frontier_lt_subset_eq hc continuous_const hx
    simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier, hxR, sub_self, mul_zero]

end Wiener.Evolution.Penalty
