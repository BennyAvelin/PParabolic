/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Obstacle.Penalty.Existence
import PParabolic.Obstacle.Penalty.SpatialTranslationRepresentatives
import PParabolic.Obstacle.Penalty.SpatialTranslation
import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
import PParabolic.Regularity.Singular.Reception.SourceFree
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
import PParabolic.Existence.Reaction.JointEnergyIdentity
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.Obstacle.Penalty.WeakMajorant
public import PParabolic.Obstacle.Reduction.BoundedReduction
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff

namespace Wiener.Evolution.Penalty
open scoped NNReal

private theorem penalty_index_source_pairing_nonpos (N M : ℕ) (hNM : N ≤ M)
    (ψ s t : ℝ) :
    ((N : ℝ) * max (ψ-max s 0) 0 - (M : ℝ) * max (ψ-max t 0) 0) *
      max (s-t) 0 ≤ 0 := by
  by_cases hst : s ≤ t
  · rw [max_eq_right (sub_nonpos.mpr hst),mul_zero]
  · apply mul_nonpos_of_nonpos_of_nonneg _ (le_max_right _ _)
    apply sub_nonpos.mpr
    calc
      (N : ℝ) * max (ψ-max s 0) 0 ≤ (N : ℝ) * max (ψ-max t 0) 0 :=
        mul_le_mul_of_nonneg_left
          (max_le_max (sub_le_sub_left (max_le_max (le_of_not_ge hst) le_rfl) _) le_rfl)
          (Nat.cast_nonneg N)
      _ ≤ (M : ℝ) * max (ψ-max t 0) 0 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNM) (le_max_right _ _)

/-- Comparison of the actual source penalty
solutions as the penalty index increases.
-/
private theorem penalty_evolution_mono_index
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (N M : ℕ) (hNM : N ≤ M)
    (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₁)
    (hu₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty M ψ) u₂) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u₁ t x ≤ u₂ t x := by
  have hg₁ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T) N a ha ψ hψ hψa
  have hg₂ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T) M a ha ψ hψ hψa
  have hk : 0 ≤ (0 : ℝ) := le_rfl
  have hinit₁ := hu₁.1
  have hinit₂ := hu₂.1
  obtain ⟨_, z₁, d₁, h₁⟩ := hu₁
  obtain ⟨_, z₂, d₂, h₂⟩ := hu₂
  obtain ⟨c, w, hc, hw, hfull⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_positivePart_memLp
    (fun t => z₁ t - z₂ t) (h₁.1.sub h₂.1) hk
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((u₁ - u₂).interior t - c) := by
    filter_upwards [h₁.2.2.1, h₂.2.2.1] with t ht₁ ht₂
    change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((u₁.interior t - u₂.interior t) - c)
    rw [← ht₁, ← ht₂, ← PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub]
    exact ((hfull t).2.2.2 hp).1
  have hpair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (d₁ t - d₂ t) (w t) ≤ 0 := by
    filter_upwards [h₁.2.2.1, h₂.2.2.1, h₁.2.2.2.2, h₂.2.2.2.2,
      (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hg₁) u₁ z₁ h₁.1),
      (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hg₂) u₂ z₂ h₂.1)] with t ht₁ ht₂ he₁ he₂ hr₁ hr₂
    have hJ : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z₁ t - z₂ t)) hp) = u₁.interior t - u₂.interior t := by
      rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, ht₁, ht₂]
    have hsv : ((z₁ t - z₂ t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => u₁.interior t x - u₂.interior t x := by
      filter_upwards [(z₁ t - z₂ t).toValueLp_ae hp,
        Lp.coeFn_sub (u₁.interior t) (u₂.interior t)] with x hx hy
      rw [hJ] at hx
      exact hx.symm.trans hy
    have hv : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => max (u₁.interior t x - u₂.interior t x - (0 : ℝ)) 0 := by
      filter_upwards [(w t).toValueLp_ae hp, (hfull t).1, hsv] with x hx hy hz
      rw [hx, hy, hz]
    have hG : ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => if (0 : ℝ) < u₁.interior t x - u₂.interior t x then
          (z₁ t).gradientLp x - (z₂ t).gradientLp x else 0 := by
      filter_upwards [(hfull t).2.1, hsv,
        Lp.coeFn_sub (z₁ t).gradientLp (z₂ t).gradientLp] with x hx hy hz
      rw [hx]
      change (if (0 : ℝ) < (z₁ t - z₂ t).scalarLp x then
        (z₁ t - z₂ t).gradientLp x else 0) = _
      rw [hy, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub, hz]
      rfl
    have hload : (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u₁.interior t x) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty M ψ x t (u₂.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0 := by
      have hi₁ : Integrable (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u₁.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
        hr₁.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))
      have hi₂ : Integrable (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty M ψ x t (u₂.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
        hr₂.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))
      rw [← integral_sub hi₁ hi₂]
      apply integral_nonpos_of_ae
      filter_upwards [hv] with x hx
      rw [← sub_mul, hx]
      simpa only [sub_zero,PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,Pi.zero_apply] using penalty_index_source_pairing_nonpos N M hNM (ψ (x,t.val)) (u₁.interior t x) (u₂.interior t x)
    have hflux : 0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x))
        ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₂ t).gradientLp x))
          ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z₁ t).gradientLp) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z₂ t).gradientLp) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [hG] with x hx
      rw [← inner_sub_left, hx]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [inner_zero_right, Pi.zero_apply]
        exact le_rfl
    have he₁w := he₁ (w t)
    have he₂w := he₂ (w t)
    change d₁ t (w t) - d₂ t (w t) ≤ 0
    linarith only [he₁w, he₂w, hload, hflux]
  obtain ⟨_, hE⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (u₁-u₂) c
    (h₁.2.1.sub h₂.2.1) hw
    (h₁.2.2.2.1.sub hp h₂.2.2.2.1 h₁.2.1 h₂.2.1) hshared
  have hinit : (u₁-u₂) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    change u₁ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) - u₂ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0
    rw [hinit₁, hinit₂, sub_self]
  have hzE : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (0 : PParabolic.FunctionSpaces.ValueLp D) c = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D), hc] with x hx hy
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hx
    rw [hx, hy]
  intro t
  have hEt := hE (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hinit, hzE, sub_zero] at hEt
  have hI : (∫ τ, (d₁ τ-d₂ τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  have he0 := le_antisymm (hEt.trans_le hI)
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg ((u₁-u₂) t) c)
  have horder := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp he0
  filter_upwards [horder, Lp.coeFn_sub (u₁ t) (u₂ t), hc] with x hx hy hz
  change (u₁ t - u₂ t) x ≤ c x at hx
  rw [hy, hz] at hx
  change u₁ t x - u₂ t x ≤ (0 : ℝ) at hx
  linarith only [hx]

private theorem continuous_joint_uniform_bound {n : ℕ} {b T : ℝ}
    (F : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hF : ∀ s t x y, |F t x-F s y| ≤
      L * PParabolic.spatialLength (x-y) + M * |t.val-s.val|) :
    Continuous (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b T => F z.2 z.1) := by
  let K : ℝ≥0 := ⟨L * ‖PParabolic.HilbertVec.ofVecL n‖ + M,
    add_nonneg (mul_nonneg hL (norm_nonneg _)) hM⟩
  have hlip : LipschitzWith K (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b T => F z.2 z.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    have hsp : PParabolic.spatialLength (z.1-w.1) ≤ ‖PParabolic.HilbertVec.ofVecL n‖ * dist z w := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      have hh := (PParabolic.HilbertVec.ofVecL n).le_opNorm (z.1-w.1)
      have hd : dist z.1 w.1 ≤ dist z w := by
        change dist z.1 w.1 ≤ max (dist z.1 w.1) (dist z.2 w.2)
        exact le_max_left _ _
      change ‖PParabolic.HilbertVec.ofVecL n (z.1-w.1)‖ ≤ _
      exact hh.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    have htime : |z.2.val-w.2.val| ≤ dist z w := by
      change dist z.2 w.2 ≤ max (dist z.1 w.1) (dist z.2 w.2)
      exact le_max_right _ _
    have hs := mul_le_mul_of_nonneg_left hsp hL
    have ht := mul_le_mul_of_nonneg_left htime hM
    change |F z.2 z.1-F w.2 w.1| ≤ (L * ‖PParabolic.HilbertVec.ofVecL n‖+M) * dist z w
    nlinarith only [hF w.2 z.2 z.1 w.1,hs,ht]
  exact hlip.continuous


private theorem monotone_bounded_real_tendsto (f : ℕ → ℝ) (hf : Monotone f)
    (hb : BddAbove (range f)) : Tendsto f atTop (𝓝 (sSup (range f))) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    have hex : ∃ j, c < f j := by
      by_contra h
      have hh : sSup (range f) ≤ c := csSup_le (range_nonempty f) (by
        rintro y ⟨j,rfl⟩
        exact le_of_not_gt (fun hj => h ⟨j,hj⟩))
      exact not_lt_of_ge hh hc
    obtain ⟨j,hj⟩ := hex
    exact eventually_atTop.2 ⟨j, fun k hk => hj.trans_le (hf hk)⟩
  · intro c hc
    exact Eventually.of_forall fun j => (le_csSup hb ⟨j,rfl⟩).trans_lt hc

/-- Construct the source penalty paths and a
monotone sequence with a continuous uniform limit on the original closed
cylinder. The source exponent threshold, including p=2, is retained.
-/
private theorem smooth_penalty_monotone_uniform_limit {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (R b T a : ℝ)
    (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ (u : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
      (v : ℕ → PParabolic.Space n × ℝ → ℝ) (U : PParabolic.Space n × ℝ → ℝ),
      (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (u j)) ∧
      (∀ j, Continuous (v j) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          v j (x,t.val) = u j t x) ∧
      (∀ z, (∀ j, 0 ≤ v j z ∧ v j z ≤ a) ∧ Monotone (fun j => v j z)) ∧
      TendstoUniformlyOn v U atTop (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
      Continuous U ∧ (∀ z, 0 ≤ U z ∧ U z ≤ a) ∧
      (∀ x, U (x,b) = 0) ∧
      (∀ x, R ≤ PParabolic.spatialLength x → ∀ t ∈ Icc b T, U (x,t) = 0) ∧
      (∀ z, Tendsto (fun j => v j z) atTop (𝓝 (U z))) := by
  classical
  have hex (j : ℕ) : ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u := by
    obtain ⟨u,hu,_⟩ := PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b T hbT (((j+1 : ℕ) : ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (j+1) a ha ψ hψ.continuous hbψ) 0
    exact ⟨u,hu⟩
  choose u hu using hex
  obtain ⟨r,hr,hrR,hsr⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_inner_support_radius R b T hR ψ hcψ hsψ
  have hs : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T :=
    fun z hz => ⟨(hsr hz).1,(hsψ hz).2⟩
  have hrepr (j : ℕ) := PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_joint_lipschitz_representative hn p a r R b T
    ha hr hrR hbT hp ψ hψ hcψ hs hbψ (j+1) (by omega) (u j) (hu j)
  choose V _hVc hrep hzero hinit hbound _hspace _htime hjoint using hrepr
  let L : ℝ := max (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) 0
  let M : ℝ := max (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ) 0
  have hL : 0 ≤ L := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  let F : ℕ → PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n → ℝ := fun j t x => V j (x,t.val)
  have hF (j : ℕ) (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x y : PParabolic.Space n) :
      |F j t x-F j s y| ≤ L * PParabolic.spatialLength (x-y)+M*|t.val-s.val| := by
    exact (hjoint j s.val s.property t.val t.property x y).trans
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
        rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
  have hFc (j) : Continuous (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b T => F j z.2 z.1) :=
    continuous_joint_uniform_bound (F j) L M hL hM (hF j)
  let v : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => F j (projIcc b T hbT.le z.2) z.1
  have hvc (j) : Continuous (v j) := (hFc j).comp
    (continuous_fst.prodMk ((continuous_projIcc (h := hbT.le)).comp continuous_snd))
  have hveq (j) (x : PParabolic.Space n) (t : ℝ) (ht : t ∈ Icc b T) :
      v j (x,t) = V j (x,t) := by
    simp only [v,F,projIcc_of_mem hbT.le ht]
  have hvb (z) (j) : 0 ≤ v j z ∧ v j z ≤ a :=
    hbound j _ (projIcc b T hbT.le z.2).property z.1
  have hmonoF (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n) : Monotone (fun j => F j s x) := by
    intro i j hij
    by_cases hx : x ∈ PParabolic.euclideanBall R
    · have hae : (fun x => max (F i s x-F j s x) 0) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (fun _ => 0) := by
        filter_upwards [hrep i s,hrep j s,
          penalty_evolution_mono_index hn p (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hp b T hbT (i+1) (j+1) (by omega)
            a ha ψ hψ.continuous hbψ (u i) (u j) (hu i) (hu j) s] with y hi hj hle
        exact max_eq_right (sub_nonpos.mpr (by simpa only [F,hi,hj] using hle))
      have hci : Continuous (fun x => F i s x) := (hFc i).comp (continuous_id.prodMk continuous_const)
      have hcj : Continuous (fun x => F j s x) := (hFc j).comp (continuous_id.prodMk continuous_const)
      have he := Measure.eqOn_open_of_ae_eq hae (PParabolic.Analysis.isOpen_euclideanBall R)
        (((hci.sub hcj).max continuous_const).continuousOn) continuousOn_const hx
      have hle := le_max_left (F i s x-F j s x) 0
      change max (F i s x-F j s x) 0 = 0 at he
      rw [he] at hle
      linarith
    · change V i (x,s.val) ≤ V j (x,s.val)
      rw [hzero i s.val s.property x (le_of_not_gt hx),hzero j s.val s.property x (le_of_not_gt hx)]
  have hmono (z) : Monotone (fun j => v j z) := hmonoF _ _
  let U : PParabolic.Space n × ℝ → ℝ := fun z => sSup (range fun j => v j z)
  have hb (z) : BddAbove (range fun j => v j z) :=
    ⟨a,by rintro y ⟨j,rfl⟩; exact (hvb z j).2⟩
  have hlim (z) : Tendsto (fun j => v j z) atTop (𝓝 (U z)) :=
    monotone_bounded_real_tendsto _ (hmono z) (hb z)
  have hUb (z) : 0 ≤ U z ∧ U z ≤ a :=
    ⟨(hvb z 0).1.trans (le_csSup (hb z) ⟨0,rfl⟩),
      csSup_le (range_nonempty _) (by rintro y ⟨j,rfl⟩; exact (hvb z j).2)⟩
  let FU : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n → ℝ := fun t x => U (x,t.val)
  have hFU (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x y : PParabolic.Space n) :
      |FU t x-FU s y| ≤ L*PParabolic.spatialLength (x-y)+M*|t.val-s.val| := by
    let C := L*PParabolic.spatialLength (x-y)+M*|t.val-s.val|
    have hseq (j) : |v j (x,t.val)-v j (y,s.val)| ≤ C := by
      simpa only [hveq j x t.val t.property,hveq j y s.val s.property] using hF j s t x y
    have hle : FU t x ≤ FU s y+C := by
      apply csSup_le (range_nonempty _)
      rintro z ⟨j,rfl⟩
      have hj := (abs_le.mp (hseq j)).2
      have hy : v j (y,s.val) ≤ FU s y := le_csSup (hb _) ⟨j,rfl⟩
      linarith
    have hge : FU s y ≤ FU t x+C := by
      apply csSup_le (range_nonempty _)
      rintro z ⟨j,rfl⟩
      have hj := (abs_le.mp (hseq j)).1
      have hx : v j (x,t.val) ≤ FU t x := le_csSup (hb _) ⟨j,rfl⟩
      linarith
    apply abs_le.mpr
    constructor <;> linarith
  have hUclamp (z) : U z = FU (projIcc b T hbT.le z.2) z.1 := by
    apply congrArg sSup
    apply congrArg range
    funext j
    simp only [v,F,projIcc_of_mem hbT.le (projIcc b T hbT.le z.2).property]
  have hUc : Continuous U := by
    have hc := (continuous_joint_uniform_bound FU L M hL hM hFU).comp
      (continuous_fst.prodMk ((continuous_projIcc (h := hbT.le)).comp continuous_snd))
    exact hc.congr (fun z => (hUclamp z).symm)
  have hC : IsCompact (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T) :=
    (PParabolic.Analysis.isBounded_euclideanBall R).isCompact_closure.prod isCompact_Icc
  have hunif : TendstoUniformlyOn v U atTop (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) := by
    let C := closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T
    let : CompactSpace C := isCompact_iff_compactSpace.mp hC
    have h := Monotone.tendstoUniformly_of_forall_tendsto
      (fun j => (hvc j).comp continuous_subtype_val)
      (show Monotone (fun j (z : C) => v j z.val) from fun i j hij z => hmono z hij)
      (hUc.comp continuous_subtype_val) (fun z : C => hlim z.val)
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr h
  refine ⟨u,v,U,hu,?_,fun z => ⟨hvb z,hmono z⟩,hunif,hUc,hUb,?_,?_,hlim⟩
  · intro j
    refine ⟨hvc j,?_⟩
    intro t
    simpa only [hveq j _ t.val t.property] using hrep j t
  · intro x
    have he (j) : v j (x,b) = 0 := by
      rw [hveq j x b ⟨le_rfl,hbT.le⟩]
      exact hinit j x
    change sSup (range fun j => v j (x,b)) = 0
    simp only [he,range_const,csSup_singleton]
  · intro x hx t ht
    have he (j) : v j (x,t) = 0 := by
      rw [hveq j x t ht]
      exact hzero j t ht x hx
    change sSup (range fun j => v j (x,t)) = 0
    simp only [he,range_const,csSup_singleton]


private theorem penalty_continuous_rep_raw {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbT : b < T)
    (N : ℕ) (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (v : PParabolic.Space n × ℝ → ℝ) (hv : Continuous v)
    (hrep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) = u t x) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder D b T) v G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y
          ∂volume.restrict (PParabolic.spaceTimeCylinder D b T)) =
        ∫ y, (N:ℝ)*max (ψ y-max (v y) 0) 0 * φ.val y
          ∂volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
  obtain ⟨z,d,hw⟩ := hu.2
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (v (y.1,y.2.val))
  have hfc : Continuous f := by
    unfold f PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
    exact continuous_const.mul
      (((hψ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).sub
        ((hv.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).max continuous_const)).max continuous_const)
  have hfb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y| ≤ (N:ℝ)*a := by
    apply Eventually.of_forall
    intro y
    rw [abs_of_nonneg (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hbψ y.1 y.2 (v (y.1,y.2.val))).1]
    exact (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hbψ y.1 y.2 (v (y.1,y.2.val))).2.1
  have hvr (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hrep (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
    exact hx
  have heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d := by
    filter_upwards [hw.2.2.2.2] with t ht
    intro w
    change d t w + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x))
      (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    rw [ht w]
    apply integral_congr_ae
    filter_upwards [hvr t] with x hx
    change PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) =
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (v (x,t.val)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x)
    rw [hx]
  obtain ⟨q,G,hraw,hshare,hjoint⟩ := PParabolic.Regularity.Internal.Reception.Singular.exists_raw_of_forced_fullEnergy
    hn p ho hb hp hbT u (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d
    f ((N:ℝ)*a) (hw.toFullEnergyWitness hp) heq hfc.aestronglyMeasurable hfb
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => q (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,t.val) := by
    filter_upwards [hshare] with t ht
    exact ht.1.trans (hvr t).symm
  have hqv : q =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] v :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hraw.value_memLp.aestronglyMeasurable
      hv.aestronglyMeasurable (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsections)
  have hrawV := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hraw) hqv EventuallyEq.rfl)
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hEq (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y
        ∂volume.restrict (PParabolic.spaceTimeCylinder D b T)) =
      ∫ y, (N:ℝ)*max (ψ y-max (v y) 0) 0 * φ.val y
        ∂volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [← hμ]
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p q G φ y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
        apply integral_congr_ae
        filter_upwards [hqv] with y hy
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hy]
      _ = ∫ y, f y * φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hjoint φ
      _ = _ := by
        simpa only [f,PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty] using PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
          (fun y => (N:ℝ)*max (ψ y-max (v y) 0) 0 * φ.val y)
  have hcar := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hrawV)).open_carriers
  have hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (PParabolic.spaceTimeCylinder D b T) v G :=
    PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy (by rw [← hμ]; exact hrawV.value_memLp.aestronglyMeasurable) hcar.2
  refine ⟨G,hrawV,⟨hE,?_⟩,hEq⟩
  intro φ hφ
  rw [hEq φ]
  exact integral_nonneg fun y => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)) (hφ y)


private theorem penalty_uniform_source_budget {n : ℕ} (p : PParabolic.Exponent)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (a : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Q)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (hvb : ∀ j z, 0 ≤ v j z ∧ v j z ≤ a)
    (hraw : ∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p Q (v j) G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) G φ z ∂volume.restrict Q) =
        ∫ z, ((j+1 : ℕ):ℝ)*max (ψ z-max (v j z) 0) 0 * φ.val z ∂volume.restrict Q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ((j+1 : ℕ):ℝ) *
      (∫ z, max (ψ z-v j z) 0 ∂volume.restrict Q) ≤ B := by
  classical
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcψ hQ hsψ
  let φ : PParabolic.Analysis.smoothTestSubmodule Q := ⟨χ,hχ,hcχ,hsχ⟩
  obtain ⟨B,hB,hMass⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_source_mass_compact
      (p := p) hQ a hcχ hsχ
  have hsource (j : ℕ) : ((j+1 : ℕ):ℝ) *
      (∫ z, max (ψ z-v j z) 0 ∂volume.restrict Q) ≤ B := by
    obtain ⟨G,hG,hEq⟩ := hraw j
    obtain ⟨μ,hμloc,_hμreg,hrepr,hmass⟩ := hMass hG
      (Eventually.of_forall fun z => (hvb j z).1) (Eventually.of_forall fun z => (hvb j z).2)
    let : IsLocallyFiniteMeasure μ := hμloc
    let E : Set Q := Subtype.val ⁻¹' tsupport χ
    have hEF : μ E ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass
    let : IsFiniteMeasure (μ.restrict E) := isFiniteMeasure_restrict.mpr hEF
    have hiχ : Integrable (fun z : Q => χ z.val) μ :=
      PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ φ
    have hχμ : (∫ z : Q, χ z.val ∂μ) ≤ B := by
      calc
        _ = ∫ z in E, χ z.val ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (fun (z : Q) (hz : z ∉ E) => by
            have hz' : z.val ∉ tsupport χ := hz
            exact image_eq_zero_of_notMem_tsupport hz')).symm
        _ ≤ ∫ _z in E, (1 : ℝ) ∂μ :=
          integral_mono_ae hiχ.integrableOn (integrable_const 1)
            (Eventually.of_forall fun z => (hχ01 z.val).2)
        _ = (μ E).toReal := by simp [Measure.real]
        _ ≤ B := by
          have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
          simpa only [ENNReal.toReal_ofReal hB] using hh
    have hpoint (z : PParabolic.Space n × ℝ) :
        ((j+1 : ℕ):ℝ)*max (ψ z-max (v j z) 0) 0 * χ z =
          ((j+1 : ℕ):ℝ)*max (ψ z-v j z) 0 := by
      rw [max_eq_left (hvb j z).1]
      by_cases hz : z ∈ tsupport ψ
      · rw [hχ1.self_of_nhdsSet z hz,mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hz,
          max_eq_right (by linarith [(hvb j z).1] : 0-v j z ≤ 0),mul_zero,zero_mul]
    calc
      _ = ∫ z, ((j+1 : ℕ):ℝ)*max (ψ z-v j z) 0 ∂volume.restrict Q :=
        (integral_const_mul _ _).symm
      _ = ∫ z, ((j+1 : ℕ):ℝ)*max (ψ z-max (v j z) 0) 0 * φ.val z ∂volume.restrict Q :=
        integral_congr_ae (Eventually.of_forall fun z => (hpoint z).symm)
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) G φ z ∂volume.restrict Q := (hEq φ).symm
      _ = ∫ z : Q, χ z.val ∂μ := hrepr φ
      _ ≤ B := hχμ
  exact ⟨B,hB,hsource⟩

/-- The residual source bound forces contact. This uses the actual signed
penalty equation, with the cutoff fixed before the penalty index is chosen.
-/
private theorem penalty_limit_contact {n : ℕ} (p : PParabolic.Exponent)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) [IsFiniteMeasure (volume.restrict Q)]
    (a : ℝ) (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Q)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (hvc : ∀ j, Continuous (v j))
    (hvb : ∀ j z, 0 ≤ v j z ∧ v j z ≤ a)
    (hraw : ∀ j, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p Q (v j) G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) G φ z ∂volume.restrict Q) =
        ∫ z, ((j+1 : ℕ):ℝ)*max (ψ z-max (v j z) 0) 0 * φ.val z ∂volume.restrict Q)
    (U : PParabolic.Space n × ℝ → ℝ) (hUc : Continuous U) (hUb : ∀ z, 0 ≤ U z ∧ U z ≤ a)
    (hvU : ∀ j z, v j z ≤ U z) : ∀ z, ψ z ≤ U z := by
  classical
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcψ hQ hsψ
  let φ : PParabolic.Analysis.smoothTestSubmodule Q := ⟨χ,hχ,hcχ,hsχ⟩
  obtain ⟨B,hB,hMass⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_source_mass_compact
      (p := p) hQ a hcχ hsχ
  have hresInt (w : PParabolic.Space n × ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) :
      Integrable (fun z => max (ψ z-w z) 0) (volume.restrict Q) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (((hψ.sub hw).max continuous_const).aestronglyMeasurable) a
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    change max (ψ z-w z) 0 ≤ a
    exact max_le (by linarith [(hbψ z).2,hw0 z]) ((hbψ z).1.trans (hbψ z).2)
  have hsource (j : ℕ) : ((j+1 : ℕ):ℝ) *
      (∫ z, max (ψ z-v j z) 0 ∂volume.restrict Q) ≤ B := by
    obtain ⟨G,hG,hEq⟩ := hraw j
    obtain ⟨μ,hμloc,_hμreg,hrepr,hmass⟩ := hMass hG
      (Eventually.of_forall fun z => (hvb j z).1) (Eventually.of_forall fun z => (hvb j z).2)
    let : IsLocallyFiniteMeasure μ := hμloc
    let E : Set Q := Subtype.val ⁻¹' tsupport χ
    have hEF : μ E ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass
    let : IsFiniteMeasure (μ.restrict E) := isFiniteMeasure_restrict.mpr hEF
    have hiχ : Integrable (fun z : Q => χ z.val) μ :=
      PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ φ
    have hχμ : (∫ z : Q, χ z.val ∂μ) ≤ B := by
      calc
        _ = ∫ z in E, χ z.val ∂μ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (fun (z : Q) (hz : z ∉ E) => by
            have hz' : z.val ∉ tsupport χ := hz
            exact image_eq_zero_of_notMem_tsupport hz')).symm
        _ ≤ ∫ _z in E, (1 : ℝ) ∂μ :=
          integral_mono_ae hiχ.integrableOn (integrable_const 1)
            (Eventually.of_forall fun z => (hχ01 z.val).2)
        _ = (μ E).toReal := by simp [Measure.real]
        _ ≤ B := by
          have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
          simpa only [ENNReal.toReal_ofReal hB] using hh
    have hpoint (z : PParabolic.Space n × ℝ) :
        ((j+1 : ℕ):ℝ)*max (ψ z-max (v j z) 0) 0 * χ z =
          ((j+1 : ℕ):ℝ)*max (ψ z-v j z) 0 := by
      rw [max_eq_left (hvb j z).1]
      by_cases hz : z ∈ tsupport ψ
      · rw [hχ1.self_of_nhdsSet z hz,mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hz,
          max_eq_right (by linarith [(hvb j z).1] : 0-v j z ≤ 0),mul_zero,zero_mul]
    calc
      _ = ∫ z, ((j+1 : ℕ):ℝ)*max (ψ z-v j z) 0 ∂volume.restrict Q :=
        (integral_const_mul _ _).symm
      _ = ∫ z, ((j+1 : ℕ):ℝ)*max (ψ z-max (v j z) 0) 0 * φ.val z ∂volume.restrict Q :=
        integral_congr_ae (Eventually.of_forall fun z => (hpoint z).symm)
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) G φ z ∂volume.restrict Q := (hEq φ).symm
      _ = ∫ z : Q, χ z.val ∂μ := hrepr φ
      _ ≤ B := hχμ
  let I : ℝ := ∫ z, max (ψ z-U z) 0 ∂volume.restrict Q
  have hI : 0 ≤ I := integral_nonneg fun _ => le_max_right _ _
  have hNI (j : ℕ) : ((j+1 : ℕ):ℝ)*I ≤ B := by
    have hle : I ≤ ∫ z, max (ψ z-v j z) 0 ∂volume.restrict Q :=
      integral_mono_ae (hresInt U hUc (fun z => (hUb z).1))
        (hresInt (v j) (hvc j) (fun z => (hvb j z).1))
        (Eventually.of_forall fun z => max_le_max (sub_le_sub_left (hvU j z) _) le_rfl)
    exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (j+1))).trans (hsource j)
  have hIz : I = 0 := by
    apply le_antisymm _ hI
    by_contra h
    have hpos : 0 < I := lt_of_not_ge h
    obtain ⟨j,hj⟩ := exists_nat_gt (B/I)
    have hprod : B < (j:ℝ)*I := (div_lt_iff₀ hpos).mp hj
    have hmore : (j:ℝ) ≤ ((j+1 : ℕ):ℝ) := by exact_mod_cast Nat.le_succ j
    exact (not_lt_of_ge (hNI j)) (hprod.trans_le (mul_le_mul_of_nonneg_right hmore hI))
  have hae : (fun z => max (ψ z-U z) 0) =ᵐ[volume.restrict Q] (fun _ => 0) :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => le_max_right _ _)
      (hresInt U hUc (fun z => (hUb z).1))).mp hIz
  have he := Measure.eqOn_open_of_ae_eq hae hQ
    (((hψ.sub hUc).max continuous_const).continuousOn) continuousOn_const
  intro z
  by_cases hz : z ∈ Q
  · have hz0 : max (ψ z-U z) 0 = 0 := he hz
    have hh := le_max_left (ψ z-U z) 0
    rw [hz0] at hh
    linarith
  · rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (hsψ hs))]
    exact (hUb z).1


open LocalEnergy.Weak

private theorem penalty_limit_weak_solutions {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (Q C : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (hQC : Q ⊆ C) (a : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (hvb : ∀ j z, 0 ≤ v j z ∧ v j z ≤ a)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : ∀ j, PParabolic.IsWeakSupersolutionWith p Q (v j) (G j))
    (hEq : ∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z ∂volume.restrict Q) =
      ∫ z, ((j+1 : ℕ):ℝ)*max (ψ z-max (v j z) 0) 0 * φ.val z ∂volume.restrict Q)
    (U : PParabolic.Space n × ℝ → ℝ) (hUc : Continuous U)
    (hlim : ∀ z, Tendsto (fun j => v j z) atTop (𝓝 (U z)))
    (hunif : TendstoUniformlyOn v U atTop C) :
    PParabolic.IsWeakSupersolution p Q U ∧
      PParabolic.IsWeakSolution p (Q ∩ {z | ψ z < U z}) U ∧
      PParabolic.IsWeakSolution p (Q \ tsupport ψ) U := by
  obtain ⟨H,hH,_hK,μ,ν,_hμloc,_hμreg,_hνreg,hμrep,hνrep,hνlim,_hνsupp⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Q hQ a v G U hraw
      (fun j => Eventually.of_forall fun z => hvb j z) (Eventually.of_forall hlim)
  have hlocal (V : Set (PParabolic.Space n × ℝ)) (hVQ : V ⊆ Q)
      (hz : ∀ φ : PParabolic.Analysis.smoothTestSubmodule V, ∀ᶠ j in atTop,
        ∀ z ∈ tsupport φ.val, max (ψ z-max (v j z) 0) 0 = 0) :
      PParabolic.IsWeakSolution p V U := by
    have hEV : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V U H :=
      ⟨hH.1.1.mono_measure (Measure.restrict_mono hVQ le_rfl),
        hH.1.2.1.mono_measure (Measure.restrict_mono hVQ le_rfl),
        fun D hD hDc s t hst hDV => hH.1.2.2 D hD hDc s t hst (hDV.trans hVQ)⟩
    refine ⟨hEV.hasLocalBochnerSobolev,H,hEV.hasCoherentSpatialGradient,?_⟩
    intro φ
    let Φ : PParabolic.Analysis.smoothTestSubmodule Q :=
      ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hVQ⟩
    have hev : ∀ᶠ j in atTop, (∫ z : Q, Φ.val z.val ∂ν j) = 0 := by
      filter_upwards [hz φ] with j hj
      rw [← (hνrep j Φ).2.2,hEq j Φ]
      apply integral_eq_zero_of_ae
      apply Eventually.of_forall
      intro z
      by_cases hm : z ∈ tsupport φ.val
      · change ((j+1 : ℕ):ℝ)*max (ψ z-max (v j z) 0) 0 * φ.val z = 0
        rw [hj z hm,mul_zero,zero_mul]
      · change ((j+1 : ℕ):ℝ)*max (ψ z-max (v j z) 0) 0 * φ.val z = 0
        rw [image_eq_zero_of_notMem_tsupport hm,mul_zero]
    have hμzero : (∫ z : Q, Φ.val z.val ∂μ) = 0 :=
      tendsto_nhds_unique (hνlim Φ) (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    have hzV (z) (hz : z ∉ V) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p U H φ.val (fun hm => hz (φ.property.2.2 hm))
    have hzQ (z) (hz : z ∉ Q) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H Φ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p U H Φ.val (fun hm => hz (Φ.property.2.2 hm))
    calc
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ.val z ∂volume := setIntegral_eq_integral_of_forall_compl_eq_zero hzV
      _ = ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H Φ.val z :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzQ).symm
      _ = ∫ z : Q, Φ.val z.val ∂μ := (hμrep Φ).2.2
      _ = 0 := hμzero
  refine ⟨(PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hH)),hlocal _ inter_subset_left ?_,hlocal _ sdiff_subset ?_⟩
  · intro φ
    by_cases hne : (tsupport φ.val).Nonempty
    · obtain ⟨z,hz,hmin⟩ := φ.property.2.1.exists_isMinOn hne (hUc.sub hψ).continuousOn
      have hgap : 0 < U z-ψ z := sub_pos.mpr (φ.property.2.2 hz).2
      have hev := (Metric.tendstoUniformlyOn_iff.mp hunif) ((U z-ψ z)/2) (by linarith)
      filter_upwards [hev] with j hj y hy
      have hdist := hj y (hQC (φ.property.2.2 hy).1)
      rw [Real.dist_eq] at hdist
      have hlow := hmin hy
      change U z-ψ z ≤ U y-ψ y at hlow
      have hclose := (abs_lt.mp hdist).2
      apply max_eq_right
      have hmax : v j y ≤ max (v j y) 0 := le_max_left _ _
      linarith
    · exact Eventually.of_forall fun j y hy => (hne ⟨y,hy⟩).elim
  · intro φ
    exact Eventually.of_forall fun j z hz => by
      rw [image_eq_zero_of_notMem_tsupport (φ.property.2.2 hz).2,
        max_eq_left (hvb j z).1]
      exact max_eq_right (by linarith [(hvb j z).1])


private theorem penalty_profile_energy_budget {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbT : b < T)
    (N : ℕ) (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (v : PParabolic.Space n × ℝ → ℝ) (hv : Continuous v) (hvb : ∀ z, 0 ≤ v z ∧ v z ≤ a)
    (hrep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) = u t x)
    (B : ℝ) (hB : (N:ℝ)*(∫ z, max (ψ z-v z) 0 ∂volume.restrict (PParabolic.spaceTimeCylinder D b T)) ≤ B) :
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,t.val)) ∧
      (∫ t, ‖z t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a*B := by
  obtain ⟨z,d,hw⟩ := hu.2
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T) N a ha ψ hψ hbψ
  obtain ⟨A,G,hR,_hAlp,hGlp,hEnergy⟩ := hw.exists_joint_energy_representatives hp hbT hg
  have hvr (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hrep (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
    exact hx
  have hAV : A =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] fun y => v (y.1,y.2.val) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hR.1
      (hv.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable
      (hR.2.2.mono fun t ht => ht.1.trans (hvr t).symm)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 (A y)
  have hFm : AEStronglyMeasurable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hAm : AEStronglyMeasurable (fun y => max (A y) 0) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
      (continuous_id.max continuous_const).comp_aestronglyMeasurable hR.1
    have hdiff := (hψ.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable.sub hAm
    exact ((continuous_id.max continuous_const).comp_aestronglyMeasurable hdiff).const_mul (N:ℝ)
  have hFb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |F y| ≤ (N:ℝ)*a := by
    apply Eventually.of_forall
    intro y
    rw [abs_of_nonneg (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hbψ y.1 y.2 (A y)).1]
    exact (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hbψ y.1 y.2 (A y)).2.1
  have hFi : Integrable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hFm ((N:ℝ)*a) hFb)
  have hFAi : Integrable (fun y => F y*A y) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hi := hFi.bdd_mul hR.1 (hAV.mono fun y hy => by
      rw [hy,Real.norm_eq_abs,abs_of_nonneg (hvb _).1]
      exact (hvb _).2)
    simpa only [mul_comm] using hi
  have hFmass : (∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ B := by
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    calc
      _ = ∫ y, (N:ℝ)*max (ψ (y.1,y.2.val)-v (y.1,y.2.val)) 0 ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
        apply integral_congr_ae
        filter_upwards [hAV] with y hy
        simp only [F,PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,hy,max_eq_left (hvb _).1]
      _ = ∫ y, (N:ℝ)*max (ψ y-v y) 0 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T (fun y => (N:ℝ)*max (ψ y-v y) 0)
      _ = (N:ℝ)*(∫ y, max (ψ y-v y) 0 ∂volume.restrict (PParabolic.spaceTimeCylinder D b T)) := by
        rw [hμ,integral_const_mul]
      _ ≤ B := hB
  have hWork : (∫ y, F y*A y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ a*B := by
    calc
      _ ≤ ∫ y, a*F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
        integral_mono_ae hFAi (hFi.const_mul a) (hAV.mono fun y hy => by
          have h0 : 0 ≤ F y := (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hbψ y.1 y.2 (A y)).1
          have hbA : A y ≤ a := hy ▸ (hvb _).2
          nlinarith)
      _ = a*(∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := integral_const_mul _ _
      _ ≤ a*B := mul_le_mul_of_nonneg_left hFmass ha
  have hfull : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbT) (PParabolic.FunctionSpaces.Evolution.terminalTime hbT) = PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hslice : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbT) (PParabolic.FunctionSpaces.Evolution.terminalTime hbT) = univ := by
      ext t
      exact iff_of_true ⟨t.property.1,t.property.2.le⟩ (mem_univ t)
    simp only [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure,hslice,Measure.restrict_univ]
  have he := hEnergy (PParabolic.FunctionSpaces.Evolution.initialTime hbT) (PParabolic.FunctionSpaces.Evolution.terminalTime hbT) hbT.le
  rw [hfull,hu.1,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_add] at he
  have hWorkEq : (∫ t, ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (A (x,t))*A (x,t)
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ y, F y*A y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
    (integral_prod_symm _ hFAi).symm
  rw [hWorkEq] at he
  have hprofEq : (∫ t, ‖z t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hR.2.2] with t ht
    rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient,PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
    exact integral_congr_ae (ht.2.mono fun x hx => congrArg (fun a : PParabolic.HilbertVec n => ‖a‖ ^ p.val) hx.symm)
  refine ⟨z,hw.1,?_,?_⟩
  · filter_upwards [hw.2.2.1] with t ht
    exact ((z t).toValueLp_ae hp).symm.trans (by rw [ht]; exact (hvr t).symm)
  · rw [hprofEq]
    have hnonneg : 0 ≤ ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime hbT)‖ ^ 2 / 2 := by positivity
    linarith only [he,hWork,hnonneg]


private theorem zero_trace_of_bounded_profiles {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) (b T a : ℝ)
    (ha : 0 ≤ a) (z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hzm : ∀ j, MemLp (z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbudget : ∃ B : ℝ, ∀ j, (∫ t, ‖z j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (hvc : ∀ j, Continuous (v j))
    (hvb : ∀ j y, 0 ≤ v j y ∧ v j y ≤ a)
    (hrep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z j t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v j (x,t.val))
    (U : PParabolic.Space n × ℝ → ℝ) (hUc : Continuous U) (hUb : ∀ y, 0 ≤ U y ∧ U y ≤ a)
    (hlim : ∀ y, Tendsto (fun j => v j y) atTop (𝓝 (U y))) :
    ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p ho,
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => U (x,t) := by
  classical
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  let V : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun j y => v j (y.1,y.2.val)
  let A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => U (y.1,y.2.val)
  have hVm (j) : MemLp (V j) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply MemLp.of_bound ((hvc j).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable a
    exact Eventually.of_forall fun y => by
      change ‖v j (y.1,y.2.val)‖ ≤ a
      rw [Real.norm_eq_abs,abs_of_nonneg (hvb j _).1]
      exact (hvb j _).2
  have hAm : MemLp A p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply MemLp.of_bound (hUc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable a
    exact Eventually.of_forall fun y => by
      change ‖U (y.1,y.2.val)‖ ≤ a
      rw [Real.norm_eq_abs,abs_of_nonneg (hUb _).1]
      exact (hUb _).2
  have hconvE : Tendsto (fun j => eLpNorm (V j-A) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun j => (hVm j).aestronglyMeasurable) hAm (memLp_const a)
      (fun j => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hvb j _).1,Real.norm_eq_abs,abs_of_nonneg ha]
        exact (hvb j _).2) (Eventually.of_forall fun y => hlim (y.1,y.2.val))
  have hconv : Tendsto (fun j => (hVm j).toLp (V j)) atTop (𝓝 (hAm.toLp A)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' V hVm A hAm).mpr hconvE
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C,_hC,hCbound⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p ho hb
  let S : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear.mkContinuous C (fun q => hCbound q.toClass)
  let J : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := S.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  obtain ⟨e,he,_heInv⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := ℝ) p
  have hJ (j) : J ((hzm j).toLp (z j)) = e ((hVm j).toLp (V j)) := by
    apply Lp.ext
    filter_upwards [S.coeFn_compLpL ((hzm j).toLp (z j)),(hzm j).coeFn_toLp,
      he ((hVm j).toLp (V j)),
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections (hVm j).coeFn_toLp,hrep j]
      with t ht hz heV hVs hs
    change (S.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ((hzm j).toLp (z j))) t = _
    rw [ht,hz]
    apply Lp.ext
    exact hs.trans (heV.trans hVs).symm
  obtain ⟨W,σ,hσ,hW⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_timeDirichlet_weak_subsequence_of_integral_bound b T z hzm hbudget
  have hJW : J W = e (hAm.toLp A) := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    have hw := hW (L.comp J)
    have hs := (L.continuous.tendsto (e (hAm.toLp A))).comp
      (((e.continuous.tendsto (hAm.toLp A)).comp hconv).comp hσ.tendsto_atTop)
    change Tendsto (fun j => L (J ((hzm (σ j)).toLp (z (σ j))))) atTop (𝓝 (L (J W))) at hw
    simp only [hJ] at hw
    exact tendsto_nhds_unique hw hs
  have hsect : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (W t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val) := by
    have hS := S.coeFn_compLpL W
    change ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, J W t = S (W t) at hS
    rw [hJW] at hS
    filter_upwards [hS,he (hAm.toLp A),PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hAm.coeFn_toLp]
      with t ht heA hA
    rw [ht] at heA
    exact heA.trans hA
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := ho) (hb := hb)
  let wT : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ZeroTraceClass p ho := fun t => E (W t)
  have hwT : MemLp wT p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := E.toContinuousLinearMap.comp_memLp' (Lp.memLp W)
  let w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p ho := Function.extend (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) wT (fun _ => 0)
  have hwe (t : PParabolic.FunctionSpaces.Evolution.Time b T) : w t.val = wT t := Subtype.val_injective.extend_apply _ _ t
  have hwm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (memLp_congr_ae (Eventually.of_forall hwe)).mpr hwT
  refine ⟨w,PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp hwm,?_⟩
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [hsect] with t ht
  rw [hwe t]
  exact ht


/-- Complete smooth-obstacle construction conditional only on the exact recorded
WeakMajorant input. The full source zero-trace witness is constructed internally.
-/
private theorem smooth_energy_obstacle_with_weak_majorant_input
    (weakMajorant : ∀ {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (R b T a : ℝ)
    (_hR : 0 < R) (_hbT : b < T) (_ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (_hcψ : HasCompactSupport ψ)
    (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (_hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (_hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (_hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution _hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) _hp _hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (w : PParabolic.Space n × ℝ → ℝ)
    (_hw : AEStronglyMeasurable w (volume.restrict
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)))
    (_hrep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      w (x,t.val) = u t x)
    (v : PParabolic.Space n × ℝ → ℝ)
    (_hv : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) v)
    (_hvb : ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
      0 ≤ v z ∧ ψ z ≤ v z)
    (_hve : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G),
∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
      w z ≤ v z) {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (R b T a : ℝ)
    (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    let C := closure (PParabolic.euclideanBall R) ×ˢ Icc b T
    ∃ (u : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
      (v : ℕ → PParabolic.Space n × ℝ → ℝ) (U : PParabolic.Space n × ℝ → ℝ),
      (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (u j)) ∧
      (∀ j, ContinuousOn (v j) C ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          v j (x,t.val) = u j t x) ∧
      (∀ z ∈ C, (∀ j, 0 ≤ v j z ∧ v j z ≤ a) ∧ Monotone (fun j => v j z)) ∧
      TendstoUniformlyOn v U atTop C ∧
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
      PParabolic.IsWeakSupersolution p Q U ∧
      (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, U (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
            fun x => U (x,t)) ∧
      PParabolic.IsWeakSolution p (Q ∩ {z | ψ z < U z}) U ∧
      PParabolic.IsWeakSolution p (Q \ tsupport ψ) U ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p Q v →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
        ∀ᵐ z ∂volume.restrict Q, U z ≤ v z) := by
  classical
  obtain ⟨u,v,U,hu,hv,hvb,hunif,hUc,hUb,hinit,hzero,hlim⟩ :=
    smooth_penalty_monotone_uniform_limit hn p hp R b T a hR hbT ha ψ hψ hcψ hsψ hbψ
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let C : Set (PParabolic.Space n × ℝ) := closure (PParabolic.euclideanBall R) ×ˢ Icc b T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T = volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  let : IsFiniteMeasure (volume.restrict Q) := by
    rw [← hμ]
    exact inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)).prod
      (volume.restrict (Ioo b T))))
  have hraw (j) := penalty_continuous_rep_raw hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) hp hbT (j+1) a ha ψ hψ.continuous hbψ
    (u j) (hu j) (v j) (hv j).1 (hv j).2
  choose G _henergy hRaw hEq using hraw
  have hvU (j) (z) : v j z ≤ U z :=
    ge_of_tendsto (hlim z) (eventually_atTop.2 ⟨j,fun k hk => (hvb z).2 hk⟩)
  have hContact := penalty_limit_contact p Q hQ a ψ hψ.continuous hcψ hsψ hbψ v
    (fun j => (hv j).1) (fun j z => (hvb z).1 j) (fun j => ⟨G j,hRaw j,hEq j⟩)
    U hUc hUb hvU
  have hQC : Q ⊆ C := fun z hz => ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  obtain ⟨hSuper,hNoncontact,hOffSupport⟩ := penalty_limit_weak_solutions hn p Q C hQ hQC a
    ψ hψ.continuous v (fun j z => (hvb z).1 j) G hRaw hEq U hUc hlim hunif
  obtain ⟨B,_hB,hMass⟩ := penalty_uniform_source_budget p Q hQ a ψ hcψ hsψ v
    (fun j z => (hvb z).1 j) (fun j => ⟨G j,hRaw j,hEq j⟩)
  have hBudget (j) := penalty_profile_energy_budget hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) hp hbT (j+1) a ha ψ hψ.continuous hbψ (u j) (hu j)
    (v j) (hv j).1 (fun z => (hvb z).1 j) (hv j).2 B (hMass j)
  choose z hzm hzrep hzbudget using hBudget
  obtain ⟨w,hwm,hwrep⟩ := zero_trace_of_bounded_profiles hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) b T a ha z hzm ⟨a*B,hzbudget⟩ v (fun j => (hv j).1)
    (fun j z => (hvb z).1 j) hzrep U hUc hUb hlim
  refine ⟨u,v,U,hu,?_,?_,hunif,hUc.continuousOn,hSuper,?_,?_,?_,⟨w,hwm,hwrep⟩,hNoncontact,hOffSupport,?_⟩
  · intro j
    exact ⟨(hv j).1.continuousOn,(hv j).2⟩
  · intro z _hz
    exact hvb z
  · intro z _hz
    exact ⟨(hUb z).1,(hUb z).2,hContact z⟩
  · intro x _hx
    exact hinit x
  · intro x hx t ht
    have hxnot : x ∉ PParabolic.euclideanBall R := by
      rw [(PParabolic.Analysis.isOpen_euclideanBall R).frontier_eq] at hx
      exact hx.2
    exact hzero x (le_of_not_gt hxnot) t ht
  · intro w hw hwb hwe
    have hj (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, v j z ≤ w z :=
      weakMajorant hn p hp R b T a hR hbT ha ψ hψ hcψ hsψ hbψ (j+1) (by omega)
        (u j) (hu j) (v j) (hv j).1.aestronglyMeasurable (hv j).2 w hw hwb hwe
    filter_upwards [ae_all_iff.mpr hj] with z hz
    exact le_of_tendsto (hlim z) (Eventually.of_forall hz)




/-- Existence of the penalty family, including the following comparison.
No supplied penalty solutions, trace witnesses, contact or limit hypotheses.
-/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_energy_obstacle_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (R b T a : ℝ)
    (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    let C := closure (PParabolic.euclideanBall R) ×ˢ Icc b T
    ∃ (u : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
      (v : ℕ → PParabolic.Space n × ℝ → ℝ) (U : PParabolic.Space n × ℝ → ℝ),
      (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (u j)) ∧
      (∀ j, ContinuousOn (v j) C ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          v j (x,t.val) = u j t x) ∧
      (∀ z ∈ C, (∀ j, 0 ≤ v j z ∧ v j z ≤ a) ∧ Monotone (fun j => v j z)) ∧
      TendstoUniformlyOn v U atTop C ∧
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
      PParabolic.IsWeakSupersolution p Q U ∧
      (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, U (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
            fun x => U (x,t)) ∧
      PParabolic.IsWeakSolution p (Q ∩ {z | ψ z < U z}) U ∧
      PParabolic.IsWeakSolution p (Q \ tsupport ψ) U ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p Q v →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
        ∀ᵐ z ∂volume.restrict Q, U z ≤ v z) := by
  exact Wiener.Evolution.Penalty.smooth_energy_obstacle_with_weak_majorant_input (@PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_le_weak_majorant_source)
    hn p hp R b T a hR hbT ha ψ hψ hcψ hsψ hbψ

end Wiener.Evolution.Penalty
