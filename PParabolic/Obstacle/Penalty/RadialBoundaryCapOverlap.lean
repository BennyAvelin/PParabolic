/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.RadialBoundaryCap
public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Obstacle.Penalty.RadialBoundaryCapAEComparison
public import PParabolic.Obstacle.Penalty.RadialBoundaryCapSpatialComparison
import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Regularity.Power.JointCutoff
import PParabolic.Regularity.Power.BallCaccioppoli
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
import PParabolic.Obstacle.Penalty.Existence
import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
import PParabolic.Equation.Weak.Testing.NonnegativeDensity
import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import PParabolic.Regularity.Singular.Mass.Cutoffs
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Evolution Filter
open scoped ENNReal Topology NNReal
namespace Wiener.Evolution.Penalty
open Filter Wiener.Replacement
open Wiener.Replacement.Order

private theorem plateau_positivePart_norm_le {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (z : PParabolic.Sobolev p ho) :
    ‖PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z‖ ≤ ‖z‖ := by
  have hv : ‖(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.fst‖ ≤ ‖z.val.fst‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae z] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [PParabolic.Sobolev.norm_eq, PParabolic.Sobolev.norm_eq]
  exact Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hv p.pos.le)
      (Real.rpow_le_rpow (norm_nonneg _) (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_norm_le z) p.pos.le))
    (one_div_pos.mpr p.pos).le
private theorem overlap_cutoff_positivePart
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D)
    (Z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => (Z t).val.fst x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => ((U.interior t - c) x))
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ D)
    (hone : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 < (Z t).val.fst x → χ x = 1) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart (U.interior t-c)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 ((Z t).val.fst : PParabolic.Space n → ℝ)
            ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
  let P := fun t => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (Z t)
  have hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hZ.of_le_mul (c := 1)
      (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        simpa only [one_mul] using plateau_positivePart_norm_le p ho (Z t))
  let M := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier (p := p) (ho := ho) hn hb χ hχ hcχ hsχ
  let w := fun t => M (P t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := M.comp_memLp' hP
  have hclass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) = P t := by
    filter_upwards [hone] with t ht
    apply PParabolic.Sobolev.value_injective p ho
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb χ hχ hcχ hsχ (P t),
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (Z t), ht] with x hx hpv htx
    change (w t).scalarLp x = χ x * (P t).val.fst x at hx
    change (P t).val.fst x = max ((Z t).val.fst x) 0 at hpv
    change (w t).scalarLp x = (P t).val.fst x
    rw [hx, hpv]
    by_cases hz : 0 < (Z t).val.fst x
    · rw [htx hz, one_mul]
    · rw [max_eq_right (le_of_not_gt hz), mul_zero]
  refine ⟨w, hw, ?_, ?_⟩
  · filter_upwards [hclass, hvalue] with t ht hv
    have hscalar := congrArg (fun z : PParabolic.Sobolev p ho => z.val.fst) ht
    change (w t).scalarLp = (P t).val.fst at hscalar
    apply Lp.ext
    filter_upwards [(w t).toValueLp_ae hp, PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (Z t),
      hv, Lp.coeFn_posPart (U.interior t-c)] with x hx hpv hvx hpos
    rw [hx, hscalar, hpv, hvx, hpos]
  · filter_upwards [hclass] with t ht
    have hg := congrArg (fun z : PParabolic.Sobolev p ho => z.val.snd) ht
    change (w t).gradientLp = (P t).val.snd at hg
    change (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    rw [hg]
    exact PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (Z t)

private theorem localized_clipped_penalty_compare
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (N : ℕ) (ξ η : PParabolic.Space n × ℝ → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z₁ z₂ Z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (c : PParabolic.FunctionSpaces.ValueLp D)
    (hfull₁ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₁ z₁ d₁)
    (hfull₂ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₂ z₂ d₂)
    (hforce₁ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp
      (fun y => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ξ y.1 y.2 (u₁.interior y.2 y.1)) z₁ d₁)
    (hforce₂ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp
      (fun y => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N η y.1 y.2 (u₂.interior y.2 y.1)) z₂ d₂)
    (hreact₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ξ x t (u₁.interior t x)) 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hreact₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N η x t (u₂.interior t x)) 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hinit : u₁ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u₂ (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    (hc : (c : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => k)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hZvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => (Z t).val.fst x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => ((u₁.interior t-u₂.interior t-c) x))
    (hZgradient : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Z t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (z₁ t).val.snd x-(z₂ t).val.snd x)
    (hobs : ∀ x t, ξ (x,t) ≤ η (x,t)+k)
    (hlower₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ u₂.interior t x)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ D)
    (hone : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 < (Z t).val.fst x → χ x = 1) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u₁ t x ≤ u₂ t x+k := by
  obtain ⟨w, hw, hshared, hgradient⟩ := overlap_cutoff_positivePart hn p
    (ho := ho) (hb := hb) hp
    (u₁-u₂) c Z hZ hZvalue χ hχ hcχ hsχ hone
  have hWvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) = max (u₁.interior t x-u₂.interior t x-k) 0 := by
    filter_upwards [hshared] with t ht
    have hpoint := congrArg (fun z : PParabolic.FunctionSpaces.ValueLp D => (z : PParabolic.Space n → ℝ)) ht
    have hpath : (u₁-u₂).interior t-c = u₁.interior t-u₂.interior t-c := by
      rfl
    filter_upwards [Lp.coeFn_posPart (u₁.interior t-u₂.interior t-c),
      Lp.coeFn_sub (u₁.interior t) (u₂.interior t),
      Lp.coeFn_sub (u₁.interior t-u₂.interior t) c, hc] with x hpos hsub hsubc hcx
    rw [hpoint, hpath, hpos, hsubc]
    simp only [Pi.sub_apply, hsub, hcx]
  have hpair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (d₁ t-d₂ t) (w t) ≤ 0 := by
    filter_upwards [hforce₁, hforce₂, hreact₁, hreact₂, hWvalue,
      hlower₂, hgradient, hZgradient] with t he₁ he₂ hr₁ hr₂ hW hlow hg hZg
    have hload :
        (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ξ x t (u₁.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N η x t (u₂.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0 := by
      have hi₁ := hr₁.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))
      have hi₂ := hr₂.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))
      calc
        _ = ∫ x, (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ξ x t (u₁.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) -
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N η x t (u₂.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x))
            ∂PParabolic.FunctionSpaces.spatialMeasure D := (integral_sub hi₁ hi₂).symm
        _ ≤ 0 := by
          apply integral_nonpos_of_ae
          filter_upwards [hW, hlow] with x hWx hLow
          rw [← sub_mul, hWx]
          exact PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_shifted_source_pairing_nonpos N _ _ _ _ k hk hLow (hobs x t.val)
    have hflux : 0 ≤
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).val.snd x)) ((w t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₂ t).val.snd x)) ((w t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z₁ t).val.snd) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z₂ t).val.snd) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [hg, hZg] with x hx hz
      rw [← inner_sub_left, hx]
      simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq]
      split_ifs with h
      · rw [hz]
        exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [Pi.zero_apply, inner_zero_right, le_rfl]
    have he₁w := he₁ (w t)
    have he₂w := he₂ (w t)
    change d₁ t (w t)-d₂ t (w t) ≤ 0
    have hsum : (d₁ t (w t)-d₂ t (w t)) +
        ((∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).val.snd x)) ((w t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) -
         (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₂ t).val.snd x)) ((w t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D)) =
        (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ξ x t (u₁.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N η x t (u₂.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by linarith [he₁w, he₂w]
    linarith only [hsum, hflux, hload]
  have hweak := hfull₁.2.2.2.sub hp hfull₂.2.2.2 hfull₁.2.1 hfull₂.2.1
  obtain ⟨_, henergy⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (u₁-u₂) c
    (hfull₁.2.1.sub hfull₂.2.1) hw hweak hshared
  have hinitdiff : (u₁-u₂) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    change u₁ (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-u₂ (PParabolic.FunctionSpaces.Evolution.initialTime hbt)=0
    rw [hinit]
    simp
  have hinitial : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u₁-u₂) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) c = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D), hc] with x hz hcx
    change ((u₁-u₂) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) x ≤ c x
    rw [hinitdiff, hz, hcx]
    exact hk
  intro t
  have hEt := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hinitial, sub_zero] at hEt
  have hI : (∫ τ, (d₁ τ-d₂ τ) (w τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  have hEzero := le_antisymm (hEt.trans_le hI)
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg ((u₁-u₂) t) c)
  have horder := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hEzero
  filter_upwards [horder, Lp.coeFn_sub (u₁ t) (u₂ t), hc] with x hx hsub hcx
  change ((u₁-u₂) t) x ≤ c x at hx
  change ((u₁-u₂) t) x = u₁ t x-u₂ t x at hsub
  rw [hsub, hcx] at hx
  linarith

private theorem penalty_spatial_overlap_le_eps {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (q : PParabolic.Space n) (ε : ℝ) (hε : 0 < ε) :
    let U := PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      u t (x+q) ≤ u t x +
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength q + ε := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let U : Set (PParabolic.Space n) := D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)
  let Lψ := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ
  let LF := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
  let k := (Lψ+LF)*PParabolic.spatialLength q+ε
  let δ := ε/(2*(LF+1))
  have hLψ := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope_nonneg_and_bound ψ hψ hcψ
  have hLψ0 : 0 ≤ Lψ := by simpa only [Lψ] using hLψ.1
  have hLF0 : 0 ≤ LF := by
    obtain ⟨_, _, _, _, _, hderivC, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties (n := n) hn p a r R ha hr hrR
    obtain ⟨C, hC0, hCderiv⟩ := hderivC
    have hset : BddAbove
        ((fun s => |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s|) '' Icc r R) := by
      refine ⟨C,?_⟩
      rintro y ⟨s,hs,rfl⟩
      exact hCderiv s hs
    change 0 ≤ sSup
      ((fun s => |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s|) '' Icc r R)
    have hmem : |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) r| ∈
        (fun s => |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s|) '' Icc r R :=
      ⟨r, ⟨le_rfl, hrR.le⟩, rfl⟩
    exact (abs_nonneg _).trans (le_csSup hset hmem)
  have hq0 : 0 ≤ PParabolic.spatialLength q := Real.sqrt_nonneg _
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hk : 0 ≤ k := by
    dsimp [k]
    positivity
  have hLFδ : LF*δ < ε/2 := by
    have hden : 0 < 2*(LF+1) := by positivity
    have hfrac : LF/(2*(LF+1)) < 1/2 := by
      rw [div_lt_iff₀ hden]
      nlinarith
    dsimp [δ]
    calc
      LF*(ε/(2*(LF+1))) = (LF/(2*(LF+1)))*ε := by ring
      _ < (1/2)*ε := mul_lt_mul_of_pos_right hfrac hε
      _ = ε/2 := by ring
  have hcollarLt : LF*(PParabolic.spatialLength q+δ) < k := by
    dsimp [k]
    nlinarith [mul_nonneg hLψ0 hq0]
  have hUopen : IsOpen U := by
    dsimp [U,D]
    exact (PParabolic.Analysis.isOpen_euclideanBall R).inter
      ((PParabolic.Analysis.isOpen_euclideanBall R).preimage (continuous_id.add continuous_const))
  have hUD : U ⊆ D := by intro x hx; exact hx.1
  have hbD : Bornology.IsBounded D := by dsimp [D]; exact PParabolic.Analysis.isBounded_euclideanBall R
  have hbU : Bornology.IsBounded U := hbD.subset hUD
  obtain ⟨χ,hχsmooth,hcχ,hsχ,hχone⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_overlap_core_cutoff R δ q hδ
  have hχcore : ∀ x, PParabolic.spatialLength x ≤ R-δ → PParabolic.spatialLength (x+q) ≤ R-δ → χ x=1 :=
    hχone
  let Dq := PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 ⁻¹' D
  have hsetDq : Dq = PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-q) 1 '' D := by
    ext x
    constructor
    · intro hx
      change PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x ∈ D at hx
      refine ⟨PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x, hx, ?_⟩
      simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul]
      abel
    · rintro ⟨y,hy,hxy⟩
      change PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x ∈ D
      have hxy' : -q+y=x := by
        simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul] using hxy
      have hx : q+x=y := by
        calc
          q+x = q+(-q+y) := congrArg (fun w => q+w) hxy'.symm
          _ = y := by abel
      change q+(1:ℝ)•x ∈ D
      rw [one_smul]
      rw [hx]
      simpa using hy
  have hbDq : Bornology.IsBounded Dq :=
    hsetDq ▸ PParabolic.Regularity.Internal.LocalEnergy.Scaling.bounded_affine_image (-q) 1 hbD
  have hcontq : Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1) := by
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph] using
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph q zero_lt_one).continuous
  have hoD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  have hoDq : IsOpen Dq := hoD.preimage hcontq
  have hUq : U ⊆ Dq := by
    intro x hx
    change q+(1:ℝ)•x ∈ D
    simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul, add_comm] using hx.2
  have huOrig := hu
  obtain ⟨v,hvsol,hvEq⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_spatial_translate hn p D hoD hbD q hbDq hp b T hbt N ψ u hu
  obtain ⟨hinitu,zu,du,hWu⟩ := hu
  obtain ⟨hinitv,zv,dv,hWv⟩ := hvsol
  let ψq : PParabolic.Space n × ℝ → ℝ := fun z =>
    ψ (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 z.1,z.2)
  have hψq : Continuous ψq := by
    dsimp [ψq]
    exact hψ.continuous.comp ((hcontq.comp continuous_fst).prodMk continuous_snd)
  have hψqbounds : ∀ z, 0 ≤ ψq z ∧ ψq z ≤ a := by
    intro z
    exact hψbounds (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 z.1,z.2)
  have hgb : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T ((N:ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ hψ.continuous hψbounds
  have hgbq : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction Dq b T ((N:ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψq) := by
    simpa only [ψq] using
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := Dq) (b := b) (T := T)
        N a ha ψq hψq hψqbounds)
  have hzeroInit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧
      (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    have hx' : (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0 := by simpa using hx
    rw [hx']
    exact ⟨le_rfl, ha⟩
  have hzeroSource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 0 :=
    Eventually.of_forall fun y =>
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a ha ψ hψbounds y.1 y.2 0).1
  have htopSource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 a ≤ 0 := by
    filter_upwards with y
    unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
    rw [max_eq_left ha, max_eq_right (by linarith [(hψbounds (y.1,y.2.val)).2])]
    simp only [mul_zero, le_rfl]
  have hinterval := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant
    (hp := hp) (hbt := hbt) (hg := hgb) (u0 := (0 : PParabolic.FunctionSpaces.ValueLp D))
    (u := u) huOrig hzeroInit hzeroSource htopSource
  have hcap := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_le_boundary_cap_ae hn p a r R b T ha hr hrR hbt hp ψ
    hsψ hψbounds N u huOrig
  have hlowShift : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure Dq,
      0 ≤ u t (x+q) := by
    intro t
    have hlow : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x :=
      (hinterval t).mono fun x hx => hx.1
    have hpull := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff q zero_lt_one D
      (fun x => 0 ≤ u t x)).mpr hlow
    simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul, add_comm] using hpull
  have hcapShift : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure Dq,
      u t (x+q) ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R (x+q) := by
    intro t
    have hpull := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff q zero_lt_one D
      (fun x => u t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x)).mpr (hcap t)
    simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul, add_comm] using hpull
  have hcapcollar : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      (PParabolic.spatialLength x > R-δ ∨ PParabolic.spatialLength (x+q) > R-δ) →
        |u t (x+q)-u t x| ≤ LF*(PParabolic.spatialLength q+δ) := by
    intro t
    have hxD : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∈ D := by
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with x hx
      exact hx.1
    have hxqD : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x+q ∈ D := by
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with x hx
      exact hx.2
    have hlowU : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ u t x :=
      ae_mono (Measure.restrict_mono hUD le_rfl)
        ((hinterval t).mono fun x hx => hx.1)
    have hcapU : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
        u t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x :=
      ae_mono (Measure.restrict_mono hUD le_rfl) (hcap t)
    have hlowqU : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ u t (x+q) :=
      ae_mono (Measure.restrict_mono hUq le_rfl) (hlowShift t)
    have hcapqU : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
        u t (x+q) ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R (x+q) :=
      ae_mono (Measure.restrict_mono hUq le_rfl) (hcapShift t)
    filter_upwards [hxD, hxqD,
      hlowU,hcapU,hlowqU,hcapqU] with x hx hxq hlow hcap hlowq hcapq
    have hlenx : PParabolic.spatialLength x ≤ R := le_of_lt (by change PParabolic.spatialLength x < R at hx; exact hx)
    have hlenq : PParabolic.spatialLength (x+q) ≤ R := le_of_lt (by change PParabolic.spatialLength (x+q) < R at hxq; exact hxq)
    intro houtcore
    have hcoll : R-PParabolic.spatialLength x ≤ δ ∨ R-PParabolic.spatialLength (x+q) ≤ δ := by
      rcases houtcore with hnear | hnear
      · left; linarith
      · right; linarith
    exact PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap_collar_difference_bound hn p a r R ha hr hrR x q δ hδ.le
      hlenx hlenq hcoll (fun y => u t y) (fun y => u t y)
      ⟨hlow,hcap⟩ ⟨hlowq,hcapq⟩
  let path₁ : PParabolic.FunctionSpaces.Evolution.HPath U b T := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUq v
  let path₂ : PParabolic.FunctionSpaces.Evolution.HPath U b T := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u
  have hres₁ := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_witness_spatial_restriction
    (hoU := hUopen) (hbU := hbU) hp hUq N ψq hWv
  have hres₂ := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_witness_spatial_restriction
    (hoU := hUopen) (hbU := hbU) hp hUD N ψ hWu
  let z₁ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hUopen := fun t =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoDq hUopen hUq
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv t))
  let z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hUopen := fun t =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hUopen hUD
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t))
  let d₁ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hUopen hbU := fun t =>
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUq (dv t)
  let d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hUopen hbU := fun t =>
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (du t)
  have hfull₁ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hUopen hbU hp path₁ z₁ d₁ := by
    exact hres₁.1
  have hfull₂ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hUopen hbU hp path₂ z₂ d₂ := by
    exact hres₂.1
  have hforce₁ := hres₁.2
  have hforce₂ := hres₂.2
  let ξ : PParabolic.Space n × ℝ → ℝ := ψq
  let η : PParabolic.Space n × ℝ → ℝ := ψ
  have hobs : ∀ x t, ξ (x,t) ≤ η (x,t)+k := by
    intro x t
    have hψdiff := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope_obstacle_bound ψ hψ hcψ x (x+q) t
    have hsp : PParabolic.spatialLength ((x+q)-x) = PParabolic.spatialLength q := by
      congr 1
      abel
    have hqform : PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x=x+q := by
      simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul, add_comm]
    have hdiff : ψ (x+q,t)-ψ (x,t) ≤ Lψ*PParabolic.spatialLength q := by
      dsimp [Lψ]
      simpa only [hsp] using le_of_abs_le hψdiff
    dsimp [ξ,η,ψq]
    rw [hqform]
    dsimp [k]
    nlinarith [mul_nonneg hLF0 hq0]
  have hreactD₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψq x t (v.interior t x)) 2 (PParabolic.FunctionSpaces.spatialMeasure Dq) :=
    (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hgbq) v zv hWv.1)
  have hreactD₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hgb) u zu hWu.1)
  have hreact₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψq x t (path₁.interior t x)) 2 (PParabolic.FunctionSpaces.spatialMeasure U) := by
    filter_upwards [hreactD₁] with t ht
    have hrestr := ht.mono_measure (Measure.restrict_mono hUq le_rfl)
    have hpath : (path₁.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        (v.interior t : PParabolic.Space n → ℝ) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUq (v.interior t)
    have heq : (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψq x t (path₁.interior t x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψq x t (v.interior t x) :=
      hpath.mono fun x hx => by simp only [hx]
    exact (memLp_congr_ae heq).2 hrestr
  have hreact₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (path₂.interior t x)) 2 (PParabolic.FunctionSpaces.spatialMeasure U) := by
    filter_upwards [hreactD₂] with t ht
    have hrestr := ht.mono_measure (Measure.restrict_mono hUD le_rfl)
    have hpath : (path₂.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        (u.interior t : PParabolic.Space n → ℝ) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u.interior t)
    have heq : (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (path₂.interior t x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) :=
      hpath.mono fun x hx => by simp only [hx]
    exact (memLp_congr_ae heq).2 hrestr
  have hlow₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      0 ≤ path₂.interior t x := by
    filter_upwards with t
    have hlowD : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x :=
      (hinterval (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).mono fun x hx => hx.1
    have hlowU : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x :=
      ae_mono (Measure.restrict_mono hUD le_rfl) hlowD
    filter_upwards [hlowU,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u.interior t)] with x hlow hx
    change 0 ≤ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD (u.interior t)) x
    rw [hx]
    exact hlow
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure U) :=
    isFiniteMeasure_restrict.mpr hbU.measure_lt_top.ne
  have hcMem : MemLp (fun _ : PParabolic.Space n => k) 2 (PParabolic.FunctionSpaces.spatialMeasure U) := memLp_const k
  have hcMemQ : MemLp (fun _ : PParabolic.Space n => k) p.q (PParabolic.FunctionSpaces.spatialMeasure U) := memLp_const k
  let c : PParabolic.FunctionSpaces.ValueLp U := hcMem.toLp (fun _ => k)
  have hc : (c : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun _ => k := hcMem.coeFn_toLp
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p U := WithLp.toLp p.q
    (hcMemQ.toLp (fun _ => k), 0)
  have hpair : PParabolic.FunctionSpaces.Internal.IsSobolevPair p U pair := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const U k))
      hcMemQ.coeFn_toLp.symm)
    intro i
    filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure U)] with x hx
    simpa [pair] using (congrArg (fun z : PParabolic.HilbertVec n => z i) hx).symm
  let C : PParabolic.Sobolev p hUopen := ⟨pair,hpair⟩
  have hCvalue : (C.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun _ => k := by
    simpa [C,pair] using hcMemQ.coeFn_toLp
  have hCgrad : (C.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] 0 := by
    simpa [C,pair] using Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure U)
  let Z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hUopen := fun t => z₁ t-z₂ t-C
  have hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (hfull₁.1.sub hfull₂.1).sub (memLp_const C)
  have hZvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => (Z t).val.fst x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        fun x => ((path₁.interior t-path₂.interior t-c) x) := by
    filter_upwards [hfull₁.2.2.1,hfull₂.2.2.1] with t hval₁ hval₂
    filter_upwards [Lp.coeFn_sub (z₁ t).val.fst (z₂ t).val.fst,
      Lp.coeFn_sub ((z₁ t).val.fst-(z₂ t).val.fst) C.val.fst,
      Lp.coeFn_sub (path₁.interior t) (path₂.interior t),
      Lp.coeFn_sub (path₁.interior t-path₂.interior t) c,
      hval₁,hval₂,hCvalue,hc] with x hsub hsubC hpathSub hpathSubC hz₁ hz₂ hC hc
    change (((z₁ t).val.fst-(z₂ t).val.fst)-C.val.fst) x = _
    rw [hsubC]
    simp only [Pi.sub_apply]
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hpathSubC]
    simp only [Pi.sub_apply]
    rw [hpathSub]
    simp only [Pi.sub_apply]
    rw [hz₁,hz₂,hC]
    rw [hc]
  have hZgradient : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Z t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        fun x => (z₁ t).val.snd x-(z₂ t).val.snd x := by
    filter_upwards with t
    filter_upwards [Lp.coeFn_sub (z₁ t).val.snd (z₂ t).val.snd,
      Lp.coeFn_sub ((z₁ t).val.snd-(z₂ t).val.snd) C.val.snd,hCgrad] with x hsub hsubC hC
    change (((z₁ t).val.snd-(z₂ t).val.snd)-C.val.snd) x = _
    rw [hsubC]
    simp only [Pi.sub_apply]
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hC]
    simp
  have hinit₁ : path₁ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    change PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUq (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0
    calc
      _ = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUq 0 :=
        congrArg (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUq) hinitv
      _ = 0 := map_zero _
  have hinit₂ : path₂ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    change PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0
    calc
      _ = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD 0 :=
        congrArg (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD) hinitu
      _ = 0 := map_zero _
  have hinit : path₁ (PParabolic.FunctionSpaces.Evolution.initialTime hbt)=path₂ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := by rw [hinit₁,hinit₂]
  have hone : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      0 < (Z t).val.fst x → χ x = 1 := by
    filter_upwards [hZvalue] with t hZt
    have hcapU := ae_mono (Measure.restrict_mono hUD le_rfl) (hcap (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    have hlowU := ae_mono (Measure.restrict_mono hUD le_rfl)
      ((hinterval (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).mono fun x hx => hx.1)
    have hcapqU := ae_mono (Measure.restrict_mono hUq le_rfl)
      (hcapShift (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    have hlowqU := ae_mono (Measure.restrict_mono hUq le_rfl)
      (hlowShift (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    have hvEqU := ae_mono (Measure.restrict_mono hUq le_rfl) (hvEq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    filter_upwards [hc,hZt,
      Lp.coeFn_sub (path₁.interior t) (path₂.interior t),
      Lp.coeFn_sub (path₁.interior t-path₂.interior t) c,
      hcapU, hlowU, hcapqU, hlowqU,
      hvEqU,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u.interior t),
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUq (v.interior t),
      hcapcollar (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hcx hZx hpathSub hpathSubC
        hcapx hlowx hcapq hlowq hvx hresx hresq hcoll
    intro hpos
    by_contra hχx
    have hnotcore :
        PParabolic.spatialLength x > R-δ ∨ PParabolic.spatialLength (x+q) > R-δ := by
      by_cases h₁ : PParabolic.spatialLength x ≤ R-δ
      · by_cases h₂ : PParabolic.spatialLength (x+q) ≤ R-δ
        · exact (hχx (hχcore x h₁ h₂)).elim
        · exact Or.inr (lt_of_not_ge h₂)
      · exact Or.inl (lt_of_not_ge h₁)
    have hZpath := hZx
    have hpathq : path₁.interior t x = u.interior t (x+q) := by
      change (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUq (v.interior t)) x = _
      rw [hresq]
      simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul,
        add_comm] using hvx
    have hpath : path₂.interior t x = u.interior t x := by
      change (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD (u.interior t)) x = _
      exact hresx
    have hbound : |u.interior t (x+q)-u.interior t x| ≤ LF*(PParabolic.spatialLength q+δ) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hcoll hnotcore
    have hposval : k < u.interior t (x+q)-u.interior t x := by
      have hZpath' : (Z t).val.fst x =
          path₁.interior t x-path₂.interior t x-c x := by
        calc
          _ = (path₁.interior t-path₂.interior t-c) x := hZpath
          _ = path₁.interior t x-path₂.interior t x-c x := by
            rw [hpathSubC]
            simp only [Pi.sub_apply]
            rw [hpathSub]
            simp only [Pi.sub_apply]
      rw [hZpath',hpathq,hpath,hcx] at hpos
      linarith
    have : u.interior t (x+q)-u.interior t x ≤ LF*(PParabolic.spatialLength q+δ) := le_of_abs_le hbound
    linarith
  have hobs' : ∀ x t, ξ (x,t) ≤ η (x,t)+k := by
    simpa only [ξ,η] using hobs
  have hcompare := localized_clipped_penalty_compare hn p (ho := hUopen) (hb := hbU) hp hbt N ξ η k hk
    path₁ path₂ z₁ z₂ Z d₁ d₂ c hfull₁ hfull₂ hforce₁ hforce₂ hreact₁ hreact₂ hinit hc
    hZ hZvalue hZgradient hobs' hlow₂ χ (hχsmooth.of_le (by norm_num)) hcχ hsχ hone
  dsimp only
  intro t
  filter_upwards [hcompare t,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUq (v t),
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u t),
    ae_mono (Measure.restrict_mono hUq le_rfl) (hvEq t)] with x hcmp hvres hures hv
  have hpath₁ : path₁ t x = u t (x+q) := by
    change (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUq (v t)) x = _
    rw [hvres]
    calc
      v t x = u t (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x) := hv
      _ = u t (x+q) := by simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul, add_comm]
  have hpath₂ : path₂ t x = u t x := by
    change (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD (u t)) x = _
    exact hures
  have hcmp' : u t (x+q) ≤ u t x + k := by
    calc
      u t (x+q) = path₁ t x := hpath₁.symm
      _ ≤ path₂ t x + k := hcmp
      _ = u t x + k := by rw [hpath₂]
  simp only [k,Lψ,LF] at hcmp'
  linarith

private theorem penalty_spatial_overlap_le {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (q : PParabolic.Space n) :
    let U := PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      u t (x+q) ≤ u t x +
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength q := by
  classical
  dsimp only
  intro t
  let base := (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
    PParabolic.spatialLength q
  have hseq : ∀ m : ℕ, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
      (PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)),
      u t (x+q) ≤ u t x + base + (1 / ((m : ℝ)+1)) := by
    intro m
    have hm : 0 < (1 / ((m : ℝ)+1)) := by positivity
    have h := penalty_spatial_overlap_le_eps hn p a r R b T ha hr hrR hbt hp
      ψ hψ hcψ hsψ hψbounds N u hu q (1 / ((m : ℝ)+1)) hm
    simpa [base] using h t
  filter_upwards [ae_all_iff.2 hseq] with x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm' : 1 / ε < (m : ℝ) := hm
  have hsmall : 1 / ((m : ℝ)+1) < ε := by
    have hden : 1 / ε < (m : ℝ)+1 := by linarith
    have hrec := one_div_lt_one_div_of_lt (by positivity : 0 < 1 / ε) hden
    simpa [one_div] using hrec
  exact (hx m).trans (by linarith)

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_spatial_overlap_abs_le {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (q : PParabolic.Space n) :
    let U := PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      |u t (x+q)-u t x| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength q := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let U : Set (PParabolic.Space n) := D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)
  let V : Set (PParabolic.Space n) := D ∩ ((fun x : PParabolic.Space n => x-q) ⁻¹' D)
  let C := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
  have hupper := Wiener.Evolution.Penalty.penalty_spatial_overlap_le hn p a r R b T ha hr hrR hbt hp
    ψ hψ hcψ hsψ hψbounds N u hu q
  have hlower' := Wiener.Evolution.Penalty.penalty_spatial_overlap_le hn p a r R b T ha hr hrR hbt hp
    ψ hψ hcψ hsψ hψbounds N u hu (-q)
  have hlen : PParabolic.spatialLength (-q) = PParabolic.spatialLength q := by
    rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_neg _
  have hlower : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, u t x ≤ u t (x+q) + C*PParabolic.spatialLength q := by
    have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 ⁻¹' V = U := by
      ext x
      simp [U,V,D,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,one_smul,
        sub_eq_add_neg,add_assoc,add_comm,and_comm]
    have hV : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure V,
          u t (y-q) ≤ u t y + C*PParabolic.spatialLength (-q) := by
      simpa [V,D,C, sub_eq_add_neg] using hlower'
    intro t
    have hpull := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff q zero_lt_one V
      (fun y => u t (y-q) ≤ u t y + C*PParabolic.spatialLength (-q))).mpr (hV t)
    simpa [hpre, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul, hlen,
      sub_eq_add_neg, add_assoc, add_comm] using hpull
  dsimp only
  intro t
  have hupper' : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      u t (x+q) ≤ u t x + C*PParabolic.spatialLength q := by
    simpa [U,D,C] using hupper t
  filter_upwards [hupper', hlower t] with x h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Wiener.Evolution.Penalty
end
