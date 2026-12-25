/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Torsion
public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Obstacle.Penalty.SpatialTranslationRepresentatives
public import PParabolic.Obstacle.Penalty.RadialBoundaryCapOverlap
public import PParabolic.Obstacle.Penalty.RadialBoundaryCapSpatialComparison
import PParabolic.Equation.Evolution.PositivePartEnergyComparison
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
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology NNReal
namespace Wiener.Evolution.Penalty
open Wiener.Replacement.Order

private theorem continuous_obstacle_spatial_difference_bound {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (K : NNReal)
    (hK : ∀ t : ℝ, LipschitzWith K (fun x : PParabolic.Space n => ψ (x,t)))
    (x q : PParabolic.Space n) (t : ℝ) :
    |ψ (x+q,t)-ψ (x,t)| ≤ (K : ℝ) * PParabolic.spatialLength q := by
  have h := (hK t).dist_le_mul (x+q) x
  have hdist : dist (x+q) x ≤ PParabolic.spatialLength q := by
    rw [dist_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
    have hx : x + q - x = q := by abel
    rw [hx]
    have hcomp (i : Fin n) : ‖q i‖ ≤ ‖PParabolic.HilbertVec.ofVec q‖ := by
      have hsum : (q i) ^ 2 ≤ ∑ j : Fin n, (q j) ^ 2 := by
        exact Finset.single_le_sum (fun j _ => sq_nonneg (q j)) (Finset.mem_univ i)
      have hnorm : ‖PParabolic.HilbertVec.ofVec q‖ ^ 2 = ∑ j : Fin n, (q j) ^ 2 := by
        simpa [PParabolic.HilbertVec.ofVec] using PParabolic.HilbertVec.norm_sq_eq_sum_sq (PParabolic.HilbertVec.ofVec q)
      have hsq : ‖q i‖ ^ 2 ≤ ‖PParabolic.HilbertVec.ofVec q‖ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, hnorm]
        exact hsum
      nlinarith [norm_nonneg (q i), norm_nonneg (PParabolic.HilbertVec.ofVec q), hsq]
    have hcomp' (i : Fin n) : ‖q i‖₊ ≤ ‖PParabolic.HilbertVec.ofVec q‖₊ :=
      NNReal.coe_le_coe.mpr (hcomp i)
    rw [Pi.norm_def]
    exact_mod_cast (Finset.sup_le fun i (_hi : i ∈ Finset.univ) => hcomp' i)
  rw [Real.dist_eq] at h
  calc
    |ψ (x+q,t)-ψ (x,t)| ≤ (K : ℝ) * dist (x+q) x := by simpa only [Real.dist_eq] using h
    _ ≤ (K : ℝ) * PParabolic.spatialLength q := by
      exact mul_le_mul_of_nonneg_left hdist K.property

/-- The original continuous obstacle gives the sign needed by the shifted
positive-part test, with the unmodified obstacle and its stated spatial
Lipschitz constant. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_shifted_source_pairing_nonpos {n : ℕ}
    (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ) (Kψ : NNReal)
    (hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x : PParabolic.Space n => ψ (x,t)))
    (x q : PParabolic.Space n) (t : ℝ) (v u k : ℝ)
    (hk : 0 ≤ k) (hu : 0 ≤ u)
    (hscale : ((Kψ : ℝ) * PParabolic.spatialLength q) ≤ k) :
    ((N : ℝ) * max (ψ (x+q,t) - max v 0) 0 -
      (N : ℝ) * max (ψ (x,t) - max u 0) 0) * max (v-u-k) 0 ≤ 0 := by
  have hψdiff := Wiener.Evolution.Penalty.continuous_obstacle_spatial_difference_bound ψ Kψ hKψ x q t
  have hobs : ψ (x+q,t) ≤ ψ (x,t)+k := by
    have h := le_of_abs_le hψdiff
    have hlen : 0 ≤ PParabolic.spatialLength q := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    nlinarith
  exact PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_shifted_source_pairing_nonpos N (ψ (x+q,t)) (ψ (x,t))
    v u k hk hu hobs

/-- Original obstacle data produce the actual penalty solution, its singular
torsion barrier, and the source-sign estimate for the shifted positive-part
test. The obstacle is only continuous in space-time and spatially Lipschitz. -/
private theorem continuous_penalization_original_shifted_source_application
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 < a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hLψ : ∃ Kψ : NNReal, ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)))
    (N : ℕ) (hN : 1 ≤ N) (T : ℝ) (hbt : b < T) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      ∃ K_N : NNReal,
        LipschitzOnWith K_N (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier (n := n) p R a N)
          (closure (PParabolic.euclideanBall R)) ∧
        ∀ q : PParabolic.Space n, ∀ k : ℝ,
          0 ≤ k → (((Classical.choose hLψ : NNReal) : ℝ) + (K_N : ℝ)) *
            PParabolic.spatialLength q ≤ k →
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
            (PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)),
            ((N : ℝ) * max (ψ (x+q,t.val) - max (u t (x+q)) 0) 0 -
              (N : ℝ) * max (ψ (x,t.val) - max (u t x) 0) 0) *
                max (u t (x+q)-u t x-k) 0 ≤ 0 := by
  obtain ⟨hp,u,hu,_,_,hKN,hboundary,hbound,_⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_penalty_solution_with_singular_torsion n hn p hpc hp2 R hR b c hbc
      a ha ψ hψ hcψ hsψ hψbounds hLψ N hN T hbt
  obtain ⟨K_N,hKNlip⟩ := hKN
  refine ⟨hp,u,hu,K_N,hKNlip,?_⟩
  intro q k hk hscale t
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let U : Set (PParabolic.Space n) := D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)
  have hUD : U ⊆ D := fun _ hx => hx.1
  have hboundU : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ u t x :=
    ae_mono (Measure.restrict_mono hUD le_rfl) ((hbound t).mono fun _ hx => hx.1)
  have hlen : 0 ≤ PParabolic.spatialLength q := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  have hKscale : ((Classical.choose hLψ : NNReal) : ℝ) * PParabolic.spatialLength q ≤ k := by
    have hkn : 0 ≤ (K_N : ℝ) := K_N.property
    nlinarith [hscale, mul_nonneg hkn hlen]
  filter_upwards [hboundU] with x hx
  exact PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_shifted_source_pairing_nonpos N ψ
    (Classical.choose hLψ) (Classical.choose_spec hLψ) x q t.val
    (u t (x+q)) (u t x) k hk hx hKscale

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
      (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.comp_aestronglyMeasurable
        hZ.aestronglyMeasurable)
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

private theorem continuous_penalty_spatial_overlap_le_eps {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (Kψ : NNReal)
    (hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)))
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (q : PParabolic.Space n) (LN : ℝ)
    (hLFle : PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R ≤ LN)
    (ε : ℝ) (hε : 0 < ε) :
    let U := PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      u t (x+q) ≤ u t x +
        ((Kψ : ℝ) + LN) *
          PParabolic.spatialLength q + ε := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let U : Set (PParabolic.Space n) := D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)
  let Lψ : ℝ := Kψ
  let LF := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
  let k := (Lψ+LN)*PParabolic.spatialLength q+ε
  let δ := ε/(2*(LF+1))
  have hLψ0 : 0 ≤ Lψ := by
    dsimp only [Lψ]
    exact_mod_cast Kψ.property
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
    exact add_nonneg
      (mul_nonneg (add_nonneg hLψ0 (le_trans hLF0 hLFle)) hq0) (le_of_lt hε)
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
    have hLFq : LF * PParabolic.spatialLength q ≤ LN * PParabolic.spatialLength q :=
      mul_le_mul_of_nonneg_right hLFle hq0
    nlinarith [hLFq, hLFδ, hLψ0, hq0, hε]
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
    exact hψ.comp ((hcontq.comp continuous_fst).prodMk continuous_snd)
  have hψqbounds : ∀ z, 0 ≤ ψq z ∧ ψq z ≤ a := by
    intro z
    exact hψbounds (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 z.1,z.2)
  have hgb : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T ((N:ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ hψ hψbounds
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
    have hψdiff := continuous_obstacle_spatial_difference_bound ψ Kψ hKψ x q t
    have hqform : PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x=x+q := by
      simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace, one_smul, add_comm]
    have hdiff : ψ (x+q,t)-ψ (x,t) ≤ Lψ*PParabolic.spatialLength q := by
      dsimp [Lψ]
      exact le_of_abs_le hψdiff
    dsimp [ξ,η,ψq]
    rw [hqform]
    dsimp [k]
    nlinarith [hdiff, mul_nonneg hLF0 hq0, hLFle, hε]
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
  simp only [k,Lψ] at hcmp'
  linarith

private theorem continuous_penalty_spatial_overlap_le {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (Kψ : NNReal)
    (hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)))
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (q : PParabolic.Space n) (LN : ℝ)
    (hLFle : PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R ≤ LN) :
    let U := PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      u t (x+q) ≤ u t x +
        ((Kψ : ℝ) + LN) *
          PParabolic.spatialLength q := by
  classical
  dsimp only
  intro t
  let base := ((Kψ : ℝ) + LN) *
    PParabolic.spatialLength q
  have hseq : ∀ m : ℕ, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
      (PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)),
      u t (x+q) ≤ u t x + base + (1 / ((m : ℝ)+1)) := by
    intro m
    have hm : 0 < (1 / ((m : ℝ)+1)) := by positivity
    have h := continuous_penalty_spatial_overlap_le_eps hn p a r R b T ha hr hrR hbt hp
      ψ hψ Kψ hKψ hsψ hψbounds N u hu q LN hLFle (1 / ((m : ℝ)+1)) hm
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

private theorem continuous_penalty_spatial_overlap_abs_le {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (Kψ : NNReal)
    (hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)))
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (q : PParabolic.Space n) (LN : ℝ)
    (hLFle : PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R ≤ LN) :
    let U := PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      |u t (x+q)-u t x| ≤
        ((Kψ : ℝ) + LN) *
          PParabolic.spatialLength q := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let U : Set (PParabolic.Space n) := D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)
  let V : Set (PParabolic.Space n) := D ∩ ((fun x : PParabolic.Space n => x-q) ⁻¹' D)
  let C := (Kψ : ℝ) + LN
  have hupper := continuous_penalty_spatial_overlap_le hn p a r R b T ha hr hrR hbt hp
    ψ hψ Kψ hKψ hsψ hψbounds N u hu q LN hLFle
  have hlower' := continuous_penalty_spatial_overlap_le hn p a r R b T ha hr hrR hbt hp
    ψ hψ Kψ hKψ hsψ hψbounds N u hu (-q) LN hLFle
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


private theorem spatialLength_continuous {n : ℕ} :
    Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
  convert (PParabolic.HilbertVec.ofVecL n).continuous.norm using 1
  funext x
  exact PParabolic.Analysis.spatialLength_eq_norm x

private theorem continuous_representative_of_ae_translations {n : ℕ}
    (g : PParabolic.Space n → ℝ) (hg : Integrable g volume)
    (L : ℝ) (hL : 0 ≤ L) (B : PParabolic.Space n → ℝ) (hB : Continuous B)
    (hgb : ∀ x, 0 ≤ g x ∧ g x ≤ B x)
    (hshift : ∀ q : PParabolic.Space n, ∀ᵐ x ∂volume,
      |g (x+q)-g x| ≤ L * PParabolic.spatialLength q) :
    ∃ f : PParabolic.Space n → ℝ, Continuous f ∧ f =ᵐ[volume] g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ B x) ∧
      ∀ x y, |f x-f y| ≤ L * PParabolic.spatialLength (x-y) := by
  let S : Set (PParabolic.Space n) := {x | Tendsto
    (fun r : ℝ => ⨍ y in closedBall x r, g y) (𝓝[>] 0) (𝓝 (g x))}
  have hS : ∀ᵐ x ∂volume, x ∈ S := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hg.locallyIntegrable 0]
      with x hx
    exact hx (fun _ => x) (fun r : ℝ => r) tendsto_id
      (Eventually.of_forall fun _ => by simp only [zero_mul, mem_closedBall, dist_self, le_refl])
  have hd : DenseRange (fun x : S => (x : PParabolic.Space n)) := by
    have hden : Dense S := Measure.dense_of_ae hS
    change Dense (range (fun x : S => (x : PParabolic.Space n)))
    have he : range (fun x : S => (x : PParabolic.Space n)) = S := by
      ext x
      exact ⟨fun ⟨y,hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
    rw [he]
    exact hden
  have hone (x y : S) : g y ≤ g x + L * PParabolic.spatialLength (y.val-x.val) := by
    have havg : ∀ᶠ r : ℝ in 𝓝[>] 0,
        (⨍ z in closedBall y.val r, g z) ≤
          (⨍ z in closedBall x.val r, g z) + L * PParabolic.spatialLength (y.val-x.val) := by
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      have h := PParabolic.Obstacle.Internal.Evolution.Penalty.average_translate_le_of_ae g hg x.val (y.val-x.val) r
        (L * PParabolic.spatialLength (y.val-x.val)) hr
        (s := univ) (subset_univ _) (by simpa only [Measure.restrict_univ] using hshift (y.val-x.val))
      simpa only [add_sub_cancel] using h
    exact le_of_tendsto_of_tendsto y.property (x.property.add_const _) havg
  have hpair (x y : S) : |g x-g y| ≤ L * PParabolic.spatialLength (x.val-y.val) := by
    have hs : PParabolic.spatialLength (y.val-x.val) = PParabolic.spatialLength (x.val-y.val) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
      change ‖PParabolic.HilbertVec.ofVecL n (y.val-x.val)‖ =
        ‖PParabolic.HilbertVec.ofVecL n (x.val-y.val)‖
      rw [map_sub,map_sub]
      exact norm_sub_rev _ _
    have hxy := hone x y
    have hyx := hone y x
    rw [hs] at hxy
    exact abs_le.mpr ⟨by linarith only [hxy], by linarith only [hyx]⟩
  let K : ℝ≥0 := ⟨L * ‖PParabolic.HilbertVec.ofVecL n‖,
    mul_nonneg hL (norm_nonneg _)⟩
  have hlip : LipschitzWith K (fun x : S => g x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hnorm : PParabolic.spatialLength (x.val-y.val) ≤
        ‖PParabolic.HilbertVec.ofVecL n‖ * dist x y := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact (PParabolic.HilbertVec.ofVecL n).le_opNorm (x.val-y.val)
    change |g x-g y| ≤ (L * ‖PParabolic.HilbertVec.ofVecL n‖) * dist x y
    exact (hpair x y).trans (by nlinarith only [mul_le_mul_of_nonneg_left hnorm hL])
  have hi : IsUniformInducing (fun x : S => (x : PParabolic.Space n)) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  let f := (hi.isDenseInducing hd).extend (fun x : S => g x)
  have hf : Continuous f :=
    (uniformContinuous_uniformly_extend hi hd hlip.uniformContinuous).continuous
  have heq (x : S) : f x.val = g x :=
    uniformly_extend_of_ind hi hd hlip.uniformContinuous x
  refine ⟨f,hf,hS.mono (fun x hx => heq ⟨x,hx⟩),?_,?_⟩
  · intro x
    exact hd.induction_on x ((isClosed_le continuous_const hf).inter (isClosed_le hf hB))
      (fun y => by rw [heq]; exact hgb y)
  · intro x y
    exact hd.induction_on₂
      (isClosed_le ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs
        (continuous_const.mul (spatialLength_continuous.comp (continuous_fst.sub continuous_snd))))
      (fun x y => by rw [heq,heq]; exact hpair x y) x y

private theorem spatialLength_triangle {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength y ≤ PParabolic.spatialLength x + PParabolic.spatialLength (x-y) := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm,
    PParabolic.Analysis.spatialLength_eq_norm]
  have hh := norm_sub_le (PParabolic.HilbertVec.ofVecL n x)
    (PParabolic.HilbertVec.ofVecL n (x-y))
  rw [← map_sub] at hh
  simpa only [sub_sub_cancel, PParabolic.HilbertVec.ofVecL_apply] using hh

private theorem global_ae_translations_of_cap {n : ℕ}
    (g : PParabolic.Space n → ℝ) (R L LF : ℝ) (hLF : 0 ≤ LF) (hFL : LF ≤ L)
    (hgb : ∀ x, 0 ≤ g x ∧ g x ≤ LF * max (R-PParabolic.spatialLength x) 0)
    (hshift : ∀ q : PParabolic.Space n, ∀ᵐ x ∂volume.restrict
      (PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)),
      |g (x+q)-g x| ≤ L * PParabolic.spatialLength q) :
    ∀ q : PParabolic.Space n, ∀ᵐ x ∂volume,
      |g (x+q)-g x| ≤ L * PParabolic.spatialLength q := by
  have hz (x : PParabolic.Space n) (hx : R ≤ PParabolic.spatialLength x) : g x = 0 := by
    have hb := (hgb x).2
    rw [max_eq_right (sub_nonpos.mpr hx), mul_zero] at hb
    exact le_antisymm hb (hgb x).1
  have hcross (x y : PParabolic.Space n) (hy : R ≤ PParabolic.spatialLength y) :
      |g x-g y| ≤ L * PParabolic.spatialLength (x-y) := by
    rw [hz y hy, sub_zero, abs_of_nonneg (hgb x).1]
    have hm : max (R-PParabolic.spatialLength x) 0 ≤ PParabolic.spatialLength (x-y) := by
      apply max_le
      · linarith only [spatialLength_triangle x y, hy]
      · exact Real.sqrt_nonneg _
    exact (hgb x).2.trans ((mul_le_mul_of_nonneg_left hm hLF).trans
      (mul_le_mul_of_nonneg_right hFL (Real.sqrt_nonneg _)))
  intro q
  have hU : MeasurableSet (PParabolic.euclideanBall R ∩
      ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)) :=
    ((PParabolic.Analysis.isOpen_euclideanBall R).inter
      ((PParabolic.Analysis.isOpen_euclideanBall R).preimage (continuous_id.add continuous_const))).measurableSet
  filter_upwards [(ae_restrict_iff' hU).mp (hshift q)] with x hx
  by_cases hxd : x ∈ PParabolic.euclideanBall R
  · by_cases hxqd : x+q ∈ PParabolic.euclideanBall R
    · exact hx ⟨hxd,hxqd⟩
    · have h := hcross x (x+q) (le_of_not_gt hxqd)
      have hl : PParabolic.spatialLength (x-(x+q)) = PParabolic.spatialLength q := by
        rw [show x-(x+q) = -q by abel, PParabolic.Analysis.spatialLength_eq_norm,
          PParabolic.Analysis.spatialLength_eq_norm]
        change ‖PParabolic.HilbertVec.ofVecL n (-q)‖ = ‖PParabolic.HilbertVec.ofVecL n q‖
        rw [map_neg,norm_neg]
      simpa only [abs_sub_comm,hl] using h
  · have h := hcross (x+q) x (le_of_not_gt hxd)
    simpa only [add_sub_cancel_left] using h

private theorem representative_of_overlap_ae {n : ℕ}
    (v : PParabolic.Space n → ℝ) (R a L LF : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hLF : 0 ≤ LF) (hFL : LF ≤ L)
    (hv : IntegrableOn v (PParabolic.euclideanBall R) volume)
    (hb : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ v x ∧ v x ≤ a ∧ v x ≤ LF * (R-PParabolic.spatialLength x))
    (hshift : ∀ q : PParabolic.Space n, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
      (PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)),
      |v (x+q)-v x| ≤ L * PParabolic.spatialLength q) :
    ∃ f : PParabolic.Space n → ℝ, Continuous f ∧
      (f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] v) ∧
      (∀ x, R ≤ PParabolic.spatialLength x → f x = 0) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ a) ∧
      ∀ x y, |f x-f y| ≤ L * PParabolic.spatialLength (x-y) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let H : PParabolic.Space n → ℝ := fun x => min a (LF * max (R-PParabolic.spatialLength x) 0)
  let h : PParabolic.Space n → ℝ := D.indicator v
  let g : PParabolic.Space n → ℝ := fun x => max 0 (min (h x) (H x))
  have ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  have hH : Continuous H :=
    continuous_const.min (continuous_const.mul
      ((continuous_const.sub spatialLength_continuous).max continuous_const))
  have hH0 (x) : 0 ≤ H x := le_min ha (mul_nonneg hLF (le_max_right _ _))
  have hgb (x) : 0 ≤ g x ∧ g x ≤ H x :=
    ⟨le_max_left _ _, max_le (hH0 x) (min_le_right _ _)⟩
  have hgh : g =ᵐ[volume] h := by
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hb] with x hx
    by_cases hxD : x ∈ D
    · have hxb := hx hxD
      have hxR : PParabolic.spatialLength x < R := hxD
      have hHH : v x ≤ H x := by
        dsimp only [H]
        rw [max_eq_left (by linarith only [hxR])]
        exact le_min hxb.2.1 hxb.2.2
      simp only [g,h,indicator_of_mem hxD,min_eq_left hHH,max_eq_right hxb.1]
    · simp only [g,h,indicator_of_notMem hxD,min_eq_left (hH0 x),max_self]
  have hg : Integrable g volume :=
    ((integrable_indicator_iff ho.measurableSet).mpr hv).congr hgh.symm
  have hgv : g =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v := by
    filter_upwards [ae_restrict_of_ae hgh, ae_restrict_mem ho.measurableSet] with x hx hxD
    rw [hx]
    exact indicator_of_mem hxD v
  have hgs (q : PParabolic.Space n) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
      (D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)),
      |g (x+q)-g x| ≤ L * PParabolic.spatialLength q := by
    have hq := (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) q).quasiMeasurePreserving.ae_eq hgh
    have hU : MeasurableSet (D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)) :=
      (ho.inter (ho.preimage (continuous_id.add continuous_const))).measurableSet
    filter_upwards [ae_restrict_of_ae hgh, ae_restrict_of_ae hq, hshift q,
      ae_restrict_mem hU] with x hx hxq hxshift hxU
    change g (x+q) = h (x+q) at hxq
    rw [hxq,hx]
    change |D.indicator v (x+q)-D.indicator v x| ≤ _
    rw [indicator_of_mem (show x+q ∈ D from hxU.2) v, indicator_of_mem hxU.1 v]
    exact hxshift
  have hgcap (x) : 0 ≤ g x ∧ g x ≤ LF * max (R-PParabolic.spatialLength x) 0 :=
    ⟨(hgb x).1, (hgb x).2.trans (min_le_right _ _)⟩
  have hgshift := global_ae_translations_of_cap g R L LF hLF hFL hgcap hgs
  obtain ⟨f,hf,hfg,hfb,hflip⟩ :=
    continuous_representative_of_ae_translations g hg L hL H hH hgb hgshift
  have hfgr : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] g := ae_restrict_of_ae hfg
  refine ⟨f,hf,hfgr.trans hgv,?_,?_,hflip⟩
  · intro x hx
    have hHx : H x = 0 := by
      dsimp only [H]
      rw [max_eq_right (sub_nonpos.mpr hx),mul_zero,min_eq_right ha]
    exact le_antisymm ((hfb x).2.trans_eq hHx) (hfb x).1
  · intro x
    exact ⟨(hfb x).1,(hfb x).2.trans (min_le_left _ _)⟩

private theorem smoothObstacleCapSlope_nonneg {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) :
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R := by
  obtain ⟨_, _, _, _, _, hderivC, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  obtain ⟨C,_,hC⟩ := hderivC
  have hb : BddAbove ((fun s => |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s|) '' Icc r R) := by
    refine ⟨C,?_⟩
    rintro y ⟨s,hs,rfl⟩
    exact hC s hs
  change 0 ≤ sSup ((fun s => |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s|) '' Icc r R)
  exact (abs_nonneg _).trans (le_csSup hb ⟨r,⟨le_rfl,hrR.le⟩,rfl⟩)

/-- Spatial translation comparison and the global zero extension, on every slice.
The intersection comparison domain is B_R ∩ {x | x+q ∈ B_R}; no smaller ball is used. -/
private theorem continuous_penalty_spatial_translations {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (Kψ : NNReal)
    (hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)))
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (LN : ℝ) (hLFle : PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R ≤ LN)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    0 ≤ (Kψ : ℝ) ∧
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R ∧
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∃ f : PParabolic.Space n → ℝ,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), f x = u t x) ∧
      (∀ x, R ≤ PParabolic.spatialLength x → f x = 0) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ a) ∧
      (∀ x q : PParabolic.Space n, x ∈ PParabolic.euclideanBall R → x + q ∈ PParabolic.euclideanBall R →
        |f (x + q) - f x| ≤
          ((Kψ : ℝ) + LN) *
            PParabolic.spatialLength q) ∧
      (∀ x y : PParabolic.Space n, |f x - f y| ≤
        ((Kψ : ℝ) + LN) *
          PParabolic.spatialLength (x - y)) := by
  have _hN : 1 ≤ N := hN
  have hLψ : 0 ≤ (Kψ : ℝ) := Kψ.property
  have hLF : 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R :=
    smoothObstacleCapSlope_nonneg hn p a r R ha hr hrR
  refine ⟨hLψ,hLF,?_⟩
  intro t
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let L := (Kψ : ℝ) + LN
  let LF := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  have hgb : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T ((N:ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ hψ hψbounds
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    rw [hx]
    exact ⟨le_rfl,ha⟩
  have hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 0 := by
    filter_upwards with y
    unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
    exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  have hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 a ≤ 0 := by
    filter_upwards with y
    unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
    rw [max_eq_left ha, max_eq_right (by linarith only [(hψbounds (y.1,y.2.val)).2])]
    simp only [mul_zero,le_rfl]
  have hinterval := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant
    (hp := hp) (hbt := hbt) (hg := hgb) hu hi hg0 hga
  have hcap := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_le_boundary_cap_ae hn p a r R b T ha hr hrR hbt hp
    ψ hsψ hψbounds N u hu
  have hb : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ u t x ∧ u t x ≤ a ∧ u t x ≤ LF * (R-PParabolic.spatialLength x) := by
    filter_upwards [hinterval t,hcap t,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet]
      with x hx hc hxD
    exact ⟨hx.1,hx.2,hc.trans (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap_linear_shell_bound hn p a r R ha hr hrR x hxD.le)⟩
  have hshift (q : PParabolic.Space n) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
      (D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)),
      |u t (x+q)-u t x| ≤ L * PParabolic.spatialLength q :=
    continuous_penalty_spatial_overlap_abs_le hn p a r R b T ha hr hrR hbt hp
      ψ hψ Kψ hKψ hsψ hψbounds N u hu q LN hLFle t
  obtain ⟨f,_hf,hfv,hfz,hfb,hflip⟩ := representative_of_overlap_ae
    (fun x => u t x) R a L LF ha
    (add_nonneg hLψ (le_trans hLF hLFle)) hLF
    (by dsimp [L,LF]; linarith only [hLψ,hLFle])
    ((Lp.memLp (u t)).integrable (by norm_num)) hb hshift
  refine ⟨f,hfv,hfz,hfb,?_,hflip⟩
  intro x q _hx _hxq
  simpa only [add_sub_cancel_left] using hflip (x+q) x



/- Compact support strictly inside the source ball has a smaller spatial
support radius. The time support remains inside the enlarged finite horizon. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_inner_support_radius {n : ℕ}
    (R b c : ℝ) (hR : 0 < R) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b (c+1) := by
  classical
  by_cases hne : (tsupport ψ).Nonempty
  · let g : PParabolic.Space n × ℝ → ℝ := fun z => -PParabolic.spatialLength z.1
    have hg : Continuous g := continuous_neg.comp
      (Wiener.Evolution.Penalty.spatialLength_continuous.comp continuous_fst)
    obtain ⟨z,hz,hmin⟩ := hcψ.exists_isMinOn hne hg.continuousOn
    have hmax (y : PParabolic.Space n × ℝ) (hy : y ∈ tsupport ψ) :
        PParabolic.spatialLength y.1 ≤ PParabolic.spatialLength z.1 := by
      have h := hmin hy
      change g z ≤ g y at h
      dsimp only [g] at h
      linarith
    have hzsrc : z ∈ PParabolic.euclideanBall R ×ˢ Ioo b c := hsψ hz
    have hzR : PParabolic.spatialLength z.1 < R := hzsrc.1
    have hlen0 : 0 ≤ PParabolic.spatialLength z.1 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    let r : ℝ := (PParabolic.spatialLength z.1+R)/2
    refine ⟨r,?_,?_,?_⟩
    · dsimp [r]
      linarith
    · dsimp [r]
      linarith
    · intro y hy
      have hysrc : y ∈ PParabolic.euclideanBall R ×ˢ Ioo b c := hsψ hy
      refine ⟨?_,?_⟩
      · change PParabolic.spatialLength y.1 < r
        dsimp [r]
        linarith [hmax y hy, hysrc.1]
      · exact ⟨hysrc.2.1, by linarith [hysrc.2.2]⟩
  · refine ⟨R/2,by linarith,by linarith,?_⟩
    intro y hy
    exact (hne ⟨y,hy⟩).elim

/-- Complete original-data application of the continuous-obstacle spatial
translation argument. The selected finite horizon contains both the requested
horizon and the compact obstacle support. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_penalization_original_spatial_application
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 < a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (Kψ : NNReal) (hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)))
    (N : ℕ) (hN : 1 ≤ N) (T : ℝ) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b (max T c + 1),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (by
          have hcT : c < max T c + 1 := by linarith [le_max_right T c]
          exact lt_trans hbc hcT)
        0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      ∃ K_N : NNReal,
        LipschitzOnWith K_N (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier (n := n) p R a N)
          (closure (PParabolic.euclideanBall R)) ∧
        (∀ q : PParabolic.Space n, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (max T c + 1),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
            (PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)),
            |u t (x+q)-u t x| ≤ ((Kψ : ℝ)+(K_N : ℝ))*PParabolic.spatialLength q) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (max T c + 1), ∃ f : PParabolic.Space n → ℝ,
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), f x = u t x) ∧
          (∀ x, R ≤ PParabolic.spatialLength x → f x = 0) ∧
          (∀ x y : PParabolic.Space n, |f x-f y| ≤
            ((Kψ : ℝ)+(K_N : ℝ))*PParabolic.spatialLength (x-y))) := by
  classical
  let T' : ℝ := max T c + 1
  have hTT' : T ≤ T' := by
    dsimp [T']
    linarith [le_max_left T c]
  have hcT' : c < T' := by
    dsimp [T']
    linarith [le_max_right T c]
  have hbt' : b < T' := lt_trans hbc hcT'
  have hc1T' : c+1 ≤ T' := by
    dsimp [T']
    linarith [le_max_right T c]
  obtain ⟨r,hr,hrR,hsψr⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_inner_support_radius R b c hR ψ hcψ hsψ
  have hsψT : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T' := by
    intro z hz
    have hzs := hsψr hz
    exact ⟨hzs.1, ⟨hzs.2.1, lt_of_lt_of_le hzs.2.2 hc1T'⟩⟩
  have hLψ : ∃ K : NNReal, ∀ t : ℝ, LipschitzWith K (fun x => ψ (x,t)) :=
    ⟨Kψ,hKψ⟩
  obtain ⟨hp,u,hu,_,_,hKT,_,_,_⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_penalty_solution_with_singular_torsion n hn p hpc hp2 R hR b c hbc
      a ha ψ hψ hcψ hsψ hψbounds hLψ N hN T' hbt'
  obtain ⟨K_T,hKTlip⟩ := hKT
  let LF : ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
  have hLF0 : 0 ≤ LF := by
    dsimp [LF]
    exact Wiener.Evolution.Penalty.smoothObstacleCapSlope_nonneg hn p a r R (le_of_lt ha) hr hrR
  let LFnn : NNReal := ⟨LF,hLF0⟩
  let K_N : NNReal := max K_T LFnn
  have hKTle : K_T ≤ K_N := by
    dsimp [K_N]
    exact le_max_left _ _
  have hKNlip : LipschitzOnWith K_N (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier (n := n) p R a N)
      (closure (PParabolic.euclideanBall R)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hd := hKTlip.dist_le_mul x hx y hy
    exact hd.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hKTle) (by positivity))
  have hLFle : LF ≤ (K_N : ℝ) := by
    dsimp [K_N, LF, LFnn]
    exact_mod_cast (le_max_right K_T LFnn)
  obtain ⟨hKψ0,hLF0,hslices⟩ :=
    Wiener.Evolution.Penalty.continuous_penalty_spatial_translations hn p a r R b T' (le_of_lt ha) hr hrR hbt'
      hp ψ hψ Kψ hKψ hsψT hψbounds (K_N : ℝ) hLFle N hN u hu
  refine ⟨hp,u,hu,K_N,hKNlip,?_,?_⟩
  · intro q t
    have hshift := Wiener.Evolution.Penalty.continuous_penalty_spatial_overlap_abs_le hn p a r R b T'
      (le_of_lt ha) hr hrR hbt' hp ψ hψ Kψ hKψ hsψT hψbounds N u hu q
      (K_N : ℝ) hLFle t
    filter_upwards [hshift] with x hx
    exact hx
  · intro t
    obtain ⟨f,hf,hfz,_hfBounds,hfLip⟩ := hslices t
    refine ⟨f,hf,hfz,?_⟩
    intro x y
    exact hfLip.2 x y

end Wiener.Evolution.Penalty
end
