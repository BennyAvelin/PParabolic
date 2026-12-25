/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Spatial localization and cutoff estimates for the bounded-majorant argument. -/

module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.BochnerIdeal
public import PParabolic.Equation.Weak.Testing.NonnegativeDensity
public import PParabolic.Equation.Weak.Trace.Profile
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
public import PParabolic.Equation.Evolution.MonotonicityPairings
public import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import Mathlib.Tactic
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.OrderConsumer
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
public import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open Wiener.Replacement.Order
open scoped Topology ENNReal ContDiff
namespace Wiener.Evolution.Penalty

/-- The penalty vanishes against the positive difference from a majorant. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_penalty_pairing_zero (N : ℕ) (ψ u v : ℝ) (hψv : ψ ≤ v) :
    ((N : ℝ) * max (ψ - max u 0) 0) * max (u - v) 0 = 0 := by
  by_cases huv : u ≤ v
  · rw [max_eq_right (sub_nonpos.mpr huv), mul_zero]
  · have hsrc : ψ - max u 0 ≤ 0 :=
      sub_nonpos.mpr (hψv.trans ((lt_of_not_ge huv).le.trans (le_max_left _ _)))
    rw [max_eq_right hsrc, mul_zero, zero_mul]

/-- The source flux has the required sign after the time average is removed. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_flux_pairing_nonneg {n : ℕ} (p : PParabolic.Exponent)
    (u v : ℝ) (G H : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ (PParabolic.Equation.pFlux p G - PParabolic.Equation.pFlux p H)
      (if 0 < u - v then G - H else 0) := by
  split_ifs
  · exact PParabolic.Equation.Internal.pFlux_monotone p G H
  · rw [inner_zero_right]

section Spatial
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The positive difference is a genuine zero-trace Sobolev test even though
its nonnegative background is only a full Sobolev class. No temporal path for
that background is used. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (a : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (v : PParabolic.Sobolev p ho)
    (hv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v.val.fst x) :
    let w := PParabolic.Existence.Internal.Replacement.Order.lowerTest v (-a)
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap w =
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap a - v) ∧
    (((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := a) hp x) - v.val.fst x) 0) ∧
    ((w.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => if 0 < (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := a) hp x) - v.val.fst x then
        a.gradientLp x - v.val.snd x else 0) ∧
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x) ∧
    ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)‖ ≤ ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := a) hp)‖ ∧
    ∃ (φ : ℕ → PParabolic.Space n → ℝ) (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j))
      (hcφ : ∀ j, HasCompactSupport (φ j))
      (hsφ : ∀ j, tsupport (φ j) ⊆ D),
      (∀ j x, 0 ≤ φ j x) ∧
      Tendsto (fun j => PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (φ j) (hφ j) (hcφ j) (hsφ j)) atTop (𝓝 w) := by
  let A := PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap a
  let w := PParabolic.Existence.Internal.Replacement.Order.lowerTest v (-a)
  have hclass : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap w =
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (A - v) := by
    change PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (PParabolic.Existence.Internal.Replacement.Order.lowerTest v (-a)) = _
    rw [PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev, neg_neg, PParabolic.Existence.Internal.Replacement.Order.positivePartClass_eq_of_nonneg v hv]
  have ha : (a.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := a) hp) : PParabolic.Space n → ℝ) := (a.toValueLp_ae hp).symm
  have hscalar : (w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := a) hp x) - v.val.fst x) 0 := by
    have heq := congrArg (fun z : PParabolic.Sobolev p ho => z.val.fst) hclass
    change w.scalarLp = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (A-v)).val.fst at heq
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (A-v),
      Lp.coeFn_sub A.val.fst v.val.fst, ha] with x hx hs hax
    rw [heq, hx]
    change max ((A.val.fst-v.val.fst) x) 0 = _
    rw [hs]
    change max (a.scalarLp x-v.val.fst x) 0 = _
    rw [hax]
  have hval : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := a) hp x) - v.val.fst x) 0 :=
    (w.toValueLp_ae hp).trans hscalar
  have hgrad : (w.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => if 0 < (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := a) hp x) - v.val.fst x then
        a.gradientLp x - v.val.snd x else 0 := by
    have heq := congrArg (fun z : PParabolic.Sobolev p ho => z.val.snd) hclass
    change w.gradientLp = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (A-v)).val.snd at heq
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (A-v),
      Lp.coeFn_sub A.val.fst v.val.fst, Lp.coeFn_sub A.val.snd v.val.snd, ha]
      with x hx hs hg hax
    rw [heq, hx]
    change (if 0 < (A.val.fst-v.val.fst) x then
      (A.val.snd-v.val.snd) x else 0) = _
    rw [hs, hg]
    change (if 0 < a.scalarLp x-v.val.fst x then
      a.gradientLp x-v.val.snd x else 0) = _
    rw [hax]
  have hw0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x := by
    filter_upwards [hscalar] with x hx
    rw [hx]
    exact le_max_right _ _
  have hnorm : ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)‖ ≤ ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := a) hp)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hval, hv] with x hx hvx
    rw [Real.norm_eq_abs, hx, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le ((sub_le_self _ hvx).trans (le_abs_self _)) (abs_nonneg _)
  exact ⟨hclass, hval, hgrad, hw0, hnorm,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_nonneg_supportedSmooth_tendsto w hw0⟩

/-- Every continuous residual inequality on nonnegative supported smooth
spatial tests extends to the actual positive-difference test. -/
private theorem weakMajorant_positivePart_test_nonpos
    (a : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (v : PParabolic.Sobolev p ho)
    {L : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb → ℝ} (hL : Continuous L)
    (h : ∀ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D),
      (∀ x, 0 ≤ φ x) → L (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth φ hφ hc hs) ≤ 0) :
    L (PParabolic.Existence.Internal.Replacement.Order.lowerTest v (-a)) ≤ 0 := by
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.nonpos_on_dirichlet_of_nonpos_on_nonneg_supportedSmooth
    hL h
  change ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
    0 ≤ (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (PParabolic.Existence.Internal.Replacement.Order.lowerTest v (-a))).val.fst x
  rw [PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev]
  exact (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae _).mono fun x hx => by
    rw [hx]
    exact le_max_right _ _

/-- The spatial positive-part tests form an original-exponent Bochner family;
their H norms are controlled solely by the original continuous energy path. -/
private theorem weakMajorant_positivePart_profile {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hua : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (a t)) hp) = u.interior t)
    (hv0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (v t).val.fst x) :
    MemLp (fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (v t) (-a t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Existence.Internal.Replacement.Order.lowerTest (v t) (-a t))) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (u.interior t x-(v t).val.fst x) 0) ∧
      ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Existence.Internal.Replacement.Order.lowerTest (v t) (-a t))) hp)‖ ≤ ‖u.interior t‖ := by
  refine ⟨PParabolic.Existence.Internal.Replacement.Order.memLp_lowerTest hv ha.neg, ?_⟩
  filter_upwards [hua, hv0] with t hat hvt
  have htest := PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test hp (a t) (v t) hvt
  dsimp only at htest
  exact ⟨by simpa only [hat] using htest.2.1,
    by simpa only [hat] using htest.2.2.2.2.1⟩

/-- No H-valued continuity of the majorant is needed on the shrinking bottom
strip: domination by the given zero-initial H path supplies the norm bound. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_bottom_strip_control {b T : ℝ} (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (hu0 : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (a : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hua : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (a t)) hp) = u.interior t)
    (hv0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (v t).val.fst x) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val < b + δ →
        ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Existence.Internal.Replacement.Order.lowerTest (v t) (-a t))) hp)‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp
    (u.continuous.continuousAt (x := PParabolic.FunctionSpaces.Evolution.initialTime hbt)) ε hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hua, hv0] with t hat hvt ht
  have hd : dist (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) < δ := by
    change dist t.val b < δ
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr t.property.1)]
    linarith only [ht]
  have hn := hc hd
  rw [hu0, dist_zero_right] at hn
  have hnorm := (PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test hp (a t) (v t) hvt).2.2.2.2.1
  rw [hat] at hnorm
  exact hnorm.trans_lt hn

/-- The time integral of the literal full-Sobolev flux pairing is genuine.
Both joint representatives are produced from the original Bochner profiles. -/
private theorem weakMajorant_single_flux_pairing_integrable {b T : ℝ}
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
      ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨U, G, hU, hG, hs, hm⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p ho b T z hz.aestronglyMeasurable
  let zw := fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t)
  have hzw : MemLp zw p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' hw
  obtain ⟨W, H, hW, hH, hws, hwm⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p ho b T zw hzw.aestronglyMeasurable
  have hGp := (hm p.q p.q_lt_top.ne hz).2.2 rfl |>.2.1
  have hHp := (hwm p.q p.q_lt_top.ne hzw).2.2 rfl |>.2.1
  have hi := PParabolic.Equation.Internal.integrable_pFlux_inner p hGp hHp
  apply hi.integral_prod_right.congr
  filter_upwards [hs, hws] with t ht hwt
  apply integral_congr_ae
  filter_upwards [ht.2.1, hwt.2.1] with x hx hwx
  rw [← hx, ← hwx]
  rfl

/-- Literal difference fluxes remain integrable on the entire source time
interval, without a time derivative or an H path for the full background. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_flux_pairing_integrable {b T : ℝ}
    (a v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((a t).val.snd x)-PParabolic.Equation.pFlux p ((v t).val.snd x))
      ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hai := Wiener.Evolution.Penalty.weakMajorant_single_flux_pairing_integrable a w ha hw
  have hvi := Wiener.Evolution.Penalty.weakMajorant_single_flux_pairing_integrable v w hv hw
  apply (hai.sub hvi).congr
  filter_upwards with t
  change (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((a t).val.snd x)) ((w t).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) -
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v t).val.snd x)) ((w t).gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
  rw [← integral_sub (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (a t).val.snd)
    (Lp.memLp (w t).gradientLp)) (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (v t).val.snd)
      (Lp.memLp (w t).gradientLp))]
  exact integral_congr_ae (Eventually.of_forall fun _ => (inner_sub_left _ _ _).symm)

/-- The reaction load is a genuine spatial Holder pairing and a genuine time
integral, using the supplied evolution equation and its original dual data. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_load_pairing_integrable {b T M : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u zu du)
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    let w := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (v t) (-zu t)
    Integrable (fun t => ∫ x, g x t (u.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      Integrable (fun x => g x t (u.interior t x)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x))
        (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let w := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (v t) (-zu t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Existence.Internal.Replacement.Order.memLp_lowerTest hv hu.1.neg
  have hd := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hu.2.1 hw
  have hf := Wiener.Evolution.Penalty.weakMajorant_single_flux_pairing_integrable
    (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t)) w
    (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' hu.1) hw
  refine ⟨(hd.add hf).congr ?_, ?_⟩
  · filter_upwards [hu.2.2.2.2] with t ht
    exact ht (w t)
  · filter_upwards [(PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hg) u zu hu.1)] with t ht
    exact ht.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))

end Spatial
end Wiener.Evolution.Penalty
