/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ExteriorWave
public import PParabolic.Analysis.HausdorffSphere.SurfaceMeasure
public import PParabolic.Obstacle.Penalty.SourceStep
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import PParabolic.FunctionSpaces.Sobolev.HausdorffSphere.ReflectionSurface
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.GraphEstimate
import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Evolution
open scoped ENNReal Topology NNReal
namespace Wiener.Evolution.Penalty

/-- The source annular profile, extended by its same formula at both endpoints. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular (n : ℕ) (p : PParabolic.Exponent) (a r R s : ℝ) : ℝ :=
  if p.val = (n : ℝ) then a * (Real.log (R / s) / Real.log (R / r))
  else a * ((s ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1))) /
    (r ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1))))

/-- Only its restriction to the closed ball is asserted to be a cap. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapProfile (n : ℕ) (p : PParabolic.Exponent) (a r R s : ℝ) : ℝ :=
  if s ≤ r then a else PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R s

@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap {n : ℕ} (p : PParabolic.Exponent) (a r R : ℝ) (x : PParabolic.Space n) : ℝ :=
  PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapProfile n p a r R (PParabolic.spatialLength x)

/-- Values on the interface do not affect this weak gradient. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient {n : ℕ} (p : PParabolic.Exponent) (a r R : ℝ)
    (x : PParabolic.Space n) : PParabolic.HilbertVec n :=
  if PParabolic.spatialLength x ≤ r then 0 else
    (deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) (PParabolic.spatialLength x) / PParabolic.spatialLength x) •
      PParabolic.HilbertVec.ofVec x

/-- Normalized Euclidean Hausdorff surface measure, in the source coordinate carrier. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure (n : ℕ) (r : ℝ) : Measure (PParabolic.Space n) :=
  Measure.map (PParabolic.HilbertVec.toVec : PParabolic.HilbertVec n → PParabolic.Space n)
    ((PParabolic.Analysis.Internal.LocalEnergy.Singular.normalizedEuclideanHausdorff n (n - 1)).restrict
      (Metric.sphere (0 : PParabolic.HilbertVec n) r))

/-- Scalar outward p-flux. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux (p : PParabolic.Exponent) (d : ℝ) : ℝ := |d| ^ (p.val - 2) * d

private theorem cap_power_exponent_ne_zero (n : ℕ) (p : PParabolic.Exponent)
    (hpn : p.val ≠ (n : ℝ)) : (p.val - n) / (p.val - 1) ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hpn) (sub_pos.mpr p.one_lt).ne'

private theorem cap_power_denominator_ne_zero (n : ℕ) (p : PParabolic.Exponent)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hpn : p.val ≠ (n : ℝ)) :
    r ^ ((p.val - n) / (p.val - 1)) -
      R ^ ((p.val - n) / (p.val - 1)) ≠ 0 := by
  intro h
  have he := (Real.rpow_left_inj hr.le (hr.trans hrR).le
    (cap_power_exponent_ne_zero n p hpn)).mp (sub_eq_zero.mp h)
  exact hrR.ne he

private theorem cap_log_denominator_pos (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    0 < Real.log (R / r) :=
  Real.log_pos ((one_lt_div hr).mpr hrR)

private theorem boundaryCapAnnular_endpoints (n : ℕ) (p : PParabolic.Exponent)
    (a r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R r = a ∧ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R R = 0 := by
  by_cases hpn : p.val = (n : ℝ)
  · simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular, hpn, if_true]
    rw [div_self (cap_log_denominator_pos r R hr hrR).ne', mul_one,
      div_self (hr.trans hrR).ne', Real.log_one, zero_div, mul_zero]
    exact ⟨rfl, rfl⟩
  · simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular, hpn, if_false]
    rw [div_self (cap_power_denominator_ne_zero n p r R hr hrR hpn), mul_one,
      sub_self, zero_div, mul_zero]
    exact ⟨rfl, rfl⟩

private theorem boundaryCapAnnular_hasDerivAt (n : ℕ) (p : PParabolic.Exponent)
    (a r R s : ℝ) (hR : 0 < R) (hs : 0 < s) :
    HasDerivAt (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R)
      ((if p.val = (n : ℝ) then -a / Real.log (R / r)
        else a * ((p.val - n) / (p.val - 1)) /
          (r ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1)))) *
        s ^ ((1 - (n : ℝ)) / (p.val - 1))) s := by
  have hp1 : p.val - 1 ≠ 0 := (sub_pos.mpr p.one_lt).ne'
  by_cases hpn : p.val = (n : ℝ)
  · have he : (1 - (n : ℝ)) / (p.val - 1) = -1 := by
      rw [← hpn]
      field_simp
      ring
    have hlog : HasDerivAt (fun t : ℝ => Real.log (R / t)) (-1 / s) s := by
      have hd : HasDerivAt (fun t : ℝ => Real.log R - Real.log t) (-1 / s) s := by
        simpa only [zero_sub, neg_div, one_div] using!
          (hasDerivAt_const s (Real.log R)).sub (Real.hasDerivAt_log hs.ne')
      apply hd.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hs] with t ht
      exact Real.log_div hR.ne' ht.ne'
    rw [show PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R =
        (fun t => a * (Real.log (R / t) / Real.log (R / r))) from
      funext fun _ => if_pos hpn, if_pos hpn, he, Real.rpow_neg_one]
    convert! (hlog.div_const (Real.log (R / r))).const_mul a using 1
    ring
  · have he : (p.val - n) / (p.val - 1) - 1 =
        (1 - (n : ℝ)) / (p.val - 1) := by
      field_simp
      ring
    have hd := ((hasDerivAt_id s).rpow_const
      (p := (p.val - n) / (p.val - 1)) (Or.inl hs.ne')).sub_const
        (R ^ ((p.val - n) / (p.val - 1)))
    simp only [one_mul, id_eq, he] at hd
    rw [show PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R =
        (fun t => a * ((t ^ ((p.val - n) / (p.val - 1)) -
          R ^ ((p.val - n) / (p.val - 1))) /
            (r ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1))))) from
      funext fun _ => if_neg hpn, if_neg hpn]
    convert! (hd.div_const
      (r ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1)))).const_mul a using 1
    ring

private theorem boundaryCapAnnular_contDiffOn (n : ℕ) (p : PParabolic.Exponent)
    (a r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ContDiffOn ℝ 1 (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) (Icc r R) := by
  by_cases hpn : p.val = (n : ℝ)
  · rw [show PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R =
        (fun t => a * (Real.log (R / t) / Real.log (R / r))) from
      funext fun _ => if_pos hpn]
    intro s hs
    have hs0 : 0 < s := hr.trans_le hs.1
    exact (contDiffWithinAt_const.mul
      (((contDiffWithinAt_const.div contDiffWithinAt_id hs0.ne').log
        (div_pos (hr.trans hrR) hs0).ne').div_const _))
  · rw [show PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R =
        (fun t => a * ((t ^ ((p.val - n) / (p.val - 1)) -
          R ^ ((p.val - n) / (p.val - 1))) /
            (r ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1))))) from
      funext fun _ => if_neg hpn]
    intro s hs
    have hs0 : 0 < s := hr.trans_le hs.1
    exact contDiffWithinAt_const.mul
      (((Real.contDiffAt_rpow_const_of_ne hs0.ne').contDiffWithinAt.sub
        contDiffWithinAt_const).div_const _)

private theorem radialFlux_mul_rpow (p : PParabolic.Exponent) (c s q : ℝ) (hs : 0 < s) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (c * s ^ q) = PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p c * s ^ (q * (p.val - 1)) := by
  rw [PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs q),
    Real.mul_rpow (abs_nonneg c) (Real.rpow_nonneg hs.le q),
    ← Real.rpow_mul hs.le]
  calc
    |c| ^ (p.val - 2) * s ^ (q * (p.val - 2)) * (c * s ^ q) =
        (|c| ^ (p.val - 2) * c) *
          (s ^ (q * (p.val - 2)) * s ^ q) := by ring
    _ = PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p c * s ^ (q * (p.val - 1)) := by
      rw [← Real.rpow_add hs]
      congr 2
      ring

private theorem boundaryCapAnnular_weighted_flux (n : ℕ) (p : PParabolic.Exponent)
    (a r R s : ℝ) (hR : 0 < R) (hs : 0 < s) :
    s ^ (n - 1) * PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s) =
      PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (if p.val = (n : ℝ) then -a / Real.log (R / r)
        else a * ((p.val - n) / (p.val - 1)) /
          (r ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1)))) *
        s ^ ((n - 1 : ℕ) + (1 - (n : ℝ))) := by
  rw [(boundaryCapAnnular_hasDerivAt n p a r R s hR hs).deriv,
    radialFlux_mul_rpow p _ _ _ hs]
  have he : (1 - (n : ℝ)) / (p.val - 1) * (p.val - 1) = 1 - (n : ℝ) :=
    div_mul_cancel₀ _ (sub_pos.mpr p.one_lt).ne'
  rw [he, ← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hs]

private theorem boundaryCapAnnular_harmonic (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (a r R : ℝ) (hR : 0 < R) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t => t ^ (n - 1) *
      PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) t)) 0 s := by
  have he : ((n - 1 : ℕ) : ℝ) + (1 - (n : ℝ)) = 0 := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  apply (hasDerivAt_const s
    (PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (if p.val = (n : ℝ) then -a / Real.log (R / r)
      else a * ((p.val - n) / (p.val - 1)) /
        (r ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1)))))).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with t ht
  rw [boundaryCapAnnular_weighted_flux n p a r R t hR ht, he, Real.rpow_zero,
    mul_one]

private theorem cap_annular_coefficient_neg (n : ℕ) (p : PParabolic.Exponent)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    (if p.val = (n : ℝ) then -1 / Real.log (R / r)
      else ((p.val - n) / (p.val - 1)) /
        (r ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1)))) < 0 := by
  split_ifs with hpn
  · exact div_neg_of_neg_of_pos (by norm_num) (cap_log_denominator_pos r R hr hrR)
  · rcases lt_or_gt_of_ne (cap_power_exponent_ne_zero n p hpn) with hγ | hγ
    · exact div_neg_of_neg_of_pos hγ
        (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hr hrR hγ))
    · exact div_neg_of_pos_of_neg hγ
        (sub_neg.mpr (Real.rpow_lt_rpow hr.le hrR hγ))

private theorem boundaryCapAnnular_deriv_sign (n : ℕ) (p : PParabolic.Exponent)
    (a r R s : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) (hs : 0 < s) :
    deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s ≤ 0 ∧
      (0 < a → deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s < 0) := by
  rw [(boundaryCapAnnular_hasDerivAt n p a r R s (hr.trans hrR) hs).deriv]
  have he : (if p.val = (n : ℝ) then -a / Real.log (R / r)
        else a * ((p.val - n) / (p.val - 1)) /
          (r ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1)))) =
      a * (if p.val = (n : ℝ) then -1 / Real.log (R / r)
        else ((p.val - n) / (p.val - 1)) /
          (r ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1)))) := by
    split_ifs <;> ring
  rw [he]
  have hk := cap_annular_coefficient_neg n p r R hr hrR
  have hpow := Real.rpow_pos_of_pos hs ((1 - (n : ℝ)) / (p.val - 1))
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha hk.le) hpow.le,
    fun ha0 => mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha0 hk) hpow⟩

private theorem boundaryCapAnnular_bounds (n : ℕ) (p : PParabolic.Exponent)
    (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) :
    ∀ s ∈ Icc r R, 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R s ∧
      PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R s ≤ a := by
  have hc := boundaryCapAnnular_contDiffOn n p a r R hr hrR
  have hanti : AntitoneOn (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) (Icc r R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc r R) hc.continuousOn
    · intro s hs
      exact (boundaryCapAnnular_hasDerivAt n p a r R s (hr.trans hrR)
        (hr.trans_le (interior_subset hs).1)).differentiableAt.differentiableWithinAt
    · intro s hs
      exact (boundaryCapAnnular_deriv_sign n p a r R s ha hr hrR
        (hr.trans_le (interior_subset hs).1)).1
  obtain ⟨hleft, hright⟩ := boundaryCapAnnular_endpoints n p a r R hr hrR
  intro s hs
  constructor
  · have h := hanti hs (right_mem_Icc.mpr hrR.le) hs.2
    rwa [hright] at h
  · have h := hanti (left_mem_Icc.mpr hrR.le) hs hs.1
    rwa [hleft] at h

private theorem boundaryCapAnnular_deriv_bounded (n : ℕ) (p : PParabolic.Exponent)
    (a r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc r R,
      |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s| ≤ C := by
  have hc := (boundaryCapAnnular_contDiffOn n p a r R hr hrR).continuousOn_derivWithin
    (uniqueDiffOn_Icc hrR) le_rfl
  have he : EqOn (derivWithin (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) (Icc r R))
      (deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R)) (Icc r R) := by
    intro s hs
    exact (boundaryCapAnnular_hasDerivAt n p a r R s (hr.trans hrR)
      (hr.trans_le hs.1)).differentiableAt.derivWithin ((uniqueDiffOn_Icc hrR) s hs)
  have hd : ContinuousOn (deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R)) (Icc r R) :=
    hc.congr (fun s hs => (he hs).symm)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro s hs
  exact (hC s hs).trans (le_max_left _ _)

private theorem boundaryCapAnnular_flux_sign (n : ℕ) (p : PParabolic.Exponent)
    (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) r) ≤ 0 ∧
      (0 < a → PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) r) < 0) := by
  obtain ⟨hd, hd0⟩ := boundaryCapAnnular_deriv_sign n p a r R r ha hr hrR hr
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) hd, ?_⟩
  intro ha0
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (abs_pos.mpr (hd0 ha0).ne) _)
    (hd0 ha0)

private theorem radialFlux_zero (p : PParabolic.Exponent) : PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p 0 = 0 := by
  exact mul_zero _

private theorem radialFlux_eq_zero_iff (p : PParabolic.Exponent) (d : ℝ) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p d = 0 ↔ d = 0 := by
  constructor
  · intro hd
    by_contra hd0
    exact (mul_ne_zero (Real.rpow_pos_of_pos (abs_pos.mpr hd0) _).ne' hd0) hd
  · rintro rfl
    exact radialFlux_zero p

private theorem abs_radialFlux (p : PParabolic.Exponent) (d : ℝ) :
    |PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p d| = |d| ^ (p.val - 1) := by
  by_cases hd : d = 0
  · rw [hd, radialFlux_zero, abs_zero, Real.zero_rpow (sub_pos.mpr p.one_lt).ne']
  · rw [PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg d) _),
      ← Real.rpow_add_one (abs_pos.mpr hd).ne']
    congr 1
    ring

private theorem continuous_radialFlux (p : PParabolic.Exponent) : Continuous (PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p) := by
  apply continuous_iff_continuousAt.mpr
  intro d
  by_cases hd : d = 0
  · subst d
    rw [ContinuousAt, radialFlux_zero]
    apply squeeze_zero_norm (fun x => (abs_radialFlux p x).le)
    have h := ((Real.continuous_rpow_const (sub_pos.mpr p.one_lt).le).comp
      continuous_abs).tendsto (0 : ℝ)
    simpa only [Function.comp_def, abs_zero,
      Real.zero_rpow (sub_pos.mpr p.one_lt).ne'] using h
  · exact ((Real.continuousAt_rpow_const _ _ (Or.inl (abs_pos.mpr hd).ne')).comp
      continuous_abs.continuousAt).mul continuousAt_id

private theorem continuousOn_deriv_of_contDiffOn_Icc (f : ℝ → ℝ) (a b : ℝ)
    (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hd : ∀ s ∈ Icc a b, HasDerivAt f (deriv f s) s) :
    ContinuousOn (deriv f) (Icc a b) := by
  apply (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).congr
  intro s hs
  exact ((hd s hs).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hab) s hs)).symm

private theorem eq_left_of_deriv_zero_on_Ioo (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) :
    ∀ s ∈ Icc a b, f s = f a := by
  obtain ⟨c, he⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv)
  have hec : EqOn f (fun _ => c) (Icc a b) :=
    (show EqOn f (fun _ => c) (Ioo a b) from he).of_subset_closure hc continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  intro s hs
  exact (hec hs).trans (hec (left_mem_Icc.mpr hab.le)).symm

private theorem radial_inner_harmonic_constant (n : ℕ) (p : PParabolic.Exponent)
    (r : ℝ) (hr : 0 < r) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Icc 0 r)) (hf0 : HasDerivAt f 0 0)
    (hfd : ∀ s ∈ Icc 0 r, HasDerivAt f (deriv f s) s)
    (hfm : ∀ s ∈ Ioo 0 r,
      HasDerivAt (fun t => t ^ (n - 1) * PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f t)) 0 s) :
    ∀ s ∈ Icc 0 r, f s = f r ∧ deriv f s = 0 := by
  have hdc := continuousOn_deriv_of_contDiffOn_Icc f 0 r hr hf hfd
  have hqc : ContinuousOn (fun t => t ^ (n - 1) * PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f t)) (Icc 0 r) :=
    (continuousOn_id.pow _).mul ((continuous_radialFlux p).comp_continuousOn hdc)
  have hq := eq_left_of_deriv_zero_on_Ioo _ 0 r hr hqc hfm
  have hd0 : ∀ s ∈ Ioo 0 r, deriv f s = 0 := by
    intro s hs
    have he := hq s ⟨hs.1.le, hs.2.le⟩
    rw [hf0.deriv, radialFlux_zero, mul_zero] at he
    exact (radialFlux_eq_zero_iff p _).mp
      ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hs.1.ne'))
  have hdz : EqOn (deriv f) (fun _ => (0 : ℝ)) (Icc 0 r) :=
    (show EqOn (deriv f) (fun _ => (0 : ℝ)) (Ioo 0 r) from hd0).of_subset_closure
      hdc continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hr.ne])
  have hfc := eq_left_of_deriv_zero_on_Ioo f 0 r hr hf.continuousOn
    (fun s hs => by rw [← hd0 s hs]; exact hfd s ⟨hs.1.le, hs.2.le⟩)
  intro s hs
  exact ⟨(hfc s hs).trans (hfc r (right_mem_Icc.mpr hr.le)).symm, hdz hs⟩

private theorem weakGradient_of_lipschitz_lineDeriv {n : ℕ}
    (D : Set (PParabolic.Space n)) (F : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (K : ℝ≥0) (hF : LipschitzWith K F)
    (hG : ∀ᵐ x ∂volume.restrict D, ∀ i : Fin n,
      HasLineDerivAt ℝ F (G x i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D F (fun x i => G x i) ∧
      MemLp G ∞ (volume.restrict D) := by
  have he (i : Fin n) : (fun x => lineDeriv ℝ F x (PParabolic.FunctionSpaces.Internal.basisVec i))
      =ᵐ[volume.restrict D] fun x => G x i :=
    hG.mono fun x hx => (hx i).lineDeriv
  refine ⟨?_, MemLp.of_eval_piLp (fun i => (hF.memLp_lineDeriv (μ := volume.restrict D)
    (PParabolic.FunctionSpaces.Internal.basisVec i)).ae_eq (he i))⟩
  intro i φ hφ hcφ hsφ
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcφ hφ (by simp)
  have hp := hF.integral_lineDeriv_mul_eq (μ := volume) hL hcφ (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hφd (x : PParabolic.Space n) : lineDeriv ℝ φ x (-(PParabolic.FunctionSpaces.Internal.basisVec i)) =
      -(fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    rw [((hφ.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv, map_neg]
  simp_rw [hφd, neg_mul] at hp
  rw [integral_neg] at hp
  have hl : (∫ x in D, F x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      ∫ x, F x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxt : x ∉ tsupport φ := fun ht => hx (hsφ ht)
    rw [(fderiv_of_notMem_tsupport ℝ hxt), zero_apply, mul_zero]
  have hr : (∫ x in D, lineDeriv ℝ F x (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x) =
      ∫ x, lineDeriv ℝ F x (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hsφ ht)), mul_zero]
  rw [hl, ← integral_congr_ae ((he i).mono (fun x hx => congrArg (fun d => d * φ x) hx)), hr]
  simpa only [mul_comm, neg_neg] using (congrArg Neg.neg hp).symm

private theorem radial_sphere_null {n : ℕ} (r : ℝ) (hr : 0 < r) :
    volume {x : PParabolic.Space n | PParabolic.spatialLength x = r} = 0 := by
  have hm := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    ((Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : PParabolic.HilbertVec n) r)).measurableSet.nullMeasurableSet)
  have he : {x : PParabolic.Space n | PParabolic.spatialLength x = r} =
      PParabolic.HilbertVec.ofVec ⁻¹' Metric.sphere (0 : PParabolic.HilbertVec n) r := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_preimage, Metric.mem_sphere, dist_zero_right,
      PParabolic.Analysis.spatialLength_eq_norm]
  rw [he]
  exact hm.trans (Measure.addHaar_sphere_of_ne_zero volume 0 hr.ne')

private theorem radial_glue_weakGradient {n : ℕ}
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (f g : ℝ → ℝ)
    (hg : ContDiffOn ℝ 1 g (Icc r R))
    (hfr : f r = g r)
    (hf : ∀ s ∈ Icc 0 r, f s = f r ∧ deriv f s = 0)
    (hgd : ∀ s ∈ Icc r R, HasDerivAt g (deriv g s) s) :
    let F := fun x : PParabolic.Space n => if PParabolic.spatialLength x ≤ r then f (PParabolic.spatialLength x)
      else g (PParabolic.spatialLength x)
    let G := fun x : PParabolic.Space n =>
      ((if PParabolic.spatialLength x ≤ r then deriv f (PParabolic.spatialLength x)
        else deriv g (PParabolic.spatialLength x)) / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x
    PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall R) F (fun x i => G x i) ∧
      MemLp F ∞ (volume.restrict (PParabolic.euclideanBall R)) ∧
      MemLp G ∞ (volume.restrict (PParabolic.euclideanBall R)) := by
  intro F G
  let E : PParabolic.Space n → ℝ := fun x => g (projIcc r R hrR.le (PParabolic.spatialLength x))
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith (by norm_num) (convex_Icc r R) isCompact_Icc
  have hlen : LipschitzWith ‖PParabolic.HilbertVec.ofVecL n‖₊ (PParabolic.spatialLength (n := n)) := by
    have he : PParabolic.spatialLength (n := n) = (fun x : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVec x‖) :=
      funext fun x => PParabolic.Analysis.spatialLength_eq_norm x
    rw [he]
    simpa only [PParabolic.HilbertVec.ofVecL_apply, Function.comp_def, one_mul] using!
      (lipschitzWith_one_norm.comp (PParabolic.HilbertVec.ofVecL n).lipschitz)
  have hE : LipschitzWith (K * (1 * ‖PParabolic.HilbertVec.ofVecL n‖₊)) E :=
    hK.to_restrict.comp ((LipschitzWith.projIcc hrR.le).comp hlen)
  have hFE (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall R) : F x = E x := by
    by_cases hxr : PParabolic.spatialLength x ≤ r
    · dsimp only [F, E]
      rw [if_pos hxr, projIcc_of_le_left hrR.le hxr, (hf _ ⟨(show 0 ≤ PParabolic.spatialLength x from by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _), hxr⟩).1, hfr]
    · dsimp only [F, E]
      rw [if_neg hxr, projIcc_of_mem hrR.le ⟨(lt_of_not_ge hxr).le, hx.le⟩]
  have hd : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R), ∀ i : Fin n,
      HasLineDerivAt ℝ E (G x i) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hnull := measure_eq_zero_iff_ae_notMem.mp (radial_sphere_null (n := n) r hr)
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet,
      ae_restrict_of_ae hnull] with x hx hxr i
    have hxr' : PParabolic.spatialLength x ≠ r := hxr
    rcases lt_or_gt_of_ne hxr' with hlt | hgt
    · have heq : E =ᶠ[nhds x] (fun _ => g r) := by
        filter_upwards [hlen.continuous.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)] with y hy
        dsimp only [E]
        rw [projIcc_of_le_left hrR.le hy.le]
      have hd := (hasFDerivAt_const (𝕜 := ℝ) (g r) x).congr_of_eventuallyEq heq
      have hz : G x i = 0 := by
        dsimp only [G]
        rw [if_pos hlt.le, (hf _ ⟨(show 0 ≤ PParabolic.spatialLength x from by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _), hlt.le⟩).2, zero_div,
          zero_smul, PiLp.zero_apply]
      rw [hz]
      exact hd.hasLineDerivAt (PParabolic.FunctionSpaces.Internal.basisVec i)
    · have hx0 := hr.trans hgt
      have heq : E =ᶠ[nhds x] (fun y => g (PParabolic.spatialLength y)) := by
        filter_upwards [hlen.continuous.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds ⟨hgt, hx⟩)] with y hy
        dsimp only [E]
        rw [projIcc_of_mem hrR.le ⟨hy.1.le, hy.2.le⟩]
      have hd0 := (hgd _ ⟨hgt.le, hx.le⟩).comp_hasFDerivAt x
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength hx0)
      have hd := hd0.congr_of_eventuallyEq heq
      have he : G x i =
          (deriv g (PParabolic.spatialLength x) • fderiv ℝ (PParabolic.spatialLength (n := n)) x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
        rw [smul_apply, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.fderiv_spatialLength_basis hx0]
        dsimp only [G]
        rw [if_neg (not_le.mpr hgt)]
        change (deriv g (PParabolic.spatialLength x) / PParabolic.spatialLength x) * x i =
          deriv g (PParabolic.spatialLength x) * (x i / PParabolic.spatialLength x)
        ring
      rw [he, (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength hx0).fderiv]
      exact hd.hasLineDerivAt (PParabolic.FunctionSpaces.Internal.basisVec i)

  obtain ⟨hw, hmG⟩ := weakGradient_of_lipschitz_lineDeriv (PParabolic.euclideanBall R) E G _ hE hd
  have hv : E =ᵐ[volume.restrict (PParabolic.euclideanBall R)] F := by
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
    exact (hFE x hx).symm
  refine ⟨(PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) hv (fun _ => Filter.EventuallyEq.rfl)), ?_, hmG⟩
  exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_spatial_memLp_of_continuous (PParabolic.euclideanBall R)
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R).isCompact_closure E
    hE.continuous.continuousOn ∞).ae_eq hv

private theorem capSphereMeasure_scale (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : 0 < r) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r = (‖r‖₊ ^ (n - 1)) •
      Measure.map (fun e : Metric.sphere (0 : PParabolic.HilbertVec n) 1 =>
        r • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))
          (volume : Measure (PParabolic.HilbertVec n)).toSphere := by
  let μ := PParabolic.Analysis.Internal.LocalEnergy.Singular.normalizedEuclideanHausdorff n (n - 1)
  let m : PParabolic.HilbertVec n → PParabolic.HilbertVec n := fun x => r • x
  have hmm : Measurable m := by fun_prop
  have ht : Measurable (PParabolic.HilbertVec.toVec (n := n)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable
  have hmap : Measure.map m μ = (‖r‖₊ ^ (n - 1))⁻¹ • μ := by
    have hh := map_homothety_hausdorffMeasure
      (show 0 ≤ ((n - 1 : ℕ) : ℝ) from Nat.cast_nonneg _) (0 : PParabolic.HilbertVec n) hr.ne'
    have hm : AffineMap.homothety (0 : PParabolic.HilbertVec n) r = m := by
      ext x
      simp only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, m]
    rw [hm, NNReal.rpow_natCast, inv_pow] at hh
    dsimp only [μ, PParabolic.Analysis.Internal.LocalEnergy.Singular.normalizedEuclideanHausdorff]
    rw [Measure.map_smul _ hmm.aemeasurable, hh, smul_comm]
  have hpre : m ⁻¹' Metric.sphere (0 : PParabolic.HilbertVec n) r = Metric.sphere 0 1 := by
    ext x
    simp only [mem_preimage, Metric.mem_sphere, dist_zero_right, m, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    exact mul_eq_left₀ hr.ne'
  have hs : Measure.map m (μ.restrict (Metric.sphere 0 1)) =
      (‖r‖₊ ^ (n - 1))⁻¹ • μ.restrict (Metric.sphere 0 r) := by
    rw [← hpre, ← Measure.restrict_map hmm Metric.isClosed_sphere.measurableSet,
      hmap, Measure.restrict_smul]
  have hs' : μ.restrict (Metric.sphere 0 r) =
      (‖r‖₊ ^ (n - 1)) • Measure.map m (μ.restrict (Metric.sphere 0 1)) := by
    rw [hs, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (nnnorm_ne_zero_iff.mpr hr.ne')), one_smul]
  rw [PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure, hs', Measure.map_smul _ ht.aemeasurable,
    ← PParabolic.Analysis.Internal.LocalEnergy.Singular.map_toSphere_eq_normalizedEuclideanHausdorff n hn,
    Measure.map_map hmm measurable_subtype_coe, Measure.map_map ht (hmm.comp measurable_subtype_coe)]
  rfl

private theorem capSphereMeasure_integral (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : 0 < r) (φ : PParabolic.Space n → ℝ) (hφ : Continuous φ) :
    Integrable φ (PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r) ∧
      (∫ x, φ x ∂PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r) = r ^ (n - 1) *
        ∫ e : Metric.sphere (0 : PParabolic.HilbertVec n) 1,
          φ (r • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))
            ∂(volume : Measure (PParabolic.HilbertVec n)).toSphere := by
  have hm : Measurable (fun e : Metric.sphere (0 : PParabolic.HilbertVec n) 1 =>
      r • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)) := by fun_prop
  have hco : Continuous (fun e : Metric.sphere (0 : PParabolic.HilbertVec n) 1 =>
      φ (r • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))) := by fun_prop
  have hi : Integrable (fun e : Metric.sphere (0 : PParabolic.HilbertVec n) 1 =>
      φ (r • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)))
        (volume : Measure (PParabolic.HilbertVec n)).toSphere :=
    hco.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [capSphereMeasure_scale n hn r hr]
  refine ⟨((integrable_map_measure hφ.aestronglyMeasurable hm.aemeasurable).mpr hi).smul_measure_nnreal, ?_⟩
  rw [integral_smul_nnreal_measure, integral_map hm.aemeasurable hφ.aestronglyMeasurable]
  simp only [NNReal.smul_def, NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hr, smul_eq_mul]

private theorem integral_coordinate_polar {n : ℕ} (hn : 0 < n)
    (h : PParabolic.Space n → ℝ) (hi : Integrable h volume) :
    (∫ x, h x) = ∫ e : Metric.sphere (0 : PParabolic.HilbertVec n) 1,
      (∫ s in Ioi (0 : ℝ), s ^ (n - 1) * h (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)))
        ∂(volume : Measure (PParabolic.HilbertVec n)).toSphere := by
  let μ := (volume : Measure (PParabolic.HilbertVec n)).toSphere.prod (Measure.volumeIoiPow (n - 1))
  let m : Metric.sphere (0 : PParabolic.HilbertVec n) 1 × Ioi (0 : ℝ) → PParabolic.Space n :=
    fun z => z.2.val • PParabolic.HilbertVec.toVec (z.1 : PParabolic.HilbertVec n)
  have hmm : Measurable m := by fun_prop
  have hm : Measure.map m μ = volume := by
    have he := congrArg (Measure.map (PParabolic.HilbertVec.toVec (n := n)))
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.map_sphere_polar_eq_volume n hn)
    rw [Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable
      (by fun_prop), (PiLp.volume_preserving_ofLp (Fin n)).map_eq] at he
    exact he
  have him : Integrable h (Measure.map m μ) := hm.symm ▸ hi
  rw [← hm, integral_map hmm.aemeasurable him.aestronglyMeasurable]
  change (∫ z, (h ∘ m) z ∂(volume : Measure (PParabolic.HilbertVec n)).toSphere.prod
    (Measure.volumeIoiPow (n - 1))) = _
  rw [integral_prod _ (him.comp_measurable hmm)]
  apply integral_congr_ae
  filter_upwards with e
  change (∫ s : Ioi (0 : ℝ), h (s.val • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))
    ∂Measure.volumeIoiPow (n - 1)) = _
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  calc
    _ = ∫ s : Ioi (0 : ℝ), s.val ^ (n - 1) *
        h (s.val • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))
          ∂volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) := by
      apply integral_congr_ae
      filter_upwards with s
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg s.property.le _), smul_eq_mul]
    _ = _ := by
      simpa using! (integral_subtype_comap measurableSet_Ioi
        (fun s : ℝ => s ^ (n - 1) * h (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))))

private theorem spatialLength_ray {n : ℕ} (e : Metric.sphere (0 : PParabolic.HilbertVec n) 1) (s : ℝ) :
    PParabolic.spatialLength (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)) = |s| := by
  rw [PParabolic.Analysis.spatialLength_eq_norm]
  change ‖s • (e : PParabolic.HilbertVec n)‖ = |s|
  rw [norm_smul, Real.norm_eq_abs,
    (show ‖(e : PParabolic.HilbertVec n)‖ = 1 from by simpa only [Metric.mem_sphere, dist_zero_right] using e.property), mul_one]

private theorem compact_support_ray {n : ℕ} (R : ℝ) (φ : PParabolic.Space n → ℝ)
    (hs : tsupport φ ⊆ PParabolic.euclideanBall R) (e : Metric.sphere (0 : PParabolic.HilbertVec n) 1) :
    HasCompactSupport (fun s : ℝ => φ (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))) := by
  change IsCompact (tsupport (fun s : ℝ => φ (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))))
  refine (isCompact_Icc : IsCompact (Icc (-R) R)).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ isClosed_Icc
  intro s hsφ
  have h := hs (subset_tsupport φ hsφ)
  change PParabolic.spatialLength (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)) < R at h
  rw [spatialLength_ray] at h
  exact ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩

private theorem radial_glue_flux {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (f g : ℝ → ℝ)
    (hg : ContDiffOn ℝ 1 g (Icc r R))
    (hf : ∀ s ∈ Icc 0 r, f s = f r ∧ deriv f s = 0)
    (hgd : ∀ s ∈ Icc r R, HasDerivAt g (deriv g s) s)
    (hgm : ∀ s ∈ Ioo r R,
      HasDerivAt (fun t => t ^ (n - 1) * PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv g t)) 0 s)
    (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hG : ∀ x, G x =
      ((if PParabolic.spatialLength x ≤ r then deriv f (PParabolic.spatialLength x)
        else deriv g (PParabolic.spatialLength x)) / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x)
    (hmG : MemLp G ∞ (volume.restrict (PParabolic.euclideanBall R))) :
    ∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ PParabolic.euclideanBall R →
      Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x))
        (volume.restrict (PParabolic.euclideanBall R)) ∧
      Integrable φ (PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r) ∧
      (∫ x in PParabolic.euclideanBall R, inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) =
        (PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f r) - PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv g r)) *
          ∫ x, φ x ∂PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r := by
  have hdc := continuousOn_deriv_of_contDiffOn_Icc g r R hrR hg hgd
  have hqc : ContinuousOn (fun t => t ^ (n - 1) * PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv g t)) (Icc r R) :=
    (continuousOn_id.pow _).mul ((continuous_radialFlux p).comp_continuousOn hdc)
  have hq := eq_left_of_deriv_zero_on_Ioo _ r R hrR hqc hgm
  let c := r ^ (n - 1) * PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv g r)
  intro φ hφ hcφ hsφ
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) R)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  have hi : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x))
      (volume.restrict (PParabolic.euclideanBall R)) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p (hmG.mono_exponent le_top) (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hcφ)
  obtain ⟨hsint, hsphere⟩ := capSphereMeasure_integral n hn r hr φ hφ.continuous
  refine ⟨hi, hsint, ?_⟩
  let h : PParabolic.Space n → ℝ := (PParabolic.euclideanBall R).indicator
    (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x))
  have hhi : Integrable h volume := (integrable_indicator_iff (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet).mpr hi
  have hpol := integral_coordinate_polar (by omega : 0 < n) h hhi
  rw [integral_indicator (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] at hpol
  rw [hpol]
  have hray (e : Metric.sphere (0 : PParabolic.HilbertVec n) 1) :
      (∫ s in Ioi (0 : ℝ), s ^ (n - 1) * h (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))) =
        -c * φ (r • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)) := by
    let ψ : ℝ → ℝ := fun s => φ (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))
    have hψ : ContDiff ℝ 1 ψ :=
      (hφ.of_le (by simp)).comp (contDiff_id.smul_const (PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)))
    have hcψ : HasCompactSupport ψ := compact_support_ray R φ hsφ e
    have hdψ (s : ℝ) : deriv ψ s =
        fderiv ℝ φ (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)) (PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)) := by
      simpa only [ψ, Function.comp_def, id_eq, one_smul] using!
        ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).smul_const (PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)))).deriv
    have heq : ∀ s ∈ Ioi (0 : ℝ), s ^ (n - 1) *
        h (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)) =
          (Ioi r).indicator (fun s => c * deriv ψ s) s := by
      intro s hs
      have hlen : PParabolic.spatialLength (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)) = s :=
        (spatialLength_ray e s).trans (abs_of_pos hs)
      by_cases hsR : s < R
      · have hxR : s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n) ∈ PParabolic.euclideanBall R := by
          change PParabolic.spatialLength _ < R
          rwa [hlen]
        dsimp only [h]
        rw [indicator_of_mem hxR]
        by_cases hsr : s ≤ r
        · rw [hG, hlen, if_pos hsr, (hf s ⟨hs.le, hsr⟩).2, zero_div, zero_smul,
            PParabolic.Equation.Internal.pFlux_zero, inner_zero_left, mul_zero, indicator_of_notMem (show s ∉ Ioi r from not_lt.mpr hsr)]
        · have heflux := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_vector_flux p
            (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n)) (deriv g s) (by rwa [hlen])
          rw [hlen] at heflux
          rw [hG, hlen, if_neg hsr, heflux]
          change s ^ (n - 1) * inner ℝ
            ((PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv g s) / s) • (s • (e : PParabolic.HilbertVec n)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient φ (s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))) = _
          rw [smul_smul, div_mul_cancel₀ _ hs.ne', real_inner_smul_left,
            real_inner_comm, ← PParabolic.FunctionSpaces.Internal.BoundaryTrace.smoothSpatialGradient_pairing, ← hdψ s,
            indicator_of_mem (show s ∈ Ioi r from lt_of_not_ge hsr)]
          rw [← mul_assoc, hq s ⟨(lt_of_not_ge hsr).le, hsR.le⟩]
      · have hnot : s • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n) ∉ PParabolic.euclideanBall R := by
          change ¬ PParabolic.spatialLength _ < R
          rwa [hlen]
        have hd0 : deriv ψ s = 0 := by
          rw [hdψ, fderiv_of_notMem_tsupport ℝ (fun hx => hnot (hsφ hx)), zero_apply]
        dsimp only [h]
        rw [indicator_of_notMem hnot, mul_zero]
        simp only [Set.indicator_apply, hd0, mul_zero, ite_self]
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (show Ioi r ⊆ Ioi (0 : ℝ) from fun s hs => hr.trans hs),
      integral_const_mul, hcψ.integral_Ioi_deriv_eq hψ]
    ring
  simp_rw [hray]
  rw [integral_const_mul, hsphere, (hf r (right_mem_Icc.mpr hr.le)).2, radialFlux_zero]
  dsimp only [c]
  ring


/-- Piecewise radial C1 harmonic profiles have minus divergence equal to the
inner-minus-outer normal flux times sphere measure. The differential-equation
hypotheses are distinct from the desired distributional identity. -/
private theorem radial_harmonic_interface_flux {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (f g : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Icc 0 r)) (hg : ContDiffOn ℝ 1 g (Icc r R))
    (hfr : f r = g r) (hf0 : HasDerivAt f 0 0)
    (hfd : ∀ s ∈ Icc 0 r, HasDerivAt f (deriv f s) s)
    (hgd : ∀ s ∈ Icc r R, HasDerivAt g (deriv g s) s)
    (hfm : ∀ s ∈ Ioo 0 r,
      HasDerivAt (fun t => t ^ (n - 1) * PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f t)) 0 s)
    (hgm : ∀ s ∈ Ioo r R,
      HasDerivAt (fun t => t ^ (n - 1) * PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv g t)) 0 s) :
    let F := fun x : PParabolic.Space n => if PParabolic.spatialLength x ≤ r then f (PParabolic.spatialLength x)
      else g (PParabolic.spatialLength x)
    let G := fun x : PParabolic.Space n =>
      ((if PParabolic.spatialLength x ≤ r then deriv f (PParabolic.spatialLength x)
        else deriv g (PParabolic.spatialLength x)) / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x
    PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall R) F (fun x i => G x i) ∧
    MemLp F ∞ (volume.restrict (PParabolic.euclideanBall R)) ∧
    MemLp G ∞ (volume.restrict (PParabolic.euclideanBall R)) ∧
    ∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ PParabolic.euclideanBall R →
      Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x))
        (volume.restrict (PParabolic.euclideanBall R)) ∧
      Integrable φ (PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r) ∧
      (∫ x in PParabolic.euclideanBall R, inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) =
        (PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f r) - PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv g r)) *
          ∫ x, φ x ∂PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r := by
  intro F G
  have hfconst := radial_inner_harmonic_constant n p r hr f hf hf0 hfd hfm
  obtain ⟨hw, hmF, hmG⟩ := radial_glue_weakGradient r R hr hrR f g hg hfr hfconst hgd
  refine ⟨hw, hmF, hmG, ?_⟩
  exact radial_glue_flux hn p r R hr hrR f g hg hfconst hgd hgm G (fun _ => rfl) hmG

private theorem boundaryCap_continuousOn {n : ℕ} (p : PParabolic.Exponent)
    (a r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ContinuousOn (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap (n := n) p a r R) {x | PParabolic.spatialLength x ≤ R} := by
  let g := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R
  obtain ⟨K, hK⟩ := (boundaryCapAnnular_contDiffOn n p a r R hr hrR).exists_lipschitzOnWith
    (by norm_num) (convex_Icc r R) isCompact_Icc
  have hlen : Continuous (PParabolic.spatialLength (n := n)) := by
    have heq : PParabolic.spatialLength (n := n) = (fun x : PParabolic.Space n => ‖PParabolic.HilbertVec.ofVec x‖) :=
      funext fun x => PParabolic.Analysis.spatialLength_eq_norm x
    rw [heq]
    exact (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have he : Continuous (fun x : PParabolic.Space n => g (projIcc r R hrR.le (PParabolic.spatialLength x))) :=
    hK.to_restrict.continuous.comp ((LipschitzWith.projIcc hrR.le).continuous.comp hlen)
  apply he.continuousOn.congr
  intro x hx
  change (if PParabolic.spatialLength x ≤ r then a else g (PParabolic.spatialLength x)) =
    g (projIcc r R hrR.le (PParabolic.spatialLength x))
  by_cases hxr : PParabolic.spatialLength x ≤ r
  · rw [if_pos hxr, projIcc_of_le_left hrR.le hxr]
    exact (boundaryCapAnnular_endpoints n p a r R hr hrR).1.symm
  · rw [if_neg hxr, projIcc_of_mem hrR.le ⟨(lt_of_not_ge hxr).le, hx⟩]

private theorem smoothSpatialGradient_eq_zero_of_notMem_tsupport {n : ℕ}
    (φ : PParabolic.Space n → ℝ) (x : PParabolic.Space n) (hx : x ∉ tsupport φ) :
    PParabolic.FunctionSpaces.smoothSpatialGradient φ x = 0 := by
  apply PiLp.ext
  intro i
  change fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]


/-- Explicit properties of the fixed radial boundary profile in both exponent branches. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) :
    let f := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R
    let F := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap (n := n) p a r R
    let G := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient (n := n) p a r R
    ContinuousOn F {x | PParabolic.spatialLength x ≤ R} ∧
    ContDiffOn ℝ 1 f (Icc r R) ∧ f r = a ∧ f R = 0 ∧
    (∀ s ∈ Icc r R, HasDerivAt f (deriv f s) s) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc r R, |deriv f s| ≤ C) ∧
    (∀ s ∈ Ioo r R, HasDerivAt
      (fun t => t ^ (n - 1) * PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f t)) 0 s) ∧
    (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ {x | r < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < R} →
      Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x))
        (volume.restrict {x | r < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < R}) ∧
      (∫ x in {x | r < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < R},
        inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) = 0) ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall R) F (fun x i => G x i) ∧
    MemLp F ∞ (volume.restrict (PParabolic.euclideanBall R)) ∧
    MemLp G ∞ (volume.restrict (PParabolic.euclideanBall R)) ∧
    (∀ x, PParabolic.spatialLength x ≤ r → F x = a) ∧
    (∀ x, PParabolic.spatialLength x = R → F x = 0) ∧
    (∀ x, PParabolic.spatialLength x ≤ R → 0 ≤ F x ∧ F x ≤ a) ∧
    PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f r) ≤ 0 ∧
    (a > 0 → PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f r) < 0) ∧
    (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ PParabolic.euclideanBall R →
      Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x))
        (volume.restrict (PParabolic.euclideanBall R)) ∧
      Integrable φ (PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r) ∧
      (∫ x in PParabolic.euclideanBall R, inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) =
        |PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f r)| * ∫ x, φ x ∂PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r) ∧
    (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ PParabolic.euclideanBall R → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in PParabolic.euclideanBall R, inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) := by
  intro f F G
  have hc := Wiener.Evolution.Penalty.boundaryCapAnnular_contDiffOn n p a r R hr hrR
  obtain ⟨hleft, hright⟩ := Wiener.Evolution.Penalty.boundaryCapAnnular_endpoints n p a r R hr hrR
  have hfd : ∀ s ∈ Icc r R, HasDerivAt f (deriv f s) s := by
    intro s hs
    exact (Wiener.Evolution.Penalty.boundaryCapAnnular_hasDerivAt n p a r R s (hr.trans hrR)
      (hr.trans_le hs.1)).differentiableAt.hasDerivAt
  have hharm : ∀ s ∈ Ioo r R, HasDerivAt
      (fun t => t ^ (n - 1) * PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f t)) 0 s := by
    intro s hs
    exact Wiener.Evolution.Penalty.boundaryCapAnnular_harmonic n (by omega) p a r R (hr.trans hrR) s (hr.trans hs.1)
  have hinnerd : ∀ s ∈ Icc 0 r,
      HasDerivAt (fun _ : ℝ => a) (deriv (fun _ : ℝ => a) s) s := by
    intro s _
    simpa only [deriv_const] using! hasDerivAt_const s a
  have hinnerm : ∀ s ∈ Ioo 0 r, HasDerivAt
      (fun t => t ^ (n - 1) * PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv (fun _ : ℝ => a) t)) 0 s := by
    intro s _
    simpa only [deriv_const, Wiener.Evolution.Penalty.radialFlux_zero, mul_zero] using! hasDerivAt_const s (0 : ℝ)
  have hfull := Wiener.Evolution.Penalty.radial_harmonic_interface_flux hn p r R hr hrR (fun _ => a) f
    contDiffOn_const hc hleft.symm (hasDerivAt_const 0 a) hinnerd hfd hinnerm hharm
  have hGeq : (fun x : PParabolic.Space n =>
      ((if PParabolic.spatialLength x ≤ r then deriv (fun _ : ℝ => a) (PParabolic.spatialLength x)
        else deriv f (PParabolic.spatialLength x)) / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x) = G := by
    funext x
    change _ = PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient p a r R x
    rw [PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient]
    by_cases hx : PParabolic.spatialLength x ≤ r
    · rw [if_pos hx, if_pos hx, deriv_const, zero_div, zero_smul]
    · rw [if_neg hx, if_neg hx]
  dsimp only at hfull
  rw [hGeq] at hfull
  have hGpt (x : PParabolic.Space n) :
      ((if PParabolic.spatialLength x ≤ r then deriv (fun _ : ℝ => a) (PParabolic.spatialLength x)
        else deriv f (PParabolic.spatialLength x)) / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x = G x :=
    congrFun hGeq x
  simp_rw [hGpt] at hfull
  change PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall R) F (fun x i => G x i) ∧
    MemLp F ∞ (volume.restrict (PParabolic.euclideanBall R)) ∧
    MemLp G ∞ (volume.restrict (PParabolic.euclideanBall R)) ∧ _ at hfull
  obtain ⟨hw, hmF, hmG, hflux⟩ := hfull
  have hsign : PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f r) ≤ 0 ∧
      (0 < a → PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f r) < 0) :=
    Wiener.Evolution.Penalty.boundaryCapAnnular_flux_sign n p a r R ha hr hrR
  have hpair : ∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ PParabolic.euclideanBall R →
      Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x))
        (volume.restrict (PParabolic.euclideanBall R)) ∧
      Integrable φ (PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r) ∧
      (∫ x in PParabolic.euclideanBall R, inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) =
        |PParabolic.Obstacle.Internal.Evolution.Penalty.radialFlux p (deriv f r)| * ∫ x, φ x ∂PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r := by
    intro φ hφ hcφ hsφ
    obtain ⟨hi, hsi, he⟩ := hflux φ hφ hcφ hsφ
    refine ⟨hi, hsi, ?_⟩
    rw [abs_of_nonpos hsign.1]
    simpa only [deriv_const, Wiener.Evolution.Penalty.radialFlux_zero, zero_sub] using! he
  refine ⟨Wiener.Evolution.Penalty.boundaryCap_continuousOn p a r R hr hrR, hc, hleft, hright, hfd,
    Wiener.Evolution.Penalty.boundaryCapAnnular_deriv_bounded n p a r R hr hrR, hharm, ?_, hw, hmF, hmG,
    ?_, ?_, ?_, hsign.1, hsign.2, hpair, ?_⟩
  · intro φ hφ hcφ hsφ
    have hsball : tsupport φ ⊆ PParabolic.euclideanBall R := fun x hx => (hsφ hx).2
    obtain ⟨hi, _, he⟩ := hpair φ hφ hcφ hsball
    have hsub : {x : PParabolic.Space n | r < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < R} ⊆ PParabolic.euclideanBall R :=
      fun _ hx => hx.2
    refine ⟨hi.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
    have hz : (∫ x, φ x ∂PParabolic.Obstacle.Internal.Evolution.Penalty.capSphereMeasure n r) = 0 := by
      rw [(Wiener.Evolution.Penalty.capSphereMeasure_integral n hn r hr φ hφ.continuous).2]
      have hzero : (∫ e : Metric.sphere (0 : PParabolic.HilbertVec n) 1,
          φ (r • PParabolic.HilbertVec.toVec (e : PParabolic.HilbertVec n))
            ∂(volume : Measure (PParabolic.HilbertVec n)).toSphere) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards with e
        apply image_eq_zero_of_notMem_tsupport
        intro hx
        have h := (hsφ hx).1
        rw [Wiener.Evolution.Penalty.spatialLength_ray e r, abs_of_pos hr] at h
        exact h.false
      rw [hzero, mul_zero]
    have hzball : ∀ x, x ∉ PParabolic.euclideanBall R →
        inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) = 0 := by
      intro x hx
      rw [Wiener.Evolution.Penalty.smoothSpatialGradient_eq_zero_of_notMem_tsupport φ x (fun ht => hx (hsball ht)), inner_zero_right]
    have hzann : ∀ x, x ∉ {x | r < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < R} →
        inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) = 0 := by
      intro x hx
      rw [Wiener.Evolution.Penalty.smoothSpatialGradient_eq_zero_of_notMem_tsupport φ x (fun ht => hx (hsφ ht)), inner_zero_right]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzann,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzball, he, hz, mul_zero]
  · intro x hx
    change (if PParabolic.spatialLength x ≤ r then a else f (PParabolic.spatialLength x)) = a
    rw [if_pos hx]
  · intro x hx
    change PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapProfile n p a r R (PParabolic.spatialLength x) = 0
    rw [hx, PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapProfile, if_neg (not_le.mpr hrR)]
    exact hright
  · intro x hx
    change 0 ≤ (if PParabolic.spatialLength x ≤ r then a else f (PParabolic.spatialLength x)) ∧
      (if PParabolic.spatialLength x ≤ r then a else f (PParabolic.spatialLength x)) ≤ a
    by_cases hxr : PParabolic.spatialLength x ≤ r
    · rw [if_pos hxr]
      exact ⟨ha, le_rfl⟩
    · rw [if_neg hxr]
      exact Wiener.Evolution.Penalty.boundaryCapAnnular_bounds n p a r R ha hr hrR _ ⟨(lt_of_not_ge hxr).le, hx⟩
  · intro φ hφ hcφ hsφ hφ0
    rw [(hpair φ hφ hcφ hsφ).2.2]
    exact mul_nonneg (abs_nonneg _) (integral_nonneg hφ0)


end Wiener.Evolution.Penalty
