/-
Copyright (c) 2026 Benny Avelin. All rights reserved
Released under Apache 2.0 license as described in the file LICENSE
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.API.Cusp
public import PParabolic.Examples.SodaCan.Geometry
public import PParabolic.Examples.SodaCan.RegularityHeight
public import PParabolic.Boundary.Regular.SodaCanBarrierFamily
public import PParabolic.Equation.Operator.PositiveRadiusRadialResidual
public import PParabolic.Supersolutions.Comparison.ContinuousWeakBoxComparison
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Native endpoint barriers from arXiv:2610.06497v1, main.tex:775–892.

The profile and coefficient calculation follow the v1 proof.  The matching
calculus and coefficient setup was adapted from donor commit
`e0a0e55b3934b70929110985784dc407477af8d3`,
`formal/SodaCan/Degenerate/Profile.lean`. The copied formulas correspond to
`denominator`, `coefficient`, `radial`, `profile`, `denominator_bounds`,
`coefficient_bounds`, `coefficient_balance`, `radial_bounds`,
`radial_derivative`, `radial_second`, `radial_time`, `radial_smooth`,
`profile_smooth`, `profile_laplacian`, `profile_residual_pos`, and
`profile_strict_bounds`; the exported residual name is
`profile_residual_positive`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace PParabolic.Examples.SodaCan

namespace DegenerateEndpoint

/-- The fixed profile parameter from the endpoint construction. -/
def eta : ℝ := 1 / 2

/-- The positive radial coefficient in the endpoint p-Laplacian. -/
def denominator (n : ℕ) (p α : ℝ) : ℝ := (n : ℝ) - p + (p - 1) * α

/-- The amplitude balances the temporal and spatial coefficients. -/
noncomputable def coefficient (n : ℕ) (p α : ℝ) : ℝ :=
  (eta / (p * denominator n p α)) ^ (1 / (p - 2))

/-- The radial endpoint profile, continuously extended to radius zero. -/
noncomputable def radial (C p α r t : ℝ) : ℝ :=
  C / α * (r ^ α - eta * (-t) ^ (α / p))

/-- The endpoint profile on space-time. -/
noncomputable def profile {n : ℕ} (p α : ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  radial (coefficient n p α) p α (PParabolic.spatialLength z.1) z.2

theorem denominator_bounds {n : ℕ} {p α : ℝ} (hp : 2 < p) (hpn : p ≤ n)
    (ha : 0 < α) (ha1 : α ≤ 1) :
    0 < denominator n p α ∧ denominator n p α ≤ (n : ℝ) - 1 := by
  dsimp [denominator]
  constructor <;> nlinarith [mul_pos (show 0 < p - 1 by linarith) ha]

theorem coefficient_bounds {n : ℕ} {p α : ℝ} (hp : 2 < p) (hpn : p ≤ n)
    (ha : 0 < α) (ha1 : α ≤ 1) :
    0 < coefficient n p α ∧
      (eta / (p * ((n : ℝ) - 1))) ^ (1 / (p - 2)) ≤ coefficient n p α := by
  have hD := denominator_bounds hp hpn ha ha1
  have hp0 : 0 < p := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have heta : 0 < eta := by norm_num [eta]
  constructor
  · exact Real.rpow_pos_of_pos (div_pos heta (mul_pos hp0 hD.1)) _
  · apply Real.rpow_le_rpow (by positivity)
    · apply (div_le_div_iff₀ (mul_pos hp0 hn1) (mul_pos hp0 hD.1)).2
      have hmul := mul_le_mul_of_nonneg_left hD.2 hp0.le
      nlinarith [heta]
    · positivity

theorem coefficient_balance {n : ℕ} {p α : ℝ} (hp : 2 < p) (hpn : p ≤ n)
    (ha : 0 < α) (ha1 : α ≤ 1) :
    coefficient n p α ^ (p - 2) * denominator n p α = eta / p := by
  have hD := (denominator_bounds hp hpn ha ha1).1
  have hp0 : 0 < p := by linarith
  have heta : 0 < eta := by norm_num [eta]
  unfold coefficient
  rw [one_div (p - 2), Real.rpow_inv_rpow
    (div_pos heta (mul_pos hp0 hD)).le (by linarith)]
  dsimp [eta]
  field_simp

theorem radial_bounds {C p α r t : ℝ} (hC : 0 < C) (hp : 0 < p) (ha : 0 < α)
    (hr : 0 ≤ r) (ht : 0 ≤ -t) (htr : -t ≤ r ^ p) :
    (1 - eta) * (C / α) * r ^ α ≤ radial C p α r t ∧
      radial C p α r t ≤ (C / α) * r ^ α := by
  have he : (r ^ p) ^ (α / p) = r ^ α := by
    rw [← Real.rpow_mul hr]
    congr 1
    field_simp
  have hpow := Real.rpow_le_rpow ht htr (div_nonneg ha.le hp.le)
  rw [he] at hpow
  have hcoef : 0 ≤ C / α := (div_pos hC ha).le
  have htime : 0 ≤ (-t) ^ (α / p) := Real.rpow_nonneg ht _
  rw [radial]
  constructor
  · have heta : 0 ≤ eta := by norm_num [eta]
    have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg heta hcoef)
    dsimp [eta] at hm ⊢
    nlinarith [hm]
  · have heta : 0 ≤ eta := by norm_num [eta]
    have hm : 0 ≤ eta * (C / α) * (-t) ^ (α / p) := by positivity
    dsimp [eta] at hm ⊢
    nlinarith [hm]

theorem profile_continuous {n : ℕ} {p α : ℝ} (hp : 0 < p) (ha : 0 < α) :
    Continuous (profile (n := n) p α) := by
  have hr : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hx : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hx.comp continuous_fst
  have hpowt : Continuous (fun z : PParabolic.Space n × ℝ => (-z.2) ^ (α / p)) :=
    (Real.continuous_rpow_const (div_pos ha hp).le).comp
      (continuous_neg.comp continuous_snd)
  exact continuous_const.mul
    (((Real.continuous_rpow_const ha.le).comp hr).sub (continuous_const.mul hpowt))

theorem profile_zero {n : ℕ} {p α : ℝ} (hp : 0 < p) (ha : 0 < α) :
    profile (n := n) p α 0 = 0 := by
  simp [profile, radial, PParabolic.Analysis.spatialLength_eq_norm, eta,
    Real.zero_rpow ha.ne', Real.zero_rpow (div_pos ha hp).ne']

set_option maxHeartbeats 1000000 in
theorem profile_contDiffAt_two {n : ℕ} {p α : ℝ} (_hp : 0 < p) {z : PParabolic.Space n × ℝ}
    (hr : 0 < PParabolic.spatialLength z.1) (ht : 0 < -z.2) :
    ContDiffAt ℝ 2 (profile (n := n) p α) z := by
  have hvecne : PParabolic.HilbertVec.ofVec z.1 ≠ 0 := by
    intro h
    have := congrArg (fun x : PParabolic.HilbertVec n => ‖x‖) h
    rw [norm_zero, ← PParabolic.Analysis.spatialLength_eq_norm] at this
    exact hr.ne' this
  have hlen : ContDiffAt ℝ 2
      (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) z := by
    have hv : ContDiffAt ℝ 2
        (fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec y.1) z :=
      ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hv.norm ℝ hvecne
  have hpowr := hlen.rpow_const_of_ne (p := α) hr.ne'
  have hpowt : ContDiffAt ℝ 2 (fun y : PParabolic.Space n × ℝ => (-y.2) ^ (α / p)) z := by
    exact (Real.contDiffAt_rpow_const (n := 2) (Or.inl ht.ne')).comp z
      (contDiffAt_snd.neg.of_le (by norm_num : (2 : ℕ∞ω) ≤ ⊤))
  have hprof : profile (n := n) p α = (fun y : PParabolic.Space n × ℝ =>
      coefficient n p α / α *
        (PParabolic.spatialLength y.1 ^ α - eta * (-y.2) ^ (α / p))) := rfl
  rw [hprof]
  exact contDiffAt_const.mul (hpowr.sub (contDiffAt_const.mul hpowt))

theorem radial_derivative (C p : ℝ) {α r t : ℝ} (ha : α ≠ 0) (hr : 0 < r) :
    HasDerivAt (fun s => radial C p α s t) (C * r ^ (α - 1)) r := by
  have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hr.ne')).const_mul (C / α)
  convert! h.sub_const (C / α * (eta * (-t) ^ (α / p))) using 1
  · ext s
    simp [radial]
    ring
  · field_simp [ha]

theorem radial_second (C p t : ℝ) {α r : ℝ} (ha : α ≠ 0) (hr : 0 < r) :
    deriv (deriv (fun s => radial C p α s t)) r = C * (α - 1) * r ^ (α - 2) := by
  have he : deriv (fun s => radial C p α s t) =ᶠ[𝓝 r]
      (fun s => C * s ^ (α - 1)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact (radial_derivative C p ha hs).deriv
  rw [he.deriv_eq, ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hr.ne')).const_mul C).deriv]
  rw [show α - 1 - 1 = α - 2 by ring]
  ring

theorem radial_time (C p r : ℝ) {α t : ℝ} (hp : p ≠ 0) (ha : α ≠ 0)
    (ht : 0 < -t) :
    HasDerivAt (fun s => radial C p α r s) (C * eta / p * (-t) ^ (α / p - 1)) t := by
  have hd := ((hasDerivAt_neg t).rpow_const (p := α / p) (Or.inl ht.ne')).const_mul eta
  have h := hd.const_sub (r ^ α)
  have hh := h.const_mul (C / α)
  convert! hh using 1; field_simp [hp, ha]

private theorem contDiffAt_testSpatialGradient {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (hf : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1 (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    hf.fderiv_right (m := 1) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hcoords : ContDiffAt ℝ 1
      (fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z := by
    apply contDiffAt_pi.mpr
    intro i
    exact hfd.clm_apply contDiffAt_const
  change ContDiffAt ℝ 1
    (PParabolic.HilbertVec.ofVecL n ∘
      fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z
  exact ((PParabolic.HilbertVec.ofVecL n).contDiff.contDiffAt.comp z hcoords)

private theorem testSpatialGradient_profile_eq_radial {n : ℕ}
    (p α : ℝ) (hp : 0 < p) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) p α) (x, t) =
      PParabolic.Equation.Internal.radialSliceGradient
        (fun r => radial (coefficient n p α) p α r t) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (profile (n := n) p α) (x, t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ
      (fun y : PParabolic.Space n => radial (coefficient n p α) p α
        (PParabolic.spatialLength y) t) x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hf := (profile_contDiffAt_two (p := p) (α := α) (z := (x,t))
    hp hr ht).differentiableAt (by norm_num)
  rw [show (fun y : PParabolic.Space n => radial (coefficient n p α) p α
      (PParabolic.spatialLength y) t) = (profile (n := n) p α) ∘ e from rfl]
  rw [fderiv_comp x hf he.differentiableAt]
  have hederiv : fderiv ℝ e x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0 := by
    simp [e, DifferentiableAt.fderiv_prodMk]
  rw [hederiv]
  rfl

private theorem spaceTimeSpatialDivergence_eq_slice_local {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {x : PParabolic.Space n} {t : ℝ}
    (hF : ContDiffAt ℝ 1 F (x, t)) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x, t) =
      PParabolic.Equation.spatialDivergence (fun y : PParabolic.Space n => F (y, t)) x := by
  have hcomp (i : Fin n) :
      fderiv ℝ (fun y : PParabolic.Space n => F (y,t) i) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ (fun z : PParabolic.Space n × ℝ => F z i) (x,t)
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
    let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y,t)
    have he : HasFDerivAt e
        ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
      simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hFiCD : ContDiffAt ℝ 1
        (fun z : PParabolic.Space n × ℝ => F z i) (x,t) := by
      change ContDiffAt ℝ 1
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i ∘ F) (x,t)
      exact (((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).contDiff).contDiffAt.comp (x,t) hF)
    have hFi := hFiCD.differentiableAt (by norm_num : (1:ℕ∞ω) ≠ 0)
    rw [show (fun y : PParabolic.Space n => F (y,t) i) =
        (fun z : PParabolic.Space n × ℝ => F z i) ∘ e from rfl]
    rw [fderiv_comp x hFi he.differentiableAt]
    have hederiv : fderiv ℝ e x =
        (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0 := by
      simp [e, DifferentiableAt.fderiv_prodMk]
    rw [hederiv]
    rfl
  simp only [PParabolic.Equation.Internal.spaceTimeSpatialDivergence,
    PParabolic.Equation.spatialDivergence]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hcomp i).symm

private theorem testTimeDerivative_profile {n : ℕ} (p α : ℝ)
    (hp : 0 < p) (ha : 0 < α) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (profile (n := n) p α) (x,t) =
        coefficient n p α * eta / p * (-t) ^ (α / p - 1) := by
  change fderiv ℝ (profile (n := n) p α) (x,t) (0,1) = _
  let e : ℝ → PParabolic.Space n × ℝ := fun s => (x,s)
  have he : HasDerivAt e (0,1) t := by
    simpa [e] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hprof : ContDiffAt ℝ 2 (profile (n := n) p α) (x,t) :=
    profile_contDiffAt_two hp hr ht
  have hcomp := hprof.differentiableAt (by norm_num) |>.hasFDerivAt.comp_hasDerivAt t he
  have hslice : (fun s => profile (n := n) p α (x,s)) =
      (fun s => radial (coefficient n p α) p α (PParabolic.spatialLength x) s) := by
    funext s
    rfl
  calc
    fderiv ℝ (profile (n := n) p α) (x,t) (0,1) =
        deriv (fun s => profile (n := n) p α (x,s)) t := hcomp.deriv.symm
    _ = coefficient n p α * eta / p * (-t) ^ (α / p - 1) := by
      rw [hslice]
      exact (radial_time (coefficient n p α) p (PParabolic.spatialLength x)
        (by linarith) ha.ne' ht).deriv

private theorem profile_flux_divergence_eq_radial {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) {α l : ℝ} (hl : 0 < l)
    {x : PParabolic.Space n} {t : ℝ}
    (hz : (x,t) ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (profile (n := n) p.val α) y)) (x,t) =
      PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => radial (coefficient n p.val α) p.val α r t) y)) x := by
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux p
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) p.val α) y)
  rcases hz with ⟨ht0, hcurve, _⟩
  have hr : 0 < PParabolic.spatialLength x := by
    by_contra h
    have hz0 : PParabolic.spatialLength x = 0 :=
      le_antisymm (le_of_not_gt h) (Real.sqrt_nonneg _)
    rw [hz0, Real.zero_rpow (ne_of_gt hl)] at hcurve
    linarith
  have hprof : ContDiffAt ℝ 2 (profile (n := n) p.val α) (x,t) :=
    profile_contDiffAt_two (by linarith) hr ht0
  have hgrad : ContDiffAt ℝ 1
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) p.val α)) (x,t) := contDiffAt_testSpatialGradient hprof
  have hF : ContDiffAt ℝ 1 F (x,t) := by
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux p ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (profile (n := n) p.val α)) (x,t)
    exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp).contDiffAt
      |>.comp (x,t) hgrad
  have hjoint := spaceTimeSpatialDivergence_eq_slice_local hF
  have hlength : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength y) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,
      PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hnear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      0 < PParabolic.spatialLength y :=
    hlength.continuousAt.eventually (Ioi_mem_nhds hr)
  have hcoordinate (i : Fin n) :
      (fun y : PParabolic.Space n => F (y,t) i) =ᶠ[𝓝 x]
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => radial (coefficient n p.val α) p.val α r t) y) i) := by
    filter_upwards [hnear] with y hy
    simp only [F]
    rw [testSpatialGradient_profile_eq_radial p.val α (by linarith) hy ht0]
  have hslice :
      PParabolic.Equation.spatialDivergence (fun y => F (y,t)) x =
        PParabolic.Equation.spatialDivergence
          (fun y => PParabolic.Equation.pFlux p
            (PParabolic.Equation.Internal.radialSliceGradient
              (fun r => radial (coefficient n p.val α) p.val α r t) y)) x := by
    unfold PParabolic.Equation.spatialDivergence
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hcoordinate i).fderiv_eq
  change PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x,t) = _
  rw [hjoint]
  exact hslice

private theorem profile_spatial_divergence {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val ≤ n) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) :
    PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => radial (coefficient n p.val α) p.val α r t) y)) x =
      coefficient n p.val α *
        (coefficient n p.val α ^ (p.val - 2) * denominator n p.val α) *
          PParabolic.spatialLength x ^ (α * (p.val - 1) - p.val) := by
  let C := coefficient n p.val α
  let r := PParabolic.spatialLength x
  let f : ℝ → ℝ := fun s => radial C p.val α s t
  have hC := (coefficient_bounds hp hpn ha ha1).1
  have hrR : r ≠ 0 := ne_of_gt hr
  have hradC1 : ContDiffAt ℝ 1 f r := by
    change ContDiffAt ℝ 1 (fun s => C / α * (s ^ α - eta * (-t) ^ (α / p.val))) r
    exact contDiffAt_const.mul
      ((Real.contDiffAt_rpow_const (n := 1) (Or.inl hr.ne')).sub contDiffAt_const)
  have hgrad : deriv f r = C * r ^ (α - 1) :=
    (radial_derivative C p.val ha.ne' hr).deriv
  have hsecond : deriv (deriv f) r = C * (α - 1) * r ^ (α - 2) :=
    radial_second C p.val t ha.ne' hr
  have hderivEvent : deriv f =ᶠ[𝓝 r] (fun s => C * s ^ (α - 1)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact (radial_derivative C p.val ha.ne' hs).deriv
  have h2base : HasDerivAt (fun s => C * s ^ (α - 1))
      (C * (α - 1) * r ^ (α - 2)) r := by
    convert! (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hr.ne')).const_mul C using 1
    · rw [show α - 1 - 1 = α - 2 by ring]
      ring
  have h2' : HasDerivAt (deriv f) (C * (α - 1) * r ^ (α - 2)) r :=
    h2base.congr_of_eventuallyEq hderivEvent
  have h2 : HasDerivAt (deriv f) (deriv (deriv f) r) r := by
    simpa only [hsecond] using h2'
  have hgradpos : 0 < deriv f r := by
    rw [hgrad]
    exact mul_pos hC (Real.rpow_pos_of_pos hr _)
  have hdiv := PParabolic.Equation.spatialDivergence_pFlux_radial_local p
    hradC1 hr h2 (ne_of_gt hgradpos)
  have hpow : r ^ (α - 1) = r * r ^ (α - 2) := by
    calc
      r ^ (α - 1) = r ^ (1 + (α - 2)) := by congr 1; ring
      _ = r ^ (1 : ℝ) * r ^ (α - 2) := Real.rpow_add hr _ _
      _ = r * r ^ (α - 2) := by rw [Real.rpow_one]
  have hcancel : C * (r * r ^ (α - 2)) / r = C * r ^ (α - 2) := by
    rw [div_eq_mul_inv]
    calc
      C * (r * r ^ (α - 2)) * r⁻¹ =
          C * r ^ (α - 2) * (r * r⁻¹) := by ring
      _ = C * r ^ (α - 2) := by rw [mul_inv_cancel₀ hrR]; ring
  have hins : (p.val - 1) * deriv (deriv f) r +
      (((n : ℝ) - 1) * deriv f r) / r =
        C * denominator n p.val α * r ^ (α - 2) := by
    rw [hgrad, hsecond, hpow]
    dsimp [denominator]
    rw [mul_div_assoc, hcancel]
    ring
  have hpowC : |deriv f r| ^ (p.val - 2) =
      C ^ (p.val - 2) * r ^ ((α - 1) * (p.val - 2)) := by
    rw [abs_of_pos hgradpos, hgrad]
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  rw [hdiv]
  change |deriv f r| ^ (p.val - 2) *
      ((p.val - 1) * deriv (deriv f) r + (((n : ℝ) - 1) * deriv f r) / r) =
    C * (C ^ (p.val - 2) * denominator n p.val α) *
      r ^ (α * (p.val - 1) - p.val)
  rw [hins, hpowC]
  calc
    _ = C * (C ^ (p.val - 2) * denominator n p.val α) *
        (r ^ ((α - 1) * (p.val - 2)) * r ^ (α - 2)) := by ring
    _ = C * (C ^ (p.val - 2) * denominator n p.val α) *
        r ^ (((α - 1) * (p.val - 2)) + (α - 2)) := by rw [← Real.rpow_add hr]
    _ = C * (C ^ (p.val - 2) * denominator n p.val α) *
        r ^ (α * (p.val - 1) - p.val) := by congr 1; congr 1; ring

private theorem cusp_point_geometry {n : ℕ} {p l : ℝ} (_hp : 0 < p) (hl : 0 < l)
    (hlp : p ≤ l) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    0 < PParabolic.spatialLength z.1 ∧ PParabolic.spatialLength z.1 < 1 ∧
      -z.2 < PParabolic.spatialLength z.1 ^ p := by
  rcases hz with ⟨ht, hcurve, hside⟩
  have hcurve' : -z.2 < PParabolic.spatialLength z.1 ^ l := by
    simpa only [one_mul] using hcurve
  have hside' : PParabolic.spatialLength z.1 ^ l < 1 := by
    simpa only [one_mul] using hside
  have hr : 0 < PParabolic.spatialLength z.1 := by
    by_contra h
    have hzero : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt h) (Real.sqrt_nonneg _)
    rw [hzero, Real.zero_rpow hl.ne'] at hcurve
    linarith
  have hr1 : PParabolic.spatialLength z.1 < 1 := by
    by_contra h
    have hone : 1 ≤ PParabolic.spatialLength z.1 := le_of_not_gt h
    have hpow : 1 ≤ PParabolic.spatialLength z.1 ^ l := Real.one_le_rpow hone hl.le
    nlinarith [hside', hpow]
  have hplpow : PParabolic.spatialLength z.1 ^ l ≤
      PParabolic.spatialLength z.1 ^ p :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1.le hlp
  exact ⟨hr, hr1, hcurve'.trans_le hplpow⟩

/-- Strict interior bounds for the endpoint profile on the open cusp. -/
theorem profile_strict_two_sided_on_cusp {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val ≤ n)
    {l α : ℝ} (hl : 0 < l) (hlp : p.val ≤ l) (ha : 0 < α) (ha1 : α ≤ 1)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    (1 - eta) * (coefficient n p.val α / α) *
        PParabolic.spatialLength z.1 ^ α < profile (n := n) p.val α z ∧
      profile (n := n) p.val α z <
        (coefficient n p.val α / α) * PParabolic.spatialLength z.1 ^ α := by
  obtain ⟨hr, _, htr⟩ := cusp_point_geometry (by linarith) hl hlp hz
  rcases hz with ⟨ht, _, _⟩
  have hp0 : 0 < p.val := by linarith
  have hcoef : 0 < coefficient n p.val α / α :=
    div_pos (coefficient_bounds hp hpn ha ha1).1 ha
  have heta : 0 < eta := by norm_num [eta]
  have hexp : 0 < α / p.val := div_pos ha hp0
  have hpowt : (-z.2) ^ (α / p.val) <
      PParabolic.spatialLength z.1 ^ α := by
    calc
      _ < (PParabolic.spatialLength z.1 ^ p.val) ^ (α / p.val) :=
        Real.rpow_lt_rpow (le_of_lt ht) htr hexp
      _ = PParabolic.spatialLength z.1 ^ α := by
        rw [← Real.rpow_mul (le_of_lt hr)]
        congr 1
        field_simp
  constructor
  · have hscaled := mul_lt_mul_of_pos_left hpowt
      (mul_pos heta hcoef)
    dsimp [profile, radial, eta]
    nlinarith [hscaled]
  · have htimepow : 0 < (-z.2) ^ (α / p.val) := Real.rpow_pos_of_pos ht _
    have htime : 0 < eta * (coefficient n p.val α / α) *
        (-z.2) ^ (α / p.val) := mul_pos (mul_pos heta hcoef) htimepow
    dsimp [profile, radial, eta] at htime ⊢
    linarith

theorem profile_residual_positive {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val ≤ n)
    {l α : ℝ} (hl : 0 < l) (hlp : p.val ≤ l) (ha : 0 < α) (ha1 : α ≤ 1)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    0 < PParabolic.Equation.classicalResidual (p := p) (profile (n := n) p.val α) z := by
  obtain ⟨hr, hr1, htr⟩ := cusp_point_geometry (by linarith) hl hlp hz
  have ht : 0 < -z.2 := by rcases hz with ⟨h,_,_⟩; exact h
  have htime := testTimeDerivative_profile p.val α (by linarith) ha hr ht
  have hdiv := profile_flux_divergence_eq_radial p hp (α := α) (l := l) hl hz
  have hrad := profile_spatial_divergence p hp hpn ha ha1 (t := z.2) hr
  have hbalance := coefficient_balance (n := n) hp hpn ha ha1
  have hexp : α / p.val - 1 < 0 := by
    rw [sub_neg, div_lt_one (by linarith)]
    linarith
  have hpowt := Real.rpow_lt_rpow_of_neg ht htr hexp
  rw [← Real.rpow_mul hr.le] at hpowt
  have hmul : p.val * (α / p.val - 1) = α - p.val := by field_simp
  rw [hmul] at hpowt
  have hpowr : PParabolic.spatialLength z.1 ^ (α * (p.val - 1) - p.val) ≤
      PParabolic.spatialLength z.1 ^ (α - p.val) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by nlinarith [ha, hp])
  have hp0 : 0 < p.val := by linarith
  have hfactor : 0 < coefficient n p.val α * eta / p.val :=
    div_pos (mul_pos (coefficient_bounds hp hpn ha ha1).1 (by norm_num [eta])) hp0
  rw [PParabolic.Equation.classicalResidual, htime, hdiv, hrad, hbalance]
  have hcompare := hpowr.trans_lt hpowt
  have hscaled := mul_lt_mul_of_pos_left hcompare hfactor
  have hfactor_eq : coefficient n p.val α * eta / p.val =
      coefficient n p.val α * (eta / p.val) := by ring
  rw [hfactor_eq]
  have hscaled' : coefficient n p.val α * (eta / p.val) *
        PParabolic.spatialLength z.1 ^ (α * (p.val - 1) - p.val) <
      coefficient n p.val α * (eta / p.val) * (-z.2) ^ (α / p.val - 1) := by
    calc
      _ = coefficient n p.val α * eta / p.val *
          PParabolic.spatialLength z.1 ^ (α * (p.val - 1) - p.val) := by ring
      _ < coefficient n p.val α * eta / p.val * (-z.2) ^ (α / p.val - 1) := hscaled
      _ = _ := by ring
  clear hscaled hfactor_eq hfactor hcompare hpowr hpowt hmul hexp
  have hscaled' := hscaled'
  dsimp [eta] at hscaled' ⊢
  linarith [hscaled']

theorem profile_two_sided_on_cusp {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val ≤ n)
    {l α : ℝ} (hl : 0 < l) (hlp : p.val ≤ l) (ha : 0 < α) (ha1 : α ≤ 1)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    0 < profile (n := n) p.val α z ∧
      (1 - eta) * (coefficient n p.val α / α) *
          PParabolic.spatialLength z.1 ^ α ≤ profile (n := n) p.val α z ∧
      profile (n := n) p.val α z ≤
        (coefficient n p.val α / α) * PParabolic.spatialLength z.1 ^ α := by
  have hstrict := profile_strict_two_sided_on_cusp (by assumption) p hp hpn
    hl hlp ha ha1 hz
  have hcoef : 0 < coefficient n p.val α / α :=
    div_pos (coefficient_bounds hp hpn ha ha1).1 ha
  have hr := (cusp_point_geometry (by linarith) hl hlp hz).1
  have hfloor : 0 < (1 - eta) * (coefficient n p.val α / α) *
      PParabolic.spatialLength z.1 ^ α := by
    exact mul_pos (mul_pos (by norm_num [eta]) hcoef)
      (Real.rpow_pos_of_pos hr _)
  exact ⟨hfloor.trans hstrict.1, hstrict.1.le, hstrict.2.le⟩

private theorem profile_superparabolic {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val ≤ n)
    {l α : ℝ} (hl : 0 < l) (hlp : p.val ≤ l) (ha : 0 < α) (ha1 : α ≤ 1) :
    PParabolic.IsSuperparabolic p
      (PParabolic.Examples.cuspDomain (n := n) l 1)
      (fun z => (profile (n := n) p.val α z : EReal)) := by
  let Θ := PParabolic.Examples.cuspDomain (n := n) l 1
  let f : PParabolic.Space n × ℝ → ℝ := profile (n := n) p.val α
  obtain ⟨hopen, _, _, _, _⟩ :=
    PParabolic.Examples.sodaCan_geometry_all_parameters hn l 1 hl (by norm_num)
  have hradius_pos {z : PParabolic.Space n × ℝ} (hz : z ∈ Θ) :
      0 < PParabolic.spatialLength z.1 := by
    exact (cusp_point_geometry (by linarith) hl hlp hz).1
  have hcontinuous : Continuous f := profile_continuous (by linarith) ha
  have hregular : ∀ z ∈ Θ, ContDiffAt ℝ 1 f z := by
    intro z hz
    exact (profile_contDiffAt_two (by linarith) (hradius_pos hz)
      (by rcases hz with ⟨h,_,_⟩; exact h)).of_le (by norm_num)
  have hflux : ∀ z ∈ Θ, ContDiffAt ℝ 1
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f y)) z := by
    intro z hz
    have hprofile2 : ContDiffAt ℝ 2 f z := by
      change ContDiffAt ℝ 2 (profile (n := n) p.val α) z
      exact profile_contDiffAt_two (p := p.val) (α := α) (z := z)
        (by linarith) (hradius_pos hz) (by rcases hz with ⟨h,_,_⟩; exact h)
    have hgrad := contDiffAt_testSpatialGradient hprofile2
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux p ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z
    exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp).contDiffAt
      |>.comp z hgrad
  have hsign : ∀ᵐ z ∂volume.restrict Θ,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux p
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x, z.2)) i)
            z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hopen.measurableSet).2
    filter_upwards with z
    intro hz
    have hres := profile_residual_positive hn p hp hpn hl hlp ha ha1 hz
    rw [PParabolic.Equation.classicalResidual] at hres
    rw [spaceTimeSpatialDivergence_eq_slice_local (hflux z hz)] at hres
    exact (show 0 ≤ _ from hres.le)
  have hweakWith := PParabolic.Equation.smooth_to_weak_supersolution
    p Θ hopen f hregular hflux hsign
  have hweak : PParabolic.IsWeakSupersolution p Θ f :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p Θ hopen f).mpr
      ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f, hweakWith⟩
  exact PParabolic.Manuscript.SodaCan.Prerequisites.continuous_weak_supersolution_is_superparabolic
    hn p Θ hopen f hcontinuous.continuousOn hweak

def familyExponent (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
private theorem endpoint_barrier_family_with_positive_witness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val ≤ n)
    (l : ℝ) (hl : 0 < l) (hlp : p.val ≤ l) :
    PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p
      (PParabolic.Examples.cuspDomain (n := n) l 1) 0
      (fun j z => (profile (n := n) p.val (familyExponent j) z : EReal)) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, 1 ≤ j ∧
      ∀ ξ ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l 1),
        1 / (k : ℝ) ≤ Real.sqrt
          (PParabolic.spatialLength ξ.1 ^ 2 + ξ.2 ^ 2) →
        (k : EReal) ≤ Filter.liminf
          (fun z => (profile (n := n) p.val (familyExponent j) z : EReal))
          (𝓝[PParabolic.Examples.cuspDomain (n := n) l 1] ξ)) := by
  let Θ := PParabolic.Examples.cuspDomain (n := n) l 1
  have hp0 : 0 < p.val := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by
    have hn' : 1 < n := by omega
    have hn'' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn'
    linarith
  have heta : 0 < eta := by norm_num [eta]
  let c0 : ℝ := (eta / (p.val * ((n : ℝ) - 1))) ^ (1 / (p.val - 2))
  have hc0 : 0 < c0 := by
    dsimp [c0]
    exact Real.rpow_pos_of_pos (div_pos heta (mul_pos hp0 hn1)) _
  have hfamily :
      (∀ j, (∀ z ∈ Θ, 0 < (profile (n := n) p.val (familyExponent j) z : EReal)) ∧
        PParabolic.IsSuperparabolic p Θ
          (fun z => (profile (n := n) p.val (familyExponent j) z : EReal)) ∧
        Tendsto (fun z => (profile (n := n) p.val (familyExponent j) z : EReal))
          (𝓝[Θ] (0 : PParabolic.Space n × ℝ)) (𝓝 0)) := by
    intro j
    have hα : 0 < familyExponent j := by
      dsimp [familyExponent]
      positivity
    have hα1 : familyExponent j ≤ 1 := by
      dsimp [familyExponent]
      have hj : (1 : ℝ) ≤ (j + 1 : ℝ) := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j))
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hj
      simpa using h
    have hpositive : ∀ z ∈ Θ,
        0 < (profile (n := n) p.val (familyExponent j) z : EReal) := by
      intro z hz
      have hstrict := profile_strict_two_sided_on_cusp
        hn p hp hpn hl hlp hα hα1 hz
      have hcoef : 0 < coefficient n p.val (familyExponent j) / familyExponent j :=
        div_pos (coefficient_bounds hp hpn hα hα1).1 hα
      have hr := (cusp_point_geometry (by linarith) hl hlp hz).1
      have hfloor : 0 < (1 - eta) *
          (coefficient n p.val (familyExponent j) / familyExponent j) *
            PParabolic.spatialLength z.1 ^ familyExponent j := by
        exact mul_pos (mul_pos (by norm_num [eta]) hcoef)
          (Real.rpow_pos_of_pos hr _)
      exact EReal.coe_pos.mpr
        (hfloor.trans hstrict.1)
    have hsuper := profile_superparabolic hn p hp hpn hl hlp hα hα1
    have hrealTendsto :
        Tendsto (profile (n := n) p.val (familyExponent j))
          (𝓝[Θ] (0 : PParabolic.Space n × ℝ)) (𝓝 0) := by
      have hcontAt : ContinuousAt (profile (n := n) p.val (familyExponent j))
          (0 : PParabolic.Space n × ℝ) :=
        (profile_continuous (n := n) hp0 hα).continuousAt
      have hcont := hcontAt.tendsto
      have hwithin := hcont.mono_left
        (nhdsWithin_le_nhds : 𝓝[Θ] (0 : PParabolic.Space n × ℝ) ≤ 𝓝 0)
      simpa only [profile_zero (n := n) hp0 hα] using hwithin
    have hErealTendsto := EReal.tendsto_coe.mpr hrealTendsto
    exact ⟨hpositive, hsuper, hErealTendsto⟩
  have hboundary : ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, 1 ≤ j ∧
      ∀ ξ ∈ frontier Θ,
        1 / (k : ℝ) ≤ Real.sqrt
          (PParabolic.spatialLength ξ.1 ^ 2 + ξ.2 ^ 2) →
        (k : EReal) ≤ Filter.liminf
          (fun z => (profile (n := n) p.val (familyExponent j) z : EReal))
          (𝓝[Θ] ξ) := by
    intro k hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hk)
    have hkR1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    let threshold : ℝ := max
      (4 * (k : ℝ) / (c0 * Real.exp (-1))) (2 * (k : ℝ))
    have hthreshold : 0 < threshold := by
      dsimp [threshold]
      exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
    obtain ⟨j, hj⟩ := exists_nat_gt threshold
    have hjR : threshold < (j : ℝ) := by exact_mod_cast hj
    have hjfirst : 4 * (k : ℝ) / (c0 * Real.exp (-1)) < (j : ℝ) :=
      (le_max_left _ _).trans_lt hjR
    have hjsecond : 2 * (k : ℝ) < (j : ℝ) :=
      (le_max_right _ _).trans_lt hjR
    have hα : 0 < familyExponent j := by
      dsimp [familyExponent]
      positivity
    have hαlt1 : familyExponent j < 1 := by
      dsimp [familyExponent]
      apply (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 1)).2
      have hj' : (1 : ℝ) ≤ j := by
        have hk2 : (2 : ℝ) ≤ 2 * (k : ℝ) := by nlinarith [hkR1]
        have hjgt : (2 : ℝ) < j := lt_of_le_of_lt hk2 hjsecond
        linarith
      linarith
    have hα1 : familyExponent j ≤ 1 := hαlt1.le
    have hαsmall : familyExponent j < c0 * Real.exp (-1) / (4 * (k : ℝ)) := by
      dsimp [familyExponent]
      apply (div_lt_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)
        (by positivity : 0 < 4 * (k : ℝ))).2
      have hfirst := (div_lt_iff₀ (mul_pos hc0 (Real.exp_pos (-1)))).1 hjfirst
      nlinarith
    have hαlogsmall : familyExponent j < 1 / (2 * (k : ℝ)) := by
      dsimp [familyExponent]
      apply (div_lt_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)
        (by positivity : 0 < 2 * (k : ℝ))).2
      nlinarith [hjsecond]
    refine ⟨j, ?_, ?_⟩
    · have hjRpos : (0 : ℝ) < (j : ℝ) := hthreshold.trans hjR
      exact_mod_cast hjRpos
    · intro ξ hξ hdist
      have hξne : ξ ≠ (0 : PParabolic.Space n × ℝ) := by
        intro heq
        subst ξ
        have hlen0 : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
          rw [PParabolic.Analysis.spatialLength_eq_norm]
          simp
        simp [hlen0] at hdist
        omega
      have hfaces := PParabolic.Examples.cuspDomain_frontier_faces_all_parameters
        hn l 1 hl (by norm_num) ξ hξ
      have hrξ : 0 < PParabolic.spatialLength ξ.1 := by
        by_contra hnot
        have hrzero : PParabolic.spatialLength ξ.1 = 0 :=
          le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
        exact hξne (hfaces.2 hrzero)
      obtain ⟨_, _, _, hclosure, _⟩ :=
        PParabolic.Examples.sodaCan_geometry_all_parameters hn l 1 hl (by norm_num)
      have hξclosure := hclosure ξ (frontier_subset_closure hξ)
      have hrξ1 : PParabolic.spatialLength ξ.1 ≤ 1 := hξclosure.2.2
      have hlpow : PParabolic.spatialLength ξ.1 ^ l ≤
          PParabolic.spatialLength ξ.1 ^ p.val :=
        Real.rpow_le_rpow_of_exponent_ge hrξ hrξ1 hlp
      have htp : -ξ.2 ≤ PParabolic.spatialLength ξ.1 ^ p.val := by
        have hcurve : -ξ.2 ≤ PParabolic.spatialLength ξ.1 ^ l := by
          simpa only [one_mul] using hξclosure.2.1
        exact hcurve.trans hlpow
      have hrpowp1 : PParabolic.spatialLength ξ.1 ^ p.val ≤
          PParabolic.spatialLength ξ.1 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (x := PParabolic.spatialLength ξ.1)
          hrξ hrξ1 (by linarith)
      rw [Real.rpow_one] at hrpowp1
      have htime : |ξ.2| ≤ PParabolic.spatialLength ξ.1 := by
        rw [abs_of_nonpos (by linarith [hξclosure.1] : ξ.2 ≤ 0)]
        exact htp.trans hrpowp1
      have htimeSquared : ξ.2 ^ 2 ≤ PParabolic.spatialLength ξ.1 ^ 2 := by
        have hsq := (sq_le_sq₀ (abs_nonneg ξ.2) hrξ.le).mpr htime
        simpa [sq_abs] using hsq
      have hradnorm : PParabolic.spatialLength ξ.1 ^ 2 + ξ.2 ^ 2 ≤
          2 * PParabolic.spatialLength ξ.1 ^ 2 := by
        nlinarith [htimeSquared]
      have hdistUpper :
          Real.sqrt (PParabolic.spatialLength ξ.1 ^ 2 + ξ.2 ^ 2) ≤
            Real.sqrt 2 * PParabolic.spatialLength ξ.1 := by
        apply (sq_le_sq₀ (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) hrξ.le)).mp
        have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [Real.sq_sqrt (by positivity), mul_pow, hsqrt2]
        exact hradnorm
      have hdist' : 1 / (k : ℝ) ≤
          Real.sqrt (PParabolic.spatialLength ξ.1 ^ 2 + ξ.2 ^ 2) := by
        simpa using hdist
      have hrξlower : 1 / ((k : ℝ) * Real.sqrt 2) ≤
          PParabolic.spatialLength ξ.1 := by
        have htmp := hdist'.trans hdistUpper
        have hmul := (div_le_iff₀ hkR).1 htmp
        apply (div_le_iff₀ (mul_pos hkR (Real.sqrt_pos.2 (by norm_num)))).2
        nlinarith [hmul]
      have hbase : 0 < 1 / ((k : ℝ) * Real.sqrt 2) := by positivity
      have hb : 0 < (k : ℝ) * Real.sqrt 2 := mul_pos hkR (Real.sqrt_pos.2 (by norm_num))
      have hsqrt2le : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hbUpper : (k : ℝ) * Real.sqrt 2 ≤ 2 * (k : ℝ) := by
        calc
          (k : ℝ) * Real.sqrt 2 ≤ (k : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hsqrt2le hkR.le
          _ = 2 * (k : ℝ) := by ring
      have hlogUpper : Real.log ((k : ℝ) * Real.sqrt 2) ≤ 2 * (k : ℝ) := by
        have hlog := Real.add_one_le_exp (Real.log ((k : ℝ) * Real.sqrt 2))
        rw [Real.exp_log hb] at hlog
        linarith [hbUpper]
      have hαlog : familyExponent j * Real.log ((k : ℝ) * Real.sqrt 2) ≤ 1 := by
        calc
          _ ≤ familyExponent j * (2 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogUpper hα.le
          _ ≤ 1 := by
            have hprod := (lt_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))).1 hαlogsmall
            nlinarith
      have hlogInv : Real.log (1 / ((k : ℝ) * Real.sqrt 2)) =
          -Real.log ((k : ℝ) * Real.sqrt 2) := by
        rw [show 1 / ((k : ℝ) * Real.sqrt 2) =
          ((k : ℝ) * Real.sqrt 2)⁻¹ by field_simp, Real.log_inv]
      have hpowerExp : Real.exp (-1) ≤
          (1 / ((k : ℝ) * Real.sqrt 2)) ^ familyExponent j := by
        rw [Real.rpow_def_of_pos hbase, hlogInv]
        apply Real.exp_le_exp.mpr
        nlinarith [hαlog]
      have hscale : (k : ℝ) < c0 / (2 * familyExponent j) * Real.exp (-1) := by
        have hprod := (lt_div_iff₀ (by positivity : 0 < 4 * (k : ℝ))).1 hαsmall
        have hscale' : (k : ℝ) <
            (c0 * Real.exp (-1)) / (2 * familyExponent j) := by
          apply (lt_div_iff₀ (by positivity : 0 < 2 * familyExponent j)).2
          nlinarith [hprod]
        convert hscale' using 1; field_simp
      have hC : c0 ≤ coefficient n p.val (familyExponent j) :=
        (coefficient_bounds hp hpn hα hα1).2
      have hcoeff : c0 / (2 * familyExponent j) ≤
          (1 - eta) * (coefficient n p.val (familyExponent j) / familyExponent j) := by
        calc
          c0 / (2 * familyExponent j) ≤
              coefficient n p.val (familyExponent j) / (2 * familyExponent j) :=
            div_le_div_of_nonneg_right hC (by positivity)
          _ = (1 - eta) *
              (coefficient n p.val (familyExponent j) / familyExponent j) := by
            dsimp [eta]
            ring
      have htimeAt : 0 ≤ -ξ.2 := by linarith [hξclosure.1]
      have hcurveAt : -ξ.2 ≤ PParabolic.spatialLength ξ.1 ^ p.val := htp
      have hradialBounds := radial_bounds
        (coefficient_bounds hp hpn hα hα1).1 hp0 hα hrξ.le htimeAt hcurveAt
      have hprofileAtLower : c0 / (2 * familyExponent j) *
          (1 / ((k : ℝ) * Real.sqrt 2)) ^ familyExponent j ≤
          profile (n := n) p.val (familyExponent j) ξ := by
        calc
          _ ≤ c0 / (2 * familyExponent j) *
              PParabolic.spatialLength ξ.1 ^ familyExponent j :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hbase.le hrξlower hα.le) (by positivity)
          _ ≤ (1 - eta) *
              (coefficient n p.val (familyExponent j) / familyExponent j) *
                PParabolic.spatialLength ξ.1 ^ familyExponent j :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hrξ.le _)
          _ ≤ profile (n := n) p.val (familyExponent j) ξ := by
            simpa [profile] using hradialBounds.1
      have hprofileAt : (k : ℝ) < profile (n := n) p.val (familyExponent j) ξ := by
        calc
          (k : ℝ) < c0 / (2 * familyExponent j) * Real.exp (-1) := hscale
          _ ≤ c0 / (2 * familyExponent j) *
              (1 / ((k : ℝ) * Real.sqrt 2)) ^ familyExponent j :=
            mul_le_mul_of_nonneg_left hpowerExp (by positivity)
          _ ≤ profile (n := n) p.val (familyExponent j) ξ := hprofileAtLower
      have hprofileCont : Continuous (profile (n := n) p.val (familyExponent j)) :=
        profile_continuous (by linarith) hα
      have hprofileNear : ∀ᶠ z in 𝓝[Θ] ξ,
          (k : ℝ) < profile (n := n) p.val (familyExponent j) z :=
        (hprofileCont.continuousAt.eventually (Ioi_mem_nhds hprofileAt)).filter_mono
          (nhdsWithin_le_nhds : 𝓝[Θ] ξ ≤ 𝓝 ξ)
      have heventual : ∀ᶠ z in 𝓝[Θ] ξ,
          (k : ℝ) ≤ profile (n := n) p.val (familyExponent j) z :=
        hprofileNear.mono (fun _ hz => le_of_lt hz)
      have hErealEventual : ∀ᶠ z in 𝓝[Θ] ξ,
          (k : EReal) ≤
            (profile (n := n) p.val (familyExponent j) z : EReal) :=
        heventual.mono (fun z hz => EReal.coe_le_coe hz)
      have hnebot : NeBot (𝓝[Θ] ξ) :=
        mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hξ)
      have hliminf : (k : EReal) ≤
          Filter.liminf
            (fun z => (profile (n := n) p.val (familyExponent j) z : EReal))
            (𝓝[Θ] ξ) := by
        letI := hnebot
        rw [← Filter.liminf_const
          (f := 𝓝[Θ] ξ) (b := (k : EReal))]
        exact Filter.liminf_le_liminf hErealEventual
      exact hliminf
  refine ⟨?_, hboundary⟩
  refine ⟨hfamily, ?_⟩
  intro k hk
  obtain ⟨j, _, hliminf⟩ := hboundary k hk
  exact ⟨j, by simpa using hliminf⟩

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
theorem endpoint_barrier_family {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val ≤ n)
    (l : ℝ) (hl : 0 < l) (hlp : p.val ≤ l) :
    PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p
      (PParabolic.Examples.cuspDomain (n := n) l 1) 0
      (fun j z => (profile (n := n) p.val (familyExponent j) z : EReal)) := by
  exact (endpoint_barrier_family_with_positive_witness hn p hp hpn l hl hlp).1

theorem endpoint_barrier_family_positive_tail {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val ≤ n)
    (l : ℝ) (hl : 0 < l) (hlp : p.val ≤ l) :
    PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p
      (PParabolic.Examples.cuspDomain (n := n) l 1) 0
      (fun j z => (profile (n := n) p.val (familyExponent (j + 1)) z : EReal)) := by
  have hsource := endpoint_barrier_family_with_positive_witness hn p hp hpn l hl hlp
  refine ⟨?_, ?_⟩
  · intro j
    exact hsource.1.1 (j + 1)
  · intro k hk
    obtain ⟨m, hm, hliminf⟩ := hsource.2 k hk
    refine ⟨m - 1, ?_⟩
    intro ξ hξ hdist
    have hindex : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hdist0 : 1 / (k : ℝ) ≤ Real.sqrt
        (PParabolic.spatialLength ξ.1 ^ 2 + ξ.2 ^ 2) := by
      simpa using hdist
    simpa [hindex] using hliminf ξ hξ hdist0

theorem regular_unit_of_exponent_le_shape {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val ≤ n)
    (l : ℝ) (hl : 0 < l) (hlp : p.val ≤ l) :
    PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l 1)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l 1 hl (by norm_num)).2.2.2.2⟩ := by
  have hfamily := endpoint_barrier_family_positive_tail hn p hp hpn l hl hlp
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn l 1 hl (by norm_num)
  exact PParabolic.Boundary.Regular.SodaCan.barrierFamily_implies_regular_all
    hn p (PParabolic.Examples.cuspDomain (n := n) l 1) hgeom.2.2.1 hgeom.1
      hgeom.2.1 0 hgeom.2.2.2.2 _ hfamily

theorem regular_all_heights_of_exponent_le_shape {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val ≤ n)
    (l θ : ℝ) (hl : 0 < l) (hlp : p.val ≤ l) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ hl hθ).2.2.2.2⟩ := by
  let Θ₁ := PParabolic.Examples.cuspDomain (n := n) l 1
  let Θθ := PParabolic.Examples.cuspDomain (n := n) l θ
  let b : ℝ := 1 / θ
  have hb : 0 < b := by dsimp [b]; exact one_div_pos.mpr hθ
  have hdomain : PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' Θ₁ = Θθ := by
    simpa [b, Θ₁, Θθ] using
      (cuspDomain_timeDilation_preimage (n := n) (l := l) (θ := θ) hθ)
  have hfrontθ : (0 : PParabolic.Space n × ℝ) ∈ frontier Θθ := by
    exact (PParabolic.Examples.sodaCan_geometry_all_parameters hn l θ hl hθ).2.2.2.2
  have hfront₁ : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ₁ := by
    exact (PParabolic.Examples.sodaCan_geometry_all_parameters hn l 1 hl (by norm_num)).2.2.2.2
  let ξ₁ : frontier Θ₁ := ⟨0, hfront₁⟩
  let ξθ : frontier Θθ := ⟨0, hfrontθ⟩
  have hdomainFront :
      ((0 : PParabolic.Space n × ℝ) ∈
          frontier (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' Θ₁)) =
        ((0 : PParabolic.Space n × ℝ) ∈ frontier Θθ) :=
    congrArg (fun U : Set (PParabolic.Space n × ℝ) =>
      (0 : PParabolic.Space n × ℝ) ∈ frontier U) hdomain
  let ξpre : frontier (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' Θ₁) :=
    ⟨0, hdomainFront.mpr hfrontθ⟩
  have hunit := regular_unit_of_exponent_le_shape hn p hp hpn l hl hlp
  have hunitLegacy :
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ₁ ξ₁ := by
    exact (PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn p Θ₁ ξ₁).mpr
      (by simpa [Θ₁, ξ₁] using hunit)
  have hpoint : PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph
      b hb Θ₁ ξpre = ξ₁ := by
    apply Subtype.ext
    simp [PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph,
      PParabolic.Equation.Analysis.frontierHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilationHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilation, ξpre, ξ₁]
  have hbase : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ₁
      (PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph b hb Θ₁ ξpre) := by
    rw [hpoint]
    exact hunitLegacy
  have htransport := PParabolic.Examples.SodaCan.isPerronRegular_spaceTimeDilation_iff
    hn p (by linarith : p.val ≠ 2) hb Θ₁ ξpre
  have hpre : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p
      (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' Θ₁) ξpre :=
    htransport.mpr hbase
  let regularAtOrigin : Set (PParabolic.Space n × ℝ) → Prop := fun U =>
    ∀ h0 : (0 : PParabolic.Space n × ℝ) ∈ frontier U,
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨0, h0⟩
  have hregularPre : regularAtOrigin
      (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' Θ₁) := by
    intro h0
    have hξeq : (⟨(0 : PParabolic.Space n × ℝ), h0⟩ :
        frontier (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' Θ₁)) = ξpre := by
      apply Subtype.ext
      rfl
    rw [hξeq]
    exact hpre
  have hregularθ : regularAtOrigin Θθ := hdomain ▸ hregularPre
  have htarget : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θθ ξθ := by
    exact hregularθ hfrontθ
  exact (PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn p Θθ ξθ).mp htarget

theorem classification_endpoint_application {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val = (n : ℝ)) (θ : ℝ) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) p.val θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn p.val θ (by linarith) hθ).2.2.2.2⟩ := by
  apply regular_all_heights_of_exponent_le_shape hn p hp ?_ p.val θ
    (by linarith) le_rfl hθ
  exact_mod_cast hpn.le

theorem bbgp15_p_eq_n_application {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val = (n : ℝ)) (l θ : ℝ)
    (hl : 0 < l) (hlp : p.val < l) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ hl hθ).2.2.2.2⟩ := by
  apply regular_all_heights_of_exponent_le_shape hn p hp ?_ l θ hl
    (le_of_lt hlp) hθ
  exact_mod_cast hpn.le

theorem endpoint_regular_unit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val ≤ n) :
    PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) p.val 1)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn p.val 1 (by linarith) (by norm_num)).2.2.2.2⟩ := by
  have hfamily := endpoint_barrier_family_positive_tail
    hn p hp hpn p.val (by linarith) le_rfl
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn p.val 1 (by linarith) (by norm_num)
  exact PParabolic.Boundary.Regular.SodaCan.barrierFamily_implies_regular_all
    hn p (PParabolic.Examples.cuspDomain (n := n) p.val 1) hgeom.2.2.1 hgeom.1
      hgeom.2.1 0 hgeom.2.2.2.2 _ hfamily


end DegenerateEndpoint

/-- Native regularity below the critical dimension in the strict region
`2 < p < n`, retained from the already accepted cusp characterization. -/
theorem degenerateAbove_regular_native {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < n)
    (l θ : ℝ) (hl : 0 < l) (hlp : p.val < l) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ hl hθ).2.2.2.2⟩ := by
  have hcriterion := PParabolic.Examples.cuspDomain_regular_iff
    hn p hp hpn l θ hl hθ
  have hzero := hcriterion
    ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l θ hl hθ).2.2.2.2⟩ rfl
  exact hzero.mpr (le_of_lt hlp)

end PParabolic.Examples.SodaCan

end

