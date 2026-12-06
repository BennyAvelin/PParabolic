/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Operator.PositiveRadiusRadialResidual
public import PParabolic.Equation.Operator.ClassicalResidual
public import PParabolic.Examples.SodaCan.Geometry
public import PParabolic.Examples.SodaCan.RegularityHeight
public import PParabolic.Manuscript.SodaCan.Comparison
public import PParabolic.Perron.Perron.SodaCanInterfaces
public import PParabolic.Boundary.Regular.BarrierCharacterization
import Mathlib.Tactic

/-!
SC4 providers for the source proof in arXiv:2610.06497v1, §§4–5.

The scalar parameter argument is adapted from the authorized donor commit
`e0a0e55b3934b70929110985784dc407477af8d3`, path
`formal/SodaCan/Irregularity/Parameters.lean`, declarations
`SodaCan.Irregularity.polynomial_bound` and
`SodaCan.Irregularity.parameters`. The donor argument is checked against
v1:544–567 and 611–628 at the same positive coefficient, superlinear power,
balancing identity and residual polynomial consumed below.

The power identity is adapted from donor commit
`e0a0e55b3934b70929110985784dc407477af8d3`, path
`formal/SodaCan/Irregularity/Profile.lean`, declaration
`SodaCan.Irregularity.phi_power_identity`, and checked against v1:599–622.
The positive-radius first and second radial derivatives and time derivative
are adapted from the same donor path, declarations `radial_derivative`,
`radial_second` and `radial_time`, and checked against v1:597–603.

The continuous boundary datum and its past-boundary trace are adapted from
donor commit `e0a0e55b3934b70929110985784dc407477af8d3`, path
`formal/SodaCan/Irregularity/Boundary.lean`, declarations `datum`,
`SodaCan.Irregularity.datum_continuous`, `datum_zero`, `datum_eq_profile`
and `past_boundary_limit`. The copied ambient formula is the local `datum`
definition at line 921; the adapted lower-envelope comparison at line 1216
also follows donor declaration `lowerPerron_le_profile`. The consumed
unit-height faces and trace are checked against v1:629–667.

The interior path and its profile limit are adapted from donor commit
`e0a0e55b3934b70929110985784dc407477af8d3`, path
`formal/SodaCan/Irregularity.lean`, declarations `curve_mem`,
`curve_tendsto`, `profile_on_curve` and `profile_curve_limit`. The path
formula and its strictly interior use are checked against v1:658–675.

Declaration map for the copied scalar and profile blocks at the same donor
commit: `formal/SodaCan/Irregularity/Parameters.lean` declarations `A`,
`nu`, `Parameters`, `polynomial_bound`, and `parameters`; `Profile.lean`
declarations `phi`, `radial`, `profile`, `radial_derivative`,
`radial_second`, `radial_time`, `profile_laplacian`, `phi_power_identity`,
and `profile_residual`; `Boundary.lean` declarations `datum`,
`datum_continuous`, `datum_zero`, `datum_eq_profile`,
`past_boundary_limit`, `lowerPerron_le_profile`, `phi_bounds`, and
`profile_bounds`; and `formal/SodaCan/Irregularity.lean` declarations `curve`,
`curve_radius`, `curve_mem`, `curve_tendsto`, `profile_on_curve`,
`profile_curve_limit`, and `origin_irregular_of_lt_p`. These correspond to
the adapted `radial_profile_divergence`, `profile_residual_formula`,
`profile_bounds`, `curve_mem`, `curve_tendsto`, `profile_on_approachCurve`,
and `origin_irregular_all_heights` blocks below. The native weak, potential,
comparison, and height interfaces consume these v1 arguments rather than
introducing donor assumptions.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace PParabolic.Examples.SodaCan

namespace Irregularity

/-- The positive coefficient of the negative radial p-Laplacian. -/
def A (n : ℕ) (p γ : ℝ) : ℝ := γ ^ (p - 1) * ((n : ℝ) - p - (p - 1) * γ)

/-- The superlinear exponent in the residual estimate. -/
def nu (p γ : ℝ) : ℝ := p - 1 + p / γ

/-- Scalar data for the source supersolution. The fields are numerical
consequences of `1 < p`, `p < n` and `0 < l < p`; this structure carries no
PDE or Perron assumptions. -/
structure Parameters (n : ℕ) (p l : ℝ) where
  gamma : ℝ
  delta : ℝ
  amplitude : ℝ
  gamma_pos : 0 < gamma
  gamma_lt_one : gamma < 1
  delta_pos : 0 < delta
  amplitude_pos : 0 < amplitude
  coefficient_pos : 0 < A n p gamma
  nu_gt_one : 1 < nu p gamma
  balance : delta - 1 = -p / l + delta * nu p gamma
  polynomial : ∀ y : ℝ, 0 ≤ y →
    0 ≤ amplitude * delta - (gamma / l) * y + A n p gamma * y ^ nu p gamma

/-- A superlinear power dominates a linear term above one explicit
threshold, so one constant controls the whole nonnegative half-line. -/
theorem polynomial_bound {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 1 < v) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 ≤ y → 0 ≤ c - a * y + b * y ^ v := by
  let Y := (a / b) ^ (1 / (v - 1))
  have hY : 0 < Y := Real.rpow_pos_of_pos (div_pos ha hb) _
  have hYpow : Y ^ (v - 1) = a / b := by
    dsimp [Y]
    rw [one_div, Real.rpow_inv_rpow (by positivity) (by linarith)]
  refine ⟨a * Y + 1, by positivity, fun y hy => ?_⟩
  by_cases hyY : y ≤ Y
  · have hm := mul_le_mul_of_nonneg_left hyY ha.le
    have hp := Real.rpow_nonneg hy v
    nlinarith [mul_nonneg hb.le hp]
  · have hy0 : 0 < y := hY.trans (lt_of_not_ge hyY)
    have hm := Real.rpow_le_rpow hY.le (le_of_not_ge hyY) (by linarith : 0 ≤ v - 1)
    rw [hYpow] at hm
    have hmul := (div_le_iff₀ hb).mp hm
    have hp : y ^ v = y ^ (v - 1) * y := by
      calc
        _ = y ^ ((v - 1) + 1) := by congr 1 <;> ring
        _ = _ := by rw [Real.rpow_add hy0, Real.rpow_one]
    rw [hp]
    nlinarith [mul_le_mul_of_nonneg_right hmul hy, mul_pos ha hY]

/-- Choose v1's small positive spatial exponent and balancing time exponent. -/
theorem parameters {n : ℕ} {p l : ℝ} (hp : 1 < p) (hpn : p < n)
    (hl : 0 < l) (hlp : l < p) : Nonempty (Parameters n p l) := by
  let b := ((n : ℝ) - p) / (p - 1)
  let gamma := min 1 (min b p) / 2
  have hp1 : 0 < p - 1 := by linarith
  have hb : 0 < b := div_pos (sub_pos.mpr hpn) hp1
  have hgamma : 0 < gamma := by dsimp [gamma]; positivity
  have hgamma1 : gamma < 1 := by
    have := min_le_left (1 : ℝ) (min b p)
    dsimp [gamma]
    linarith
  have hgammab : gamma < b := by
    have := (min_le_right (1 : ℝ) (min b p)).trans (min_le_left b p)
    dsimp [gamma]
    linarith
  have hgammap : gamma < p := by
    have := (min_le_right (1 : ℝ) (min b p)).trans (min_le_right b p)
    dsimp [gamma]
    linarith
  have hA : 0 < A n p gamma := by
    apply mul_pos (Real.rpow_pos_of_pos hgamma _)
    have := (lt_div_iff₀ hp1).mp hgammab
    linarith
  have hv : 1 < nu p gamma := by
    have hdiv := (one_lt_div hgamma).mpr hgammap
    dsimp [nu]
    linarith
  let delta := (p / l - 1) / (nu p gamma - 1)
  have hdelta : 0 < delta := div_pos
    (by have := (one_lt_div hl).mpr hlp; linarith) (by linarith)
  obtain ⟨c, hc, hpoly⟩ := polynomial_bound (div_pos hgamma hl) hA hv
  refine ⟨⟨gamma, delta, c / delta, hgamma, hgamma1, hdelta,
    div_pos hc hdelta, hA, hv, ?_, ?_⟩⟩
  · have he : delta * (nu p gamma - 1) = p / l - 1 :=
      div_mul_cancel₀ _ (by linarith)
    linear_combination -he
  · intro y hy
    simpa only [div_mul_cancel₀ _ hdelta.ne'] using hpoly y hy

/-- The source's radial-time power profile. -/
def phi (gamma l r t : ℝ) : ℝ := (-t) ^ (gamma / l) * r ^ (-gamma)

/-- The source's corrected comparison function. -/
def radial (gamma l delta L r t : ℝ) : ℝ :=
  phi gamma l r t - L * (-t) ^ delta

/-- The comparison function on space-time. -/
def profile {n : ℕ} (gamma l delta L : ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  radial gamma l delta L (PParabolic.spatialLength z.1) z.2

private theorem power_derivative_quotient (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => s ^ a) (a * r ^ a / r) r := by
  convert! Real.hasDerivAt_rpow_const (Or.inl hr.ne') using 1
  rw [Real.rpow_sub hr, Real.rpow_one]
  ring

private theorem twoPower_second (C D a b : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun s : ℝ => C * s ^ a + D * s ^ b)) r =
      (a * (a - 1) * (C * r ^ a) + b * (b - 1) * (D * r ^ b)) / r ^ 2 := by
  have he : deriv (fun s : ℝ => C * s ^ a + D * s ^ b) =ᶠ[𝓝 r]
      (fun s => C * (a * s ^ a / s) + D * (b * s ^ b / s)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact (((power_derivative_quotient a hs).const_mul C).add
      ((power_derivative_quotient b hs).const_mul D)).deriv
  have ha := (((power_derivative_quotient a hr).const_mul a).div
    (hasDerivAt_id r) hr.ne').const_mul C
  have hb := (((power_derivative_quotient b hr).const_mul b).div
    (hasDerivAt_id r) hr.ne').const_mul D
  have h := ha.add hb
  change HasDerivAt
    (fun s => C * (a * s ^ a / s) + D * (b * s ^ b / s)) _ r at h
  rw [he.deriv_eq, h.deriv]
  simp only [id_eq]
  field_simp

/-- The first radial derivative at positive radius. -/
theorem radial_derivative (gamma l delta L t : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => radial gamma l delta L s t)
      (-gamma * phi gamma l r t / r) r := by
  convert! ((power_derivative_quotient (-gamma) hr).const_mul
    ((-t) ^ (gamma / l))).sub_const (L * (-t) ^ delta) using 1
  dsimp [phi]
  ring

/-- The second radial derivative at positive radius. -/
theorem radial_second (gamma l delta L t : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun s => radial gamma l delta L s t)) r =
      gamma * (gamma + 1) * phi gamma l r t / r ^ 2 := by
  let C := (-t) ^ (gamma / l)
  let D := -L * (-t) ^ delta
  have he : (fun s => radial gamma l delta L s t) =
      (fun s => C * s ^ (-gamma) + D * s ^ (0 : ℝ)) := by
    funext s
    simp [C, D, radial, phi, Real.rpow_zero]
    ring_nf
  have h := twoPower_second C D (-gamma) 0 hr
  rw [he, h]
  dsimp [phi, C]
  have hr0 : r ^ (0 : ℝ) = 1 := Real.rpow_zero r
  rw [hr0]
  field_simp
  ring

/-- The time derivative of the radial profile. -/
theorem radial_time (gamma l delta L r : ℝ) {t : ℝ} (ht : 0 < -t) :
    HasDerivAt (fun s => radial gamma l delta L r s)
      (L * delta * (-t) ^ (delta - 1) -
        (gamma / l) * phi gamma l r t / (-t)) t := by
  have hf := ((power_derivative_quotient (gamma / l) ht).comp t
    (hasDerivAt_neg t)).mul_const (r ^ (-gamma))
  have hg := (((power_derivative_quotient delta ht).comp t
    (hasDerivAt_neg t))).const_mul L
  convert! hf.sub hg using 1
  dsimp [phi]
  rw [Real.rpow_sub ht, Real.rpow_one]
  field_simp [ne_of_gt ht]
  ring

/-- The radial slice is smooth to second order away from radius zero. -/
theorem radial_contDiffAt_two (gamma l delta L t : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ContDiffAt ℝ 2 (fun s => radial gamma l delta L s t) r := by
  have hpow : ContDiffAt ℝ 2 (fun s : ℝ => s ^ (-gamma)) r :=
    Real.contDiffAt_rpow_const (n := 2) (Or.inl hr.ne')
  change ContDiffAt ℝ 2
    (fun s => ((-t) ^ (gamma / l)) * s ^ (-gamma) - L * (-t) ^ delta) r
  exact (contDiffAt_const.mul hpow).sub contDiffAt_const

/-- The space-time profile is smooth near every point of positive radius. -/
theorem profile_contDiffAt_two {n : ℕ} (gamma l delta L : ℝ)
    {z : PParabolic.Space n × ℝ}
    (hr : 0 < PParabolic.spatialLength z.1) (ht : 0 < -z.2) :
    ContDiffAt ℝ 2 (profile (n := n) gamma l delta L) z := by
  have hxv : PParabolic.HilbertVec.ofVec z.1 ≠ 0 := by
    intro h
    have hz : PParabolic.spatialLength z.1 = 0 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, h, norm_zero]
    exact hr.ne' hz
  have hvec : ContDiffAt ℝ 2
      (fun w : PParabolic.Space n × ℝ =>
        PParabolic.HilbertVec.ofVec w.1) z :=
    ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
  have hlen : ContDiffAt ℝ 2
      (fun w : PParabolic.Space n × ℝ => PParabolic.spatialLength w.1) z := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hvec.norm ℝ hxv
  have htime : ContDiffAt ℝ 2 (fun w : PParabolic.Space n × ℝ => -w.2) z :=
    contDiffAt_snd.neg
  exact (htime.rpow_const_of_ne
      (p := gamma / l) ht.ne').mul
    (hlen.rpow_const_of_ne (p := -gamma) hr.ne') |>.sub
      (contDiffAt_const.mul (htime.rpow_const_of_ne
        (p := delta) ht.ne'))

/-- The source radial p-flux divergence of the irregularity profile. -/
theorem radial_profile_divergence {n : ℕ} (p : PParabolic.Exponent)
    {l : ℝ} (P : Parameters n p.val l) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : 0 < -t) :
    PParabolic.Equation.spatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.Internal.radialSliceGradient
          (fun r => radial P.gamma l P.delta P.amplitude r t) y)) x =
      -A n p.val P.gamma * PParabolic.spatialLength x ^ (-p.val) *
        phi P.gamma l (PParabolic.spatialLength x) t ^ (p.val - 1) := by
  let r := PParabolic.spatialLength x
  let Phi := phi P.gamma l r t
  let f : ℝ → ℝ := fun s => radial P.gamma l P.delta P.amplitude s t
  have hPhi : 0 < Phi := by
    dsimp [Phi, phi]
    positivity
  have hfCD : ContDiffAt ℝ 2 f r := by
    simpa [f, r] using radial_contDiffAt_two P.gamma l P.delta P.amplitude t hr
  have hf1 : ContDiffAt ℝ 1 f r := hfCD.of_le (by norm_num)
  have hradDeriv : ContDiffAt ℝ 1 (deriv f) r :=
    hfCD.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have h2deriv : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
    (hradDeriv.differentiableAt (by norm_num)).hasDerivAt
  have hfirst : HasDerivAt f (-P.gamma * Phi / r) r := by
    simpa [f, Phi, r] using
      radial_derivative P.gamma l P.delta P.amplitude t hr
  have hfirstValue : deriv f r = -P.gamma * Phi / r := hfirst.deriv
  have hsecondValue : deriv (deriv f) r =
      P.gamma * (P.gamma + 1) * Phi / r ^ 2 := by
    simpa [f, Phi, r] using
      radial_second P.gamma l P.delta P.amplitude t hr
  have hderivNe : deriv f r ≠ 0 := by
    rw [hfirstValue]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr P.gamma_pos.ne') hPhi.ne') hr.ne'
  have hdiv := PParabolic.Equation.spatialDivergence_pFlux_radial_local
    p hf1 hr h2deriv hderivNe
  have hbracket : (p.val - 1) * deriv (deriv f) r +
      ((n : ℝ) - 1) * deriv f r / r =
        -P.gamma * ((n : ℝ) - p.val - (p.val - 1) * P.gamma) * Phi / r ^ 2 := by
    rw [hfirstValue, hsecondValue]
    field_simp [ne_of_gt hr]
    ring
  have habs : |deriv f r| = P.gamma * Phi / r := by
    have hneg : -P.gamma * Phi / r = -(P.gamma * Phi / r) := by ring
    rw [hfirstValue, hneg, abs_neg,
      abs_of_pos (div_pos (mul_pos P.gamma_pos hPhi) hr)]
  have htarget : (P.gamma * Phi / r) ^ (p.val - 2) *
      (-P.gamma * ((n : ℝ) - p.val - (p.val - 1) * P.gamma) * Phi / r ^ 2) =
      -A n p.val P.gamma * r ^ (-p.val) * Phi ^ (p.val - 1) := by
    have hgammaPow : P.gamma ^ (p.val - 2) * P.gamma = P.gamma ^ (p.val - 1) := by
      calc
        _ = P.gamma ^ (p.val - 2) * P.gamma ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = P.gamma ^ ((p.val - 2) + 1) := by rw [← Real.rpow_add P.gamma_pos]
        _ = _ := by congr 1 <;> ring
    have hPhiPow : Phi ^ (p.val - 2) * Phi = Phi ^ (p.val - 1) := by
      calc
        _ = Phi ^ (p.val - 2) * Phi ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = Phi ^ ((p.val - 2) + 1) := by rw [← Real.rpow_add hPhi]
        _ = _ := by congr 1 <;> ring
    have hrPow : PParabolic.spatialLength x ^ (p.val - 2) *
        PParabolic.spatialLength x ^ (2 : ℝ) =
          PParabolic.spatialLength x ^ p.val := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    have hproduct : P.gamma ^ (p.val - 2) * Phi ^ (p.val - 2) /
        r ^ (p.val - 2) *
        (-P.gamma * ((n : ℝ) - p.val - (p.val - 1) * P.gamma) * Phi /
          PParabolic.spatialLength x ^ (2 : ℝ)) =
      -(P.gamma ^ (p.val - 2) * P.gamma) *
        ((n : ℝ) - p.val - (p.val - 1) * P.gamma) *
          (Phi ^ (p.val - 2) * Phi) /
            (r ^ (p.val - 2) * PParabolic.spatialLength x ^ (2 : ℝ)) := by
      field_simp [ne_of_gt hr]
    calc
      _ = P.gamma ^ (p.val - 2) * Phi ^ (p.val - 2) /
          r ^ (p.val - 2) *
          (-P.gamma * ((n : ℝ) - p.val - (p.val - 1) * P.gamma) * Phi /
            PParabolic.spatialLength x ^ (2 : ℝ)) := by
        rw [Real.div_rpow (mul_nonneg P.gamma_pos.le hPhi.le) hr.le,
          Real.mul_rpow P.gamma_pos.le hPhi.le,
          show PParabolic.spatialLength x ^ (2 : ℕ) =
            PParabolic.spatialLength x ^ (2 : ℝ) by norm_num]
      _ = _ := hproduct
      _ = -P.gamma ^ (p.val - 1) *
          ((n : ℝ) - p.val - (p.val - 1) * P.gamma) * Phi ^ (p.val - 1) /
            PParabolic.spatialLength x ^ p.val := by
        rw [hgammaPow, hPhiPow, hrPow]
      _ = -A n p.val P.gamma * r ^ (-p.val) * Phi ^ (p.val - 1) := by
        dsimp [A]
        rw [Real.rpow_neg hr.le]
        field_simp [ne_of_gt hr]
  calc
    _ = |deriv f r| ^ (p.val - 2) *
        ((p.val - 1) * deriv (deriv f) r +
          ((n : ℝ) - 1) * deriv f r / r) := by simpa [r] using hdiv
    _ = -A n p.val P.gamma * r ^ (-p.val) * Phi ^ (p.val - 1) := by
      rw [habs, hbracket, htarget]
    _ = _ := by rfl

private theorem testSpatialGradient_profile_eq_radial {n : ℕ}
    (gamma l delta L : ℝ) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) gamma l delta L) (x, t) =
      PParabolic.Equation.Internal.radialSliceGradient
        (fun r => radial gamma l delta L r t) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (profile (n := n) gamma l delta L) (x, t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ
      (fun y : PParabolic.Space n => radial gamma l delta L
        (PParabolic.spatialLength y) t) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)
  let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hF := (profile_contDiffAt_two (n := n) gamma l delta L
    (z := (x, t)) hr ht).differentiableAt (by norm_num)
  rw [show (fun y : PParabolic.Space n => radial gamma l delta L
      (PParabolic.spatialLength y) t) =
        (profile (n := n) gamma l delta L) ∘ e from rfl]
  rw [fderiv_comp x hF he.differentiableAt]
  have hederiv : fderiv ℝ e x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0 := by
    simp [e, DifferentiableAt.fderiv_prodMk]
  rw [hederiv]
  rfl

private theorem contDiffAt_testSpatialGradient {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (hfd : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z := by
  have hfd' : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    hfd.fderiv_right (m := 1) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hcoords : ContDiffAt ℝ 1
      (fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z := by
    apply contDiffAt_pi.mpr
    intro i
    exact hfd'.clm_apply contDiffAt_const
  change ContDiffAt ℝ 1
    (PParabolic.HilbertVec.ofVecL n ∘
      fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z
  exact ((PParabolic.HilbertVec.ofVecL n).contDiff.contDiffAt.comp z hcoords)

private theorem spaceTimeSpatialDivergence_eq_slice_local {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {x : PParabolic.Space n} {t : ℝ}
    (hF : ContDiffAt ℝ 1 F (x, t)) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x, t) =
      PParabolic.Equation.spatialDivergence (fun y : PParabolic.Space n => F (y, t)) x := by
  have hcomp (i : Fin n) :
      fderiv ℝ (fun y : PParabolic.Space n => F (y, t) i) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ (fun z : PParabolic.Space n × ℝ => F z i) (x, t)
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
    let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
    have he : HasFDerivAt e
        ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
      simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hFiCD : ContDiffAt ℝ 1
        (fun z : PParabolic.Space n × ℝ => F z i) (x, t) := by
      change ContDiffAt ℝ 1
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i ∘ F) (x, t)
      exact (((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).contDiff).contDiffAt.comp (x, t) hF)
    have hFi : DifferentiableAt ℝ
        (fun z : PParabolic.Space n × ℝ => F z i) (x, t) :=
      hFiCD.differentiableAt (by norm_num)
    rw [show (fun y : PParabolic.Space n => F (y, t) i) =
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

private theorem profile_testTimeDerivative {n : ℕ} (gamma l delta L : ℝ)
    {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (profile (n := n) gamma l delta L) (x, t) =
      L * delta * (-t) ^ (delta - 1) -
        (gamma / l) * phi gamma l (PParabolic.spatialLength x) t / (-t) := by
  change fderiv ℝ (profile (n := n) gamma l delta L) (x, t) (0, 1) = _
  let e : ℝ → PParabolic.Space n × ℝ := fun s => (x, s)
  have he : HasDerivAt e (0, 1) t := by
    simpa [e] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hregular : ContDiffAt ℝ 2
      (profile (n := n) gamma l delta L) (x, t) :=
    profile_contDiffAt_two (n := n) gamma l delta L (z := (x, t)) hr ht
  have hprof : DifferentiableAt ℝ
      (profile (n := n) gamma l delta L) (x, t) :=
    hregular.differentiableAt (by norm_num)
  have hcomp := hprof.hasFDerivAt.comp_hasDerivAt t he
  have hslice : (fun s => profile (n := n) gamma l delta L (x, s)) =
      (fun s => radial gamma l delta L (PParabolic.spatialLength x) s) := by
    funext s
    rfl
  have hcompDeriv :
      deriv (fun s => profile (n := n) gamma l delta L (x, s)) t =
        fderiv ℝ (profile (n := n) gamma l delta L) (x, t) (0, 1) :=
    hcomp.deriv
  calc
    fderiv ℝ (profile (n := n) gamma l delta L) (x, t) (0, 1) =
        deriv (fun s => profile (n := n) gamma l delta L (x, s)) t :=
      hcompDeriv.symm
    _ = _ := by
      rw [hslice]
      exact (radial_time gamma l delta L (PParabolic.spatialLength x) ht).deriv

private theorem pFlux_contDiffAt_nonzero {n : ℕ} (p : PParabolic.Exponent)
    (x : PParabolic.HilbertVec n) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (PParabolic.Equation.pFlux p) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : ContDiffAt ℝ 1 (fun y : PParabolic.HilbertVec n => ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  let r : ℝ := (p.val - 2) / 2
  have hpow : ContDiffAt ℝ 1
      (fun y : PParabolic.HilbertVec n => (‖y‖ ^ 2) ^ r) x := by
    have hxpow : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn.ne'
    exact (Real.contDiffAt_rpow_const_of_ne hxpow).comp x hsq
  have hsmul : ContDiffAt ℝ 1
      (fun y : PParabolic.HilbertVec n => (‖y‖ ^ 2) ^ r • y) x :=
    hpow.smul contDiffAt_id
  have heq : (fun y : PParabolic.HilbertVec n =>
      (‖y‖ ^ 2) ^ ((p.val - 2) / 2) • y) = PParabolic.Equation.pFlux p := by
    funext y
    have hpow : (‖y‖ ^ 2) ^ ((p.val - 2) / 2) = ‖y‖ ^ (p.val - 2) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg y)]
      congr 1
      ring
    simp only [PParabolic.Equation.pFlux]
    rw [hpow]
  rw [← heq]
  exact hsmul

private theorem profile_flux_divergence_eq_radial {n : ℕ}
    (p : PParabolic.Exponent) {x : PParabolic.Space n} {t : ℝ}
    (gamma l delta L : ℝ) (hgamma : 0 < gamma) (hl : 0 < l)
    (hr : 0 < PParabolic.spatialLength x) (ht : 0 < -t) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (profile (n := n) gamma l delta L) y)) (x, t) =
    PParabolic.Equation.spatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.Internal.radialSliceGradient
          (fun r => radial gamma l delta L r t) y)) x := by
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux p
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) gamma l delta L) y)
  have hprof : ContDiffAt ℝ 2
      (profile (n := n) gamma l delta L) (x, t) :=
    profile_contDiffAt_two (n := n) gamma l delta L (z := (x, t)) hr ht
  have hgrad : ContDiffAt ℝ 1
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) gamma l delta L)) (x, t) :=
    contDiffAt_testSpatialGradient hprof
  have hradialDeriv := radial_derivative gamma l delta L t hr
  have hPhi : 0 < phi gamma l (PParabolic.spatialLength x) t := by
    dsimp [phi]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hr _)
  have hradialDerivValue :
      deriv (fun r => radial gamma l delta L r t) (PParabolic.spatialLength x) =
        -gamma * phi gamma l (PParabolic.spatialLength x) t /
          PParabolic.spatialLength x := hradialDeriv.deriv
  have hradialSliceCD : ContDiffAt ℝ 1
      (fun r => radial gamma l delta L r t) (PParabolic.spatialLength x) := by
    exact (radial_contDiffAt_two gamma l delta L t hr).of_le (by norm_num)
  have hradialSliceDiff : DifferentiableAt ℝ
      (fun r => radial gamma l delta L r t) (PParabolic.spatialLength x) :=
    hradialSliceCD.differentiableAt (by norm_num)
  have hgradne :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) gamma l delta L) (x, t) ≠ 0 := by
    rw [testSpatialGradient_profile_eq_radial gamma l delta L hr ht]
    rw [PParabolic.Equation.Internal.radialSliceGradient_eq _ _ hr hradialSliceDiff]
    have hcoef : deriv (fun r => radial gamma l delta L r t)
        (PParabolic.spatialLength x) / PParabolic.spatialLength x ≠ 0 := by
      rw [hradialDerivValue]
      apply div_ne_zero
      · apply div_ne_zero
        · have hpos := mul_pos hgamma hPhi
          have hneg : -gamma * phi gamma l (PParabolic.spatialLength x) t < 0 := by
            calc
              -gamma * phi gamma l (PParabolic.spatialLength x) t =
                  -(gamma * phi gamma l (PParabolic.spatialLength x) t) := by ring
              _ < 0 := neg_neg_of_pos hpos
          exact ne_of_lt hneg
        · exact ne_of_gt hr
      · exact ne_of_gt hr
    have hvec : PParabolic.HilbertVec.ofVec x ≠ 0 := by
      intro he
      have hlen : PParabolic.spatialLength x = 0 := by
        rw [PParabolic.Analysis.spatialLength_eq_norm, he, norm_zero]
      exact hr.ne' hlen
    exact smul_ne_zero hcoef hvec
  have hF : ContDiffAt ℝ 1 F (x, t) := by
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux p ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (profile (n := n) gamma l delta L)) (x, t)
    exact (pFlux_contDiffAt_nonzero p _ hgradne).comp (x, t) hgrad
  have hjoint := spaceTimeSpatialDivergence_eq_slice_local hF
  have hlength : Continuous
      (fun y : PParabolic.Space n => PParabolic.spatialLength y) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,
      PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hnear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      0 < PParabolic.spatialLength y :=
    hlength.continuousAt.eventually (Ioi_mem_nhds hr)
  have hcoordinate (i : Fin n) :
      (fun y : PParabolic.Space n => F (y, t) i) =ᶠ[𝓝 x]
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => radial gamma l delta L r t) y) i) := by
    filter_upwards [hnear] with y hy
    simp only [F]
    rw [testSpatialGradient_profile_eq_radial gamma l delta L hy ht]
  have hslice :
      PParabolic.Equation.spatialDivergence (fun y => F (y, t)) x =
        PParabolic.Equation.spatialDivergence
          (fun y => PParabolic.Equation.pFlux p
            (PParabolic.Equation.Internal.radialSliceGradient
              (fun r => radial gamma l delta L r t) y)) x := by
    unfold PParabolic.Equation.spatialDivergence
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i))
      (hcoordinate i).fderiv_eq
  change PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x, t) = _
  rw [hjoint]
  exact hslice

/-- The source residual factors through the nonnegative scalar polynomial. -/
theorem profile_residual_formula {n : ℕ} (p : PParabolic.Exponent) {l : ℝ}
    (P : Parameters n p.val l) {x : PParabolic.Space n} {t : ℝ}
    (hl : 0 < l) (hr : 0 < PParabolic.spatialLength x) (ht : 0 < -t) :
    PParabolic.Equation.classicalResidual p
      (profile (n := n) P.gamma l P.delta P.amplitude) (x, t) =
    (-t) ^ (P.delta - 1) *
      (P.amplitude * P.delta - P.gamma / l *
        (phi P.gamma l (PParabolic.spatialLength x) t / (-t) ^ P.delta) +
        A n p.val P.gamma *
          (phi P.gamma l (PParabolic.spatialLength x) t / (-t) ^ P.delta) ^ nu p.val P.gamma) := by
  let r := PParabolic.spatialLength x
  let s := -t
  let Phi := phi P.gamma l r t
  have hPhi : 0 < Phi := by dsimp [Phi, phi]; positivity
  have hres : PParabolic.Equation.classicalResidual p
      (profile (n := n) P.gamma l P.delta P.amplitude) (x, t) =
      P.amplitude * P.delta * s ^ (P.delta - 1) -
        (P.gamma / l) * Phi / s + A n p.val P.gamma * r ^ (-p.val) * Phi ^ (p.val - 1) := by
    rw [PParabolic.Equation.classicalResidual,
      profile_testTimeDerivative P.gamma l P.delta P.amplitude hr ht,
      profile_flux_divergence_eq_radial p P.gamma l P.delta P.amplitude
        P.gamma_pos hl hr ht,
      radial_profile_divergence p P hr ht]
    ring
  rw [hres]
  have hpow : r ^ (-p.val) * Phi ^ (p.val - 1) =
      s ^ (-p.val / l) * Phi ^ nu p.val P.gamma := by
    have hkey : s ^ (-p.val / l) * Phi ^ (p.val / P.gamma) = r ^ (-p.val) := by
      dsimp [s, Phi, phi]
      rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul ht.le, ← Real.rpow_mul hr.le, ← mul_assoc,
        ← Real.rpow_add ht]
      have he : -p.val / l + P.gamma / l * (p.val / P.gamma) = 0 := by
        field_simp [P.gamma_pos.ne', hl.ne'] <;> ring
      have he' : -P.gamma * (p.val / P.gamma) = -p.val := by
        field_simp [P.gamma_pos.ne'] <;> ring
      rw [he, he', Real.rpow_zero, one_mul]
    rw [nu, Real.rpow_add hPhi]
    calc
      _ = (s ^ (-p.val / l) * Phi ^ (p.val / P.gamma)) *
          Phi ^ (p.val - 1) := by rw [hkey]
      _ = _ := by ring
  let y := Phi / s ^ P.delta
  have hy : 0 < y := div_pos hPhi (Real.rpow_pos_of_pos (by dsimp [s]; linarith) _)
  have hyPow : y ^ nu p.val P.gamma = Phi ^ nu p.val P.gamma *
      s ^ (-P.delta * nu p.val P.gamma) := by
    dsimp [y]
    have hs : 0 < s := by dsimp [s]; linarith
    calc
      (Phi / s ^ P.delta) ^ nu p.val P.gamma =
          Phi ^ nu p.val P.gamma / (s ^ P.delta) ^ nu p.val P.gamma :=
        Real.div_rpow hPhi.le (Real.rpow_nonneg hs.le _) _
      _ = Phi ^ nu p.val P.gamma / s ^ (P.delta * nu p.val P.gamma) := by
        rw [← Real.rpow_mul hs.le]
      _ = Phi ^ nu p.val P.gamma * s ^ (-P.delta * nu p.val P.gamma) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hs.le]
        congr 2 <;> ring
  have hlinear : s ^ (P.delta - 1) * y = Phi / s := by
    dsimp [y]
    have hs : 0 < s := by dsimp [s]; linarith
    rw [Real.rpow_sub hs, Real.rpow_one]
    have hden : s ^ P.delta ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    field_simp [hs.ne', hden]
  have hnonlinear : s ^ (P.delta - 1) * y ^ nu p.val P.gamma =
      s ^ (-p.val / l) * Phi ^ nu p.val P.gamma := by
    rw [hyPow]
    calc
      s ^ (P.delta - 1) * (Phi ^ nu p.val P.gamma *
          s ^ (-P.delta * nu p.val P.gamma)) =
          (s ^ (P.delta - 1) * s ^ (-P.delta * nu p.val P.gamma)) *
            Phi ^ nu p.val P.gamma := by ring
      _ = s ^ (-p.val / l) * Phi ^ nu p.val P.gamma := by
        rw [← Real.rpow_add (by dsimp [s]; linarith)]
        congr 2
        have := P.balance
        dsimp [nu] at this ⊢
        linarith
  have hmiddle : (P.gamma / l) * Phi / s =
      s ^ (P.delta - 1) * (P.gamma / l * y) := by
    calc
      (P.gamma / l) * Phi / s = (P.gamma / l) * (Phi / s) := by ring
      _ = (P.gamma / l) * (s ^ (P.delta - 1) * y) := by rw [← hlinear]
      _ = _ := by ring
  calc
    _ = P.amplitude * P.delta * s ^ (P.delta - 1) -
        (P.gamma / l) * Phi / s +
        A n p.val P.gamma * (s ^ (-p.val / l) * Phi ^ nu p.val P.gamma) := by
      calc
        _ = P.amplitude * P.delta * s ^ (P.delta - 1) -
            (P.gamma / l) * Phi / s +
            A n p.val P.gamma *
              (r ^ (-p.val) * Phi ^ (p.val - 1)) := by ring
        _ = _ := by
          rw [hpow]
    _ = s ^ (P.delta - 1) *
        (P.amplitude * P.delta - P.gamma / l * y +
          A n p.val P.gamma * y ^ nu p.val P.gamma) := by
      rw [hmiddle, ← hnonlinear]
      ring
    _ = _ := by rfl

/-- The source residual is nonnegative throughout the unit-height cusp. -/
theorem profile_residual_nonneg {n : ℕ} (p : PParabolic.Exponent) {l : ℝ}
    (P : Parameters n p.val l) (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    0 ≤ PParabolic.Equation.classicalResidual p
      (profile (n := n) P.gamma l P.delta P.amplitude) z := by
  rcases hz with ⟨ht, htime, _hboundary⟩
  have hr : 0 < PParabolic.spatialLength z.1 := by
    by_contra hnot
    have hzero : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
    rw [hzero, Real.zero_rpow hl.ne'] at htime
    linarith
  have hPhi : 0 < phi P.gamma l (PParabolic.spatialLength z.1) z.2 := by
    dsimp [phi]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hr _)
  have hy : 0 ≤ phi P.gamma l (PParabolic.spatialLength z.1) z.2 /
      (-z.2) ^ P.delta :=
    div_nonneg hPhi.le (Real.rpow_pos_of_pos ht _).le
  rw [profile_residual_formula p P hl hr ht]
  exact mul_nonneg (Real.rpow_nonneg ht.le _) (P.polynomial _ hy)

private theorem profile_gradient_ne_zero {n : ℕ} (gamma l delta L : ℝ)
    (hgamma : 0 < gamma) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      (profile (n := n) gamma l delta L) (x, t) ≠ 0 := by
  rw [testSpatialGradient_profile_eq_radial gamma l delta L hr ht]
  have hsliceCD : ContDiffAt ℝ 1 (fun r => radial gamma l delta L r t)
      (PParabolic.spatialLength x) :=
    (radial_contDiffAt_two gamma l delta L t hr).of_le (by norm_num)
  have hsliceDiff := hsliceCD.differentiableAt (by norm_num)
  rw [PParabolic.Equation.Internal.radialSliceGradient_eq _ _ hr hsliceDiff]
  have hPhi : 0 < phi gamma l (PParabolic.spatialLength x) t := by
    dsimp [phi]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hr _)
  have hderiv := (radial_derivative gamma l delta L t hr).deriv
  have hcoef : deriv (fun r => radial gamma l delta L r t)
      (PParabolic.spatialLength x) / PParabolic.spatialLength x ≠ 0 := by
    rw [hderiv]
    apply div_ne_zero
    · apply div_ne_zero
      · have hpos := mul_pos hgamma hPhi
        have hneg : -gamma * phi gamma l (PParabolic.spatialLength x) t < 0 := by
          calc
            -gamma * phi gamma l (PParabolic.spatialLength x) t =
                -(gamma * phi gamma l (PParabolic.spatialLength x) t) := by ring
            _ < 0 := neg_neg_of_pos hpos
        exact ne_of_lt hneg
      · exact ne_of_gt hr
    · exact ne_of_gt hr
  have hvec : PParabolic.HilbertVec.ofVec x ≠ 0 := by
    intro he
    have hzero : PParabolic.spatialLength x = 0 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, he, norm_zero]
    exact hr.ne' hzero
  exact smul_ne_zero hcoef hvec

/-- Convert the pointwise source residual into the native continuous weak
supersolution, including the very-low and singular exponents. -/
theorem profile_weak_supersolution {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {l : ℝ} (P : Parameters n p.val l)
    (hl : 0 < l) (hlp : l < p.val) :
    PParabolic.IsWeakSupersolution p
      (PParabolic.Examples.cuspDomain (n := n) l 1)
      (profile (n := n) P.gamma l P.delta P.amplitude) := by
  let U := PParabolic.Examples.cuspDomain (n := n) l 1
  let f := profile (n := n) P.gamma l P.delta P.amplitude
  obtain ⟨hopen, _hbounded, _hne, _hclosure, _hfront⟩ :=
    PParabolic.Examples.sodaCan_geometry_all_parameters hn l 1 hl (by norm_num)
  have hregular : ∀ y ∈ U, ContDiffAt ℝ 1 f y := by
    intro y hy
    rcases hy with ⟨ht, htime, _hboundary⟩
    have hr : 0 < PParabolic.spatialLength y.1 := by
      by_contra hnot
      have hzero : PParabolic.spatialLength y.1 = 0 :=
        le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
      rw [hzero, Real.zero_rpow hl.ne'] at htime
      linarith
    exact (profile_contDiffAt_two P.gamma l P.delta P.amplitude hr ht).of_le
      (by norm_num)
  have hflux : ∀ y ∈ U, ContDiffAt ℝ 1
      (fun z => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)) y := by
    intro y hy
    rcases hy with ⟨ht, htime, _hboundary⟩
    have hr : 0 < PParabolic.spatialLength y.1 := by
      by_contra hnot
      have hzero : PParabolic.spatialLength y.1 = 0 :=
        le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
      rw [hzero, Real.zero_rpow hl.ne'] at htime
      linarith
    have hprof := profile_contDiffAt_two P.gamma l P.delta P.amplitude hr ht
    have hgrad := contDiffAt_testSpatialGradient hprof
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux p ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) y
    exact ((pFlux_contDiffAt_nonzero p _
      (profile_gradient_ne_zero P.gamma l P.delta P.amplitude P.gamma_pos hr ht)).comp
        y hgrad)
  have hsign : ∀ᵐ y ∂volume.restrict U,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux p
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x, y.2)) i)
            y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hopen.measurableSet).2
    filter_upwards with y
    intro hy
    have hres := profile_residual_nonneg p P hl hy
    rw [PParabolic.Equation.classicalResidual] at hres
    rw [spaceTimeSpatialDivergence_eq_slice_local (hflux y hy)] at hres
    simpa only [PParabolic.Equation.spatialDivergence] using hres
  have hweakWith := PParabolic.Equation.smooth_to_weak_supersolution
    p U hopen f hregular hflux hsign
  exact
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U hopen f).mpr
      ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f, hweakWith⟩

/-- The native KKP10 consumed bridge applies to this literal continuous
weak supersolution for every `p > 1`. -/
theorem profile_superparabolic {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {l : ℝ} (P : Parameters n p.val l)
    (hl : 0 < l) (hlp : l < p.val) :
    PParabolic.IsSuperparabolic p
      (PParabolic.Examples.cuspDomain (n := n) l 1)
      (fun z => (profile (n := n) P.gamma l P.delta P.amplitude z : EReal)) := by
  let U := PParabolic.Examples.cuspDomain (n := n) l 1
  let f := profile (n := n) P.gamma l P.delta P.amplitude
  have hopen := (PParabolic.Examples.sodaCan_geometry_all_parameters
    hn l 1 hl (by norm_num)).1
  have hcont : ContinuousOn f U := by
    intro z hz
    rcases hz with ⟨ht, htime, _hboundary⟩
    have hr : 0 < PParabolic.spatialLength z.1 := by
      by_contra hnot
      have hzero : PParabolic.spatialLength z.1 = 0 :=
        le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
      rw [hzero, Real.zero_rpow hl.ne'] at htime
      linarith
    exact (profile_contDiffAt_two P.gamma l P.delta P.amplitude hr ht).continuousAt.continuousWithinAt
  exact PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
    hn p U hopen f hcont (profile_weak_supersolution hn p P hl hlp)

/-- On the positive-radius, negative-time region, the product formula is
exactly the quotient profile displayed in v1. -/
theorem sourcePower_eq_product {gamma l r s : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hs : 0 < s) :
    (s ^ (1 / l) / r) ^ gamma = s ^ (gamma / l) * r ^ (-gamma) := by
  calc
    _ = (s ^ (1 / l)) ^ gamma / r ^ gamma :=
      Real.div_rpow (Real.rpow_nonneg hs.le _) hr.le _
    _ = _ := by
      rw [← Real.rpow_mul hs.le, show (1 / l) * gamma = gamma / l by field_simp,
        Real.rpow_neg hr.le]
      ring

/-- The exact power conversion used to express the radial p-Laplacian term
in the balanced residual variable. -/
theorem phi_power_identity {p gamma l r t : ℝ}
    (hgamma : 0 < gamma) (hl : 0 < l) (hr : 0 < r) (ht : 0 < -t) :
    r ^ (-p) * phi gamma l r t ^ (p - 1) =
      (-t) ^ (-p / l) * phi gamma l r t ^ nu p gamma := by
  have hphi : 0 < phi gamma l r t := by
    dsimp [phi]
    positivity
  have hkey : (-t) ^ (-p / l) * phi gamma l r t ^ (p / gamma) = r ^ (-p) := by
    dsimp [phi]
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hr.le, ← mul_assoc, ← Real.rpow_add ht]
    have he : -p / l + gamma / l * (p / gamma) = 0 := by field_simp; ring
    have he' : -gamma * (p / gamma) = -p := by field_simp
    rw [he, he', Real.rpow_zero, one_mul]
  rw [nu, Real.rpow_add hphi]
  calc
    _ = ((-t) ^ (-p / l) * phi gamma l r t ^ (p / gamma)) *
        phi gamma l r t ^ (p - 1) := by rw [hkey]
    _ = _ := by ring

/-- The residual polynomial is nonnegative after multiplication by the
positive time factor. -/
theorem residualPolynomial_nonneg {n : ℕ} {p l : ℝ}
    (P : Parameters n p l) {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) :
    0 ≤ s ^ (P.delta - 1) *
      (P.amplitude * P.delta - (P.gamma / l) * y + A n p P.gamma * y ^ nu p P.gamma) := by
  exact mul_nonneg (Real.rpow_nonneg hs.le _) (P.polynomial y hy)

/-- The source datum on the full boundary, including the terminal face. -/
noncomputable def datum {n : ℕ} (gamma l delta L : ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  1 - PParabolic.spatialLength z.1 +
    PParabolic.spatialLength z.1 ^ (1 - gamma) * (-z.2) ^ (gamma / l) -
    L * (-z.2) ^ delta

/-- The ambient formula defining the datum is continuous, including at the
space-time origin. -/
theorem datum_continuous {n : ℕ} {p l : ℝ} (P : Parameters n p l) (hl : 0 < l) :
    Continuous (datum (n := n) P.gamma l P.delta P.amplitude) := by
  have hr : Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength z.1) :=
    PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
  exact ((continuous_const.sub hr).add
    (((Real.continuous_rpow_const (sub_pos.mpr P.gamma_lt_one).le).comp hr).mul
      ((Real.continuous_rpow_const (div_pos P.gamma_pos hl).le).comp
        (continuous_snd.neg)))).sub
      (continuous_const.mul
        ((Real.continuous_rpow_const P.delta_pos.le).comp continuous_snd.neg))

/-- The prescribed value at the origin is one. -/
theorem datum_zero {n : ℕ} {p l : ℝ} (P : Parameters n p l) :
    datum (n := n) P.gamma l P.delta P.amplitude 0 = 1 := by
  simp [datum, PParabolic.Analysis.spatialLength_eq_norm,
    PParabolic.HilbertVec.ofVec,
    Real.zero_rpow (sub_pos.mpr P.gamma_lt_one).ne',
    Real.zero_rpow P.delta_pos.ne']

/-- The positive radial-time power lies strictly between zero and one in the
unit-height cusp. -/
theorem phi_bounds {n : ℕ} {gamma l : ℝ} (hgamma : 0 < gamma) (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    0 < phi gamma l (PParabolic.spatialLength z.1) z.2 ∧
      phi gamma l (PParabolic.spatialLength z.1) z.2 < 1 := by
  have hr : 0 < PParabolic.spatialLength z.1 := by
    rcases hz with ⟨ht, htime, _⟩
    by_contra hnot
    have hzero : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
    rw [hzero, Real.zero_rpow hl.ne'] at htime
    linarith
  have ht := hz.1
  refine ⟨?_, ?_⟩
  · dsimp [phi]
    positivity
  · have hs : -z.2 < PParabolic.spatialLength z.1 ^ l := by
      simpa only [one_mul] using hz.2.1
    have hpow : (-z.2) ^ (gamma / l) <
        (PParabolic.spatialLength z.1 ^ l) ^ (gamma / l) :=
      Real.rpow_lt_rpow ht.le hs (div_pos hgamma hl)
    have hmul : (PParabolic.spatialLength z.1 ^ l) ^ (gamma / l) =
        PParabolic.spatialLength z.1 ^ gamma := by
      rw [← Real.rpow_mul hr.le]
      congr 1
      field_simp
    rw [hmul] at hpow
    dsimp [phi]
    rw [Real.rpow_neg hr.le, ← div_eq_mul_inv]
    exact (div_lt_one (Real.rpow_pos_of_pos hr _)).mpr hpow

/-- The supersolution profile is bounded on the unit-height cusp. -/
theorem profile_bounds {n : ℕ} {p l : ℝ} (P : Parameters n p l) (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    -P.amplitude < profile P.gamma l P.delta P.amplitude z ∧
      profile P.gamma l P.delta P.amplitude z < 1 := by
  obtain ⟨hphi, hphi1⟩ := phi_bounds P.gamma_pos hl hz
  have hslt : -z.2 < 1 := hz.2.1.trans hz.2.2
  have hpow := Real.rpow_lt_one hz.1.le hslt P.delta_pos
  have hpow0 : 0 < (-z.2) ^ P.delta := Real.rpow_pos_of_pos hz.1 P.delta
  dsimp [profile, radial]
  constructor
  · nlinarith [mul_pos P.amplitude_pos hpow0]
  · nlinarith [mul_pos P.amplitude_pos hpow0]

/-- On every past point of the unit-height frontier, the datum is the
continuous trace of the profile. -/
theorem datum_eq_profile {n : ℕ} (hn : 2 ≤ n) {p l : ℝ}
    (P : Parameters n p l) (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l 1))
    (ht : z.2 < 0) :
    datum P.gamma l P.delta P.amplitude z =
      profile P.gamma l P.delta P.amplitude z := by
  have hfaces := PParabolic.Examples.cuspDomain_frontier_faces_all_parameters
    hn l 1 hl (by norm_num) z hz
  rcases hfaces.1 with htop | hrest
  · exact (ne_of_lt ht (by linarith [htop])).elim
  · rcases hrest with hbottom | hlateral
    · have hr : 0 < PParabolic.spatialLength z.1 := by
        by_contra hnot
        have hzero : PParabolic.spatialLength z.1 = 0 :=
          le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
        have hz0 := hfaces.2 hzero
        have : z.2 = 0 := by simpa using congrArg Prod.snd hz0
        linarith
      have hs : -z.2 = PParabolic.spatialLength z.1 ^ l := by
        simpa only [one_mul] using hbottom
      have hp : (-z.2) ^ (P.gamma / l) =
          PParabolic.spatialLength z.1 ^ P.gamma := by
        rw [hs, ← Real.rpow_mul hr.le]
        congr 1
        field_simp
      have hmul : PParabolic.spatialLength z.1 ^ (1 - P.gamma) *
          PParabolic.spatialLength z.1 ^ P.gamma = PParabolic.spatialLength z.1 := by
        rw [← Real.rpow_add hr, show 1 - P.gamma + P.gamma = 1 by ring,
          Real.rpow_one]
      have hphi : phi P.gamma l (PParabolic.spatialLength z.1) z.2 = 1 := by
        dsimp [phi]
        rw [hp, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
      dsimp [datum, profile, radial]
      rw [hp, hmul, hphi]
      ring
    · have hr : PParabolic.spatialLength z.1 = 1 := by
        have hθ : PParabolic.spatialLength z.1 ^ l = 1 := by
          simpa only [one_mul] using hlateral
        by_contra hne
        have hr0 : 0 ≤ PParabolic.spatialLength z.1 := Real.sqrt_nonneg _
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Real.rpow_lt_rpow hr0 hlt hl
          rw [hθ, Real.one_rpow] at this
          linarith
        · have := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hgt hl
          rw [hθ, Real.one_rpow] at this
          linarith
      simp [datum, profile, radial, phi, hr]

/-- At past frontier points the real profile converges to the boundary
datum in the approach filter. -/
theorem past_boundary_limit {n : ℕ} (hn : 2 ≤ n) {p l : ℝ}
    (P : Parameters n p l) (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l 1))
    (ht : z.2 < 0) :
    Tendsto (fun w => (profile P.gamma l P.delta P.amplitude w : EReal))
      (𝓝[PParabolic.Examples.cuspDomain (n := n) l 1] z)
      (𝓝 (datum P.gamma l P.delta P.amplitude z : EReal)) := by
  have hzero : z ≠ 0 := by
    intro he
    have : z.2 = 0 := by simpa using congrArg Prod.snd he
    linarith
  have haxis := PParabolic.Examples.cuspDomain_frontier_faces_all_parameters
    hn l 1 hl (by norm_num) z hz
  have hr : 0 < PParabolic.spatialLength z.1 := by
    by_contra hnot
    have hrad0 : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
    exact hzero (haxis.2 hrad0)
  have hs : 0 < -z.2 := by linarith
  rw [datum_eq_profile hn P hl hz ht]
  have hlen : ContinuousAt (fun w : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength w.1) z :=
    (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst).continuousAt
  have htime : ContinuousAt (fun w : PParabolic.Space n × ℝ => -w.2) z :=
    continuous_snd.neg.continuousAt
  have hphi : ContinuousAt (fun w : PParabolic.Space n × ℝ =>
      (-w.2) ^ (P.gamma / l) *
        PParabolic.spatialLength w.1 ^ (-P.gamma)) z := by
    exact (htime.rpow_const (Or.inl hs.ne')).mul
      (hlen.rpow_const (Or.inl hr.ne'))
  have hcorr : ContinuousAt (fun w : PParabolic.Space n × ℝ =>
      P.amplitude * (-w.2) ^ P.delta) z :=
    continuousAt_const.mul (htime.rpow_const (Or.inl hs.ne'))
  change Tendsto
    (fun w : PParabolic.Space n × ℝ =>
      ((phi P.gamma l (PParabolic.spatialLength w.1) w.2 -
        P.amplitude * (-w.2) ^ P.delta : ℝ) : EReal))
    (𝓝[PParabolic.Examples.cuspDomain (n := n) l 1] z) _
  have hcont : ContinuousAt
      (fun w => phi P.gamma l (PParabolic.spatialLength w.1) w.2 -
        P.amplitude * (-w.2) ^ P.delta) z := by
    change ContinuousAt
      ((fun w : PParabolic.Space n × ℝ =>
        (-w.2) ^ (P.gamma / l) * PParabolic.spatialLength w.1 ^ (-P.gamma)) -
        (fun w => P.amplitude * (-w.2) ^ P.delta)) z
    exact hphi.sub hcorr
  exact (continuous_coe_real_ereal.continuousAt.comp hcont).tendsto.mono_left
    nhdsWithin_le_nhds

/-- A fixed unit direction gives the source's interior path. -/
noncomputable def approachCurve {n : ℕ} (p : ℝ) (e : PParabolic.Space n)
    (s : ℝ) : PParabolic.Space n × ℝ :=
  (s ^ (1 / p) • e, -s)

/-- Along the path, the radial coordinate is the displayed power. -/
theorem approachCurve_radius {n : ℕ} (p : ℝ) {e : PParabolic.Space n}
    (he : PParabolic.spatialLength e = 1) {s : ℝ} (hs : 0 ≤ s) :
    PParabolic.spatialLength (approachCurve p e s).1 = s ^ (1 / p) := by
  rw [approachCurve]
  rw [PParabolic.Analysis.spatialLength_eq_norm,
    show PParabolic.HilbertVec.ofVec (s ^ (1 / p) • e) =
      s ^ (1 / p) • PParabolic.HilbertVec.ofVec e by simp,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs _),
    ← PParabolic.Analysis.spatialLength_eq_norm, he, mul_one]

/-- The path is strictly inside the unit-height cusp for `0 < s < 1` and
`l < p`. -/
theorem approachCurve_mem {n : ℕ} {p l : ℝ} (hp : 0 < p) (hl : 0 < l)
    (hlp : l < p) {e : PParabolic.Space n}
    (he : PParabolic.spatialLength e = 1) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) :
    approachCurve p e s ∈ PParabolic.Examples.cuspDomain (n := n) l 1 := by
  have hexp : 0 < l / p := div_pos hl hp
  have hexp1 : l / p < 1 := (div_lt_one hp).mpr hlp
  have hlow : s < s ^ (l / p) := by
    have h := Real.rpow_lt_rpow_of_exponent_gt hs hs1 hexp1
    simpa only [Real.rpow_one] using h
  change 0 < -(-s) ∧ -(-s) <
      1 * PParabolic.spatialLength (approachCurve p e s).1 ^ l ∧
      1 * PParabolic.spatialLength (approachCurve p e s).1 ^ l < 1
  rw [approachCurve_radius p he hs.le, ← Real.rpow_mul hs.le,
    show (1 / p) * l = l / p by field_simp]
  simpa only [neg_neg, one_mul] using
    ⟨hs, hlow, Real.rpow_lt_one hs.le hs1 hexp⟩

/-- The path approaches the origin within the cusp from positive parameters. -/
theorem approachCurve_tendsto {n : ℕ} {p l : ℝ} (hp : 0 < p)
    (hl : 0 < l) (hlp : l < p) {e : PParabolic.Space n}
    (he : PParabolic.spatialLength e = 1) :
    Tendsto (approachCurve p e) (𝓝[>] 0)
      (𝓝[PParabolic.Examples.cuspDomain (n := n) l 1] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (approachCurve p e) := by
      unfold approachCurve
      exact ((Real.continuous_rpow_const
        (one_div_nonneg.mpr hp.le)).smul continuous_const).prodMk
          continuous_id.neg
    have hzero : approachCurve p e 0 = 0 := by
      unfold approachCurve
      rw [Real.zero_rpow (one_div_pos.mpr hp).ne']
      simp
    simpa only [hzero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with s hs hs1
    exact approachCurve_mem hp hl hlp he hs hs1

/-- Substitution in the profile separates the two vanishing powers of time. -/
theorem profile_on_approachCurve {n : ℕ} {p l gamma delta L : ℝ}
    (hp : 0 < p) {e : PParabolic.Space n}
    (he : PParabolic.spatialLength e = 1) {s : ℝ} (hs : 0 < s) :
    profile gamma l delta L (approachCurve p e s) =
      s ^ (gamma / l - gamma / p) - L * s ^ delta := by
  unfold profile radial
  rw [approachCurve_radius p he hs.le]
  dsimp [phi]
  dsimp [approachCurve]
  rw [neg_neg, ← Real.rpow_mul hs.le,
    show (1 / p) * (-gamma) = -(gamma / p) by field_simp,
    ← Real.rpow_add hs]
  congr 1

/-- The profile tends to zero along the source path because both exponents
are positive. -/
theorem profile_approachCurve_limit {n : ℕ} {p l : ℝ}
    (hp : 0 < p) (P : Parameters n p l) (hl : 0 < l) (hlp : l < p)
    {e : PParabolic.Space n} (he : PParabolic.spatialLength e = 1) :
    Tendsto
      (fun s => (profile P.gamma l P.delta P.amplitude
        (approachCurve p e s) : EReal))
      (𝓝[>] 0) (𝓝 0) := by
  have hα : 0 < P.gamma / l - P.gamma / p := by
    have hdiv : P.gamma / p < P.gamma / l :=
      div_lt_div_of_pos_left P.gamma_pos hl hlp
    linarith
  have hpow (a : ℝ) (ha : 0 < a) : Tendsto (fun s : ℝ => s ^ a)
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ a) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr ha.le)
    have h := hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow ha.ne'] using h
  have hreal : Tendsto
      (fun s => profile P.gamma l P.delta P.amplitude
        (approachCurve p e s)) (𝓝[>] 0) (𝓝 0) := by
    have hformula : (fun s => profile P.gamma l P.delta P.amplitude
        (approachCurve p e s)) =ᶠ[𝓝[>] 0]
      (fun s => s ^ (P.gamma / l - P.gamma / p) -
        P.amplitude * s ^ P.delta) := by
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      exact profile_on_approachCurve hp he hs
    have hsum := (hpow _ hα).sub
      ((hpow _ P.delta_pos).const_mul P.amplitude)
    have hsum' : Tendsto (fun s => s ^ (P.gamma / l - P.gamma / p) -
        P.amplitude * s ^ P.delta) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne', Real.zero_rpow P.delta_pos.ne'] using hsum
    exact hsum'.congr' hformula.symm
  exact continuous_coe_real_ereal.continuousAt.tendsto.comp hreal

/-- The sealed source comparison at `T = 0` bounds every member of the
lower Perron class by the constructed supersolution in the past. -/
theorem lowerPerron_le_profile {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {l : ℝ} (P : Parameters n p.val l)
    (hl : 0 < l) (hlp : l < p.val)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1)
    (ht : z.2 < 0) :
    PParabolic.lowerPerronEnvelope p
      (PParabolic.Examples.cuspDomain (n := n) l 1)
      ⟨fun ξ => datum P.gamma l P.delta P.amplitude ξ.1,
        (datum_continuous P hl).comp continuous_subtype_val⟩ z ≤
      (profile (n := n) P.gamma l P.delta P.amplitude z : EReal) := by
  let U := PParabolic.Examples.cuspDomain (n := n) l 1
  let f : ContinuousMap (frontier U) ℝ :=
    ⟨fun ξ => datum P.gamma l P.delta P.amplitude ξ.1,
      (datum_continuous P hl).comp continuous_subtype_val⟩
  obtain ⟨hopen, hbounded, hne, _hclosure, _hfront⟩ :=
    PParabolic.Examples.sodaCan_geometry_all_parameters hn l 1 hl (by norm_num)
  have hsuper := profile_superparabolic hn p P hl hlp
  change (⨆ v : PParabolic.lowerPerronClass p U f, v.1 z) ≤ _
  apply iSup_le
  intro v
  have hmem : v.1 ∈ PParabolic.lowerPerronClass p U f := v.2
  have hboundary : ∀ ξ ∈ frontier U, ξ.2 < 0 →
      Filter.limsup (fun w => v.1 w) (𝓝[U] ξ) ≠ ⊤ ∧
        Filter.limsup (fun w => v.1 w) (𝓝[U] ξ) ≤
          Filter.liminf (fun w =>
            (profile (n := n) P.gamma l P.delta P.amplitude w : EReal))
              (𝓝[U] ξ) ∧
        Filter.liminf (fun w =>
          (profile (n := n) P.gamma l P.delta P.amplitude w : EReal))
            (𝓝[U] ξ) ≠ ⊥ := by
    intro ξ hξ hξt
    have hdatum : Filter.limsup (fun w => v.1 w) (𝓝[U] ξ) ≤ (f ⟨ξ, hξ⟩ : EReal) := by
      simpa [f] using hmem.2.2 ⟨ξ, hξ⟩
    letI : NeBot (𝓝[U] ξ) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hξ)
    have hprofile := past_boundary_limit hn P hl hξ hξt
    have hprofile' : Filter.liminf
        (fun w => (profile (n := n) P.gamma l P.delta P.amplitude w : EReal))
        (𝓝[U] ξ) = (f ⟨ξ, hξ⟩ : EReal) := by
      simpa [f] using hprofile.liminf_eq
    refine ⟨ne_top_of_le_ne_top (EReal.coe_ne_top (f ⟨ξ, hξ⟩)) hdatum, ?_, ?_⟩
    · rw [hprofile']
      exact hdatum
    · rw [hprofile']
      exact EReal.coe_ne_bot (f ⟨ξ, hξ⟩)
  have hcompare := PParabolic.Manuscript.SodaCan.comparison_before
    (show 1 ≤ n by omega) p U hopen hne hbounded 0
    (fun w => (profile (n := n) P.gamma l P.delta P.amplitude w : EReal))
    v.1 hsuper hmem.1 hboundary
  exact hcompare z hz ht

/-- The origin is irregular for the unit-height cusp whenever `l < p`. -/
theorem origin_irregular_unit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val ≠ 2) (hpn : p.val < n)
    {l : ℝ} (hl : 0 < l) (hlp : l < p.val) :
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p
      (PParabolic.Examples.cuspDomain (n := n) l 1)
      ⟨(0 : PParabolic.Space n × ℝ),
        (PParabolic.Examples.sodaCan_geometry_all_parameters
          hn l 1 hl (by norm_num)).2.2.2.2⟩ := by
  obtain ⟨P⟩ := parameters p.one_lt hpn hl hlp
  let U := PParabolic.Examples.cuspDomain (n := n) l 1
  let ξ : frontier U := ⟨0,
    (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l 1 hl (by norm_num)).2.2.2.2⟩
  let g : ContinuousMap (frontier U) ℝ :=
    ⟨fun ζ => datum P.gamma l P.delta P.amplitude ζ.1,
      (datum_continuous P hl).comp continuous_subtype_val⟩
  intro hregular
  have hupper := hregular (-g)
  change Tendsto (PParabolic.upperPerronEnvelope p U (-g))
    (𝓝[U] (0 : PParabolic.Space n × ℝ))
    (𝓝 ((-g ξ : ℝ) : EReal)) at hupper
  have hdual : PParabolic.lowerPerronEnvelope p U g =
      fun z => -PParabolic.upperPerronEnvelope p U (-g) z := by
    funext z
    exact PParabolic.Perron.SodaCan.lower_eq_neg_upper p U g z
  have hlower : Tendsto (PParabolic.lowerPerronEnvelope p U g)
      (𝓝[U] (0 : PParabolic.Space n × ℝ)) (𝓝 (1 : EReal)) := by
    have hneg := hupper.neg
    rw [← hdual] at hneg
    have hvalue : g ξ = 1 := by
      change datum P.gamma l P.delta P.amplitude (0 : PParabolic.Space n × ℝ) = 1
      exact datum_zero P
    simpa [hvalue] using hneg
  let i0 : Fin n := ⟨0, by omega⟩
  let e : PParabolic.Space n := Pi.single i0 1
  have he : PParabolic.spatialLength e = 1 := by
    simp [PParabolic.spatialLength, e, i0, Pi.single_apply]
  have hp : 0 < p.val := lt_trans zero_lt_one p.one_lt
  have hpath := approachCurve_tendsto (p := p.val) hp hl hlp he
  have hlowerPath := hlower.comp hpath
  have hprofilePath := profile_approachCurve_limit hp P hl hlp he
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      PParabolic.lowerPerronEnvelope p U g (approachCurve p.val e s) ≤
        (profile P.gamma l P.delta P.amplitude (approachCurve p.val e s) : EReal) := by
    filter_upwards [hpath.eventually eventually_mem_nhdsWithin,
      (eventually_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)] with s hmem hs
    have hs0 : 0 < s := by change 0 < s at hs; exact hs
    have htime : (approachCurve p.val e s).2 < 0 := by
      simpa [approachCurve] using (neg_lt_zero.mpr hs0)
    exact lowerPerron_le_profile hn p P hl hlp hmem htime
  have hfalse : (1 : EReal) ≤ 0 :=
    le_of_tendsto_of_tendsto hlowerPath hprofilePath hle
  exact (not_le_of_gt (EReal.coe_pos.mpr zero_lt_one)) hfalse

private theorem perronRegular_congr {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    {U V : Set (PParabolic.Space n × ℝ)} (hUV : U = V)
    (ξ : frontier U) (η : frontier V) (hpoint : ξ.1 = η.1) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ξ ↔
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p V η := by
  cases hUV
  have hξ : ξ = η := by
    apply Subtype.ext
    exact hpoint
  cases hξ
  rfl

/-- The source irregularity result transports from height one to every
positive height by the BB26 time dilation. -/
theorem origin_irregular_all_heights {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : p.val ≠ 2) (hpn : p.val < n)
    {l θ : ℝ} (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) :
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨(0 : PParabolic.Space n × ℝ),
        (PParabolic.Examples.sodaCan_geometry_all_parameters
          hn l θ hl hθ).2.2.2.2⟩ := by
  let U₁ := PParabolic.Examples.cuspDomain (n := n) l 1
  let Uθ := PParabolic.Examples.cuspDomain (n := n) l θ
  have hpre :
      PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹' U₁ = Uθ :=
    PParabolic.Examples.SodaCan.cuspDomain_timeDilation_preimage hθ
  have hscale : (1 / θ : ℝ) * θ = 1 := by field_simp [hθ.ne']
  have hpre' :
      PParabolic.Equation.Analysis.bb26TimeDilation θ ⁻¹' Uθ = U₁ := by
    rw [← hpre]
    ext z
    rcases z with ⟨x, t⟩
    simp only [Set.mem_preimage]
    rw [show PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ)
        (PParabolic.Equation.Analysis.bb26TimeDilation θ (x, t)) = (x, t) by
          simp only [PParabolic.Equation.Analysis.bb26TimeDilation]
          congr 1
          calc
            (1 / θ : ℝ) * (θ * t) = ((1 / θ : ℝ) * θ) * t := by ring
            _ = t := by rw [hscale, one_mul]]
  have hfrontθ : (0 : PParabolic.Space n × ℝ) ∈ frontier Uθ :=
    (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l θ hl hθ).2.2.2.2
  let ξ₁ : frontier (PParabolic.Equation.Analysis.bb26TimeDilation θ ⁻¹' Uθ) :=
    ⟨0, by rw [hpre']; exact (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l 1 hl (by norm_num)).2.2.2.2⟩
  have htransport := PParabolic.Examples.SodaCan.isPerronRegular_spaceTimeDilation_iff
    hn p hp2 hθ Uθ ξ₁
  have hfront₁ : (0 : PParabolic.Space n × ℝ) ∈ frontier U₁ :=
    (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l 1 hl (by norm_num)).2.2.2.2
  have himage :
      PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph
        θ hθ Uθ ξ₁ = ⟨0, hfrontθ⟩ := by
    apply Subtype.ext
    simp [ξ₁, PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph,
      PParabolic.Equation.Analysis.frontierHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilationHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilation]
  intro hregular
  have hregularUnit :
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U₁
        ⟨0, hfront₁⟩ := by
    have hregularAtMap :=
      (perronRegular_congr hn p (rfl : Uθ = Uθ) ⟨0, hfrontθ⟩
        (PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph
          θ hθ Uθ ξ₁)
        (congrArg Subtype.val himage).symm).mp hregular
    have hregularPre := htransport.mpr hregularAtMap
    exact (perronRegular_congr hn p hpre' ξ₁ ⟨0, hfront₁⟩ rfl).mp hregularPre
  exact origin_irregular_unit hn p hp2 hpn hl hlp hregularUnit

end Irregularity

end PParabolic.Examples.SodaCan
