/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Perron.Perron.SodaCanInterfaces
public import PParabolic.Equation.Operator.PositiveRadiusRadialResidual
public import PParabolic.Equation.Operator.ClassicalResidual
public import PParabolic.Examples.SodaCan.Geometry
public import PParabolic.Examples.SodaCan.RegularityHeight
public import PParabolic.Manuscript.SodaCan.Comparison
public import PParabolic.Boundary.Regular.BarrierCharacterization
public import PParabolic.Boundary.Regular.SodaCanBarrierFamily
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
SC4 providers for the strict singular endpoint in arXiv:2610.06497v1, §5.

Scalar calculus, five-exponent selection, the two-region profile estimates,
and the ratio decay are adapted from donor commit
`e0a0e55b3934b70929110985784dc407477af8d3`: `formal/SodaCan/Singular/Calculus.lean`,
`Parameters.lean`, `StrictProfile.lean`, `StrictEstimates.lean`,
`StrictRatios.lean`, and `StrictDecay.lean`. The proof blocks implement
v1:1337–1468 and 1496–1518. The PDE, continuity, local weak-supersolution and
barrier-family steps below use PParabolic's native interfaces and are checked
against v1:1520–1615; no donor background assumption is introduced.

Declaration map at that donor commit: `Calculus.lean` contributes `Y`,
`mode`, `modeSlope`, `Y_pos`, `Y_derivative`, `mode_derivative`,
`modeSlope_derivative`, `mode_second`, `mode_time`, `mode_smooth`, and
`pLaplacian_logarithmic`. `Parameters.lean` contributes `critical`,
`critical_bounds`, `Parameters`, and `parameters_exist`. `StrictProfile.lean`
contributes `W`, `radial`, `leading`, `error₁`, `error₂`, `coefficient`,
`spatial`, `mode_factor`, `W_factor`, `W_derivative`, `W_smooth`,
`W_second`, `W_linear`, `W_time`, and `leading_signs`. `StrictEstimates.lean`
contributes `Z`, `K`, `cr`, `cs`, `Cs`, `R₁`, `constants_positive`,
`coefficient_error`, `slope_lower`, and `spatial_bounds`. `StrictRatios.lean`
contributes `flux_bound`, `positive_spatial_controls_second`,
`normalized_flux_bound`, `small_region_flux`, `large_region_comparison`, and
`large_region_flux`. `StrictDecay.lean` contributes `monomial_quotient`,
`time`, `ratio`, `m₁`, `m₂`, `A₁`, `A₂`, `ratio_le_first`, `radial_positive`,
`small_ratio`, `large_region_y`, `large_ratio`, and `uniform_ratio`.
The adaptations of the donor consumer `formal/SodaCan/Singular/Strict.lean`
are `profile`, `closed_coordinates`, `profile_zero`, `profile_contDiffAt_two`,
`profile_gradient_ne_zero`, `profile_timeDerivative`, `profile_cutoff`,
`profile_residual_nonneg`, `profile_continuous_nonzero`,
`profile_continuous_on_cutoff`, `strict_profile_barrierFamily`, and
`origin_regular_singular_strict_unit`. The source declarations `profile_smooth`,
`profile_gradient_ne`, `profile_time`, `cutoff`, `profile_residual`,
`profile_continuous`, and `regular` are adapted respectively to
`profile_contDiffAt_two`, `profile_gradient_ne_zero`, `profile_timeDerivative`,
`profile_cutoff`, `profile_residual_nonneg`, `profile_continuous_nonzero`, and
`origin_regular_singular_strict_unit`. Its `log_radius_cutoff` and `W_bounds`
are adapted to the local `log_radius_cutoff` and `strict_W_bounds` used in the
blocks corresponding to donor lines 2094 and 2099. The source argument is
checked at the same positive-radius, fixed-cutoff scope; the native
weak-supersolution, superparabolic, paste, and Perron interfaces discharge its
donor background calls.
-/

@[expose] public section

noncomputable section
namespace PParabolic.Examples.SodaCan.StrictSingularEndpoint
open Set Filter
open MeasureTheory
open scoped Topology ContDiff

/-! Shared positive-radius radial and amplitude identities. These are stated
for local profile data so the later double-critical endpoint can apply them
without the strict profile's parameter package. -/

/-- The source radial factorization for any twice differentiable radial
slice with nonzero radial derivative. -/
theorem radial_spatial_divergence_formula {n : ℕ} (q : PParabolic.Exponent)
    {f : ℝ → ℝ} {x : PParabolic.Space n}
    (hf : ContDiffAt ℝ 1 f (PParabolic.spatialLength x))
    (hr : 0 < PParabolic.spatialLength x)
    (h2 : HasDerivAt (deriv f) (deriv (deriv f) (PParabolic.spatialLength x))
      (PParabolic.spatialLength x))
    (hf' : deriv f (PParabolic.spatialLength x) ≠ 0) :
    PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux q
          (PParabolic.Equation.Internal.radialSliceGradient f y)) x =
      |deriv f (PParabolic.spatialLength x)| ^ (q.val - 2) *
        ((q.val - 1) * deriv (deriv f) (PParabolic.spatialLength x) +
          ((n : ℝ) - 1) * deriv f (PParabolic.spatialLength x) /
            PParabolic.spatialLength x) :=
  PParabolic.Equation.spatialDivergence_pFlux_radial_local q hf hr h2 hf'

/-- The source radial factorization in the logarithmic derivative `D = r ∂r`.
Here `D f = r f'` and `D² f = r (f' + r f'')`. -/
theorem radial_spatial_divergence_log_factorization {n : ℕ}
    (q : PParabolic.Exponent) {f : ℝ → ℝ} {x : PParabolic.Space n}
    (hf : ContDiffAt ℝ 1 f (PParabolic.spatialLength x))
    (hr : 0 < PParabolic.spatialLength x)
    (h2 : HasDerivAt (deriv f)
      (deriv (deriv f) (PParabolic.spatialLength x))
      (PParabolic.spatialLength x))
    (hf' : deriv f (PParabolic.spatialLength x) ≠ 0) :
    PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux q
          (PParabolic.Equation.Internal.radialSliceGradient f y)) x =
      PParabolic.spatialLength x ^ (-q.val) *
        |PParabolic.spatialLength x * deriv f (PParabolic.spatialLength x)| ^
          (q.val - 2) *
        ((q.val - 1) * (PParabolic.spatialLength x *
            (deriv f (PParabolic.spatialLength x) +
              PParabolic.spatialLength x *
                deriv (deriv f) (PParabolic.spatialLength x))) +
          ((n : ℝ) - q.val) *
            (PParabolic.spatialLength x *
              deriv f (PParabolic.spatialLength x))) := by
  rw [radial_spatial_divergence_formula q hf hr h2 hf']
  let r := PParabolic.spatialLength x
  let fp := deriv f r
  let fpp := deriv (deriv f) r
  let ordinary := (q.val - 1) * fpp + ((n : ℝ) - 1) * fp / r
  let logarithmic := (q.val - 1) * (r * (fp + r * fpp)) +
    ((n : ℝ) - q.val) * (r * fp)
  change |fp| ^ (q.val - 2) * ordinary =
    r ^ (-q.val) * |r * fp| ^ (q.val - 2) * logarithmic
  have hrpos : 0 < r := by dsimp [r]; exact hr
  have hpow : |r * fp| ^ (q.val - 2) =
      r ^ (q.val - 2) * |fp| ^ (q.val - 2) := by
    rw [abs_mul, abs_of_pos hrpos,
      Real.mul_rpow hrpos.le (abs_nonneg fp)]
  have hbracket : logarithmic = r ^ 2 * ordinary := by
    dsimp [ordinary, logarithmic, fp, fpp]
    field_simp [hrpos.ne']
    ring
  have hpower : r ^ (-q.val) * r ^ (q.val - 2) = r ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hrpos]
    congr 1
    ring
  have hrpow2 : r ^ (2 : ℝ) = r ^ 2 := by
    have htwo : (2 : ℝ) = (↑(2 : ℕ) : ℝ) := by norm_num
    rw [htwo, Real.rpow_natCast]
  have hscale : r ^ (-q.val) * r ^ (q.val - 2) * r ^ 2 = 1 := by
    calc
      _ = r ^ (-2 : ℝ) * r ^ 2 := by rw [hpower]
      _ = (r ^ (2 : ℝ))⁻¹ * r ^ (2 : ℝ) := by
        rw [Real.rpow_neg hrpos.le, hrpow2]
      _ = 1 := by
        have hpositive : 0 < r ^ (2 : ℝ) := Real.rpow_pos_of_pos hrpos _
        exact inv_mul_cancel₀ hpositive.ne'
  calc
    _ = (r ^ (-q.val) * r ^ (q.val - 2) * r ^ 2) * |fp| ^ (q.val - 2) *
        ordinary := by rw [hscale]; ring
    _ = r ^ (-q.val) * (r ^ (q.val - 2) * |fp| ^ (q.val - 2)) *
        (r ^ 2 * ordinary) := by ring
    _ = r ^ (-q.val) * |r * fp| ^ (q.val - 2) * logarithmic := by
      rw [← hpow, ← hbracket]

/-- The critical singular exponent at which the cutoff arithmetic changes. -/
def critical (n : ℕ) : ℝ := PParabolic.Perron.SodaCan.criticalExponent n

/-- Scalar data for the two-region strict singular profile. -/
structure Parameters (n : ℕ) (p : ℝ) where
  a : ℝ
  d₁ : ℝ
  d₂ : ℝ
  β₁ : ℝ
  β₂ : ℝ
  a_pos : 0 < a
  d₂_pos : 0 < d₂
  d₂_lt : d₂ < d₁
  β₁_pos : 0 < β₁
  β₁_lt_one : β₁ < 1
  β₁_lt : β₁ < ((n : ℝ) - p) / (p * (p - 1))
  β₂_gt : ((n : ℝ) - p) / (p * (p - 1)) < β₂
  β₂_lt : β₂ < 1 / (2 - p)
  margin₁_pos : 0 < p - 1 - d₁ - a * (2 - p)
  margin₂_pos : 0 < (d₁ - d₂) / (β₂ - β₁) * (1 - β₁ * (2 - p)) -
    (a + d₁) * (2 - p)

/-- The explicit min-based choice of parameters for `p_* < p < 2`. -/
theorem parameters_exist {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : critical n < p) (hp2 : p < 2) : Nonempty (Parameters n p) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : 1 < p := by
    have hcrit : 1 < critical n :=
      (PParabolic.Perron.SodaCan.criticalExponent_bounds hn).1
    exact hcrit.trans hp
  have hp0 : 0 < p := by linarith
  let q := 2 - p
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  let b := ((n : ℝ) - p) / (p * (p - 1))
  have hden : 0 < p * (p - 1) := mul_pos hp0 (by linarith)
  have hb : 0 < b := div_pos (by linarith) hden
  have hpcrit : 2 * (n : ℝ) < p * (n + 1) := by
    have hcrit : 2 * (n : ℝ) / ((n : ℝ) + 1) < p := by
      simpa [critical, PParabolic.Perron.SodaCan.criticalExponent] using hp
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hcrit
  have hbq : b < 1 / q := by
    apply (div_lt_iff₀ hden).mpr
    rw [one_div_mul_eq_div]
    apply (lt_div_iff₀ hq).mpr
    dsimp [q]
    nlinarith
  let β₁ := min 1 b / 2
  let β₂ := (b + 1 / q) / 2
  have hβ₁ : 0 < β₁ := div_pos (lt_min zero_lt_one hb) (by norm_num)
  have hβ₁1 : β₁ < 1 := by dsimp [β₁]; linarith [min_le_left (1 : ℝ) b]
  have hβ₁b : β₁ < b := by dsimp [β₁]; linarith [min_le_right (1 : ℝ) b]
  have hβ₂b : b < β₂ := by dsimp [β₂]; linarith
  have hβ₂q : β₂ < 1 / q := by dsimp [β₂]; linarith
  let D := β₂ - β₁
  have hD : 0 < D := by dsimp [D]; linarith
  let B := 1 - β₁ * q
  have hB : 0 < B := by
    dsimp [B]
    nlinarith [mul_lt_mul_of_pos_right hβ₁1 hq]
  have hβ₂mul : 0 < 1 - β₂ * q := by
    have := (lt_div_iff₀ hq).mp hβ₂q
    linarith
  let d₁ := (p - 1) / 2
  have hd₁ : 0 < d₁ := by dsimp [d₁]; linarith
  have hroom : 0 < p - 1 - d₁ := by dsimp [d₁]; linarith
  let M := d₁ * (1 - β₂ * q) / D
  have hM : 0 < M := div_pos (mul_pos hd₁ hβ₂mul) hD
  let a := min ((p - 1 - d₁) / (4 * q)) (M / (4 * q))
  have ha : 0 < a := lt_min (div_pos hroom (by positivity)) (div_pos hM (by positivity))
  have haq₁ : a * q ≤ (p - 1 - d₁) / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * q)).mp
      (min_le_left ((p - 1 - d₁) / (4 * q)) (M / (4 * q)))
    dsimp [a]
    nlinarith only [this]
  have haq₂ : a * q ≤ M / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * q)).mp
      (min_le_right ((p - 1 - d₁) / (4 * q)) (M / (4 * q)))
    dsimp [a]
    nlinarith only [this]
  let d₂ := min (d₁ / 2) (M * D / (4 * B))
  have hd₂ : 0 < d₂ := lt_min (by positivity) (by positivity)
  have hd₂d₁ : d₂ < d₁ := (min_le_left _ _).trans_lt (by linarith)
  have hd₂B : d₂ * B / D ≤ M / 4 := by
    apply (div_le_iff₀ hD).mpr
    have := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp
      (min_le_right (d₁ / 2) (M * D / (4 * B)))
    dsimp [d₂]
    nlinarith only [this]
  have hid : (d₁ - d₂) / D * B - (a + d₁) * q = M - a * q - d₂ * B / D := by
    have hne : β₂ - β₁ ≠ 0 := hD.ne'
    dsimp only [M, B, D]
    field_simp [hne]
    ring
  refine ⟨⟨a, d₁, d₂, β₁, β₂, ha, hd₂, hd₂d₁, hβ₁, hβ₁1, hβ₁b,
    hβ₂b, hβ₂q, ?_, ?_⟩⟩
  · change 0 < p - 1 - d₁ - a * q
    linarith
  · change 0 < (d₁ - d₂) / D * B - (a + d₁) * q
    rw [hid]
    linarith

/-- The exponent in the first regional ratio bound is negative. -/
theorem requirement_one {n : ℕ} {p : ℝ} (P : Parameters n p) :
    P.a * (2 - p) + P.d₁ - (p - 1) < 0 := by
  have h := P.margin₁_pos
  linarith

/-- The exponent in the second regional ratio bound is negative. -/
theorem requirement_two {n : ℕ} {p : ℝ} (P : Parameters n p) :
    (P.a + P.d₁) * (2 - p) -
      (P.d₁ - P.d₂) / (P.β₂ - P.β₁) * (1 - P.β₁ * (2 - p)) < 0 := by
  have hden : 0 < P.β₂ - P.β₁ := by linarith [P.β₁_lt, P.β₂_gt]
  have h := P.margin₂_pos
  linarith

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

/- Donor: formal/SodaCan/Singular/Calculus.lean at e0a0e55b3934b70929110985784dc407477af8d3 (numeric logarithmic-mode calculus). -/

/-- Dimensionless time as a function of logarithmic radius. -/
noncomputable def Y (p ρ t : ℝ) : ℝ := (-t) * Real.exp (p * ρ)

/-- A logarithmic-power mode. -/
noncomputable def mode (p e β ρ t : ℝ) : ℝ := ρ ^ (-e) * Y p ρ t ^ β

/-- Its logarithmic derivative coefficient. -/
noncomputable def modeSlope (p e β ρ : ℝ) : ℝ := p * β - e / ρ

/-- Dimensionless time is positive in the interior. -/
theorem Y_pos (p ρ : ℝ) {t : ℝ} (ht : 0 < -t) : 0 < Y p ρ t :=
  mul_pos ht (Real.exp_pos _)

/-- Dimensionless time in the logarithmic radial coordinate is the SC2
space-time ratio. -/
theorem Y_eq_spaceTimeRatio {p r t : ℝ} (hr : 0 < r) :
    Y p (-Real.log r) t = PParabolic.Perron.SodaCan.spaceTimeRatio p r t := by
  rw [Y, PParabolic.Perron.SodaCan.spaceTimeRatio]
  have hexp : Real.exp (p * (-Real.log r)) = r ^ (-p) := by
    rw [Real.rpow_def_of_pos hr]
    congr 1
    ring
  rw [hexp, div_eq_mul_inv, ← Real.rpow_neg hr.le]

/-- Radius differentiation of the dimensionless time. -/
theorem Y_derivative (p ρ t : ℝ) :
    HasDerivAt (fun q => Y p q t) (p * Y p ρ t) ρ := by
  let r : ℝ := Real.exp (-ρ)
  have hr : 0 < r := Real.exp_pos _
  have hYfun : (fun s : ℝ => Y p s t) =
      (fun s => PParabolic.Perron.SodaCan.spaceTimeRatio p
        (Real.exp (-s)) t) := by
    funext s
    have hs : -Real.log (Real.exp (-s)) = s := by
      rw [Real.log_exp]
      ring
    calc
      _ = Y p (-Real.log (Real.exp (-s))) t :=
        congrArg (fun u => Y p u t) hs.symm
      _ = _ := Y_eq_spaceTimeRatio (Real.exp_pos _)
  have hinner : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-r) ρ := by
    have hraw := ((hasDerivAt_id ρ).neg).exp
    have heq : (fun s : ℝ => Real.exp (-s)) =ᶠ[𝓝 ρ]
        (fun s => Real.exp ((-id) s)) :=
      Filter.Eventually.of_forall fun s => by rfl
    have hraw' := hraw.congr_of_eventuallyEq heq
    have hderiv : Real.exp ((-id) ρ) * (-1) = -r := by simp [r]
    exact hraw'.congr_deriv hderiv
  have hratio := PParabolic.Perron.SodaCan.spaceTimeRatio_hasDerivAt_r
    (p := p) (r := r) (t := t) hr
  have hcomp := hratio.comp ρ hinner
  have hYval : Y p ρ t = PParabolic.Perron.SodaCan.spaceTimeRatio p r t := by
    simpa [r] using congrFun hYfun ρ
  have hderiv :
      (-p * PParabolic.Perron.SodaCan.spaceTimeRatio p r t / r) * (-r) =
        p * Y p ρ t := by
    rw [← hYval]
    field_simp [hr.ne']
  have hcomp' := hcomp.congr_deriv hderiv
  exact hcomp'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hYfun s)

/-- The source logarithmic radius agrees with the negative logarithm at
positive radius. -/
theorem logarithmicRadius_eq_neg_log {r : ℝ} (_hr : 0 < r) :
    PParabolic.Perron.SodaCan.logarithmicRadius r = -Real.log r := by
  rw [PParabolic.Perron.SodaCan.logarithmicRadius, one_div, Real.log_inv]

/-- Derive the negative-log derivative from the SC2 logarithmic-radius
interface. -/
theorem negLog_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => -Real.log s) (-1 / r) r := by
  have heq : (fun s : ℝ => -Real.log s) =ᶠ[𝓝 r]
      PParabolic.Perron.SodaCan.logarithmicRadius := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact (logarithmicRadius_eq_neg_log hs).symm
  exact (PParabolic.Perron.SodaCan.logarithmicRadius_hasDerivAt hr).congr_of_eventuallyEq heq

/-- First derivative of a mode with respect to logarithmic radius. -/
theorem mode_derivative (p e β : ℝ) {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < -t) :
    HasDerivAt (fun q => mode p e β q t)
      (mode p e β ρ t * modeSlope p e β ρ) ρ := by
  have hy := (power_derivative_quotient β (Y_pos p ρ ht)).comp ρ (Y_derivative p ρ t)
  convert! (power_derivative_quotient (-e) hρ).mul hy using 1
  dsimp [mode, modeSlope]
  field_simp [(Y_pos p ρ ht).ne']
  ring

/-- Derivative of the coefficient, including the positive inverse-square term. -/
theorem modeSlope_derivative (p e β : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (modeSlope p e β) (e / ρ ^ 2) ρ := by
  convert! ((hasDerivAt_const ρ e).div (hasDerivAt_id ρ) hρ).const_sub (p * β) using 1
  simp only [id_eq]
  ring

/-- The actual iterated derivative of a mode. -/
theorem mode_second (p e β : ℝ) {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < -t) :
    deriv (deriv (fun q => mode p e β q t)) ρ =
      mode p e β ρ t * ((modeSlope p e β ρ) ^ 2 + e / ρ ^ 2) := by
  have he : deriv (fun q => mode p e β q t) =ᶠ[𝓝 ρ]
      (fun q => mode p e β q t * modeSlope p e β q) := by
    filter_upwards [eventually_gt_nhds hρ] with q hq
    exact (mode_derivative p e β hq ht).deriv
  have hd := (mode_derivative p e β hρ ht).mul (modeSlope_derivative p e β hρ.ne')
  change HasDerivAt (fun q => mode p e β q t * modeSlope p e β q) _ ρ at hd
  rw [he.deriv_eq, hd.deriv]
  ring

/-- The time derivative of a mode. -/
theorem mode_time (p e β ρ : ℝ) {t : ℝ} (ht : 0 < -t) :
    HasDerivAt (fun s => mode p e β ρ s)
      (-Real.exp (p * ρ) * ρ ^ (-e) * β * Y p ρ t ^ (β - 1)) t := by
  have hr : 0 < Real.exp (-ρ) := Real.exp_pos _
  have hlog : -Real.log (Real.exp (-ρ)) = ρ := by
    rw [Real.log_exp]
    ring
  have hYfun : (fun s : ℝ => Y p ρ s) =
      (fun s => PParabolic.Perron.SodaCan.spaceTimeRatio p
        (Real.exp (-ρ)) s) := by
    funext s
    calc
      _ = Y p (-Real.log (Real.exp (-ρ))) s :=
        congrArg (fun u => Y p u s) hlog.symm
      _ = _ := Y_eq_spaceTimeRatio hr
  have hratio := PParabolic.Perron.SodaCan.spaceTimeRatio_hasDerivAt_t
    (p := p) (r := Real.exp (-ρ)) (t := t) hr
  have hpower : (Real.exp (-ρ)) ^ (-p) = Real.exp (p * ρ) := by
    rw [Real.rpow_def_of_pos hr, Real.log_exp]
    congr 1
    ring
  have hderiv : -(Real.exp (-ρ)) ^ (-p) = -Real.exp (p * ρ) := by
    rw [hpower]
  have hy := (hratio.congr_deriv hderiv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => congrFun hYfun s)
  convert! ((hy.rpow_const (Or.inl (Y_pos p ρ ht).ne')).const_mul (ρ ^ (-e))) using 1
  ring

/-- The scalar mode is smooth wherever both bases are positive. -/
theorem mode_smooth (p e β t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (ht : 0 < -t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => mode p e β q t) ρ := by
  have hy : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => Y p q t) ρ := by
    unfold Y
    fun_prop
  exact (contDiffAt_id.rpow_const_of_ne hρ.ne').mul
    (hy.rpow_const_of_ne (Y_pos p ρ ht).ne')

/- General-dimensional logarithmic radial identity from the donor calculus. -/

namespace Strict

/-- The fixed scalar profile, expressed as a base and two modes. -/
noncomputable def W (p a d₁ d₂ β₁ β₂ ρ t : ℝ) : ℝ :=
  ρ ^ (-a) - mode p (a + d₁) β₁ ρ t - mode p (a + d₂) β₂ ρ t

/-- The positive radial derivative coefficient. -/
noncomputable def radial (p a d₁ d₂ β₁ β₂ ρ y : ℝ) : ℝ :=
  a / ρ + ρ ^ (-d₁) * y ^ β₁ * (p * β₁ - (a + d₁) / ρ) +
    ρ ^ (-d₂) * y ^ β₂ * (p * β₂ - (a + d₂) / ρ)

/-- The constant coefficient in the linear radial expression. -/
noncomputable def leading (N p β : ℝ) : ℝ := p * β * (N - p - p * (p - 1) * β)
/-- The inverse-radius coefficient. -/
noncomputable def error₁ (N p e β : ℝ) : ℝ := e * (2 * (p - 1) * p * β - (N - p))
/-- The inverse-square coefficient. -/
noncomputable def error₂ (p e : ℝ) : ℝ := (p - 1) * e * (e + 1)
/-- The coefficient of a single correction in the linear radial expression. -/
noncomputable def coefficient (N p e β ρ : ℝ) : ℝ :=
  leading N p β + error₁ N p e β / ρ - error₂ p e / ρ ^ 2
/-- The normalized linear radial expression. -/
noncomputable def spatial (N p a d₁ d₂ β₁ β₂ ρ y : ℝ) : ℝ :=
  (N - p) * a / ρ + (p - 1) * a * (a + 1) / ρ ^ 2 +
    ρ ^ (-d₁) * y ^ β₁ * coefficient N p (a + d₁) β₁ ρ +
    ρ ^ (-d₂) * y ^ β₂ * coefficient N p (a + d₂) β₂ ρ

/-- Factoring the base power out of a correction mode. -/
theorem mode_factor (p a d β t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    mode p (a + d) β ρ t = ρ ^ (-a) * (ρ ^ (-d) * Y p ρ t ^ β) := by
  unfold mode
  rw [show -(a + d) = -a + -d by ring, Real.rpow_add hρ]
  ring

/-- The factored profile is the one in the manuscript. -/
theorem W_factor (p a d₁ d₂ β₁ β₂ t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    W p a d₁ d₂ β₁ β₂ ρ t =
      ρ ^ (-a) * (1 - ρ ^ (-d₁) * Y p ρ t ^ β₁ - ρ ^ (-d₂) * Y p ρ t ^ β₂) := by
  rw [W, mode_factor p a d₁ β₁ t hρ, mode_factor p a d₂ β₂ t hρ]
  ring

/-- Exact first derivative of the strict profile. -/
theorem W_derivative (p a d₁ d₂ β₁ β₂ : ℝ) {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < -t) :
    HasDerivAt (fun q => W p a d₁ d₂ β₁ β₂ q t)
      (-ρ ^ (-a) * radial p a d₁ d₂ β₁ β₂ ρ (Y p ρ t)) ρ := by
  convert! ((power_derivative_quotient (-a) hρ).sub
    (mode_derivative p (a + d₁) β₁ hρ ht)).sub (mode_derivative p (a + d₂) β₂ hρ ht) using 1
  rw [mode_factor p a d₁ β₁ t hρ, mode_factor p a d₂ β₂ t hρ]
  dsimp [radial, modeSlope]
  ring

/-- Scalar smoothness gives actual second derivatives. -/
theorem W_smooth (p a d₁ d₂ β₁ β₂ t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (ht : 0 < -t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => W p a d₁ d₂ β₁ β₂ q t) ρ :=
  ((contDiffAt_id.rpow_const_of_ne hρ.ne').sub (mode_smooth p (a + d₁) β₁ t hρ ht)).sub
    (mode_smooth p (a + d₂) β₂ t hρ ht)

/-- Exact second derivative, before collecting the coefficients. -/
theorem W_second (p a d₁ d₂ β₁ β₂ : ℝ) {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < -t) :
    deriv (deriv (fun q => W p a d₁ d₂ β₁ β₂ q t)) ρ =
      a * (a + 1) * ρ ^ (-a) / ρ ^ 2 -
        mode p (a + d₁) β₁ ρ t * ((modeSlope p (a + d₁) β₁ ρ) ^ 2 + (a + d₁) / ρ ^ 2) -
        mode p (a + d₂) β₂ ρ t * ((modeSlope p (a + d₂) β₂ ρ) ^ 2 + (a + d₂) / ρ ^ 2) := by
  have he : deriv (fun q => W p a d₁ d₂ β₁ β₂ q t) =ᶠ[𝓝 ρ]
      (fun q => -a * q ^ (-a) / q - mode p (a + d₁) β₁ q t * modeSlope p (a + d₁) β₁ q -
        mode p (a + d₂) β₂ q t * modeSlope p (a + d₂) β₂ q) := by
    filter_upwards [eventually_gt_nhds hρ] with q hq
    exact (((power_derivative_quotient (-a) hq).sub
      (mode_derivative p (a + d₁) β₁ hq ht)).sub (mode_derivative p (a + d₂) β₂ hq ht)).deriv
  have hbase := ((power_derivative_quotient (-a) hρ).const_mul (-a)).div (hasDerivAt_id ρ) hρ.ne'
  have h₁ := (mode_derivative p (a + d₁) β₁ hρ ht).mul (modeSlope_derivative p (a + d₁) β₁ hρ.ne')
  have h₂ := (mode_derivative p (a + d₂) β₂ hρ ht).mul (modeSlope_derivative p (a + d₂) β₂ hρ.ne')
  have hd := (hbase.sub h₁).sub h₂
  change HasDerivAt (fun q => -a * q ^ (-a) / q - mode p (a + d₁) β₁ q t * modeSlope p (a + d₁) β₁ q -
    mode p (a + d₂) β₂ q t * modeSlope p (a + d₂) β₂ q) _ ρ at hd
  rw [he.deriv_eq, hd.deriv]
  simp only [id_eq]
  field_simp
  ring

/-- Collecting the second and first derivatives gives exactly the appendix coefficients. -/
theorem W_linear (N p a d₁ d₂ β₁ β₂ : ℝ) {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < -t) :
    (p - 1) * deriv (deriv (fun q => W p a d₁ d₂ β₁ β₂ q t)) ρ -
      (N - p) * deriv (fun q => W p a d₁ d₂ β₁ β₂ q t) ρ =
      ρ ^ (-a) * spatial N p a d₁ d₂ β₁ β₂ ρ (Y p ρ t) := by
  rw [W_second p a d₁ d₂ β₁ β₂ hρ ht, (W_derivative p a d₁ d₂ β₁ β₂ hρ ht).deriv,
    mode_factor p a d₁ β₁ t hρ, mode_factor p a d₂ β₂ t hρ]
  dsimp [spatial, radial, coefficient, leading, error₁, error₂, modeSlope]
  field_simp
  ring

/-- The exact positive time derivative. -/
theorem W_time (p a d₁ d₂ β₁ β₂ : ℝ) {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < -t) :
    HasDerivAt (fun s => W p a d₁ d₂ β₁ β₂ ρ s)
      (Real.exp (p * ρ) * ρ ^ (-a) *
        (β₁ * ρ ^ (-d₁) * Y p ρ t ^ (β₁ - 1) + β₂ * ρ ^ (-d₂) * Y p ρ t ^ (β₂ - 1))) t := by
  convert! ((hasDerivAt_const t (ρ ^ (-a))).sub (mode_time p (a + d₁) β₁ ρ ht)).sub
    (mode_time p (a + d₂) β₂ ρ ht) using 1
  rw [show -(a + d₁) = -a + -d₁ by ring, show -(a + d₂) = -a + -d₂ by ring,
    Real.rpow_add hρ, Real.rpow_add hρ]
  ring

/-- The two leading spatial coefficients have opposite strict signs. -/
theorem leading_signs {n : ℕ} {p : ℝ} (hp : 1 < p) (P : Parameters n p) :
    0 < leading n p P.β₁ ∧ leading n p P.β₂ < 0 := by
  have hp0 : 0 < p := by linarith
  have hden : 0 < p * (p - 1) := mul_pos hp0 (by linarith)
  have hβ₂ : 0 < P.β₂ := P.β₁_pos.trans (P.β₁_lt.trans P.β₂_gt)
  have h₁ := (lt_div_iff₀ hden).mp P.β₁_lt
  have h₂ := (div_lt_iff₀ hden).mp P.β₂_gt
  constructor
  · exact mul_pos (mul_pos hp0 P.β₁_pos) (by nlinarith only [h₁])
  · exact mul_neg_of_pos_of_neg (mul_pos hp0 hβ₂) (by nlinarith only [h₂])

end Strict

namespace Strict

/-- A positive power correction, in the independent coordinates rho and y. -/
noncomputable def Z (d β ρ y : ℝ) : ℝ := ρ ^ (-d) * y ^ β
/-- Absolute coefficient error. -/
noncomputable def K (N p e β : ℝ) : ℝ := |error₁ N p e β| + error₂ p e
/-- Fixed lower coefficient for the radial derivative. -/
noncomputable def cr {n : ℕ} {p : ℝ} (P : Parameters n p) : ℝ :=
  min P.a (min (p * P.β₁ / 2) (p * P.β₂ / 2))
/-- Fixed negative spatial coefficient of the second correction. -/
noncomputable def cs {n : ℕ} {p : ℝ} (P : Parameters n p) : ℝ :=
  -leading n p P.β₂ / 2
/-- Fixed upper coefficient for the base and first correction. -/
noncomputable def Cs {n : ℕ} {p : ℝ} (P : Parameters n p) : ℝ :=
  max 1 (max (((n : ℝ) - p) * P.a + (p - 1) * P.a * (P.a + 1))
    (leading n p P.β₁ + K n p (P.a + P.d₁) P.β₁))
/-- One radius cutoff works for all time coordinates. -/
noncomputable def R₁ {n : ℕ} {p : ℝ} (P : Parameters n p) : ℝ :=
  max 1 (max (2 * (P.a + P.d₁) / (p * P.β₁))
    (max (2 * (P.a + P.d₂) / (p * P.β₂))
      (2 * K n p (P.a + P.d₂) P.β₂ / (-leading n p P.β₂))))

/-- All constants in the uniform spatial estimate are positive. -/
theorem constants_positive {n : ℕ} {p : ℝ} (hp : 1 < p) (P : Parameters n p) :
    0 < cr P ∧ 0 < cs P ∧ 0 < Cs P ∧ 1 ≤ R₁ P := by
  have hp0 : 0 < p := by linarith
  have hβ₁ := P.β₁_pos
  have hβ₂ : 0 < P.β₂ := P.β₁_pos.trans (P.β₁_lt.trans P.β₂_gt)
  exact ⟨lt_min P.a_pos (lt_min (by positivity) (by positivity)),
    div_pos (neg_pos.mpr (leading_signs hp P).2) (by norm_num),
    zero_lt_one.trans_le (le_max_left _ _), le_max_left _ _⟩

/-- The inverse-square error is bounded by one inverse power, uniformly for rho≥1. -/
theorem coefficient_error {E F ρ : ℝ} (hF : 0 ≤ F) (hρ : 1 ≤ ρ) :
    |E / ρ - F / ρ ^ 2| ≤ (|E| + F) / ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hsq : ρ ≤ ρ ^ 2 := by nlinarith
  calc
    |E / ρ - F / ρ ^ 2| ≤ |E / ρ| + |F / ρ ^ 2| := abs_sub _ _
    _ = |E| / ρ + F / ρ ^ 2 := by rw [abs_div, abs_of_pos hρ0, abs_of_nonneg (by positivity : 0 ≤ F / ρ ^ 2)]
    _ ≤ |E| / ρ + F / ρ := add_le_add_right (div_le_div_of_nonneg_left hF hρ0 hsq) _
    _ = (|E| + F) / ρ := by ring

/-- The radial slope of each correction is bounded below by half its limiting slope. -/
theorem slope_lower {p e β ρ : ℝ} (_he : 0 ≤ e) (hpb : 0 < p * β)
    (hρ : 0 < ρ) (hcut : 2 * e / (p * β) ≤ ρ) :
    p * β / 2 ≤ p * β - e / ρ := by
  have h := (div_le_iff₀ hpb).mp hcut
  have heρ : e / ρ ≤ p * β / 2 := (div_le_iff₀ hρ).mpr (by nlinarith only [h])
  linarith

/-- The complete spatial estimate, with one explicit cutoff independent of y. -/
theorem spatial_bounds {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p < 2)
    (P : Parameters n p) {ρ y : ℝ} (hρ : R₁ P ≤ ρ) (hy : 0 < y) :
    cr P * (1 / ρ + Z P.d₁ P.β₁ ρ y + Z P.d₂ P.β₂ ρ y) ≤
        radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y ∧
    spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y ≤
        Cs P * (1 / ρ + Z P.d₁ P.β₁ ρ y) - cs P * Z P.d₂ P.β₂ ρ y := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < p := by linarith
  have hnp : 0 < (n : ℝ) - p := by linarith
  have ha := P.a_pos
  have hd₂ := P.d₂_pos
  have hp1 : 0 < p - 1 := by linarith
  have hd₁ : 0 < P.d₁ := P.d₂_pos.trans P.d₂_lt
  have hβ₁ := P.β₁_pos
  have hβ₂ : 0 < P.β₂ := P.β₁_pos.trans (P.β₁_lt.trans P.β₂_gt)
  have hρ1 : 1 ≤ ρ := (constants_positive hp P).2.2.2.trans hρ
  have hρ0 : 0 < ρ := by linarith
  have hcut₁ : 2 * (P.a + P.d₁) / (p * P.β₁) ≤ ρ :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hρ
  have hcut₂ : 2 * (P.a + P.d₂) / (p * P.β₂) ≤ ρ :=
    (le_trans (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans hρ
  have hcutK : 2 * K n p (P.a + P.d₂) P.β₂ / (-leading n p P.β₂) ≤ ρ :=
    (le_trans (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans hρ
  have hZ₁ : 0 ≤ Z P.d₁ P.β₁ ρ y := by unfold Z; positivity
  have hZ₂ : 0 ≤ Z P.d₂ P.β₂ ρ y := by unfold Z; positivity
  have hF₁ : 0 ≤ error₂ p (P.a + P.d₁) := by unfold error₂; positivity
  have hF₂ : 0 ≤ error₂ p (P.a + P.d₂) := by unfold error₂; positivity
  constructor
  · have hs₁ := slope_lower (by positivity : 0 ≤ P.a + P.d₁) (mul_pos hp0 P.β₁_pos) hρ0 hcut₁
    have hs₂ := slope_lower (by positivity : 0 ≤ P.a + P.d₂) (mul_pos hp0 hβ₂) hρ0 hcut₂
    have hc₀ : cr P ≤ P.a := min_le_left _ _
    have hc₁ : cr P ≤ p * P.β₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hc₂ : cr P ≤ p * P.β₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have ha := div_le_div_of_nonneg_right hc₀ hρ0.le
    have h₁ := mul_le_mul_of_nonneg_left (hc₁.trans hs₁) hZ₁
    have h₂ := mul_le_mul_of_nonneg_left (hc₂.trans hs₂) hZ₂
    change cr P / ρ ≤ P.a / ρ at ha
    change Z P.d₁ P.β₁ ρ y * cr P ≤ _ at h₁
    change Z P.d₂ P.β₂ ρ y * cr P ≤ _ at h₂
    dsimp only [radial]
    change _ ≤ P.a / ρ + Z P.d₁ P.β₁ ρ y * _ + Z P.d₂ P.β₂ ρ y * _
    linear_combination ha + h₁ + h₂
  · have hK₁ : 0 ≤ K n p (P.a + P.d₁) P.β₁ := add_nonneg (abs_nonneg _) hF₁
    have hK₂ : 0 ≤ K n p (P.a + P.d₂) P.β₂ := add_nonneg (abs_nonneg _) hF₂
    have he₁ := (le_abs_self _).trans (coefficient_error (E := error₁ n p (P.a + P.d₁) P.β₁) hF₁ hρ1)
    have he₂ := (le_abs_self _).trans (coefficient_error (E := error₁ n p (P.a + P.d₂) P.β₂) hF₂ hρ1)
    have hKρ₁ : K n p (P.a + P.d₁) P.β₁ / ρ ≤ K n p (P.a + P.d₁) P.β₁ :=
      div_le_self hK₁ hρ1
    have hKρ₂ : K n p (P.a + P.d₂) P.β₂ / ρ ≤ -leading n p P.β₂ / 2 := by
      apply (div_le_iff₀ hρ0).mpr
      have h := (div_le_iff₀ (neg_pos.mpr (leading_signs hp P).2)).mp hcutK
      nlinarith only [h]
    have hc₁ : coefficient n p (P.a + P.d₁) P.β₁ ρ ≤ Cs P := by
      have hmax : leading n p P.β₁ + K n p (P.a + P.d₁) P.β₁ ≤ Cs P :=
        (le_max_right _ _).trans (le_max_right _ _)
      dsimp only [coefficient]
      change _ ≤ K n p (P.a + P.d₁) P.β₁ / ρ at he₁
      linarith
    have hc₂ : coefficient n p (P.a + P.d₂) P.β₂ ρ ≤ -cs P := by
      dsimp only [coefficient, cs]
      change _ ≤ K n p (P.a + P.d₂) P.β₂ / ρ at he₂
      linarith
    have hbase : ((n : ℝ) - p) * P.a / ρ + (p - 1) * P.a * (P.a + 1) / ρ ^ 2 ≤ Cs P / ρ := by
      have hF : 0 ≤ (p - 1) * P.a * (P.a + 1) := by positivity
      have hsq : ρ ≤ ρ ^ 2 := by nlinarith
      have h := div_le_div_of_nonneg_left hF hρ0 hsq
      have hmax : ((n : ℝ) - p) * P.a + (p - 1) * P.a * (P.a + 1) ≤ Cs P :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hh := div_le_div_of_nonneg_right hmax hρ0.le
      rw [add_div] at hh
      linarith only [hh, h]
    have h₁ := mul_le_mul_of_nonneg_left hc₁ hZ₁
    have h₂ := mul_le_mul_of_nonneg_left hc₂ hZ₂
    dsimp only [spatial]
    change _ + Z P.d₁ P.β₁ ρ y * _ + Z P.d₂ P.β₂ ρ y * _ ≤ _
    linear_combination hbase + h₁ + h₂

end Strict

namespace Strict

/-- A negative power reverses the radial lower bound. -/
theorem flux_bound {p R S c C A : ℝ} (hp : p < 2)
    (hc : 0 < c) (hA : 0 < A) (hS : 0 ≤ S)
    (hR : c * A ≤ R) (hSC : S ≤ C * A) :
    R ^ (p - 2) * S ≤ C * c ^ (p - 2) * A ^ (p - 1) := by
  have hh := Real.rpow_le_rpow_of_nonpos (mul_pos hc hA) hR (by linarith : p - 2 ≤ 0)
  calc
    R ^ (p - 2) * S ≤ (c * A) ^ (p - 2) * S := mul_le_mul_of_nonneg_right hh hS
    _ ≤ (c * A) ^ (p - 2) * (C * A) := mul_le_mul_of_nonneg_left hSC (by positivity)
    _ = C * c ^ (p - 2) * A ^ (p - 1) := by
      rw [Real.mul_rpow hc.le hA.le]
      have he : A ^ (p - 2) * A = A ^ (p - 1) := by
        rw [← Real.rpow_add_one hA.ne']
        congr 1
        ring
      calc
        _ = C * c ^ (p - 2) * (A ^ (p - 2) * A) := by ring
        _ = _ := by rw [he]

/-- When the linear spatial expression is positive, the second correction is
controlled by the first correction and the base term. -/
theorem positive_spatial_controls_second {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp : 1 < p) (hp2 : p < 2) (P : Parameters n p) {ρ y : ℝ}
    (hρ : R₁ P ≤ ρ) (hy : 0 < y)
    (hS : 0 < spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) :
    cs P * Z P.d₂ P.β₂ ρ y < Cs P * (1 / ρ + Z P.d₁ P.β₁ ρ y) := by
  have h := (spatial_bounds hn hp hp2 P hρ hy).2
  linarith

/-- A uniform upper bound for the normalized spatial flux in the positive case. -/
theorem normalized_flux_bound {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp : 1 < p) (hp2 : p < 2) (P : Parameters n p) {ρ y : ℝ}
    (hρ : R₁ P ≤ ρ) (hy : 0 < y)
    (hS : 0 ≤ spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) :
    (radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) ^ (p - 2) *
        spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y ≤
      Cs P * (cr P) ^ (p - 2) * (1 / ρ + Z P.d₁ P.β₁ ρ y) ^ (p - 1) := by
  obtain ⟨hc, hcs, _, hR⟩ := constants_positive hp P
  obtain ⟨hgrad, hsp⟩ := spatial_bounds hn hp hp2 P hρ hy
  have hρ0 : 0 < ρ := zero_lt_one.trans_le (hR.trans hρ)
  have hZ₁ : 0 ≤ Z P.d₁ P.β₁ ρ y := by unfold Z; positivity
  have hZ₂ : 0 ≤ Z P.d₂ P.β₂ ρ y := by unfold Z; positivity
  apply flux_bound hp2 hc (add_pos_of_pos_of_nonneg (by positivity) hZ₁) hS
  · have h := mul_nonneg hc.le hZ₂
    nlinarith only [hgrad, h]
  · have h := mul_nonneg hcs.le hZ₂
    linarith

/-- The small first-correction region has an inverse-radius majorant. -/
theorem small_region_flux {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp : 1 < p) (hp2 : p < 2) (P : Parameters n p) {ρ y : ℝ}
    (hρ : R₁ P ≤ ρ) (hy : 0 < y)
    (hS : 0 ≤ spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y)
    (hsmall : Z P.d₁ P.β₁ ρ y ≤ 1 / ρ) :
    (radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) ^ (p - 2) *
        spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y ≤
      Cs P * (cr P) ^ (p - 2) * (2 / ρ) ^ (p - 1) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le ((constants_positive hp P).2.2.2.trans hρ)
  have hZ₁ : 0 ≤ Z P.d₁ P.β₁ ρ y := by unfold Z; positivity
  have hcr := (constants_positive hp P).1
  apply (normalized_flux_bound hn hp hp2 P hρ hy hS).trans
  apply mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linear_combination hsmall) (by linarith))
  exact mul_nonneg (constants_positive hp P).2.2.1.le (by positivity)

/-- In the large first-correction region, positivity forces a strict comparison
between the two correction modes. -/
theorem large_region_comparison {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp : 1 < p) (hp2 : p < 2) (P : Parameters n p) {ρ y : ℝ}
    (hρ : R₁ P ≤ ρ) (hy : 0 < y)
    (hS : 0 < spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y)
    (hlarge : 1 / ρ < Z P.d₁ P.β₁ ρ y) :
    Z P.d₂ P.β₂ ρ y < (2 * Cs P / cs P) * Z P.d₁ P.β₁ ρ y := by
  have h := positive_spatial_controls_second hn hp hp2 P hρ hy hS
  have hc := (constants_positive hp P).2.2.1
  have hcs := (constants_positive hp P).2.1
  have hh := mul_lt_mul_of_pos_left hlarge hc
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ hcs).mpr
  nlinarith only [h, hh]

/-- The large first-correction region has a power-of-mode majorant. -/
theorem large_region_flux {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp : 1 < p) (hp2 : p < 2) (P : Parameters n p) {ρ y : ℝ}
    (hρ : R₁ P ≤ ρ) (hy : 0 < y)
    (hS : 0 ≤ spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y)
    (hlarge : 1 / ρ ≤ Z P.d₁ P.β₁ ρ y) :
    (radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) ^ (p - 2) *
        spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y ≤
      Cs P * (cr P) ^ (p - 2) * (2 * Z P.d₁ P.β₁ ρ y) ^ (p - 1) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le ((constants_positive hp P).2.2.2.trans hρ)
  have hZ₁ : 0 ≤ Z P.d₁ P.β₁ ρ y := by unfold Z; positivity
  have hcr := (constants_positive hp P).1
  apply (normalized_flux_bound hn hp hp2 P hρ hy hS).trans
  apply mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith only [hlarge]) (by linarith))
  exact mul_nonneg (constants_positive hp P).2.2.1.le (by positivity)

end Strict

namespace Strict

/-- Normalize a quotient of positive two-variable monomials. -/
theorem monomial_quotient {r y C β : ℝ} (hr : 0 < r) (hy : 0 < y) (hC : 0 < C)
    (_hβ : β ≠ 0) (a b d u e f : ℝ) :
    r ^ a * (C * r ^ b * y ^ d) ^ u / (β * r ^ e * y ^ f) =
      C ^ u / β * r ^ (a + b * u - e) * y ^ (d * u - f) := by
  rw [Real.mul_rpow (by positivity : 0 ≤ C * r ^ b) (Real.rpow_nonneg hy.le d),
    Real.mul_rpow hC.le (Real.rpow_nonneg hr.le b), ← Real.rpow_mul hr.le, ← Real.rpow_mul hy.le]
  calc
    _ = C ^ u / β * ((r ^ a * r ^ (b * u)) / r ^ e) * (y ^ (d * u) / y ^ f) := by ring
    _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_sub hr, ← Real.rpow_sub hy]

/-- Normalized time derivative, with the common positive factor removed. -/
noncomputable def time (_p _a d₁ d₂ β₁ β₂ ρ y : ℝ) : ℝ :=
  β₁ * ρ ^ (-d₁) * y ^ (β₁ - 1) + β₂ * ρ ^ (-d₂) * y ^ (β₂ - 1)

/-- The positive flux/time ratio. -/
noncomputable def ratio {n : ℕ} {p : ℝ} (P : Parameters n p) (ρ y : ℝ) : ℝ :=
  ρ ^ (P.a * (2 - p)) *
    ((radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) ^ (p - 2) *
      spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) /
        time p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y

/-- First margin, exactly as in the parameter construction. -/
noncomputable def m₁ {n : ℕ} {p : ℝ} (P : Parameters n p) : ℝ := p - 1 - P.d₁ - P.a * (2 - p)
/-- Second margin. -/
noncomputable def m₂ {n : ℕ} {p : ℝ} (P : Parameters n p) : ℝ :=
  (P.d₁ - P.d₂) / (P.β₂ - P.β₁) * (1 - P.β₁ * (2 - p)) - (P.a + P.d₁) * (2 - p)
/-- Common constant in the first ratio estimate. -/
noncomputable def A₁ {n : ℕ} {p : ℝ} (P : Parameters n p) : ℝ :=
  Cs P * cr P ^ (p - 2) * (2 : ℝ) ^ (p - 1) / P.β₁
/-- Common constant in the second ratio estimate. -/
noncomputable def A₂ {n : ℕ} {p : ℝ} (P : Parameters n p) : ℝ :=
  A₁ P * (2 * Cs P / cs P) ^ ((1 - P.β₁ * (2 - p)) / (P.β₂ - P.β₁))

/-- Replacing the denominator by its first positive summand. -/
theorem ratio_le_first {n : ℕ} {p : ℝ} (_hp : 1 < p) (P : Parameters n p) {ρ y F : ℝ}
    (hρ : 0 < ρ) (hy : 0 < y)
    (hS : 0 ≤ spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y)
    (hF : (radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) ^ (p - 2) *
      spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y ≤ F)
    (hgrad : 0 < radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) :
    ratio P ρ y ≤ ρ ^ (P.a * (2 - p)) * F /
      (P.β₁ * ρ ^ (-P.d₁) * y ^ (P.β₁ - 1)) := by
  have hβ₁ := P.β₁_pos
  have hβ₂ : 0 < P.β₂ := P.β₁_pos.trans (P.β₁_lt.trans P.β₂_gt)
  have hT : 0 < P.β₁ * ρ ^ (-P.d₁) * y ^ (P.β₁ - 1) := by positivity
  have hTle : P.β₁ * ρ ^ (-P.d₁) * y ^ (P.β₁ - 1) ≤ time p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y := by
    unfold time
    exact le_add_of_nonneg_right (by positivity)
  unfold ratio
  apply (div_le_div_of_nonneg_left (by positivity) hT hTle).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by positivity)) hT.le

/-- The radial coefficient is strictly positive beyond the fixed cutoff. -/
theorem radial_positive {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p < 2)
    (P : Parameters n p) {ρ y : ℝ} (hρ : R₁ P ≤ ρ) (hy : 0 < y) :
    0 < radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le ((constants_positive hp P).2.2.2.trans hρ)
  have hZ₁ : 0 < Z P.d₁ P.β₁ ρ y := by unfold Z; positivity
  have hZ₂ : 0 < Z P.d₂ P.β₂ ρ y := by unfold Z; positivity
  exact (mul_pos (constants_positive hp P).1 (by positivity)).trans_le
    (spatial_bounds hn hp hp2 P hρ hy).1

/-- The first region has decay with the first positive margin. -/
theorem small_ratio {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p < 2)
    (P : Parameters n p) {ρ y : ℝ} (hρ : R₁ P ≤ ρ) (hy : 0 < y) (hy1 : y ≤ 1)
    (hS : 0 ≤ spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y)
    (hsmall : Z P.d₁ P.β₁ ρ y ≤ 1 / ρ) :
    ratio P ρ y ≤ A₁ P * ρ ^ (-m₁ P) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le ((constants_positive hp P).2.2.2.trans hρ)
  have h := ratio_le_first hp P hρ0 hy hS (small_region_flux hn hp hp2 P hρ hy hS hsmall)
    (radial_positive hn hp hp2 P hρ hy)
  have he := monomial_quotient hρ0 hy (by norm_num : (0 : ℝ) < 2) P.β₁_pos.ne'
    (P.a * (2 - p)) (-1) 0 (p - 1) (-P.d₁) (P.β₁ - 1)
  simp only [Real.rpow_zero, mul_one, Real.rpow_neg_one, ← div_eq_mul_inv] at he
  have he' : ρ ^ (P.a * (2 - p)) * (Cs P * cr P ^ (p - 2) * (2 / ρ) ^ (p - 1)) /
      (P.β₁ * ρ ^ (-P.d₁) * y ^ (P.β₁ - 1)) = A₁ P * ρ ^ (-m₁ P) * y ^ (1 - P.β₁) := by
    calc
      _ = (Cs P * cr P ^ (p - 2)) * (ρ ^ (P.a * (2 - p)) * (2 / ρ) ^ (p - 1) /
        (P.β₁ * ρ ^ (-P.d₁) * y ^ (P.β₁ - 1))) := by ring
      _ = _ := by
        rw [he]
        have hexp : P.a * (2 - p) + -1 * (p - 1) - -P.d₁ = -m₁ P := by dsimp [m₁]; ring
        rw [hexp, show (0 : ℝ) * (p - 1) - (P.β₁ - 1) = 1 - P.β₁ by ring]
        dsimp [A₁]
        ring
  rw [he'] at h
  have hyb := Real.rpow_le_one hy.le hy1 (sub_nonneg.mpr P.β₁_lt_one.le)
  have hA : 0 ≤ A₁ P * ρ ^ (-m₁ P) := by
    have hC := (constants_positive hp P).2.2.1
    have hc := (constants_positive hp P).1
    have hb := P.β₁_pos
    unfold A₁
    positivity
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left hyb hA)

/-- The large-region mode comparison gives the required power bound on y. -/
theorem large_region_y {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p < 2)
    (P : Parameters n p) {ρ y : ℝ} (hρ : R₁ P ≤ ρ) (hy : 0 < y)
    (hS : 0 < spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y)
    (hlarge : 1 / ρ < Z P.d₁ P.β₁ ρ y) :
    y ^ (1 - P.β₁ * (2 - p)) ≤
      (2 * Cs P / cs P) ^ ((1 - P.β₁ * (2 - p)) / (P.β₂ - P.β₁)) *
        ρ ^ (-(P.d₁ - P.d₂) * ((1 - P.β₁ * (2 - p)) / (P.β₂ - P.β₁))) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le ((constants_positive hp P).2.2.2.trans hρ)
  have hD : 0 < P.β₂ - P.β₁ := sub_pos.mpr (P.β₁_lt.trans P.β₂_gt)
  have hq : 0 < 2 - p := by linarith
  have hB : 0 < 1 - P.β₁ * (2 - p) := by
    have hh := mul_lt_mul_of_pos_right P.β₁_lt_one hq
    nlinarith only [hh, hp]
  have hC := (constants_positive hp P).2.2.1
  have hcs := (constants_positive hp P).2.1
  have hH : 0 < 2 * Cs P / cs P := by positivity
  have hZ₁ : 0 < Z P.d₁ P.β₁ ρ y := by unfold Z; positivity
  have hh := (div_lt_iff₀ hZ₁).mpr (large_region_comparison hn hp hp2 P hρ hy hS hlarge)
  have hid : Z P.d₂ P.β₂ ρ y / Z P.d₁ P.β₁ ρ y =
      ρ ^ (P.d₁ - P.d₂) * y ^ (P.β₂ - P.β₁) := by
    unfold Z
    rw [mul_div_mul_comm, ← Real.rpow_sub hρ0, ← Real.rpow_sub hy]
    congr 2
    ring
  rw [hid] at hh
  have hyD : y ^ (P.β₂ - P.β₁) ≤ (2 * Cs P / cs P) * ρ ^ (-(P.d₁ - P.d₂)) := by
    rw [Real.rpow_neg hρ0.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hρ0 _)).mpr
    nlinarith only [hh]
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hy.le _) hyD (div_pos hB hD).le
  rw [← Real.rpow_mul hy.le, mul_div_cancel₀ _ hD.ne',
    Real.mul_rpow hH.le (Real.rpow_nonneg hρ0.le _), ← Real.rpow_mul hρ0.le] at hpow
  exact hpow

/-- The second region has decay with the second positive margin. -/
theorem large_ratio {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p < 2)
    (P : Parameters n p) {ρ y : ℝ} (hρ : R₁ P ≤ ρ) (hy : 0 < y)
    (hS : 0 < spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y)
    (hlarge : 1 / ρ < Z P.d₁ P.β₁ ρ y) :
    ratio P ρ y ≤ A₂ P * ρ ^ (-m₂ P) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le ((constants_positive hp P).2.2.2.trans hρ)
  have hc := (constants_positive hp P).1
  have hC := (constants_positive hp P).2.2.1
  have hb := P.β₁_pos
  have hA : 0 < A₁ P := by unfold A₁; positivity
  have h := ratio_le_first hp P hρ0 hy hS.le (large_region_flux hn hp hp2 P hρ hy hS.le hlarge.le)
    (radial_positive hn hp hp2 P hρ hy)
  have he := monomial_quotient hρ0 hy (by norm_num : (0 : ℝ) < 2) hb.ne'
    (P.a * (2 - p)) (-P.d₁) P.β₁ (p - 1) (-P.d₁) (P.β₁ - 1)
  have he' : ρ ^ (P.a * (2 - p)) * (Cs P * cr P ^ (p - 2) * (2 * Z P.d₁ P.β₁ ρ y) ^ (p - 1)) /
      (P.β₁ * ρ ^ (-P.d₁) * y ^ (P.β₁ - 1)) =
      A₁ P * ρ ^ ((P.a + P.d₁) * (2 - p)) * y ^ (1 - P.β₁ * (2 - p)) := by
    calc
      _ = (Cs P * cr P ^ (p - 2)) * (ρ ^ (P.a * (2 - p)) * (2 * ρ ^ (-P.d₁) * y ^ P.β₁) ^ (p - 1) /
        (P.β₁ * ρ ^ (-P.d₁) * y ^ (P.β₁ - 1))) := by dsimp [Z]; rw [mul_assoc (2 : ℝ)]; ring
      _ = _ := by
        rw [he, show P.a * (2 - p) + -P.d₁ * (p - 1) - -P.d₁ = (P.a + P.d₁) * (2 - p) by ring,
          show P.β₁ * (p - 1) - (P.β₁ - 1) = 1 - P.β₁ * (2 - p) by ring]
        dsimp [A₁]
        ring
  rw [he'] at h
  apply h.trans
  have hh := mul_le_mul_of_nonneg_left (large_region_y hn hp hp2 P hρ hy hS hlarge)
    (show 0 ≤ A₁ P * ρ ^ ((P.a + P.d₁) * (2 - p)) by positivity)
  convert! hh using 1
  dsimp [A₂, m₂]
  rw [show A₁ P * ρ ^ ((P.a + P.d₁) * (2 - p)) *
      ((2 * Cs P / cs P) ^ ((1 - P.β₁ * (2 - p)) / (P.β₂ - P.β₁)) *
        ρ ^ (-(P.d₁ - P.d₂) * ((1 - P.β₁ * (2 - p)) / (P.β₂ - P.β₁)))) =
      (A₁ P * (2 * Cs P / cs P) ^ ((1 - P.β₁ * (2 - p)) / (P.β₂ - P.β₁))) *
        (ρ ^ ((P.a + P.d₁) * (2 - p)) *
          ρ ^ (-(P.d₁ - P.d₂) * ((1 - P.β₁ * (2 - p)) / (P.β₂ - P.β₁)))) by ring,
      ← Real.rpow_add hρ0]
  congr 2
  ring

/-- The two positive margins give a single cutoff for all time coordinates. -/
theorem uniform_ratio {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p < 2)
    (P : Parameters n p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, R₁ P ≤ R ∧ ∀ ρ ≥ R, ∀ y, 0 < y → y ≤ 1 →
      0 < spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y → ratio P ρ y ≤ δ := by
  have hlim₁ : Tendsto (fun ρ : ℝ => A₁ P * ρ ^ (-m₁ P)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (show 0 < m₁ P from P.margin₁_pos)).const_mul (A₁ P)
  have hlim₂ : Tendsto (fun ρ : ℝ => A₂ P * ρ ^ (-m₂ P)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (show 0 < m₂ P from P.margin₂_pos)).const_mul (A₂ P)
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((hlim₁.eventually (gt_mem_nhds hδ)).and
    (hlim₂.eventually (gt_mem_nhds hδ)))
  refine ⟨max (R₁ P) R, le_max_left _ _, fun ρ hρ y hy hy1 hS => ?_⟩
  have hρcut := (le_max_left (R₁ P) R).trans hρ
  have hdecay := hR ρ ((le_max_right _ _).trans hρ)
  by_cases hs : Z P.d₁ P.β₁ ρ y ≤ 1 / ρ
  · exact (small_ratio hn hp hp2 P hρcut hy hy1 hS.le hs).trans hdecay.1.le
  · exact (large_ratio hn hp hp2 P hρcut hy hS (lt_of_not_ge hs)).trans hdecay.2.le

/-- The same uniform decay with strict room below the target. -/
theorem uniform_ratio_lt {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 < p)
    (hp2 : p < 2) (P : Parameters n p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, R₁ P ≤ R ∧ ∀ ρ ≥ R, ∀ y, 0 < y → y ≤ 1 →
      0 < spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y → ratio P ρ y < δ := by
  have hhalf : 0 < δ / 2 := by positivity
  obtain ⟨R, hR, hcut⟩ := uniform_ratio hn hp hp2 P hhalf
  refine ⟨R, hR, fun ρ hρ y hy hy1 hS => ?_⟩
  exact (hcut ρ hρ y hy hy1 hS).trans_lt (by linarith)

end Strict

/-! The fixed two-region profile and its native positive-radius PDE data. -/

/-- The strict singular profile on space-time. -/
noncomputable def profile {n : ℕ} {p : ℝ} (P : Parameters n p)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂
    (-Real.log (PParabolic.spatialLength z.1)) z.2

/-- The strict profile in the logarithmic-radius coordinate supplied by SC2. -/
theorem profile_eq_logarithmicRadius {n : ℕ} {p : ℝ} (P : Parameters n p)
    {z : PParabolic.Space n × ℝ} (hr : 0 < PParabolic.spatialLength z.1) :
    profile P z = Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂
      (PParabolic.Perron.SodaCan.logarithmicRadius (PParabolic.spatialLength z.1)) z.2 := by
  rw [profile, ← logarithmicRadius_eq_neg_log hr]

/-- Dimensionless time is bounded by one on the closed unit cusp away from
the vertex. -/
theorem closed_coordinates {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 < p)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ closure (PParabolic.Examples.cuspDomain (n := n) p 1))
    (hne : z ≠ 0) :
    0 < PParabolic.spatialLength z.1 ∧
      0 ≤ Y p (-Real.log (PParabolic.spatialLength z.1)) z.2 ∧
      Y p (-Real.log (PParabolic.spatialLength z.1)) z.2 ≤ 1 := by
  obtain ⟨_, _, _, hcoords, _⟩ :=
    PParabolic.Examples.sodaCan_geometry_all_parameters hn p 1 hp
      (by norm_num)
  obtain ⟨ht0, ht, hr⟩ := hcoords z hz
  have hrpos : 0 < PParabolic.spatialLength z.1 := by
    by_contra hnot
    have hrzero : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
    have htime : -z.2 = 0 := by
      rw [hrzero, Real.zero_rpow (by linarith : p ≠ 0)] at ht
      simp only [one_mul] at ht
      linarith
    have hnorm : ‖PParabolic.HilbertVec.ofVec z.1‖ = 0 := by
        rw [← PParabolic.Analysis.spatialLength_eq_norm, hrzero]
    have hv : PParabolic.HilbertVec.ofVec z.1 = 0 := norm_eq_zero.mp hnorm
    have hx : z.1 = 0 := by
      apply funext
      intro i
      have hi := congrArg (fun v : PParabolic.HilbertVec n => v i) hv
      simpa [PParabolic.HilbertVec.ofVec] using hi
    have htzero : z.2 = 0 := by linarith [htime]
    exact hne (Prod.ext hx htzero)
  have hy : 0 ≤ -z.2 / PParabolic.spatialLength z.1 ^ p :=
    div_nonneg (by linarith) (by positivity)
  have hy1 : -z.2 / PParabolic.spatialLength z.1 ^ p ≤ 1 := by
    apply (div_le_one (Real.rpow_pos_of_pos hrpos p)).mpr
    simpa using ht
  have hratio := Y_eq_spaceTimeRatio (p := p)
    (r := PParabolic.spatialLength z.1) (t := z.2) hrpos
  rw [hratio, PParabolic.Perron.SodaCan.spaceTimeRatio]
  exact ⟨hrpos, hy, hy1⟩

/-- The profile vanishes at the cusp vertex. -/
theorem profile_zero {n : ℕ} {p : ℝ} (P : Parameters n p) :
    profile P (0 : PParabolic.Space n × ℝ) = 0 := by
  have ha := P.a_pos
  have hd₁ := P.d₂_pos.trans P.d₂_lt
  have hd₂ := P.d₂_pos
  have hβ₂ : 0 < P.β₂ := P.β₁_pos.trans (P.β₁_lt.trans P.β₂_gt)
  have hlen : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    simp
  simp only [profile, Prod.fst_zero, Prod.snd_zero, hlen, Real.log_zero,
    neg_zero, Strict.W, mode, Y]
  simp only [zero_mul]
  rw [Real.zero_rpow (by linarith : -P.a ≠ 0),
    Real.zero_rpow (by linarith : -(P.a + P.d₁) ≠ 0),
    Real.zero_rpow (by linarith : -(P.a + P.d₂) ≠ 0),
    Real.zero_rpow P.β₁_pos.ne', Real.zero_rpow hβ₂.ne']
  ring

/-- Smoothness of the profile in the open cusp. -/
theorem profile_smooth {n : ℕ} {p : ℝ} (hp : 0 < p) (P : Parameters n p)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) p 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (profile P) z := by
  rcases hz with ⟨ht, htime, hspace⟩
  have hr : 0 < PParabolic.spatialLength z.1 := by
    by_contra hnot
    have hzero : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
    rw [hzero, Real.zero_rpow (by linarith : p ≠ 0)] at htime
    linarith
  have hr1 : PParabolic.spatialLength z.1 < 1 := by
    by_contra hnot
    have hone : 1 ≤ PParabolic.spatialLength z.1 := le_of_not_gt hnot
    have hpow : 1 ≤ PParabolic.spatialLength z.1 ^ p := Real.one_le_rpow hone hp.le
    have hspace' : PParabolic.spatialLength z.1 ^ p < 1 := by simpa using hspace
    linarith
  have hρ : 0 < -Real.log (PParabolic.spatialLength z.1) :=
    neg_pos.mpr (Real.log_neg hr hr1)
  have hxv : PParabolic.HilbertVec.ofVec z.1 ≠ 0 := by
    intro h
    have hzero : PParabolic.spatialLength z.1 = 0 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, h, norm_zero]
    exact hr.ne' hzero
  have hvec : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec w.1) z :=
    ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
  have hlen : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : PParabolic.Space n × ℝ => PParabolic.spatialLength w.1) z := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hvec.norm ℝ hxv
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : PParabolic.Space n × ℝ => -Real.log (PParabolic.spatialLength w.1)) z :=
    (hlen.log hr.ne').neg
  have hy : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : PParabolic.Space n × ℝ =>
        Y p (-Real.log (PParabolic.spatialLength w.1)) w.2) z :=
    contDiffAt_snd.neg.mul ((contDiffAt_const.mul hlog).exp)
  have hypos : 0 < Y p (-Real.log (PParabolic.spatialLength z.1)) z.2 :=
    Y_pos p _ ht
  exact ((hlog.rpow_const_of_ne hρ.ne').sub
    ((hlog.rpow_const_of_ne hρ.ne').mul (hy.rpow_const_of_ne hypos.ne'))).sub
      ((hlog.rpow_const_of_ne hρ.ne').mul (hy.rpow_const_of_ne hypos.ne'))

noncomputable def radialSlice {n : ℕ} {p : ℝ} (P : Parameters n p)
    (t r : ℝ) : ℝ :=
  Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂ (-Real.log r) t

/-- The first radial derivative after the logarithmic change of variables. -/
theorem radialSlice_derivative {n : ℕ} {p : ℝ} (P : Parameters n p)
    {r t : ℝ} (hr : 0 < r) (hρ : 0 < -Real.log r) (ht : 0 < -t) :
    HasDerivAt (radialSlice P t)
      ((-(-Real.log r) ^ (-P.a) *
        Strict.radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ (-Real.log r)
          (Y p (-Real.log r) t)) * -r⁻¹) r := by
  have hlog := negLog_hasDerivAt hr
  have h := (Strict.W_derivative p P.a P.d₁ P.d₂ P.β₁ P.β₂ hρ ht).comp r hlog
  change HasDerivAt (fun s => Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂
    ((-Real.log) s) t) _ r
  simpa [Function.comp_def, Pi.neg_apply, div_eq_mul_inv] using h

/-- The second radial derivative under the same change of variables. -/
theorem radialSlice_second {n : ℕ} {p : ℝ} (P : Parameters n p)
    {r t : ℝ} (hr : 0 < r) (hρ : 0 < -Real.log r) (ht : 0 < -t) :
    deriv (deriv (radialSlice P t)) r =
      (deriv (deriv (fun ρ => Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ t))
          (-Real.log r) +
        deriv (fun ρ => Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ t)
          (-Real.log r)) / r ^ 2 := by
  let g : ℝ → ℝ := fun ρ => Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ t
  let f : ℝ → ℝ := radialSlice P t
  have hWtop : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g (-Real.log r) := by
    simpa [g] using Strict.W_smooth p P.a P.d₁ P.d₂ P.β₁ P.β₂ t hρ ht
  have hW : ContDiffAt ℝ (2 : WithTop ℕ∞) g (-Real.log r) :=
    hWtop.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ by exact le_top))
  have hW' : ContDiffAt ℝ (1 : WithTop ℕ∞) (deriv g) (-Real.log r) :=
    hW.derivWithin (m := (1 : WithTop ℕ∞))
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞))
  have hW'' := (hW'.differentiableAt (by norm_num)).hasDerivAt
  have hlog := (Real.hasDerivAt_log hr.ne').neg
  have hnear : deriv f =ᶠ[𝓝 r]
      (fun s => -1 * (deriv g (-Real.log s) / s)) := by
    filter_upwards [eventually_gt_nhds hr,
      ((Real.continuousAt_log hr.ne').neg.eventually (Ioi_mem_nhds hρ))]
      with s hsr hsρ
    have hlog' := negLog_hasDerivAt hsr
    have hfirst := (Strict.W_derivative p P.a P.d₁ P.d₂ P.β₁ P.β₂ hsρ ht).comp s hlog'
    have hWval : deriv g (-Real.log s) =
        -(-Real.log s) ^ (-P.a) *
          Strict.radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ (-Real.log s)
            (Y p (-Real.log s) t) := by
      simpa [g] using (Strict.W_derivative p P.a P.d₁ P.d₂ P.β₁ P.β₂ hsρ ht).deriv
    have hfirstval := hfirst.deriv
    have hfirstval' : deriv (fun x => Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂
        ((-Real.log) x) t) s = deriv g ((-Real.log) s) * (-s⁻¹) := by
      calc
        _ = -(-Real.log s) ^ (-P.a) *
            Strict.radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ (-Real.log s)
              (Y p (-Real.log s) t) * (-s⁻¹) := by
          simpa [Function.comp_def, Pi.neg_apply, div_eq_mul_inv] using hfirstval
        _ = deriv g ((-Real.log) s) * (-s⁻¹) := by
          simp only [Pi.neg_apply]
          rw [← hWval]
    have hval : deriv f s = deriv g (-Real.log s) * (-1 / s) := by
      change deriv (fun x => Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂
        ((-Real.log) x) t) s = _
      rw [hfirstval']
      convert (by ring : deriv g ((-Real.log) s) * (-s⁻¹) =
        deriv g ((-Real.log) s) * (-1 / s)) using 1
      rfl
    change deriv f s = -1 * (deriv g (-Real.log s) / s)
    rw [hval]
    ring
  have hcomp := hW''.comp r hlog
  have hquot := hcomp.div (hasDerivAt_id r) hr.ne'
  simp only [Function.comp_def, id_eq] at hquot
  change HasDerivAt (fun s => deriv g (-Real.log s) / s) _ r at hquot
  have hderiv := hquot.const_mul (-1)
  rw [hnear.deriv_eq, hderiv.deriv]
  simp only [g]
  field_simp [hr.ne']
  ring_nf
  simp only [Pi.neg_apply]

private theorem profile_contDiffAt_two {n : ℕ} {p : ℝ} (_hp : 0 < p)
    (P : Parameters n p) {z : PParabolic.Space n × ℝ}
    (hr : 0 < PParabolic.spatialLength z.1)
    (hρ : 0 < -Real.log (PParabolic.spatialLength z.1)) (ht : 0 < -z.2) :
    ContDiffAt ℝ 2 (profile P) z := by
  have hxv : PParabolic.HilbertVec.ofVec z.1 ≠ 0 := by
    intro h
    have hzero : PParabolic.spatialLength z.1 = 0 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, h, norm_zero]
    exact hr.ne' hzero
  have hvec : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec w.1) z :=
    ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
  have hlen : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : PParabolic.Space n × ℝ => PParabolic.spatialLength w.1) z := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hvec.norm ℝ hxv
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : PParabolic.Space n × ℝ => -Real.log (PParabolic.spatialLength w.1)) z :=
    (hlen.log hr.ne').neg
  have hy : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : PParabolic.Space n × ℝ =>
        Y p (-Real.log (PParabolic.spatialLength w.1)) w.2) z :=
    contDiffAt_snd.neg.mul ((contDiffAt_const.mul hlog).exp)
  have hypos : 0 < Y p (-Real.log (PParabolic.spatialLength z.1)) z.2 :=
    Y_pos p _ ht
  have hfull : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (profile P) z := by
    exact ((hlog.rpow_const_of_ne hρ.ne').sub
      ((hlog.rpow_const_of_ne hρ.ne').mul (hy.rpow_const_of_ne hypos.ne'))).sub
        ((hlog.rpow_const_of_ne hρ.ne').mul (hy.rpow_const_of_ne hypos.ne'))
  exact hfull.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ by exact le_top))

private theorem testSpatialGradient_profile_eq_radial {n : ℕ} {p : ℝ}
    (hp : 0 < p) (P : Parameters n p) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x)
    (hρ : 0 < -Real.log (PParabolic.spatialLength x)) (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (profile P) (x, t) =
      PParabolic.Equation.Internal.radialSliceGradient (radialSlice P t) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (profile P) (x, t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ (fun y : PParabolic.Space n => radialSlice P t
      (PParabolic.spatialLength y)) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)
  let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hF := (profile_contDiffAt_two hp P
    (z := (x, t)) hr hρ ht).differentiableAt (by norm_num)
  have hslice : (fun y : PParabolic.Space n => radialSlice P t
      (PParabolic.spatialLength y)) = (profile P) ∘ e := by
    funext y
    rfl
  rw [hslice, fderiv_comp x hF he.differentiableAt]
  have hederiv : fderiv ℝ e x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0 := by
    simp [e, DifferentiableAt.fderiv_prodMk]
  rw [hederiv]
  rfl

private theorem contDiffAt_testSpatialGradient {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (hfd : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1 (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z := by
  have hfd' : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    hfd.fderiv_right (m := 1) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hcoords : ContDiffAt ℝ 1
      (fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
        fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z := by
    apply contDiffAt_pi.mpr
    intro i
    exact hfd'.clm_apply contDiffAt_const
  change ContDiffAt ℝ 1
    (PParabolic.HilbertVec.ofVecL n ∘ fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
      fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) z
  exact ((PParabolic.HilbertVec.ofVecL n).contDiff.contDiffAt.comp z hcoords)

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

private theorem spaceTimeSpatialDivergence_eq_slice_local {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {x : PParabolic.Space n} {t : ℝ} (hF : ContDiffAt ℝ 1 F (x, t)) :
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
    have hFiCD : ContDiffAt ℝ 1 (fun z : PParabolic.Space n × ℝ => F z i) (x, t) := by
      change ContDiffAt ℝ 1
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i ∘ F) (x, t)
      exact (((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).contDiff).contDiffAt.comp
        (x, t) hF)
    have hFi := hFiCD.differentiableAt (by norm_num)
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

private theorem profile_gradient_ne_zero {n : ℕ} {p : ℝ} (hp : 0 < p)
    (P : Parameters n p) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x)
    (hρ : 0 < -Real.log (PParabolic.spatialLength x)) (ht : 0 < -t)
    (hrad : 0 < Strict.radial p P.a P.d₁ P.d₂ P.β₁ P.β₂
      (-Real.log (PParabolic.spatialLength x))
      (Y p (-Real.log (PParabolic.spatialLength x)) t)) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (profile P) (x, t) ≠ 0 := by
  rw [testSpatialGradient_profile_eq_radial hp P hr hρ ht]
  have hsliceCD : ContDiffAt ℝ 1 (radialSlice P t)
      (PParabolic.spatialLength x) := by
    have htop : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (radialSlice P t) (PParabolic.spatialLength x) := by
      have hlog : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          (fun s : ℝ => -Real.log s) (PParabolic.spatialLength x) :=
        (contDiffAt_id.log hr.ne').neg
      change ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun s => Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂ (-Real.log s) t)
        (PParabolic.spatialLength x)
      exact (Strict.W_smooth p P.a P.d₁ P.d₂ P.β₁ P.β₂ t hρ ht).comp
        (PParabolic.spatialLength x) hlog
    exact htop.of_le (WithTop.coe_le_coe.mpr (by norm_num : (1 : ℕ∞) ≤ ⊤))
  have hsliceDiff := hsliceCD.differentiableAt (by norm_num)
  rw [PParabolic.Equation.Internal.radialSliceGradient_eq _ _ hr hsliceDiff]
  have hfirst := (radialSlice_derivative P hr hρ ht).deriv
  have hfirstValue : deriv (radialSlice P t) (PParabolic.spatialLength x) =
      (-Real.log (PParabolic.spatialLength x)) ^ (-P.a) *
        Strict.radial p P.a P.d₁ P.d₂ P.β₁ P.β₂
          (-Real.log (PParabolic.spatialLength x))
          (Y p (-Real.log (PParabolic.spatialLength x)) t) /
        PParabolic.spatialLength x := by
    rw [hfirst]
    field_simp [hr.ne']
  have hcoef : deriv (radialSlice P t) (PParabolic.spatialLength x) /
      PParabolic.spatialLength x ≠ 0 := by
    rw [hfirstValue]
    have hnum : 0 < ((-Real.log (PParabolic.spatialLength x)) ^ (-P.a) *
        Strict.radial p P.a P.d₁ P.d₂ P.β₁ P.β₂
          (-Real.log (PParabolic.spatialLength x))
          (Y p (-Real.log (PParabolic.spatialLength x)) t)) :=
      mul_pos (Real.rpow_pos_of_pos hρ _) hrad
    exact div_ne_zero (div_ne_zero hnum.ne' hr.ne') hr.ne'
  have hvec : PParabolic.HilbertVec.ofVec x ≠ 0 := by
    intro he
    have hzero : PParabolic.spatialLength x = 0 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, he, norm_zero]
    exact hr.ne' hzero
  exact smul_ne_zero hcoef hvec

private theorem profile_flux_divergence_eq_radial {n : ℕ} {p : ℝ}
    (hp : 0 < p) (P : Parameters n p) (q : PParabolic.Exponent)
    {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x)
    (hρ : 0 < -Real.log (PParabolic.spatialLength x)) (ht : 0 < -t)
    (hrad : 0 < Strict.radial p P.a P.d₁ P.d₂ P.β₁ P.β₂
      (-Real.log (PParabolic.spatialLength x))
      (Y p (-Real.log (PParabolic.spatialLength x)) t)) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux q
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (profile P) y)) (x, t) =
      PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux q
          (PParabolic.Equation.Internal.radialSliceGradient (radialSlice P t) y)) x := by
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux q
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (profile P) y)
  have hprof := profile_contDiffAt_two hp P (z := (x, t)) hr hρ ht
  have hgrad := contDiffAt_testSpatialGradient hprof
  have hgradne := profile_gradient_ne_zero hp P hr hρ ht hrad
  have hF : ContDiffAt ℝ 1 F (x, t) := by
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux q ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (profile P)) (x, t)
    exact (pFlux_contDiffAt_nonzero q _ hgradne).comp (x, t) hgrad
  have hjoint := spaceTimeSpatialDivergence_eq_slice_local hF
  have hlength : Continuous
      (fun y : PParabolic.Space n => PParabolic.spatialLength y) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,
      PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hnear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      0 < PParabolic.spatialLength y :=
    hlength.continuousAt.eventually (Ioi_mem_nhds hr)
  have hlogNear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      0 < -Real.log (PParabolic.spatialLength y) := by
    have hcont : ContinuousAt (fun y : PParabolic.Space n =>
        -Real.log (PParabolic.spatialLength y)) x :=
      ((Real.continuousAt_log hr.ne').comp hlength.continuousAt).neg
    exact hcont.eventually (Ioi_mem_nhds hρ)
  have hcoordinate (i : Fin n) :
      (fun y : PParabolic.Space n => F (y, t) i) =ᶠ[𝓝 x]
        (fun y => PParabolic.Equation.pFlux q
          (PParabolic.Equation.Internal.radialSliceGradient (radialSlice P t) y) i) := by
    filter_upwards [hnear, hlogNear] with y hyr hyρ
    simp only [F]
    rw [testSpatialGradient_profile_eq_radial hp P hyr hyρ ht]
  have hslice : PParabolic.Equation.spatialDivergence (fun y => F (y, t)) x =
      PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux q
          (PParabolic.Equation.Internal.radialSliceGradient (radialSlice P t) y)) x := by
    unfold PParabolic.Equation.spatialDivergence
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hcoordinate i).fderiv_eq
  change PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x, t) = _
  rw [hjoint]
  exact hslice

private theorem profile_timeDerivative {n : ℕ} (q : PParabolic.Exponent)
    (P : Parameters n q.val) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x)
    (hρ : 0 < -Real.log (PParabolic.spatialLength x)) (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (profile P) (x, t) =
      PParabolic.spatialLength x ^ (-q.val) *
        (-Real.log (PParabolic.spatialLength x)) ^ (-P.a) *
        Strict.time q.val P.a P.d₁ P.d₂ P.β₁ P.β₂
          (-Real.log (PParabolic.spatialLength x))
          (Y q.val (-Real.log (PParabolic.spatialLength x)) t) := by
  change fderiv ℝ (profile P) (x, t) (0, 1) = _
  let e : ℝ → PParabolic.Space n × ℝ := fun s => (x, s)
  have he : HasDerivAt e (0, 1) t := by
    simpa [e] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hp0 : 0 < q.val := zero_lt_one.trans q.one_lt
  let r := PParabolic.spatialLength x
  have hρlog : 0 < PParabolic.Perron.SodaCan.logarithmicRadius r := by
    rw [logarithmicRadius_eq_neg_log hr]
    exact hρ
  have hprof := (profile_contDiffAt_two hp0 P
    (z := (x, t)) hr hρ ht).differentiableAt (by norm_num)
  have hcomp := hprof.hasFDerivAt.comp_hasDerivAt t he
  have hslice : (fun s => profile P (x, s)) =
      (fun s => Strict.W q.val P.a P.d₁ P.d₂ P.β₁ P.β₂
        (PParabolic.Perron.SodaCan.logarithmicRadius r) s) := by
    funext s
    exact profile_eq_logarithmicRadius P hr
  have hcompDeriv : deriv (fun s => profile P (x, s)) t =
      fderiv ℝ (profile P) (x, t) (0, 1) := hcomp.deriv
  have hYeq : Y q.val
      (PParabolic.Perron.SodaCan.logarithmicRadius r) t =
      PParabolic.Perron.SodaCan.spaceTimeRatio q.val r t := by
    rw [logarithmicRadius_eq_neg_log hr]
    exact Y_eq_spaceTimeRatio hr
  have hexp : Real.exp
      (q.val * PParabolic.Perron.SodaCan.logarithmicRadius r) =
      r ^ (-q.val) := by
    rw [Y, PParabolic.Perron.SodaCan.spaceTimeRatio,
      div_eq_mul_inv, ← Real.rpow_neg hr.le] at hYeq
    exact mul_left_cancel₀ ht.ne' hYeq
  calc
    _ = deriv (fun s => profile P (x, s)) t := hcompDeriv.symm
    _ = _ := by
      rw [hslice,
        (Strict.W_time q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ hρlog ht).deriv,
        hexp, logarithmicRadius_eq_neg_log hr]
      simp [Strict.time, r]

private theorem radialSlice_contDiffAt_two {n : ℕ} {p : ℝ}
    (P : Parameters n p) {r t : ℝ} (hr : 0 < r)
    (hρ : 0 < -Real.log r) (ht : 0 < -t) :
    ContDiffAt ℝ 2 (radialSlice P t) r := by
  have hlog : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun s : ℝ => -Real.log s) r := (contDiffAt_id.log hr.ne').neg
  have hfull : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (radialSlice P t) r := by
    change ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun s => Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂ (-Real.log s) t) r
    exact (Strict.W_smooth p P.a P.d₁ P.d₂ P.β₁ P.β₂ t hρ ht).comp r hlog
  exact hfull.of_le (WithTop.coe_le_coe.mpr (by norm_num : (2 : ℕ∞) ≤ ⊤))

private theorem radialSlice_spatial_bracket {n : ℕ} {p : ℝ}
    (P : Parameters n p) {r t : ℝ} (hr : 0 < r)
    (hρ : 0 < -Real.log r) (ht : 0 < -t) :
    (p - 1) * deriv (deriv (radialSlice P t)) r +
        ((n : ℝ) - 1) * deriv (radialSlice P t) r / r =
      (-Real.log r) ^ (-P.a) *
        Strict.spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ (-Real.log r) (Y p (-Real.log r) t) /
          r ^ 2 := by
  let ρ := -Real.log r
  let y := Y p ρ t
  have hfirstW : deriv (radialSlice P t) r =
      -deriv (fun s => Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂ s t) ρ / r := by
    rw [(radialSlice_derivative P hr hρ ht).deriv,
      (Strict.W_derivative p P.a P.d₁ P.d₂ P.β₁ P.β₂ hρ ht).deriv]
    field_simp [hr.ne']
  have hlin := Strict.W_linear n p P.a P.d₁ P.d₂ P.β₁ P.β₂ hρ ht
  calc
    _ = ((p - 1) * deriv (deriv (fun s => Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂ s t)) ρ -
          ((n : ℝ) - p) * deriv (fun s => Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂ s t) ρ) /
          r ^ 2 := by
      rw [radialSlice_second P hr hρ ht, hfirstW]
      field_simp [hr.ne']
      ring
    _ = _ := by
      rw [hlin]

private theorem strict_rpow_flux_normalize {a p r ρ R S : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hR : 0 < R) :
    (ρ ^ (-a) * R / r) ^ (p - 2) * (ρ ^ (-a) * S / r ^ 2) =
      r ^ (-p) * ρ ^ (-a) * (ρ ^ (a * (2 - p)) * R ^ (p - 2) * S) := by
  have hρa : 0 < ρ ^ (-a) := Real.rpow_pos_of_pos hρ _
  rw [Real.div_rpow (mul_nonneg hρa.le hR.le) hr.le,
    Real.mul_rpow hρa.le hR.le,
    ← Real.rpow_mul hρ.le,
    div_eq_mul_inv, div_eq_mul_inv,
    ← Real.rpow_neg hr.le, ← Real.rpow_natCast,
    ← Real.rpow_neg hr.le]
  have hρleft : ρ ^ (-a * (p - 2)) * ρ ^ (-a) =
      ρ ^ (-a + a * (2 - p)) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hρright : ρ ^ (-a) * ρ ^ (a * (2 - p)) =
      ρ ^ (-a + a * (2 - p)) := by
    rw [← Real.rpow_add hρ]
  have hsumr : r ^ (-(p - 2)) * r ^ (-2 : ℝ) = r ^ (-p) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  calc
    _ = (ρ ^ (-a * (p - 2)) * ρ ^ (-a)) * R ^ (p - 2) * S *
        (r ^ (-(p - 2)) * r ^ (-2 : ℝ)) := by ring
    _ = ρ ^ (-a + a * (2 - p)) * R ^ (p - 2) * S * r ^ (-p) := by
      rw [hρleft, hsumr]
    _ = r ^ (-p) * (ρ ^ (-a) * ρ ^ (a * (2 - p))) * R ^ (p - 2) * S := by
      rw [← hρright]
      ring
    _ = _ := by ring

private theorem radialSlice_derivative_value {n : ℕ} {p : ℝ}
    (P : Parameters n p) {r t : ℝ} (hr : 0 < r)
    (hρ : 0 < -Real.log r) (ht : 0 < -t) :
    deriv (radialSlice P t) r = (-Real.log r) ^ (-P.a) *
      Strict.radial p P.a P.d₁ P.d₂ P.β₁ P.β₂ (-Real.log r)
        (Y p (-Real.log r) t) / r := by
  rw [(radialSlice_derivative P hr hρ ht).deriv]
  field_simp [hr.ne']

private theorem profile_spatial_divergence {n : ℕ} (q : PParabolic.Exponent)
    (P : Parameters n q.val) (hn : 2 ≤ n) (hp2 : q.val < 2)
    {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x)
    (hρ : 0 < -Real.log (PParabolic.spatialLength x)) (ht : 0 < -t)
    (hcut : Strict.R₁ P ≤ -Real.log (PParabolic.spatialLength x)) :
    PParabolic.Equation.spatialDivergence
      (fun y => PParabolic.Equation.pFlux q
        (PParabolic.Equation.Internal.radialSliceGradient (radialSlice P t) y)) x =
      PParabolic.spatialLength x ^ (-q.val) *
        (-Real.log (PParabolic.spatialLength x)) ^ (-P.a) *
        ((-Real.log (PParabolic.spatialLength x)) ^ (P.a * (2 - q.val)) *
          (Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂
            (-Real.log (PParabolic.spatialLength x))
            (Y q.val (-Real.log (PParabolic.spatialLength x)) t)) ^ (q.val - 2) *
          Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂
            (-Real.log (PParabolic.spatialLength x))
            (Y q.val (-Real.log (PParabolic.spatialLength x)) t)) := by
  let r := PParabolic.spatialLength x
  let ρ := -Real.log r
  let y := Y q.val ρ t
  let f := radialSlice P t
  have hrpos : 0 < r := by dsimp [r]; exact hr
  have hy : 0 < y := Y_pos q.val ρ ht
  have hrad : 0 < Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y :=
    Strict.radial_positive hn q.one_lt hp2 P hcut hy
  have hf2 : ContDiffAt ℝ 2 f r := by
    simpa [f, r] using radialSlice_contDiffAt_two P hr hρ ht
  have hf1 : ContDiffAt ℝ 1 f r := hf2.of_le (by norm_num)
  have hf' : ContDiffAt ℝ 1 (deriv f) r :=
    hf2.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hsecond : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
    (hf'.differentiableAt (by norm_num)).hasDerivAt
  have hfirst := radialSlice_derivative_value P hr hρ ht
  have hfirstpos : 0 < deriv f r := by
    rw [hfirst]
    positivity
  have hdivLog := radial_spatial_divergence_log_factorization
    q hf1 hr hsecond hfirstpos.ne'
  have hbracket := radialSlice_spatial_bracket P hr hρ ht
  have hbracketLog :
      (q.val - 1) * (r * (deriv f r + r * deriv (deriv f) r)) +
        ((n : ℝ) - q.val) * (r * deriv f r) =
      ρ ^ (-P.a) * Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y := by
    have hbracket' :
        (q.val - 1) * deriv (deriv f) r + ((n : ℝ) - 1) * deriv f r / r =
          ρ ^ (-P.a) *
            Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y / r ^ 2 := by
      simpa [f, r, ρ, y] using hbracket
    calc
      _ = r ^ 2 *
          ((q.val - 1) * deriv (deriv f) r + ((n : ℝ) - 1) * deriv f r / r) := by
        field_simp [hrpos.ne']
        ring
      _ = r ^ 2 * (ρ ^ (-P.a) *
          Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y / r ^ 2) := by
        rw [hbracket']
      _ = _ := by field_simp [hrpos.ne']
  have hdivLog' : PParabolic.Equation.spatialDivergence
      (fun y => PParabolic.Equation.pFlux q
        (PParabolic.Equation.Internal.radialSliceGradient f y)) x =
      r ^ (-q.val) * |r * deriv f r| ^ (q.val - 2) *
        (ρ ^ (-P.a) *
          Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) := by
    calc
      _ = r ^ (-q.val) * |r * deriv f r| ^ (q.val - 2) *
          ((q.val - 1) * (r * (deriv f r + r * deriv (deriv f) r)) +
            ((n : ℝ) - q.val) * (r * deriv f r)) := by
        simpa [f, r] using hdivLog
      _ = _ := by rw [hbracketLog]
  have hpow : |r * deriv f r| ^ (q.val - 2) =
      r ^ (q.val - 2) * |deriv f r| ^ (q.val - 2) := by
    rw [abs_mul, abs_of_pos hr,
      Real.mul_rpow hr.le (abs_nonneg (deriv f r))]
  have hscale : r ^ (-q.val) * r ^ (q.val - 2) = 1 / r ^ 2 := by
    have hpower : r ^ (-q.val) * r ^ (q.val - 2) = r ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hrpos]
      congr 1
      ring
    have hrpow2 : r ^ (2 : ℝ) = r ^ 2 := by
      have htwo : (2 : ℝ) = (↑(2 : ℕ) : ℝ) := by norm_num
      rw [htwo, Real.rpow_natCast]
    calc
      _ = r ^ (-2 : ℝ) := hpower
      _ = 1 / r ^ 2 := by
        rw [Real.rpow_neg hrpos.le, hrpow2, one_div]
  have hdiv' : PParabolic.Equation.spatialDivergence
      (fun y => PParabolic.Equation.pFlux q
        (PParabolic.Equation.Internal.radialSliceGradient f y)) x =
      |deriv f r| ^ (q.val - 2) *
        (ρ ^ (-P.a) * Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y / r ^ 2) := by
    calc
      _ = r ^ (-q.val) * |r * deriv f r| ^ (q.val - 2) *
          (ρ ^ (-P.a) *
            Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) := hdivLog'
      _ = |deriv f r| ^ (q.val - 2) *
          (ρ ^ (-P.a) * Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y / r ^ 2) := by
        rw [hpow]
        calc
          _ = (r ^ (-q.val) * r ^ (q.val - 2)) *
              |deriv f r| ^ (q.val - 2) *
              (ρ ^ (-P.a) *
                Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) := by ring
          _ = _ := by rw [hscale]; field_simp [hrpos.ne']
  rw [abs_of_pos hfirstpos] at hdiv'
  have hfirstValue : deriv f r = ρ ^ (-P.a) *
      Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y / r := by
    simpa [f, r, ρ, y] using radialSlice_derivative_value P hr hρ ht
  rw [hfirstValue] at hdiv'
  have hnorm := strict_rpow_flux_normalize (a := P.a) (p := q.val) (r := r)
    (ρ := ρ)
    (R := Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y)
    (S := Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) hr hρ hrad
  calc
    _ = _ := hdiv'
    _ = _ := by simpa [r, ρ, y] using hnorm

private theorem profile_residual_nonneg {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (P : Parameters n q.val) (hp2 : q.val < 2)
    {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x)
    (hρ : 0 < -Real.log (PParabolic.spatialLength x)) (ht : 0 < -t)
    (hcut : Strict.R₁ P ≤ -Real.log (PParabolic.spatialLength x))
    (hcomp : 0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂
        (-Real.log (PParabolic.spatialLength x))
        (Y q.val (-Real.log (PParabolic.spatialLength x)) t) →
      Strict.ratio P (-Real.log (PParabolic.spatialLength x))
        (Y q.val (-Real.log (PParabolic.spatialLength x)) t) ≤ 1) :
    0 ≤ PParabolic.Equation.classicalResidual q (profile P) (x, t) := by
  let r := PParabolic.spatialLength x
  let ρ := -Real.log r
  let y := Y q.val ρ t
  let S := Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y
  let N := ρ ^ (P.a * (2 - q.val)) *
    ((Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) ^ (q.val - 2) * S)
  have hρpos : 0 < ρ := by dsimp [ρ]; exact hρ
  have hy : 0 < y := by dsimp [y]; exact Y_pos q.val ρ ht
  have hβ₂ : 0 < P.β₂ := P.β₁_pos.trans (P.β₁_lt.trans P.β₂_gt)
  have hrad : 0 < Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y :=
    Strict.radial_positive hn q.one_lt hp2 P hcut (Y_pos q.val ρ ht)
  have htimepos : 0 < Strict.time q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y := by
    dsimp [Strict.time]
    apply add_pos
    · exact mul_pos (mul_pos P.β₁_pos (Real.rpow_pos_of_pos hρpos _))
        (Real.rpow_pos_of_pos hy _)
    · exact mul_pos (mul_pos hβ₂ (Real.rpow_pos_of_pos hρpos _))
        (Real.rpow_pos_of_pos hy _)
  have hNle : N ≤ Strict.time q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y := by
    by_cases hS : 0 < S
    · have hratio := hcomp (by simpa [S, ρ, y] using hS)
      change ρ ^ (P.a * (2 - q.val)) *
        ((Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) ^ (q.val - 2) * S) /
        Strict.time q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y ≤ 1 at hratio
      exact (div_le_one htimepos).mp hratio
    · have hS' : S ≤ 0 := le_of_not_gt hS
      have hradpow : 0 ≤
          (Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) ^ (q.val - 2) := by
        positivity
      have hN : N ≤ 0 := by
        dsimp [N]
        exact mul_nonpos_of_nonneg_of_nonpos
          (Real.rpow_nonneg hρpos.le _)
          (mul_nonpos_of_nonneg_of_nonpos hradpow hS')
      exact hN.trans htimepos.le
  have hfac : 0 ≤ r ^ (-q.val) * ρ ^ (-P.a) := by positivity
  rw [PParabolic.Equation.classicalResidual,
    profile_timeDerivative q P hr hρ ht,
    profile_flux_divergence_eq_radial q.pos P q hr hρ ht hrad,
    profile_spatial_divergence q P hn hp2 hr hρ ht hcut]
  have hprod := mul_nonneg hfac (sub_nonneg.mpr hNle)
  dsimp [N, S, r, ρ, y] at hprod ⊢
  linear_combination hprod

private theorem profile_residual_pos {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (P : Parameters n q.val) (hp2 : q.val < 2)
    {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x)
    (hρ : 0 < -Real.log (PParabolic.spatialLength x)) (ht : 0 < -t)
    (hcut : Strict.R₁ P ≤ -Real.log (PParabolic.spatialLength x))
    (hcomp : 0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂
        (-Real.log (PParabolic.spatialLength x))
        (Y q.val (-Real.log (PParabolic.spatialLength x)) t) →
      Strict.ratio P (-Real.log (PParabolic.spatialLength x))
        (Y q.val (-Real.log (PParabolic.spatialLength x)) t) < 1) :
    0 < PParabolic.Equation.classicalResidual q (profile P) (x, t) := by
  let r := PParabolic.spatialLength x
  let ρ := -Real.log r
  let y := Y q.val ρ t
  let S := Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y
  let N := ρ ^ (P.a * (2 - q.val)) *
    ((Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) ^ (q.val - 2) * S)
  have hρpos : 0 < ρ := by dsimp [ρ]; exact hρ
  have hy : 0 < y := by dsimp [y]; exact Y_pos q.val ρ ht
  have hβ₂ : 0 < P.β₂ := P.β₁_pos.trans (P.β₁_lt.trans P.β₂_gt)
  have hrad : 0 < Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y :=
    Strict.radial_positive hn q.one_lt hp2 P hcut hy
  have htimepos : 0 < Strict.time q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y := by
    dsimp [Strict.time]
    apply add_pos
    · exact mul_pos (mul_pos P.β₁_pos (Real.rpow_pos_of_pos hρpos _))
        (Real.rpow_pos_of_pos hy _)
    · exact mul_pos (mul_pos hβ₂ (Real.rpow_pos_of_pos hρpos _))
        (Real.rpow_pos_of_pos hy _)
  have hNlt : N < Strict.time q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y := by
    by_cases hS : 0 < S
    · have hratio := hcomp (by simpa [S, ρ, y] using hS)
      change ρ ^ (P.a * (2 - q.val)) *
        ((Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) ^ (q.val - 2) * S) /
        Strict.time q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y < 1 at hratio
      exact (div_lt_one htimepos).mp hratio
    · have hS' : S ≤ 0 := le_of_not_gt hS
      have hradpow : 0 ≤
          (Strict.radial q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y) ^ (q.val - 2) := by
        positivity
      have hN : N ≤ 0 := by
        dsimp [N]
        exact mul_nonpos_of_nonneg_of_nonpos
          (Real.rpow_nonneg hρpos.le _)
          (mul_nonpos_of_nonneg_of_nonpos hradpow hS')
      exact (hN.trans_lt htimepos)
  have hfac : 0 < r ^ (-q.val) * ρ ^ (-P.a) := by positivity
  rw [PParabolic.Equation.classicalResidual,
    profile_timeDerivative q P hr hρ ht,
    profile_flux_divergence_eq_radial q.pos P q hr hρ ht hrad,
    profile_spatial_divergence q P hn hp2 hr hρ ht hcut]
  have hprod := mul_pos hfac (sub_pos.mpr hNlt)
  dsimp [N, S, r, ρ, y] at hprod ⊢
  linear_combination hprod

private theorem profile_superparabolic_near_origin {n : ℕ}
    (hn : 2 ≤ n) (q : PParabolic.Exponent) (P : Parameters n q.val)
    (hp2 : q.val < 2) {R : ℝ} (hR : Strict.R₁ P ≤ R)
    (hcut : ∀ ρ ≥ R,
      ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4 ∧
        ∀ y, 0 < y → y ≤ 1 →
          0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y →
          Strict.ratio P ρ y ≤ 1) :
    PParabolic.IsSuperparabolic q
      (PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
        {z | PParabolic.spatialLength z.1 < Real.exp (-R)})
      (fun z => (profile P z : EReal)) := by
  let Θ := PParabolic.Examples.cuspDomain (n := n) q.val 1
  let G := Θ ∩ {z | PParabolic.spatialLength z.1 < Real.exp (-R)}
  let f := profile P
  have hR0 : 0 < R := zero_lt_one.trans_le
    ((Strict.constants_positive q.one_lt P).2.2.2.trans hR)
  have hΘopen := (PParabolic.Examples.sodaCan_geometry_all_parameters
    hn q.val 1 q.pos (by norm_num)).1
  have hlength : Continuous
      (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hlen : Continuous
        (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hlen.comp continuous_fst
  have hGopen : IsOpen G := by
    dsimp [G, Θ]
    exact hΘopen.inter (isOpen_lt hlength continuous_const)
  have hcoord {z : PParabolic.Space n × ℝ} (hz : z ∈ G) :
      0 < PParabolic.spatialLength z.1 ∧
      0 < -Real.log (PParabolic.spatialLength z.1) ∧
      0 < -z.2 ∧
      Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2 ≤ 1 ∧
      R ≤ -Real.log (PParabolic.spatialLength z.1) := by
    rcases hz with ⟨hzΘ, hzsmall⟩
    have hne : z ≠ 0 := by
      intro he
      subst z
      simp [Θ, PParabolic.Examples.cuspDomain] at hzΘ
    have hc := closed_coordinates hn q.pos (subset_closure hzΘ) hne
    have hcutρ : R ≤ -Real.log (PParabolic.spatialLength z.1) := by
      have hlog := (Real.log_lt_iff_lt_exp hc.1).2 hzsmall
      simpa using (neg_lt_neg hlog).le
    exact ⟨hc.1, hR0.trans_le hcutρ, by
      rcases hzΘ with ⟨hztime, _, _⟩
      exact hztime, hc.2.2, hcutρ⟩
  have hregular : ∀ z ∈ G, ContDiffAt ℝ 1 f z := by
    intro z hz
    rcases hcoord hz with ⟨hr, hρ, ht, _, _⟩
    exact (profile_contDiffAt_two q.pos P hr hρ ht).of_le (by norm_num)
  have hflux : ∀ z ∈ G, ContDiffAt ℝ 1
      (fun w => PParabolic.Equation.pFlux q
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w)) z := by
    intro z hz
    rcases hcoord hz with ⟨hr, hρ, ht, _, hRz⟩
    have hrad := Strict.radial_positive hn q.one_lt hp2 P (hR.trans hRz)
      (Y_pos q.val (-Real.log (PParabolic.spatialLength z.1)) ht)
    have hprof := profile_contDiffAt_two q.pos P hr hρ ht
    have hgrad := contDiffAt_testSpatialGradient hprof
    have hgradne := profile_gradient_ne_zero q.pos P hr hρ ht hrad
    change ContDiffAt ℝ 1 (PParabolic.Equation.pFlux q ∘
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z
    exact (pFlux_contDiffAt_nonzero q _ hgradne).comp z hgrad
  have hsign : ∀ᵐ z ∂volume.restrict G,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux q
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x, z.2)) i)
            z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hGopen.measurableSet).2
    filter_upwards with z
    intro hz
    rcases hcoord hz with ⟨hr, hρ, ht, hy1, hRz⟩
    have hcomp : 0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂
        (-Real.log (PParabolic.spatialLength z.1))
        (Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2) →
        Strict.ratio P (-Real.log (PParabolic.spatialLength z.1))
          (Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2) ≤ 1 := by
      exact (hcut _ hRz).2.2 _
        (Y_pos q.val (-Real.log (PParabolic.spatialLength z.1)) ht) hy1
    have hres := profile_residual_nonneg hn q P hp2 hr hρ ht (hR.trans hRz) hcomp
    rw [PParabolic.Equation.classicalResidual] at hres
    rw [spaceTimeSpatialDivergence_eq_slice_local (hflux z hz)] at hres
    simpa only [PParabolic.Equation.spatialDivergence] using hres
  have hweakWith := PParabolic.Equation.smooth_to_weak_supersolution
    q G hGopen f hregular hflux hsign
  have hweak : PParabolic.IsWeakSupersolution q G f :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      q G hGopen f).mpr
      ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f, hweakWith⟩
  have hcont : ContinuousOn f G := by
    intro z hz
    rcases hcoord hz with ⟨hr, hρ, ht, _, _⟩
    exact (profile_contDiffAt_two q.pos P hr hρ ht).continuousAt.continuousWithinAt
  exact PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
    hn q G hGopen f hcont hweak

private theorem spaceTimeSpatialDivergence_eventually_smul {n : ℕ}
    {F₁ F₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {z : PParabolic.Space n × ℝ} {c : ℝ}
    (hEq : F₁ =ᶠ[𝓝 z] fun w => c • F₂ w)
    (hF₂ : ContDiffAt ℝ 1 F₂ z) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence F₁ z =
      c * PParabolic.Equation.Internal.spaceTimeSpatialDivergence F₂ z := by
  simp only [PParabolic.Equation.Internal.spaceTimeSpatialDivergence]
  calc
    _ = ∑ i : Fin n, c * fderiv ℝ (fun w => F₂ w i) z
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hEqi : (fun w => F₁ w i) =ᶠ[𝓝 z] fun w => c * F₂ w i := by
        filter_upwards [hEq] with w hw
        simpa using congrArg (fun v : PParabolic.HilbertVec n => v i) hw
      have hcoord : DifferentiableAt ℝ (fun w => F₂ w i) z := by
        change DifferentiableAt ℝ
          (PParabolic.Equation.componentCLM i ∘ F₂) z
        exact (PParabolic.Equation.componentCLM i).differentiableAt.comp z
          (hF₂.differentiableAt (by norm_num))
      rw [hEqi.fderiv_eq, fderiv_const_mul hcoord c]
      simp [smul_eq_mul]
    _ = c * _ := by rw [Finset.mul_sum]

/-- Pointwise residual identity for an amplified smooth profile. The hypotheses
are local gradient, time-derivative, and base-flux data, so a later profile can
use the identity without sharing this module's parameter structure. -/
theorem classicalResidual_amplification_identity {n : ℕ}
    (q : PParabolic.Exponent)
    (f g : PParabolic.Space n × ℝ → ℝ) {A : ℝ}
    (z : PParabolic.Space n × ℝ) (hA : 0 < A)
    (hgrad : (fun w => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g w) =ᶠ[𝓝 z]
      (fun w => A • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w))
    (htime : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g z =
      A * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z)
    (hbaseFlux : ContDiffAt ℝ 1
      (fun w => PParabolic.Equation.pFlux q
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w)) z) :
    PParabolic.Equation.classicalResidual q g z =
      A ^ (q.val - 1) * PParabolic.Equation.classicalResidual q f z +
        (A - A ^ (q.val - 1)) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z := by
  let F₀ := fun w => PParabolic.Equation.pFlux q
    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w)
  let F₁ := fun w => PParabolic.Equation.pFlux q
    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g w)
  let k := A ^ (q.val - 1)
  have hflux : F₁ =ᶠ[𝓝 z] fun w => k • F₀ w := by
    filter_upwards [hgrad] with w hw
    dsimp [F₀, F₁, k]
    rw [hw, PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos q hA]
  have hdiv := spaceTimeSpatialDivergence_eventually_smul hflux (by simpa [F₀] using hbaseFlux)
  change PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g z -
      PParabolic.Equation.Internal.spaceTimeSpatialDivergence F₁ z =
    k * (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z -
      PParabolic.Equation.Internal.spaceTimeSpatialDivergence F₀ z) +
      (A - k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z
  have hdiv' : PParabolic.Equation.Internal.spaceTimeSpatialDivergence F₁ z =
      k * PParabolic.Equation.Internal.spaceTimeSpatialDivergence F₀ z := by
    simpa [F₀, F₁, k] using hdiv
  rw [htime, hdiv']
  ring

private theorem profile_local_coordinates {n : ℕ}
    (hn : 2 ≤ n) (q : PParabolic.Exponent) (P : Parameters n q.val)
    {R : ℝ} (hR : Strict.R₁ P ≤ R) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
      {z | PParabolic.spatialLength z.1 < Real.exp (-R)}) :
    0 < PParabolic.spatialLength z.1 ∧
      0 < -Real.log (PParabolic.spatialLength z.1) ∧
      0 < -z.2 ∧
      Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2 ≤ 1 ∧
      R ≤ -Real.log (PParabolic.spatialLength z.1) := by
  rcases hz with ⟨hzΘ, hzsmall⟩
  have hne : z ≠ 0 := by
    intro he
    subst z
    simp [PParabolic.Examples.cuspDomain] at hzΘ
  have hc := closed_coordinates hn q.pos (subset_closure hzΘ) hne
  have hcutρ : R ≤ -Real.log (PParabolic.spatialLength z.1) := by
    have hlog := (Real.log_lt_iff_lt_exp hc.1).2 hzsmall
    simpa using (neg_lt_neg hlog).le
  have hR0 : 0 < R := zero_lt_one.trans_le
    ((Strict.constants_positive q.one_lt P).2.2.2.trans hR)
  exact ⟨hc.1, hR0.trans_le hcutρ, by
    rcases hzΘ with ⟨hztime, _, _⟩
    exact hztime, hc.2.2, hcutρ⟩

private theorem profile_residual_nonneg_local {n : ℕ}
    (hn : 2 ≤ n) (q : PParabolic.Exponent) (P : Parameters n q.val)
    (hp2 : q.val < 2) {R : ℝ} (hR : Strict.R₁ P ≤ R)
    (hcut : ∀ ρ ≥ R,
      ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4 ∧
        ∀ y, 0 < y → y ≤ 1 →
          0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y →
          Strict.ratio P ρ y ≤ 1)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
      {z | PParabolic.spatialLength z.1 < Real.exp (-R)}) :
    0 ≤ PParabolic.Equation.classicalResidual q (profile P) z := by
  rcases profile_local_coordinates hn q P hR hz with ⟨hr, hρ, ht, hy1, hRz⟩
  have hcomp : 0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂
      (-Real.log (PParabolic.spatialLength z.1))
      (Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2) →
      Strict.ratio P (-Real.log (PParabolic.spatialLength z.1))
        (Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2) ≤ 1 := by
    exact (hcut _ hRz).2.2 _
      (Y_pos q.val (-Real.log (PParabolic.spatialLength z.1)) ht) hy1
  exact profile_residual_nonneg hn q P hp2 hr hρ ht (hR.trans hRz) hcomp

private theorem profile_residual_pos_local {n : ℕ}
    (hn : 2 ≤ n) (q : PParabolic.Exponent) (P : Parameters n q.val)
    (hp2 : q.val < 2) {R : ℝ} (hR : Strict.R₁ P ≤ R)
    (hcut : ∀ ρ ≥ R,
      ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4 ∧
        ∀ y, 0 < y → y ≤ 1 →
          0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y →
          Strict.ratio P ρ y < 1)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
      {z | PParabolic.spatialLength z.1 < Real.exp (-R)}) :
    0 < PParabolic.Equation.classicalResidual q (profile P) z := by
  rcases profile_local_coordinates hn q P hR hz with ⟨hr, hρ, ht, hy1, hRz⟩
  have hcomp : 0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂
      (-Real.log (PParabolic.spatialLength z.1))
      (Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2) →
      Strict.ratio P (-Real.log (PParabolic.spatialLength z.1))
        (Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2) < 1 := by
    exact (hcut _ hRz).2.2 _
      (Y_pos q.val (-Real.log (PParabolic.spatialLength z.1)) ht) hy1
  exact profile_residual_pos hn q P hp2 hr hρ ht (hR.trans hRz) hcomp

private theorem amplified_profile_superparabolic_from_residual {n : ℕ}
    (hn : 2 ≤ n) (q : PParabolic.Exponent) (P : Parameters n q.val)
    (hp2 : q.val < 2) {R : ℝ} (hR : Strict.R₁ P ≤ R)
    (hbaseResidual : ∀ z ∈ PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
      {z | PParabolic.spatialLength z.1 < Real.exp (-R)},
      0 ≤ PParabolic.Equation.classicalResidual q (profile P) z)
    {A : ℝ} (hA : 1 ≤ A) :
    PParabolic.IsSuperparabolic q
      (PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
        {z | PParabolic.spatialLength z.1 < Real.exp (-R)})
      (fun z => ((A * profile P z : ℝ) : EReal)) := by
  let Θ := PParabolic.Examples.cuspDomain (n := n) q.val 1
  let G := Θ ∩ {z | PParabolic.spatialLength z.1 < Real.exp (-R)}
  let f := profile P
  let g : PParabolic.Space n × ℝ → ℝ := fun z => A * f z
  have hApos : 0 < A := by linarith
  have hR0 : 0 < R := zero_lt_one.trans_le
    ((Strict.constants_positive q.one_lt P).2.2.2.trans hR)
  have hΘopen := (PParabolic.Examples.sodaCan_geometry_all_parameters
    hn q.val 1 q.pos (by norm_num)).1
  have hlength : Continuous
      (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hlen : Continuous
        (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hlen.comp continuous_fst
  have hGopen : IsOpen G := by
    dsimp [G, Θ]
    exact hΘopen.inter (isOpen_lt hlength continuous_const)
  have hcoord {z : PParabolic.Space n × ℝ} (hz : z ∈ G) :
      0 < PParabolic.spatialLength z.1 ∧
      0 < -Real.log (PParabolic.spatialLength z.1) ∧
      0 < -z.2 ∧
      Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2 ≤ 1 ∧
      R ≤ -Real.log (PParabolic.spatialLength z.1) := by
    rcases hz with ⟨hzΘ, hzsmall⟩
    have hne : z ≠ 0 := by
      intro he
      subst z
      simp [Θ, PParabolic.Examples.cuspDomain] at hzΘ
    have hc := closed_coordinates hn q.pos (subset_closure hzΘ) hne
    have hcutρ : R ≤ -Real.log (PParabolic.spatialLength z.1) := by
      have hlog := (Real.log_lt_iff_lt_exp hc.1).2 hzsmall
      simpa using (neg_lt_neg hlog).le
    exact ⟨hc.1, hR0.trans_le hcutρ, by
      rcases hzΘ with ⟨hztime, _, _⟩
      exact hztime, hc.2.2, hcutρ⟩
  have hprofile_smooth {z : PParabolic.Space n × ℝ} (hz : z ∈ G) :
      ContDiffAt ℝ 2 f z := by
    rcases hcoord hz with ⟨hr, hρ, ht, _, _⟩
    exact profile_contDiffAt_two q.pos P hr hρ ht
  have hbase_flux {z : PParabolic.Space n × ℝ} (hz : z ∈ G) :
      ContDiffAt ℝ 1
        (fun w => PParabolic.Equation.pFlux q
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w)) z := by
    rcases hcoord hz with ⟨hr, hρ, ht, _, hRz⟩
    have hrad := Strict.radial_positive hn q.one_lt hp2 P (hR.trans hRz)
      (Y_pos q.val (-Real.log (PParabolic.spatialLength z.1)) ht)
    have hgrad := contDiffAt_testSpatialGradient (hprofile_smooth hz)
    have hgradne := profile_gradient_ne_zero q.pos P hr hρ ht hrad
    change ContDiffAt ℝ 1 (PParabolic.Equation.pFlux q ∘
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z
    exact (pFlux_contDiffAt_nonzero q _ hgradne).comp z hgrad
  have hregular : ∀ z ∈ G, ContDiffAt ℝ 1 g z := by
    intro z hz
    exact (ContDiffAt.const_smul A (hprofile_smooth hz)).of_le (by norm_num)
  have hgrad_eq {z : PParabolic.Space n × ℝ} (hz : z ∈ G) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g z =
        A • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (fun w => A * f w) z
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
    rw [fderiv_const_mul ((hprofile_smooth hz).differentiableAt (by norm_num)) A]
    rfl
  have hflux : ∀ z ∈ G, ContDiffAt ℝ 1
      (fun w => PParabolic.Equation.pFlux q
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g w)) z := by
    intro z hz
    rcases hcoord hz with ⟨hr, hρ, ht, _, hRz⟩
    have hrad := Strict.radial_positive hn q.one_lt hp2 P (hR.trans hRz)
      (Y_pos q.val (-Real.log (PParabolic.spatialLength z.1)) ht)
    have hbaseGrad := profile_gradient_ne_zero q.pos P hr hρ ht hrad
    have hgradne : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g z ≠ 0 := by
      rw [hgrad_eq hz]
      exact smul_ne_zero hApos.ne' hbaseGrad
    change ContDiffAt ℝ 1 (PParabolic.Equation.pFlux q ∘
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g) z
    exact (pFlux_contDiffAt_nonzero q _ hgradne).comp z
      (contDiffAt_testSpatialGradient
        (ContDiffAt.const_smul A (hprofile_smooth hz)))
  have hsign : ∀ᵐ z ∂volume.restrict G,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g z -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux q
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g (x, z.2)) i)
            z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hGopen.measurableSet).2
    filter_upwards with z
    intro hz
    rcases hcoord hz with ⟨hr, hρ, ht, _hy1, hRz⟩
    let k := A ^ (q.val - 1)
    have htime : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g z =
        A * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z := by
      change fderiv ℝ (fun w => A * f w) z (0, 1) =
        A * fderiv ℝ f z (0, 1)
      rw [fderiv_const_mul ((hprofile_smooth hz).differentiableAt (by norm_num)) A]
      rfl
    have hgradEventual :
        (fun w => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g w) =ᶠ[𝓝 z]
          (fun w => A • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w) := by
      filter_upwards [hGopen.mem_nhds hz] with w hw
      exact hgrad_eq hw
    have hres : 0 ≤ PParabolic.Equation.classicalResidual q (profile P) z :=
      hbaseResidual z (by simpa [G, Θ] using hz)
    have htimePos : 0 < PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z := by
      rw [profile_timeDerivative q P hr hρ ht]
      have hβ₂ : 0 < P.β₂ := P.β₁_pos.trans (P.β₁_lt.trans P.β₂_gt)
      have hy : 0 < Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2 :=
        Y_pos q.val (-Real.log (PParabolic.spatialLength z.1)) ht
      have hT : 0 < Strict.time q.val P.a P.d₁ P.d₂ P.β₁ P.β₂
          (-Real.log (PParabolic.spatialLength z.1))
          (Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2) := by
        dsimp [Strict.time]
        exact add_pos
          (mul_pos (mul_pos P.β₁_pos (Real.rpow_pos_of_pos hρ _))
            (Real.rpow_pos_of_pos hy _))
          (mul_pos (mul_pos hβ₂ (Real.rpow_pos_of_pos hρ _))
            (Real.rpow_pos_of_pos hy _))
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hρ _)) hT
    have hkpos : 0 < k := by dsimp [k]; positivity
    have hkle : k ≤ A := by
      dsimp [k]
      calc
        A ^ (q.val - 1) ≤ A ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA (by linarith [hp2])
        _ = A := Real.rpow_one A
    have hdtdiv := classicalResidual_amplification_identity q f g z hApos
      hgradEventual htime (hbase_flux hz)
    have hnonneg : 0 ≤ k * PParabolic.Equation.classicalResidual q f z +
        (A - k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z :=
      add_nonneg (mul_nonneg hkpos.le hres)
        (mul_nonneg (sub_nonneg.mpr hkle) htimePos.le)
    have hresamp : 0 ≤ PParabolic.Equation.classicalResidual q g z :=
      hdtdiv ▸ hnonneg
    rw [PParabolic.Equation.classicalResidual] at hresamp
    rw [spaceTimeSpatialDivergence_eq_slice_local (hflux z hz)] at hresamp
    simpa only [PParabolic.Equation.spatialDivergence] using hresamp
  have hweakWith := PParabolic.Equation.smooth_to_weak_supersolution
    q G hGopen g hregular hflux hsign
  have hweak : PParabolic.IsWeakSupersolution q G g :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      q G hGopen g).mpr
      ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g, hweakWith⟩
  have hcont : ContinuousOn g G := by
    intro z hz
    rcases hcoord hz with ⟨hr, hρ, ht, _, _⟩
    exact (continuousAt_const.mul (hprofile_smooth hz).continuousAt).continuousWithinAt
  change PParabolic.IsSuperparabolic q G (fun z => ((A * profile P z : ℝ) : EReal))
  exact PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
    hn q G hGopen g hcont hweak

private theorem amplified_profile_superparabolic_near_origin {n : ℕ}
    (hn : 2 ≤ n) (q : PParabolic.Exponent) (P : Parameters n q.val)
    (hp2 : q.val < 2) {R : ℝ} (hR : Strict.R₁ P ≤ R)
    (hcut : ∀ ρ ≥ R,
      ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4 ∧
        ∀ y, 0 < y → y ≤ 1 →
          0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y →
          Strict.ratio P ρ y ≤ 1)
    {A : ℝ} (hA : 1 ≤ A) :
    PParabolic.IsSuperparabolic q
      (PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
        {z | PParabolic.spatialLength z.1 < Real.exp (-R)})
      (fun z => ((A * profile P z : ℝ) : EReal)) := by
  have hbaseResidual : ∀ z ∈ PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
      {z | PParabolic.spatialLength z.1 < Real.exp (-R)},
      0 ≤ PParabolic.Equation.classicalResidual q (profile P) z := by
    intro z hz
    exact profile_residual_nonneg_local hn q P hp2 hR hcut hz
  exact amplified_profile_superparabolic_from_residual
    hn q P hp2 hR hbaseResidual hA

private theorem amplified_profile_superparabolic_near_origin_strict {n : ℕ}
    (hn : 2 ≤ n) (q : PParabolic.Exponent) (P : Parameters n q.val)
    (hp2 : q.val < 2) {R : ℝ} (hR : Strict.R₁ P ≤ R)
    (hcut : ∀ ρ ≥ R,
      ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4 ∧
        ∀ y, 0 < y → y ≤ 1 →
          0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y →
          Strict.ratio P ρ y < 1)
    {A : ℝ} (hA : 1 ≤ A) :
    PParabolic.IsSuperparabolic q
      (PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
        {z | PParabolic.spatialLength z.1 < Real.exp (-R)})
      (fun z => ((A * profile P z : ℝ) : EReal)) := by
  have hbaseResidual : ∀ z ∈ PParabolic.Examples.cuspDomain (n := n) q.val 1 ∩
      {z | PParabolic.spatialLength z.1 < Real.exp (-R)},
      0 < PParabolic.Equation.classicalResidual q (profile P) z := by
    intro z hz
    exact profile_residual_pos_local hn q P hp2 hR hcut hz
  exact amplified_profile_superparabolic_from_residual
    hn q P hp2 hR (fun z hz => (hbaseResidual z hz).le) hA

/-- Both correction modes are at most one quarter beyond a sufficiently
large logarithmic radius. -/
private theorem profile_cutoff_strict {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp : 1 < p) (hp2 : p < 2) (P : Parameters n p) :
    ∃ R : ℝ, Strict.R₁ P ≤ R ∧ ∀ ρ ≥ R,
      ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4 ∧
        ∀ y, 0 < y → y ≤ 1 →
          0 < Strict.spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y →
          Strict.ratio P ρ y < 1 := by
  obtain ⟨R, hR, hratio⟩ :=
    Strict.uniform_ratio_lt hn hp hp2 P (δ := 1) zero_lt_one
  have hlim₁ := tendsto_rpow_neg_atTop (P.d₂_pos.trans P.d₂_lt)
  have hlim₂ := tendsto_rpow_neg_atTop P.d₂_pos
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    ((hlim₁.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (hlim₂.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))
  refine ⟨max R S, hR.trans (le_max_left _ _), fun ρ hρ => ?_⟩
  refine ⟨(hS ρ ((le_max_right _ _).trans hρ)).1.le,
    (hS ρ ((le_max_right _ _).trans hρ)).2.le, ?_⟩
  intro y hy hy1 hSpos
  exact hratio ρ ((le_max_left _ _).trans hρ) y hy hy1 hSpos

theorem profile_cutoff {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p < 2)
    (P : Parameters n p) :
    ∃ R : ℝ, Strict.R₁ P ≤ R ∧ ∀ ρ ≥ R,
      ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4 ∧
        ∀ y, 0 < y → y ≤ 1 →
          0 < Strict.spatial n p P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y →
          Strict.ratio P ρ y ≤ 1 := by
  obtain ⟨R, hR, hcut⟩ := profile_cutoff_strict hn hp hp2 P
  refine ⟨R, hR, fun ρ hρ => ?_⟩
  rcases hcut ρ hρ with ⟨hd₁, hd₂, hratio⟩
  exact ⟨hd₁, hd₂, fun y hy hy1 hS => (hratio y hy hy1 hS).le⟩

private theorem log_radius_cutoff {r R : ℝ} (hr : 0 < r)
    (hcut : r ≤ Real.exp (-R)) : R ≤ -Real.log r := by
  have hlog := (Real.log_le_iff_le_exp hr).2 hcut
  linarith

private theorem strict_W_bounds {p a d₁ d₂ β₁ β₂ ρ t : ℝ}
    (hρ : 0 < ρ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hy : 0 ≤ Y p ρ t) (hy1 : Y p ρ t ≤ 1)
    (hd₁ : ρ ^ (-d₁) ≤ 1 / 4) (hd₂ : ρ ^ (-d₂) ≤ 1 / 4) :
    ρ ^ (-a) / 2 ≤ Strict.W p a d₁ d₂ β₁ β₂ ρ t ∧
      Strict.W p a d₁ d₂ β₁ β₂ ρ t ≤ ρ ^ (-a) := by
  have hZ₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_one hy hy1 hβ₁.le)
    (Real.rpow_nonneg hρ.le (-d₁))
  have hZ₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_one hy hy1 hβ₂.le)
    (Real.rpow_nonneg hρ.le (-d₂))
  have hZ₁0 : 0 ≤ ρ ^ (-d₁) * Y p ρ t ^ β₁ := by positivity
  have hZ₂0 : 0 ≤ ρ ^ (-d₂) * Y p ρ t ^ β₂ := by positivity
  have hbracket : 1 / 2 ≤ 1 - ρ ^ (-d₁) * Y p ρ t ^ β₁ -
      ρ ^ (-d₂) * Y p ρ t ^ β₂ ∧
      1 - ρ ^ (-d₁) * Y p ρ t ^ β₁ - ρ ^ (-d₂) * Y p ρ t ^ β₂ ≤ 1 := by
    constructor <;> linarith
  rw [Strict.W_factor p a d₁ d₂ β₁ β₂ t hρ]
  constructor
  · simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left hbracket.1 (Real.rpow_nonneg hρ.le (-a))
  · simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hbracket.2 (Real.rpow_nonneg hρ.le (-a))

private theorem profile_bounds_on_closed {n : ℕ} {p R : ℝ}
    (hn : 2 ≤ n) (hp : 0 < p) (P : Parameters n p)
    (hR : 0 < R)
    (hsmall : ∀ ρ ≥ R, ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ closure (PParabolic.Examples.cuspDomain (n := n) p 1))
    (hcut : PParabolic.spatialLength z.1 ≤ Real.exp (-R)) (hne : z ≠ 0) :
    (-Real.log (PParabolic.spatialLength z.1)) ^ (-P.a) / 2 ≤ profile P z ∧
      profile P z ≤ (-Real.log (PParabolic.spatialLength z.1)) ^ (-P.a) := by
  have hc := closed_coordinates hn hp hz hne
  have hρcut := log_radius_cutoff hc.1 hcut
  have hρ : 0 < -Real.log (PParabolic.spatialLength z.1) := hR.trans_le hρcut
  have hβ₂ : 0 < P.β₂ := P.β₁_pos.trans (P.β₁_lt.trans P.β₂_gt)
  exact strict_W_bounds hρ P.β₁_pos hβ₂ hc.2.1 hc.2.2
    (hsmall _ hρcut).1 (hsmall _ hρcut).2

set_option maxHeartbeats 2000000 in
private theorem profile_continuous_nonzero {n : ℕ} {p R : ℝ}
    (hn : 2 ≤ n) (hp : 0 < p) (P : Parameters n p) (hR : 0 < R)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ closure (PParabolic.Examples.cuspDomain (n := n) p 1))
    (hcut : PParabolic.spatialLength z.1 ≤ Real.exp (-R)) (hne : z ≠ 0) :
    ContinuousAt (profile P) z := by
  have hr := (closed_coordinates hn hp hz hne).1
  have hρ0 : 0 < -Real.log (PParabolic.spatialLength z.1) :=
    hR.trans_le (log_radius_cutoff hr hcut)
  have hlen : ContinuousAt PParabolic.spatialLength z.1 :=
    PParabolic.Analysis.continuous_spatialLength.continuousAt
  have hlogScalar : ContinuousAt (fun r : ℝ => -Real.log r)
      (PParabolic.spatialLength z.1) :=
    (Real.continuousAt_log hr.ne').neg
  have hlogSpace : ContinuousAt
      (fun x : PParabolic.Space n => -Real.log (PParabolic.spatialLength x)) z.1 :=
    hlogScalar.comp hlen
  have hρ : ContinuousAt
      (fun w : PParabolic.Space n × ℝ => -Real.log (PParabolic.spatialLength w.1)) z :=
    hlogSpace.comp continuous_fst.continuousAt
  have hβ₂ : 0 < P.β₂ := P.β₁_pos.trans (P.β₁_lt.trans P.β₂_gt)
  let coords : PParabolic.Space n × ℝ → ℝ × ℝ := fun w =>
    (-Real.log (PParabolic.spatialLength w.1), w.2)
  let Wfun : ℝ × ℝ → ℝ := fun q =>
    Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂ q.1 q.2
  have hparam : ContinuousAt coords z :=
    hρ.prodMk continuous_snd.continuousAt
  have hW : ContinuousAt Wfun (coords z) := by
    have hρ' : 0 < (-Real.log (PParabolic.spatialLength z.1)) := hρ0
    have hpow : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ (-P.a))
        (-Real.log (PParabolic.spatialLength z.1), z.2) :=
      (continuous_fst.continuousAt.rpow_const (Or.inl hρ'.ne'))
    have hpow₁ : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ (-(P.a + P.d₁)))
        (-Real.log (PParabolic.spatialLength z.1), z.2) :=
      continuous_fst.continuousAt.rpow_const (Or.inl hρ'.ne')
    have hpow₂ : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ (-(P.a + P.d₂)))
        (-Real.log (PParabolic.spatialLength z.1), z.2) :=
      continuous_fst.continuousAt.rpow_const (Or.inl hρ'.ne')
    have hy' : ContinuousAt (fun q : ℝ × ℝ => Y p q.1 q.2)
        (-Real.log (PParabolic.spatialLength z.1), z.2) :=
      continuous_snd.continuousAt.neg.mul
        (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul continuous_fst.continuousAt))
    have hy₁ : ContinuousAt (fun q : ℝ × ℝ => Y p q.1 q.2 ^ P.β₁)
        (-Real.log (PParabolic.spatialLength z.1), z.2) :=
      (Real.continuous_rpow_const P.β₁_pos.le).continuousAt.comp hy'
    have hy₂ : ContinuousAt (fun q : ℝ × ℝ => Y p q.1 q.2 ^ P.β₂)
        (-Real.log (PParabolic.spatialLength z.1), z.2) :=
      (Real.continuous_rpow_const hβ₂.le).continuousAt.comp hy'
    change ContinuousAt (fun q : ℝ × ℝ =>
      q.1 ^ (-P.a) - q.1 ^ (-(P.a + P.d₁)) * Y p q.1 q.2 ^ P.β₁ -
        q.1 ^ (-(P.a + P.d₂)) * Y p q.1 q.2 ^ P.β₂) (coords z)
    exact (hpow.sub (hpow₁.mul hy₁)).sub (hpow₂.mul hy₂)
  have hprof : ContinuousAt (Wfun ∘ coords) z := hW.comp hparam
  change ContinuousAt (fun w : PParabolic.Space n × ℝ =>
    Strict.W p P.a P.d₁ P.d₂ P.β₁ P.β₂
      (-Real.log (PParabolic.spatialLength w.1)) w.2) z
  simpa only [Wfun, coords, Function.comp_def] using hprof

set_option maxHeartbeats 2000000 in
private theorem profile_continuous_on_cutoff {n : ℕ} {p R : ℝ}
    (hn : 2 ≤ n) (hp : 0 < p) (P : Parameters n p) (hR : 0 < R)
    (hsmall : ∀ ρ ≥ R, ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4) :
    ContinuousOn (profile P)
      (closure (PParabolic.Examples.cuspDomain (n := n) p 1) ∩
        {z | PParabolic.spatialLength z.1 ≤ Real.exp (-R)}) := by
  let K := closure (PParabolic.Examples.cuspDomain (n := n) p 1) ∩
    {z | PParabolic.spatialLength z.1 ≤ Real.exp (-R)}
  have hβ₂ : 0 < P.β₂ := P.β₁_pos.trans (P.β₁_lt.trans P.β₂_gt)
  intro z hz
  change z ∈ K at hz
  by_cases hne : z = 0
  · subst z
    apply continuousWithinAt_sdiff_self.mp
    change Tendsto (profile P) (𝓝[K \ {0}] 0) (𝓝 (profile P 0))
    rw [profile_zero]
    have hr : Tendsto (fun z : PParabolic.Space n × ℝ =>
        PParabolic.spatialLength z.1) (𝓝[K \ {0}] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hlen0 : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
          simp [PParabolic.Analysis.spatialLength_eq_norm]
        simpa only [Function.comp_def, Prod.fst_zero, hlen0] using
          (PParabolic.Analysis.continuous_spatialLength.comp
            (continuous_fst : Continuous (Prod.fst :
              PParabolic.Space n × ℝ → PParabolic.Space n))).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := K \ {0}) (a := (0 : PParabolic.Space n × ℝ)))
      · filter_upwards [eventually_mem_nhdsWithin] with w hw
        change w ∈ (closure (PParabolic.Examples.cuspDomain (n := n) p 1) ∩
          {z | PParabolic.spatialLength z.1 ≤ Real.exp (-R)}) \ {0} at hw
        rcases hw with ⟨⟨hwcl, _hwcut⟩, hwne⟩
        exact (closed_coordinates hn hp hwcl (by simpa using hwne)).1
    have hupper : Tendsto
        (fun z : PParabolic.Space n × ℝ =>
          (-Real.log (PParabolic.spatialLength z.1)) ^ (-P.a))
        (𝓝[K \ {0}] 0) (𝓝 0) :=
      (tendsto_rpow_neg_atTop P.a_pos).comp (by
        have hlog : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot :=
          Real.tendsto_log_nhdsGT_zero
        have hnegl : Tendsto (fun r : ℝ => -Real.log r) (𝓝[>] (0 : ℝ)) atTop := by
          simpa only [mul_neg_one] using
            hlog.atBot_mul_const_of_neg' (r := (-1 : ℝ)) (by norm_num)
        exact hnegl.comp hr)
    apply squeeze_zero' _ _ hupper
    · filter_upwards [eventually_mem_nhdsWithin] with w hw
      change w ∈ (closure (PParabolic.Examples.cuspDomain (n := n) p 1) ∩
        {z | PParabolic.spatialLength z.1 ≤ Real.exp (-R)}) \ {0} at hw
      rcases hw with ⟨⟨hwcl, hwcut⟩, hwne⟩
      have hb := profile_bounds_on_closed hn hp P hR hsmall hwcl hwcut
        (by simpa using hwne)
      have hcoord := closed_coordinates hn hp hwcl (by simpa using hwne)
      have hρ := hR.trans_le (log_radius_cutoff hcoord.1 hwcut)
      exact (div_nonneg (Real.rpow_nonneg hρ.le _) (by norm_num)).trans hb.1
    · filter_upwards [eventually_mem_nhdsWithin] with w hw
      change w ∈ (closure (PParabolic.Examples.cuspDomain (n := n) p 1) ∩
        {z | PParabolic.spatialLength z.1 ≤ Real.exp (-R)}) \ {0} at hw
      rcases hw with ⟨⟨hwcl, hwcut⟩, hwne⟩
      exact (profile_bounds_on_closed hn hp P hR hsmall hwcl hwcut
        (by simpa using hwne)).2
  · change z ∈ closure (PParabolic.Examples.cuspDomain (n := n) p 1) ∧
      PParabolic.spatialLength z.1 ≤ Real.exp (-R) at hz
    exact (profile_continuous_nonzero hn hp P hR hz.1 hz.2 hne).continuousWithinAt

private noncomputable def cappedProfile {n : ℕ} (R c : ℝ)
    (h : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  if PParabolic.spatialLength z.1 < R then min c (h z) else c

private theorem strict_superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)}
    {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) :
    PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, he hz ▸ hfinite⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hcont hpara _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      a b s t hst hy))]
    exact hbd y hy

private theorem strict_profile_barrierFamily {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (P : Parameters n q.val)
    (hp2 : q.val < 2)
    (hcutoff : ∃ R : ℝ, Strict.R₁ P ≤ R ∧
      ∀ ρ ≥ R,
        ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4 ∧
          ∀ y, 0 < y → y ≤ 1 →
            0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y →
            Strict.ratio P ρ y ≤ 1) :
    ∃ w : ℕ → PParabolic.Space n × ℝ → EReal,
      PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily q
        (PParabolic.Examples.cuspDomain (n := n) q.val 1) 0 w := by
  classical
  obtain ⟨Rold, hRold, _⟩ := hcutoff
  obtain ⟨Rstrong, _hRstrong, hcutstrong⟩ :=
    profile_cutoff_strict hn q.one_lt hp2 P
  let R := max Rold Rstrong
  have hR : Strict.R₁ P ≤ R := hRold.trans (le_max_left _ _)
  have hcut : ∀ ρ ≥ R,
      ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4 ∧
        ∀ y, 0 < y → y ≤ 1 →
          0 < Strict.spatial n q.val P.a P.d₁ P.d₂ P.β₁ P.β₂ ρ y →
          Strict.ratio P ρ y < 1 := by
    intro ρ hρ
    exact hcutstrong ρ ((le_max_right Rold Rstrong).trans hρ)
  let Θ := PParabolic.Examples.cuspDomain (n := n) q.val 1
  let K := closure Θ
  let r₀ := Real.exp (-R)
  let c := R ^ (-P.a) / 2
  let cap := cappedProfile r₀ c (profile P)
  have hp0 : 0 < q.val := q.pos
  have hR0 : 0 < R := zero_lt_one.trans_le
    ((Strict.constants_positive q.one_lt P).2.2.2.trans hR)
  have hc : 0 < c := by dsimp [c]; positivity
  have hrad : Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength z.1) := by
    exact (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst)
  have hgeometry := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn q.val 1 q.pos (by norm_num)
  have hDopen : IsOpen Θ := by simpa [Θ] using hgeometry.1
  have hDbdd : Bornology.IsBounded Θ := by simpa [Θ] using hgeometry.2.1
  have hDne : Θ.Nonempty := by simpa [Θ] using hgeometry.2.2.1
  have hfront : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ := by
    simpa [Θ] using hgeometry.2.2.2.2
  have hclosed_coords (z : PParabolic.Space n × ℝ) (hz : z ∈ K) (hne : z ≠ 0) :
      0 < PParabolic.spatialLength z.1 ∧
        0 ≤ Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2 ∧
          Y q.val (-Real.log (PParabolic.spatialLength z.1)) z.2 ≤ 1 := by
    exact closed_coordinates hn hp0 hz hne
  have hsmall : ∀ ρ ≥ R, ρ ^ (-P.d₁) ≤ 1 / 4 ∧ ρ ^ (-P.d₂) ≤ 1 / 4 :=
    fun ρ hρ => ⟨(hcut ρ hρ).1, (hcut ρ hρ).2.1⟩
  have hcapContinuous : ContinuousOn cap K := by
    dsimp [cap, cappedProfile, r₀]
    apply ContinuousOn.if
    · intro z hz
      have heq : PParabolic.spatialLength z.1 = Real.exp (-R) :=
        frontier_lt_subset_eq hrad continuous_const hz.2
      have hzK : z ∈ K := hz.1
      have hne : z ≠ 0 := by
        intro he
        subst z
        have hlen0 : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
          simp [PParabolic.Analysis.spatialLength_eq_norm]
        have heq0 : (0 : ℝ) = Real.exp (-R) := by
          simpa only [Prod.fst_zero, hlen0] using heq
        exact (ne_of_gt (Real.exp_pos (-R))) heq0.symm
      have hb := profile_bounds_on_closed hn hp0 P hR0 hsmall hzK heq.le hne
      have hlog : -Real.log (PParabolic.spatialLength z.1) = R := by
        rw [heq, Real.log_exp]
        ring
      rw [hlog] at hb
      have hcle : c ≤ R ^ (-P.a) / 2 := by
        dsimp [c]
        nlinarith [Real.rpow_pos_of_pos hR0 (-P.a)]
      exact min_eq_left (hcle.trans hb.1)
    · have hcont := profile_continuous_on_cutoff hn hp0 P hR0 hsmall
      exact (continuousOn_const.inf hcont).mono (by
        intro z hz
        refine ⟨hz.1, ?_⟩
        exact closure_lt_subset_le hrad continuous_const hz.2)
    · exact continuousOn_const
  have hcapZero : cap 0 = 0 := by
    have hlen0 : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
      simp [PParabolic.Analysis.spatialLength_eq_norm]
    have hrad0 : 0 < Real.exp (-R) := Real.exp_pos _
    have hcut0 : PParabolic.spatialLength (0 : PParabolic.Space n) < r₀ := by
      simpa [r₀, hlen0] using hrad0
    simp [cap, cappedProfile, hcut0, profile_zero, le_of_lt hc]
  have hcapPos : ∀ z ∈ K, z ≠ 0 → 0 < cap z := by
    intro z hz hne
    have hr := hclosed_coords z hz hne |>.1
    by_cases hlt : PParabolic.spatialLength z.1 < r₀
    · have hb := profile_bounds_on_closed hn hp0 P hR0 hsmall hz hlt.le hne
      have hρ := hR0.trans_le (log_radius_cutoff hr hlt.le)
      have hprof : 0 < profile P z := by
        exact (div_pos (Real.rpow_pos_of_pos hρ _) (by norm_num)).trans_le hb.1
      simpa [cap, cappedProfile, hlt] using lt_min hc hprof
    · simpa [cap, cappedProfile, hlt] using hc
  have hKcompact : IsCompact K := hDbdd.isCompact_closure
  have hdist : Continuous (fun z : PParabolic.Space n × ℝ =>
      Real.sqrt (PParabolic.spatialLength z.1 ^ 2 + z.2 ^ 2)) := by fun_prop
  have hcapOnD : ContinuousOn cap Θ := hcapContinuous.mono subset_closure
  have hzeroD : cap 0 = 0 := hcapZero
  let w : ℕ → PParabolic.Space n × ℝ → EReal := fun j z =>
    ((((j : ℝ) + 1) * cap z : ℝ) : EReal)
  refine ⟨w, ?_⟩
  refine ⟨?_, ?_⟩
  · intro j
    constructor
    · intro z hz
      have hne : z ≠ 0 := by
        intro he
        have hztime : 0 < -z.2 := by
          change 0 < -z.2 ∧ -z.2 < _ ∧ _ at hz
          exact hz.1
        rw [he] at hztime
        norm_num at hztime
      have hpos := hcapPos z (subset_closure hz) hne
      exact EReal.coe_pos.mpr (mul_pos (by positivity : 0 < (j : ℝ) + 1) hpos)
    constructor
    · let G := Θ ∩ {z | PParabolic.spatialLength z.1 < r₀}
      have hGopen : IsOpen G := hDopen.inter (isOpen_lt hrad continuous_const)
      have hGsub : G ⊆ Θ := inter_subset_left
      let paste : PParabolic.Space n × ℝ → EReal :=
        PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G
          (fun _ => ((((j : ℝ) + 1) * c : ℝ) : EReal))
          (fun z => ((((j : ℝ) + 1) * profile P z : ℝ) : EReal))
      have hpasteEq : EqOn paste
          (fun z => ((((j : ℝ) + 1) * cap z : ℝ) : EReal)) Θ := by
        intro z hz
        by_cases hlt : PParabolic.spatialLength z.1 < r₀
        · have hzG : z ∈ G := ⟨hz, hlt⟩
          simp only [paste, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,
            if_pos hzG, cap, cappedProfile, hlt]
          have hmul : ((j : ℝ) + 1) * min c (profile P z) =
              min (((j : ℝ) + 1) * c) (((j : ℝ) + 1) * profile P z) :=
            mul_min_of_nonneg _ _ (by positivity : 0 ≤ (j : ℝ) + 1)
          calc
            min ((((j : ℝ) + 1) * c : ℝ) : EReal)
                ((((j : ℝ) + 1) * profile P z : ℝ) : EReal) =
              EReal.orderEmbedding (min (((j : ℝ) + 1) * c)
                (((j : ℝ) + 1) * profile P z)) :=
                  (EReal.orderEmbedding.monotone.map_min).symm
            _ = EReal.orderEmbedding (((j : ℝ) + 1) * min c (profile P z)) := by
              rw [← hmul]
        · have hzG : z ∉ G := fun hzg => hlt hzg.2
          simp [paste, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,
            hzG, cap, cappedProfile, hlt]
      have hLsc : LowerSemicontinuousOn paste Θ := by
        have hcont : ContinuousOn
            (fun z => ((((j : ℝ) + 1) * cap z : ℝ) : EReal)) Θ :=
          continuous_coe_real_ereal.comp_continuousOn
            (continuousOn_const.mul hcapOnD)
        exact (hcont.congr hpasteEq).lowerSemicontinuousOn
      have hlocal : PParabolic.IsSuperparabolic q G
          (fun z => ((((j : ℝ) + 1) * profile P z : ℝ) : EReal)) := by
        have hA : 1 ≤ (j : ℝ) + 1 := by
          have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        exact amplified_profile_superparabolic_near_origin_strict hn q P
          hp2 hR hcut hA
      have hsuper : PParabolic.IsSuperparabolic q Θ paste := by
        exact PParabolic.Dirichlet.SodaCan.constant_minimum_paste_all hn q Θ G
          hDopen hGopen hGsub (((j : ℝ) + 1) * c)
          (fun z => ((((j : ℝ) + 1) * profile P z : ℝ) : EReal)) hlocal hLsc
      have hsuperCap : PParabolic.IsSuperparabolic q Θ
          (fun z => ((((j : ℝ) + 1) * cap z : ℝ) : EReal)) :=
        strict_superparabolic_congr_on hsuper hpasteEq
      exact hsuperCap
    · have h0K : (0 : PParabolic.Space n × ℝ) ∈ K := by
        change (0 : PParabolic.Space n × ℝ) ∈ closure Θ
        exact frontier_subset_closure hfront
      have hcapLim : Tendsto cap (𝓝[K] 0) (𝓝 0) := by
        simpa only [hcapZero] using (hcapContinuous 0 h0K).tendsto
      have hmLim : Tendsto (fun z => ((j : ℝ) + 1) * cap z)
          (𝓝[K] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hcapLim)
      have heLim : Tendsto (fun z => ((((j : ℝ) + 1) * cap z : ℝ) : EReal))
          (𝓝[K] 0) (𝓝 0) :=
        (continuous_coe_real_ereal.tendsto 0).comp hmLim
      simpa only [w] using heLim.mono_left (nhdsWithin_mono _ subset_closure)
  · intro k hk
    let E := K ∩ {z | (1 / (k : ℝ)) ≤
      Real.sqrt (PParabolic.spatialLength z.1 ^ 2 + z.2 ^ 2)}
    have hEcompact : IsCompact E :=
      hKcompact.inter_right (isClosed_le continuous_const hdist)
    obtain ⟨δ, hδ, hδE⟩ := hEcompact.exists_forall_le'
      (hcapContinuous.mono inter_subset_left) (a := 0) (by
        intro z hz
        have hne : z ≠ 0 := by
          intro he
          have hlen0 : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
            simp [PParabolic.Analysis.spatialLength_eq_norm]
          have hcontr : (1 / (k : ℝ)) ≤ 0 := by
            have hz0 := he ▸ hz
            change (0 : PParabolic.Space n × ℝ) ∈ K ∧
              (1 / (k : ℝ)) ≤ Real.sqrt
                (PParabolic.spatialLength (0 : PParabolic.Space n) ^ 2 + (0 : ℝ) ^ 2) at hz0
            have hh := hz0.2
            simpa [hlen0] using hh
          have hkpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
          exact (not_le_of_gt hkpos) hcontr
        exact hcapPos z hz.1 hne)
    obtain ⟨j, hj⟩ := exists_nat_gt ((k : ℝ) / (δ / 2))
    have hlarge : (k : ℝ) < (j : ℝ) * (δ / 2) :=
      (div_lt_iff₀ (by linarith : (0 : ℝ) < δ / 2)).mp hj
    refine ⟨j, ?_⟩
    intro z hzfront hdistz
    have hzK : z ∈ K := by
      change z ∈ closure Θ
      exact frontier_subset_closure hzfront
    have hdistz' : 1 / (k : ℝ) ≤
        Real.sqrt (PParabolic.spatialLength z.1 ^ 2 + z.2 ^ 2) := by
      simpa using hdistz
    have hzE : z ∈ E := ⟨hzK, hdistz'⟩
    have hcapz : δ ≤ cap z := hδE z hzE
    have hev : ∀ᶠ y in 𝓝[K] z, δ / 2 < cap y :=
      (hcapContinuous z hzK).eventually (Ioi_mem_nhds (by linarith [hδ]))
    have hevD : ∀ᶠ y in 𝓝[Θ] z, δ / 2 < cap y :=
      hev.filter_mono (nhdsWithin_mono _ subset_closure)
    have hbound : ∀ᶠ y in 𝓝[Θ] z,
        (k : EReal) ≤ ((((j : ℝ) + 1) * cap y : ℝ) : EReal) := by
      filter_upwards [hevD] with y hy
      apply EReal.coe_le_coe_iff.mpr
      have hstep : (j : ℝ) * (δ / 2) ≤ ((j : ℝ) + 1) * (δ / 2) := by
        apply mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
      have hstep2 : ((j : ℝ) + 1) * (δ / 2) ≤ ((j : ℝ) + 1) * cap y :=
        mul_le_mul_of_nonneg_left hy.le (by positivity)
      exact le_of_lt (hlarge.trans_le (hstep.trans hstep2))
    exact le_liminf_of_le (h := hbound)

private theorem origin_regular_singular_strict_unit {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (hp : critical n < q.val) (hp2 : q.val < 2) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn q
      (PParabolic.Examples.cuspDomain (n := n) q.val 1)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn q.val 1 q.pos (by norm_num)).2.2.2.2⟩ := by
  obtain ⟨P⟩ := parameters_exist hn hp hp2
  obtain ⟨R, hR, hcut⟩ := profile_cutoff hn q.one_lt hp2 P
  obtain ⟨w, hw⟩ := strict_profile_barrierFamily hn q P hp2 ⟨R, hR, hcut⟩
  have hgeometry := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn q.val 1 q.pos (by norm_num)
  exact PParabolic.Boundary.Regular.SodaCan.barrierFamily_implies_regular_all
    hn q (PParabolic.Examples.cuspDomain (n := n) q.val 1)
    hgeometry.2.2.1 hgeometry.1 hgeometry.2.1 0 hgeometry.2.2.2.2 w hw

private theorem strict_perronRegular_congr {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) {U V : Set (PParabolic.Space n × ℝ)}
    (hUV : U = V) (ξ : frontier U) (η : frontier V) (hpoint : ξ.1 = η.1) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn q U ξ ↔
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn q V η := by
  cases hUV
  have hξ : ξ = η := by
    apply Subtype.ext
    exact hpoint
  cases hξ
  rfl

/-- The strict singular endpoint is regular at every positive cusp height.
The unit-height barrier family is transported by the native BB26 time
dilation equivalence. -/
theorem origin_regular_singular_strict {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (hp : critical n < q.val) (hp2 : q.val < 2)
    {θ : ℝ} (hθ : 0 < θ) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn q
      (PParabolic.Examples.cuspDomain (n := n) q.val θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn q.val θ q.pos hθ).2.2.2.2⟩ := by
  let U₁ := PParabolic.Examples.cuspDomain (n := n) q.val 1
  let Uθ := PParabolic.Examples.cuspDomain (n := n) q.val θ
  have hpre : PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹' U₁ = Uθ :=
    PParabolic.Examples.SodaCan.cuspDomain_timeDilation_preimage hθ
  have hfront₁ : (0 : PParabolic.Space n × ℝ) ∈ frontier U₁ := by
    simpa [U₁] using (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn q.val 1 q.pos (by norm_num)).2.2.2.2
  have hfrontθ : (0 : PParabolic.Space n × ℝ) ∈ frontier Uθ := by
    simpa [Uθ] using (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn q.val θ q.pos hθ).2.2.2.2
  have hb : 0 < (1 / θ : ℝ) := one_div_pos.mpr hθ
  let ξθ : frontier (PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹' U₁) :=
    ⟨0, by rw [hpre]; exact hfrontθ⟩
  have htransport := PParabolic.Examples.SodaCan.isPerronRegular_spaceTimeDilation_iff
    hn q (ne_of_lt hp2) hb U₁ ξθ
  have himage : PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph
      (1 / θ) hb U₁ ξθ = ⟨0, hfront₁⟩ := by
    apply Subtype.ext
    simp [ξθ, PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph,
      PParabolic.Equation.Analysis.frontierHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilationHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilation]
  have hunit := origin_regular_singular_strict_unit hn q hp hp2
  have hunitAtMap := (strict_perronRegular_congr hn q (rfl : U₁ = U₁)
    ⟨0, hfront₁⟩
    (PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph
      (1 / θ) hb U₁ ξθ)
    (congrArg Subtype.val himage).symm).mp hunit
  have hpreRegular := htransport.mpr hunitAtMap
  exact (strict_perronRegular_congr hn q hpre ξθ ⟨0, hfrontθ⟩ rfl).mp hpreRegular

/-! ### The BB26 singular-above input

The following direct cusp-profile proof adapts the source proof in
`formal/SodaCan/Background/Providers/KnownSingularAbove.lean` at donor commit
`e0a0e55b3934b70929110985784dc407477af8d3`. The profile and radial residual
are checked here against the native weak-supersolution and barrier-family
interfaces; no source background class is assumed.

Declaration map for this port at that commit and path: donor definitions
`alpha`, `delta`, `profile`, `radial`, and `member` supply local
`bb26Alpha`, `bb26Delta`, `bb26Profile`, `bb26Radial`, and `bb26Member`.
Donor `alpha_bounds`, `delta_pos`, `exists_nat_power_bound`, and
`profile_continuous` supply local `bb26_alpha_bounds`, `bb26_delta_pos`,
`bb26_exists_nat_power_bound`, and `bb26_profile_continuous`. Donor
`profile_smooth` and `member_smooth` are adapted to
`bb26_profile_contDiffAt_two`. Donor `radial_smooth` supplies the smoothness
field in `bb26_radial_divergence`; `radial_derivative` and `radial_second`
are adapted to `bb26_radial_first` and `bb26_radial_second`. The donor radial
time calculation is `member_timeDerivative`, adapted to
`bb26_radial_timeDerivative`. Donor `member_eq_radial` and
`member_eq_amplification` are represented by `bb26Member` and
`bb26_member_eq_scaled_profile`. Donor `radial_gradient_pos`,
`radial_power_shape`, and `radial_laplacian` are adapted to
`bb26_profile_testGradient_eq_radial`, `bb26_flux_divergence_eq_radial`, and
`bb26_radial_divergence`. Donor `mixed_exponent` and `mixed_factor_le_one`
feed `bb26_mixed_factor_le_one`; donor `amplified_residual` is
`bb26_amplified_residual_nonneg`; donor `regular_half` is `bb26_regular_half`;
and `knownSingularAbove_proof` is the pair
`bb26_origin_regular_above_unit` / `origin_regular_singular_above`. The
correspondence keeps the same positive-radius, half-height, and common
amplitude scopes while replacing donor background-class inputs with the
native PParabolic interfaces.
-/

private noncomputable def bb26Alpha (p l : ℝ) : ℝ := 1 - p / l

private noncomputable def bb26Delta (n : ℕ) (p a : ℝ) : ℝ :=
  (n : ℝ) - p + (p - 1) * a

private noncomputable def bb26Profile {n : ℕ} (a : ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.spatialLength z.1 ^ a - (-z.2) ^ a

private noncomputable def bb26Radial (j : ℕ) (a r t : ℝ) : ℝ :=
  (j : ℝ) * r ^ a - (j : ℝ) * (-t) ^ a

private theorem bb26_alpha_bounds {p l : ℝ} (hp : 0 < p) (hl : p < l) :
    0 < bb26Alpha p l ∧ bb26Alpha p l < 1 := by
  have hl0 : 0 < l := lt_trans hp hl
  have hquot : 0 < p / l ∧ p / l < 1 := by
    constructor
    · exact div_pos hp hl0
    · exact (div_lt_one hl0).2 hl
  unfold bb26Alpha
  constructor <;> linarith

private theorem bb26_delta_pos {n : ℕ} {p a : ℝ} (hn : 2 ≤ n)
    (hp1 : 1 < p) (hp2 : p < 2) (ha : 0 < a) :
    0 < bb26Delta n p a := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold bb26Delta
  nlinarith

private theorem bb26_exists_nat_power_bound {q M : ℝ} (hq : 0 < q) (hM : 0 < M) :
    ∃ J : ℕ, 1 ≤ J ∧ M ≤ (J : ℝ) ^ q := by
  let R := M ^ (1 / q)
  have hR : 0 < R := Real.rpow_pos_of_pos hM _
  obtain ⟨J, hJ⟩ := exists_nat_gt (max R 1)
  have hJ1lt : (1 : ℝ) < (J : ℝ) := lt_of_le_of_lt (le_max_right R 1) hJ
  have hJ1 : 1 ≤ J := by exact_mod_cast hJ1lt.le
  have hroot_le : R ≤ (J : ℝ) := (le_max_left R 1).trans hJ.le
  have hpow := Real.rpow_le_rpow hR.le hroot_le hq.le
  have hroot : R ^ q = M := by
    dsimp [R]
    rw [one_div]
    exact Real.rpow_inv_rpow hM.le hq.ne'
  exact ⟨J, hJ1, by rw [← hroot]; exact hpow⟩

private theorem bb26_profile_continuous {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    Continuous (bb26Profile (n := n) a) := by
  unfold bb26Profile
  exact ((Real.continuous_rpow_const ha).comp
      (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst)).sub
    ((Real.continuous_rpow_const ha).comp (continuous_neg.comp continuous_snd))

private theorem bb26_profile_contDiffAt_two {n : ℕ} {a : ℝ}
    {z : PParabolic.Space n × ℝ} (hr : 0 < PParabolic.spatialLength z.1)
    (ht : 0 < -z.2) : ContDiffAt ℝ 2 (bb26Profile (n := n) a) z := by
  have hxv : PParabolic.HilbertVec.ofVec z.1 ≠ 0 := by
    intro h
    have hzero : PParabolic.spatialLength z.1 = 0 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, h, norm_zero]
    exact hr.ne' hzero
  have hvec : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec w.1) z :=
    ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
  have hlen : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : PParabolic.Space n × ℝ => PParabolic.spatialLength w.1) z := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hvec.norm ℝ hxv
  have htime : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : PParabolic.Space n × ℝ => -w.2) z :=
    contDiffAt_snd.neg
  have hfull : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (bb26Profile (n := n) a) z := by
    exact (hlen.rpow_const_of_ne (p := a) hr.ne').sub
      (htime.rpow_const_of_ne (p := a) ht.ne')
  exact hfull.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ by exact le_top))

private theorem bb26_profile_testGradient_eq_radial {n : ℕ} {a : ℝ}
    {x : PParabolic.Space n} {t : ℝ} (hr : 0 < PParabolic.spatialLength x)
    (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (bb26Profile (n := n) a) (x, t) =
      PParabolic.Equation.Internal.radialSliceGradient
        (fun r => r ^ a - (-t) ^ a) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (bb26Profile (n := n) a) (x, t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ (fun y : PParabolic.Space n =>
      (PParabolic.spatialLength y) ^ a - (-t) ^ a) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)
  let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hF := (bb26_profile_contDiffAt_two (a := a) (z := (x, t)) hr ht)
    |>.differentiableAt (by norm_num)
  have hslice : (fun y : PParabolic.Space n =>
      (PParabolic.spatialLength y) ^ a - (-t) ^ a) =
      (bb26Profile (n := n) a) ∘ e := by funext y; rfl
  rw [hslice, fderiv_comp x hF he.differentiableAt]
  have hederiv : fderiv ℝ e x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0 := by
    simp [e, DifferentiableAt.fderiv_prodMk]
  rw [hederiv]
  rfl

private theorem bb26_radial_first (j : ℕ) (a : ℝ) {r : ℝ} (t : ℝ)
    (hr : 0 < r) :
    HasDerivAt (fun s => bb26Radial j a s t)
      ((j : ℝ) * (a * r ^ a / r)) r := by
  unfold bb26Radial
  exact ((power_derivative_quotient a hr).const_mul (j : ℝ)).sub_const
    ((j : ℝ) * (-t) ^ a)

private theorem bb26_radial_second (j : ℕ) (a : ℝ) {r : ℝ} (t : ℝ)
    (hr : 0 < r) :
    deriv (deriv (fun s => bb26Radial j a s t)) r =
      a * (a - 1) * ((j : ℝ) * r ^ a) / r ^ 2 := by
  have heq : (fun s => bb26Radial j a s t) =
      (fun s => (j : ℝ) * s ^ a + (-(j : ℝ) * (-t) ^ a) * s ^ (0 : ℝ)) := by
    funext s
    simp [bb26Radial, Real.rpow_zero]
    ring
  rw [heq]
  have h := twoPower_second (j : ℝ) (-(j : ℝ) * (-t) ^ a) a 0 hr
  rw [h]
  simp only [Real.rpow_zero, mul_one, zero_mul, zero_sub, mul_neg, neg_mul]
  field_simp
  ring

private theorem bb26_radial_time (j : ℕ) (a r : ℝ) {t : ℝ}
    (ht : 0 < -t) :
    HasDerivAt (fun s => bb26Radial j a r s)
      ((j : ℝ) * (a * (-t) ^ (a - 1))) t := by
  have hp : HasDerivAt (fun s : ℝ => (-s) ^ a)
      (-a * (-t) ^ (a - 1)) t := by
    simpa [id_eq, mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_id t).neg.rpow_const (Or.inl ht.ne')
  convert! (hp.const_mul (j : ℝ)).const_sub ((j : ℝ) * r ^ a) using 1
  ring

private theorem bb26_radial_derivative_shape {p a r : ℝ} {j : ℕ}
    (hj : 0 < (j : ℝ)) (ha : 0 < a) (hr : 0 < r) :
    (((j : ℝ) * (a * r ^ a / r)) ^ (p - 1)) / r =
      (j : ℝ) ^ (p - 1) * a ^ (p - 1) * r ^ (a * (p - 1) - p) := by
  have hv : (j : ℝ) * (a * r ^ a / r) =
      (j : ℝ) * a * r ^ (a - 1) := by
    calc
      _ = (j : ℝ) * a * (r ^ a / r) := by ring
      _ = (j : ℝ) * a * (r ^ a / r ^ (1 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hr]
  have hrpow : (r ^ (a - 1)) ^ (p - 1) = r ^ ((a - 1) * (p - 1)) :=
    (Real.rpow_mul hr.le _ _).symm
  have hfac : ((j : ℝ) * a * r ^ (a - 1)) ^ (p - 1) =
      (j : ℝ) ^ (p - 1) * a ^ (p - 1) * r ^ ((a - 1) * (p - 1)) := by
    calc
      _ = ((j : ℝ) * a) ^ (p - 1) * (r ^ (a - 1)) ^ (p - 1) := by
        rw [← Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _)]
      _ = _ := by rw [Real.mul_rpow hj.le ha.le, hrpow]
  calc
    _ = ((j : ℝ) * a * r ^ (a - 1)) ^ (p - 1) / r := by rw [hv]
    _ = _ := by rw [hfac]
    _ = ((j : ℝ) ^ (p - 1) * a ^ (p - 1)) *
        (r ^ ((a - 1) * (p - 1)) / r) := by ring
    _ = ((j : ℝ) ^ (p - 1) * a ^ (p - 1)) *
        (r ^ ((a - 1) * (p - 1)) / r ^ (1 : ℝ)) := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_sub hr]
      congr 2
      ring

private theorem bb26_radial_divergence {n : ℕ} (q : PParabolic.Exponent)
    (j : ℕ) (a : ℝ) {x : PParabolic.Space n} {t : ℝ}
    (hj : 1 ≤ j) (ha : 0 < a) (hr : 0 < PParabolic.spatialLength x) :
    PParabolic.Equation.spatialDivergence
      (fun y => PParabolic.Equation.pFlux q
        (PParabolic.Equation.Internal.radialSliceGradient
          (fun r => bb26Radial j a r t) y)) x =
      (j : ℝ) ^ (q.val - 1) * a ^ (q.val - 1) *
        bb26Delta n q.val a *
          PParabolic.spatialLength x ^ (a * (q.val - 1) - q.val) := by
  let r := PParabolic.spatialLength x
  let f : ℝ → ℝ := fun s => bb26Radial j a s t
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hd := bb26_radial_first j a (t := t) (r := r) hr
  have hderivpos : 0 < deriv f r := by
    change 0 < deriv (fun s => bb26Radial j a s t) r
    rw [hd.deriv]
    positivity
  have hf2 : ContDiffAt ℝ 2 f r := by
    have hpos : 0 < r := hr
    have hfirst : ContDiffAt ℝ 2 (fun s : ℝ => (j : ℝ) * s ^ a) r :=
      contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hr.ne')
    have hconst : ContDiffAt ℝ 2 (fun _ : ℝ => (j : ℝ) * (-t) ^ a) r :=
      contDiffAt_const
    exact (hfirst.sub hconst).congr_of_eventuallyEq <| Filter.Eventually.of_forall
      (by intro s; rfl)
  have hf1 : ContDiffAt ℝ 1 f r := hf2.of_le (by norm_num)
  have hsecond : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
    (hf2.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      (by norm_num) |>.hasDerivAt
  have hdiv := PParabolic.Equation.spatialDivergence_pFlux_radial_local
    q hf1 hr hsecond hderivpos.ne'
  have hsecondValue : deriv (deriv f) r =
      a * (a - 1) * ((j : ℝ) * r ^ a) / r ^ 2 := by
    simpa [f] using bb26_radial_second j a (t := t) (r := r) hr
  have hfirstValue : deriv f r = (j : ℝ) * (a * r ^ a / r) := by
    simpa [f] using hd.deriv
  have hbracket : (q.val - 1) * deriv (deriv f) r +
      ((n : ℝ) - 1) * deriv f r / r =
        ((j : ℝ) * a * r ^ a / r ^ 2) * bb26Delta n q.val a := by
    rw [hsecondValue, hfirstValue]
    dsimp [r, bb26Delta]
    field_simp [hr.ne']
    ring
  rw [hdiv, abs_of_pos hderivpos, hbracket]
  rw [hfirstValue]
  let v := (j : ℝ) * (a * r ^ a / r)
  have hvpos : 0 < v := by dsimp [v]; positivity
  have hvr : v / r = (j : ℝ) * a * r ^ a / r ^ 2 := by
    dsimp [v]
    field_simp [hr.ne']
  have hvpow : v ^ (q.val - 2) * v = v ^ (q.val - 1) := by
    calc
      _ = v ^ ((q.val - 2) + 1) := by
        rw [Real.rpow_add hvpos]
        simp [mul_comm]
      _ = _ := by congr 1; ring
  have hshape := bb26_radial_derivative_shape (p := q.val) hj0 ha hr
  calc
    _ = (v ^ (q.val - 2) * (v / r)) * bb26Delta n q.val a := by
      dsimp [v]
      rw [hvr]
      ring
    _ = (v ^ (q.val - 2) * v / r) * bb26Delta n q.val a := by ring
    _ = (v ^ (q.val - 1) / r) * bb26Delta n q.val a := by rw [hvpow]
    _ = _ := by
      rw [show v ^ (q.val - 1) / r =
        (j : ℝ) ^ (q.val - 1) * a ^ (q.val - 1) *
          r ^ (a * (q.val - 1) - q.val) by simpa [v] using hshape]
      ring

private theorem bb26_radial_timeDerivative {n : ℕ} (a : ℝ) (j : ℕ)
    {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (fun z => bb26Radial j a (PParabolic.spatialLength z.1) z.2) (x, t) =
      (j : ℝ) * (a * (-t) ^ (a - 1)) := by
  let u : PParabolic.Space n × ℝ → ℝ := fun z =>
    bb26Radial j a (PParabolic.spatialLength z.1) z.2
  change fderiv ℝ u (x, t) (0, 1) = _
  let e : ℝ → PParabolic.Space n × ℝ := fun s => (x, s)
  have he : HasDerivAt e (0, 1) t := by
    simpa [e] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hbase := bb26_profile_contDiffAt_two (a := a) (z := (x, t)) hr ht
  have hu : u = fun z => (j : ℝ) * bb26Profile a z := by
    funext z
    simp [u, bb26Profile, bb26Radial]
    ring
  have hucont : ContDiffAt ℝ 2 u (x, t) := by
    rw [hu]
    exact contDiffAt_const.mul hbase
  have hderiv := (hucont.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t he
  have hslice : (fun s => u (x, s)) = fun s => bb26Radial j a
      (PParabolic.spatialLength x) s := by funext s; rfl
  rw [show fderiv ℝ u (x, t) (0, 1) = deriv (fun s => u (x, s)) t from hderiv.deriv.symm]
  rw [hslice, (bb26_radial_time j a (PParabolic.spatialLength x) ht).deriv]

private theorem bb26_scaled_testGradient_eq_radial {n : ℕ} {a A : ℝ}
    {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (ht : 0 < -t) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun z => A * bb26Profile (n := n) a z) (x, t) =
      PParabolic.Equation.Internal.radialSliceGradient
        (fun r => A * (r ^ a - (-t) ^ a)) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun z => A * bb26Profile (n := n) a z) (x, t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ (fun y : PParabolic.Space n =>
      A * ((PParabolic.spatialLength y) ^ a - (-t) ^ a)) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)
  let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hscale : ContDiffAt ℝ 2
      (fun _ : PParabolic.Space n × ℝ => A) (x, t) := contDiffAt_const
  have hF := (hscale.mul
    (bb26_profile_contDiffAt_two (a := a) (z := (x, t)) hr ht)).differentiableAt
      (by norm_num)
  have hslice : (fun y : PParabolic.Space n =>
      A * ((PParabolic.spatialLength y) ^ a - (-t) ^ a)) =
      (fun z => A * bb26Profile (n := n) a z) ∘ e := by funext y; rfl
  rw [hslice, fderiv_comp x hF he.differentiableAt]
  have hederiv : fderiv ℝ e x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0 := by
    simp [e, DifferentiableAt.fderiv_prodMk]
  rw [hederiv]
  rfl

private theorem bb26_flux_divergence_eq_radial {n : ℕ} (q : PParabolic.Exponent)
    (a A : ℝ) {x : PParabolic.Space n} {t : ℝ}
    (ha : 0 < a) (hr : 0 < PParabolic.spatialLength x) (ht : 0 < -t)
    (hA : 0 < A) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun z => PParabolic.Equation.pFlux q
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (fun w => A * bb26Profile (n := n) a w) z)) (x, t) =
    PParabolic.Equation.spatialDivergence
      (fun y => PParabolic.Equation.pFlux q
        (PParabolic.Equation.Internal.radialSliceGradient
          (fun r => A * (r ^ a - (-t) ^ a)) y)) x := by
  let f : PParabolic.Space n × ℝ → ℝ := fun w => A * bb26Profile a w
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    PParabolic.Equation.pFlux q
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)
  have hprofile := bb26_profile_contDiffAt_two (a := a) (z := (x, t)) hr ht
  have hscale : ContDiffAt ℝ 2
      (fun _ : PParabolic.Space n × ℝ => A) (x, t) := contDiffAt_const
  have hscaled : ContDiffAt ℝ 2 f (x, t) := by
    change ContDiffAt ℝ 2 (fun z => A * bb26Profile a z) (x, t)
    exact hscale.mul hprofile
  have hgrad := contDiffAt_testSpatialGradient hscaled
  have hfirst : HasDerivAt (fun r : ℝ => A * (r ^ a - (-t) ^ a))
      (A * (a * (PParabolic.spatialLength x) ^ a /
        PParabolic.spatialLength x)) (PParabolic.spatialLength x) := by
    exact (power_derivative_quotient a hr).sub_const ((-t) ^ a) |>.const_mul A
  have hfirstpos : 0 < deriv (fun r : ℝ => A * (r ^ a - (-t) ^ a))
      (PParabolic.spatialLength x) := by
    rw [hfirst.deriv]
    exact mul_pos hA (by positivity [ha, hr])
  have hgradne : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x, t) ≠ 0 := by
    rw [show f = (fun z => A * bb26Profile a z) by rfl,
      bb26_scaled_testGradient_eq_radial hr ht]
    have hpowTop : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ => r ^ a)
        (PParabolic.spatialLength x) :=
      contDiffAt_id.rpow_const_of_ne (p := a) hr.ne'
    have hpow : ContDiffAt ℝ 1 (fun r : ℝ => r ^ a)
        (PParabolic.spatialLength x) := hpowTop.of_le (by norm_num)
    have hscalar : ContDiffAt ℝ 1 (fun _ : ℝ => (-t) ^ a)
        (PParabolic.spatialLength x) := contDiffAt_const
    have hscale : ContDiffAt ℝ 1 (fun _ : ℝ => A)
        (PParabolic.spatialLength x) := contDiffAt_const
    have hsliceCD : ContDiffAt ℝ 1 (fun r : ℝ => A * (r ^ a - (-t) ^ a))
        (PParabolic.spatialLength x) := hscale.mul (hpow.sub hscalar)
    rw [PParabolic.Equation.Internal.radialSliceGradient_eq _ _ hr
      (hsliceCD.differentiableAt (by norm_num))]
    have hvec : PParabolic.HilbertVec.ofVec x ≠ 0 := by
      intro he
      have hzero : PParabolic.spatialLength x = 0 := by
        rw [PParabolic.Analysis.spatialLength_eq_norm, he, norm_zero]
      exact hr.ne' hzero
    exact smul_ne_zero (div_ne_zero hfirstpos.ne' hr.ne') hvec
  have hF : ContDiffAt ℝ 1 F (x, t) := by
    change ContDiffAt ℝ 1 (PParabolic.Equation.pFlux q ∘
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) (x, t)
    exact (pFlux_contDiffAt_nonzero q _ hgradne).comp (x, t) hgrad
  have hjoint := spaceTimeSpatialDivergence_eq_slice_local hF
  have hlength : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength y) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,
      PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hnear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      0 < PParabolic.spatialLength y :=
    hlength.continuousAt.eventually (Ioi_mem_nhds hr)
  have hcoordinate (i : Fin n) :
      (fun y : PParabolic.Space n => F (y, t) i) =ᶠ[𝓝 x]
        (fun y => PParabolic.Equation.pFlux q
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => A * (r ^ a - (-t) ^ a)) y) i) := by
    filter_upwards [hnear] with y hyr
    simpa [F, f] using congrArg (fun v : PParabolic.HilbertVec n =>
      PParabolic.Equation.pFlux q v i)
        (bb26_scaled_testGradient_eq_radial (a := a) (A := A) hyr ht)
  have hslice : PParabolic.Equation.spatialDivergence (fun y => F (y, t)) x =
      PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux q
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => A * (r ^ a - (-t) ^ a)) y)) x := by
    unfold PParabolic.Equation.spatialDivergence
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hcoordinate i).fderiv_eq
  change PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x, t) = _
  rw [hjoint]
  exact hslice

private noncomputable def bb26Member {n : ℕ} (j : ℕ) (a : ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  bb26Radial j a (PParabolic.spatialLength z.1) z.2

private theorem bb26_member_eq_scaled_profile {n : ℕ} (j : ℕ) (a : ℝ) :
    bb26Member (n := n) j a = fun z => (j : ℝ) * bb26Profile a z := by
  funext z
  simp [bb26Member, bb26Radial, bb26Profile]
  ring

private theorem bb26_mixed_factor_le_one {n : ℕ} {q : PParabolic.Exponent}
    {l : ℝ} {z : PParabolic.Space n × ℝ} (hn : 2 ≤ n) (hl : q.val < l)
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l (1 / 2 : ℝ)) :
    (-z.2) ^ (1 - bb26Alpha q.val l) *
      PParabolic.spatialLength z.1 ^
        (bb26Alpha q.val l * (q.val - 1) - q.val) ≤ 1 := by
  let a := bb26Alpha q.val l
  let r := PParabolic.spatialLength z.1
  let y := -z.2
  let b := 1 - a
  have ha := bb26_alpha_bounds q.pos hl
  have hp1 := q.one_lt
  have hl0 : 0 < l := lt_trans q.pos hl
  have hb : 0 < b := by dsimp [b, a]; linarith [ha.2]
  have hne : z ≠ 0 := by
    intro he
    subst z
    simp [PParabolic.Examples.cuspDomain] at hz
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn l (1 / 2 : ℝ) hl0 (by norm_num)
  have hcoord := hgeom.2.2.2.1 z (subset_closure hz)
  have hrnonneg : 0 ≤ r := by
    dsimp [r]
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  have hr : 0 < r := by
    by_contra hnot
    have hrzero : r = 0 := le_antisymm (le_of_not_gt hnot) hrnonneg
    have hyupper0 : y ≤ 0 := by
      simpa [r, y, hrzero, Real.zero_rpow hl0.ne'] using hcoord.2.1
    have hypos : 0 < y := by simpa [y] using hz.1
    linarith
  have hy : 0 < y := by simpa [y] using hz.1
  have hyupper : y ≤ (1 / 2 : ℝ) * r ^ l := by
    simpa [r, y] using hcoord.2.1
  have hpow : y ^ b ≤ ((1 / 2 : ℝ) * r ^ l) ^ b :=
    Real.rpow_le_rpow hy.le hyupper hb.le
  have hexp : l * b + (a * (q.val - 1) - q.val) = a * (q.val - 1) := by
    dsimp [a, b, bb26Alpha]
    field_simp [hl0.ne']
    ring
  have hspacepow : r ^ (a * (q.val - 1)) ≤ 1 := by
    apply Real.rpow_le_one hr.le hcoord.2.2
    exact (mul_pos ha.1 (by linarith [hp1])).le
  have hhalf : (1 / 2 : ℝ) ^ b ≤ 1 := by
    apply Real.rpow_le_one (by norm_num) (by norm_num)
    exact hb.le
  have hproduct : (1 / 2 : ℝ) ^ b * r ^ (a * (q.val - 1)) ≤ 1 :=
    mul_le_one₀ hhalf (Real.rpow_nonneg hr.le _) hspacepow
  calc
    _ ≤ ((1 / 2 : ℝ) * r ^ l) ^ b *
        r ^ (a * (q.val - 1) - q.val) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr.le _)
    _ = (1 / 2 : ℝ) ^ b * r ^ (l * b + (a * (q.val - 1) - q.val)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul hr.le, Real.rpow_add hr]
      ring
    _ = (1 / 2 : ℝ) ^ b * r ^ (a * (q.val - 1)) := by rw [hexp]
    _ ≤ 1 := hproduct

private theorem bb26_amplified_residual_nonneg {n : ℕ}
    (hn : 2 ≤ n) (q : PParabolic.Exponent) (l : ℝ)
    (hp2 : q.val < 2) (hl : q.val < l)
    (J j : ℕ) (hJ : 1 ≤ J)
    (hJbound : (bb26Alpha q.val l) ^ (q.val - 2) *
      bb26Delta n q.val (bb26Alpha q.val l) ≤ (J : ℝ) ^ (2 - q.val))
    (hj : J ≤ j) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l (1 / 2 : ℝ)) :
    0 ≤ PParabolic.Equation.classicalResidual q
      (fun w => (j : ℝ) * bb26Profile (n := n) (bb26Alpha q.val l) w) z := by
  let a := bb26Alpha q.val l
  let r := PParabolic.spatialLength z.1
  let y := -z.2
  have ha := bb26_alpha_bounds q.pos hl
  have hp1 := q.one_lt
  have hne : z ≠ 0 := by
    intro he
    subst z
    simp [PParabolic.Examples.cuspDomain] at hz
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn l (1 / 2 : ℝ) (lt_trans q.pos hl) (by norm_num)
  have hcoord := hgeom.2.2.2.1 z (subset_closure hz)
  have hrnonneg : 0 ≤ r := by
    dsimp [r]
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  have hr : 0 < r := by
    by_contra hnot
    have hrzero : r = 0 := le_antisymm (le_of_not_gt hnot) hrnonneg
    have hyupper0 : y ≤ 0 := by
      simpa [r, y, hrzero, Real.zero_rpow (ne_of_gt (lt_trans q.pos hl))] using
        hcoord.2.1
    have hypos : 0 < y := by simpa [y] using hz.1
    linarith
  have ht : 0 < y := by simpa [y] using hz.1
  have hjnat : 1 ≤ j := le_trans hJ hj
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have htime := bb26_radial_timeDerivative a j hr (by simpa [y] using hz.1)
  have hdivRad := bb26_radial_divergence q j a
    (x := z.1) (t := z.2) hjnat ha.1 hr
  have hmember := bb26_member_eq_scaled_profile (n := n) j a
  have hscaledFlux := bb26_flux_divergence_eq_radial q a (j : ℝ)
    (ha := ha.1) (hr := hr) (ht := by simpa [y] using hz.1)
    (by exact_mod_cast (show 0 < j by omega))
  have hradfun : (fun s : ℝ => (j : ℝ) * (s ^ a - y ^ a)) =
      (fun s => bb26Radial j a s z.2) := by
    funext s
    simp [y, bb26Radial]
    ring
  have htimeProfile : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (fun w => (j : ℝ) * bb26Profile a w) z =
        (j : ℝ) * (a * y ^ (a - 1)) := by
    rw [← hmember]
    change PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (fun w => bb26Radial j a (PParabolic.spatialLength w.1) w.2)
      (z.1, z.2) = _
    simpa [y] using htime
  have hratio : PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun w => PParabolic.Equation.pFlux q
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (fun w => (j : ℝ) * bb26Profile a w) w)) z =
      ((j : ℝ) * (a * y ^ (a - 1))) *
        ((j : ℝ) ^ (q.val - 2) *
          (a ^ (q.val - 2) * bb26Delta n q.val a) *
          (y ^ (1 - a) * r ^ (a * (q.val - 1) - q.val))) := by
    rw [hscaledFlux, hradfun, hdivRad]
    have hjpow : (j : ℝ) ^ (q.val - 1) =
        (j : ℝ) * (j : ℝ) ^ (q.val - 2) := by
      rw [show q.val - 1 = 1 + (q.val - 2) by ring,
        Real.rpow_add hjpos, Real.rpow_one]
    have hapow : a ^ (q.val - 1) = a * a ^ (q.val - 2) := by
      rw [show q.val - 1 = 1 + (q.val - 2) by ring,
        Real.rpow_add ha.1, Real.rpow_one]
    have hycancel : y ^ (a - 1) * y ^ (1 - a) = 1 := by
      rw [← Real.rpow_add ht]
      simp
    have hyRadCancel : y ^ (a - 1) *
        (y ^ (1 - a) * r ^ (a * (q.val - 1) - q.val)) =
        r ^ (a * (q.val - 1) - q.val) := by
      calc
        _ = (y ^ (a - 1) * y ^ (1 - a)) *
            r ^ (a * (q.val - 1) - q.val) := by ring
        _ = _ := by rw [hycancel]; ring
    rw [hjpow, hapow]
    have hfactorEq : ((j : ℝ) * a * y ^ (a - 1)) *
        ((j : ℝ) ^ (q.val - 2) *
          (a ^ (q.val - 2) * bb26Delta n q.val a) *
          (y ^ (1 - a) * r ^ (a * (q.val - 1) - q.val))) =
        (j : ℝ) * a * (j : ℝ) ^ (q.val - 2) *
          a ^ (q.val - 2) * bb26Delta n q.val a *
          r ^ (a * (q.val - 1) - q.val) := by
      calc
        _ = ((j : ℝ) * a * (j : ℝ) ^ (q.val - 2) *
            (a ^ (q.val - 2) * bb26Delta n q.val a)) *
            (y ^ (a - 1) * (y ^ (1 - a) *
              r ^ (a * (q.val - 1) - q.val))) := by ring
        _ = _ := by rw [hyRadCancel]; ring
    calc
      _ = (j : ℝ) * a * (j : ℝ) ^ (q.val - 2) *
          a ^ (q.val - 2) * bb26Delta n q.val a *
          r ^ (a * (q.val - 1) - q.val) := by ring
      _ = _ := by simpa [r, mul_assoc, mul_comm, mul_left_comm] using hfactorEq.symm
  have hq : 0 < 2 - q.val := by linarith
  have hd : 0 < bb26Delta n q.val a :=
    bb26_delta_pos hn q.one_lt hp2 ha.1
  have hcoef : 0 < a ^ (q.val - 2) * bb26Delta n q.val a :=
    mul_pos (Real.rpow_pos_of_pos ha.1 _) hd
  have hJcast : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hJpow : (J : ℝ) ^ (2 - q.val) ≤ (j : ℝ) ^ (2 - q.val) :=
    Real.rpow_le_rpow (Nat.cast_nonneg J) hJcast hq.le
  have hcoefLe : a ^ (q.val - 2) * bb26Delta n q.val a ≤
      (j : ℝ) ^ (2 - q.val) := hJbound.trans hJpow
  have hjpowpos : 0 < (j : ℝ) ^ (2 - q.val) :=
    Real.rpow_pos_of_pos hjpos _
  have hjneg : (j : ℝ) ^ (q.val - 2) =
      ((j : ℝ) ^ (2 - q.val))⁻¹ := by
    rw [show q.val - 2 = -(2 - q.val) by ring,
      Real.rpow_neg (Nat.cast_nonneg j)]
  have hjcoef : (j : ℝ) ^ (q.val - 2) *
      (a ^ (q.val - 2) * bb26Delta n q.val a) ≤ 1 := by
    rw [hjneg]
    calc
      _ = (a ^ (q.val - 2) * bb26Delta n q.val a) /
          (j : ℝ) ^ (2 - q.val) := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := (div_le_one hjpowpos).2 hcoefLe
  have hmixed := bb26_mixed_factor_le_one hn hl hz
  have hmixedNonneg : 0 ≤ y ^ (1 - a) * r ^
      (a * (q.val - 1) - q.val) :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hr.le _)
  have hfactor : (j : ℝ) ^ (q.val - 2) *
      (a ^ (q.val - 2) * bb26Delta n q.val a) *
      (y ^ (1 - a) * r ^ (a * (q.val - 1) - q.val)) ≤ 1 :=
    mul_le_one₀ hjcoef hmixedNonneg hmixed
  have htimePos : 0 ≤ (j : ℝ) * (a * y ^ (a - 1)) :=
    mul_nonneg (Nat.cast_nonneg j)
      (mul_nonneg ha.1.le (Real.rpow_nonneg ht.le _))
  rw [PParabolic.Equation.classicalResidual]
  rw [htimeProfile]
  rw [hratio]
  exact sub_nonneg.mpr (by nlinarith [mul_le_mul_of_nonneg_left hfactor htimePos])

private theorem bb26_closure_coordinates {n : ℕ} {l θ : ℝ}
    (hn : 2 ≤ n) (hl : 0 < l) (hθ : 0 < θ)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ closure (PParabolic.Examples.cuspDomain (n := n) l θ))
    (hne : z ≠ 0) :
    0 < PParabolic.spatialLength z.1 ∧ 0 ≤ -z.2 ∧
      -z.2 ≤ θ * PParabolic.spatialLength z.1 ^ l ∧
      PParabolic.spatialLength z.1 ≤ 1 := by
  obtain ⟨_, _, _, hcoords, _⟩ :=
    PParabolic.Examples.sodaCan_geometry_all_parameters hn l θ hl hθ
  obtain ⟨ht0, htupper, hradius⟩ := hcoords z hz
  have hrpos : 0 < PParabolic.spatialLength z.1 := by
    by_contra hnot
    have hrzero : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
    have htime : -z.2 = 0 := by
      rw [hrzero, Real.zero_rpow (ne_of_gt hl)] at htupper
      simp only [mul_zero] at htupper
      linarith
    have hnorm : ‖PParabolic.HilbertVec.ofVec z.1‖ = 0 := by
      rw [← PParabolic.Analysis.spatialLength_eq_norm, hrzero]
    have hv : PParabolic.HilbertVec.ofVec z.1 = 0 := norm_eq_zero.mp hnorm
    have hx : z.1 = 0 := by
      apply funext
      intro i
      have hi := congrArg (fun v : PParabolic.HilbertVec n => v i) hv
      simpa [PParabolic.HilbertVec.ofVec] using hi
    have ht : z.2 = 0 := by linarith [htime]
    exact hne (Prod.ext hx ht)
  exact ⟨hrpos, ht0, htupper, hradius⟩

private theorem bb26_profile_superparabolic {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) (l : ℝ) (hp2 : q.val < 2) (hl : q.val < l)
    (J j : ℕ) (hJ : 1 ≤ J)
    (hJbound : (bb26Alpha q.val l) ^ (q.val - 2) *
      bb26Delta n q.val (bb26Alpha q.val l) ≤ (J : ℝ) ^ (2 - q.val))
    (hj : J ≤ j) :
    PParabolic.IsSuperparabolic q
      (PParabolic.Examples.cuspDomain (n := n) l (1 / 2 : ℝ))
      (fun z => (((j : ℝ) * bb26Profile (n := n) (bb26Alpha q.val l) z : ℝ) : EReal)) := by
  let a := bb26Alpha q.val l
  let D := PParabolic.Examples.cuspDomain (n := n) l (1 / 2 : ℝ)
  let f : PParabolic.Space n × ℝ → ℝ := fun z => (j : ℝ) * bb26Profile a z
  have hp0 : 0 < q.val := q.pos
  have ha := bb26_alpha_bounds q.pos hl
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn l (1 / 2 : ℝ) (lt_trans q.pos hl) (by norm_num)
  have hDopen : IsOpen D := by simpa [D] using hgeom.1
  have hjpos : 0 < (j : ℝ) := by
    exact_mod_cast (show 0 < j by omega)
  have hregular : ∀ z ∈ D, ContDiffAt ℝ 1 f z := by
    intro z hz
    have hne : z ≠ 0 := by
      intro he
      subst z
      simp [D, PParabolic.Examples.cuspDomain] at hz
    have hc := bb26_closure_coordinates hn (lt_trans q.pos hl) (by norm_num)
      (subset_closure hz) hne
    have hprofile := bb26_profile_contDiffAt_two (a := a) (z := z) hc.1
      (by linarith [hz.1])
    have hscale : ContDiffAt ℝ 2 (fun _ : PParabolic.Space n × ℝ => (j : ℝ)) z :=
      contDiffAt_const
    have hscaled : ContDiffAt ℝ 2 f z := by
      change ContDiffAt ℝ 2 (fun w => (j : ℝ) * bb26Profile a w) z
      exact hscale.mul hprofile
    exact hscaled.of_le (by norm_num)
  have hflux : ∀ z ∈ D, ContDiffAt ℝ 1
      (fun w => PParabolic.Equation.pFlux q
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f w)) z := by
    intro z hz
    have hne : z ≠ 0 := by
      intro he
      subst z
      simp [D, PParabolic.Examples.cuspDomain] at hz
    have hc := bb26_closure_coordinates hn (lt_trans q.pos hl) (by norm_num)
      (subset_closure hz) hne
    have ht : 0 < -z.2 := by linarith [hz.1]
    have hprofile := bb26_profile_contDiffAt_two (a := a) (z := z) hc.1 ht
    have hscale : ContDiffAt ℝ 2 (fun _ : PParabolic.Space n × ℝ => (j : ℝ)) z :=
      contDiffAt_const
    have hscaled : ContDiffAt ℝ 2 f z := by
      change ContDiffAt ℝ 2 (fun w => (j : ℝ) * bb26Profile a w) z
      exact hscale.mul hprofile
    have hgrad := contDiffAt_testSpatialGradient hscaled
    have hgradne : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z ≠ 0 := by
      rcases z with ⟨x, t⟩
      rw [show f = (fun w => (j : ℝ) * bb26Profile a w) by rfl,
        bb26_scaled_testGradient_eq_radial hc.1 ht]
      have hfirst : HasDerivAt (fun r : ℝ => (j : ℝ) * (r ^ a - (-t) ^ a))
          ((j : ℝ) * (a * (PParabolic.spatialLength x) ^ a /
            PParabolic.spatialLength x)) (PParabolic.spatialLength x) := by
        exact (power_derivative_quotient a hc.1).sub_const ((-t) ^ a) |>.const_mul (j : ℝ)
      have hfirstpos : 0 < deriv (fun r : ℝ => (j : ℝ) * (r ^ a - (-t) ^ a))
          (PParabolic.spatialLength x) := by
        rw [hfirst.deriv]
        exact mul_pos hjpos (div_pos
          (mul_pos ha.1 (Real.rpow_pos_of_pos hc.1 _)) hc.1)
      have htop : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          (fun r : ℝ => r ^ a - (-t) ^ a)
          (PParabolic.spatialLength x) := by
        exact (contDiffAt_id.rpow_const_of_ne (p := a) hc.1.ne').sub contDiffAt_const
      have hsliceCD : ContDiffAt ℝ 1 (fun r : ℝ => (j : ℝ) * (r ^ a - (-t) ^ a))
          (PParabolic.spatialLength x) := by
        exact contDiffAt_const.mul
          (htop.of_le (WithTop.coe_le_coe.mpr (by norm_num : (1 : ℕ∞) ≤ ⊤)))
      rw [PParabolic.Equation.Internal.radialSliceGradient_eq _ _ hc.1
        (hsliceCD.differentiableAt (by norm_num))]
      have hvec : PParabolic.HilbertVec.ofVec x ≠ 0 := by
        intro he
        have hzero : PParabolic.spatialLength x = 0 := by
          rw [PParabolic.Analysis.spatialLength_eq_norm, he, norm_zero]
        exact hc.1.ne' hzero
      exact smul_ne_zero (div_ne_zero hfirstpos.ne' hc.1.ne') hvec
    change ContDiffAt ℝ 1 (PParabolic.Equation.pFlux q ∘
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z
    exact (pFlux_contDiffAt_nonzero q _ hgradne).comp z hgrad
  have hsign : ∀ᵐ z ∂volume.restrict D,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux q
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x, z.2)) i)
            z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hDopen.measurableSet).2
    filter_upwards with z
    intro hz
    have hne : z ≠ 0 := by
      intro he
      subst z
      simp [D, PParabolic.Examples.cuspDomain] at hz
    have hres := bb26_amplified_residual_nonneg hn q l hp2 hl J j hJ
      hJbound hj hz
    rw [PParabolic.Equation.classicalResidual] at hres
    rw [spaceTimeSpatialDivergence_eq_slice_local (hflux z hz)] at hres
    simpa only [PParabolic.Equation.spatialDivergence] using hres
  have hweakWith := PParabolic.Equation.smooth_to_weak_supersolution
    q D hDopen f hregular hflux hsign
  have hweak : PParabolic.IsWeakSupersolution q D f :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      q D hDopen f).mpr
      ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f, hweakWith⟩
  have hcont : ContinuousOn f D := by
    intro z hz
    have hne : z ≠ 0 := by
      intro he
      subst z
      simp [D, PParabolic.Examples.cuspDomain] at hz
    have hc := bb26_closure_coordinates hn (lt_trans q.pos hl) (by norm_num)
      (subset_closure hz) hne
    have hprofile := bb26_profile_contDiffAt_two (a := a) (z := z) hc.1
      (by linarith [hz.1])
    have hscale : ContDiffAt ℝ 2 (fun _ : PParabolic.Space n × ℝ => (j : ℝ)) z :=
      contDiffAt_const
    exact (hscale.mul hprofile).continuousAt.continuousWithinAt
  exact PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
    hn q D hDopen f hcont hweak

private theorem bb26_profile_positive_on_closure {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) {l : ℝ} (hl : q.val < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ closure (PParabolic.Examples.cuspDomain (n := n) l (1 / 2 : ℝ)))
    (hne : z ≠ 0) :
    0 < bb26Profile (n := n) (bb26Alpha q.val l) z := by
  let r := PParabolic.spatialLength z.1
  let y := -z.2
  have ha := bb26_alpha_bounds q.pos hl
  have hlone : 1 < l := lt_trans q.one_lt hl
  have hc := bb26_closure_coordinates hn (lt_trans q.pos hl) (by norm_num) hz hne
  have hrpow : r ^ l ≤ r :=
    Real.rpow_le_self_of_le_one (le_of_lt hc.1) hc.2.2.2 hlone.le
  have hyupper : y ≤ (1 / 2 : ℝ) * r ^ l := by simpa [r, y] using hc.2.2.1
  have hyr : y < r := by
    calc
      y ≤ (1 / 2 : ℝ) * r ^ l := hyupper
      _ ≤ (1 / 2 : ℝ) * r := by nlinarith
      _ < r := by linarith
  change 0 < r ^ bb26Alpha q.val l - y ^ bb26Alpha q.val l
  exact sub_pos.mpr (Real.rpow_lt_rpow hc.2.1 hyr ha.1)

private theorem bb26_regular_half {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) {l : ℝ} (hp2 : q.val < 2) (hl : q.val < l) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn q
      (PParabolic.Examples.cuspDomain (n := n) l (1 / 2 : ℝ))
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l (1 / 2 : ℝ) (lt_trans q.pos hl) (by norm_num)).2.2.2.2⟩ := by
  classical
  let a := bb26Alpha q.val l
  let D := PParabolic.Examples.cuspDomain (n := n) l (1 / 2 : ℝ)
  have ha := bb26_alpha_bounds q.pos hl
  have hd := bb26_delta_pos hn q.one_lt hp2 ha.1
  have hq : 0 < 2 - q.val := by linarith
  have hcoef : 0 < a ^ (q.val - 2) * bb26Delta n q.val a :=
    mul_pos (Real.rpow_pos_of_pos ha.1 _) hd
  obtain ⟨J, hJ, hJbound⟩ := bb26_exists_nat_power_bound hq hcoef
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn l (1 / 2 : ℝ) (lt_trans q.pos hl) (by norm_num)
  have hDopen : IsOpen D := by simpa [D] using hgeom.1
  have hDbdd : Bornology.IsBounded D := by simpa [D] using hgeom.2.1
  have hKcompact : IsCompact (closure D) := hDbdd.isCompact_closure
  have hprofileCont : Continuous (bb26Profile (n := n) a) :=
    bb26_profile_continuous ha.1.le
  have hzero : bb26Profile (n := n) a 0 = 0 := by
    simp [bb26Profile, PParabolic.Analysis.spatialLength_eq_norm]
  have hprofilePos : ∀ z ∈ closure D, z ≠ 0 → 0 < bb26Profile a z := by
    intro z hz hne
    exact bb26_profile_positive_on_closure hn q hl hz hne
  let w : ℕ → PParabolic.Space n × ℝ → EReal := fun j z =>
    (((((J + j + 1 : ℕ) : ℝ) * bb26Profile a z : ℝ) : EReal))
  have hfamily : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily q D 0 w := by
    refine ⟨?_, ?_⟩
    · intro j
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        have hne : z ≠ 0 := by
          intro he
          subst z
          simp [D, PParabolic.Examples.cuspDomain] at hz
        have hprof := hprofilePos z (subset_closure hz) hne
        apply EReal.coe_pos.mpr
        exact mul_pos (by exact_mod_cast (show 0 < J + j + 1 by omega)) hprof
      · have hj : J ≤ J + j + 1 := by omega
        exact bb26_profile_superparabolic hn q l hp2 hl J (J + j + 1)
          hJ hJbound hj
      · have hreal : Tendsto
            (fun z => ((J + j + 1 : ℕ) : ℝ) * bb26Profile a z)
            (𝓝[D] (0 : PParabolic.Space n × ℝ)) (𝓝 0) := by
          have hprofLim : Tendsto (bb26Profile a)
              (𝓝[D] (0 : PParabolic.Space n × ℝ)) (𝓝 0) := by
            simpa only [hzero] using hprofileCont.continuousAt.tendsto.mono_left
              (nhdsWithin_le_nhds : 𝓝[D] (0 : PParabolic.Space n × ℝ) ≤ 𝓝 0)
          simpa using tendsto_const_nhds.mul hprofLim
        have hereal : Tendsto (fun z => ((((J + j + 1 : ℕ) : ℝ) *
            bb26Profile a z : ℝ) : EReal))
            (𝓝[D] (0 : PParabolic.Space n × ℝ)) (𝓝 0) :=
          (continuous_coe_real_ereal.tendsto 0).comp hreal
        simpa only [w] using hereal
    · intro k hk
      let K := closure D
      let dist0 : PParabolic.Space n × ℝ → ℝ := fun z =>
        Real.sqrt (PParabolic.spatialLength z.1 ^ 2 + z.2 ^ 2)
      have hrad : Continuous (fun z : PParabolic.Space n × ℝ =>
          PParabolic.spatialLength z.1) :=
        PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
      let E := K ∩ {z | 1 / (k : ℝ) ≤ dist0 z}
      have hdist0 : Continuous dist0 := by
        change Continuous (fun z : PParabolic.Space n × ℝ =>
          Real.sqrt (PParabolic.spatialLength z.1 ^ 2 + z.2 ^ 2))
        fun_prop
      have hEcompact : IsCompact E :=
        hKcompact.inter_right (isClosed_le continuous_const hdist0)
      obtain ⟨δ, hδ, hδE⟩ := hEcompact.exists_forall_le'
        (hprofileCont.continuousOn.mono inter_subset_left) (a := 0) (by
          intro z hz
          have hne : z ≠ 0 := by
            intro he
            have hdist : 1 / (k : ℝ) ≤ 0 := by
              have hh := hz.2
              simpa [dist0, he, PParabolic.Analysis.spatialLength_eq_norm] using hh
            have hpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
            exact (not_le_of_gt hpos) hdist
          exact hprofilePos z hz.1 hne)
      obtain ⟨j, hj⟩ := exists_nat_gt ((k : ℝ) / (δ / 2))
      have hlarge : (k : ℝ) < (j : ℝ) * (δ / 2) :=
        (div_lt_iff₀ (by linarith : (0 : ℝ) < δ / 2)).mp hj
      refine ⟨j, ?_⟩
      intro z hzfront hdistz
      have hzK : z ∈ K := by
        change z ∈ closure D
        exact frontier_subset_closure hzfront
      have hdistz' : 1 / (k : ℝ) ≤ dist0 z := by simpa [dist0] using hdistz
      have hzE : z ∈ E := ⟨hzK, hdistz'⟩
      have hδz := hδE z hzE
      have hev : ∀ᶠ y in 𝓝[K] z, δ / 2 < bb26Profile a y :=
        (hprofileCont.continuousOn z hzK).eventually
          (Ioi_mem_nhds (by linarith [hδz]))
      have hevD : ∀ᶠ y in 𝓝[D] z, δ / 2 < bb26Profile a y :=
        hev.filter_mono (nhdsWithin_mono _ subset_closure)
      have hbound : ∀ᶠ y in 𝓝[D] z,
          (k : EReal) ≤ ((((J + j + 1 : ℕ) : ℝ) * bb26Profile a y : ℝ) : EReal) := by
        filter_upwards [hevD] with y hy
        apply EReal.coe_le_coe_iff.mpr
        have hjle : (j : ℝ) ≤ ((J + j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ J + j + 1)
        have hstep : (j : ℝ) * (δ / 2) ≤
            ((J + j + 1 : ℕ) : ℝ) * (δ / 2) :=
          mul_le_mul_of_nonneg_right hjle (by positivity)
        have hstep2 : ((J + j + 1 : ℕ) : ℝ) * (δ / 2) ≤
            ((J + j + 1 : ℕ) : ℝ) * bb26Profile a y :=
          mul_le_mul_of_nonneg_left hy.le (by positivity)
        exact le_of_lt (hlarge.trans_le (hstep.trans hstep2))
      exact le_liminf_of_le (h := hbound)
  exact PParabolic.Boundary.Regular.SodaCan.barrierFamily_implies_regular_all
    hn q D hgeom.2.2.1 hDopen hDbdd 0 hgeom.2.2.2.2 w hfamily

private theorem bb26_origin_regular_above_unit {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) {l : ℝ} (hp2 : q.val < 2) (hl : q.val < l) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn q
      (PParabolic.Examples.cuspDomain (n := n) l 1)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l 1 (lt_trans q.pos hl) (by norm_num)).2.2.2.2⟩ := by
  let U₁ := PParabolic.Examples.cuspDomain (n := n) l 1
  let Uhalf := PParabolic.Examples.cuspDomain (n := n) l (1 / 2 : ℝ)
  have hfront₁ : (0 : PParabolic.Space n × ℝ) ∈ frontier U₁ := by
    simpa [U₁] using (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l 1 (lt_trans q.pos hl) (by norm_num)).2.2.2.2
  have hfrontHalf : (0 : PParabolic.Space n × ℝ) ∈ frontier Uhalf := by
    simpa [Uhalf] using (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l (1 / 2 : ℝ) (lt_trans q.pos hl) (by norm_num)).2.2.2.2
  have hpre : PParabolic.Equation.Analysis.bb26TimeDilation (2 : ℝ) ⁻¹' U₁ = Uhalf := by
    have hpre' := PParabolic.Examples.SodaCan.cuspDomain_timeDilation_preimage
      (n := n) (l := l) (θ := (1 / 2 : ℝ)) (by norm_num)
    simpa [U₁, Uhalf] using hpre'
  have hb : (0 : ℝ) < 2 := by norm_num
  let ξhalf : frontier (PParabolic.Equation.Analysis.bb26TimeDilation 2 ⁻¹' U₁) :=
    ⟨0, by rw [hpre]; exact hfrontHalf⟩
  have htransport := PParabolic.Examples.SodaCan.isPerronRegular_spaceTimeDilation_iff
    hn q (ne_of_lt hp2) hb U₁ ξhalf
  have himage : PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph
      2 hb U₁ ξhalf = ⟨0, hfront₁⟩ := by
    apply Subtype.ext
    simp [ξhalf, PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph,
      PParabolic.Equation.Analysis.frontierHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilationHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilation]
  have hhalf := bb26_regular_half hn q hp2 hl
  have hhalfPre := (strict_perronRegular_congr hn q hpre ξhalf
    ⟨0, hfrontHalf⟩ rfl).mpr hhalf
  have hunitAtMap := htransport.mp hhalfPre
  exact (strict_perronRegular_congr hn q (rfl : U₁ = U₁)
    (PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph
      2 hb U₁ ξhalf) ⟨0, hfront₁⟩ (congrArg Subtype.val himage)).mp hunitAtMap

/-- The cited BB26 singular-above regularity statement, proved by its cusp
profile and transported to each positive height through the SC0 interface.
The profile adapts `KnownSingularAbove.lean` from Soda-can commit
`e0a0e55b3934b70929110985784dc407477af8d3`. -/
theorem origin_regular_singular_above {n : ℕ} (hn : 2 ≤ n)
    (q : PParabolic.Exponent) {l θ : ℝ} (hp2 : q.val < 2)
    (hl : q.val < l) (hθ : 0 < θ) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn q
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ (lt_trans q.pos hl) hθ).2.2.2.2⟩ := by
  let U₁ := PParabolic.Examples.cuspDomain (n := n) l 1
  let Uθ := PParabolic.Examples.cuspDomain (n := n) l θ
  have hpre : PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹' U₁ = Uθ :=
    PParabolic.Examples.SodaCan.cuspDomain_timeDilation_preimage hθ
  have hfront₁ : (0 : PParabolic.Space n × ℝ) ∈ frontier U₁ := by
    simpa [U₁] using (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l 1 (lt_trans q.pos hl) (by norm_num)).2.2.2.2
  have hfrontθ : (0 : PParabolic.Space n × ℝ) ∈ frontier Uθ := by
    simpa [Uθ] using (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l θ (lt_trans q.pos hl) hθ).2.2.2.2
  have hb : 0 < (1 / θ : ℝ) := one_div_pos.mpr hθ
  let ξθ : frontier (PParabolic.Equation.Analysis.bb26TimeDilation (1 / θ) ⁻¹' U₁) :=
    ⟨0, by rw [hpre]; exact hfrontθ⟩
  have htransport := PParabolic.Examples.SodaCan.isPerronRegular_spaceTimeDilation_iff
    hn q (ne_of_lt hp2) hb U₁ ξθ
  have himage : PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph
      (1 / θ) hb U₁ ξθ = ⟨0, hfront₁⟩ := by
    apply Subtype.ext
    simp [ξθ, PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph,
      PParabolic.Equation.Analysis.frontierHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilationHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilation]
  have hunit := bb26_origin_regular_above_unit hn q hp2 hl
  have hunitAtMap := (strict_perronRegular_congr hn q (rfl : U₁ = U₁)
    ⟨0, hfront₁⟩
    (PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph
      (1 / θ) hb U₁ ξθ)
    (congrArg Subtype.val himage).symm).mp hunit
  have hpreRegular := htransport.mpr hunitAtMap
  exact (strict_perronRegular_congr hn q hpre ξθ ⟨0, hfrontθ⟩ rfl).mp hpreRegular

end PParabolic.Examples.SodaCan.StrictSingularEndpoint

end
