/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.API.Cusp
public import PParabolic.Examples.SodaCan.Geometry
public import PParabolic.Boundary.Regular.SodaCanBarrierFamily
public import PParabolic.Equation.Operator.PositiveRadiusRadialResidual
public import PParabolic.Supersolutions.Comparison.ContinuousWeakBoxComparison
public import PParabolic.Examples.SodaCan.DegenerateEndpoint
public import PParabolic.Examples.SodaCan.RegularityHeight
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! The logarithmic family for the critical case `p = n`, `l < p`, follows
arXiv:2610.06497v1, main.tex:897–1219. The previously exposed `p < n`
classification application was removed: v1's irregularity proof in this range
is owned by SC4 and cannot serve this graph node. -/

@[expose] public section

noncomputable section

namespace PParabolic.Examples.SodaCan

namespace CriticalDimension

/-! The logarithmic profile and estimates are ported from the donor files
`formal/SodaCan/CriticalDimension/{Calculus,Estimates,Residual,Family}.lean`
and `formal/SodaCan/CriticalDimension.lean` at Soda-can commit
`e0a0e55b3934b70929110985784dc407477af8d3`. From `Calculus.lean` the copied
declarations are `F`, `G`, `B`, `E`, `y₀`, `mu`, `rho`, `L`, `Y`, `W`,
`profile`, `polynomial_bounds`, `parameter_bounds`, `coordinates`,
`W_smooth`, `power_derivative_div`, `W_derivative`, `W_second`, `W_time`,
and `profile_smooth`. From `Estimates.lean` they are `B_neg`, `B_bound`,
`E_bound`, `E_negative_region`, `square_exp_bound`, `exponential_bound`,
`time_radius_identity`, `profile_gradient_ne`, and `profile_laplacian`. From
`Residual.lean` they are `K`, `scalar_ratio`, `small_y_ratio`,
`amplitude_bound`, `profile_time_pos`, and `profile_residual`. From
`Family.lean` they are `radius` (renamed `familyRadius`), `level` (renamed
`familyLevel`), `familyMember`, `level_eq`, `radius_iff`, `localDomain`,
`profile_bounds`, `cap_le_profile`, `familyMember_eq_min`,
`familyMember_continuous`, `familyMember_positive`, `profile_origin_limit`,
`familyMember_origin_limit`, and `familyMember_superparabolic`. The formulas
and branch ranges are checked against arXiv:2610.06497v1, Theorem 4.2
(main.tex:897–1219). -/

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

noncomputable def F (y : ℝ) : ℝ := 1 - y / 4 - y ^ 2 / 4
noncomputable def G (y : ℝ) : ℝ := 1 / 4 + y / 2
noncomputable def B (μ y : ℝ) : ℝ := -μ * F y - y * G y
noncomputable def E (μ y : ℝ) : ℝ :=
  μ * (μ + 1) * F y + 2 * μ * y * G y - y ^ 2 / 2
noncomputable def y₀ (p l : ℝ) : ℝ := l / (2 * p)
noncomputable def mu (p l : ℝ) : ℝ := (y₀ p l) ^ 2 / 14
noncomputable def rho (r : ℝ) : ℝ := -Real.log r
noncomputable def L (t : ℝ) : ℝ := -Real.log (-t)
noncomputable def Y (l ρ t : ℝ) : ℝ := l * ρ / L t
noncomputable def W (A μ l ρ t : ℝ) : ℝ := A * ρ ^ (-μ) * F (Y l ρ t)
noncomputable def profile {n : ℕ} (A μ l : ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  W A μ l (rho (PParabolic.spatialLength z.1)) z.2

theorem polynomial_bounds {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    1 / 2 ≤ F y ∧ F y ≤ 1 ∧ 1 / 4 ≤ G y ∧ G y ≤ 3 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [F, G] <;>
    nlinarith [sq_nonneg y, mul_nonneg hy (sub_nonneg.mpr hy1)]

theorem parameter_bounds {p l : ℝ} (hp : 2 < p) (hl : 0 < l)
    (hlp : l < p) :
    0 < y₀ p l ∧ y₀ p l < 1 / 2 ∧ 0 < mu p l ∧ mu p l < 1 := by
  have hy : 0 < y₀ p l := div_pos hl (by linarith)
  have hy1 : y₀ p l < 1 / 2 := by
    apply (div_lt_iff₀ (by linarith : 0 < 2 * p)).mpr
    linarith
  refine ⟨hy, hy1, div_pos (sq_pos_of_pos hy) (by norm_num), ?_⟩
  dsimp [mu]
  nlinarith [sq_nonneg (y₀ p l - 1 / 2)]

private theorem radius_pos_on_domain {n : ℕ} {l : ℝ} (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    0 < PParabolic.spatialLength z.1 := by
  rcases hz with ⟨htpos, htime_lt, _⟩
  by_contra h
  have hrzero : PParabolic.spatialLength z.1 = 0 :=
    le_antisymm (le_of_not_gt h) (Real.sqrt_nonneg _)
  rw [hrzero, Real.zero_rpow (ne_of_gt hl)] at htime_lt
  linarith

private theorem coordinates {n : ℕ} {l : ℝ} (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    0 < rho (PParabolic.spatialLength z.1) ∧ 0 < L z.2 ∧
      0 < Y l (rho (PParabolic.spatialLength z.1)) z.2 ∧
      Y l (rho (PParabolic.spatialLength z.1)) z.2 < 1 := by
  rcases hz with ⟨htpos, htime_lt, hrpow_lt⟩
  have hr := radius_pos_on_domain hl ⟨htpos, htime_lt, hrpow_lt⟩
  have hr1 : PParabolic.spatialLength z.1 < 1 := by
    by_contra h
    have hone : 1 ≤ PParabolic.spatialLength z.1 := le_of_not_gt h
    have hpow : 1 ≤ PParabolic.spatialLength z.1 ^ l := Real.one_le_rpow hone hl.le
    linarith
  have hρ : 0 < rho (PParabolic.spatialLength z.1) :=
    neg_pos.mpr (Real.log_neg hr hr1)
  have ht1 : -z.2 < 1 := by
    have : PParabolic.spatialLength z.1 ^ l < 1 := by simpa using hrpow_lt
    linarith
  have hL : 0 < L z.2 := neg_pos.mpr (Real.log_neg htpos ht1)
  have hlog := Real.log_lt_log htpos htime_lt
  rw [one_mul] at hlog
  rw [Real.log_rpow hr] at hlog
  refine ⟨hρ, hL, div_pos (mul_pos hl hρ) hL, (div_lt_one hL).mpr ?_⟩
  dsimp [rho, L]
  linarith

private theorem W_smooth (A μ l t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ 2 (fun q => W A μ l q t) ρ := by
  unfold W Y F
  fun_prop (disch := positivity)

private theorem power_derivative_div (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun q : ℝ => q ^ a) (a * ρ ^ a / ρ) ρ := by
  convert! Real.hasDerivAt_rpow_const (p := a) (Or.inl hρ.ne') using 1
  rw [Real.rpow_sub hρ, Real.rpow_one]
  ring

private theorem W_derivative (A μ l t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun q => W A μ l q t)
      (A * ρ ^ (-μ) / ρ * B μ (Y l ρ t)) ρ := by
  have hy : HasDerivAt (fun q => Y l q t) (l / L t) ρ := by
    simpa only [Y, mul_one, id_eq] using ((hasDerivAt_id ρ).const_mul l).div_const (L t)
  have hf : HasDerivAt (fun q => F (Y l q t))
      (-G (Y l ρ t) * (l / L t)) ρ := by
    convert! ((hy.div_const 4).const_sub 1).sub ((hy.pow 2).div_const 4) using 1
    dsimp [G]
    ring
  convert! ((power_derivative_div (-μ) hρ).const_mul A).mul hf using 1
  dsimp [B, Y]
  field_simp
  ring

private theorem W_second_hasDeriv (A μ l t : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hL : L t ≠ 0) :
    HasDerivAt (deriv (fun q => W A μ l q t))
      (A * ρ ^ (-μ) / ρ ^ 2 * E μ (Y l ρ t)) ρ := by
  have hy : HasDerivAt (fun q => Y l q t) (l / L t) ρ := by
    simpa only [Y, mul_one, id_eq] using ((hasDerivAt_id ρ).const_mul l).div_const (L t)
  have hf : HasDerivAt (fun q => F (Y l q t))
      (-G (Y l ρ t) * (l / L t)) ρ := by
    convert! ((hy.div_const 4).const_sub 1).sub ((hy.pow 2).div_const 4) using 1
    dsimp [G]
    ring
  have hg : HasDerivAt (fun q => G (Y l q t)) ((l / L t) / 2) ρ :=
    (hy.div_const 2).const_add (1 / 4)
  have hb := (hf.const_mul (-μ)).sub (hy.mul hg)
  have hd := (((power_derivative_div (-μ) hρ).const_mul A).div
    (hasDerivAt_id ρ) hρ.ne').mul hb
  have he : deriv (fun q => W A μ l q t) =ᶠ[𝓝 ρ]
      (fun q => A * q ^ (-μ) / q * B μ (Y l q t)) := by
    filter_upwards [eventually_gt_nhds hρ] with q hq
    exact (W_derivative A μ l t hq).deriv
  change HasDerivAt (fun q => A * q ^ (-μ) / q * B μ (Y l q t)) _ ρ at hd
  have hbase := hd.congr_of_eventuallyEq he
  have hvalue : deriv (deriv (fun q => W A μ l q t)) ρ =
      A * ρ ^ (-μ) / ρ ^ 2 * E μ (Y l ρ t) := by
    rw [he.deriv_eq, hd.deriv]
    dsimp [E, B, Y, F, G]
    field_simp [hL]
    ring
  exact hbase.congr_deriv (hbase.deriv.symm.trans hvalue)

private theorem W_second (A μ l t : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hL : L t ≠ 0) :
    deriv (deriv (fun q => W A μ l q t)) ρ =
      A * ρ ^ (-μ) / ρ ^ 2 * E μ (Y l ρ t) :=
  (W_second_hasDeriv A μ l t hρ hL).deriv

private theorem W_time (A μ : ℝ) {l ρ t : ℝ} (_hl : l ≠ 0)
    (_hρ : ρ ≠ 0) (ht : 0 < -t) (hL : L t ≠ 0) :
    HasDerivAt (fun s => W A μ l ρ s)
      (A * ρ ^ (-μ) / ρ * G (Y l ρ t) * (Y l ρ t) ^ 2 / (l * (-t))) t := by
  have hlog : HasDerivAt L (1 / (-t)) t := by
    convert! (((hasDerivAt_neg t).log ht.ne').neg) using 1
    ring
  have hy := (hasDerivAt_const t (l * ρ)).div hlog hL
  have hf := ((hy.div_const 4).const_sub 1).sub ((hy.pow 2).div_const 4)
  convert! hf.const_mul (A * ρ ^ (-μ)) using 1
  dsimp [G, Y]
  field_simp
  ring

private theorem profile_smooth {n : ℕ} (A μ : ℝ) {l : ℝ} (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (profile (n := n) A μ l) z := by
  have hc := coordinates hl hz
  have hr := radius_pos_on_domain hl hz
  have hvecne : PParabolic.HilbertVec.ofVec z.1 ≠ 0 := by
    intro h
    have hn := congrArg (fun x : PParabolic.HilbertVec n => ‖x‖) h
    rw [norm_zero, ← PParabolic.Analysis.spatialLength_eq_norm] at hn
    exact hr.ne' hn
  have hρ : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : PParabolic.Space n × ℝ => rho (PParabolic.spatialLength w.1)) z := by
    have hv : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec w.1) z :=
      ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
    have hlen : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : PParabolic.Space n × ℝ => PParabolic.spatialLength w.1) z :=
      by simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hv.norm ℝ hvecne
    exact hlen.log hr.ne' |>.neg
  have hL : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : PParabolic.Space n × ℝ => L w.2) z :=
    (contDiffAt_snd.neg.log hz.1.ne').neg
  unfold profile W Y F
  exact (contDiffAt_const.mul (hρ.rpow_const_of_ne hc.1.ne')).mul
    ((contDiffAt_const.sub
      (((contDiffAt_const.mul hρ).div hL hc.2.1.ne').div_const 4)).sub
      ((((contDiffAt_const.mul hρ).div hL hc.2.1.ne').pow 2).div_const 4))

private theorem profile_zero {n : ℕ} {A μ l : ℝ} (hμ : 0 < μ) (_hl : 0 < l) :
    profile (n := n) A μ l 0 = 0 := by
  have hμne : -μ ≠ 0 := by linarith
  simp [profile, W, Y, F, rho, L,
    PParabolic.Analysis.spatialLength_eq_norm,
    PParabolic.HilbertVec.ofVec,
    Real.log_zero, Real.zero_rpow hμne]

noncomputable def radialQ (A μ l ρ t : ℝ) : ℝ :=
  A * ρ ^ (-μ) / ρ * B μ (Y l ρ t)

private theorem log_radius_derivative {r : ℝ} (hr : 0 < r) :
    HasDerivAt rho (-1 / r) r := by
  convert! ((hasDerivAt_id r).log hr.ne').neg using 1
  dsimp [rho]
  ring

private theorem radial_profile_derivative (A μ l t : ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun s => W A μ l (rho s) t)
      (-radialQ A μ l (rho r) t / r) r := by
  have hρ : 0 < rho r := neg_pos.mpr (Real.log_neg hr hr1)
  have h := (W_derivative A μ l t hρ).comp r (log_radius_derivative hr)
  change HasDerivAt ((fun q => W A μ l q t) ∘ rho) _ r
  convert! h using 1
  dsimp [radialQ]
  field_simp [hr.ne']

private theorem radial_profile_smooth (A μ l t : ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    ContDiffAt ℝ 1 (fun s => W A μ l (rho s) t) r := by
  have hρ : 0 < rho r := neg_pos.mpr (Real.log_neg hr hr1)
  have hρsmooth : ContDiffAt ℝ 1 rho r := by
    exact (contDiffAt_id.log hr.ne').neg
  have hW : ContDiffAt ℝ 1 (fun q => W A μ l q t) (rho r) :=
    (W_smooth A μ l t hρ).of_le (by norm_num)
  exact hW.comp r hρsmooth

private theorem radial_profile_second (A μ l t : ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hL : L t ≠ 0) :
    HasDerivAt (deriv (fun s => W A μ l (rho s) t))
      ((A * rho r ^ (-μ) / rho r ^ 2 * E μ (Y l (rho r) t) +
          radialQ A μ l (rho r) t) / r ^ 2) r := by
  let ρ := rho r
  let q := radialQ A μ l ρ t
  let w₂ := A * ρ ^ (-μ) / ρ ^ 2 * E μ (Y l ρ t)
  have hρpos : 0 < ρ := neg_pos.mpr (Real.log_neg hr hr1)
  have hρd := log_radius_derivative hr
  have hQevent : deriv (fun s => W A μ l s t) =ᶠ[𝓝 ρ]
      (fun s => radialQ A μ l s t) := by
    filter_upwards [eventually_gt_nhds hρpos] with s hs
    exact (W_derivative A μ l t hs).deriv
  have hQ : HasDerivAt (fun s => radialQ A μ l s t) w₂ ρ := by
    have hbase := W_second_hasDeriv A μ l t hρpos hL
    simpa [w₂, radialQ] using hbase.congr_of_eventuallyEq hQevent.symm
  have hcomp := hQ.comp r hρd
  have hquot := hcomp.div (hasDerivAt_id r) hr.ne'
  have hneg := hquot.const_mul (-1)
  have hevent : deriv (fun s => W A μ l (rho s) t) =ᶠ[𝓝 r]
      (fun s => (-1 : ℝ) *
        (((fun q => radialQ A μ l q t) ∘ rho) s / s)) := by
    filter_upwards [eventually_gt_nhds hr, Iio_mem_nhds hr1] with s hs hs1
    rw [(radial_profile_derivative A μ l t hs hs1).deriv]
    dsimp
    ring
  have hderiv := hneg.congr_of_eventuallyEq hevent
  have htarget : deriv (deriv (fun s => W A μ l (rho s) t)) r =
      (A * rho r ^ (-μ) / rho r ^ 2 * E μ (Y l (rho r) t) +
        radialQ A μ l (rho r) t) / r ^ 2 := by
    rw [hderiv.deriv]
    dsimp [q, w₂, ρ]
    field_simp [hr.ne']
    ring
  exact hderiv.congr_deriv (hderiv.deriv.symm.trans htarget)

private theorem profile_time_pos {n : ℕ} {A μ l : ℝ} (hA : 0 < A)
    (hl : 0 < l) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    0 < PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (profile (n := n) A μ l) z := by
  obtain ⟨hρ, hL, hy, hy1⟩ := coordinates hl hz
  have hprof := profile_smooth A μ hl hz
  have hdiff := hprof.differentiableAt (by simp)
  have hsection := hdiff.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
  rw [← hsection.deriv]
  change deriv (fun s => W A μ l (rho (PParabolic.spatialLength z.1)) s) z.2 > 0
  rw [(W_time A μ hl.ne' hρ.ne' hz.1 hL.ne').deriv]
  have hG := (polynomial_bounds hy.le hy1.le).2.2.1
  have hGpos : 0 < G (Y l (rho (PParabolic.spatialLength z.1)) z.2) := by linarith
  apply div_pos
  · apply mul_pos
    · apply mul_pos
      · exact div_pos (mul_pos hA (Real.rpow_pos_of_pos hρ _)) hρ
      · exact hGpos
    · exact sq_pos_of_pos hy
  · exact mul_pos hl hz.1

private theorem radius_lt_one {n : ℕ} {l : ℝ} (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    PParabolic.spatialLength z.1 < 1 := by
  rcases hz with ⟨_, _, hrpow⟩
  by_contra h
  have hr : 1 ≤ PParabolic.spatialLength z.1 := le_of_not_gt h
  have hpow : 1 ≤ PParabolic.spatialLength z.1 ^ l := Real.one_le_rpow hr hl.le
  linarith

theorem B_neg {μ y : ℝ} (hμ : 0 < μ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    B μ y < 0 := by
  obtain ⟨hF, _, hG, _⟩ := polynomial_bounds hy hy1
  have hfirst : 0 < μ * F y := mul_pos hμ (by linarith)
  have hsecond : 0 ≤ y * G y := mul_nonneg hy (by linarith)
  dsimp [B]
  linarith

theorem B_bound {μ y : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) : |B μ y| ≤ 2 := by
  obtain ⟨_, hF, _, hG⟩ := polynomial_bounds hy hy1
  rw [abs_of_neg (B_neg hμ hy hy1)]
  have hfirst := mul_le_mul_of_nonneg_left hF hμ.le
  have hsecond := mul_le_mul_of_nonneg_left hG hy
  dsimp [B]
  nlinarith

theorem E_bound {μ y : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) : E μ y ≤ 7 / 2 * μ := by
  obtain ⟨_, hF, _, hG⟩ := polynomial_bounds hy hy1
  have hfirst := mul_le_mul_of_nonneg_left hF
    (mul_nonneg hμ.le (by linarith : 0 ≤ μ + 1))
  have hsecond := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 2 * μ * y)
  have hμsq : μ * (μ + 1) ≤ 2 * μ := by nlinarith
  have hμy : μ * y ≤ μ := by nlinarith
  dsimp [E]
  nlinarith [sq_nonneg y]

theorem E_negative_region {p l y : ℝ} (hp : 2 < p) (hl : 0 < l)
    (hlp : l < p) (hy : y₀ p l ≤ y) (hy1 : y ≤ 1) :
    E (mu p l) y ≤ -(y₀ p l) ^ 2 / 4 := by
  obtain ⟨hy₀, _, hμ, hμ1⟩ := parameter_bounds hp hl hlp
  have hypos : 0 < y := hy₀.trans_le hy
  obtain ⟨_, hF, _, hG⟩ := polynomial_bounds hypos.le hy1
  have hfirst := mul_le_mul_of_nonneg_left hF
    (mul_nonneg hμ.le (by linarith : 0 ≤ mu p l + 1))
  have hsecond := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 2 * mu p l * y)
  have hμsq : mu p l * (mu p l + 1) ≤ 2 * mu p l := by nlinarith
  have hμy : mu p l * y ≤ mu p l := by nlinarith
  have hsq : (y₀ p l) ^ 2 ≤ y ^ 2 := by nlinarith [sq_nonneg (y - y₀ p l)]
  have hdef : 14 * mu p l = (y₀ p l) ^ 2 := by dsimp [mu]; ring
  dsimp [E]
  nlinarith

noncomputable def K (p l : ℝ) : ℝ :=
  896 * (p - 1) * (2 : ℝ) ^ (p - 2) / l

theorem square_exp_bound {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 * Real.exp (-s / 2) ≤ 16 := by
  have hexp := Real.add_one_le_exp (s / 4)
  have hsq : (s / 4) ^ 2 ≤ (Real.exp (s / 4)) ^ 2 := by
    apply (sq_le_sq₀ (by positivity) (Real.exp_pos _).le).mpr
    linarith
  have he : (Real.exp (s / 4)) ^ 2 = Real.exp (s / 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hsq
  have hm := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-s / 2)).le
  have hc : Real.exp (s / 2) * Real.exp (-s / 2) = 1 := by
    rw [← Real.exp_add, show s / 2 + -s / 2 = 0 by ring, Real.exp_zero]
  rw [hc] at hm
  nlinarith

theorem exponential_bound {p l ρ y : ℝ} (hp : 0 < p) (hl : 0 < l)
    (hρ : 0 < ρ) (hy : 0 < y) (hy₀ : y < y₀ p l) :
    Real.exp (-ρ * (l / y - p)) / y ^ 2 ≤
      64 / (l ^ 2 * ρ ^ 2) * Real.exp (-p * ρ / 2) := by
  have hyl : 2 * p * y < l := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * p)).mp hy₀
    nlinarith
  let s := l * ρ / (2 * y)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hmain : -ρ * (l / y - p) ≤ -s := by
    dsimp [s]
    rw [← neg_div]
    apply (le_div_iff₀ (by positivity : 0 < 2 * y)).mpr
    field_simp
    nlinarith [mul_pos hρ (sub_pos.mpr hyl)]
  have hhalf : -s / 2 ≤ -p * ρ / 2 := by
    dsimp [s]
    have hh : p * ρ ≤ l * ρ / (2 * y) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [mul_pos hρ (sub_pos.mpr hyl)]
    linarith
  have hsbound := square_exp_bound hs
  have hfac : Real.exp (-s) = Real.exp (-s / 2) * Real.exp (-s / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have halg : Real.exp (-s) / y ^ 2 =
      4 / (l ^ 2 * ρ ^ 2) * (s ^ 2 * Real.exp (-s / 2)) * Real.exp (-s / 2) := by
    rw [hfac]
    dsimp [s]
    field_simp
    ring
  calc
    _ ≤ Real.exp (-s) / y ^ 2 :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hmain) (sq_nonneg y)
    _ = _ := halg
    _ ≤ 4 / (l ^ 2 * ρ ^ 2) * 16 * Real.exp (-p * ρ / 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hsbound (by positivity)
      · exact Real.exp_le_exp.mpr hhalf
      · positivity
      · positivity
    _ = _ := by ring

theorem time_radius_identity {l r t p : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hr1 : r < 1) (ht : 0 < -t) (hL : L t ≠ 0) :
    (-t) * r ^ (-p) = Real.exp (-rho r * (l / Y l (rho r) t - p)) := by
  have hρ : rho r ≠ 0 := (neg_pos.mpr (Real.log_neg hr hr1)).ne'
  have he : l / Y l (rho r) t = L t / rho r := by dsimp [Y]; field_simp
  rw [he, Real.rpow_def_of_pos hr, ← Real.exp_log ht, ← Real.exp_add]
  congr 1
  have hlog : Real.log r ≠ 0 := neg_ne_zero.mp hρ
  dsimp [rho, L]
  field_simp [hlog]
  ring

theorem scalar_ratio_mu {p l A μ ρ s r y Q b e g : ℝ}
    (hp : 2 < p) (hl : 0 < l) (hA : 0 < A) (hρ : 0 < ρ)
    (hμ : 0 < μ) (hs : 0 < s) (hr : 0 < r) (hy : 0 < y) (hQ : 0 < Q)
    (hQA : Q ≤ A / ρ) (hb : |b| ≤ 2) (he : e ≤ 7 / 2 * μ)
    (hg : 1 / 4 ≤ g) :
    ((p - 1) * r ^ (-p) * |Q * b| ^ (p - 2) * (Q / ρ * e)) /
      (Q * g * y ^ 2 / (l * s)) ≤
        14 * l * (p - 1) * (2 : ℝ) ^ (p - 2) * (A / ρ) ^ (p - 2) / ρ * μ *
          (s * r ^ (-p) / y ^ 2) := by
  have hp1 : 0 < p - 1 := by linarith
  have hg0 : 0 < g := by linarith
  have hden : 0 < Q * g * y ^ 2 / (l * s) := by positivity
  by_cases he0 : e ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) he0)) hden.le).trans (by positivity)
  have hepos : 0 < e := lt_of_not_ge he0
  have hpow : |Q * b| ^ (p - 2) ≤ (2 : ℝ) ^ (p - 2) * (A / ρ) ^ (p - 2) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ A / ρ)]
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
    rw [abs_mul, abs_of_pos hQ]
    nlinarith [mul_le_mul_of_nonneg_left hb hQ.le]
  have hnum : (p - 1) * r ^ (-p) * |Q * b| ^ (p - 2) * (Q / ρ * e) ≤
      (p - 1) * r ^ (-p) * ((2 : ℝ) ^ (p - 2) * (A / ρ) ^ (p - 2)) *
        (Q / ρ * (7 / 2 * μ)) := by
    gcongr
  apply (div_le_iff₀ hden).mpr
  apply hnum.trans
  have hG := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ 14 * l * (p - 1) * (2 : ℝ) ^ (p - 2) * (A / ρ) ^ (p - 2) / ρ *
      μ * (s * r ^ (-p) / y ^ 2) * (Q * y ^ 2 / (l * s)) by positivity)
  convert! hG using 1 <;> field_simp
  ring

theorem scalar_ratio {p l A ρ s r y Q b e g : ℝ}
    (hp : 2 < p) (hl : 0 < l) (hA : 0 < A) (hρ : 0 < ρ)
    (hs : 0 < s) (hr : 0 < r) (hy : 0 < y) (hQ : 0 < Q)
    (hQA : Q ≤ A / ρ) (hb : |b| ≤ 2) (he : e ≤ 7 / 2)
    (hg : 1 / 4 ≤ g) :
    ((p - 1) * r ^ (-p) * |Q * b| ^ (p - 2) * (Q / ρ * e)) /
      (Q * g * y ^ 2 / (l * s)) ≤
        14 * l * (p - 1) * (2 : ℝ) ^ (p - 2) * (A / ρ) ^ (p - 2) / ρ *
          (s * r ^ (-p) / y ^ 2) := by
  have he' : e ≤ 7 / 2 * (1 : ℝ) := by simpa using he
  have h := scalar_ratio_mu hp hl hA hρ (by norm_num : 0 < (1 : ℝ))
    hs hr hy hQ hQA hb he' hg
  simpa using h

theorem small_y_ratio_exponential {p l A μ ρ r t : ℝ}
    (hp : 2 < p) (hl : 0 < l) (hA : 0 < A) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hρj : 1 ≤ ρ) (hr : 0 < r) (hr1 : r < 1) (hρr : ρ = rho r)
    (ht : 0 < -t) (hL : L t ≠ 0)
    (hy : 0 < Y l ρ t) (hy1 : Y l ρ t ≤ 1) (hy₀ : Y l ρ t < y₀ p l) :
    ((p - 1) * r ^ (-p) * |A * ρ ^ (-μ) / ρ * B μ (Y l ρ t)| ^ (p - 2) *
      (A * ρ ^ (-μ) / ρ ^ 2 * E μ (Y l ρ t))) /
      (A * ρ ^ (-μ) / ρ * G (Y l ρ t) * (Y l ρ t) ^ 2 / (l * (-t))) ≤
      K p l * A ^ (p - 2) * μ * ρ ^ (-p - 1) * Real.exp (-p * ρ / 2) := by
  have hρ0 : 0 < ρ := by linarith
  have hpow : ρ ^ (-μ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρj (by linarith)
  have hQA : A * ρ ^ (-μ) / ρ ≤ A / ρ :=
    div_le_div_of_nonneg_right (by nlinarith) hρ0.le
  have he := E_bound hμ hμ1 hy.le hy1
  have hbase := scalar_ratio_mu hp hl hA hρ0 hμ ht hr hy (by positivity) hQA
    (B_bound hμ hμ1 hy.le hy1) he (polynomial_bounds hy.le hy1).2.2.1
  have halg : A * ρ ^ (-μ) / ρ ^ 2 = (A * ρ ^ (-μ) / ρ) / ρ := by ring
  rw [halg]
  apply hbase.trans
  have hexp := exponential_bound (by linarith : 0 < p) hl hρ0 hy hy₀
  have htime : (-t) * r ^ (-p) / (Y l ρ t) ^ 2 ≤
      64 / (l ^ 2 * ρ ^ 2) * Real.exp (-p * ρ / 2) := by
    have hid := time_radius_identity (p := p) hl hr hr1 ht hL
    rw [← hρr] at hid
    rw [hid]
    exact hexp
  have hmul := mul_le_mul_of_nonneg_left htime
    (show 0 ≤ 14 * l * (p - 1) * (2 : ℝ) ^ (p - 2) *
      (A / ρ) ^ (p - 2) / ρ * μ by
        have hpp : 0 < p - 2 := by linarith
        have hAr : 0 < A / ρ := div_pos hA hρ0
        have hArpow : 0 < (A / ρ) ^ (p - 2) := Real.rpow_pos_of_pos hAr _
        have h2pow : 0 < (2 : ℝ) ^ (p - 2) := Real.rpow_pos_of_pos (by norm_num) _
        have h14l : 0 < 14 * l := mul_pos (by norm_num) hl
        have hp1 : 0 < p - 1 := by linarith
        have hcoef : 0 < 14 * l * (p - 1) * (2 : ℝ) ^ (p - 2) *
            (A / ρ) ^ (p - 2) := mul_pos (mul_pos (mul_pos h14l hp1) h2pow) hArpow
        exact mul_nonneg (div_nonneg hcoef.le hρ0.le) hμ.le)
  apply hmul.trans_eq
  rw [Real.div_rpow hA.le hρ0.le]
  have hpoweq : ρ ^ (p - 2) * ρ ^ (3 : ℕ) = ρ ^ (p + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hρ0]
    congr 1
    ring
  have hneg : ρ ^ (-p - 1) = (ρ ^ (p + 1))⁻¹ := by
    rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg hρ0.le]
  rw [hneg, ← hpoweq]
  dsimp [K]
  field_simp
  ring

theorem small_y_ratio {p l A μ ρ r t : ℝ}
    (hp : 2 < p) (hl : 0 < l) (hA : 0 < A) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hρj : 1 ≤ ρ) (hr : 0 < r) (hr1 : r < 1) (hρr : ρ = rho r)
    (ht : 0 < -t) (hL : L t ≠ 0)
    (hy : 0 < Y l ρ t) (hy1 : Y l ρ t ≤ 1) (hy₀ : Y l ρ t < y₀ p l) :
    ((p - 1) * r ^ (-p) * |A * ρ ^ (-μ) / ρ * B μ (Y l ρ t)| ^ (p - 2) *
      (A * ρ ^ (-μ) / ρ ^ 2 * E μ (Y l ρ t))) /
      (A * ρ ^ (-μ) / ρ * G (Y l ρ t) * (Y l ρ t) ^ 2 / (l * (-t))) ≤
      K p l * A ^ (p - 2) * ρ ^ (-p - 1) := by
  have h := small_y_ratio_exponential hp hl hA hμ hμ1 hρj hr hr1 hρr ht hL hy hy1 hy₀
  have hρ0 : 0 < ρ := by linarith
  have hcoef : 0 ≤ K p l * A ^ (p - 2) * ρ ^ (-p - 1) := by
    have hK0 : 0 < K p l := by
      dsimp [K]
      exact div_pos
        (mul_pos (mul_pos (by norm_num : 0 < (896 : ℝ)) (by linarith))
          (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _)) hl
    exact mul_nonneg (mul_nonneg hK0.le (Real.rpow_nonneg hA.le _))
      (Real.rpow_nonneg hρ0.le _)
  have hexp1 : Real.exp (-p * ρ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hμexp : μ * Real.exp (-p * ρ / 2) ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hμ1 hexp1 (Real.exp_nonneg _) (by norm_num)
      _ = 1 := by ring
  calc
    _ ≤ K p l * A ^ (p - 2) * μ * ρ ^ (-p - 1) * Real.exp (-p * ρ / 2) := h
    _ = (K p l * A ^ (p - 2) * ρ ^ (-p - 1)) *
        (μ * Real.exp (-p * ρ / 2)) := by ring
    _ ≤ K p l * A ^ (p - 2) * ρ ^ (-p - 1) :=
      mul_le_of_le_one_right hcoef hμexp

theorem amplitude_bound {p l j ρ : ℝ} (hp : 2 < p) (hl : 0 < l)
    (hj : 1 ≤ j) (hρ : j ≤ ρ) (hK : K p l ≤ j ^ (3 : ℕ)) :
    K p l * j ^ (p - 2) * ρ ^ (-p - 1) ≤ 1 := by
  have hj0 : 0 < j := by linarith
  have hρ0 : 0 < ρ := hj0.trans_le hρ
  have hp1 : 0 < p - 1 := by linarith
  have hpows : ρ ^ (-p - 1) ≤ j ^ (-p - 1) :=
    Real.rpow_le_rpow_of_nonpos hj0 hρ (by linarith)
  calc
    _ ≤ K p l * j ^ (p - 2) * j ^ (-p - 1) := by
      apply mul_le_mul_of_nonneg_left hpows
      apply mul_nonneg
      · dsimp [K]
        positivity
      · exact Real.rpow_nonneg hj0.le _
    _ = K p l / j ^ (3 : ℕ) := by
      rw [mul_assoc, ← Real.rpow_add hj0, show p - 2 + (-p - 1) = -(3 : ℝ) by ring,
        Real.rpow_neg hj0.le]
      norm_num
      rfl
    _ ≤ 1 := (div_le_one (by positivity)).mpr hK

theorem profile_time_formula {n : ℕ} {A μ l : ℝ} (_hA : 0 < A)
    (hl : 0 < l) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (profile (n := n) A μ l) z =
      A * rho (PParabolic.spatialLength z.1) ^ (-μ) /
        rho (PParabolic.spatialLength z.1) *
        G (Y l (rho (PParabolic.spatialLength z.1)) z.2) *
        (Y l (rho (PParabolic.spatialLength z.1)) z.2) ^ 2 /
        (l * (-z.2)) := by
  have hc := coordinates hl hz
  have hr := radius_pos_on_domain hl hz
  have hprof := profile_smooth A μ hl hz
  have hdiff := hprof.differentiableAt (by simp)
  have hsection := hdiff.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
  rw [← hsection.deriv]
  change deriv (fun s => W A μ l (rho (PParabolic.spatialLength z.1)) s) z.2 = _
  exact (W_time A μ hl.ne' hc.1.ne' hz.1 hc.2.1.ne').deriv

private theorem testSpatialGradient_profile_eq_radial {n : ℕ}
    (A μ l : ℝ) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) (hr1 : PParabolic.spatialLength x < 1)
    (ht : 0 < -t) (hL : L t ≠ 0) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) A μ l) (x,t) =
      PParabolic.Equation.Internal.radialSliceGradient
        (fun r => W A μ l (rho r) t) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (profile (n := n) A μ l) (x,t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ (fun y : PParabolic.Space n => W A μ l (rho (PParabolic.spatialLength y)) t)
      x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y,t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hρpos : 0 < rho (PParabolic.spatialLength x) :=
    neg_pos.mpr (Real.log_neg hr hr1)
  have hrlen : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) (x,t) := by
    have hv : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec y.1) (x,t) :=
      ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
    have hvecne : PParabolic.HilbertVec.ofVec x ≠ 0 := by
      intro h
      have hn := congrArg (fun y : PParabolic.HilbertVec n => ‖y‖) h
      rw [norm_zero, ← PParabolic.Analysis.spatialLength_eq_norm] at hn
      exact hr.ne' hn
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hv.norm ℝ hvecne
  have hrho : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : PParabolic.Space n × ℝ => rho (PParabolic.spatialLength y.1)) (x,t) :=
    (hrlen.log hr.ne').neg
  have htime : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : PParabolic.Space n × ℝ => L y.2) (x,t) :=
    (contDiffAt_snd.neg.log ht.ne').neg
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (profile (n := n) A μ l) (x,t) := by
    unfold profile W Y F
    exact (contDiffAt_const.mul (hrho.rpow_const_of_ne (p := -μ) hρpos.ne')).mul
      ((contDiffAt_const.sub
        (((contDiffAt_const.mul hrho).div htime hL).div_const 4)).sub
        ((((contDiffAt_const.mul hrho).div htime hL).pow 2).div_const 4))
  have hf := hf.differentiableAt (by simp)
  rw [show (fun y : PParabolic.Space n => W A μ l (rho (PParabolic.spatialLength y)) t) =
      (profile (n := n) A μ l) ∘ e from rfl]
  rw [fderiv_comp x hf he.differentiableAt]
  have hederiv : fderiv ℝ e x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0 := by
    simp [e, DifferentiableAt.fderiv_prodMk]
  rw [hederiv]
  rfl

private theorem profile_gradient_ne {n : ℕ} {A μ l : ℝ} (hA : 0 < A)
    (hμ : 0 < μ) (hl : 0 < l) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      (profile (n := n) A μ l) z ≠ 0 := by
  have hρ := (coordinates hl hz).1
  have hy := (coordinates hl hz).2.2.1
  have hy1 := (coordinates hl hz).2.2.2
  have hq : radialQ A μ l (rho (PParabolic.spatialLength z.1)) z.2 < 0 := by
    dsimp [radialQ]
    exact mul_neg_of_pos_of_neg (by positivity) (B_neg hμ hy.le hy1.le)
  have hr := radius_pos_on_domain hl hz
  have hr1 := radius_lt_one hl hz
  have hrad := radial_profile_derivative A μ l z.2 hr hr1
  have hgrad : 0 < deriv (fun s => W A μ l (rho s) z.2)
      (PParabolic.spatialLength z.1) := by
    rw [hrad.deriv]
    exact div_pos (neg_pos.mpr hq) hr
  intro hzero
  rw [testSpatialGradient_profile_eq_radial A μ l hr hr1 hz.1
    (coordinates hl hz).2.1.ne'] at hzero
  have hradial := PParabolic.Equation.Internal.radialSliceGradient_eq
    (fun r => W A μ l (rho r) z.2) z.1 hr
    ((radial_profile_smooth A μ l z.2 hr hr1).differentiableAt (by norm_num))
  rw [hradial] at hzero
  have hvecne : PParabolic.HilbertVec.ofVec z.1 ≠ 0 := by
    intro h
    have hn := congrArg (fun x : PParabolic.HilbertVec n => ‖x‖) h
    rw [norm_zero, ← PParabolic.Analysis.spatialLength_eq_norm] at hn
    exact hr.ne' hn
  rcases smul_eq_zero.mp hzero with hcoef | hvec
  · exact (ne_of_gt (div_pos hgrad hr)) hcoef
  · exact hvecne hvec

private theorem profile_spatial_divergence {n : ℕ} (p : PParabolic.Exponent)
    (hn : (n : ℝ) = p.val) {A μ l : ℝ} (hA : 0 < A)
    (hμ : 0 < μ) (hl : 0 < l) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => W A μ l (rho r) z.2) y)) z.1 =
      (p.val - 1) * PParabolic.spatialLength z.1 ^ (-p.val) *
        |radialQ A μ l (rho (PParabolic.spatialLength z.1)) z.2| ^ (p.val - 2) *
        (A * rho (PParabolic.spatialLength z.1) ^ (-μ) /
          rho (PParabolic.spatialLength z.1) ^ 2 *
          E μ (Y l (rho (PParabolic.spatialLength z.1)) z.2)) := by
  let r := PParabolic.spatialLength z.1
  let q := radialQ A μ l (rho r) z.2
  let w₂ := A * rho r ^ (-μ) / rho r ^ 2 * E μ (Y l (rho r) z.2)
  let f : ℝ → ℝ := fun s => W A μ l (rho s) z.2
  have hr := radius_pos_on_domain hl hz
  have hr1 := radius_lt_one hl hz
  have hρ := (coordinates hl hz).1
  have hL := (coordinates hl hz).2.1.ne'
  have hradSmooth : ContDiffAt ℝ 1 f r := by
    change ContDiffAt ℝ 1 (fun s => W A μ l (rho s) z.2) r
    exact radial_profile_smooth A μ l z.2 hr hr1
  have hgrad : deriv f r = -q / r := by
    change deriv (fun s => W A μ l (rho s) z.2) r = _
    exact (radial_profile_derivative A μ l z.2 hr hr1).deriv
  have hsecond : HasDerivAt (deriv f) ((w₂ + q) / r ^ 2) r := by
    change HasDerivAt (deriv (fun s => W A μ l (rho s) z.2)) _ r
    simpa [f, w₂, q, r] using radial_profile_second A μ l z.2 hr hr1 hL
  have hsecond' : HasDerivAt (deriv f) (deriv (deriv f) r) r := by
    convert hsecond using 1
    exact hsecond.deriv
  have hgradpos : 0 < deriv f r := by
    rw [hgrad]
    have hq : q < 0 := by
      dsimp [q, radialQ]
      exact mul_neg_of_pos_of_neg (by positivity)
        (B_neg hμ (coordinates hl hz).2.2.1.le (coordinates hl hz).2.2.2.le)
    exact div_pos (neg_pos.mpr hq) hr
  have hdiv := PParabolic.Equation.spatialDivergence_pFlux_radial_local p
    hradSmooth hr hsecond' (ne_of_gt hgradpos)
  have hbracket : (p.val - 1) * deriv (deriv f) r +
      ((n : ℝ) - 1) * deriv f r / r = (p.val - 1) * w₂ / r ^ 2 := by
    rw [hsecond.deriv, hgrad, hn]
    field_simp [hr.ne']
    ring
  have hpow : |deriv f r| ^ (p.val - 2) = |q| ^ (p.val - 2) / r ^ (p.val - 2) := by
    rw [hgrad, abs_div, abs_neg, abs_of_pos hr]
    exact Real.div_rpow (abs_nonneg q) hr.le (p.val - 2)
  rw [hdiv, hbracket, hpow]
  have hden : r ^ (p.val - 2) * r ^ (2 : ℝ) = r ^ p.val := by
    rw [← Real.rpow_add hr]
    congr 1
    ring_nf
  rw [← Real.rpow_natCast r 2]
  change |q| ^ (p.val - 2) / r ^ (p.val - 2) *
      ((p.val - 1) * w₂ / r ^ (2 : ℝ)) =
    (p.val - 1) * r ^ (-p.val) * |q| ^ (p.val - 2) * w₂
  rw [Real.rpow_neg hr.le]
  field_simp [hr.ne']
  rw [hden]
  rw [show PParabolic.spatialLength z.1 = r from rfl]
  have hrpowne : r ^ p.val ≠ 0 :=
    (Real.rpow_pos_of_pos (by dsimp [r]; exact hr) _).ne'
  field_simp [hrpowne]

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

private theorem spaceTimeSpatialDivergence_eq_slice_local {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {x : PParabolic.Space n} {t : ℝ}
    (hF : ContDiffAt ℝ 1 F (x,t)) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x,t) =
      PParabolic.Equation.spatialDivergence (fun y : PParabolic.Space n => F (y,t)) x := by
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
    have hFi := hFiCD.differentiableAt (by norm_num : (1 : ℕ∞ω) ≠ 0)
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
  exact Finset.sum_congr rfl (fun i hi => (hcomp i).symm)

private theorem profile_flux_divergence_eq_radial {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) {A μ l : ℝ} (_hA : 0 < A) (hl : 0 < l)
    {x : PParabolic.Space n} {t : ℝ}
    (hz : (x,t) ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (profile (n := n) A μ l) y)) (x,t) =
      PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => W A μ l (rho r) t) y)) x := by
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux p
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) A μ l) y)
  have hr := radius_pos_on_domain hl hz
  have hr1 := radius_lt_one hl hz
  have hc := coordinates hl hz
  have hprofile : ContDiffAt ℝ 2 (profile (n := n) A μ l) (x,t) :=
    (profile_smooth A μ hl hz).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hgrad := contDiffAt_testSpatialGradient hprofile
  have hF : ContDiffAt ℝ 1 F (x,t) := by
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux p ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (profile (n := n) A μ l)) (x,t)
    exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp).contDiffAt
      |>.comp (x,t) hgrad
  have hjoint := spaceTimeSpatialDivergence_eq_slice_local hF
  have hlength : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength y) :=
    PParabolic.Analysis.continuous_spatialLength
  have hnear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      0 < PParabolic.spatialLength y :=
    hlength.continuousAt.eventually (Ioi_mem_nhds hr)
  have hnear1 : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      PParabolic.spatialLength y < 1 :=
    hlength.continuousAt.eventually (Iio_mem_nhds hr1)
  have hcoordinate (i : Fin n) :
      (fun y : PParabolic.Space n => F (y,t) i) =ᶠ[𝓝 x]
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => W A μ l (rho r) t) y) i) := by
    filter_upwards [hnear, hnear1] with y hy hy1
    simp only [F]
    rw [testSpatialGradient_profile_eq_radial A μ l hy hy1 hz.1 hc.2.1.ne']
  have hslice :
      PParabolic.Equation.spatialDivergence (fun y => F (y,t)) x =
        PParabolic.Equation.spatialDivergence
          (fun y => PParabolic.Equation.pFlux p
            (PParabolic.Equation.Internal.radialSliceGradient
              (fun r => W A μ l (rho r) t) y)) x := by
    unfold PParabolic.Equation.spatialDivergence
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hcoordinate i).fderiv_eq
  change PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x,t) = _
  rw [hjoint]
  exact hslice

theorem profile_laplacian {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hn : (n : ℝ) = p.val) {A μ l : ℝ} (hA : 0 < A)
    (hμ : 0 < μ) (hl : 0 < l) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    PParabolic.Equation.classicalResidual p (profile (n := n) A μ l) z =
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (profile (n := n) A μ l) z -
      ((p.val - 1) * PParabolic.spatialLength z.1 ^ (-p.val) *
        |radialQ A μ l (rho (PParabolic.spatialLength z.1)) z.2| ^ (p.val - 2) *
        (A * rho (PParabolic.spatialLength z.1) ^ (-μ) /
          rho (PParabolic.spatialLength z.1) ^ 2 *
          E μ (Y l (rho (PParabolic.spatialLength z.1)) z.2))) := by
  rw [PParabolic.Equation.classicalResidual,
    profile_flux_divergence_eq_radial p hp hA hl hz,
    profile_spatial_divergence p hn hA hμ hl hz]

noncomputable def familyRadius (j : ℝ) : ℝ := Real.exp (-j)
noncomputable def familyLevel (μ j : ℝ) : ℝ := j * j ^ (-μ) / 2
noncomputable def familyMember {n : ℕ} (μ l j : ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  if PParabolic.spatialLength z.1 < familyRadius j then
    min (familyLevel μ j) (profile (n := n) j μ l z)
  else familyLevel μ j

theorem familyLevel_eq {j μ : ℝ} (hj : 0 < j) :
    familyLevel μ j = j ^ (1 - μ) / 2 := by
  unfold familyLevel
  congr 1
  calc
    _ = j ^ (1 : ℝ) * j ^ (-μ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hj]; rfl

theorem familyRadius_iff {r j : ℝ} (hr : 0 < r) :
    r < familyRadius j ↔ j < rho r := by
  rw [familyRadius, ← Real.log_lt_iff_lt_exp hr]
  dsimp [rho]
  constructor <;> intro h <;> linarith

theorem profile_bounds {n : ℕ} {A μ l : ℝ} (hA : 0 < A) (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    A * rho (PParabolic.spatialLength z.1) ^ (-μ) / 2 ≤ profile (n := n) A μ l z ∧
      profile (n := n) A μ l z ≤ A * rho (PParabolic.spatialLength z.1) ^ (-μ) := by
  have hc := coordinates hl hz
  obtain ⟨hF, hF1, _, _⟩ := polynomial_bounds hc.2.2.1.le hc.2.2.2.le
  have hnonneg : 0 ≤ A * rho (PParabolic.spatialLength z.1) ^ (-μ) :=
    mul_nonneg hA.le (Real.rpow_nonneg hc.1.le _)
  constructor
  · dsimp [profile, W]
    nlinarith [mul_le_mul_of_nonneg_left hF hnonneg]
  · dsimp [profile, W]
    nlinarith [mul_le_mul_of_nonneg_left hF1 hnonneg]

theorem familyMember_eq_min {n : ℕ} {μ l j : ℝ} (hμ : 0 < μ)
    (hl : 0 < l) (hj : 0 < j) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    familyMember μ l j z = min (familyLevel μ j) (profile (n := n) j μ l z) := by
  have hr := radius_pos_on_domain hl hz
  have hc := coordinates hl hz
  by_cases hcut : PParabolic.spatialLength z.1 < familyRadius j
  · simp [familyMember, hcut]
  · have hρj : rho (PParabolic.spatialLength z.1) ≤ j := by
      have hnot : ¬ j < rho (PParabolic.spatialLength z.1) := by
        intro h
        exact hcut ((familyRadius_iff hr).2 h)
      exact le_of_not_gt hnot
    have hpow := Real.rpow_le_rpow_of_nonpos hc.1 hρj (by linarith : -μ ≤ 0)
    have hcap : familyLevel μ j ≤ profile (n := n) j μ l z := by
      have hbase := profile_bounds (A := j) (μ := μ) hj hl hz
      unfold familyLevel
      nlinarith [hbase.1, mul_le_mul_of_nonneg_left hpow hj.le]
    simp [familyMember, hcut, min_eq_left hcap]

theorem familyMember_continuous {n : ℕ} {μ l j : ℝ} (hμ : 0 < μ)
    (hl : 0 < l) (hj : 0 < j) :
    ContinuousOn (familyMember (n := n) μ l j)
      (PParabolic.Examples.cuspDomain (n := n) l 1) := by
  have hconst : ContinuousOn (fun _ : PParabolic.Space n × ℝ => familyLevel μ j)
      (PParabolic.Examples.cuspDomain (n := n) l 1) := continuousOn_const
  have hprofile : ContinuousOn (profile (n := n) j μ l)
      (PParabolic.Examples.cuspDomain (n := n) l 1) := by
    intro z hz
    exact (profile_smooth j μ hl hz).continuousAt.continuousWithinAt
  have hmin : ContinuousOn (fun z => min (familyLevel μ j) (profile (n := n) j μ l z))
      (PParabolic.Examples.cuspDomain (n := n) l 1) := hconst.inf hprofile
  exact hmin.congr (fun z hz => familyMember_eq_min hμ hl hj hz)

theorem familyMember_positive {n : ℕ} {μ l j : ℝ} (hμ : 0 < μ)
    (hl : 0 < l) (hj : 0 < j) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    0 < familyMember μ l j z := by
  have hlevel : 0 < familyLevel μ j := by
    unfold familyLevel
    positivity
  have hprofile : 0 < profile (n := n) j μ l z := by
    have hc := coordinates hl hz
    have hpow : 0 < rho (PParabolic.spatialLength z.1) ^ (-μ) :=
      Real.rpow_pos_of_pos hc.1 _
    have hbase : 0 < j * rho (PParabolic.spatialLength z.1) ^ (-μ) / 2 :=
      div_pos (mul_pos hj hpow) (by norm_num)
    exact hbase.trans_le (profile_bounds (A := j) (μ := μ) hj hl hz).1
  rw [familyMember_eq_min hμ hl hj hz]
  exact lt_min hlevel hprofile

theorem profile_origin_limit {n : ℕ} {A μ l : ℝ}
    (hA : 0 < A) (hμ : 0 < μ) (hl : 0 < l) :
    Tendsto (profile (n := n) A μ l)
      (𝓝[PParabolic.Examples.cuspDomain (n := n) l 1] 0) (𝓝 0) := by
  let Θ := PParabolic.Examples.cuspDomain (n := n) l 1
  have hlen : Tendsto (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength z.1) (𝓝[Θ] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hzero : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        simp
      have hlenContinuous : Continuous
          (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) :=
        PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
      have hlim := hlenContinuous.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[Θ] 0 ≤ 𝓝 0)
      simpa [Θ, hzero] using hlim
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact radius_pos_on_domain hl hz
  have hρ : Tendsto (fun z : PParabolic.Space n × ℝ => rho
      (PParabolic.spatialLength z.1)) (𝓝[Θ] 0) atTop := by
    dsimp [rho]
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hlen)
  have hupper : Tendsto (fun z : PParabolic.Space n × ℝ =>
      A * rho (PParabolic.spatialLength z.1) ^ (-μ)) (𝓝[Θ] 0) (𝓝 0) := by
    simpa [mul_comm] using ((tendsto_rpow_neg_atTop hμ).comp hρ).const_mul A
  apply squeeze_zero' _ _ hupper
  · filter_upwards [eventually_mem_nhdsWithin] with z hz
    have hρ := (coordinates hl hz).1
    exact (div_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hρ.le _)) (by norm_num)).trans
      (profile_bounds hA hl hz).1
  · filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact (profile_bounds hA hl hz).2

theorem familyMember_origin_limit {n : ℕ} {μ l j : ℝ}
    (hμ : 0 < μ) (hl : 0 < l) (hj : 0 < j) :
    Tendsto (familyMember (n := n) μ l j)
      (𝓝[PParabolic.Examples.cuspDomain (n := n) l 1] 0) (𝓝 0) := by
  apply squeeze_zero' _ _ (profile_origin_limit hj hμ hl)
  · filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact (familyMember_positive hμ hl hj hz).le
  · filter_upwards [eventually_mem_nhdsWithin] with z hz
    rw [familyMember_eq_min hμ hl hj hz]
    exact min_le_right _ _

theorem profile_residual {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hn : (n : ℝ) = p.val) {l j : ℝ}
    (hl : 0 < l) (hlp : l < p.val) (hj : 1 ≤ j)
    (hK : K p.val l ≤ j ^ (3 : ℕ)) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1)
    (hρj : j ≤ rho (PParabolic.spatialLength z.1)) :
    0 ≤ PParabolic.Equation.classicalResidual p
      (profile (n := n) j (mu p.val l) l) z := by
  have hj0 : 0 < j := by linarith
  have ⟨_, _, hμ, hμ1⟩ := parameter_bounds hp hl hlp
  have hc := coordinates hl hz
  have ht := profile_time_pos (A := j) (μ := mu p.val l) (by linarith) hl hz
  have hres := profile_laplacian p hp hn (A := j) (μ := mu p.val l)
    (by linarith) hμ hl hz
  have hr := radius_pos_on_domain hl hz
  by_cases hyregion : y₀ p.val l ≤ Y l (rho (PParabolic.spatialLength z.1)) z.2
  · have he := E_negative_region hp hl hlp hyregion hc.2.2.2.le
    have he0 : E (mu p.val l) (Y l (rho (PParabolic.spatialLength z.1)) z.2) ≤ 0 := by
      exact le_trans he (by nlinarith [sq_nonneg (y₀ p.val l)])
    rw [hres]
    have hterm : (p.val - 1) * PParabolic.spatialLength z.1 ^ (-p.val) *
        |radialQ j (mu p.val l) l (rho (PParabolic.spatialLength z.1)) z.2| ^
          (p.val - 2) *
        (j * rho (PParabolic.spatialLength z.1) ^ (-mu p.val l) /
          rho (PParabolic.spatialLength z.1) ^ 2 *
          E (mu p.val l) (Y l (rho (PParabolic.spatialLength z.1)) z.2)) ≤ 0 := by
      have hcoef : 0 ≤ (p.val - 1) * PParabolic.spatialLength z.1 ^ (-p.val) *
          |radialQ j (mu p.val l) l (rho (PParabolic.spatialLength z.1)) z.2| ^
            (p.val - 2) := by
        apply mul_nonneg
        · apply mul_nonneg
          · linarith
          · exact Real.rpow_nonneg hr.le _
        · exact Real.rpow_nonneg (abs_nonneg _) _
      have hfactor : 0 ≤ (j * rho (PParabolic.spatialLength z.1) ^ (-mu p.val l)) /
          (rho (PParabolic.spatialLength z.1) ^ 2) :=
        div_nonneg (mul_nonneg hj0.le (Real.rpow_nonneg hc.1.le _)) (sq_nonneg _)
      exact mul_nonpos_of_nonneg_of_nonpos hcoef
        (mul_nonpos_of_nonneg_of_nonpos hfactor he0)
    linarith
  · have hsmall := small_y_ratio_exponential hp hl hj0 hμ hμ1.le (hj.trans hρj)
      (radius_pos_on_domain hl hz) (radius_lt_one hl hz) rfl hz.1 hc.2.1.ne'
      hc.2.2.1 hc.2.2.2.le (lt_of_not_ge hyregion)
    have hquot :
        ((p.val - 1) * PParabolic.spatialLength z.1 ^ (-p.val) *
          |radialQ j (mu p.val l) l (rho (PParabolic.spatialLength z.1)) z.2| ^
            (p.val - 2) *
          (j * rho (PParabolic.spatialLength z.1) ^ (-mu p.val l) /
            rho (PParabolic.spatialLength z.1) ^ 2 *
            E (mu p.val l) (Y l (rho (PParabolic.spatialLength z.1)) z.2))) /
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (profile (n := n) j (mu p.val l) l) z ≤ 1 := by
      rw [profile_time_formula (A := j) (μ := mu p.val l) (by linarith) hl hz]
      calc
        _ ≤ K p.val l * j ^ (p.val - 2) *
            mu p.val l *
            rho (PParabolic.spatialLength z.1) ^ (-p.val - 1) *
            Real.exp (-p.val * rho (PParabolic.spatialLength z.1) / 2) := by
          simpa [radialQ] using hsmall
        _ ≤ K p.val l * j ^ (p.val - 2) * (mu p.val l) *
            j ^ (-p.val - 1) * Real.exp (-p.val * j / 2) := by
          have hρpow : rho (PParabolic.spatialLength z.1) ^ (-p.val - 1) ≤
              j ^ (-p.val - 1) :=
            Real.rpow_le_rpow_of_nonpos hj0 hρj (by linarith)
          have hexp : Real.exp (-p.val * rho (PParabolic.spatialLength z.1) / 2) ≤
              Real.exp (-p.val * j / 2) :=
            Real.exp_le_exp.mpr (by nlinarith [hρj])
          have hcoef : 0 ≤ K p.val l * j ^ (p.val - 2) * mu p.val l := by
            have hKpos : 0 < K p.val l := by
              dsimp [K]
              exact div_pos
                (mul_pos (mul_pos (by norm_num : 0 < (896 : ℝ)) (by linarith))
                  (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _)) hl
            exact mul_nonneg
              (mul_nonneg hKpos.le (Real.rpow_nonneg hj0.le _)) hμ.le
          have hpowcoef : 0 ≤
              K p.val l * j ^ (p.val - 2) * mu p.val l * j ^ (-p.val - 1) := by
            exact mul_nonneg hcoef (Real.rpow_nonneg hj0.le _)
          calc
            _ ≤ (K p.val l * j ^ (p.val - 2) * mu p.val l *
                j ^ (-p.val - 1)) *
                Real.exp (-p.val * rho (PParabolic.spatialLength z.1) / 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hρpow hcoef)
                (Real.exp_nonneg _)
            _ ≤ _ := mul_le_mul_of_nonneg_left hexp hpowcoef
        _ = (K p.val l * j ^ (p.val - 2) * j ^ (-p.val - 1)) *
            ((mu p.val l) * Real.exp (-p.val * j / 2)) := by ring
        _ ≤ 1 := by
          have hpoly := amplitude_bound hp hl hj (le_rfl : j ≤ j) hK
          have hexp1 : Real.exp (-p.val * j / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hj0, hp])
          have hμexp : (mu p.val l) * Real.exp (-p.val * j / 2) ≤ 1 := by
            calc
              _ ≤ 1 * 1 := mul_le_mul hμ1.le hexp1 (Real.exp_nonneg _) (by norm_num)
              _ = 1 := by ring
          exact (mul_le_mul hpoly hμexp (by positivity) (by norm_num)).trans_eq (by ring)
    rw [hres]
    exact sub_nonneg.mpr ((div_le_one ht).mp hquot)

private theorem profile_superparabolic_local {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hnp : (n : ℝ) = p.val)
    {l j : ℝ} (hl : 0 < l) (hlp : l < p.val) (hj : 1 ≤ j)
    (hK : K p.val l ≤ j ^ (3 : ℕ)) :
    let Θ := PParabolic.Examples.cuspDomain (n := n) l 1
    let G := Θ ∩ {z | PParabolic.spatialLength z.1 < familyRadius j}
    PParabolic.IsSuperparabolic p G
      (fun z => (profile (n := n) j (mu p.val l) l z : EReal)) := by
  let Θ := PParabolic.Examples.cuspDomain (n := n) l 1
  let G := Θ ∩ {z | PParabolic.spatialLength z.1 < familyRadius j}
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters hn l 1 hl (by norm_num)
  have hrad : Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength z.1) :=
    PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
  have hopen : IsOpen G := hgeom.1.inter (isOpen_lt hrad continuous_const)
  let f : PParabolic.Space n × ℝ → ℝ := profile (n := n) j (mu p.val l) l
  have hregular : ∀ z ∈ G, ContDiffAt ℝ 1 f z := by
    intro z hz
    exact (profile_smooth j (mu p.val l) hl hz.1).of_le
      (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))
  have hflux : ∀ z ∈ G, ContDiffAt ℝ 1
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f y)) z := by
    intro z hz
    have hprofile2 : ContDiffAt ℝ 2 f z := by
      change ContDiffAt ℝ 2 (profile (n := n) j (mu p.val l) l) z
      exact (profile_smooth j (mu p.val l) hl hz.1).of_le
        (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    have hgrad := contDiffAt_testSpatialGradient hprofile2
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux p ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z
    exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp).contDiffAt
      |>.comp z hgrad
  have hsign : ∀ᵐ z ∂volume.restrict G,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux p
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x,z.2)) i)
            z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hopen.measurableSet).2
    filter_upwards with z
    intro hz
    have hr := radius_pos_on_domain hl hz.1
    have hρj : j ≤ rho (PParabolic.spatialLength z.1) := by
      exact le_of_lt ((familyRadius_iff hr).mp hz.2)
    have hres := profile_residual p hp hnp hl hlp hj hK hz.1 hρj
    rw [PParabolic.Equation.classicalResidual] at hres
    rw [spaceTimeSpatialDivergence_eq_slice_local (hflux z hz)] at hres
    exact hres
  have hweakWith := PParabolic.Equation.smooth_to_weak_supersolution
    p G hopen f hregular hflux hsign
  have hweak : PParabolic.IsWeakSupersolution p G f :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p G hopen f).mpr
      ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f, hweakWith⟩
  have hcontinuous : ContinuousOn f G := by
    intro z hz
    exact (profile_smooth j (mu p.val l) hl hz.1).continuousAt.continuousWithinAt
  exact PParabolic.Manuscript.SodaCan.Prerequisites.continuous_weak_supersolution_is_superparabolic
    hn p G hopen f hcontinuous hweak

theorem familyMember_superparabolic {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hnp : (n : ℝ) = p.val)
    {l j : ℝ} (hl : 0 < l) (hlp : l < p.val) (hj : 1 ≤ j)
    (hK : K p.val l ≤ j ^ (3 : ℕ)) :
    PParabolic.IsSuperparabolic p
      (PParabolic.Examples.cuspDomain (n := n) l 1)
      (fun z => (familyMember (mu p.val l) l j z : EReal)) := by
  classical
  let Θ := PParabolic.Examples.cuspDomain (n := n) l 1
  let G := Θ ∩ {z | PParabolic.spatialLength z.1 < familyRadius j}
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters hn l 1 hl (by norm_num)
  have hrad : Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength z.1) :=
    PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
  have hGopen : IsOpen G := hgeom.1.inter (isOpen_lt hrad continuous_const)
  have hlocal := profile_superparabolic_local hn p hp hnp hl hlp hj hK
  let q : PParabolic.Space n × ℝ → EReal :=
    PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G
      (fun _ => (familyLevel (mu p.val l) j : EReal))
      (fun z => (profile (n := n) j (mu p.val l) l z : EReal))
  have heq : EqOn q (fun z => (familyMember (mu p.val l) l j z : EReal)) Θ := by
    intro z hz
    by_cases hcut : PParabolic.spatialLength z.1 < familyRadius j
    · have hzG : z ∈ G := ⟨hz, hcut⟩
      simp only [q, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,
        if_pos hzG, familyMember, if_pos hcut]
      exact EReal.orderEmbedding.monotone.map_min.symm
    · have hzG : z ∉ G := fun h => hcut h.2
      simp only [q, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,
        if_neg hzG, familyMember, if_neg hcut]
  have hj0 : 0 < j := by linarith
  have hμ : 0 < mu p.val l := (parameter_bounds hp hl hlp).2.2.1
  have hmemberContinuous : ContinuousOn
      (fun z : PParabolic.Space n × ℝ =>
        (familyMember (n := n) (mu p.val l) l j z : EReal)) Θ :=
    continuous_coe_real_ereal.comp_continuousOn
      (familyMember_continuous (n := n) hμ hl hj0)
  have hqContinuous : ContinuousOn q Θ := hmemberContinuous.congr heq
  have hq : PParabolic.IsSuperparabolic p Θ q := by
    have hqLsc := hqContinuous.lowerSemicontinuousOn
    exact PParabolic.Dirichlet.SodaCan.constant_minimum_paste_all hn p Θ G
      hgeom.1 hGopen inter_subset_left (familyLevel (mu p.val l) j)
      (fun z => (profile (n := n) j (mu p.val l) l z : EReal)) hlocal
      hqLsc
  have hsets : {z | z ∈ Θ ∧ q z ≠ ⊤} =
      {z | z ∈ Θ ∧ (familyMember (mu p.val l) l j z : EReal) ≠ ⊤} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hne⟩
      refine ⟨hz, ?_⟩
      simpa only [heq hz] using hne
    · rintro ⟨hz, hne⟩
      refine ⟨hz, ?_⟩
      simpa only [heq hz] using hne
  change LowerSemicontinuousOn
      (fun z => (familyMember (mu p.val l) l j z : EReal)) Θ ∧ _ ∧ _ ∧ _
  refine ⟨hmemberContinuous.lowerSemicontinuousOn, ?_, ?_, ?_⟩
  · intro z hz
    rw [← heq hz]
    exact hq.2.1 z hz
  · rw [← hsets]
    exact hq.2.2.1
  · intro a b s t hab hst hbox h hcont hsub hbd z hz
    have hbdq : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
        (h y : EReal) ≤ q y := by
      intro y hy
      have hyΘ := hbox
        (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
          a b s t hst hy)
      rw [heq hyΘ]
      exact hbd y hy
    have hcomp := hq.2.2.2 a b s t hab hst hbox h hcont hsub hbdq
    have hzΘ := hbox (subset_closure hz)
    rw [← heq hzΘ]
    exact hcomp z hz

/-! The index choice, boundary separation, and regularity assembly below port
`formal/SodaCan/CriticalDimension.lean` at Soda-can commit
`e0a0e55b3934b70929110985784dc407477af8d3`. The copied declarations are
`index` (renamed `familyIndex`), `index_bounds` (renamed
`familyIndex_bounds`), `choose_index`, `boundary_limit`, `boundary_levels`,
`barrierFamily` (renamed `critical_barrier_family`), and `regular` (renamed
`critical_regular_unit`). Their estimates match the family-amplitude choice
and boundary-growth steps at main.tex:990–997 and 1187–1218 of
arXiv:2610.06497v1. -/

private noncomputable def familyIndex (p l : ℝ) (i : ℕ) : ℕ :=
  ⌈max 1 (K p l)⌉₊ + i + 1

private theorem familyIndex_bounds (p l : ℝ) (i : ℕ) :
    1 ≤ (familyIndex p l i : ℝ) ∧
      K p l ≤ (familyIndex p l i : ℝ) ^ (3 : ℕ) ∧
      (i : ℝ) < (familyIndex p l i : ℝ) := by
  have hi : i < familyIndex p l i := by
    dsimp [familyIndex]
    omega
  have hj : 1 ≤ familyIndex p l i := by
    dsimp [familyIndex]
    omega
  have hjr : (1 : ℝ) ≤ familyIndex p l i := by
    exact_mod_cast hj
  have hc : (⌈max 1 (K p l)⌉₊ : ℝ) ≤ familyIndex p l i := by
    exact_mod_cast (show ⌈max 1 (K p l)⌉₊ ≤ familyIndex p l i by
      dsimp [familyIndex]
      omega)
  have hK : K p l ≤ (familyIndex p l i : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans hc)
  refine ⟨hjr, hK.trans ?_, by exact_mod_cast hi⟩
  nlinarith [sq_nonneg ((familyIndex p l i : ℝ) - 1)]

private theorem choose_index {p l μ q b : ℝ} (hμ : μ < 1)
    (hq : 0 < q) (hb : 0 < b) :
    ∃ i : ℕ, 1 ≤ i ∧ familyRadius (familyIndex p l i) < q ∧
      b ≤ familyLevel μ (familyIndex p l i) := by
  have he : 0 < 1 - μ := by linarith
  obtain ⟨i, hi⟩ := exists_nat_gt
    (max 1 (max (rho q) ((2 * b) ^ (1 / (1 - μ)))))
  have hi1 : 1 ≤ i := by
    exact_mod_cast ((le_max_left _ _).trans hi.le)
  have hj := familyIndex_bounds p l i
  have hj0 : (0 : ℝ) < familyIndex p l i := by linarith [hj.1]
  refine ⟨i, hi1, ?_, ?_⟩
  · apply (Real.lt_log_iff_exp_lt hq).mp
    have ht : rho q < (familyIndex p l i : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hi.trans hj.2.2)
    dsimp [rho] at ht
    linarith
  · rw [familyLevel_eq hj0]
    have hbase : (2 * b) ^ (1 / (1 - μ)) ≤ (familyIndex p l i : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hi.trans hj.2.2).le
    have hpow := Real.rpow_le_rpow
      (by positivity : 0 ≤ (2 * b) ^ (1 / (1 - μ))) hbase he.le
    rw [one_div, Real.rpow_inv_rpow (by positivity) he.ne'] at hpow
    linarith

private theorem critical_boundary_radius_lower {n : ℕ} (hn : 2 ≤ n)
    {l k : ℝ} (hl : 0 < l) (hk : 0 < k)
    {ξ : PParabolic.Space n × ℝ}
    (hξ : ξ ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l 1))
    (hdist : 1 / k ≤ Real.sqrt
      (PParabolic.spatialLength ξ.1 ^ 2 + ξ.2 ^ 2)) :
    min (1 / (2 * k)) ((1 / (2 * k)) ^ (1 / l)) ≤
      PParabolic.spatialLength ξ.1 := by
  let r := PParabolic.spatialLength ξ.1
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn l 1 hl (by norm_num)
  have hclose : ξ ∈ closure (PParabolic.Examples.cuspDomain (n := n) l 1) :=
    frontier_subset_closure hξ
  obtain ⟨ht0, htime, _⟩ := hgeom.2.2.2.1 ξ hclose
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have htneg : ξ.2 ≤ 0 := by linarith
  have hdistSq : (1 / k) ^ 2 ≤ r ^ 2 + ξ.2 ^ 2 := by
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 1 / k)
      (Real.sqrt_nonneg (r ^ 2 + ξ.2 ^ 2))).mpr (by simpa [r] using hdist)
    calc
      (1 / k) ^ 2 ≤ (Real.sqrt (r ^ 2 + ξ.2 ^ 2)) ^ 2 := hsq
      _ = r ^ 2 + ξ.2 ^ 2 := Real.sq_sqrt (by positivity)
  let q : ℝ := 1 / (2 * k)
  have hq : 0 < q := by dsimp [q]; positivity
  have hsplit : q ≤ r ∨ q ≤ -ξ.2 := by
    by_contra h
    push Not at h
    have htq : |ξ.2| < q := by
      rw [abs_of_nonpos htneg]
      exact h.2
    have hrSq : r ^ 2 < q ^ 2 := (sq_lt_sq₀ hr0 hq.le).mpr h.1
    have htSq : |ξ.2| ^ 2 < q ^ 2 :=
      (sq_lt_sq₀ (abs_nonneg ξ.2) hq.le).mpr htq
    have hsq : r ^ 2 + ξ.2 ^ 2 < 2 * q ^ 2 := by nlinarith
    have hsmall : 2 * q ^ 2 < (1 / k) ^ 2 := by
      dsimp [q]
      have hk0 : 0 < k := hk
      field_simp
      nlinarith [sq_pos_of_pos hk0]
    linarith
  let q2 : ℝ := q ^ (1 / l)
  have hq2 : 0 < q2 := by
    dsimp [q2]
    exact Real.rpow_pos_of_pos hq _
  rcases hsplit with hrq | htq
  · exact min_le_left _ _ |>.trans hrq
  · have htimeRadius : q ≤ r ^ l := by
      have := htime
      dsimp [q, r] at *
      nlinarith
    have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ q)
      htimeRadius (by positivity : 0 ≤ 1 / l)
    have hrootEq : (r ^ l) ^ (1 / l) = r := by
      rw [← Real.rpow_mul hr0]
      rw [show l * (1 / l) = 1 by field_simp [hl.ne'], Real.rpow_one]
    have hq2le : q2 ≤ r := by
      calc
        q2 = q ^ (1 / l) := rfl
        _ ≤ (r ^ l) ^ (1 / l) := hroot
        _ = r := hrootEq
    change min q q2 ≤ r
    exact (min_le_right q q2).trans hq2le

private theorem critical_boundary_shrinking_set {n : ℕ} {l j : ℝ}
    (hn : 2 ≤ n) (hl : 0 < l)
    {ξ : PParabolic.Space n × ℝ}
    (hξ : ξ ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l 1))
    (hrad : PParabolic.spatialLength ξ.1 ≤ familyRadius j) :
    Real.sqrt (PParabolic.spatialLength ξ.1 ^ 2 + ξ.2 ^ 2) ≤
      Real.sqrt (Real.exp (-2 * j) + Real.exp (-2 * l * j)) := by
  let r := PParabolic.spatialLength ξ.1
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn l 1 hl (by norm_num)
  have hclose : ξ ∈ closure (PParabolic.Examples.cuspDomain (n := n) l 1) :=
    frontier_subset_closure hξ
  obtain ⟨_, htime, _⟩ := hgeom.2.2.2.1 ξ hclose
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrCap : r ≤ Real.exp (-j) := by
    simpa [r, familyRadius] using hrad
  have htimeR : -ξ.2 ≤ r ^ l := by simpa [r] using htime
  have htimeCap : r ^ l ≤ Real.exp (-l * j) := by
    calc
      r ^ l ≤ (Real.exp (-j)) ^ l :=
        Real.rpow_le_rpow hr0 hrCap (le_of_lt hl)
      _ = Real.exp (-l * j) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        ring
  have hrSq : r ^ 2 ≤ Real.exp (-2 * j) := by
    have hsq := (sq_le_sq₀ hr0 (Real.exp_nonneg _)).mpr hrCap
    calc
      r ^ 2 ≤ (Real.exp (-j)) ^ 2 := hsq
      _ = Real.exp (-2 * j) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have ht0 : 0 ≤ -ξ.2 := by
    have := hgeom.2.2.2.1 ξ hclose
    rcases this with ⟨ht, _, _⟩
    linarith
  have htCap : -ξ.2 ≤ Real.exp (-l * j) := htimeR.trans htimeCap
  have htSq : ξ.2 ^ 2 ≤ Real.exp (-2 * l * j) := by
    have hsq := (sq_le_sq₀ ht0 (Real.exp_nonneg _)).mpr htCap
    calc
      ξ.2 ^ 2 = (-ξ.2) ^ 2 := by ring
      _ ≤ (Real.exp (-l * j)) ^ 2 := hsq
      _ = Real.exp (-2 * l * j) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  apply Real.sqrt_le_sqrt
  simpa [r] using add_le_add hrSq htSq

private theorem boundary_limit {n : ℕ} {μ l j : ℝ} {ξ : PParabolic.Space n × ℝ}
    (hξ : familyRadius j < PParabolic.spatialLength ξ.1) :
    Tendsto (fun z => (familyMember (n := n) μ l j z : EReal))
      (𝓝[PParabolic.Examples.cuspDomain (n := n) l 1] ξ)
      (𝓝 (familyLevel μ j : EReal)) := by
  have hc : Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength z.1) :=
    PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
  have hevent : ∀ᶠ z in
      𝓝[PParabolic.Examples.cuspDomain (n := n) l 1] ξ,
        familyRadius j < PParabolic.spatialLength z.1 :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const hc).mem_nhds hξ)
  apply tendsto_const_nhds.congr'
  filter_upwards [hevent] with z hz
  simp [familyMember, not_lt_of_ge (le_of_lt hz)]

private theorem boundary_levels {n : ℕ} {p l μ : ℝ}
    (hn : 2 ≤ n) (hl : 0 < l) (hμ : μ < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ i : ℕ, 1 ≤ i ∧ ∀ ξ ∈ frontier
        (PParabolic.Examples.cuspDomain (n := n) l 1),
      1 / (k : ℝ) ≤ Real.sqrt
        (PParabolic.spatialLength ξ.1 ^ 2 + ξ.2 ^ 2) →
      (k : EReal) ≤ Filter.liminf
        (fun z => (familyMember (n := n) μ l (familyIndex p l i) z : EReal))
        (𝓝[PParabolic.Examples.cuspDomain (n := n) l 1] ξ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let q := min (1 / (2 * (k : ℝ)))
    ((1 / (2 * (k : ℝ))) ^ (1 / l : ℝ))
  have hq : 0 < q := by
    dsimp [q]
    exact lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨i, hi, hr, hlevel⟩ :=
    choose_index (p := p) (l := l) hμ hq hk0
  refine ⟨i, hi, fun ξ hξ hdist => ?_⟩
  let J : ℝ := familyIndex p l i
  let a : ℝ := 1 / (2 * (k : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : familyRadius J < q := hr
  have hRsmall : familyRadius J < a := by
    exact hR.trans_le (min_le_left _ _)
  have hqpow : q ^ l ≤ a := by
    calc
      q ^ l ≤ (a ^ (1 / l : ℝ)) ^ l :=
        Real.rpow_le_rpow (by positivity) (min_le_right _ _) (le_of_lt hl)
      _ = a := by
        rw [← Real.rpow_mul ha.le]
        rw [show (1 / l : ℝ) * l = 1 by field_simp [hl.ne'], Real.rpow_one]
  have hRpowSmall : familyRadius J ^ l < a := by
    calc
      familyRadius J ^ l < q ^ l :=
        Real.rpow_lt_rpow (Real.exp_nonneg _) hR hl
      _ ≤ a := hqpow
  have hRpowEq : familyRadius J ^ l = Real.exp (-l * J) := by
    change (Real.exp (-J)) ^ l = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hRpowSq : (familyRadius J) ^ 2 = Real.exp (-2 * J) := by
    change (Real.exp (-J)) ^ 2 = _
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hRpowLtSq : Real.exp (-2 * J) < a ^ 2 := by
    have hsq := (sq_lt_sq₀ (Real.exp_nonneg _) ha.le).mpr hRsmall
    calc
      Real.exp (-2 * J) = (familyRadius J) ^ 2 := hRpowSq.symm
      _ < a ^ 2 := hsq
  have htimePowSq : Real.exp (-2 * l * J) < a ^ 2 := by
    have hsq := (sq_lt_sq₀
      (Real.rpow_nonneg (Real.exp_nonneg (-J)) l) ha.le).mpr hRpowSmall
    have hEq : (familyRadius J ^ l) ^ 2 = Real.exp (-2 * l * J) := by
      rw [hRpowEq, pow_two, ← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (-2 * l * J) = (familyRadius J ^ l) ^ 2 := hEq.symm
      _ < a ^ 2 := hsq
  have hshrinking : Real.exp (-2 * J) + Real.exp (-2 * l * J) <
      (1 / (k : ℝ)) ^ 2 := by
    have hsum := add_lt_add hRpowLtSq htimePowSq
    dsimp [a] at hsum ⊢
    field_simp at hsum ⊢
    nlinarith [hk0]
  have hrad : familyRadius J < PParabolic.spatialLength ξ.1 := by
    by_contra hnot
    have hradle : PParabolic.spatialLength ξ.1 ≤ familyRadius J := le_of_not_gt hnot
    have hshrink := critical_boundary_shrinking_set hn hl hξ hradle
    have hdistSq : (1 / (k : ℝ)) ^ 2 ≤
        Real.exp (-2 * J) + Real.exp (-2 * l * J) := by
      have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 1 / (k : ℝ))
        (Real.sqrt_nonneg _)).mpr (hdist.trans hshrink)
      rw [Real.sq_sqrt (by positivity)] at hsq
      exact hsq
    exact (not_lt_of_ge hdistSq hshrinking)
  have hlim := boundary_limit (μ := μ) (l := l)
    (j := familyIndex p l i) hrad
  have hnebot : NeBot
      (𝓝[PParabolic.Examples.cuspDomain (n := n) l 1] ξ) :=
    mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hξ)
  rw [hlim.liminf_eq]
  exact_mod_cast hlevel

private theorem critical_barrier_family {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hnp : (n : ℝ) = p.val)
    {l : ℝ} (hl : 0 < l) (hlp : l < p.val) :
    PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p
      (PParabolic.Examples.cuspDomain (n := n) l 1) 0
      (fun i z => (familyMember (n := n) (mu p.val l) l
        (familyIndex p.val l i) z : EReal)) := by
  obtain ⟨_, _, hμ, hμ1⟩ := parameter_bounds hp hl hlp
  refine ⟨?_, ?_⟩
  intro i
  obtain ⟨hj, hK, _⟩ := familyIndex_bounds p.val l i
  have hj0 : 0 < (familyIndex p.val l i : ℝ) := by linarith [hj]
  refine ⟨?_, familyMember_superparabolic hn p hp hnp hl hlp hj hK, ?_⟩
  · intro z hz
    exact EReal.coe_pos.mpr
      (familyMember_positive hμ hl hj0 hz)
  · exact (continuous_coe_real_ereal.continuousAt.tendsto).comp
      (familyMember_origin_limit hμ hl hj0)
  · intro k hk
    obtain ⟨i, _, hlim⟩ :=
      boundary_levels (n := n) (p := p.val) (l := l) (μ := mu p.val l)
        hn hl hμ1 k hk
    exact ⟨i, by simpa [sub_zero] using hlim⟩

theorem critical_regular_unit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hnp : (n : ℝ) = p.val)
    (l : ℝ) (hl : 0 < l) (hlp : l < p.val) :
    PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l 1)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l 1 hl (by norm_num)).2.2.2.2⟩ := by
  have hfamily := critical_barrier_family hn p hp hnp hl hlp
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn l 1 hl (by norm_num)
  exact PParabolic.Boundary.Regular.SodaCan.barrierFamily_implies_regular_all
    hn p (PParabolic.Examples.cuspDomain (n := n) l 1)
    hgeom.2.2.1 hgeom.1 hgeom.2.1 0 hgeom.2.2.2.2 _ hfamily

theorem critical_regular_all_heights {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hnp : (n : ℝ) = p.val)
    (l θ : ℝ) (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) :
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
    exact (PParabolic.Examples.sodaCan_geometry_all_parameters
      hn l 1 hl (by norm_num)).2.2.2.2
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
  have hunit := critical_regular_unit hn p hp hnp l hl hlp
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
  have htarget : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θθ ξθ :=
    hregularθ hfrontθ
  exact (PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn p Θθ ξθ).mp htarget

/-- v1 Theorem 4.2: at `p = n > 2`, every cusp with `0 < l < p` has a
regular origin, at each positive height. -/
theorem critical_below_regular {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val = (n : ℝ))
    (l θ : ℝ) (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ hl hθ).2.2.2.2⟩ := by
  apply critical_regular_all_heights hn p hp ?_ l θ hl hlp hθ
  exact_mod_cast hpn.symm


end

end CriticalDimension

end PParabolic.Examples.SodaCan

end
