/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Operator.PositiveRadiusRadialResidual
public import PParabolic.Examples.SodaCan.Geometry
public import PParabolic.Supersolutions.Comparison.ContinuousWeakBoxComparison
public import PParabolic.Equation.Analysis.SpaceTimeDilation
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! The traditional power barrier from arXiv:2610.06497v1, main.tex:688-735.

The power differentiation lemmas are adapted from donor commit
e0a0e55b3934b70929110985784dc407477af8d3,
formal/SodaCan/PowerProfile.lean: power_derivative_quotient and
twoPower_second. The exponent and profile blocks, including
alpha_properties, radial_derivative, radial_second, and
profile_continuous, are adapted from
formal/SodaCan/Traditional/Profile.lean. The barrier uses the
source's exact factor 1-eta(-t)/r^l. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace PParabolic.Examples.SodaCan.Traditional

/-- The source exponent, chosen strictly above both thresholds. -/
def alpha (p l : ℝ) : ℝ := l + 2 + p / (p - 2)

/-- The fixed source parameter in (0,1). -/
def eta : ℝ := 1 / 2

/-- A bound for the second radial derivative factor. -/
def K (l a : ℝ) : ℝ := a * (a - 1) + eta * (a - l) * (a - l - 1)

/-- The coefficient in the radial p-Laplacian estimate. -/
def M (n : ℕ) (p l a : ℝ) : ℝ :=
  a ^ (p - 2) * ((p - 1) * K l a + ((n : ℝ) - 1) * a)

/-- Small amplitude balancing the residual estimate. -/
def amplitude (n : ℕ) (p l a : ℝ) : ℝ :=
  (eta / M n p l a) ^ (1 / (p - 2))

/-- The radial formula with its continuous value on the spatial axis. -/
def radial (C a l : ℝ) (r t : ℝ) : ℝ :=
  C * r ^ a + (C * eta * t) * r ^ (a - l)

/-- The space-time traditional profile. -/
def profile {n : ℕ} (C a l : ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  radial C a l (PParabolic.spatialLength z.1) z.2

theorem alpha_properties {p l : ℝ} (hp : 2 < p) (hl : 0 < l) :
    l < alpha p l ∧ (p - l) / (p - 2) < alpha p l ∧
      0 < alpha p l * (p - 2) + l - p := by
  have hp2 : 0 < p - 2 := by linarith
  have hbeta : alpha p l * (p - 2) + l - p =
      l * (p - 1) + 2 * (p - 2) := by
    dsimp [alpha]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp [alpha]
    have hratio : 0 < p / (p - 2) := div_pos (by linarith) hp2
    linarith
  · dsimp [alpha]
    have hdiff : p / (p - 2) - (p - l) / (p - 2) = l / (p - 2) := by
      field_simp [ne_of_gt hp2]
      ring
    have hpos : 0 < l / (p - 2) := div_pos hl hp2
    linarith
  · have hp1 : 0 < p - 1 := by linarith
    rw [hbeta]
    positivity

theorem alpha_gt_two {p l : ℝ} (hp : 2 < p) (hl : 0 < l) :
    2 < alpha p l := by
  dsimp [alpha]
  have hratio : 0 < p / (p - 2) := div_pos (by linarith) (by linarith)
  linarith

theorem coefficient_properties {n : ℕ} {p l a : ℝ}
    (hn : 2 ≤ n) (hp : 2 < p) (hl : 0 < l) (ha : (p - l) / (p - 2) < a)
    (h2 : 2 < a - l) :
    0 < K l a ∧ 0 < M n p l a ∧ 0 < amplitude n p l a ∧
      M n p l a * amplitude n p l a ^ (p - 2) = eta := by
  have hp2 : 0 < p - 2 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by
    have hn' : 1 < n := by omega
    have hn'' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn'
    linarith
  have hal : 0 < a - l := by linarith
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hal1 : 0 < a - l - 1 := by linarith
  have heta : 0 < eta := by norm_num [eta]
  have hK : 0 < K l a := by
    dsimp [K, eta]
    positivity
  have hM : 0 < M n p l a := by
    dsimp [M]
    positivity
  have hC : 0 < amplitude n p l a := by
    dsimp [amplitude]
    exact Real.rpow_pos_of_pos (div_pos heta hM) _
  refine ⟨hK, hM, hC, ?_⟩
  dsimp [amplitude]
  rw [← Real.rpow_mul (by positivity : 0 ≤ eta / M n p l a)]
  have he : (1 / (p - 2)) * (p - 2) = 1 := by field_simp [ne_of_gt hp2]
  rw [he, Real.rpow_one]
  field_simp [ne_of_gt hM]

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
  have ha := (((power_derivative_quotient a hr).const_mul a).div (hasDerivAt_id r) hr.ne').const_mul C
  have hb := (((power_derivative_quotient b hr).const_mul b).div (hasDerivAt_id r) hr.ne').const_mul D
  have h := ha.add hb
  change HasDerivAt (fun s => C * (a * s ^ a / s) + D * (b * s ^ b / s)) _ r at h
  rw [he.deriv_eq, h.deriv]
  simp only [id_eq]
  field_simp

theorem radial_derivative (C a l : ℝ) {r t : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => radial C a l s t)
      ((a * (C * r ^ a) + (a - l) * (C * eta * t * r ^ (a - l))) / r) r := by
  convert! ((power_derivative_quotient a hr).const_mul C).add
    ((power_derivative_quotient (a - l) hr).const_mul (C * eta * t)) using 1
  ring

theorem radial_second (C a l : ℝ) {r t : ℝ} (hr : 0 < r) :
    deriv (deriv (fun s => radial C a l s t)) r =
      (a * (a - 1) * (C * r ^ a) +
        (a - l) * (a - l - 1) * (C * eta * t * r ^ (a - l))) / r ^ 2 := by
  exact twoPower_second C (C * eta * t) a (a - l) hr

theorem radial_time (C a l r : ℝ) (t : ℝ) :
    HasDerivAt (fun s => radial C a l r s) (C * eta * r ^ (a - l)) t := by
  convert! (((hasDerivAt_id t).const_mul (C * eta)).mul_const (r ^ (a - l))).add_const
    (C * r ^ a) using 1
  · funext x
    simp only [radial, id_eq]
    ring
  · simp



/-- The extension is continuous through the spatial axis. -/
theorem profile_continuous {n : ℕ} {C a l : ℝ} (ha : 0 < a) (hal : 0 < a - l) :
    Continuous (profile (n := n) C a l) := by
  have hr : Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) := by
    have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hlen.comp continuous_fst
  have hpow1 : Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength z.1 ^ a) :=
    (Real.continuous_rpow_const ha.le).comp hr
  have hpow2 : Continuous (fun z : PParabolic.Space n × ℝ =>
      PParabolic.spatialLength z.1 ^ (a - l)) :=
    (Real.continuous_rpow_const hal.le).comp hr
  have hprof : profile (n := n) C a l =
      (fun z : PParabolic.Space n × ℝ =>
        C * PParabolic.spatialLength z.1 ^ a +
          (C * eta * z.2) * PParabolic.spatialLength z.1 ^ (a - l)) := rfl
  rw [hprof]
  exact (continuous_const.mul hpow1).add
    ((continuous_const.mul continuous_snd).mul hpow2)

/-- The radial formula is smooth to second order at a positive radius. -/
theorem radial_contDiffAt_two (C a l t : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (fun s => radial C a l s t) r := by
  have hpow1 : ContDiffAt ℝ 2 (fun s : ℝ => s ^ a) r :=
    Real.contDiffAt_rpow_const (n := 2) (Or.inl hr.ne')
  have hpow2 : ContDiffAt ℝ 2 (fun s : ℝ => s ^ (a - l)) r :=
    Real.contDiffAt_rpow_const (n := 2) (Or.inl hr.ne')
  change ContDiffAt ℝ 2
    (fun s => C * s ^ a + (C * eta * t) * s ^ (a - l)) r
  exact (contDiffAt_const.mul hpow1).add (contDiffAt_const.mul hpow2)

/-- The joint profile is smooth near every point off the spatial axis. -/
theorem profile_contDiffAt_two {n : ℕ} (C a l : ℝ)
    {z : PParabolic.Space n × ℝ} (hr : 0 < PParabolic.spatialLength z.1) :
    ContDiffAt ℝ 2 (profile (n := n) C a l) z := by
  have hxv : PParabolic.HilbertVec.ofVec z.1 ≠ 0 := by
    intro h
    have hz : PParabolic.spatialLength z.1 = 0 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, h, norm_zero]
    exact hr.ne' hz
  have hvec : ContDiffAt ℝ 2
      (fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec y.1) z :=
    ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
  have hlen : ContDiffAt ℝ 2
      (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) z := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hvec.norm ℝ hxv
  have hpow1 : ContDiffAt ℝ 2
      (fun y => PParabolic.spatialLength y.1 ^ a) z :=
    hlen.rpow_const_of_ne (p := a) hr.ne'
  have hpow2 : ContDiffAt ℝ 2
      (fun y => PParabolic.spatialLength y.1 ^ (a - l)) z :=
    hlen.rpow_const_of_ne (p := a - l) hr.ne'
  have hprof : profile (n := n) C a l =
      (fun y : PParabolic.Space n × ℝ =>
        C * PParabolic.spatialLength y.1 ^ a +
          (C * eta * y.2) * PParabolic.spatialLength y.1 ^ (a - l)) := rfl
  rw [hprof]
  exact (contDiffAt_const.mul hpow1).add
    ((contDiffAt_const.mul contDiffAt_snd).mul hpow2)

/-- On the unit cusp, the source profile lies strictly between its two
radial powers. -/
theorem profile_two_sided {n : ℕ} {C a l : ℝ} (hC : 0 < C)
    (hl : 0 < l) (hal : l < a) {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    C * (1 - eta) * PParabolic.spatialLength z.1 ^ a <
        profile C a l z ∧
      profile C a l z < C * PParabolic.spatialLength z.1 ^ a := by
  rcases hz with ⟨ht0, htcusp, _⟩
  let r := PParabolic.spatialLength z.1
  have hr : 0 < r := by
    by_contra h
    have hr0 : r = 0 := le_antisymm (le_of_not_gt h) (Real.sqrt_nonneg _)
    have htcuspR : -z.2 < r ^ l := by simpa [r] using htcusp
    rw [hr0, Real.zero_rpow (ne_of_gt hl)] at htcuspR
    linarith
  have hy : 0 < -z.2 / r ^ l ∧ -z.2 / r ^ l < 1 := by
    constructor
    · exact div_pos (by linarith) (Real.rpow_pos_of_pos hr _)
    · apply (div_lt_one (Real.rpow_pos_of_pos hr _)).2
      simpa [r] using htcusp
  have hpow : r ^ l * r ^ (a - l) = r ^ a := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hterm : 0 < C * eta * (-z.2) * r ^ (a - l) ∧
      C * eta * (-z.2) * r ^ (a - l) < C * eta * r ^ a := by
    have heta : 0 < eta := by norm_num [eta]
    have hminus : 0 < -z.2 := by linarith
    have hpowPos : 0 < r ^ (a - l) := Real.rpow_pos_of_pos hr _
    constructor
    · positivity
    · have htr : -z.2 < r ^ l := by simpa [r] using htcusp
      have hmul := mul_lt_mul_of_pos_right htr hpowPos
      rw [hpow] at hmul
      have hscale := mul_lt_mul_of_pos_left hmul (mul_pos hC heta)
      nlinarith
  have hrepr : profile C a l z =
      C * r ^ a - C * eta * (-z.2) * r ^ (a - l) := by
    simp [profile, radial, r]
  rw [hrepr]
  constructor
  · have heta : 0 < eta ∧ eta < 1 := by norm_num [eta]
    nlinarith [hterm.2]
  · exact sub_lt_self _ hterm.1



/-- The radial derivative bounds used in the source p-Laplacian estimate. -/
theorem derivative_bounds {C a l r t : ℝ} (hC : 0 < C) (hl : 0 < l)
    (hal : l < a) (h2 : 2 < a - l) (hr : 0 < r) (ht : 0 ≤ -t) (htr : -t ≤ r ^ l) :
    let R := C * r ^ a
    let T := C * eta * (-t) * r ^ (a - l)
    0 < a * R - (a - l) * T ∧ a * R - (a - l) * T ≤ a * R ∧
      |a * (a - 1) * R - (a - l) * (a - l - 1) * T| ≤ K l a * R := by
  let R := C * r ^ a
  let T := C * eta * (-t) * r ^ (a - l)
  have heta0 : 0 < eta := by norm_num [eta]
  have heta1 : eta < 1 := by norm_num [eta]
  have hpow : r ^ l * r ^ (a - l) = r ^ a := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hR : 0 < R := by dsimp [R]; positivity
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hTbound : T ≤ eta * R := by
    have hm := mul_le_mul_of_nonneg_right htr
      (Real.rpow_nonneg hr.le (a - l))
    rw [hpow] at hm
    dsimp [T, R]
    nlinarith [mul_le_mul_of_nonneg_left hm (mul_nonneg hC.le heta0.le)]
  have hA : 0 < a := by linarith
  have hA1 : 0 < a - 1 := by linarith
  have hAl : 0 < a - l := by linarith
  have hAl1 : 0 < a - l - 1 := by linarith
  have hBpos : 0 < a * R - (a - l) * T := by
    have hcoef : 0 < a - (a - l) * eta := by nlinarith
    nlinarith
  have hBupper : a * R - (a - l) * T ≤ a * R := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hAl)) hT0]
  have hq : 0 ≤ (a - l) * (a - l - 1) := by positivity
  have hSupper :
      a * (a - 1) * R - (a - l) * (a - l - 1) * T ≤
        K l a * R := by
    have hcoeff : 0 ≤ (a - l) * (a - l - 1) * T := mul_nonneg hq hT0
    have hetaR : 0 ≤ eta * (a - l) * (a - l - 1) * R := by positivity
    dsimp [K]
    nlinarith
  have hSlower :
      -K l a * R ≤ a * (a - 1) * R - (a - l) * (a - l - 1) * T := by
    have hqt := mul_le_mul_of_nonneg_left hTbound hq
    have haaR : 0 ≤ a * (a - 1) * R := by positivity
    dsimp [K, eta]
    nlinarith
  refine ⟨hBpos, hBupper, ?_⟩
  rw [abs_le]
  simpa [R, T] using And.intro hSlower hSupper

private theorem contDiffAt_testSpatialGradient {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} {z : PParabolic.Space n × ℝ}
    (hf : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z := by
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
    (C a l : ℝ) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) C a l) (x, t) =
      PParabolic.Equation.Internal.radialSliceGradient
        (fun r => radial C a l r t) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (profile (n := n) C a l) (x, t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ
      (fun y : PParabolic.Space n => radial C a l (PParabolic.spatialLength y) t)
      x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hF := (profile_contDiffAt_two (n := n) C a l (z := (x, t)) hr).differentiableAt (by norm_num)
  rw [show (fun y : PParabolic.Space n =>
      radial C a l (PParabolic.spatialLength y) t) =
        (profile (n := n) C a l) ∘ e from rfl]
  rw [fderiv_comp x hF he.differentiableAt]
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
      PParabolic.Equation.spatialDivergence
        (fun y : PParabolic.Space n => F (y, t)) x := by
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



private theorem testTimeDerivative_profile {n : ℕ} (C a l : ℝ)
    {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (profile (n := n) C a l) (x, t) =
        C * eta * PParabolic.spatialLength x ^ (a - l) := by
  change fderiv ℝ (profile (n := n) C a l) (x, t) (0, 1) = _
  let e : ℝ → PParabolic.Space n × ℝ := fun s => (x, s)
  have he : HasDerivAt e (0, 1) t := by
    simpa [e] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hregular : ContDiffAt ℝ 2
      (profile (n := n) C a l) (x, t) :=
    profile_contDiffAt_two (n := n) C a l (z := (x, t)) hr
  have hprof : DifferentiableAt ℝ (profile (n := n) C a l) (x, t) :=
    hregular.differentiableAt (by norm_num)
  have hcomp := hprof.hasFDerivAt.comp_hasDerivAt t he
  have hslice : (fun s => profile (n := n) C a l (x, s)) =
      (fun s => radial C a l (PParabolic.spatialLength x) s) := by
    funext s
    rfl
  have hcompDeriv :
      deriv (fun s => profile (n := n) C a l (x, s)) t =
        fderiv ℝ (profile (n := n) C a l) (x, t) (0, 1) := by
    exact hcomp.deriv
  calc
    fderiv ℝ (profile (n := n) C a l) (x, t) (0, 1) =
        deriv (fun s => profile (n := n) C a l (x, s)) t :=
      hcompDeriv.symm
    _ = C * eta * PParabolic.spatialLength x ^ (a - l) := by
      rw [hslice]
      exact (radial_time C a l (PParabolic.spatialLength x) t).deriv




private theorem profile_flux_divergence_eq_radial {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (C a l : ℝ) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (profile (n := n) C a l) y)) (x, t) =
    PParabolic.Equation.spatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.Internal.radialSliceGradient
          (fun r => radial C a l r t) y)) x := by
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux p
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) C a l) y)
  have hprof : ContDiffAt ℝ 2 (profile (n := n) C a l) (x, t) :=
    profile_contDiffAt_two (n := n) C a l (z := (x, t)) hr
  have hgrad : ContDiffAt ℝ 1
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (profile (n := n) C a l)) (x, t) :=
    contDiffAt_testSpatialGradient hprof
  have hF : ContDiffAt ℝ 1 F (x, t) := by
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux p ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (profile (n := n) C a l)) (x, t)
    exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp).contDiffAt
      |>.comp (x, t) hgrad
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
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => radial C a l r t) y) i) := by
    filter_upwards [hnear] with y hy
    simp only [F]
    rw [testSpatialGradient_profile_eq_radial C a l hy]
  have hslice :
      PParabolic.Equation.spatialDivergence (fun y => F (y, t)) x =
        PParabolic.Equation.spatialDivergence
          (fun y => PParabolic.Equation.pFlux p
            (PParabolic.Equation.Internal.radialSliceGradient
              (fun r => radial C a l r t) y)) x := by
    unfold PParabolic.Equation.spatialDivergence
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i))
      (hcoordinate i).fderiv_eq
  change PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x, t) = _
  rw [hjoint]
  exact hslice




/-- The source radial residual is nonnegative for the selected exponent and
small amplitude. -/
theorem profile_residual {n : ℕ} (hn : 2 ≤ n) {p l : ℝ}
    (hp : 2 < p) (hl : 0 < l)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l 1) :
    0 ≤ PParabolic.Equation.classicalResidual
      (p := ⟨p, by linarith⟩)
      (profile (n := n) (amplitude n p l (alpha p l)) (alpha p l) l) z := by
  let a := alpha p l
  let C := amplitude n p l a
  let r := PParabolic.spatialLength z.1
  let R := C * r ^ a
  let T := C * eta * (-z.2) * r ^ (a - l)
  let B := a * R - (a - l) * T
  let S := a * (a - 1) * R - (a - l) * (a - l - 1) * T
  let Q := (p - 1) * K l a + ((n : ℝ) - 1) * a
  let H := (p - 1) * S + ((n : ℝ) - 1) * B
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  obtain ⟨hal, haThreshold, hE⟩ := alpha_properties hp hl
  have h2 : 2 < a - l := by
    dsimp [a, alpha]
    have hpos : 0 < p / (p - 2) := div_pos (by linarith) hp2
    linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hK, hM, hC, hbal⟩ :=
    coefficient_properties (n := n) hn hp hl haThreshold h2
  change 0 < C at hC
  change M n p l a * C ^ (p - 2) = eta at hbal
  rcases hz with ⟨ht0, htcusp, htop⟩
  have hr : 0 < r := by
    by_contra hnot
    have hr0 : r = 0 := le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
    have htcuspR : -z.2 < r ^ l := by simpa [r] using htcusp
    rw [hr0, Real.zero_rpow (ne_of_gt hl)] at htcuspR
    linarith
  have hpowerlt : r ^ l < 1 := by simpa [r] using htop
  have hr1 : r ≤ 1 := by
    by_contra hnot
    have hrgt : 1 < r := lt_of_not_ge hnot
    have hpow : 1 ≤ r ^ l := Real.one_le_rpow (le_of_lt hrgt) hl.le
    linarith
  have ht : -z.2 ≤ r ^ l := by
    have htcuspR : -z.2 < r ^ l := by simpa [r] using htcusp
    exact htcuspR.le
  have hn1 : 0 ≤ (n : ℝ) - 1 := by
    have hnNat : 1 ≤ n := by omega
    have hnReal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnNat
    linarith
  have hR : 0 < R := by dsimp [R, C]; positivity
  obtain ⟨hBposRaw, hBupperRaw, hSabsRaw⟩ :=
    derivative_bounds hC hl hal h2 hr ht0.le ht
  have hB : 0 < B ∧ B ≤ a * R := by
    simpa [B, R, T] using And.intro hBposRaw hBupperRaw
  have hBpos : 0 < B := hB.1
  have hBupper : B ≤ a * R := hB.2
  have hSabs : |S| ≤ K l a * R := by simpa [S, R, T] using hSabsRaw
  have hSupper : S ≤ K l a * R := by
    have h := (abs_le.mp hSabs).2
    simpa [S, R] using h
  have hH : H ≤ Q * R := by
    have h1 := mul_le_mul_of_nonneg_left hSupper hp1.le
    have h2' := mul_le_mul_of_nonneg_left hBupper hn1
    dsimp [H, Q]
    nlinarith
  have hd : HasDerivAt (fun s => radial C a l s z.2) (B / r) r := by
    convert radial_derivative C a l (r := r) (t := z.2) hr using 1 <;>
      dsimp [B, R, T] <;> ring
  have hdd : deriv (deriv (fun s => radial C a l s z.2)) r = S / r ^ 2 := by
    rw [radial_second C a l (r := r) (t := z.2) hr]
    dsimp [S, R, T]
    ring
  have hradCD : ContDiffAt ℝ 2 (fun s => radial C a l s z.2) r :=
    radial_contDiffAt_two C a l z.2 hr
  have hrad1 : ContDiffAt ℝ 1 (fun s => radial C a l s z.2) r :=
    hradCD.of_le (by norm_num)
  have hradDeriv : ContDiffAt ℝ 1 (deriv (fun s => radial C a l s z.2)) r :=
    hradCD.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have h2deriv : HasDerivAt (deriv (fun s => radial C a l s z.2))
      (deriv (deriv (fun s => radial C a l s z.2)) r) r :=
    (hradDeriv.differentiableAt (by norm_num)).hasDerivAt
  have hf' : deriv (fun s => radial C a l s z.2) r ≠ 0 := by
    rw [hd.deriv]
    exact (div_pos hBpos hr).ne'
  have hraddiv := PParabolic.Equation.spatialDivergence_pFlux_radial_local
    (p := ⟨p, by linarith⟩) hrad1 hr h2deriv hf'
  have hbracket :
      (p - 1) * deriv (deriv (fun s => radial C a l s z.2)) r +
          ((n : ℝ) - 1) * deriv (fun s => radial C a l s z.2) r / r =
        H / r ^ 2 := by
    rw [hd.deriv, hdd]
    dsimp [H, S, B, R, T]
    field_simp [ne_of_gt hr]
  have hfactor :
      (B / r) ^ (p - 2) / r ^ 2 = r ^ (-p) * B ^ (p - 2) := by
    rw [Real.div_rpow hBpos.le hr.le]
    rw [show r ^ (2 : ℕ) = r ^ (2 : ℝ) by norm_num]
    rw [div_div, ← Real.rpow_add hr]
    have he : (p - 2) + 2 = p := by ring
    rw [he, Real.rpow_neg hr.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hr p)]
  have hradlap :
      PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux ⟨p, by linarith⟩
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun s => radial C a l s z.2) y)) z.1 =
        r ^ (-p) * B ^ (p - 2) * H := by
    calc
      _ = |deriv (fun s => radial C a l s z.2) r| ^ (p - 2) *
          ((p - 1) * deriv (deriv (fun s => radial C a l s z.2)) r +
            ((n : ℝ) - 1) * deriv (fun s => radial C a l s z.2) r / r) := by
        simpa [r] using hraddiv
      _ = |B / r| ^ (p - 2) * (H / r ^ 2) := by
        rw [hbracket, hd.deriv]
      _ = (B / r) ^ (p - 2) / r ^ 2 * H := by
        rw [abs_of_pos (div_pos hBpos hr)]
        ring
      _ = r ^ (-p) * B ^ (p - 2) * H := by rw [hfactor]
  have hprofdiv :
      PParabolic.Equation.Internal.spaceTimeSpatialDivergence
        (fun y => PParabolic.Equation.pFlux ⟨p, by linarith⟩
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (profile (n := n) C a l) y)) z =
        r ^ (-p) * B ^ (p - 2) * H := by
    rw [profile_flux_divergence_eq_radial (p := ⟨p, by linarith⟩)
      (hp := by linarith) C a l hr]
    exact hradlap
  have htime := testTimeDerivative_profile C a l (x := z.1) (t := z.2) hr
  have hlapbound :
      r ^ (-p) * B ^ (p - 2) * H ≤
        r ^ (-p) * (a * R) ^ (p - 2) * (Q * R) := by
    have hBpow := Real.rpow_le_rpow hBpos.le hBupper (by linarith : 0 ≤ p - 2)
    have hrneg : 0 ≤ r ^ (-p) := Real.rpow_nonneg hr.le _
    have hQ : 0 ≤ Q * R := by
      dsimp [Q, K, eta]
      positivity
    calc
      r ^ (-p) * B ^ (p - 2) * H ≤
          r ^ (-p) * B ^ (p - 2) * (Q * R) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg hrneg
          (Real.rpow_nonneg hBpos.le _))
      _ ≤ r ^ (-p) * (a * R) ^ (p - 2) * (Q * R) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBpow hrneg) hQ
  have halg :
      r ^ (-p) * (a * R) ^ (p - 2) * (Q * R) =
        eta * C * r ^ (a * (p - 1) - p) := by
    calc
      _ = Q * r ^ (-p) * (a * R) ^ (p - 2) * R := by
        dsimp [R]
        ring
      _ = a ^ (p - 2) * Q * C ^ (p - 2) * C *
            (r ^ (-p) * r ^ (a * (p - 2)) * r ^ a) := by
        dsimp [R]
        rw [Real.mul_rpow ha0.le
            (mul_nonneg hC.le (Real.rpow_nonneg hr.le _)),
          Real.mul_rpow hC.le (Real.rpow_nonneg hr.le _),
          ← Real.rpow_mul hr.le]
        ring
      _ = M n p l a * C ^ (p - 2) * C *
            r ^ (a * (p - 1) - p) := by
        have he : r ^ (-p) * r ^ (a * (p - 2)) * r ^ a =
            r ^ (a * (p - 1) - p) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]
          congr 1
          ring
        rw [he]
        dsimp [M, Q]
      _ = eta * C * r ^ (a * (p - 1) - p) := by rw [hbal]
  have hrpow : r ^ (a * (p - 1) - p) ≤ r ^ (a - l) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by nlinarith only [hE])
  have hlapbound' :
      r ^ (-p) * B ^ (p - 2) * H ≤
        eta * C * r ^ (a * (p - 1) - p) := hlapbound.trans_eq halg
  have htail :
      eta * C * r ^ (a * (p - 1) - p) ≤ C * eta * r ^ (a - l) := by
    calc
      eta * C * r ^ (a * (p - 1) - p) = C * eta * r ^ (a * (p - 1) - p) := by ring
      _ ≤ C * eta * r ^ (a - l) := by
        apply mul_le_mul_of_nonneg_left hrpow
        exact mul_nonneg hC.le (by norm_num [eta])
  have hres :
      0 ≤ C * eta * r ^ (a - l) -
        r ^ (-p) * B ^ (p - 2) * H :=
    sub_nonneg.mpr (hlapbound'.trans htail)
  have htimeZ :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (profile (n := n) C a l) z = C * eta * r ^ (a - l) := by
    cases z with
    | mk x t =>
      simpa [r] using
        (testTimeDerivative_profile C a l (x := x) (t := t) hr)
  change 0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (profile (n := n) C a l) z -
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux ⟨p, by linarith⟩
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (profile (n := n) C a l) y)) z
  rw [htimeZ, hprofdiv]
  exact hres


/-- The source profile is a traditional barrier for the unit-height cusp. -/
theorem unit_barrier {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (l : ℝ) (hl : 0 < l) :
    ∃ h0 : (0 : PParabolic.Space n × ℝ) ∈
        frontier (PParabolic.Examples.cuspDomain (n := n) l 1),
      PParabolic.IsTraditionalBarrier p
        (PParabolic.Examples.cuspDomain (n := n) l 1) ⟨0, h0⟩
        (fun z => (profile (n := n)
          (amplitude n p.val l (alpha p.val l)) (alpha p.val l) l z : EReal)) := by
  let Θ := PParabolic.Examples.cuspDomain (n := n) l 1
  let a := alpha p.val l
  let C := amplitude n p.val l a
  let f := profile (n := n) C a l
  have haProps := alpha_properties hp hl
  have ha : 0 < a := by
    dsimp [a]
    have h := alpha_gt_two hp hl
    linarith
  have hal : 0 < a - l := by
    dsimp [a]
    exact sub_pos.mpr haProps.1
  have hCProps := coefficient_properties (n := n) (p := p.val) (l := l)
    (a := a) hn hp hl haProps.2.1 (by
      have hratio : 0 < p.val / (p.val - 2) := div_pos (by linarith) (by linarith)
      dsimp [a, alpha]
      linarith)
  have hC : 0 < C := by
    simpa [C] using hCProps.2.2.1
  have hcontinuous : Continuous f := by
    dsimp [f]
    exact profile_continuous ha hal
  obtain ⟨hopen, _, _, _hclosure, hfront⟩ :=
    PParabolic.Examples.sodaCan_geometry_all_parameters hn l 1 hl (by norm_num)
  have hradius_pos {y : PParabolic.Space n × ℝ} (hy : y ∈ Θ) :
      0 < PParabolic.spatialLength y.1 := by
    rcases hy with ⟨hy0, hyt, _⟩
    by_contra hnot
    have hr0 : PParabolic.spatialLength y.1 = 0 :=
      le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
    have hbound : -y.2 < PParabolic.spatialLength y.1 ^ l := by
      simpa [Θ, PParabolic.Examples.cuspDomain] using hyt
    rw [hr0, Real.zero_rpow (ne_of_gt hl)] at hbound
    linarith
  have hregular : ∀ y ∈ Θ, ContDiffAt ℝ 1 f y := by
    intro y hy
    exact (profile_contDiffAt_two (n := n) C a l (z := y)
      (hradius_pos hy)).of_le (by norm_num)
  have hflux : ∀ y ∈ Θ, ContDiffAt ℝ 1
      (fun z => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)) y := by
    intro y hy
    have hgrad := contDiffAt_testSpatialGradient
      (profile_contDiffAt_two (n := n) C a l (z := y) (hradius_pos hy))
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux p ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) y
    exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp).contDiffAt
      |>.comp y hgrad
  have hsign : ∀ᵐ y ∂volume.restrict Θ,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux p
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x, y.2)) i)
            y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hopen.measurableSet).2
    filter_upwards with y
    intro hy
    have hres := profile_residual hn hp hl hy
    rw [PParabolic.Equation.classicalResidual] at hres
    rw [spaceTimeSpatialDivergence_eq_slice_local (hflux y hy)] at hres
    simpa only [PParabolic.Equation.spatialDivergence] using hres
  have hweakWith := PParabolic.Equation.smooth_to_weak_supersolution
    p Θ hopen f hregular hflux hsign
  have hweak : PParabolic.IsWeakSupersolution p Θ f :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p Θ hopen f).mpr
      ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f, hweakWith⟩
  have hsuper :
      PParabolic.IsSuperparabolic p Θ (fun z => (f z : EReal)) :=
    PParabolic.Manuscript.SodaCan.Prerequisites.continuous_weak_supersolution_is_superparabolic
      hn p Θ hopen f hcontinuous.continuousOn hweak
  have hpositive : ∀ z ∈ Θ, 0 < (f z : EReal) := by
    intro z hz
    have hr := hradius_pos hz
    have htwosided := profile_two_sided hC hl haProps.1 hz
    have hpower : 0 < PParabolic.spatialLength z.1 ^ a :=
      Real.rpow_pos_of_pos hr a
    have hcoef : 0 < C * (1 - eta) := by
      apply mul_pos hC
      norm_num [eta]
    have hpos : 0 < f z := by
      dsimp [f] at htwosided ⊢
      exact lt_trans (mul_pos hcoef hpower) htwosided.1
    exact EReal.coe_pos.mpr hpos
  have hzeroReal : Tendsto f (𝓝[Θ] (0 : PParabolic.Space n × ℝ)) (𝓝 0) := by
    have hrad : Continuous
        (fun z : PParabolic.Space n × ℝ => PParabolic.spatialLength z.1) :=
      PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
    have hupper : Tendsto
        (fun z : PParabolic.Space n × ℝ => C * PParabolic.spatialLength z.1 ^ a)
        (𝓝[Θ] (0 : PParabolic.Space n × ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun z : PParabolic.Space n × ℝ =>
          C * PParabolic.spatialLength z.1 ^ a) :=
        continuous_const.mul ((Real.continuous_rpow_const ha.le).comp hrad)
      have hlen : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        simp
      have h := hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[Θ] (0 : PParabolic.Space n × ℝ) ≤
          𝓝 (0 : PParabolic.Space n × ℝ))
      simpa [hlen, Real.zero_rpow (ne_of_gt ha)] using h
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (EReal.coe_pos.mp (hpositive z hz)).le
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have htwosided := profile_two_sided hC hl haProps.1 hz
      change f z ≤ C * PParabolic.spatialLength z.1 ^ a
      exact htwosided.2.le
    · exact hupper
  have hzero :
      Tendsto (fun z => (f z : EReal))
        (𝓝[Θ] (0 : PParabolic.Space n × ℝ)) (𝓝 0) :=
    EReal.tendsto_coe.mpr hzeroReal
  have hother : ∀ ξ ∈ frontier Θ, ξ ≠ (0 : PParabolic.Space n × ℝ) →
      0 < Filter.liminf (fun z => (f z : EReal)) (𝓝[Θ] ξ) := by
    intro ξ hξ hξne
    have hfaces :=
      PParabolic.Examples.cuspDomain_frontier_faces_all_parameters
        hn l 1 hl (by norm_num) ξ hξ
    have hr : 0 < PParabolic.spatialLength ξ.1 := by
      by_contra hnot
      have hr0 : PParabolic.spatialLength ξ.1 = 0 :=
        le_antisymm (le_of_not_gt hnot) (Real.sqrt_nonneg _)
      have hξ0 : ξ = 0 := hfaces.2 hr0
      exact hξne hξ0
    let g : PParabolic.Space n × ℝ → ℝ := fun z =>
      C * (1 - eta) * PParabolic.spatialLength z.1 ^ a
    have hg : Continuous g := by
      dsimp [g]
      exact continuous_const.mul ((Real.continuous_rpow_const ha.le).comp
        (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst))
    have hgTendsto : Tendsto g (𝓝[Θ] ξ) (𝓝 (g ξ)) :=
      hg.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[Θ] ξ ≤ 𝓝 ξ)
    have hvalue : 0 < g ξ := by
      dsimp [g]
      have hpower : 0 < PParabolic.spatialLength ξ.1 ^ a :=
        Real.rpow_pos_of_pos hr a
      have hcoef : 0 < C * (1 - eta) := by
        apply mul_pos hC
        norm_num [eta]
      exact mul_pos hcoef hpower
    have hgLower : ∀ᶠ z in 𝓝[Θ] ξ, g ξ / 2 < g z :=
      hgTendsto.eventually (Ioi_mem_nhds (by linarith))
    have hprofileLower : ∀ᶠ z in 𝓝[Θ] ξ, g ξ / 2 < f z := by
      filter_upwards [self_mem_nhdsWithin, hgLower] with z hz hgz
      have htwosided := profile_two_sided hC hl haProps.1 hz
      have hbound : g z < f z := by
        simpa [g, f] using htwosided.1
      exact hgz.trans hbound
    have hnebot : NeBot (𝓝[Θ] ξ) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hξ)
    let c : ℝ := g ξ / 2
    have hc : 0 < c := by dsimp [c]; linarith
    have hErealLower : ∀ᶠ z in 𝓝[Θ] ξ, (c : EReal) ≤ (f z : EReal) := by
      filter_upwards [hprofileLower] with z hz
      exact EReal.coe_le_coe (le_of_lt (by simpa [c] using hz))
    have hliminfLower : (c : EReal) ≤
        Filter.liminf (fun z => (f z : EReal)) (𝓝[Θ] ξ) := by
      letI := hnebot
      rw [← Filter.liminf_const (f := 𝓝[Θ] ξ) (b := (c : EReal))]
      exact Filter.liminf_le_liminf hErealLower
    exact lt_of_lt_of_le (EReal.coe_pos.mpr hc) hliminfLower
  refine ⟨hfront, ?_⟩
  exact ⟨hsuper, hpositive, hzero, hother⟩


end PParabolic.Examples.SodaCan.Traditional


open Lean Elab Command

elab "assert_sc1_traditional_module_axioms" : command => do
  let declarations := (← getEnv).constants.toList.filterMap fun (name, _) =>
    let s := name.toString
    if s.startsWith "PParabolic.Examples.SodaCan.Traditional." ||
        (s.startsWith "_private" && s.contains "SodaCan" && s.contains "Traditional") then
      some name
    else none
  let names := declarations.map Name.toString
  let required := [
    "PParabolic.Examples.SodaCan.Traditional.profile",
    "PParabolic.Examples.SodaCan.Traditional.profile_two_sided",
    "PParabolic.Examples.SodaCan.Traditional.profile_residual",
    "PParabolic.Examples.SodaCan.Traditional.unit_barrier"]
  for name in required do
    unless names.contains name do
      throwError m!"SC1 module axiom scan did not find {name}"
  let privateNames := names.filter (fun s =>
    s.startsWith "_private" && s.contains "SodaCan" && s.contains "Traditional")
  unless !privateNames.isEmpty do
    throwError "SC1 module axiom scan found no private helper declarations"
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in declarations do
    let axioms ← Lean.collectAxioms name
    let unexpected := axioms.toList.filter (fun ax => !permitted.contains ax)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on disallowed axioms: {unexpected}"
  logInfo m!"SC1 traditional module axiom allowlist passed for {declarations.length} declarations including {privateNames.length} private helpers"

assert_sc1_traditional_module_axioms
