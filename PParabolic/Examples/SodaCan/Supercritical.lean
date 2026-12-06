/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: Benny Avelin
-/

module

public import PParabolic.Examples.SodaCan.RegularityHeight
public import PParabolic.Examples.SodaCan.Geometry
public import PParabolic.Boundary.Regular.SodaCanBarrierFamily
public import PParabolic.Equation.Operator.PositiveRadiusRadialResidual
public import PParabolic.Supersolutions.Comparison.ContinuousWeakBoxComparison
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! BB26 Proposition 1.3: the direct profile and barrier proof cover every
positive cusp exponent and height in the supercritical range. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace PParabolic.Examples.SodaCan

namespace Supercritical

/-! The BB26 Proposition 1.3 construction is ported from
`formal/SodaCan/Background/Providers/KnownSupercritical.lean` at Soda-can
commit `e0a0e55b3934b70929110985784dc407477af8d3`. The definitions `alpha`,
`K`, `B`, `radial`, `member`, and `profile`, and the estimates `alpha_pos`,
`K_pos`, `p_gt_two`, and `amplitude_bound`, retain the corresponding donor
declarations. Donor `C` is renamed `amplitude`. Donor `profile_continuous` is
adapted to the PParabolic `spatialLength` API, and
`profile_smooth_on_positive_radius` is adapted as `profile_smooth`.

The donor radial calculus is carried into the candidate as follows:
`profile_radial_smooth` and the smoothness hypothesis supplied by donor
`radial_smooth` are re-established locally in `member_spatial_divergence`;
`profile_radial_derivative` and
the amplified `radial_derivative` give the candidate `radial_derivative`;
`profile_radial_second` and the amplified `radial_second` give the candidate
`radial_second`; and `radial_smooth_ambient` is adapted as `member_smooth`.
The positivity step from `radial_spatialDerivative_pos` is inlined in
`member_spatial_divergence`, while `radial_timeDerivative` is inlined in
`member_residual_nonnegative`. Donor `member_eq_amplification` is retained
under the same name. The power calculation `radial_power_shape`, coefficient
identity `radial_coefficient_identity`, and exponent estimate
`radial_exponent_neg` retain their donor arguments.

Donor `member_laplacian` is split between the native bridge
`member_flux_divergence_eq_radial` and the radial calculation
`member_spatial_divergence`; `amplified_residual` is adapted as
`member_residual_nonnegative`. The final
`knownSupercritical_proof` result is reconstructed as
`known_supercritical_regular` from the explicit PParabolic family and proved
bridges; no donor background theorem is assumed. The family-index, boundary
radius, and barrier-family declarations are the native assembly of that proof.
The test-gradient, space-time divergence, weak-supersolution, and barrier
bridges use proved PParabolic inputs. The consumed BB26 Proposition 1.3
citation is at arXiv:2610.06497v1, main.tex:2024–2025; it is not a v1
Theorem 4.3 application. -/

private noncomputable def alpha (n : ℕ) (p : ℝ) : ℝ :=
  (p - n) / (2 * (p - 1))

private noncomputable def K (n : ℕ) (p : ℝ) : ℝ := (p - n) / 2

private noncomputable def B (n : ℕ) (p : ℝ) : ℝ :=
  alpha n p ^ (p - 1) * K n p

private noncomputable def amplitude (n : ℕ) (p : ℝ) : ℝ :=
  max 1 (B n p ^ (-(1 / (p - 1))))

private noncomputable def radial (j : ℕ) (a c r t : ℝ) : ℝ :=
  ((j : ℝ) * c) * r ^ a - (j : ℝ) * t

private noncomputable def member {n : ℕ} (j : ℕ) (a c : ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  radial j a c (PParabolic.spatialLength z.1) z.2

private noncomputable def profile {n : ℕ} (a c : ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  c * PParabolic.spatialLength z.1 ^ a - z.2

private theorem alpha_pos {n : ℕ} {p : PParabolic.Exponent}
    (hpn : (n : ℝ) < p.val) : 0 < alpha n p.val := by
  have hp1 : 0 < p.val - 1 := by linarith [p.one_lt]
  unfold alpha
  exact div_pos (sub_pos.mpr hpn) (by positivity)

private theorem K_pos {n : ℕ} {p : PParabolic.Exponent}
    (hpn : (n : ℝ) < p.val) : 0 < K n p.val := by
  unfold K
  linarith

private theorem p_gt_two {n : ℕ} {p : PParabolic.Exponent}
    (hn : 2 ≤ n) (hpn : (n : ℝ) < p.val) : 2 < p.val := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private theorem amplitude_bound {n : ℕ} {p : PParabolic.Exponent}
    (hn : 2 ≤ n) (hpn : (n : ℝ) < p.val) :
    1 ≤ amplitude n p.val ∧
      1 ≤ amplitude n p.val ^ (p.val - 1) * B n p.val := by
  have ha := alpha_pos hpn
  have hK := K_pos hpn
  have hm : 1 < p.val - 1 := by linarith [p_gt_two hn hpn]
  have hB : 0 < B n p.val := by
    unfold B
    exact mul_pos (Real.rpow_pos_of_pos ha _) hK
  have hroot : 0 < B n p.val ^ (-(1 / (p.val - 1))) :=
    Real.rpow_pos_of_pos hB _
  refine ⟨le_max_left _ _, ?_⟩
  have hrootle : B n p.val ^ (-(1 / (p.val - 1))) ≤ amplitude n p.val :=
    le_max_right _ _
  have hmono :
      (B n p.val ^ (-(1 / (p.val - 1)))) ^ (p.val - 1) ≤
        amplitude n p.val ^ (p.val - 1) :=
    Real.rpow_le_rpow hroot.le hrootle (by linarith)
  have hroot_eq :
      (B n p.val ^ (-(1 / (p.val - 1)))) ^ (p.val - 1) =
        (B n p.val)⁻¹ := by
    calc
      _ = B n p.val ^ ((-(1 / (p.val - 1))) * (p.val - 1)) :=
        (Real.rpow_mul hB.le _ _).symm
      _ = B n p.val ^ (-1 : ℝ) := by congr 1 <;> field_simp
      _ = (B n p.val)⁻¹ := Real.rpow_neg_one _
  have hmul := mul_le_mul_of_nonneg_right (hroot_eq ▸ hmono) hB.le
  have hinv : (B n p.val)⁻¹ * B n p.val = 1 := by field_simp
  rw [hinv] at hmul
  exact hmul

private theorem profile_continuous {n : ℕ} {a c : ℝ} (ha : 0 ≤ a) :
    Continuous (profile (n := n) a c) := by
  unfold profile
  exact continuous_const.mul
    ((Real.continuous_rpow_const ha).comp
      (PParabolic.Analysis.continuous_spatialLength.comp continuous_fst)) |>.sub
        continuous_snd

private theorem profile_smooth {n : ℕ} {a c : ℝ}
    {z : PParabolic.Space n × ℝ} (hr : 0 < PParabolic.spatialLength z.1) :
    ContDiffAt ℝ 2 (profile (n := n) a c) z := by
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
  have hpow := hlen.rpow_const_of_ne (p := a) hr.ne'
  unfold profile
  exact (contDiffAt_const.mul hpow).sub contDiffAt_snd

private theorem member_smooth {n : ℕ} {j : ℕ} {a c : ℝ}
    {z : PParabolic.Space n × ℝ} (hr : 0 < PParabolic.spatialLength z.1) :
    ContDiffAt ℝ 2 (member (n := n) j a c) z := by
  have heq : member (n := n) j a c =
      fun z => (j : ℝ) * profile a c z := by
    funext z
    simp [member, radial, profile]
    ring
  rw [heq]
  exact contDiffAt_const.mul (profile_smooth (n := n) hr)

private theorem radial_derivative (j : ℕ) (a c t : ℝ) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (fun s => radial j a c s t)
      (((j : ℝ) * c) * a * r ^ (a - 1)) r := by
  have h := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hr.ne')).const_mul
    ((j : ℝ) * c)
  simpa [radial, mul_assoc] using h.sub_const ((j : ℝ) * t)

private theorem radial_second (j : ℕ) (a c t : ℝ) {r : ℝ}
    (hr : 0 < r) :
    deriv (deriv (fun s => radial j a c s t)) r =
      (((j : ℝ) * c) * a) * (a - 1) * r ^ (a - 2) := by
  have he : deriv (fun s => radial j a c s t) =ᶠ[𝓝 r]
      (fun s => (((j : ℝ) * c) * a) * s ^ (a - 1)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact (radial_derivative j a c t hs).deriv
  rw [he.deriv_eq,
    ((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hr.ne')).const_mul
      (((j : ℝ) * c) * a)).deriv]
  rw [show a - 1 - 1 = a - 2 by ring]
  ring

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

private theorem testSpatialGradient_member_eq_radial {n : ℕ}
    (j : ℕ) (a c : ℝ) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (member (n := n) j a c) (x, t) =
      PParabolic.Equation.Internal.radialSliceGradient
        (fun r => radial j a c r t) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (member (n := n) j a c) (x, t)
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    fderiv ℝ (fun y : PParabolic.Space n => radial j a c
      (PParabolic.spatialLength y) t) x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
  have he : HasFDerivAt e
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0) x := by
    simpa [e] using (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hf := (member_smooth (n := n) (j := j) (a := a) (c := c)
    (z := (x,t)) hr).differentiableAt (by norm_num)
  rw [show (fun y : PParabolic.Space n => radial j a c
      (PParabolic.spatialLength y) t) =
        (member (n := n) j a c) ∘ e from rfl]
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

private theorem member_flux_divergence_eq_radial {n : ℕ}
    (p : PParabolic.Exponent) (hp : 2 < p.val) {j : ℕ} {a c : ℝ}
    {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (member (n := n) j a c) y)) (x,t) =
      PParabolic.Equation.spatialDivergence
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => radial j a c r t) y)) x := by
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux p
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (member (n := n) j a c) y)
  have hprof : ContDiffAt ℝ 2 (member (n := n) j a c) (x,t) :=
    member_smooth (n := n) (j := j) (a := a) (c := c) (z := (x,t)) hr
  have hgrad := contDiffAt_testSpatialGradient hprof
  have hF : ContDiffAt ℝ 1 F (x,t) := by
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux p ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (member (n := n) j a c)) (x,t)
    exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p hp).contDiffAt
      |>.comp (x,t) hgrad
  have hjoint := spaceTimeSpatialDivergence_eq_slice_local hF
  have hlength : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength y) :=
    PParabolic.Analysis.continuous_spatialLength
  have hnear : ∀ᶠ y : PParabolic.Space n in 𝓝 x,
      0 < PParabolic.spatialLength y :=
    hlength.continuousAt.eventually (Ioi_mem_nhds hr)
  have hcoordinate (i : Fin n) :
      (fun y : PParabolic.Space n => F (y,t) i) =ᶠ[𝓝 x]
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.Equation.Internal.radialSliceGradient
            (fun r => radial j a c r t) y) i) := by
    filter_upwards [hnear] with y hy
    simp only [F]
    rw [testSpatialGradient_member_eq_radial j a c hy]
  have hslice :
      PParabolic.Equation.spatialDivergence (fun y => F (y,t)) x =
        PParabolic.Equation.spatialDivergence
          (fun y => PParabolic.Equation.pFlux p
            (PParabolic.Equation.Internal.radialSliceGradient
              (fun r => radial j a c r t) y)) x := by
    unfold PParabolic.Equation.spatialDivergence
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ =>
      L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hcoordinate i).fderiv_eq
  change PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x,t) = _
  rw [hjoint]
  exact hslice

private theorem radial_coefficient_identity {n : ℕ} {p : PParabolic.Exponent} :
    (p.val - 1) * (alpha n p.val - 1) + ((n : ℝ) - 1) = -K n p.val := by
  have hp1 : p.val - 1 ≠ 0 := ne_of_gt (by linarith [p.one_lt])
  unfold alpha K
  field_simp
  ring

private theorem radial_exponent_neg {n : ℕ} {p : PParabolic.Exponent}
    (hpn : (n : ℝ) < p.val) :
    alpha n p.val * (p.val - 1) - p.val < 0 := by
  have hp1 : p.val - 1 ≠ 0 := ne_of_gt (by linarith [p.one_lt])
  unfold alpha
  field_simp
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

private theorem radial_power_shape {p a c r : ℝ} {j : ℕ}
    (hj : 0 < (j : ℝ)) (hc : 0 < c) (ha : 0 < a) (hr : 0 < r) :
    ((((j : ℝ) * c) * (a * r ^ a / r)) ^ (p - 1)) / r =
      (j : ℝ) ^ (p - 1) * c ^ (p - 1) * a ^ (p - 1) *
        r ^ (a * (p - 1) - p) := by
  have hv : ((j : ℝ) * c) * (a * r ^ a / r) =
      (j : ℝ) * c * a * r ^ (a - 1) := by
    calc
      _ = (j : ℝ) * c * a * (r ^ a / r) := by ring
      _ = (j : ℝ) * c * a * (r ^ a / r ^ (1 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hr a 1]
  have hjc : ((j : ℝ) * c) ^ (p - 1) =
      (j : ℝ) ^ (p - 1) * c ^ (p - 1) := Real.mul_rpow hj.le hc.le
  have hjca : (((j : ℝ) * c) * a) ^ (p - 1) =
      ((j : ℝ) * c) ^ (p - 1) * a ^ (p - 1) :=
    Real.mul_rpow (mul_nonneg hj.le hc.le) ha.le
  calc
    _ = (((j : ℝ) * c) * a * r ^ (a - 1)) ^ (p - 1) / r := by rw [hv]
    _ = (((j : ℝ) * c) * a) ^ (p - 1) *
        (r ^ (a - 1)) ^ (p - 1) / r := by
          rw [Real.mul_rpow (mul_nonneg (mul_nonneg hj.le hc.le) ha.le)
            (Real.rpow_nonneg hr.le _)]
    _ = (j : ℝ) ^ (p - 1) * c ^ (p - 1) * a ^ (p - 1) *
        r ^ ((a - 1) * (p - 1)) / r := by
          rw [hjca, hjc, ← Real.rpow_mul hr.le]
    _ = (j : ℝ) ^ (p - 1) * c ^ (p - 1) * a ^ (p - 1) *
        (r ^ ((a - 1) * (p - 1)) / r ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          ring
    _ = (j : ℝ) ^ (p - 1) * c ^ (p - 1) * a ^ (p - 1) *
        r ^ ((a - 1) * (p - 1) - 1) := by
          rw [← Real.rpow_sub hr]
    _ = _ := by congr 1 <;> ring

private theorem member_spatial_divergence {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) {j : ℕ} {a c : ℝ}
    (hj : 1 ≤ j) (ha : 0 < a) (hc : 0 < c)
    (haEq : a = alpha n p.val) {x : PParabolic.Space n} {t : ℝ}
    (hr : 0 < PParabolic.spatialLength x) :
    PParabolic.Equation.spatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.Internal.radialSliceGradient
          (fun r => radial j a c r t) y)) x =
      -((j : ℝ) ^ (p.val - 1) * c ^ (p.val - 1) * a ^ (p.val - 1) *
        K n p.val * PParabolic.spatialLength x ^
          (a * (p.val - 1) - p.val)) := by
  let r := PParabolic.spatialLength x
  let f : ℝ → ℝ := fun s => radial j a c s t
  let v : ℝ := ((j : ℝ) * c) * a * r ^ (a - 1)
  have hrne : r ≠ 0 := ne_of_gt hr
  have hf : ContDiffAt ℝ 1 f r := by
    change ContDiffAt ℝ 1 (fun s => ((j : ℝ) * c) * s ^ a - (j : ℝ) * t) r
    exact (contDiffAt_const.mul (Real.contDiffAt_rpow_const (n := 1) (Or.inl hr.ne'))).sub
      contDiffAt_const
  have hd := radial_derivative j a c t hr
  have hgrad : deriv f r = v := by
    rw [hd.deriv]
  have hv : 0 < deriv f r := by
    rw [hgrad]
    positivity
  have hsecond : deriv (deriv f) r =
      ((j : ℝ) * c) * a * (a - 1) * r ^ (a - 2) := by
    exact radial_second j a c t hr
  have hderivEvent : deriv f =ᶠ[𝓝 r]
      (fun s => ((j : ℝ) * c) * a * s ^ (a - 1)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact (radial_derivative j a c t hs).deriv
  have h2base : HasDerivAt (fun s => ((j : ℝ) * c) * a * s ^ (a - 1))
      (((j : ℝ) * c) * a * (a - 1) * r ^ (a - 2)) r := by
    simpa [mul_assoc, show a - 1 - 1 = a - 2 by ring] using
      ((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hr.ne')).const_mul
        (((j : ℝ) * c) * a))
  have h2' : HasDerivAt (deriv f)
      (((j : ℝ) * c) * a * (a - 1) * r ^ (a - 2)) r :=
    h2base.congr_of_eventuallyEq hderivEvent
  have h2 : HasDerivAt (deriv f) (deriv (deriv f) r) r := by
    simpa only [hsecond] using h2'
  have hdiv := PParabolic.Equation.spatialDivergence_pFlux_radial_local p hf hr h2
    (ne_of_gt hv)
  have hcoefBase := radial_coefficient_identity (n := n) (p := p)
  have hpow : r ^ (a - 1) / r = r ^ (a - 2) := by
    calc
      _ = r ^ (a - 1) / r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ ((a - 1) - 1) := by rw [← Real.rpow_sub hr]
      _ = _ := by congr 1 <;> ring
  have hsecond' : deriv (deriv f) r = v * (a - 1) / r := by
    rw [hsecond]
    dsimp [v]
    rw [← hpow]
    ring
  have hbracket : (p.val - 1) * (v * (a - 1) / r) +
      ((n : ℝ) - 1) * v / r = v / r * (-K n p.val) := by
    calc
      _ = v / r * ((p.val - 1) * (a - 1) + ((n : ℝ) - 1)) := by ring
      _ = _ := by rw [haEq, hcoefBase]
  have hvpos : 0 < v := by rw [← hgrad]; exact hv
  rw [hdiv, hsecond', hgrad, hbracket, abs_of_pos hvpos]
  have hvpow : v ^ (p.val - 2) * v = v ^ (p.val - 1) := by
    calc
      _ = v ^ (p.val - 2) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = v ^ ((p.val - 2) + 1) := (Real.rpow_add hvpos _ _).symm
      _ = _ := by rw [show (p.val - 2) + 1 = p.val - 1 by ring]
  have hshape := radial_power_shape (p := p.val) (a := a) (c := c)
    (r := r) (j := j) (by exact_mod_cast (show 0 < j by omega)) hc ha hr
  have hrshape : r ^ a / r = r ^ (a - 1) := by
    calc
      _ = r ^ a / r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (a - 1) := by rw [← Real.rpow_sub hr a 1]
  have hvshape : v = ((j : ℝ) * c) * (a * r ^ a / r) := by
    dsimp [v]
    rw [← hrshape]
    ring
  have hshape' : v ^ (p.val - 1) / r =
      (j : ℝ) ^ (p.val - 1) * c ^ (p.val - 1) * a ^ (p.val - 1) *
        r ^ (a * (p.val - 1) - p.val) := by
    rw [hvshape]
    exact hshape
  calc
    _ = -(v ^ (p.val - 2) * v / r * K n p.val) := by ring
    _ = -(v ^ (p.val - 1) / r * K n p.val) := by rw [hvpow]
    _ = _ := by rw [hshape']; dsimp [r]; ring

private theorem member_residual_nonnegative {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpn : (n : ℝ) < p.val)
    {l θ : ℝ} (hl : 0 < l) (hθ : 0 < θ) {j : ℕ} (hj : 1 ≤ j)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ PParabolic.Examples.cuspDomain (n := n) l θ) :
    0 ≤ PParabolic.Equation.classicalResidual p
      (member (n := n) j (alpha n p.val) (amplitude n p.val)) z := by
  have ha := alpha_pos hpn
  have hAmp := amplitude_bound hn hpn
  have hc : 0 < amplitude n p.val := lt_of_lt_of_le zero_lt_one hAmp.1
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters hn l θ hl hθ
  have hz' := hz
  rcases hz' with ⟨ht0, hcurve, _⟩
  have hrpos : 0 < PParabolic.spatialLength z.1 := by
    by_contra h
    have hrzero : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt h) (Real.sqrt_nonneg _)
    rw [hrzero, Real.zero_rpow (ne_of_gt hl)] at hcurve
    linarith
  have hr1 : PParabolic.spatialLength z.1 ≤ 1 := by
    have hclose : z ∈ closure (PParabolic.Examples.cuspDomain (n := n) l θ) :=
      subset_closure hz
    exact (hgeom.2.2.2.1 z hclose).2.2
  have htime : 0 ≤ -z.2 := ht0.le
  have hE := radial_exponent_neg hpn
  have hR : 1 ≤ PParabolic.spatialLength z.1 ^
      (alpha n p.val * (p.val - 1) - p.val) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hrpos hr1 hE.le
  have hjR : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hp1 : 1 ≤ p.val - 1 := by linarith [p_gt_two hn hpn]
  have hjpow : (j : ℝ) ≤ (j : ℝ) ^ (p.val - 1) := by
    calc
      (j : ℝ) = (j : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (j : ℝ) ^ (p.val - 1) := Real.rpow_le_rpow_of_exponent_le hjR hp1
  have hJ : 0 ≤ (j : ℝ) ^ (p.val - 1) := by positivity
  have hmid : (j : ℝ) ^ (p.val - 1) ≤
      (j : ℝ) ^ (p.val - 1) *
        (amplitude n p.val ^ (p.val - 1) * B n p.val) := by
    have hm := mul_le_mul_of_nonneg_left hAmp.2 hJ
    simpa only [mul_one] using hm
  have hbig : (j : ℝ) ≤ (j : ℝ) ^ (p.val - 1) *
      (amplitude n p.val ^ (p.val - 1) * B n p.val) *
        PParabolic.spatialLength z.1 ^
          (alpha n p.val * (p.val - 1) - p.val) := by
    calc
      _ ≤ (j : ℝ) ^ (p.val - 1) := hjpow
      _ ≤ _ := hmid
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hR (le_trans hJ hmid)
        simpa only [mul_one] using hm
  have hdiv := member_flux_divergence_eq_radial p (p_gt_two hn hpn)
    (j := j) (a := alpha n p.val) (c := amplitude n p.val)
    (x := z.1) (t := z.2) hrpos
  have hlap := member_spatial_divergence p (p_gt_two hn hpn) hj ha hc rfl
    (x := z.1) (t := z.2) hrpos
  have htimeDeriv :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (member (n := n) j (alpha n p.val) (amplitude n p.val)) z = -(j : ℝ) := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    have hmem : DifferentiableAt ℝ
        (member (n := n) j (alpha n p.val) (amplitude n p.val)) z :=
      (member_smooth (n := n) (j := j) (a := alpha n p.val)
        (c := amplitude n p.val) (z := z) hrpos).differentiableAt (by norm_num)
    have htimeSection := hmem.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    rw [← htimeSection.deriv]
    change deriv (fun s => radial j (alpha n p.val) (amplitude n p.val)
      (PParabolic.spatialLength z.1) s) z.2 = _
    simpa [radial, mul_assoc] using
      (((hasDerivAt_id z.2).const_mul (-(j : ℝ))).const_add
        (((j : ℝ) * amplitude n p.val) *
          PParabolic.spatialLength z.1 ^ alpha n p.val)).deriv
  change 0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (member (n := n) j (alpha n p.val) (amplitude n p.val)) z -
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (member (n := n) j (alpha n p.val) (amplitude n p.val)) y)) z
  rw [htimeDeriv, hdiv, hlap]
  have hdom : (j : ℝ) ≤ (j : ℝ) ^ (p.val - 1) *
      amplitude n p.val ^ (p.val - 1) * alpha n p.val ^ (p.val - 1) *
        K n p.val * PParabolic.spatialLength z.1 ^
          (alpha n p.val * (p.val - 1) - p.val) := by
    simpa [B, mul_assoc] using hbig
  linarith

private theorem member_eq_amplification {n : ℕ} (j : ℕ) (a c : ℝ) :
    member (n := n) j a c = fun z => (j : ℝ) * profile a c z := by
  funext z
  simp [member, radial, profile]
  ring

private theorem member_continuous {n : ℕ} (j : ℕ) {a c : ℝ}
    (ha : 0 ≤ a) : Continuous (member (n := n) j a c) := by
  rw [member_eq_amplification]
  exact continuous_const.mul (profile_continuous ha)

private theorem member_profile_zero {n : ℕ} {a c : ℝ} (ha : 0 < a) :
    profile (n := n) a c 0 = 0 := by
  simp [profile, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec,
    Real.zero_rpow ha.ne']

private theorem member_superparabolic {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpn : (n : ℝ) < p.val)
    {l θ : ℝ} (hl : 0 < l) (hθ : 0 < θ) {j : ℕ} (hj : 1 ≤ j) :
    PParabolic.IsSuperparabolic p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      (fun z => (member (n := n) j (alpha n p.val) (amplitude n p.val) z : EReal)) := by
  let D := PParabolic.Examples.cuspDomain (n := n) l θ
  let f : PParabolic.Space n × ℝ → ℝ :=
    member (n := n) j (alpha n p.val) (amplitude n p.val)
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters hn l θ hl hθ
  have hopen : IsOpen D := by simpa [D] using hgeom.1
  have hradius_pos {z : PParabolic.Space n × ℝ} (hz : z ∈ D) :
      0 < PParabolic.spatialLength z.1 := by
    rcases hz with ⟨ht0, hcurve, _⟩
    by_contra h
    have hrzero : PParabolic.spatialLength z.1 = 0 :=
      le_antisymm (le_of_not_gt h) (Real.sqrt_nonneg _)
    rw [hrzero, Real.zero_rpow (ne_of_gt hl)] at hcurve
    linarith
  have hcont : Continuous f := by
    dsimp [f]
    exact member_continuous j (le_of_lt (alpha_pos hpn))
  have hregular : ∀ z ∈ D, ContDiffAt ℝ 1 f z := by
    intro z hz
    exact (member_smooth (n := n) (j := j) (a := alpha n p.val)
      (c := amplitude n p.val) (z := z) (hradius_pos hz)).of_le (by norm_num)
  have hflux : ∀ z ∈ D, ContDiffAt ℝ 1
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f y)) z := by
    intro z hz
    have hprofile2 : ContDiffAt ℝ 2 f z :=
      member_smooth (n := n) (j := j) (a := alpha n p.val)
        (c := amplitude n p.val) (z := z) (hradius_pos hz)
    have hgrad := contDiffAt_testSpatialGradient hprofile2
    change ContDiffAt ℝ 1
      (PParabolic.Equation.pFlux p ∘
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z
    exact (PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p
      (p_gt_two hn hpn)).contDiffAt.comp z hgrad
  have hsign : ∀ᵐ z ∂volume.restrict D,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f z -
        ∑ i : Fin n,
          fderiv ℝ (fun x : PParabolic.Space n =>
            PParabolic.Equation.pFlux p
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x, z.2)) i)
            z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply (ae_restrict_iff' hopen.measurableSet).2
    filter_upwards with z
    intro hz
    have hres := member_residual_nonnegative hn p hpn hl hθ hj hz
    rw [PParabolic.Equation.classicalResidual] at hres
    rw [spaceTimeSpatialDivergence_eq_slice_local (hflux z hz)] at hres
    simpa [PParabolic.Equation.spatialDivergence] using hres
  have hweakWith := PParabolic.Equation.smooth_to_weak_supersolution
    p D hopen f hregular hflux hsign
  have hweak : PParabolic.IsWeakSupersolution p D f :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p D hopen f).mpr
      ⟨PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f, hweakWith⟩
  exact PParabolic.Manuscript.SodaCan.Prerequisites.continuous_weak_supersolution_is_superparabolic
    hn p D hopen f hcont.continuousOn hweak

private noncomputable def familyIndex (i : ℕ) : ℕ := i + 1

private theorem familyIndex_bounds (i : ℕ) :
    1 ≤ familyIndex i ∧ (i : ℝ) < (familyIndex i : ℝ) := by
  constructor
  · dsimp [familyIndex]
    omega
  · dsimp [familyIndex]
    exact_mod_cast (Nat.lt_succ_self i)

private theorem boundary_radius_lower {n : ℕ} (hn : 2 ≤ n) {l θ k : ℝ}
    (hl : 0 < l) (hθ : 0 < θ) (hk : 0 < k)
    {ξ : PParabolic.Space n × ℝ}
    (hξ : ξ ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l θ))
    (hdist : 1 / k ≤ Real.sqrt
      (PParabolic.spatialLength ξ.1 ^ 2 + ξ.2 ^ 2)) :
    min (1 / (2 * k)) ((1 / (2 * k * θ)) ^ (1 / l)) ≤
      PParabolic.spatialLength ξ.1 := by
  let r := PParabolic.spatialLength ξ.1
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters hn l θ hl hθ
  have hclose : ξ ∈ closure (PParabolic.Examples.cuspDomain (n := n) l θ) :=
    frontier_subset_closure hξ
  obtain ⟨ht0, htcurve, _⟩ := hgeom.2.2.2.1 ξ hclose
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
    push_neg at h
    have htq : |ξ.2| < q := by
      rw [abs_of_nonpos htneg]
      exact h.2
    have hrSq : r ^ 2 < q ^ 2 := (sq_lt_sq₀ hr0 hq.le).mpr h.1
    have htSq : |ξ.2| ^ 2 < q ^ 2 :=
      (sq_lt_sq₀ (abs_nonneg ξ.2) hq.le).mpr htq
    have hsq : r ^ 2 + ξ.2 ^ 2 < 2 * q ^ 2 := by
      nlinarith
    have hsmall : 2 * q ^ 2 < (1 / k) ^ 2 := by
      dsimp [q]
      have hk0 : 0 < k := hk
      field_simp
      nlinarith [sq_pos_of_pos hk0]
    linarith
  let q2 : ℝ := (q / θ) ^ (1 / l)
  have hq2 : 0 < q2 := by
    dsimp [q2]
    exact Real.rpow_pos_of_pos (div_pos hq hθ) _
  rcases hsplit with hrq | htq
  · exact min_le_left _ _ |>.trans hrq
  · have htimeRadius : q ≤ θ * r ^ l := by linarith
    have hpow : q / θ ≤ r ^ l := (div_le_iff₀ hθ).2 (by nlinarith [htimeRadius])
    have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ q / θ) hpow
      (by positivity : 0 ≤ 1 / l)
    have hrootEq : (r ^ l) ^ (1 / l) = r := by
      rw [← Real.rpow_mul hr0]
      rw [show l * (1 / l) = 1 by field_simp [hl.ne'], Real.rpow_one]
    have hq2le : q2 ≤ r := by
      calc
        q2 = (q / θ) ^ (1 / l) := rfl
        _ ≤ (r ^ l) ^ (1 / l) := hroot
        _ = r := hrootEq
    have hq2eq : q2 = (1 / (2 * k * θ)) ^ (1 / l) := by
      dsimp [q2, q]
      congr 1 <;> field_simp <;> ring
    rw [← hq2eq]
    change min q q2 ≤ r
    exact (min_le_right q q2).trans hq2le

private theorem supercritical_barrier_family {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpn : (n : ℝ) < p.val)
    {l θ : ℝ} (hl : 0 < l) (hθ : 0 < θ) :
    PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p
      (PParabolic.Examples.cuspDomain (n := n) l θ) 0
      (fun i z => (member (n := n) (familyIndex i) (alpha n p.val)
        (amplitude n p.val) z : EReal)) := by
  let D := PParabolic.Examples.cuspDomain (n := n) l θ
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters hn l θ hl hθ
  have ha := alpha_pos hpn
  have hc : 0 < amplitude n p.val := by
    exact lt_of_lt_of_le zero_lt_one (amplitude_bound hn hpn).1
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨hindex, _⟩ := familyIndex_bounds i
    have hpos : ∀ z ∈ D,
        0 < (member (n := n) (familyIndex i) (alpha n p.val)
          (amplitude n p.val) z : EReal) := by
      intro z hz
      rcases hz with ⟨ht0, hcurve, _⟩
      have hr : 0 < PParabolic.spatialLength z.1 := by
        by_contra h
        have hz0 : PParabolic.spatialLength z.1 = 0 :=
          le_antisymm (le_of_not_gt h) (Real.sqrt_nonneg _)
        rw [hz0, Real.zero_rpow (ne_of_gt hl)] at hcurve
        linarith
      have hj : 0 < (familyIndex i : ℝ) := by exact_mod_cast (by omega : 0 < familyIndex i)
      have hpow : 0 < PParabolic.spatialLength z.1 ^ alpha n p.val :=
        Real.rpow_pos_of_pos hr _
      have hval : 0 < member (n := n) (familyIndex i)
          (alpha n p.val) (amplitude n p.val) z := by
        dsimp [member, radial]
        nlinarith [mul_pos (mul_pos hj hc) hpow]
      exact EReal.coe_pos.mpr hval
    have hsuper := member_superparabolic hn p hpn hl hθ hindex
    have hTendstoReal :
        Tendsto (member (n := n) (familyIndex i) (alpha n p.val)
          (amplitude n p.val)) (𝓝[D] 0) (𝓝 0) := by
      rw [member_eq_amplification]
      have hcont : ContinuousAt (profile (n := n) (alpha n p.val)
          (amplitude n p.val)) (0 : PParabolic.Space n × ℝ) :=
        (profile_continuous (n := n) (a := alpha n p.val)
          (c := amplitude n p.val) (le_of_lt ha)).continuousAt
      have hlim := hcont.tendsto
      have hwithin := hlim.mono_left
        (nhdsWithin_le_nhds : 𝓝[D] (0 : PParabolic.Space n × ℝ) ≤ 𝓝 0)
      have hprofile0 : profile (n := n) (alpha n p.val)
          (amplitude n p.val) 0 = 0 :=
        member_profile_zero (n := n) (a := alpha n p.val)
          (c := amplitude n p.val) ha
      simpa only [hprofile0, mul_zero] using
        hwithin.const_mul (familyIndex i : ℝ)
    have hTendsto := EReal.tendsto_coe.mpr hTendstoReal
    exact ⟨hpos, hsuper, hTendsto⟩
  · intro k hk
    have hkR : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
    let δ : ℝ := min (1 / (2 * (k : ℝ)))
      ((1 / (2 * (k : ℝ) * θ)) ^ (1 / l))
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    have hlevel : 0 < amplitude n p.val * δ ^ alpha n p.val := by
      exact mul_pos hc (Real.rpow_pos_of_pos hδ _)
    obtain ⟨i, hi⟩ := exists_nat_gt ((k : ℝ) /
      (amplitude n p.val * δ ^ alpha n p.val))
    have hiR : (k : ℝ) / (amplitude n p.val * δ ^ alpha n p.val) < (i : ℝ) :=
      by exact_mod_cast hi
    have hi1 : 1 ≤ familyIndex i := (familyIndex_bounds i).1
    refine ⟨i, ?_⟩
    intro ξ hξ hdist
    have hrLower := boundary_radius_lower hn hl hθ hkR hξ (by simpa using hdist)
    have ht0 : 0 ≤ -ξ.2 := by
      have hclose := frontier_subset_closure hξ
      exact (hgeom.2.2.2.1 ξ hclose).1
    have hrad0 : 0 ≤ PParabolic.spatialLength ξ.1 := Real.sqrt_nonneg _
    have hpowδ : δ ^ alpha n p.val ≤ PParabolic.spatialLength ξ.1 ^ alpha n p.val :=
      Real.rpow_le_rpow hδ.le hrLower (le_of_lt ha)
    have hmember_gt : (k : ℝ) <
        member (n := n) (familyIndex i) (alpha n p.val)
          (amplitude n p.val) ξ := by
      have hstrict : (k : ℝ) <
          (i : ℝ) * (amplitude n p.val * δ ^ alpha n p.val) := by
        exact (div_lt_iff₀ hlevel).mp hiR
      have hindexlarge : (i : ℝ) ≤ (familyIndex i : ℝ) := by
        exact_mod_cast (Nat.le_succ i)
      dsimp [member, radial]
      nlinarith [mul_le_mul_of_nonneg_right hpowδ (by positivity :
        0 ≤ (familyIndex i : ℝ) * amplitude n p.val)]
    have hnear : ∀ᶠ z in 𝓝[D] ξ,
        (k : ℝ) ≤ member (n := n) (familyIndex i) (alpha n p.val)
          (amplitude n p.val) z := by
      have hevent : ∀ᶠ z in 𝓝 ξ,
          (k : ℝ) < member (n := n) (familyIndex i) (alpha n p.val)
            (amplitude n p.val) z :=
        (member_continuous (n := n) (familyIndex i) (le_of_lt ha)).continuousAt.eventually
          (Ioi_mem_nhds hmember_gt)
      exact (hevent.mono fun _ hz => hz.le).filter_mono
        (nhdsWithin_le_nhds : 𝓝[D] ξ ≤ 𝓝 ξ)
    have hEevent : ∀ᶠ z in 𝓝[D] ξ,
        (k : EReal) ≤ (member (n := n) (familyIndex i) (alpha n p.val)
          (amplitude n p.val) z : EReal) :=
      hnear.mono (fun _ hz => EReal.coe_le_coe hz)
    have hneBot : NeBot (𝓝[D] ξ) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hξ)
    have hliminf : (k : EReal) ≤ Filter.liminf
        (fun z => (member (n := n) (familyIndex i) (alpha n p.val)
          (amplitude n p.val) z : EReal)) (𝓝[D] ξ) := by
      letI := hneBot
      rw [← Filter.liminf_const (f := 𝓝[D] ξ) (b := (k : EReal))]
      exact Filter.liminf_le_liminf hEevent
    simpa [D] using hliminf

end Supercritical

/-- BB26 Proposition 1.3: for every positive cusp exponent and height,
the origin is regular in the supercritical range. -/
theorem known_supercritical_regular {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : (n : ℝ) < p.val)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    PParabolic.IsRegularBoundaryPoint p
      (PParabolic.Examples.cuspDomain (n := n) l θ)
      ⟨0, (PParabolic.Examples.sodaCan_geometry_all_parameters
        hn l θ hl hθ).2.2.2.2⟩ := by
  have hgeom := PParabolic.Examples.sodaCan_geometry_all_parameters hn l θ hl hθ
  have hfamily := Supercritical.supercritical_barrier_family hn p hpn hl hθ
  exact PParabolic.Boundary.Regular.SodaCan.barrierFamily_implies_regular_all
    hn p (PParabolic.Examples.cuspDomain (n := n) l θ)
    hgeom.2.2.1 hgeom.1 hgeom.2.1 0 hgeom.2.2.2.2 _ hfamily

/-- The SC0 time dilation transports Perron regularity at any boundary point;
this is the height-reduction interface for the cited supercritical case. -/
theorem supercritical_height_transport {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpne : p.val ≠ 2) {b : ℝ} (hb : 0 < b)
    (D : Set (PParabolic.Space n × ℝ))
    (ξ : frontier (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' D)) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p
        (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' D) ξ ↔
      PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p D
        (PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph b hb D ξ) :=
  PParabolic.Examples.SodaCan.isPerronRegular_spaceTimeDilation_iff
    hn p hpne hb D ξ

end PParabolic.Examples.SodaCan

end
