/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.RadialProfile
public import PParabolic.Examples.BallBand.ComparisonBounds
public import PParabolic.Analysis.Euclidean
public import PParabolic.FunctionSpaces.Sobolev.WeakGradient
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.Equation.Operator.Euler.Equation
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.NormPow
import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
import PParabolic.Equation.Operator.Euler.FluxPairing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology


namespace Wiener.Examples

private theorem ballBandKernel_continuousAt_pos {n : ℕ} {p rho R : ℝ}
    (hp : 1 < p) (_hρ : 0 < rho) (hR : 0 < R) :
    ContinuousAt (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho) R := by
  unfold PParabolic.Examples.Internal.Examples.ballBandKernel
  fun_prop (discharger := positivity)

private theorem ballBandKernel_continuousOn_pos {n : ℕ} {p rho : ℝ}
    (hp : 1 < p) (hρ : 0 < rho) :
    ContinuousOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho) (Ioi 0) := by
  intro R hR
  exact (ballBandKernel_continuousAt_pos (n := n) hp hρ hR).continuousWithinAt

private theorem ballBandKernel_tail_hasDerivAt {n : ℕ} {p rho R : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hρ : 0 < rho)
    (hR : 0 < R) :
    HasDerivAt (fun s => ∫ ξ in Ioi s, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume)
      (-PParabolic.Examples.Internal.Examples.ballBandKernel n p rho R) R := by
  have hkernel := PParabolic.Examples.Internal.Examples.ballBandKernel_integrableOn_center hn hp hnp hρ
  have hcont := ballBandKernel_continuousAt_pos (n := n) hp hρ hR
  have hInt : IntervalIntegrable (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho) volume 0 R := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
    exact hkernel.mono_set (fun ξ hξ => hξ.1)
  have hmeas := (ballBandKernel_continuousOn_pos (n := n) hp hρ).stronglyMeasurableAtFilter (μ := volume)
    isOpen_Ioi R hR
  have hFTC := intervalIntegral.integral_hasDerivAt_right hInt hmeas hcont
  let C := ∫ ξ in Ioi (0 : ℝ), PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume
  have hEq : (fun s => ∫ ξ in Ioi s, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) =ᶠ[𝓝 R]
      (fun s => C - ∫ ξ in (0 : ℝ)..s, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) := by
    filter_upwards [isOpen_Ioi.mem_nhds hR] with s hs
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi (μ := volume) hkernel hs.le
    dsimp [C]
    linarith
  have hmain := (hasDerivAt_const R C).sub hFTC
  have hmain : HasDerivAt (fun s => C - ∫ ξ in (0 : ℝ)..s,
      PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) (0 - PParabolic.Examples.Internal.Examples.ballBandKernel n p rho R) R := by
    change HasDerivAt ((fun s : ℝ => C) -
      (fun s => ∫ ξ in (0 : ℝ)..s, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume)) _ _
    exact (hasDerivAt_const R C).sub hFTC
  have hderiv : HasDerivAt (fun s => C - ∫ ξ in (0 : ℝ)..s,
      PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) (-PParabolic.Examples.Internal.Examples.ballBandKernel n p rho R) R := by
    simpa using hmain
  exact hderiv.congr_of_eventuallyEq hEq

private theorem ballBandProfile_hasFDerivAt_pos {n : ℕ} {p r sigma g : ℝ}
    {y x : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g)
    (hR : 0 < PParabolic.spatialLength (x - y)) :
    HasFDerivAt (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g)
      ((-((g * r ^ (-p) / (n : ℝ)) ^ (1 / (p - 1)) *
        PParabolic.Examples.Internal.Examples.ballBandKernel n p (sigma * r) (PParabolic.spatialLength (x - y)) /
        PParabolic.spatialLength (x - y)) •
        (innerSL ℝ (PParabolic.HilbertVec.ofVec (x - y))).comp
          (PParabolic.HilbertVec.ofVecL n))) x := by
  let R := PParabolic.spatialLength (x-y)
  let rho := sigma*r
  let A := (g*r^(-p)/(n:ℝ))^(1/(p-1))
  have hrho : 0 < rho := mul_pos hsigma hr
  have hlen : HasFDerivAt (fun z : PParabolic.Space n => PParabolic.spatialLength (z-y))
      (R⁻¹ • (innerSL ℝ (PParabolic.HilbertVec.ofVec (x-y))).comp
        (PParabolic.HilbertVec.ofVecL n)) x := by
    have hsub := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength
      (x := x-y) (by simpa [R] using hR)).comp x
      ((hasFDerivAt_id x).sub_const y)
    exact hsub
  have htail := ballBandKernel_tail_hasDerivAt hn hp hnp hrho (by simpa [R] using hR)
  have hcompose := htail.hasFDerivAt.comp x hlen
  have hgoal : HasFDerivAt (fun z : PParabolic.Space n =>
      A * ∫ xi in Ioi (PParabolic.spatialLength (z-y)),
        PParabolic.Examples.Internal.Examples.ballBandKernel n p rho xi ∂volume)
      ((-(A * PParabolic.Examples.Internal.Examples.ballBandKernel n p rho R / R)) •
        (innerSL ℝ (PParabolic.HilbertVec.ofVec (x-y))).comp
          (PParabolic.HilbertVec.ofVecL n)) x := by
    have hscaled := hcompose.const_mul A
    convert! hscaled using 1
    all_goals (try rfl)
    ext v
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    ring
  change HasFDerivAt (fun z : PParabolic.Space n => A *
      ∫ xi in Ioi (PParabolic.spatialLength (z-y)),
        PParabolic.Examples.Internal.Examples.ballBandKernel n p rho xi ∂volume) _ x
  convert! hgoal using 1
  all_goals (try rfl)

/-- Spatial gradient of the profile at every point away from its centre.
-/
private theorem ball_band_profile_spatial_gradient_away {n : ℕ} {p r sigma g : ℝ}
    {y x : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g)
    (hR : 0 < PParabolic.spatialLength (x - y)) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x =
      -(((g * r ^ (-p) / (n : ℝ)) ^ (1 / (p - 1)) *
        PParabolic.Examples.Internal.Examples.ballBandKernel n p (sigma * r) (PParabolic.spatialLength (x - y)) /
        PParabolic.spatialLength (x - y)) • PParabolic.HilbertVec.ofVec (x-y)) := by
  have hfd := (ballBandProfile_hasFDerivAt_pos hn hp hnp hr hsigma hg hR).fderiv
  apply PiLp.ext
  intro i
  have hpair : inner ℝ (PParabolic.HilbertVec.ofVec (x-y))
      (PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)) = x i-y i := by
    rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
    simp only [PParabolic.Analysis.Internal.spatialPairing, Pi.sub_apply, PParabolic.FunctionSpaces.Internal.basisVec_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [hfd]
  simp only [ContinuousLinearMap.comp_apply, PParabolic.HilbertVec.ofVecL_apply,
    innerSL_apply_apply, hpair, smul_apply, WithLp.ofLp_neg, WithLp.ofLp_smul,
    PiLp.toLp_apply, neg_smul, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem ballBandKernel_le_rho_rpow {n : ℕ} {p rho R : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hρ : 0 < rho)
    (hR : 0 ≤ R) :
    PParabolic.Examples.Internal.Examples.ballBandKernel n p rho R ≤ rho ^ (1 / (p - 1)) := by
  let α : ℝ := 1 / (p - 1)
  have hα : 0 < α := by dsimp [α]; positivity
  by_cases hRpos : 0 < R
  · by_cases hinner : R ≤ rho
    · rw [PParabolic.Examples.Internal.Examples.ballBandKernel_eq_inner hn hp hRpos hinner]
      exact Real.rpow_le_rpow hR hinner hα.le
    · have houter : rho < R := lt_of_not_ge hinner
      rw [PParabolic.Examples.Internal.Examples.ballBandKernel_eq_outer hn hp hρ houter]
      let β : ℝ := (1 - (n : ℝ)) / (p - 1)
      have hβ : β < 0 := by
        dsimp [β]
        have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hp)
      have hpow : R ^ β ≤ rho ^ β := by
        exact Real.rpow_le_rpow_of_nonpos hρ houter.le hβ.le
      have hsum : (n : ℝ) * α + β = α := by
        dsimp [α, β]
        field_simp [ne_of_gt (sub_pos.mpr hp)]
        ring
      calc
        rho ^ ((n : ℝ) * (1 / (p - 1))) * R ^ β ≤
            rho ^ ((n : ℝ) * (1 / (p - 1))) * rho ^ β :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hρ.le _)
        _ = rho ^ α := by
          rw [← Real.rpow_add hρ, hsum]
  · have hR0 : R = 0 := le_antisymm (le_of_not_gt hRpos) hR
    have hK : PParabolic.Examples.Internal.Examples.ballBandKernel n p rho R = 0 := by
      rw [hR0]
      unfold PParabolic.Examples.Internal.Examples.ballBandKernel
      rw [min_eq_left hρ.le]
      have hn1 : 0 < n-1 := by omega
      have hα : 0 < (1/(p-1) : ℝ) := by positivity
      have hbase : (0:ℝ)^n / (0:ℝ)^(n-1) = 0 := by
        rw [zero_pow (by omega : n ≠ 0), zero_pow hn1.ne', zero_div]
      rw [hbase, Real.zero_rpow (ne_of_gt hα)]
    rw [hK]
    exact Real.rpow_nonneg hρ.le _

private theorem ballBandProfile_hasFDerivAt_center {n : ℕ} {p r sigma g : ℝ}
    {y : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g) :
    HasFDerivAt (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g)
      (0 : PParabolic.Space n →L[ℝ] ℝ) y := by
  let rho := sigma*r
  let A := (g*r^(-p)/(n:ℝ))^(1/(p-1))
  let q := p/(p-1)
  let B := rho^q*(p-1)*(1/p+1/((n:ℝ)-p))
  let D := (p-1)/p
  have hrho : 0 < rho := mul_pos hsigma hr
  have hq : 1 < q := by
    dsimp [q]
    rw [lt_div_iff₀ (sub_pos.mpr hp)]
    linarith
  have hlen0 : PParabolic.spatialLength (y-y) = 0 := by
    simp [PParabolic.spatialLength]
  have hradcont : ContinuousAt (fun z : PParabolic.Space n => PParabolic.spatialLength (z-y)) y := by
    have hvec : Continuous (fun z : PParabolic.Space n => PParabolic.HilbertVec.ofVec (z-y)) :=
      (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)
    have heq : (fun z : PParabolic.Space n => PParabolic.spatialLength (z-y)) =
        fun z => ‖PParabolic.HilbertVec.ofVec (z-y)‖ := by
      funext z
      rw [← PParabolic.Analysis.spatialLength_eq_norm]
    rw [heq]
    exact continuous_norm.continuousAt.comp hvec.continuousAt
  have hnear : ∀ᶠ z in 𝓝 y, PParabolic.spatialLength (z-y) < rho := by
    have hI : Iio rho ∈ 𝓝 (PParabolic.spatialLength (y-y)) := by
      rw [hlen0]
      exact Iio_mem_nhds hrho
    exact hradcont.eventually hI
  have hEq : (fun z : PParabolic.Space n => PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g z) =ᶠ[𝓝 y]
      (fun z => A*B + (-A*D)*PParabolic.spatialLength (z-y)^q) := by
    filter_upwards [hnear] with z hz
    have hinner := PParabolic.Examples.Internal.Examples.ballBandProfile_inner hn hp hnp hr hsigma hg (le_of_lt hz)
    dsimp [A, B, D, rho, q] at hinner ⊢
    linarith [show (g*r^(-p)/(n:ℝ))^(1/(p-1)) *
      (sigma*r)^(p/(p-1))*(p-1)*(1/p+1/((n:ℝ)-p)) =
      (g*r^(-p)/(n:ℝ))^(1/(p-1)) *
      ((sigma*r)^(p/(p-1))*(p-1)*(1/p+1/((n:ℝ)-p))) by ring]
  have hmap : HasFDerivAt (fun z : PParabolic.Space n => PParabolic.HilbertVec.ofVec (z-y))
      (PParabolic.HilbertVec.ofVecL n) y := by
    have hh := (PParabolic.HilbertVec.ofVecL n).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const y)
    convert! hh using 1
    all_goals (try rfl)
  have hnormpow : HasFDerivAt (fun z : PParabolic.HilbertVec n => ‖z‖^q)
      (0 : PParabolic.HilbertVec n →L[ℝ] ℝ) 0 := by
    convert! hasFDerivAt_norm_rpow (0 : PParabolic.HilbertVec n) hq using 1
    all_goals (try rfl)
    all_goals simp
  have hradpow : HasFDerivAt (fun z : PParabolic.Space n =>
      PParabolic.spatialLength (z-y)^q) (0 : PParabolic.Space n →L[ℝ] ℝ) y := by
    have hzero : PParabolic.HilbertVec.ofVec (y-y) = 0 := by simp [PParabolic.HilbertVec.ofVec]
    have hnormpow' : HasFDerivAt (fun z : PParabolic.HilbertVec n => ‖z‖^q)
        (0 : PParabolic.HilbertVec n →L[ℝ] ℝ) (PParabolic.HilbertVec.ofVec (y-y)) := by
      simpa [hzero] using hnormpow
    have hcomp := hnormpow'.comp y hmap
    have heq : (fun z : PParabolic.Space n =>
        PParabolic.spatialLength (z-y)^q) = fun z => ‖PParabolic.HilbertVec.ofVec (z-y)‖^q := by
      funext z
      rw [← PParabolic.Analysis.spatialLength_eq_norm]
    rw [heq]
    exact hcomp
  have hregular : HasFDerivAt
      (fun z : PParabolic.Space n => A*B + (-A*D)*PParabolic.spatialLength (z-y)^q)
      (0 : PParabolic.Space n →L[ℝ] ℝ) y := by
    simpa using (hradpow.const_mul (-A*D)).const_add (A*B)
  exact hregular.congr_of_eventuallyEq hEq

/-- The explicit continuous radial vector field asserted to be the p-flux.
-/
@[expose] noncomputable def _root_.PParabolic.Examples.Internal.Examples.ballBandProfileFlux {n : ℕ} (p r sigma : ℝ)
    (y : PParabolic.Space n) (g : ℝ) (x : PParabolic.Space n) : PParabolic.HilbertVec n :=
  -(((g*r^(-p)/(n:ℝ)) *
    (min (PParabolic.spatialLength (x-y)) (sigma*r) ^ n /
      PParabolic.spatialLength (x-y) ^ n)) • PParabolic.HilbertVec.ofVec (x-y))

private theorem ballBandProfile_spatial_gradient_center {n : ℕ} {p r sigma g : ℝ}
    {y : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) y = 0 := by
  have hcenter := ballBandProfile_hasFDerivAt_center (y := y) hn hp hnp hr hsigma hg
  have hfd : fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) y = 0 := hcenter.fderiv
  apply PiLp.ext
  intro i
  change fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) y (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [hfd]
  rfl

private theorem ball_band_profile_spatial_gradient {n : ℕ} {p r sigma g : ℝ}
    {y x : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x =
      -(((g * r ^ (-p) / (n : ℝ)) ^ (1 / (p - 1)) *
        PParabolic.Examples.Internal.Examples.ballBandKernel n p (sigma * r) (PParabolic.spatialLength (x-y)) /
        PParabolic.spatialLength (x-y)) • PParabolic.HilbertVec.ofVec (x-y)) := by
  let R := PParabolic.spatialLength (x-y)
  by_cases hR : R = 0
  · have hsub : x-y = 0 := by
      have hRlen : PParabolic.spatialLength (x-y) = 0 := by simpa [R] using hR
      have hnorm : ‖PParabolic.HilbertVec.ofVec (x-y)‖ = 0 := by
        rw [← PParabolic.Analysis.spatialLength_eq_norm, hRlen]
      have hv : PParabolic.HilbertVec.ofVec (x-y) = 0 := norm_eq_zero.mp hnorm
      ext i
      have hi := congrArg (fun v : PParabolic.HilbertVec n => v i) hv
      simpa using hi
    have hcenter := ballBandProfile_spatial_gradient_center
      (y := y) hn hp hnp hr hsigma hg
    have hρ : 0 < sigma*r := mul_pos hsigma hr
    have hK : PParabolic.Examples.Internal.Examples.ballBandKernel n p (sigma*r) 0 = 0 := by
      unfold PParabolic.Examples.Internal.Examples.ballBandKernel
      rw [min_eq_left hρ.le]
      have hn1 : 0 < n-1 := by omega
      have hα : 0 < (1/(p-1) : ℝ) := by positivity
      have hbase : (0:ℝ)^n / (0:ℝ)^(n-1) = 0 := by
        rw [zero_pow (by omega : n ≠ 0), zero_pow hn1.ne', zero_div]
      rw [hbase, Real.zero_rpow (ne_of_gt hα)]
    have hxy : x = y := sub_eq_zero.mp hsub
    subst x
    rw [hcenter]
    simp [hK, PParabolic.spatialLength]
  · have hRpos : 0 < PParabolic.spatialLength (x-y) := by
      exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    exact ball_band_profile_spatial_gradient_away hn hp hnp hr hsigma hg hRpos

private theorem ballBandProfileGradient_norm_le {n : ℕ} {p r sigma g : ℝ}
    {y x : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g) :
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x‖ ≤
      (g*r^(-p)/(n:ℝ))^(1/(p-1)) * (sigma*r)^(1/(p-1)) := by
  let R := PParabolic.spatialLength (x-y)
  let α : ℝ := 1/(p-1)
  let A := (g*r^(-p)/(n:ℝ))^α
  have hρ : 0 < sigma*r := mul_pos hsigma hr
  have hRnonneg : 0 ≤ R := by dsimp [R]; exact Real.sqrt_nonneg _
  have hA : 0 < A := by
    dsimp [A]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hα : 0 < α := by dsimp [α]; positivity
  have hkernel : PParabolic.Examples.Internal.Examples.ballBandKernel n p (sigma*r) R ≤ (sigma*r)^α :=
    ballBandKernel_le_rho_rpow (n:=n) (p:=p) (rho:=sigma*r) (R:=R)
      hn hp hnp hρ hRnonneg
  have hgrad := ball_band_profile_spatial_gradient (y:=y) (x:=x) hn hp hnp hr hsigma hg
  by_cases hzero : PParabolic.spatialLength (x-y) = 0
  · have hsub : x-y = 0 := by
      have hnorm : ‖PParabolic.HilbertVec.ofVec (x-y)‖ = 0 := by
        rw [← PParabolic.Analysis.spatialLength_eq_norm, hzero]
      have hv : PParabolic.HilbertVec.ofVec (x-y) = 0 := norm_eq_zero.mp hnorm
      ext i
      have hi := congrArg (fun v : PParabolic.HilbertVec n => v i) hv
      simpa using hi
    have hxy : x = y := sub_eq_zero.mp hsub
    subst x
    rw [ballBandProfile_spatial_gradient_center (y:=y) hn hp hnp hr hsigma hg]
    simp only [norm_zero]
    change 0 ≤ A * (sigma*r)^α
    exact mul_nonneg hA.le (Real.rpow_nonneg hρ.le _)
  · have hRpos : 0 < PParabolic.spatialLength (x-y) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    rw [hgrad]
    have hRnorm : ‖PParabolic.HilbertVec.ofVec (x-y)‖ = PParabolic.spatialLength (x-y) :=
      (PParabolic.Analysis.spatialLength_eq_norm (x-y)).symm
    have hKnonneg : 0 ≤ PParabolic.Examples.Internal.Examples.ballBandKernel n p (sigma*r) R :=
      PParabolic.Examples.Internal.Examples.ballBandKernel_nonneg hρ.le hRnonneg
    have hcoeff : 0 ≤ A * PParabolic.Examples.Internal.Examples.ballBandKernel n p (sigma*r) R /
        PParabolic.spatialLength (x-y) :=
      div_nonneg (mul_nonneg hA.le hKnonneg) hRpos.le
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff, hRnorm]
    have hcancel :
        (A * PParabolic.Examples.Internal.Examples.ballBandKernel n p (sigma*r) (PParabolic.spatialLength (x-y)) /
          PParabolic.spatialLength (x-y)) * PParabolic.spatialLength (x-y) =
          A * PParabolic.Examples.Internal.Examples.ballBandKernel n p (sigma*r) (PParabolic.spatialLength (x-y)) := by
      field_simp [hRpos.ne']
    rw [hcancel]
    change A * PParabolic.Examples.Internal.Examples.ballBandKernel n p (sigma*r) (PParabolic.spatialLength (x-y)) ≤
      A * (sigma*r)^α
    exact mul_le_mul_of_nonneg_left hkernel hA.le


/-- The gradient at the centre is zero, so the radial flux formula also holds
there (with the quotient interpreted by Lean's total division).
-/
private theorem ball_band_profile_pflux_center {n : ℕ} {p r sigma g : ℝ}
    {y : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g) :
    PParabolic.Equation.pFlux ⟨p, hp⟩
      (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) y) =
      PParabolic.Examples.Internal.Examples.ballBandProfileFlux (n := n) p r sigma y g y := by
  have hgrad := ballBandProfile_spatial_gradient_center (y := y) hn hp hnp hr hsigma hg
  have hxy : y-y = 0 := sub_self y
  rw [hgrad]
  simp [PParabolic.Examples.Internal.Examples.ballBandProfileFlux, hxy, PParabolic.spatialLength]

/-- The p-flux of the profile gradient has the continuous radial formula away
from the centre.
-/
private theorem ball_band_profile_pflux_away {n : ℕ} {p r sigma g : ℝ}
    {y x : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g)
    (hR : 0 < PParabolic.spatialLength (x - y)) :
    PParabolic.Equation.pFlux ⟨p, hp⟩
      (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x) =
      -(((g * r ^ (-p) / (n : ℝ)) *
        (min (PParabolic.spatialLength (x-y)) (sigma*r) ^ n /
          PParabolic.spatialLength (x-y) ^ n)) • PParabolic.HilbertVec.ofVec (x-y)) := by
  let R := PParabolic.spatialLength (x-y)
  let rho := sigma*r
  let A := (g*r^(-p)/(n:ℝ))^(1/(p-1))
  let K := PParabolic.Examples.Internal.Examples.ballBandKernel n p rho R
  have hρ : 0 < rho := mul_pos hsigma hr
  have hRpos : 0 < R := by simpa [R] using hR
  have hApos : 0 < A := by
    dsimp [A]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hKpos : 0 < K := by
    dsimp [K, PParabolic.Examples.Internal.Examples.ballBandKernel]
    positivity
  have hgrad := ball_band_profile_spatial_gradient_away hn hp hnp hr hsigma hg hR
  have hgrad' : PParabolic.FunctionSpaces.smoothSpatialGradient
      (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x =
      -((A*K/R) • PParabolic.HilbertVec.ofVec (x-y)) := by
    simpa [A, K, R, rho] using hgrad
  have hnorm : ‖PParabolic.FunctionSpaces.smoothSpatialGradient
      (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x‖ = A*K := by
    rw [hgrad, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg hApos.le hKpos.le) hRpos.le)]
    rw [← PParabolic.Analysis.spatialLength_eq_norm]
    have hlen : PParabolic.spatialLength (x-y) = R := rfl
    rw [hlen]
    field_simp [hRpos.ne']
  have hsrc : 0 < g*r^(-p)/(n:ℝ) := by positivity
  have hAexp : A^(p-1) = g*r^(-p)/(n:ℝ) := by
    dsimp [A]
    rw [← Real.rpow_mul hsrc.le]
    have he : (1/(p-1))*(p-1) = 1 := by
      field_simp [ne_of_gt (sub_pos.mpr hp)]
    rw [he, Real.rpow_one]
  have hkernel := PParabolic.Examples.Internal.Examples.ballBandKernel_radial_flux (n := n) hp hρ hRpos
  have hpow : R^n = R^(n-1)*R := by
    rw [← pow_succ]
    congr 1
    omega
  have hKquot : K^(p-1)/R = min R rho ^ n / R^n := by
    rw [hpow]
    dsimp [K]
    field_simp [hRpos.ne']
    nlinarith [hkernel]
  have hcoef : (A*K)^(p-2)*(A*K/R) =
      (g*r^(-p)/(n:ℝ))*(min R rho ^ n/R^n) := by
    have hAK : 0 < A*K := mul_pos hApos hKpos
    have he : p-2+1 = p-1 := by ring
    have hone : (A*K)^(1:ℝ) = A*K := Real.rpow_one (A*K)
    have hpowAK : (A*K)^(p-2)*(A*K) = (A*K)^(p-1) := by
      calc
        (A*K)^(p-2)*(A*K) = (A*K)^(p-2)*(A*K)^(1:ℝ) := by rw [hone]
        _ = (A*K)^((p-2)+1) := by
          exact (Real.rpow_add hAK (p-2) (1:ℝ)).symm
        _ = (A*K)^(p-1) := by rw [he]
    calc
      (A*K)^(p-2)*(A*K/R) = ((A*K)^(p-2)*(A*K))/R := by ring
      _ = (A*K)^(p-1)/R := by rw [hpowAK]
      _ = (A^(p-1)*K^(p-1))/R := by rw [Real.mul_rpow hApos.le hKpos.le]
      _ = (g*r^(-p)/(n:ℝ))*(K^(p-1)/R) := by rw [hAexp]; ring
      _ = (g*r^(-p)/(n:ℝ))*(min R rho ^ n/R^n) := by rw [hKquot]
  change ‖PParabolic.FunctionSpaces.smoothSpatialGradient
      (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x‖^(p-2) •
        PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x = _
  rw [hnorm, hgrad']
  have hsmul : (A*K)^(p-2) • (-((A*K/R) • PParabolic.HilbertVec.ofVec (x-y))) =
      -((A*K)^(p-2)*(A*K/R)) • PParabolic.HilbertVec.ofVec (x-y) := by
    rw [smul_neg, smul_smul]
    rw [← neg_smul]
  rw [hsmul]
  rw [hcoef]
  simp [R, rho]

/-- Exact p-flux identity at every spatial point.
-/
private theorem ball_band_profile_pflux_formula {n : ℕ} {p r sigma g : ℝ}
    {y x : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g) :
    PParabolic.Equation.pFlux ⟨p, hp⟩
      (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x) =
      PParabolic.Examples.Internal.Examples.ballBandProfileFlux (n := n) p r sigma y g x := by
  by_cases hR : PParabolic.spatialLength (x-y) = 0
  · have hvec : PParabolic.HilbertVec.ofVec (x-y) = 0 := by
      apply norm_eq_zero.mp
      rw [← PParabolic.Analysis.spatialLength_eq_norm, hR]
    have hxy : x-y = 0 := by
      have hvec' : PParabolic.HilbertVec.ofVec x - PParabolic.HilbertVec.ofVec y = 0 := by
        change PParabolic.HilbertVec.ofVecL n x - PParabolic.HilbertVec.ofVecL n y = 0
        rw [← map_sub]
        simpa only [PParabolic.HilbertVec.ofVecL_apply] using hvec
      ext i
      have hcoord := congrArg (fun v : PParabolic.HilbertVec n => v i) hvec'
      simpa using hcoord
    have hxy' : x = y := sub_eq_zero.mp hxy
    subst x
    exact ball_band_profile_pflux_center hn hp hnp hr hsigma hg
  · have hRpos : 0 < PParabolic.spatialLength (x-y) := by
      exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    rw [ball_band_profile_pflux_away hn hp hnp hr hsigma hg hRpos]
    rfl


private theorem one_sub_pow_le_linear {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ n : ℕ, 1-u^n ≤ (n:ℝ)*(1-u) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : u^n ≤ 1 := pow_le_one₀ hu0 hu1
    calc
      1-u^(n+1) = (1-u^n) + u^n*(1-u) := by rw [pow_succ]; ring
      _ ≤ (n:ℝ)*(1-u) + 1*(1-u) := by
        apply add_le_add ih
        exact mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hu1)
      _ = ((n+1:ℕ):ℝ)*(1-u) := by push_cast; ring

@[expose] def _root_.PParabolic.Examples.Internal.Examples.ballBandCutoff (n : ℕ) (rho R : ℝ) : ℝ :=
  if R ≤ rho then 1 else (rho/R)^n

private theorem ballBandCutoff_bounds {n : ℕ} {rho R : ℝ}
    (hrho : 0 < rho) (hR : 0 ≤ R) :
    0 ≤ PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R ∧ PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R ≤ 1 := by
  unfold PParabolic.Examples.Internal.Examples.ballBandCutoff
  by_cases h : R ≤ rho
  · simp [h]
  · have hρR : rho < R := lt_of_not_ge h
    have hRpos : 0 < R := hrho.trans hρR
    have hratio : 0 ≤ rho/R := div_nonneg hrho.le hR
    have hratio1 : rho/R ≤ 1 := (div_le_one₀ hRpos).2 hρR.le
    simp only [h, ↓reduceIte]
    exact ⟨pow_nonneg hratio _, pow_le_one₀ hratio hratio1⟩

private theorem ballBandCutoff_antitone {n : ℕ} {rho R S : ℝ}
    (hrho : 0 < rho) (hR : 0 ≤ R) (hSn : 0 ≤ S) (hRS : R ≤ S) :
    PParabolic.Examples.Internal.Examples.ballBandCutoff n rho S ≤ PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R := by
  unfold PParabolic.Examples.Internal.Examples.ballBandCutoff
  by_cases hS : S ≤ rho
  · have hR' : R ≤ rho := hRS.trans hS
    simp [hS, hR']
  · have hρS : rho < S := lt_of_not_ge hS
    have hSpos : 0 < S := hrho.trans hρS
    by_cases hR' : R ≤ rho
    · simp only [hS, ↓reduceIte, hR']
      apply pow_le_one₀ (div_nonneg hrho.le hSn)
      exact (div_le_one₀ hSpos).2 hρS.le
    · have hρR : rho < R := lt_of_not_ge hR'
      have hRpos : 0 < R := hrho.trans hρR
      have hbase : rho/S ≤ rho/R := by
        apply (div_le_div_iff₀ hSpos hRpos).2
        nlinarith
      simp only [hS, hR', ↓reduceIte]
      exact pow_le_pow_left₀ (div_nonneg hrho.le hSn) hbase n

private theorem ballBandCutoff_slope {n : ℕ} {rho R S : ℝ}
    (hrho : 0 < rho) (hR : 0 ≤ R) (hSn : 0 ≤ S) (hRS : R ≤ S) :
    (PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R-PParabolic.Examples.Internal.Examples.ballBandCutoff n rho S)*S ≤ (n:ℝ)*(S-R) := by
  by_cases hSρ : S ≤ rho
  · have hRρ : R ≤ rho := hRS.trans hSρ
    simp [PParabolic.Examples.Internal.Examples.ballBandCutoff, hSρ, hRρ]
    exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hRS)
  · have hρS : rho < S := lt_of_not_ge hSρ
    have hSpos : 0 < S := hrho.trans hρS
    by_cases hRρ : R ≤ rho
    · have hu0 : 0 ≤ rho/S := div_nonneg hrho.le hSn
      have hu1 : rho/S ≤ 1 := (div_le_one₀ hSpos).2 hρS.le
      have hbern := one_sub_pow_le_linear hu0 hu1 n
      simp only [PParabolic.Examples.Internal.Examples.ballBandCutoff, hRρ, hSρ, ↓reduceIte]
      have hmul : (1-(rho/S)^n)*S ≤ (n:ℝ)*(S-rho) := by
        calc
          (1-(rho/S)^n)*S ≤ ((n:ℝ)*(1-rho/S))*S :=
            mul_le_mul_of_nonneg_right hbern hSpos.le
          _ = (n:ℝ)*(S-rho) := by field_simp [hSpos.ne'] <;> ring
      calc
        (1-(rho/S)^n)*S ≤ (n:ℝ)*(S-rho) := hmul
        _ ≤ (n:ℝ)*(S-R) := by gcongr
    · have hρR : rho < R := lt_of_not_ge hRρ
      have hRpos : 0 < R := hrho.trans hρR
      have hu0 : 0 ≤ R/S := div_nonneg hR hSn
      have hu1 : R/S ≤ 1 := (div_le_one₀ hSpos).2 hRS
      have hbern := one_sub_pow_le_linear hu0 hu1 n
      have hratio : rho/S = (rho/R)*(R/S) := by field_simp [hRpos.ne']
      have hfactor : (rho/R)^n ≤ 1 :=
        pow_le_one₀ (div_nonneg hrho.le hR) ((div_le_one₀ hRpos).2 hρR.le)
      have hmul : ((rho/R)^n)*(1-(R/S)^n)*S ≤ (n:ℝ)*(S-R) := by
        have hbernS : ((rho/R)^n)*(1-(R/S)^n)*S ≤
            ((rho/R)^n)*((n:ℝ)*(1-R/S))*S := by
          have hnonneg : 0 ≤ (rho/R)^n*S :=
            mul_nonneg (pow_nonneg (div_nonneg hrho.le hR) _) hSn
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hbern (pow_nonneg (div_nonneg hrho.le hR) _)) hSn
        calc
          ((rho/R)^n)*(1-(R/S)^n)*S ≤
              ((rho/R)^n)*((n:ℝ)*(1-R/S))*S := hbernS
          _ = ((rho/R)^n)*(n:ℝ)*(S-R) := by field_simp [hSpos.ne'] <;> ring
          _ ≤ (n:ℝ)*(S-R) := by
            apply mul_le_mul_of_nonneg_right
            · nlinarith [hfactor]
            · exact sub_nonneg.mpr hRS
      have hcutR : PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R = (rho/R)^n := by simp [PParabolic.Examples.Internal.Examples.ballBandCutoff, hRρ]
      have hcutS : PParabolic.Examples.Internal.Examples.ballBandCutoff n rho S = (rho/S)^n := by simp [PParabolic.Examples.Internal.Examples.ballBandCutoff, hSρ]
      rw [hcutR, hcutS, hratio, mul_pow]
      convert hmul using 1 <;> ring


@[expose] def _root_.PParabolic.Examples.Internal.Examples.ballBandRadialVector (n : ℕ) (rho : ℝ) (v : PParabolic.HilbertVec n) :
    PParabolic.HilbertVec n := PParabolic.Examples.Internal.Examples.ballBandCutoff n rho ‖v‖ • v

private theorem ballBandRadialVector_order_bound {n : ℕ} {rho : ℝ}
    (hrho : 0 < rho) {v w : PParabolic.HilbertVec n} (hvw : ‖v‖ ≤ ‖w‖) :
    ‖PParabolic.Examples.Internal.Examples.ballBandRadialVector n rho v-PParabolic.Examples.Internal.Examples.ballBandRadialVector n rho w‖ ≤
      ((n:ℝ)+1)*‖v-w‖ := by
  let R := ‖v‖
  let S := ‖w‖
  have hR : 0 ≤ R := norm_nonneg _
  have hS : 0 ≤ S := norm_nonneg _
  have hRS : R ≤ S := hvw
  have hcutR := ballBandCutoff_bounds (n:=n) hrho hR
  have hcutS := ballBandCutoff_bounds (n:=n) hrho hS
  have hanti := ballBandCutoff_antitone (n:=n) hrho hR hS hRS
  have hslope := ballBandCutoff_slope (n:=n) hrho hR hS hRS
  have hdiff : 0 ≤ PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R-PParabolic.Examples.Internal.Examples.ballBandCutoff n rho S := sub_nonneg.mpr hanti
  have hdist : S-R ≤ ‖v-w‖ := by
    have heq : S-R = |‖w‖-‖v‖| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hRS)]
    calc
      S-R = |‖w‖-‖v‖| := heq
      _ ≤ ‖w-v‖ := abs_norm_sub_norm_le w v
      _ = ‖v-w‖ := norm_sub_rev _ _
  change ‖PParabolic.Examples.Internal.Examples.ballBandCutoff n rho ‖v‖ • v-PParabolic.Examples.Internal.Examples.ballBandCutoff n rho ‖w‖ • w‖ ≤ _
  rw [show ‖v‖=R by rfl, show ‖w‖=S by rfl]
  have heq : PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R • v-PParabolic.Examples.Internal.Examples.ballBandCutoff n rho S • w =
      PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R • (v-w) +
        (PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R-PParabolic.Examples.Internal.Examples.ballBandCutoff n rho S) • w := by module
  rw [heq]
  calc
    ‖PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R • (v-w) +
        (PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R-PParabolic.Examples.Internal.Examples.ballBandCutoff n rho S) • w‖ ≤
      ‖PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R • (v-w)‖ +
        ‖(PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R-PParabolic.Examples.Internal.Examples.ballBandCutoff n rho S) • w‖ := norm_add_le _ _
    _ = PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R*‖v-w‖ +
        (PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R-PParabolic.Examples.Internal.Examples.ballBandCutoff n rho S)*S := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hcutR.1, abs_of_nonneg hdiff]
    _ ≤ 1*‖v-w‖ + (n:ℝ)*(S-R) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right hcutR.2 (norm_nonneg _)) hslope
    _ ≤ ((n:ℝ)+1)*‖v-w‖ := by nlinarith [mul_nonneg (Nat.cast_nonneg n) (norm_nonneg (v-w))]

private theorem ballBandRadialVector_lipschitz {n : ℕ} {rho : ℝ}
    (hrho : 0 < rho) :
    LipschitzWith (Real.toNNReal ((n:ℝ)+1)) (PParabolic.Examples.Internal.Examples.ballBandRadialVector n rho) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_eq_norm]
  by_cases h : ‖v‖ ≤ ‖w‖
  · have hb := ballBandRadialVector_order_bound hrho h
    have hcast : ((Real.toNNReal ((n:ℝ)+1) : NNReal) : ℝ) = (n:ℝ)+1 :=
      Real.coe_toNNReal _ (by positivity)
    rw [hcast]
    exact hb
  · have h' : ‖w‖ ≤ ‖v‖ := le_of_not_ge h
    have hb := ballBandRadialVector_order_bound hrho h'
    have hcast : ((Real.toNNReal ((n:ℝ)+1) : NNReal) : ℝ) = (n:ℝ)+1 :=
      Real.coe_toNNReal _ (by positivity)
    rw [norm_sub_rev, hcast]
    simpa [dist_eq_norm, norm_sub_rev] using hb


@[expose] def _root_.PParabolic.Examples.Internal.Examples.ballBandRadialComponent (n : ℕ) (rho : ℝ) (y : PParabolic.Space n)
    (i : Fin n) (x : PParabolic.Space n) : ℝ :=
  PParabolic.Examples.Internal.Examples.ballBandCutoff n rho (PParabolic.spatialLength (x-y)) * (x i-y i)

private theorem ballBandRadialComponent_lipschitz {n : ℕ} {rho : ℝ}
    (hrho : 0 < rho) (y : PParabolic.Space n) (i : Fin n) :
    ∃ C : NNReal, LipschitzWith C (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) := by
  have hshift : LipschitzWith 1 (fun x : PParabolic.Space n => x-y) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [dist_eq_norm, dist_eq_norm]
    simp [sub_sub_sub_cancel_right]
  have hvec : LipschitzWith ‖PParabolic.HilbertVec.ofVecL n‖₊
      (PParabolic.HilbertVec.ofVecL n ∘ fun x : PParabolic.Space n => x-y) := by
    simpa using (PParabolic.HilbertVec.ofVecL n).lipschitz.comp hshift
  have hrad := (ballBandRadialVector_lipschitz hrho).comp hvec
  have hrad' : LipschitzWith (((n:ℝ)+1).toNNReal *
      ‖PParabolic.HilbertVec.ofVecL n‖₊)
      (fun x : PParabolic.Space n => PParabolic.Examples.Internal.Examples.ballBandRadialVector n rho
        (PParabolic.HilbertVec.ofVecL n x-PParabolic.HilbertVec.ofVecL n y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    have hx : PParabolic.HilbertVec.ofVecL n (x-y) =
        PParabolic.HilbertVec.ofVecL n x-PParabolic.HilbertVec.ofVecL n y := by
      rw [← map_sub]
    have hz : PParabolic.HilbertVec.ofVecL n (z-y) =
        PParabolic.HilbertVec.ofVecL n z-PParabolic.HilbertVec.ofVecL n y := by
      rw [← map_sub]
    have hle := hrad.dist_le_mul x z
    change dist (PParabolic.Examples.Internal.Examples.ballBandRadialVector n rho (PParabolic.HilbertVec.ofVecL n (x-y)))
        (PParabolic.Examples.Internal.Examples.ballBandRadialVector n rho (PParabolic.HilbertVec.ofVecL n (z-y))) ≤ _ at hle
    rw [hx, hz] at hle
    exact hle
  have hcoord : LipschitzWith 1 (fun v : PParabolic.HilbertVec n => v i) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm]
    change ‖v i-w i‖ ≤ 1*‖v-w‖
    calc
      ‖v i-w i‖ = ‖(v-w) i‖ := by congr 1
      _ ≤ ‖v-w‖ := PiLp.norm_apply_le _ _
      _ ≤ 1*‖v-w‖ := by simp
  refine ⟨((n:ℝ)+1).toNNReal * ‖PParabolic.HilbertVec.ofVecL n‖₊, ?_⟩
  have hfun : (fun x : PParabolic.Space n =>
      (PParabolic.Examples.Internal.Examples.ballBandRadialVector n rho
        (PParabolic.HilbertVec.ofVecL n x-PParabolic.HilbertVec.ofVecL n y)) i) =
      PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i := by
    funext x
    dsimp [PParabolic.Examples.Internal.Examples.ballBandRadialComponent, PParabolic.Examples.Internal.Examples.ballBandRadialVector]
    have hnrm : ‖PParabolic.HilbertVec.ofVec x-PParabolic.HilbertVec.ofVec y‖ =
        PParabolic.spatialLength (x-y) := by
      have hsub : PParabolic.HilbertVec.ofVec x-PParabolic.HilbertVec.ofVec y =
          PParabolic.HilbertVec.ofVec (x-y) := by
        have h := map_sub (PParabolic.HilbertVec.ofVecL n) x y
        simpa only [PParabolic.HilbertVec.ofVecL_apply] using h.symm
      rw [hsub]
      exact (PParabolic.Analysis.spatialLength_eq_norm (x-y)).symm
    rw [hnrm]
  rw [← hfun]
  simpa [Function.comp_def] using hcoord.comp hrad'

private theorem ball_band_radial_component_lipschitz {n : ℕ} {rho : ℝ}
    (hrho : 0 < rho) (y : PParabolic.Space n) (i : Fin n) :
    ∃ C : NNReal, LipschitzWith C (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) :=
  ballBandRadialComponent_lipschitz hrho y i

private theorem ballBandRadialComponent_divergence_inner {n : ℕ} {rho : ℝ}
    (hrho : 0 < rho) (y x : PParabolic.Space n)
    (hR : PParabolic.spatialLength (x-y) < rho) :
    (∑ i : Fin n, lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)) = (n:ℝ) := by
  have hradcont : Continuous (fun z : PParabolic.Space n => PParabolic.spatialLength (z-y)) := by
    have hv : Continuous (fun z : PParabolic.Space n => PParabolic.HilbertVec.ofVecL n (z-y)) :=
      (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_sub_right y)
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using hv.norm
  have hnear : ∀ᶠ z in 𝓝 x, PParabolic.spatialLength (z-y) < rho :=
    hradcont.continuousAt.eventually (Iio_mem_nhds hR)
  have hderiv (i : Fin n) : HasFDerivAt (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
    have heq : (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) =ᶠ[𝓝 x]
        (fun z => z i-y i) := by
      filter_upwards [hnear] with z hz
      simp [PParabolic.Examples.Internal.Examples.ballBandRadialComponent, PParabolic.Examples.Internal.Examples.ballBandCutoff, le_of_lt hz]
    have happly : HasFDerivAt (fun z : PParabolic.Space n => z i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
      hasFDerivAt_apply i x
    have hcoord : HasFDerivAt (fun z : PParabolic.Space n => z i-y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
      simpa using happly.sub_const (y i)
    exact hcoord.congr_of_eventuallyEq heq
  have hterm (i : Fin n) : lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
      (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
    rw [(hderiv i).differentiableAt.lineDeriv_eq_fderiv, (hderiv i).fderiv]
    simp [PParabolic.FunctionSpaces.Internal.basisVec]
  simp_rw [hterm]
  simp

private theorem ballBandOuterCoefficient_derivative_zero {n : ℕ} {rho R : ℝ}
    (hn : 1 ≤ n) (hR : 0 < R) :
    ∃ ad, HasDerivAt (fun t : ℝ => rho ^ n / t ^ n) ad R ∧
      ad * R + (n:ℝ) * (rho^n/R^n) = 0 := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ n) ((n:ℝ)*R^(n-1)) R := by
    exact hasDerivAt_pow n R
  have hquot := (hasDerivAt_const R (rho^n)).div hpow
    (pow_ne_zero n (ne_of_gt hR))
  let ad := (0 * R^n - rho^n * ((n:ℝ)*R^(n-1))) / (R^n)^2
  have hA : HasDerivAt (fun t : ℝ => rho^n/t^n) ad R := by
    exact hquot
  refine ⟨ad, hA, ?_⟩
  have hp : R^(n-1)*R = R^n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hp' : R*R^(n-1) = R^n := by rw [mul_comm, hp]
  dsimp [ad]
  field_simp [hR.ne']
  ring_nf
  rw [hp']
  ring

private theorem ballBandRadialComponent_divergence_outer {n : ℕ} {rho : ℝ}
    (hn : 2 ≤ n) (hrho : 0 < rho) (y x : PParabolic.Space n)
    (hR : rho < PParabolic.spatialLength (x-y)) :
    (∑ i : Fin n, lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
      (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
  let R := PParabolic.spatialLength (x-y)
  let w := x-y
  let A : ℝ → ℝ := fun t => rho^n/t^n
  have hRpos : 0 < R := hrho.trans hR
  obtain ⟨ad,hA,hdivzero⟩ := ballBandOuterCoefficient_derivative_zero
    (n:=n) (rho:=rho) (R:=R) (by omega) hRpos
  have hlength : PParabolic.spatialLength w = R := rfl
  have hlen : HasFDerivAt (fun z : PParabolic.Space n => PParabolic.spatialLength z)
      (R⁻¹ • (innerSL ℝ (PParabolic.HilbertVec.ofVec w)).comp
        (PParabolic.HilbertVec.ofVecL n)) w :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength (by simpa [w,R] using hRpos)
  have hA' : HasDerivAt A ad R := by simpa [A] using hA
  have hradcont : Continuous (fun z : PParabolic.Space n => PParabolic.spatialLength (z-y)) := by
    have hv : Continuous (fun z : PParabolic.Space n => PParabolic.HilbertVec.ofVecL n (z-y)) :=
      (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_sub_right y)
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using hv.norm
  have hnear : ∀ᶠ z in 𝓝 x, rho < PParabolic.spatialLength (z-y) :=
    hradcont.continuousAt.eventually (Ioi_mem_nhds hR)
  have hcoord (i : Fin n) : HasFDerivAt (fun z : PParabolic.Space n => z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) w :=
    hasFDerivAt_apply i w
  have hcoef := hA'.comp_hasFDerivAt w hlen
  have hqi (i : Fin n) : HasFDerivAt
      (fun z : PParabolic.Space n => A (PParabolic.spatialLength z)*z i) _ w :=
    hcoef.mul (hcoord i)
  have hshift : HasFDerivAt (fun z : PParabolic.Space n => z-y)
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)) x := by
    exact (hasFDerivAt_id x).sub_const y
  have hradial (i : Fin n) := by
    exact (hqi i).comp x hshift
  have hcomponent (i : Fin n) := by
    have heq : (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) =ᶠ[𝓝 x]
        (fun z : PParabolic.Space n => A (PParabolic.spatialLength (z-y))*(z-y) i) := by
      filter_upwards [hnear] with z hz
      have hcut : PParabolic.Examples.Internal.Examples.ballBandCutoff n rho (PParabolic.spatialLength (z-y)) =
          (rho/PParabolic.spatialLength (z-y))^n := by
        simp [PParabolic.Examples.Internal.Examples.ballBandCutoff, not_le_of_gt hz]
      change PParabolic.Examples.Internal.Examples.ballBandCutoff n rho (PParabolic.spatialLength (z-y)) * (z i-y i) = _
      rw [hcut, div_pow]
      simp [A]
    exact (hradial i).congr_of_eventuallyEq heq
  have hterm (i : Fin n) : lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
      (PParabolic.FunctionSpaces.Internal.basisVec i) = fderiv ℝ (fun z : PParabolic.Space n => A (PParabolic.spatialLength z)*z i)
      w (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [(hcomponent i).differentiableAt.lineDeriv_eq_fderiv, (hcomponent i).fderiv,
      ← (hqi i).fderiv]
    simp
  have hdiv := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.divergence_radial_coefficient
    (x:=w) (by simpa [w,R] using hRpos) hA'
  simp_rw [hterm]
  rw [hdiv]
  simpa [A, R, w] using hdivzero

private theorem ballBandShell_null {n : ℕ} {rho : ℝ} (hrho : 0 < rho)
    (y : PParabolic.Space n) :
    volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) = rho} = 0 := by
  letI : (volume : Measure (PParabolic.Space n)).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  let S : Set (PParabolic.Space n) := {x | PParabolic.spatialLength x = rho}
  have hm := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    ((Metric.isClosed_sphere : IsClosed
      (Metric.sphere (0 : PParabolic.HilbertVec n) rho)).measurableSet.nullMeasurableSet)
  have he : S = PParabolic.HilbertVec.ofVec ⁻¹'
      Metric.sphere (0 : PParabolic.HilbertVec n) rho := by
    ext x
    simp [S, Metric.mem_sphere, PParabolic.Analysis.spatialLength_eq_norm]
  have hS : volume S = 0 := by
    rw [he]
    exact hm.trans (Measure.addHaar_sphere_of_ne_zero volume 0 hrho.ne')
  have hshift : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) = rho} =
      (fun x : PParabolic.Space n => x + -y) ⁻¹' S := by
    ext x
    simp [S, sub_eq_add_neg]
  rw [hshift, MeasureTheory.measure_preimage_add_right volume (-y) S, hS]

private theorem ballBandRadialComponent_divergence_ae {n : ℕ} {rho : ℝ}
    (hn : 2 ≤ n) (hrho : 0 < rho) (y : PParabolic.Space n) :
    ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
      (∑ i : Fin n, lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
        (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        (n:ℝ) * (if PParabolic.spatialLength (x-y) < rho then 1 else 0) := by
  have hnot : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
      PParabolic.spatialLength (x-y) ≠ rho := by
    apply ae_iff.mpr
    simpa only [not_not] using ballBandShell_null hrho y
  filter_upwards [hnot] with x hx
  by_cases hR : PParabolic.spatialLength (x-y) < rho
  · rw [if_pos hR]
    simpa using ballBandRadialComponent_divergence_inner hrho y x hR
  · have houter : rho < PParabolic.spatialLength (x-y) :=
      lt_of_le_of_ne (le_of_not_gt hR) (Ne.symm hx)
    rw [if_neg hR]
    simpa using ballBandRadialComponent_divergence_outer hn hrho y x houter

private theorem ball_band_radial_component_divergence_ae {n : ℕ} {rho : ℝ}
    (hn : 2 ≤ n) (hrho : 0 < rho) (y : PParabolic.Space n) :
    ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
      (∑ i : Fin n, lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
        (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        (n:ℝ) * (if PParabolic.spatialLength (x-y) < rho then 1 else 0) :=
  ballBandRadialComponent_divergence_ae hn hrho y

private theorem lipschitz_integral_fderiv_space {n : ℕ}
    {f : PParabolic.Space n → ℝ} {C : NNReal} (hf : LipschitzWith C f)
    (v : PParabolic.Space n) (phi : PParabolic.Space n → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hcphi : HasCompactSupport phi) :
    (∫ x, f x * fderiv ℝ phi x v ∂(volume : Measure (PParabolic.Space n))) =
      -(∫ x, fderiv ℝ f x v * phi x ∂(volume : Measure (PParabolic.Space n))) := by
  letI : (volume : Measure (PParabolic.Space n)).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcphi hphi (by simp)
  have hi := hf.integral_lineDeriv_mul_eq (μ := (volume : Measure (PParabolic.Space n)))
    hD hcphi v
  have hleft : (∫ x, lineDeriv ℝ f x v * phi x ∂(volume : Measure (PParabolic.Space n))) =
      ∫ x, fderiv ℝ f x v * phi x ∂(volume : Measure (PParabolic.Space n)) := by
    apply integral_congr_ae
    filter_upwards [hf.ae_differentiableAt (μ := (volume : Measure (PParabolic.Space n)))] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  have hright : (∫ x, lineDeriv ℝ phi x (-v) * f x
      ∂(volume : Measure (PParabolic.Space n))) =
      -(∫ x, f x * fderiv ℝ phi x v ∂(volume : Measure (PParabolic.Space n))) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [(hphi.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg]
    ring
  rw [hleft,hright] at hi
  linarith only [hi]

private theorem ballBandProfileFlux_eq_scaled_radial {n : ℕ} {p r sigma g : ℝ}
    (hr : 0 < r) (hsigma : 0 < sigma) (x y : PParabolic.Space n) :
    PParabolic.Examples.Internal.Examples.ballBandProfileFlux (n:=n) p r sigma y g x =
      -((g*r^(-p)/(n:ℝ)) • PParabolic.Examples.Internal.Examples.ballBandRadialVector n (sigma*r)
        (PParabolic.HilbertVec.ofVecL n (x-y))) := by
  let R := PParabolic.spatialLength (x-y)
  let rho := sigma*r
  let k := g*r^(-p)/(n:ℝ)
  by_cases hR : R = 0
  · have hvec : PParabolic.HilbertVec.ofVec (x-y) = 0 := by
      apply norm_eq_zero.mp
      have hR' : PParabolic.spatialLength (x-y) = 0 := by simpa [R] using hR
      rw [← PParabolic.Analysis.spatialLength_eq_norm, hR']
    have hxy : x-y=0 := by
      ext i
      have hi := congrArg (fun v : PParabolic.HilbertVec n => v i) hvec
      simpa using hi
    simp [PParabolic.Examples.Internal.Examples.ballBandProfileFlux, PParabolic.Examples.Internal.Examples.ballBandRadialVector, hxy, R, rho, k]
  · have hRpos : 0 < R := by
      exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    have hcut : min R rho ^ n / R^n = PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R := by
      by_cases hinner : R ≤ rho
      · rw [min_eq_left hinner]
        rw [show PParabolic.Examples.Internal.Examples.ballBandCutoff n rho R = 1 by simp [PParabolic.Examples.Internal.Examples.ballBandCutoff, hinner]]
        exact div_self (pow_ne_zero n hRpos.ne')
      · have houter : rho < R := lt_of_not_ge hinner
        simp only [PParabolic.Examples.Internal.Examples.ballBandCutoff, hinner, ↓reduceIte, min_eq_right houter.le]
        rw [div_pow]
    have hnorm : ‖PParabolic.HilbertVec.ofVecL n (x-y)‖ = R := by
      calc
        ‖PParabolic.HilbertVec.ofVecL n (x-y)‖ =
            PParabolic.spatialLength (x-y) := (PParabolic.Analysis.spatialLength_eq_norm (x-y)).symm
        _ = R := rfl
    have hnorm' : ‖WithLp.toLp 2 x-WithLp.toLp 2 y‖ = R := by
      calc
        ‖WithLp.toLp 2 x-WithLp.toLp 2 y‖ =
            ‖PParabolic.HilbertVec.ofVecL n (x-y)‖ := by
              congr 1
        _ = R := hnorm
    dsimp [PParabolic.Examples.Internal.Examples.ballBandProfileFlux, R, rho, k]
    rw [hcut]
    rw [PParabolic.Examples.Internal.Examples.ballBandRadialVector]
    rw [hnorm']
    simp [smul_smul, rho]

private theorem ballBandRadialVector_eq_components {n : ℕ} {rho : ℝ}
    (y x : PParabolic.Space n) :
    PParabolic.Examples.Internal.Examples.ballBandRadialVector n rho (PParabolic.HilbertVec.ofVecL n (x-y)) =
      PParabolic.HilbertVec.ofVec (fun i => PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x) := by
  apply PiLp.ext
  intro i
  simp [PParabolic.Examples.Internal.Examples.ballBandRadialVector, PParabolic.Examples.Internal.Examples.ballBandRadialComponent,
    PParabolic.HilbertVec.ofVecL_apply, PParabolic.Analysis.spatialLength_eq_norm]

private theorem ball_band_profile_flux_continuous {n : ℕ} {p r sigma g : ℝ}
    (hr : 0 < r) (hsigma : 0 < sigma) (y : PParabolic.Space n) :
    Continuous (fun x => PParabolic.Examples.Internal.Examples.ballBandProfileFlux (n:=n) p r sigma y g x) := by
  have hcont : Continuous (fun x : PParabolic.Space n =>
      PParabolic.Examples.Internal.Examples.ballBandRadialVector n (sigma*r) (PParabolic.HilbertVec.ofVecL n (x-y))) :=
    (ballBandRadialVector_lipschitz (mul_pos hsigma hr)).continuous.comp
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_sub_right y))
  have hscaled : Continuous (fun x : PParabolic.Space n =>
      -((g*r^(-p)/(n:ℝ)) • PParabolic.Examples.Internal.Examples.ballBandRadialVector n (sigma*r)
        (PParabolic.HilbertVec.ofVecL n (x-y)))) := by
    have hc : Continuous (fun _ : PParabolic.Space n => (g*r^(-p)/(n:ℝ))) := continuous_const
    exact (hc.smul hcont).neg
  apply Continuous.congr hscaled
  intro x
  exact (ballBandProfileFlux_eq_scaled_radial hr hsigma x y).symm

private theorem pFlux_dual_inverse {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.HilbertVec n) :
    PParabolic.Equation.pFlux ⟨p.val/(p.val-1), by
      rw [lt_div_iff₀ (sub_pos.mpr p.one_lt)]
      linarith⟩ (PParabolic.Equation.pFlux p z) = z := by
  let q : PParabolic.Exponent := ⟨p.val/(p.val-1), by
    rw [lt_div_iff₀ (sub_pos.mpr p.one_lt)]
    linarith⟩
  have hq : q.val = p.val/(p.val-1) := rfl
  by_cases hz : z = 0
  · subst z
    simp [PParabolic.Equation.pFlux]
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm : ‖PParabolic.Equation.pFlux p z‖ = ‖z‖^(p.val-1) := PParabolic.Equation.Internal.norm_pFlux p z
    have hExp : (p.val-1)*(q.val-2)+(p.val-2) = 0 := by
      dsimp [q]
      field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
      ring
    have hpow : (‖z‖^(p.val-1))^(q.val-2) =
        ‖z‖^((p.val-1)*(q.val-2)) := by
      rw [Real.rpow_mul hzpos.le]
    change ‖PParabolic.Equation.pFlux p z‖^(q.val-2) •
      (‖z‖^(p.val-2) • z) = z
    rw [hnorm, hpow, smul_smul, ← Real.rpow_add hzpos, hExp,
      Real.rpow_zero, one_smul]

/-- The profile is continuously differentiable on the whole space; the
explicit gradient is continuous even at the centre and across the source shell.
-/
private theorem ball_band_profile_contDiff_one {n : ℕ} {p r sigma g : ℝ}
    {y : PParabolic.Space n} (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n)
    (hr : 0 < r) (hsigma : 0 < sigma) (hg : 0 < g) :
    ContDiff ℝ (1 : ℕ) (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) := by
  let V := PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g
  let q : PParabolic.Exponent := ⟨p/(p-1), by
    rw [lt_div_iff₀ (sub_pos.mpr hp)]
    linarith⟩
  have hq : q = ⟨p/(p-1), by
      rw [lt_div_iff₀ (sub_pos.mpr hp)]; linarith⟩ := rfl
  have hpE : (⟨p,hp⟩ : PParabolic.Exponent) = ⟨p,hp⟩ := rfl
  have hflux : Continuous (fun x : PParabolic.Space n =>
      PParabolic.Equation.pFlux ⟨p,hp⟩ (PParabolic.FunctionSpaces.smoothSpatialGradient V x)) := by
    apply Continuous.congr (ball_band_profile_flux_continuous hr hsigma y)
    intro x
    simpa [V] using (ball_band_profile_pflux_formula (y:=y) (x:=x)
      hn hp hnp hr hsigma hg).symm
  have hgradCont : Continuous (fun x : PParabolic.Space n =>
      PParabolic.FunctionSpaces.smoothSpatialGradient V x) := by
    have hcomp : Continuous (fun x : PParabolic.Space n =>
        PParabolic.Equation.pFlux q (PParabolic.Equation.pFlux ⟨p,hp⟩
          (PParabolic.FunctionSpaces.smoothSpatialGradient V x))) :=
      (PParabolic.Equation.Internal.continuous_pFlux q).comp hflux
    apply Continuous.congr hcomp
    intro x
    simpa [q] using pFlux_dual_inverse ⟨p,hp⟩
      (PParabolic.FunctionSpaces.smoothSpatialGradient V x)
  have hcoordCont : Continuous (fun x : PParabolic.Space n =>
      fun i : Fin n => PParabolic.FunctionSpaces.smoothSpatialGradient V x i) := by
    have h := (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.comp hgradCont
    apply h.congr
    intro x
    funext i
    rfl
  have hfderivCont : Continuous (fderiv ℝ V) := by
    let P : Fin n → PParabolic.Space n →L[ℝ] ℝ := fun i =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
    have hrepr (x : PParabolic.Space n) : fderiv ℝ V x =
        ∑ i : Fin n, (PParabolic.FunctionSpaces.smoothSpatialGradient V x i) • P i := by
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = ∑ i : Fin n, v i • PParabolic.FunctionSpaces.Internal.basisVec i := by
        ext j
        simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.single_apply]
      calc
        fderiv ℝ V x v = fderiv ℝ V x (∑ i : Fin n, v i • PParabolic.FunctionSpaces.Internal.basisVec i) :=
          congrArg (fderiv ℝ V x) hv
        _ = ∑ i : Fin n, v i * fderiv ℝ V x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
          rw [map_sum]
          simp [map_smul, smul_eq_mul]
        _ = (∑ i : Fin n, (PParabolic.FunctionSpaces.smoothSpatialGradient V x i) • P i) v := by
          simp [P, PParabolic.FunctionSpaces.smoothSpatialGradient, ContinuousLinearMap.proj_apply,
            smul_eq_mul, mul_comm]
    have hsumCont : Continuous (fun x : PParabolic.Space n =>
        ∑ i : Fin n, (PParabolic.FunctionSpaces.smoothSpatialGradient V x i) • P i) := by
      apply continuous_finsetSum
      intro i hi
      exact ((continuous_apply i).comp hcoordCont).smul continuous_const
    apply hsumCont.congr
    intro x
    exact (hrepr x).symm
  have hdiff : Differentiable ℝ V := by
    intro x
    by_cases hxy : x = y
    · subst x
      exact (ballBandProfile_hasFDerivAt_center (y:=y) hn hp hnp hr hsigma hg).differentiableAt
    · have hlen : PParabolic.spatialLength (x-y) ≠ 0 := by
        intro hzero
        apply hxy
        have hnorm : ‖PParabolic.HilbertVec.ofVec (x-y)‖ = 0 := by
          rw [← PParabolic.Analysis.spatialLength_eq_norm, hzero]
        have hvec : PParabolic.HilbertVec.ofVec (x-y) = 0 := norm_eq_zero.mp hnorm
        ext i
        have hi := congrArg (fun v : PParabolic.HilbertVec n => v i) hvec
        exact sub_eq_zero.mp hi
      have hR : 0 < PParabolic.spatialLength (x-y) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hlen)
      exact (ballBandProfile_hasFDerivAt_pos (y:=y) hn hp hnp hr hsigma hg hR).differentiableAt
  exact (contDiff_one_iff_fderiv).2 ⟨hdiff, hfderivCont⟩

private theorem ballBandProfile_differentiable {n : ℕ} {p r sigma g : ℝ}
    {y : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g) :
    Differentiable ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) := by
  intro x
  by_cases hxy : x = y
  · subst x
    exact (ballBandProfile_hasFDerivAt_center hn hp hnp hr hsigma hg).differentiableAt
  · have hlen : PParabolic.spatialLength (x-y) ≠ 0 := by
      intro hzero
      apply hxy
      have hnorm : ‖PParabolic.HilbertVec.ofVec (x-y)‖ = 0 := by
        rw [← PParabolic.Analysis.spatialLength_eq_norm, hzero]
      have hvec : PParabolic.HilbertVec.ofVec (x-y) = 0 := norm_eq_zero.mp hnorm
      ext i
      have hi := congrArg (fun v : PParabolic.HilbertVec n => v i) hvec
      exact sub_eq_zero.mp hi
    have hR : 0 < PParabolic.spatialLength (x-y) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hlen)
    exact (ballBandProfile_hasFDerivAt_pos hn hp hnp hr hsigma hg hR).differentiableAt

private theorem ballBandProfile_lipschitz {n : ℕ} {p r sigma g : ℝ}
    {y : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g) :
    ∃ C : NNReal, LipschitzWith C (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) := by
  let B := (g*r^(-p)/(n:ℝ))^(1/(p-1)) * (sigma*r)^(1/(p-1))
  let C : NNReal := ⟨(n:ℝ)*B, by
    dsimp [B]
    positivity⟩
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hdiff := ballBandProfile_differentiable (y:=y) hn hp hnp hr hsigma hg
  have hbound (x : PParabolic.Space n) :
      ‖fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x‖ ≤ (n:ℝ)*B := by
    have hgrad := ballBandProfileGradient_norm_le (y:=y) (x:=x)
      hn hp hnp hr hsigma hg
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg n) hB)
    intro v
    have hvdecomp : v = ∑ i : Fin n, v i • PParabolic.FunctionSpaces.Internal.basisVec i := by
      ext j
      simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.single_apply]
    have hsum : fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x v =
        ∑ i : Fin n, v i * fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      calc
        fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x v =
            fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x
              (∑ i : Fin n, v i • PParabolic.FunctionSpaces.Internal.basisVec i) :=
                congrArg (fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x) hvdecomp
        _ = ∑ i : Fin n, fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x
            (v i • PParabolic.FunctionSpaces.Internal.basisVec i) := map_sum _ _ _
        _ = _ := by simp [map_smul, smul_eq_mul]
    have hcoord (i : Fin n) :
        |fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ B := by
      have hgi : |PParabolic.FunctionSpaces.smoothSpatialGradient
          (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x i| ≤ B := by
        calc
          |PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x i| ≤
              ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x‖ :=
            le_trans (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _) le_rfl
          _ ≤ B := by simpa [B] using hgrad
      simpa [PParabolic.FunctionSpaces.smoothSpatialGradient] using hgi
    rw [hsum, Real.norm_eq_abs]
    calc
      |∑ i : Fin n, v i * fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x
          (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤
        ∑ i : Fin n, |v i * fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x
          (PParabolic.FunctionSpaces.Internal.basisVec i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, B * ‖v‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        calc
          |v i| * |fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x
              (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ ‖v‖ * B :=
            mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i)
              (hcoord i) (abs_nonneg _) (norm_nonneg _)
          _ = B * ‖v‖ := by ring
      _ = (n:ℝ)*B*‖v‖ := by simp [mul_assoc]
  have hnn (x : PParabolic.Space n) :
      ‖fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x‖₊ ≤ C := by
    apply NNReal.coe_le_coe.mpr
    change ‖fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x‖ ≤ (C : ℝ)
    rw [show (C : ℝ) = (n:ℝ)*B by rfl]
    exact hbound x
  refine ⟨C, ?_⟩
  exact lipschitzWith_of_nnnorm_fderiv_le hdiff hnn

private theorem ball_band_profile_lipschitz {n : ℕ} {p r sigma g : ℝ}
    {y : PParabolic.Space n} (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n)
    (hr : 0 < r) (hsigma : 0 < sigma) (hg : 0 < g) :
    ∃ C : NNReal, LipschitzWith C (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) :=
  ballBandProfile_lipschitz hn hp hnp hr hsigma hg

private theorem ballBandProfile_weak_identity {n : ℕ} {p r sigma g : ℝ}
    {y : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g)
    (phi : PParabolic.Space n → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hcphi : HasCompactSupport phi) :
    (∫ x, inner ℝ
      (PParabolic.Equation.pFlux ⟨p, hp⟩
        (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x))
      (PParabolic.FunctionSpaces.smoothSpatialGradient phi x) ∂(volume : Measure (PParabolic.Space n))) =
      (g*r^(-p)) * (∫ x, (Set.indicator
        {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < sigma*r}
        (fun _ => (1:ℝ)) x) * phi x ∂(volume : Measure (PParabolic.Space n))) := by
  let rho := sigma*r
  let k := g*r^(-p)/(n:ℝ)
  let radial : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    PParabolic.Examples.Internal.Examples.ballBandRadialVector n rho (PParabolic.HilbertVec.ofVecL n (x-y))
  have hrho : 0 < rho := mul_pos hsigma hr
  letI : (volume : Measure (PParabolic.Space n)).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  have hradial_eq (x : PParabolic.Space n) : radial x =
      PParabolic.HilbertVec.ofVec (fun i => PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x) := by
    simpa only [radial, Function.comp_apply] using ballBandRadialVector_eq_components y x
  have hflux (x : PParabolic.Space n) :
      PParabolic.Equation.pFlux ⟨p, hp⟩
        (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x) =
        -(k • radial x) := by
    by_cases hx : PParabolic.spatialLength (x-y) = 0
    · have hxy : x = y := by
        have hnorm : ‖PParabolic.HilbertVec.ofVec (x-y)‖ = 0 := by
          rw [← PParabolic.Analysis.spatialLength_eq_norm, hx]
        have hvec : PParabolic.HilbertVec.ofVec (x-y) = 0 := norm_eq_zero.mp hnorm
        have hsub : x-y = 0 := by
          ext i
          have hi := congrArg (fun v : PParabolic.HilbertVec n => v i) hvec
          simpa using hi
        exact sub_eq_zero.mp hsub
      subst x
      have hcenter := ball_band_profile_pflux_center (y := y) hn hp hnp hr hsigma hg
      have hrad0 : radial y = 0 := by
        rw [hradial_eq]
        apply PiLp.ext
        intro i
        simp [PParabolic.Examples.Internal.Examples.ballBandRadialComponent, PParabolic.Examples.Internal.Examples.ballBandCutoff]
      rw [hcenter, hrad0]
      simp [PParabolic.Examples.Internal.Examples.ballBandProfileFlux]
    · have hpos : 0 < PParabolic.spatialLength (x-y) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)
      rw [ball_band_profile_pflux_away hn hp hnp hr hsigma hg hpos]
      change PParabolic.Examples.Internal.Examples.ballBandProfileFlux (n:=n) p r sigma y g x = -(k • radial x)
      rw [ballBandProfileFlux_eq_scaled_radial hr hsigma x y]
  have hcomponent_lip (i : Fin n) : ∃ C : NNReal,
      LipschitzWith C (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) :=
    ballBandRadialComponent_lipschitz hrho y i
  have hpart (i : Fin n) :
      (∫ x, PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x *
        fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i) ∂(volume : Measure (PParabolic.Space n))) =
      -(∫ x, lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) * phi x ∂(volume : Measure (PParabolic.Space n))) := by
    obtain ⟨C,hLip⟩ := hcomponent_lip i
    calc
      _ = -(∫ x, fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) * phi x ∂(volume : Measure (PParabolic.Space n))) :=
        lipschitz_integral_fderiv_space hLip (PParabolic.FunctionSpaces.Internal.basisVec i) phi hphi hcphi
      _ = -(∫ x, lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) * phi x ∂(volume : Measure (PParabolic.Space n))) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hLip.ae_differentiableAt
          (μ := (volume : Measure (PParabolic.Space n)))] with x hx
        rw [hx.lineDeriv_eq_fderiv]
  have hgradcoord (x : PParabolic.Space n) :
      PParabolic.FunctionSpaces.smoothSpatialGradient phi x = PParabolic.HilbertVec.ofVec
        (fun i => fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i)) := rfl
  have hinner (x : PParabolic.Space n) : inner ℝ (radial x)
      (PParabolic.FunctionSpaces.smoothSpatialGradient phi x) =
        ∑ i : Fin n, PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x *
          fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [hradial_eq, hgradcoord]
    change inner ℝ
        (PParabolic.HilbertVec.ofVec (fun i => PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i))) = _
    rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
    rfl
  have hderiv_integrable (i : Fin n) : Integrable
      (fun x : PParabolic.Space n => PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x *
        fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i)) volume := by
    obtain ⟨C,hLip⟩ := hcomponent_lip i
    have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x *
        fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      hLip.continuous.mul
        ((hphi.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact hcont.integrable_of_hasCompactSupport
      (hcphi.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).mul_left
  have hline_integrable (i : Fin n) : Integrable
      (fun x : PParabolic.Space n => lineDeriv ℝ
        (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x (PParabolic.FunctionSpaces.Internal.basisVec i) * phi x) volume := by
    obtain ⟨C,hLip⟩ := hcomponent_lip i
    exact (hphi.continuous.integrable_of_hasCompactSupport hcphi).mul_of_top_right
      (hLip.memLp_lineDeriv (μ := (volume : Measure (PParabolic.Space n)))
        (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hsum_deriv :
      (∫ x, ∑ i : Fin n, PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x *
        fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i) ∂(volume : Measure (PParabolic.Space n))) =
      ∑ i : Fin n, ∫ x, PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x *
        fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i) ∂(volume : Measure (PParabolic.Space n)) := by
    rw [integral_finsetSum _ (fun i hi => hderiv_integrable i)]
  have hsum_div :
      (∫ x, (∑ i : Fin n, lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
        (PParabolic.FunctionSpaces.Internal.basisVec i)) * phi x ∂(volume : Measure (PParabolic.Space n))) =
      ∑ i : Fin n, ∫ x, lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) * phi x ∂(volume : Measure (PParabolic.Space n)) := by
    rw [show (fun x : PParabolic.Space n =>
        (∑ i : Fin n, lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
          (PParabolic.FunctionSpaces.Internal.basisVec i)) * phi x) = fun x => ∑ i : Fin n,
          lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
            (PParabolic.FunctionSpaces.Internal.basisVec i) * phi x by funext x; rw [Finset.sum_mul]]
    rw [integral_finsetSum _ (fun i hi => hline_integrable i)]
  have hsum_by_parts :
      (∫ x, ∑ i : Fin n, PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x *
        fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i) ∂(volume : Measure (PParabolic.Space n))) =
      -(∫ x, (∑ i : Fin n, lineDeriv ℝ (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x
        (PParabolic.FunctionSpaces.Internal.basisVec i)) * phi x ∂(volume : Measure (PParabolic.Space n))) := by
    rw [hsum_deriv, hsum_div]
    simp_rw [hpart]
    rw [← Finset.sum_neg_distrib]
  have hIBP (x : PParabolic.Space n) :
      inner ℝ (PParabolic.Equation.pFlux ⟨p,hp⟩
        (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient phi x) =
      -k * ∑ i : Fin n, PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x *
        fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [hflux x]
    have hstar : starRingEnd ℝ k = k := by simp
    simp only [inner_neg_left, inner_smul_left, hinner, hstar, smul_eq_mul]
    ring
  calc
    _ = -k * ∫ x, ∑ i : Fin n, PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i x *
          fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i)
          ∂(volume : Measure (PParabolic.Space n)) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hIBP), integral_const_mul]
    _ = k * ∫ x, (∑ i : Fin n, lineDeriv ℝ
          (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) * phi x
          ∂(volume : Measure (PParabolic.Space n)) := by
      rw [hsum_by_parts]
      ring
    _ = (g*r^(-p)) * ∫ x,
          (Set.indicator {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < rho}
            (fun _ => (1:ℝ)) x) * phi x ∂(volume : Measure (PParabolic.Space n)) := by
      have hae := ballBandRadialComponent_divergence_ae hn hrho y
      have hdiv : (∫ x, (∑ i : Fin n, lineDeriv ℝ
          (PParabolic.Examples.Internal.Examples.ballBandRadialComponent n rho y i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) * phi x
          ∂(volume : Measure (PParabolic.Space n))) =
        (n:ℝ) * ∫ x, (Set.indicator
          {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < rho}
          (fun _ => (1:ℝ)) x) * phi x ∂(volume : Measure (PParabolic.Space n)) := by
        rw [integral_congr_ae]
        · rw [show (fun x => (n:ℝ) * (if PParabolic.spatialLength (x-y) < rho then 1 else 0) * phi x) =
            fun x => (n:ℝ) * ((Set.indicator
              {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < rho}
              (fun _ => (1:ℝ)) x) * phi x) by
                funext x
                by_cases hx : PParabolic.spatialLength (x-y) < rho <;> simp [hx]]
          rw [integral_const_mul]
        · filter_upwards [hae] with x hx
          rw [hx]
      rw [hdiv]
      dsimp [k]
      field_simp

private theorem ballBandProfile_has_weak_gradient_on {n : ℕ}
    {p r sigma g : ℝ} {y : PParabolic.Space n} (D : Set (PParabolic.Space n))
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g)
      (fun x i => PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x i) := by
  obtain ⟨C, hLip⟩ := ballBandProfile_lipschitz (y:=y) hn hp hnp hr hsigma hg
  intro i φ hφ hc hsupport
  have hwhole := lipschitz_integral_fderiv_space hLip
    (PParabolic.FunctionSpaces.Internal.basisVec i) φ hφ hc
  have hzeroL (x : PParabolic.Space n) (hx : x ∉ D) :
      PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x *
        fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    have hnot : x ∉ tsupport φ := fun h => hx (hsupport h)
    rw [fderiv_of_notMem_tsupport ℝ hnot]
    simp
  have hzeroR (x : PParabolic.Space n) (hx : x ∉ D) :
      fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x = 0 := by
    have hnot : x ∉ tsupport φ := fun h => hx (hsupport h)
    rw [image_eq_zero_of_notMem_tsupport hnot]
    simp
  calc
    (∫ x in D, PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x *
        fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume) =
      ∫ x, PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x *
        fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzeroL
    _ = -(∫ x, fderiv ℝ (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) * φ x ∂volume) := hwhole
    _ = -(∫ x in D, (fun x =>
        PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g) x i) x *
        φ x ∂volume) := by
      congr 1
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroR]
      apply integral_congr_ae
      filter_upwards with x
      simp [PParabolic.FunctionSpaces.smoothSpatialGradient]

private theorem ballBandProfile_is_weak_solution {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpUpper : p.val < n)
    (r sigma g : ℝ) (hr : 0 < r) (hsigma : 0 < sigma) (hg : 0 < g)
    (y : PParabolic.Space n) :
    PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g
      (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g) := by
  classical
  let V : PParabolic.Space n → ℝ := PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g
  let G : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => PParabolic.FunctionSpaces.smoothSpatialGradient V x
  have hpE : (⟨p.val, p.one_lt⟩ : PParabolic.Exponent) = p := by
    cases p
    rfl
  have hVcont : Continuous V :=
    (ballBandProfile_differentiable (y:=y) hn p.one_lt hpUpper hr hsigma hg).continuous
  have hVbounds : ∀ x, 0 ≤ V x ∧ V x ≤ V y := by
    intro x
    exact PParabolic.Examples.Internal.Examples.ballBandProfile_bounds hn p.one_lt hpUpper hr hsigma hg x
  have hGmeas : Measurable G := by
    have hcoord : Measurable (fun x : PParabolic.Space n =>
        fun i : Fin n => fderiv ℝ V x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      apply measurable_pi_lambda
      intro i
      exact measurable_fderiv_apply_const (𝕜 := ℝ) (f := V) (PParabolic.FunctionSpaces.Internal.basisVec i)
    change Measurable (fun x : PParabolic.Space n => PParabolic.HilbertVec.ofVecL n
      (fun i : Fin n => fderiv ℝ V x (PParabolic.FunctionSpaces.Internal.basisVec i)))
    exact (PParabolic.HilbertVec.ofVecL n).continuous.measurable.comp hcoord
  have hgradBound (x : PParabolic.Space n) :
      ‖G x‖ ≤ (g*r^(-p.val)/(n:ℝ))^(1/(p.val-1)) *
        (sigma*r)^(1/(p.val-1)) := by
    simpa [G, V] using ballBandProfileGradient_norm_le (y:=y) (x:=x)
      hn p.one_lt hpUpper hr hsigma hg
  refine ⟨G, ?_, ?_⟩
  · intro D hD hDbounded
    letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
      isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
    have hVmem : MemLp V p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
      apply MemLp.of_bound hVcont.aestronglyMeasurable (V y)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hVbounds x).1]
      exact (hVbounds x).2
    have hGmem : MemLp G p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
      apply MemLp.of_bound hGmeas.aestronglyMeasurable _
      filter_upwards with x
      exact hgradBound x
    exact ⟨hVmem, hGmem,
      ballBandProfile_has_weak_gradient_on D hn p.one_lt hpUpper hr hsigma hg⟩
  · intro D hD hDbounded φ hφ hc hsupport
    have hglobal := ballBandProfile_weak_identity (y:=y) hn p.one_lt hpUpper
      hr hsigma hg φ hφ hc
    have hzeroL (x : PParabolic.Space n) (hx : x ∉ D) :
        inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) = 0 := by
      have hnot : x ∉ tsupport φ := fun h => hx (hsupport h)
      have hgradφ : PParabolic.FunctionSpaces.smoothSpatialGradient φ x = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
        rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply]
      rw [hgradφ]
      simp
    have hzeroR (x : PParabolic.Space n) (hx : x ∉ D) :
        (if PParabolic.spatialLength (x-y) < sigma*r then φ x else 0) = 0 := by
      have hnot : x ∉ tsupport φ := fun h => hx (hsupport h)
      simp [image_eq_zero_of_notMem_tsupport hnot]
    have hindicator (x : PParabolic.Space n) :
        (Set.indicator {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < sigma*r}
          (fun _ => (1:ℝ)) x) * φ x =
        (if PParabolic.spatialLength (x-y) < sigma*r then φ x else 0) := by
      by_cases hx : PParabolic.spatialLength (x-y) < sigma*r <;> simp [hx]
    calc
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂volume) =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroL
      _ = (g*r^(-p.val)) *
          ∫ x, (if PParabolic.spatialLength (x-y) < sigma*r then φ x else 0) ∂volume := by
        rw [show G = fun x => PParabolic.FunctionSpaces.smoothSpatialGradient
            (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g) x by rfl, ← hpE]
        calc
          (∫ x, inner ℝ (PParabolic.Equation.pFlux ⟨p.val,p.one_lt⟩
              (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g) x))
              (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂volume) =
            (g*r^(-p.val)) * (∫ x, (Set.indicator
              {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < sigma*r}
              (fun _ => (1:ℝ)) x) * φ x ∂volume) := hglobal
          _ = (g*r^(-p.val)) *
              ∫ x, (if PParabolic.spatialLength (x-y) < sigma*r then φ x else 0) ∂volume := by
            congr 1
            apply integral_congr_ae
            filter_upwards with x
            exact hindicator x
      _ = (g*r^(-p.val)) *
          (∫ x in D, if PParabolic.spatialLength (x-y) < sigma*r then φ x else 0 ∂volume) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroR]

/-- The finite radial profile is nonnegative, radially nonincreasing, and is
the local weak solution of the ball-band Poisson equation. The integrability
clause records finiteness of every defining tail integral.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.ball_band_radial_profile
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpUpper : p.val < n)
    (r sigma g : ℝ) (hr : 0 < r) (hsigma : 0 < sigma)
    (hsigma1 : sigma < 1) (hg : 0 < g) (y : PParabolic.Space n) :
    (∀ x : PParabolic.Space n,
      IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma*r))
        (Set.Ioi (PParabolic.spatialLength (x-y)))) ∧
    (∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
    (∀ x x', PParabolic.spatialLength (x-y) ≤ PParabolic.spatialLength (x'-y) →
      PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x' ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
    PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g
      (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g) := by
  have hrho : 0 < sigma*r := mul_pos hsigma hr
  have hkernel := PParabolic.Examples.Internal.Examples.ballBandKernel_integrableOn_center hn p.one_lt hpUpper hrho
  have htail (x : PParabolic.Space n) :
      IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma*r))
        (Set.Ioi (PParabolic.spatialLength (x-y))) := by
    apply hkernel.mono_set
    exact Ioi_subset_Ioi (Real.sqrt_nonneg _)
  have hnonneg (x : PParabolic.Space n) :
      0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x :=
    (PParabolic.Examples.Internal.Examples.ballBandProfile_bounds hn p.one_lt hpUpper hr hsigma hg x).1
  have hradial (x x' : PParabolic.Space n)
      (hxx' : PParabolic.spatialLength (x-y) ≤ PParabolic.spatialLength (x'-y)) :
      PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x' ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x := by
    let R := PParabolic.spatialLength (x-y)
    let S := PParabolic.spatialLength (x'-y)
    have hnonnegR : 0 ≤ R := Real.sqrt_nonneg _
    have hRtail : IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma*r)) (Set.Ioi R) := by
      apply hkernel.mono_set
      exact Ioi_subset_Ioi hnonnegR
    have hKnonneg :
        0 ≤ᵐ[volume.restrict (Set.Ioi R)] PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma*r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      exact PParabolic.Examples.Internal.Examples.ballBandKernel_nonneg hrho.le
        (le_of_lt (lt_of_le_of_lt hnonnegR hξ))
    have hsetSubset : Set.Ioi S ⊆ Set.Ioi R := Ioi_subset_Ioi hxx'
    have htailSubset : Set.Ioi S ≤ᵐ[volume] Set.Ioi R := by
      filter_upwards with ξ hξ
      exact hsetSubset hξ
    have htailMono := setIntegral_mono_set hRtail hKnonneg htailSubset
    unfold PParabolic.Examples.Internal.Examples.ballBandProfile
    exact mul_le_mul_of_nonneg_left htailMono (Real.rpow_nonneg (by positivity) _)
  have hweak := Wiener.Examples.ballBandProfile_is_weak_solution hn p hpUpper r sigma g
    hr hsigma hg y
  exact ⟨htail, (fun x => hnonneg x), hradial, hweak⟩

end Wiener.Examples
