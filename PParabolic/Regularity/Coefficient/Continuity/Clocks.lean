/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Coefficient.AffineTransport
public import PParabolic.Regularity.Continuity.ReciprocalSquareEstimate
import all PParabolic.Equation.Coefficient.Field
import all PParabolic.Equation.Coefficient.AffineTransport
import all PParabolic.Equation.Scaling.Measure
import all PParabolic.Regularity.Continuity.LogarithmicChangeOfVariables
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import PParabolic.FunctionSpaces.API.DirichletDualMap
import PParabolic.Equation.Weak.Testing.TestDerivatives
import Mathlib.Tactic

/-! # Time changes for structural positivity

Smooth time and amplitude charts transport weak equations, field bounds, and initial traces. -/

public section
noncomputable section

open Set MeasureTheory
namespace PParabolic.Coefficient.Continuity

open Equation.LocalEnergy.Scaling (affineSpace affineSpaceHomeomorph affineSpaceTime scaledGradient
  affineSpaceTimeEquiv coe_affineSpaceTimeEquiv)
open Regularity.Internal.LocalEnergy.Weak (intrinsic_affine_jacobian)
open Equation.Internal.LocalEnergy.Scaling (scaledValue)

/-- The open coordinate cube of the given radius and center. -/
abbrev cube {n : ℕ} (r : ℝ) (y : Space n) :=
  PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y

/-- Intrinsic normalization of homogeneous supersolutions, preserving the bounds in
`eq:coefficient-growth` (forthcoming revision of arXiv:2610.26466) under `eq:coefficient-scaling`
(forthcoming revision of arXiv:2610.26466). -/
theorem isWeakSupersolutionWith_rescaled {n : ℕ} {p : Exponent} {A : StructureOperator n} {ν Λ : ℝ}
    [IsPStructure p ν Λ A] {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} (hu : IsWeakSupersolutionWith p A U u G)
    (z₀ : Space n × ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    let s := q^(2-p.val)*r^p.val
    let B := rescaledOperator p A z₀ r q hr hq
    IsPStructure p ν Λ B ∧
    IsWeakSupersolutionWith p B (affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U)
      (scaledValue z₀.1 z₀.2 r s q u) (scaledGradient z₀.1 z₀.2 r s q G) := by
  refine ⟨isPStructure_rescaledOperator p ν Λ A z₀ r q hr hq, ?_⟩
  have hZero : positiveAffineSource z₀ r q (q^(2-p.val)*r^p.val)
      (0 : Space n × ℝ → ℝ) hr hq (by positivity) = 0 := by
    funext z
    simp [positiveAffineSource, affineSource]
  simpa only [hZero] using
    (isWeakSupersolutionWith_rescaled_iff (p := p) (A := A) (ν := ν) (Λ := Λ)
      z₀ hr hq).mpr hu

/-- Intrinsic normalization of homogeneous solutions, preserving the bounds in
`eq:coefficient-growth` (forthcoming revision of arXiv:2610.26466) under `eq:coefficient-scaling`
(forthcoming revision of arXiv:2610.26466). -/
theorem isWeakSolutionWith_rescaled {n : ℕ} {p : Exponent} {A : StructureOperator n} {ν Λ : ℝ}
    [IsPStructure p ν Λ A] {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n} (hu : IsWeakSolutionWith p A U u G)
    (z₀ : Space n × ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    let s := q^(2-p.val)*r^p.val
    let B := rescaledOperator p A z₀ r q hr hq
    IsPStructure p ν Λ B ∧
    IsWeakSolutionWith p B (affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U)
      (scaledValue z₀.1 z₀.2 r s q u) (scaledGradient z₀.1 z₀.2 r s q G) := by
  refine ⟨isPStructure_rescaledOperator p ν Λ A z₀ r q hr hq, ?_⟩
  have hZero : positiveAffineSource z₀ r q (q^(2-p.val)*r^p.val)
      (0 : Space n × ℝ → ℝ) hr hq (by positivity) = 0 := by
    funext z
    simp [positiveAffineSource, affineSource]
  simpa only [hZero] using
    (isWeakSolutionWith_rescaled_iff (p := p) (A := A) (ν := ν) (Λ := Λ)
      z₀ hr hq).mpr hu

/-- Pull back the coefficient field by the chart and rescale its gradient argument and flux by the
prescribed positive factor. -/
@[expose] def chartField {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (Φ : Space n × ℝ → Space n × ℝ) (k : Space n × ℝ → ℝ)
    (_hk : ∀ z, 0 < k z) : StructureOperator n :=
  fun z ξ => (k z)^(p.val-1) • A (Φ z) ((k z)⁻¹ • ξ)

/-- Modify the field on a null set to obtain continuous gradient-variable sections at every point
while retaining the structural bounds. -/
theorem exists_everywhere_continuous_field {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    (A : StructureOperator n) [hA : IsPStructure p ν Λ A] :
    ∃ B : StructureOperator n, IsPStructure p ν Λ B ∧
      (∀ z, Continuous (B z)) ∧ (∀ᵐ z ∂volume, B z = A z) := by
  classical
  let bad : Set (Space n × ℝ) := {z | ¬ Continuous (A z)}
  let N := toMeasurable volume bad
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_null : volume N = 0 := (measure_toMeasurable bad).trans (ae_iff.mp hA.continuous)
  have hAvoid : ∀ᵐ z ∂volume, z ∉ N := ae_iff.mpr (by simpa using hN_null)
  let B : StructureOperator n := N.piecewise (fun _ _ => 0) A
  have hCont : ∀ z, Continuous (B z) := by
    intro z
    by_cases hz : z ∈ N
    · simpa only [B, piecewise_eq_of_mem _ _ _ hz] using
        (continuous_const : Continuous (fun _ : HilbertVec n => (0 : HilbertVec n)))
    · have hGood : z ∉ bad := fun h => hz (subset_toMeasurable _ _ h)
      simpa only [B, piecewise_eq_of_notMem _ _ _ hz] using (not_not.mp hGood)
  have hEq : ∀ᵐ z ∂volume, B z = A z := by
    filter_upwards [hAvoid] with z hz
    exact piecewise_eq_of_notMem _ _ _ hz
  refine ⟨B, ⟨hA.ν_pos, hA.Λ_pos, ?_, Filter.Eventually.of_forall hCont, ?_, ?_, ?_, ?_⟩,
    hCont, hEq⟩
  · intro ξ
    have hsec : (fun z => B z ξ) = N.piecewise (fun _ => 0) (fun z => A z ξ) := by
      funext z
      by_cases hz : z ∈ N <;> simp [B, piecewise, hz]
    rw [hsec]
    exact measurable_const.piecewise hN (hA.measurable ξ)
  · filter_upwards [hEq, hA.coercive] with z hz h using by simpa only [hz] using h
  · filter_upwards [hEq, hA.growth] with z hz h using by simpa only [hz] using h
  · filter_upwards [hEq, hA.strictMono] with z hz h using by simpa only [hz] using h
  · filter_upwards [hEq, hA.odd] with z hz h using by simpa only [hz] using h

/-- Preservation of `eq:coefficient-growth` (forthcoming revision of arXiv:2610.26466) under the
variable-gradient chart. -/
private theorem isPStructure_chartField {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    (A : StructureOperator n) [hA : IsPStructure p ν Λ A]
    (hCont : ∀ z, Continuous (A z))
    {Φ : Space n × ℝ → Space n × ℝ} (hΦ : QuasiMeasurePreserving Φ volume volume)
    (hΦm : Measurable Φ)
    {k : Space n × ℝ → ℝ} (hk : ∀ z, 0 < k z) (hm : Measurable k) :
    IsPStructure p ν Λ (chartField p A Φ k hk) := by
  have hcancel (z : Space n × ℝ) : (k z)^(p.val-1) * ((k z)⁻¹)^(p.val-1) = 1 := by
    simpa only [div_one, one_div] using
      PParabolic.Coefficient.scale_power_cancel p (hk z) (zero_lt_one : (0:ℝ) < 1)
  have hcancelFull (z : Space n × ℝ) : (k z)^(p.val-1) * ((k z)⁻¹)^p.val = (k z)⁻¹ := by
    simpa only [div_one, one_div] using
      PParabolic.Coefficient.scale_power_cancel_full p (hk z) (zero_lt_one : (0:ℝ) < 1)
  refine {
    ν_pos := hA.ν_pos
    Λ_pos := hA.Λ_pos
    measurable := fun ξ => ?_
    continuous := ?_
    coercive := ?_
    growth := ?_
    strictMono := ?_
    odd := ?_ }
  · have hComp : Measurable (fun z => A (Φ z) ((k z)⁻¹ • ξ)) :=
      measurable_flux_comp hA.measurable hΦm (fun z => hCont (Φ z))
        (hm.inv.smul measurable_const)
    exact (hm.pow_const _).smul hComp
  · filter_upwards [hΦ.ae hA.continuous] with z hz
    exact (hz.comp (continuous_id.const_smul ((k z)⁻¹))).const_smul ((k z)^(p.val-1))
  · filter_upwards [hΦ.ae hA.coercive] with z hz ξ
    let g : ℝ := (k z)⁻¹
    let d : ℝ := (k z)^(p.val-1)
    have hg : 0 < g := inv_pos.mpr (hk z)
    have hd : 0 < d := Real.rpow_pos_of_pos (hk z) _
    have h := mul_le_mul_of_nonneg_left (hz (g • ξ)) hd.le
    rw [PParabolic.Coefficient.norm_smul_rpow g hg, real_inner_smul_right] at h
    change ν * ‖ξ‖^p.val ≤ inner ℝ (d • A (Φ z) (g • ξ)) ξ
    rw [real_inner_smul_left]
    apply (mul_le_mul_iff_right₀ hg).mp
    calc
      g * (ν * ‖ξ‖^p.val) = (d*g^p.val) * (ν*‖ξ‖^p.val) := by rw [hcancelFull z]
      _ = d * (ν * (g^p.val * ‖ξ‖^p.val)) := by ring
      _ ≤ d * (g * inner ℝ (A (Φ z) (g • ξ)) ξ) := h
      _ = g * (d * inner ℝ (A (Φ z) (g • ξ)) ξ) := by ring
  · filter_upwards [hΦ.ae hA.growth] with z hz ξ
    let g : ℝ := (k z)⁻¹
    let d : ℝ := (k z)^(p.val-1)
    have hg : 0 < g := inv_pos.mpr (hk z)
    have hd : 0 < d := Real.rpow_pos_of_pos (hk z) _
    change ‖d • A (Φ z) (g • ξ)‖ ≤ Λ*‖ξ‖^(p.val-1)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    calc
      d * ‖A (Φ z) (g • ξ)‖ ≤ d * (Λ * ‖g • ξ‖^(p.val-1)) :=
        mul_le_mul_of_nonneg_left (hz (g • ξ)) hd.le
      _ = (d * g^(p.val-1)) * (Λ*‖ξ‖^(p.val-1)) := by
        rw [PParabolic.Coefficient.norm_smul_rpow g hg]
        ring
      _ = _ := by rw [hcancel z, one_mul]
  · filter_upwards [hΦ.ae hA.strictMono] with z hz ξ η hne
    let g : ℝ := (k z)⁻¹
    let d : ℝ := (k z)^(p.val-1)
    have hg : 0 < g := inv_pos.mpr (hk z)
    have hd : 0 < d := Real.rpow_pos_of_pos (hk z) _
    have hgNe : g • ξ ≠ g • η := fun h => hne (smul_right_injective (HilbertVec n) hg.ne' h)
    have h := hz (g • ξ) (g • η) hgNe
    rw [← smul_sub, real_inner_smul_right] at h
    change 0 < inner ℝ (d • A (Φ z) (g • ξ) - d • A (Φ z) (g • η)) (ξ - η)
    rw [← smul_sub, real_inner_smul_left]
    exact mul_pos hd (pos_of_mul_pos_right h hg.le)
  · filter_upwards [hΦ.ae hA.odd] with z hz ξ
    dsimp only [chartField]
    rw [smul_neg, hz, smul_neg]

/-- Structural closure of the time-dependent `eq:coefficient-scaling` (forthcoming revision of
arXiv:2610.26466) after Borel modification. -/
theorem exists_chartField {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {Φ : Space n × ℝ → Space n × ℝ} (hΦ : QuasiMeasurePreserving Φ volume volume)
    {k : Space n × ℝ → ℝ} (hk : ∀ z, 0 < k z) (hm : Measurable k) :
    ∃ B : StructureOperator n, IsPStructure p ν Λ B ∧
      (∀ᵐ z ∂volume, B z = chartField p A Φ k hk z) := by
  obtain ⟨A', hA', hCont, hEq⟩ := exists_everywhere_continuous_field (p := p) (ν := ν) (Λ := Λ) A
  let : IsPStructure p ν Λ A' := hA'
  let Φ₀ := hΦ.aemeasurable.mk Φ
  have hΦ₀ : QuasiMeasurePreserving Φ₀ volume volume :=
    hΦ.congr hΦ.aemeasurable.ae_eq_mk
  refine ⟨chartField p A' Φ₀ k hk,
    isPStructure_chartField A' hCont hΦ₀ hΦ.aemeasurable.measurable_mk hk hm, ?_⟩
  filter_upwards [hΦ₀.ae hEq, hΦ.aemeasurable.ae_eq_mk] with z hz hzz
  funext ξ
  change _ • A' (Φ₀ z) _ = _ • A (Φ z) _
  rw [hz, hzz]

/-- For a positive scale k, the transformed field at the scaled pulled-back gradient is the
pulled-back flux times `k^(p-1)`. -/
theorem chartField_scaledGradient {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (Φ : Space n × ℝ → Space n × ℝ) (k : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (z : Space n × ℝ) (hk : ∀ z, 0 < k z) :
    chartField p A Φ k hk z (k z • G (Φ z)) = (k z)^(p.val-1) • A (Φ z) (G (Φ z)) := by
  simp only [chartField, smul_smul, inv_mul_cancel₀ (hk z).ne', one_smul]

open Filter
open scoped ENNReal ContDiff Topology InnerProductSpace
open Equation.LocalEnergy.Weak (testTimeDerivative testSpatialGradient cylinderMeasure HasEnergyOn)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)
open Regularity.Internal.LocalEnergy.Degenerate
open Wiener.Resolutivity.Regularity

/-- A time map with an everywhere positive measurable derivative pulls back volume null sets to
volume null sets. -/
private theorem quasiMeasurePreserving_time {t J : ℝ → ℝ} (hJ : Measurable J)
    (ht : ∀ s, HasDerivAt t (J s) s) (hpos : ∀ s, 0 < J s) :
    QuasiMeasurePreserving t volume volume := by
  have hmono : StrictMono t := strictMono_of_deriv_pos fun s => (ht s).deriv ▸ hpos s
  have hmeas : Measurable t :=
    (continuous_iff_continuousAt.mpr fun s => (ht s).continuousAt).measurable
  have hmap : Measure.map t (volume.withDensity (fun s => ENNReal.ofReal (J s))) =
      volume.restrict (Set.range t) := by
    simpa only [Set.image_univ, Measure.restrict_univ, ContinuousLinearMap.det_toSpanSingleton,
      abs_of_pos (hpos _)] using
      MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar volume
        (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).nullMeasurableSet
        (fun s _ => (ht s).hasDerivWithinAt.hasFDerivWithinAt) hmono.injective.injOn
  have habs := (withDensity_absolutelyContinuous' (μ := (volume : Measure ℝ)) hJ.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun s => (ENNReal.ofReal_pos.mpr (hpos s)).ne')).map hmeas
  rw [hmap] at habs
  exact ⟨hmeas.aemeasurable, habs.trans Measure.absolutelyContinuous_restrict⟩

/-- A positive spatial dilation and translation together with a quasi-measure-preserving time map
give a quasi-measure-preserving space-time chart. -/
private theorem quasiMeasurePreserving_spaceTime {n : ℕ} (y : Space n)
    {r : ℝ} (hr : 0 < r) {t : ℝ → ℝ}
    (ht : QuasiMeasurePreserving t volume volume) :
    QuasiMeasurePreserving (fun z : Space n × ℝ => (y+r • z.1,t z.2)) volume volume := by
  have hm : Measurable (fun x : Space n => y+r • x) := by fun_prop
  have hs : QuasiMeasurePreserving (fun x : Space n => y+r • x) volume volume := by
    refine ⟨hm.aemeasurable, ?_⟩
    change Measure.map (Equation.LocalEnergy.Scaling.affineSpace y r) volume ≪ volume
    rw [Wiener.LocalEnergy.Scaling.map_affineSpace_volume y hr]
    exact Measure.AbsolutelyContinuous.smul_left (c := (ENNReal.ofReal ((r ^ n)⁻¹)))
      Measure.AbsolutelyContinuous.rfl
  rw [Measure.volume_eq_prod]
  exact (MeasureTheory.QuasiMeasurePreserving.prodMap hs ht)

/-- Pullback field for a nonlinear time chart. The spatial chart is `x₀ + r y` and the new value
is `a(τ)` times the old one. -/
@[expose] def smoothClockOperator {n : ℕ} (A : StructureOperator n)
    (x₀ : Space n) (r : ℝ) (T a : ℝ → ℝ) (_hr : 0 < r)
    (_hT : ContDiff ℝ 1 T) (_hJ : ∀ t, 0 < deriv T t)
    (_ha : Continuous a) (_ha0 : ∀ t, 0 < a t) :
    StructureOperator n :=
  fun z ξ => (a z.2 * deriv T z.2 / r) •
    A (x₀ + r • z.1, T z.2) ((a z.2 * r)⁻¹ • ξ)

/-- The intrinsic-clock derivative relation forces a positive multiplier. -/
private theorem intrinsicClockMultiplier_pos {p : Exponent} {r δ : ℝ} (hr : 0 < r)
    {T a : ℝ → ℝ} (hJ : ∀ t, 0 < deriv T t) (ha : ∀ t, 0 < a t)
    (hscale : ∀ t, deriv T t = δ * a t^(p.val-2)*r^p.val) : 0 < δ :=
  pos_of_mul_pos_left
    (pos_of_mul_pos_left (hscale 0 ▸ hJ 0) (Real.rpow_nonneg hr.le _))
    (Real.rpow_nonneg (ha 0).le _)

/-- The intrinsic-clock derivative relation gives a positive multiplier and the rescaled
coefficient field. -/
theorem smoothClockOperator_intrinsic {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (x₀ : Space n) {r δ : ℝ} (hr : 0 < r) {T a : ℝ → ℝ}
    (hT : ContDiff ℝ 1 T) (hJ : ∀ t, 0 < deriv T t) (ha : Continuous a)
    (ha0 : ∀ t, 0 < a t) (hscale : ∀ t, deriv T t = δ * a t^(p.val-2)*r^p.val) :
    0 < δ ∧ smoothClockOperator A x₀ r T a hr hT hJ ha ha0 =
      fun z ξ => (δ * (a z.2*r)^(p.val-1)) •
        A (x₀ + r • z.1, T z.2) ((a z.2*r)⁻¹ • ξ) := by
  refine ⟨intrinsicClockMultiplier_pos hr hJ ha0 hscale, ?_⟩
  funext z ξ
  unfold smoothClockOperator
  congr 1
  rw [hscale, Real.mul_rpow (ha0 z.2).le hr.le]
  have hp₁ (x : ℝ) (hx : 0 < x) : x^(p.val-1) = x^(p.val-2)*x := by
    calc
      _ = x^((p.val-2)+(1:ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hp₂ : r^p.val = r^(p.val-1)*r := by
    calc
      _ = r^((p.val-1)+(1:ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]
  rw [hp₂, hp₁ (a z.2) (ha0 z.2)]
  field_simp

/-- Smooth-clock substitution in time on a fixed spatial base. General spatial
scaling can be done first with unit time and height factors. -/
private theorem integral_time_chart {n : ℕ} (D : Set (Space n)) {s c a b : ℝ} {T J : ℝ → ℝ}
    (hImage : T '' Ioo s c = Ioo a b)
    (hDeriv : ∀ t ∈ Ioo s c, HasDerivWithinAt T (J t) (Ioo s c) t)
    (hInj : Set.InjOn T (Ioo s c)) (hPos : ∀ t ∈ Ioo s c, 0 < J t)
    (F : Space n × ℝ → ℝ)
    (hF : Integrable F (cylinderMeasure D a b))
    (hJF : Integrable (fun z : Space n × ℝ => J z.2 * F (z.1,T z.2))
      (cylinderMeasure D s c)) :
    (∫ z, F z ∂cylinderMeasure D a b) =
      ∫ z, J z.2 * F (z.1,T z.2) ∂cylinderMeasure D s c := by
  simp only [cylinderMeasure] at hF hJF ⊢
  rw [integral_prod _ hF, integral_prod _ hJF]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    Regularity.Internal.LocalEnergy.Degenerate.integral_nonlinear_time_change
      hImage hDeriv hInj hPos (g := fun t => F (x,t)))

/-- The coefficient cancellation in the raw weak integrand, with the
test-chain-rule identities exposed. -/
private theorem weakIntegrand_clock_at {n : ℕ} (A : StructureOperator n)
    (x₀ : Space n) {r m : ℝ} (T a a' : ℝ → ℝ)
    (hr : 0 < r) (hT : ContDiff ℝ 1 T) (hJ : ∀ t, 0 < deriv T t)
    (haC : Continuous a) (ha : ∀ t, 0 < a t) (hm : 0 < m)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (φ ψ : Space n × ℝ → ℝ) (z : Space n × ℝ)
    (htime : testTimeDerivative ψ (x₀+r • z.1,T z.2) =
      (a' z.2 * φ z + a z.2 * testTimeDerivative φ z)/(m * deriv T z.2))
    (hspace : testSpatialGradient ψ (x₀+r • z.1,T z.2) =
      (a z.2/(m*r)) • testSpatialGradient φ z) :
    let Φ := fun w : Space n × ℝ => (x₀+r • w.1,T w.2)
    weakIntegrand (smoothClockOperator A x₀ r T a hr hT hJ haC ha)
      (fun w => a w.2 * u (Φ w)) (fun w => (a w.2*r) • G (Φ w)) φ z =
      m * deriv T z.2 * weakIntegrand A u G ψ (Φ z) + a' z.2 * u (Φ z) * φ z := by
  dsimp only [weakIntegrand, smoothClockOperator]
  rw [smul_smul, inv_mul_cancel₀ (mul_pos (ha z.2) hr).ne', one_smul]
  rw [htime, hspace, real_inner_smul_left, real_inner_smul_right]
  field_simp [hr.ne', hm.ne', (hJ z.2).ne']
  ring

/-- The inverse chart pushes compact smooth tests onto the physical window. -/
private theorem exists_pushed_time_test {n : ℕ} (D : Set (Space n)) {s c b d : ℝ}
    {T θ a : ℝ → ℝ} (hT : Continuous T) (hθ : ContDiffOn ℝ ∞ θ (Ioo b d))
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ t, 0 ≤ a t)
    (hMap : MapsTo T (Ioo s c) (Ioo b d)) (hInv : Set.InvOn θ T (Ioo s c) (Ioo b d))
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D s c)) :
    ∃ ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b d),
      (∀ z : Space n × ℝ, z.2 ∈ Ioo s c → ψ.val (z.1,T z.2) = a z.2 * φ.val z) ∧
      ((∀ z, 0 ≤ φ.val z) → ∀ z, 0 ≤ ψ.val z) := by
  classical
  let Φ := fun z : Space n × ℝ => (z.1,T z.2)
  let K := Φ '' tsupport φ.val
  let body := fun z : Space n × ℝ => a (θ z.2) * φ.val (z.1,θ z.2)
  let ψ := fun z : Space n × ℝ => if z.2 ∈ Ioo b d then body z else 0
  have hK : IsCompact K := φ.property.2.1.isCompact.image (by
    exact continuous_fst.prodMk (hT.comp continuous_snd))
  have hKQ : K ⊆ spaceTimeCylinder D b d := by
    rintro z ⟨y,hy,rfl⟩
    exact ⟨(φ.property.2.2 hy).1, hMap (φ.property.2.2 hy).2⟩
  have hSupp : Function.support ψ ⊆ K := by
    intro z hz
    have hz' : ψ z ≠ 0 := hz
    by_cases ht : z.2 ∈ Ioo b d
    · have hφ : φ.val (z.1,θ z.2) ≠ 0 := by
        intro hzero
        exact hz' (by simp only [ψ, if_pos ht, body, hzero, mul_zero])
      exact ⟨(z.1,θ z.2), subset_tsupport (f := φ.val) hφ, by
        simp only [Φ, hInv.2 ht]⟩
    · exact (hz' (by simp only [ψ, if_neg ht])).elim
  have htSupp : tsupport ψ ⊆ K := closure_minimal hSupp hK.isClosed
  have hSmooth : ContDiff ℝ ∞ ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z.2 ∈ Ioo b d
    · have ht : ContDiffAt ℝ ∞ θ z.2 := (hθ z.2 hz).contDiffAt (isOpen_Ioo.mem_nhds hz)
      have hθz : ContDiffAt ℝ ∞ (fun w : Space n × ℝ => θ w.2) z :=
        ht.comp z contDiffAt_snd
      have hBody : ContDiffAt ℝ ∞ body z := by
        exact (ha.contDiffAt.comp z hθz).mul
          (φ.property.1.contDiffAt.comp z (contDiffAt_fst.prodMk hθz))
      apply hBody.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hz)] with w hw
      exact if_pos hw
    · have hzK : z ∉ K := fun h => hz (hKQ h).2
      have hZero : ContDiffAt ℝ ∞ (fun _ : Space n × ℝ => (0 : ℝ)) z := contDiffAt_const
      apply hZero.congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
      exact image_eq_zero_of_notMem_tsupport (fun hs => hw (htSupp hs))
  let Ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b d) :=
    ⟨ψ, hSmooth, hK.of_isClosed_subset (isClosed_tsupport ψ) htSupp, htSupp.trans hKQ⟩
  refine ⟨Ψ, ?_, ?_⟩
  · intro z hz
    change ψ (z.1,T z.2) = _
    simp only [ψ, if_pos (hMap hz), body, hInv.1 hz, Prod.mk.eta]
  · intro hφ z
    change 0 ≤ ψ z
    by_cases hz : z.2 ∈ Ioo b d
    · simp only [ψ, if_pos hz, body]
      exact mul_nonneg (ha0 _) (hφ _)
    · simp only [ψ, if_neg hz, le_rfl]

/-- For differentiable tests, time change and amplitude, differentiate the pushed-test identity in
time and space at an interior time with nonzero time Jacobian. -/
private theorem pushed_time_test_derivatives {n : ℕ} {s c : ℝ}
    {T a : ℝ → ℝ} (hT : Differentiable ℝ T) (ha : Differentiable ℝ a)
    {φ ψ : Space n × ℝ → ℝ} (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hTest : ∀ z : Space n × ℝ, z.2 ∈ Ioo s c → ψ (z.1,T z.2) = a z.2 * φ z)
    (z : Space n × ℝ) (hz : z.2 ∈ Ioo s c) (hJ : deriv T z.2 ≠ 0) :
    testTimeDerivative ψ (z.1,T z.2) =
      (deriv a z.2 * φ z + a z.2 * testTimeDerivative φ z)/deriv T z.2 ∧
    testSpatialGradient ψ (z.1,T z.2) = a z.2 • testSpatialGradient φ z := by
  let fun₁ := fun y : Space n × ℝ => (1 : ℝ) * ψ (y.1,T y.2)
  let fun₂ := fun y : Space n × ℝ => a y.2 * φ (y.1, id y.2)
  have heq : fun₁ =ᶠ[𝓝 z] fun₂ := by
    filter_upwards [continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hz)] with w hw
    simpa only [fun₁, fun₂, one_mul, id_eq, Prod.mk.eta] using hTest w hw
  have hFD : fderiv ℝ fun₁ z = fderiv ℝ fun₂ z := heq.fderiv_eq
  have h₁ := Regularity.Internal.LocalEnergy.Degenerate.scalar_time_chart_product_fderiv
    (fun _ => 1) T ψ z.1 z.2 (differentiableAt_const (1 : ℝ)) (hT _) (hψ _)
  have h₂ := Regularity.Internal.LocalEnergy.Degenerate.scalar_time_chart_product_fderiv
    a id φ z.1 z.2 (ha _) differentiableAt_id (hφ _)
  constructor
  · apply (eq_div_iff hJ).mpr
    change fderiv ℝ ψ (z.1,T z.2) (0,1) * deriv T z.2 =
      deriv a z.2 * φ z + a z.2 * fderiv ℝ φ z (0,1)
    have h₁t : fderiv ℝ fun₁ z (0,1) = deriv T z.2 * fderiv ℝ ψ (z.1,T z.2) (0,1) := by
      simpa only [fun₁, deriv_const, zero_mul, zero_add, one_mul, Prod.mk.eta] using h₁.1
    have h₂t : fderiv ℝ fun₂ z (0,1) =
        deriv a z.2 * φ z + a z.2 * fderiv ℝ φ z (0,1) := by
      simpa only [fun₂, deriv_id, id_eq, one_mul, Prod.mk.eta] using h₂.1
    rw [mul_comm, ← h₁t, hFD, h₂t]
  · apply PiLp.ext
    intro i
    change fderiv ℝ ψ (z.1,T z.2) (FunctionSpaces.Internal.basisVec i,0) =
      a z.2 * fderiv ℝ φ z (FunctionSpaces.Internal.basisVec i,0)
    have h₁x : fderiv ℝ fun₁ z (FunctionSpaces.Internal.basisVec i,0) =
        fderiv ℝ ψ (z.1,T z.2) (FunctionSpaces.Internal.basisVec i,0) := by
      simpa only [fun₁, one_mul, Prod.mk.eta] using h₁.2 i
    have h₂x : fderiv ℝ fun₂ z (FunctionSpaces.Internal.basisVec i,0) =
        a z.2 * fderiv ℝ φ z (FunctionSpaces.Internal.basisVec i,0) := by
      simpa only [fun₂, id_eq, Prod.mk.eta] using h₂.2 i
    rw [← h₁x, hFD, h₂x]

/-- The positive time Jacobian pushes the weighted measure to the physical
interval. -/
private theorem map_time_jacobian {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hJ : ∀ t, 0 < deriv T t) (l r : ℝ) :
    Measure.map T ((volume.restrict (Ioo l r)).withDensity (fun t => ENNReal.ofReal (deriv T t))) =
      volume.restrict (Ioo (T l) (T r)) := by
  have hm := strictMono_of_deriv_pos hJ
  simpa only [ContinuousLinearMap.det_toSpanSingleton, abs_of_pos (hJ _),
    hT.continuous.image_Ioo_of_strictMono hm] using
    MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar volume
      (measurableSet_Ioo (a := l) (b := r)).nullMeasurableSet
      (fun t (_ : t ∈ Ioo l r) =>
        (hT.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt)
      hm.injective.injOn

/-- The inverse Jacobian is bounded on each compact clock window. -/
private theorem map_time_le_smul {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hJ : ∀ t, 0 < deriv T t) {l r : ℝ} (hlr : l ≤ r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ Measure.map T (volume.restrict (Ioo l r)) ≤
      C • volume.restrict (Ioo (T l) (T r)) := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hlr) (hT.continuous_deriv (by simp)).continuousOn
  let c := ENNReal.ofReal (deriv T t)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (hJ t)).ne'
  refine ⟨c⁻¹, ENNReal.inv_ne_top.mpr hc, ?_⟩
  have hden : (fun _ : ℝ => c) ≤ᵐ[volume.restrict (Ioo l r)]
      (fun s => ENNReal.ofReal (deriv T s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ENNReal.ofReal_le_ofReal (hmin (Ioo_subset_Icc_self hs))
  have hle := Measure.map_mono (withDensity_mono hden) hT.continuous.measurable
  rw [withDensity_const, Measure.map_smul _ hT.continuous.measurable.aemeasurable, map_time_jacobian hT hJ] at hle
  refine Measure.le_iff.mpr fun S hS => ?_
  have hi := Measure.le_iff.mp hle S hS
  simp only [Measure.smul_apply, smul_eq_mul] at hi ⊢
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul] using
    mul_le_mul_right hi c⁻¹

/-- Null-set transport for the actual time chart. -/
private theorem time_chart_quasiMeasurePreserving {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hJ : ∀ t, 0 < deriv T t) {l r : ℝ} (hlr : l ≤ r) :
    QuasiMeasurePreserving T (volume.restrict (Ioo l r))
      (volume.restrict (Ioo (T l) (T r))) := by
  obtain ⟨C, _, hC⟩ := map_time_le_smul hT hJ hlr
  exact ⟨hT.continuous.measurable.aemeasurable, (Measure.absolutelyContinuous_of_le hC).trans
    Measure.smul_absolutelyContinuous⟩

/-- A smooth time chart with everywhere positive derivative pulls back null sets on cylinders with
the same spatial base. -/
private theorem cylinder_chart_quasiMeasurePreserving {n : ℕ} (D : Set (Space n))
    {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hJ : ∀ t, 0 < deriv T t) {l r : ℝ} (hlr : l ≤ r) :
    QuasiMeasurePreserving (fun z : Space n × ℝ => (z.1, T z.2))
      (volume.restrict (spaceTimeCylinder D l r))
      (volume.restrict (spaceTimeCylinder D (T l) (T r))) := by
  have h := MeasureTheory.QuasiMeasurePreserving.prodMap
    (QuasiMeasurePreserving.id (volume.restrict D))
    (time_chart_quasiMeasurePreserving hT hJ hlr)
  change QuasiMeasurePreserving (Prod.map id T)
    (volume.restrict (D ×ˢ Ioo l r)) (volume.restrict (D ×ˢ Ioo (T l) (T r)))
  simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using h

/-- Pull back a locally integrable energy density and apply a bounded
continuous time multiplier. -/
private theorem memLp_clock_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (Space n)} {l r : ℝ} (hlr : l ≤ r) {T a : ℝ → ℝ}
    (hT : ContDiff ℝ ∞ T) (hJ : ∀ t, 0 < deriv T t) (ha : Continuous a)
    {F : Space n × ℝ → E} {q : ℝ≥0∞} (hF : MemLp F q (cylinderMeasure D (T l) (T r))) :
    MemLp (fun z : Space n × ℝ => a z.2 • F (z.1, T z.2)) q (cylinderMeasure D l r) := by
  obtain ⟨C, hC, hmap⟩ := map_time_le_smul hT hJ hlr
  let Φ := Prod.map (id : Space n → Space n) T
  have hΦ : Measurable Φ := measurable_id.prodMap hT.continuous.measurable
  have hmap' : Measure.map Φ (cylinderMeasure D l r) ≤ C • cylinderMeasure D (T l) (T r) := by
    rw [cylinderMeasure, ← Measure.map_prod_map _ _ measurable_id hT.continuous.measurable,
      Measure.map_id, cylinderMeasure, ← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl hmap
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) ha.norm.continuousOn
  have hA : MemLp (fun z : Space n × ℝ => a z.2) ⊤ (cylinderMeasure D l r) := by
    apply memLp_top_of_bound (ha.measurable.comp measurable_snd).aestronglyMeasurable ‖a b‖
    rw [cylinderMeasure, Measure.prod_restrict]
    have ht : ∀ᵐ z : Space n × ℝ ∂volume.restrict (D ×ˢ Ioo l r), z.2 ∈ Ioo l r :=
      ae_mono (Measure.restrict_mono (Set.prod_mono (subset_univ D) le_rfl) le_rfl)
        (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo) |>.mono fun _ hz => hz.2)
    filter_upwards [ht] with z hz
    exact hmax (Ioo_subset_Icc_self hz)
  exact hA.smul ((hF.of_measure_le_smul hC hmap').comp_of_map hΦ.aemeasurable)

/-- The spatial energy on a single window transports with
the amplitude multiplying both the value and the spatial gradient. -/
private theorem energyOn_time_chart {n : ℕ} {p : Exponent} {D : Set (Space n)} {l r : ℝ}
    (hlr : l ≤ r) {T a : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hJ : ∀ t, 0 < deriv T t) (ha : Continuous a)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D (T l) (T r) u G) :
    HasEnergyOn p D l r (fun z => a z.2 * u (z.1, T z.2))
      (fun z => a z.2 • G (z.1, T z.2)) := by
  refine ⟨memLp_clock_smul hlr hT hJ ha hE.value_memLp,
    memLp_clock_smul hlr hT hJ ha hE.gradient_memLp, ?_⟩
  filter_upwards [(time_chart_quasiMeasurePreserving hT hJ hlr).ae hE.weakGradient] with t ht
  exact FunctionSpaces.Internal.weakGradient_smul (a t) ht

/-- Coherent raw gradient and full local spatial energy under the smooth
chart. -/
private theorem rawEnergy_time_chart {n : ℕ} {p : Exponent} {D : Set (Space n)} {l r : ℝ}
    (hlr : l < r) {T a : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hJ : ∀ t, 0 < deriv T t) (ha : Continuous a)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (spaceTimeCylinder D (T l) (T r)) u G) :
    Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (spaceTimeCylinder D l r)
      (fun z => a z.2 * u (z.1, T z.2)) (fun z => a z.2 • G (z.1, T z.2)) := by
  have hq := cylinder_chart_quasiMeasurePreserving D hT hJ hlr.le
  have ha' : AEStronglyMeasurable (fun z : Space n × ℝ => a z.2)
      (volume.restrict (spaceTimeCylinder D l r)) := (ha.comp continuous_snd).aestronglyMeasurable
  refine ⟨ha'.mul (hu.1.comp_quasiMeasurePreserving hq),
    ha'.smul (hu.2.1.comp_quasiMeasurePreserving hq), ?_⟩
  intro B hB hBc s c hsc hbox
  have hm := strictMono_of_deriv_pos hJ
  have hsubset : closure B ×ˢ Icc (T s) (T c) ⊆ spaceTimeCylinder D (T l) (T r) := by
    intro z hz
    have hs := hbox (show (z.1, s) ∈ closure B ×ˢ Icc s c from ⟨hz.1, le_rfl, hsc.le⟩)
    have hc := hbox (show (z.1, c) ∈ closure B ×ˢ Icc s c from ⟨hz.1, hsc.le, le_rfl⟩)
    exact ⟨hs.1, (hm hs.2.1).trans_le hz.2.1, hz.2.2.trans_lt (hm hc.2.2)⟩
  exact energyOn_time_chart hsc.le hT hJ ha (hu.2.2 B hB hBc (T s) (T c) (hm hsc) hsubset)

/-- A smooth time chart with positive derivative has a smooth inverse on each image interval. -/
private theorem exists_smooth_clock_inverse {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hJ : ∀ t, 0 < deriv T t) (s c : ℝ) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioo (T s) (T c)) ∧
      InvOn θ T (Ioo s c) (Ioo (T s) (T c)) := by
  classical
  have hm := strictMono_of_deriv_pos hJ
  let θ := Function.invFun T
  have hleft := Function.leftInverse_invFun hm.injective
  have himg := hT.continuous.image_Ioo_of_strictMono hm (a := s) (b := c)
  refine ⟨θ, ?_, ⟨fun _ _ => hleft _, ?_⟩⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := himg.symm ▸ hy
    have hfd := (hT.differentiable (by simp) x).hasDerivAt.hasFDerivAt_equiv (hJ x).ne'
    have hTc : ContDiffAt ℝ ∞ T x := hT.contDiffAt
    let e := hTc.toOpenPartialHomeomorph T hfd (by simp)
    have htarget : T x ∈ e.target := ContDiffAt.image_mem_toOpenPartialHomeomorph_target _ _ _
    have hsmooth : ContDiffAt ℝ ∞ e.symm (T x) := hTc.to_localInverse hfd (by simp)
    apply (hsmooth.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [e.open_target.mem_nhds htarget] with y hy
    have hh := congrArg θ (e.right_inv hy)
    change θ (T (e.symm y)) = θ y at hh
    exact hh.symm.trans (hleft _)
  · intro y hy
    obtain ⟨x, _, rfl⟩ := himg.symm ▸ hy
    exact congrArg T (hleft x)


open FunctionSpaces (ValueLp spatialMeasure DirichletSpace)
open FunctionSpaces.Evolution (Time timeMeasure DirichletDual HPath ClosedTime)
open FunctionSpaces.Internal.Evolution (HasDistributionalTimeDerivative)

/-- The time map induced by a strictly increasing function on an open interval subtype. -/
@[expose] def clockTime {T : ℝ → ℝ} (hT : StrictMono T) {l r : ℝ} (t : Time l r) :
    Time (T l) (T r) := ⟨T t.val, hT t.property.1, hT t.property.2⟩

/-- Dominated pushforward of the open-time subtype measure used by the
dual derivative. -/
private theorem map_clockTime_le {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hJ : ∀ t, 0 < deriv T t) {l r : ℝ} (hlr : l ≤ r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ Measure.map (clockTime (strictMono_of_deriv_pos hJ))
      (timeMeasure l r) ≤ C • timeMeasure (T l) (T r) := by
  obtain ⟨C, hC, hmap⟩ := map_time_le_smul hT hJ hlr
  refine ⟨C, hC, ?_⟩
  let V := clockTime (l := l) (r := r) (strictMono_of_deriv_pos hJ)
  have he : MeasurableEmbedding (Subtype.val : Time (T l) (T r) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  have hV : Measurable V := (hT.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  have hmap' : Measure.map (Subtype.val : Time (T l) (T r) → ℝ) (Measure.map V (timeMeasure l r)) ≤
      Measure.map (Subtype.val : Time (T l) (T r) → ℝ) (C • timeMeasure (T l) (T r)) := by
    rw [Measure.map_smul _ he.measurable.aemeasurable, Measure.map_map he.measurable hV]
    change Measure.map (T ∘ (Subtype.val : Time l r → ℝ)) _ ≤ _
    rw [← Measure.map_map hT.continuous.measurable measurable_subtype_coe]
    simpa only [timeMeasure, map_comap_subtype_coe measurableSet_Ioo] using hmap
  refine Measure.le_iff.mpr fun S hS => ?_
  have h := hmap' (Subtype.val '' S)
  rw [he.map_apply, he.map_apply, he.injective.preimage_image] at h
  exact h

/-- A scalar time test pushes forward with the amplitude. Its derivative acquires the inverse time
Jacobian. -/
private theorem exists_clock_time_test {T a : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hJ : ∀ t, 0 < deriv T t) (ha : ContDiff ℝ ∞ a) {l r : ℝ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ Ioo l r) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo (T l) (T r) ∧
      ∀ t ∈ Ioo l r, ψ (T t) = a t * φ t ∧
        deriv T t * deriv ψ (T t) = deriv a t * φ t + a t * deriv φ t := by
  classical
  have hm := strictMono_of_deriv_pos hJ
  obtain ⟨θ, hθ, hi⟩ := exists_smooth_clock_inverse hT hJ l r
  let K := T '' tsupport φ
  let body := (a * φ) ∘ θ
  let ψ := (Ioo (T l) (T r)).indicator body
  have hK : IsCompact K := hcφ.isCompact.image hT.continuous
  have hKI : K ⊆ Ioo (T l) (T r) := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨hm (hsφ hx).1, hm (hsφ hx).2⟩
  have hs : tsupport ψ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    have hxI : x ∈ Ioo (T l) (T r) := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    have hφx : φ (θ x) ≠ 0 := by
      intro hz
      exact hx (by simp [ψ, body, hxI, hz])
    exact ⟨θ x, subset_tsupport _ hφx, hi.2 hxI⟩
  have hψ : ContDiff ℝ ∞ ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Ioo (T l) (T r)
    · apply ((ha.mul hφ).contDiffAt.comp x ((hθ x hx).contDiffAt (isOpen_Ioo.mem_nhds hx))).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun hz => hx (hKI hz))] with y hy
      exact image_eq_zero_of_notMem_tsupport (fun hz => hy (hs hz))
  have hv (t : ℝ) (ht : t ∈ Ioo l r) : ψ (T t) = a t * φ t := by
    simp [ψ, body, indicator_of_mem (show T t ∈ Ioo (T l) (T r) from
      ⟨hm ht.1, hm ht.2⟩), hi.1 ht]
  refine ⟨ψ, hψ, hK.of_isClosed_subset (isClosed_tsupport ψ) hs, hs.trans hKI, ?_⟩
  intro t ht
  refine ⟨hv t ht, ?_⟩
  have hEq : ψ ∘ T =ᶠ[𝓝 t] a * φ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact hv x hx
  have hder := ((hψ.differentiable (by simp) (T t)).hasDerivAt.comp t
    (hT.differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq hEq.symm
  rw [mul_comm, ← hder.deriv]
  exact ((ha.differentiable (by simp) t).hasDerivAt.mul
    (hφ.differentiable (by simp) t).hasDerivAt).deriv

/-- Integral substitution on open time subtypes. -/
private theorem integral_clockTime {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hJ : ∀ t, 0 < deriv T t) {l r : ℝ} (F : Time (T l) (T r) → ℝ) :
    (∫ t, F t ∂timeMeasure (T l) (T r)) =
      ∫ t, deriv T t.val * F (clockTime (strictMono_of_deriv_pos hJ) t) ∂timeMeasure l r := by
  let hm := strictMono_of_deriv_pos hJ
  let g : ℝ → ℝ := fun x => if hx : x ∈ Ioo (T l) (T r) then F ⟨x, hx⟩ else 0
  have hi := Regularity.Internal.LocalEnergy.Degenerate.integral_nonlinear_time_change
    (hT.continuous.image_Ioo_of_strictMono hm (a := l) (b := r))
    (fun t _ => (hT.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
    hm.injective.injOn (fun t _ => hJ t) (g := g)
  rw [← integral_subtype_comap measurableSet_Ioo, ← integral_subtype_comap measurableSet_Ioo] at hi
  simpa only [timeMeasure, clockTime, g, dif_pos, Subtype.coe_prop, Subtype.coe_eta,
    show ∀ t : Time l r, T t.val ∈ Ioo (T l) (T r) from fun t => (clockTime hm t).property] using hi

/-- The time map induced by a strictly increasing function on a closed interval subtype. -/
@[expose] def clockClosedTime {T : ℝ → ℝ} (hT : StrictMono T) {s c : ℝ} (t : ClosedTime s c) :
    ClosedTime (T s) (T c) :=
  ⟨T t.val, hT.monotone t.property.1, hT.monotone t.property.2⟩

/-- For a positive spatial dilation, a continuous strictly increasing time map and continuous
amplitude, pull back the continuous L² path and multiply it by the amplitude. -/
@[expose] def smoothClockPath {n : ℕ} {D : Set (Space n)} {s c : ℝ}
    (x₀ : Space n) {r : ℝ} (hr : 0 < r) {T a : ℝ → ℝ}
    (hT : Continuous T) (hmono : StrictMono T) (ha : Continuous a)
    (P : HPath D (T s) (T c)) : HPath (affineSpace x₀ r ⁻¹' D) s c :=
  ⟨fun t => a t.val • affineValueMap (x₀, 0) hr D (P (clockClosedTime hmono t)), by
    have hc : Continuous (clockClosedTime hmono (s := s) (c := c)) :=
      (hT.comp continuous_subtype_val).subtype_mk _
    exact (ha.comp continuous_subtype_val).smul
      ((affineValueMap (x₀, 0) hr D).continuous.comp (P.continuous.comp hc))⟩

/-- Under a positive spatial dilation, a continuous strictly increasing time map and continuous
amplitude, the transformed L² path at each closed time has the amplitude-weighted pullback as
its almost-everywhere representative. -/
theorem smoothClockPath_ae {n : ℕ} {D : Set (Space n)} {s c : ℝ}
    (x₀ : Space n) {r : ℝ} (hr : 0 < r) {T a : ℝ → ℝ}
    (hT : Continuous T) (hmono : StrictMono T) (ha : Continuous a)
    (P : HPath D (T s) (T c)) (t : ClosedTime s c) :
    (smoothClockPath x₀ hr hT hmono ha P t : Space n → ℝ) =ᵐ[spatialMeasure (affineSpace x₀ r ⁻¹' D)]
      fun x => a t.val * P (clockClosedTime hmono t) (affineSpace x₀ r x) := by
  let v := P (clockClosedTime hmono t)
  let L := affineValueMap (x₀, 0) hr D
  filter_upwards [Lp.coeFn_smul (a t.val) (L v), affineValueMap_ae (x₀, 0) hr v]
    with x hx hv
  change (a t.val • L v) x = a t.val * v (affineSpace x₀ r x)
  rw [hx]
  exact congrArg (a t.val * ·) hv

/-- For a positive spatial dilation, a continuous strictly increasing time map and continuous
amplitude, slice identification is equivalent before and after the change at each closed time
with positive amplitude. -/
theorem isIdentifiedSlice_smooth_clock_iff {n : ℕ} {D : Set (Space n)} {s c : ℝ}
    (x₀ : Space n) {r : ℝ} (hr : 0 < r) {T a : ℝ → ℝ}
    (hT : Continuous T) (hmono : StrictMono T) (ha : Continuous a)
    {u : Space n × ℝ → ℝ} (P : HPath D (T s) (T c)) (t : ClosedTime s c)
    (hat : 0 < a t.val) :
    IsIdentifiedSlice (fun z => a z.2 * u (x₀ + r • z.1, T z.2))
        (smoothClockPath x₀ hr hT hmono ha P) t ↔
      IsIdentifiedSlice u P (clockClosedTime hmono t) := by
  let v := P (clockClosedTime hmono t)
  change (∀ᵐ x ∂spatialMeasure (affineSpace x₀ r ⁻¹' D),
    a t.val * u (affineSpace x₀ r x, T t.val) = smoothClockPath x₀ hr hT hmono ha P t x) ↔
      ∀ᵐ x ∂spatialMeasure D, u (x, T t.val) = v x
  rw [← ae_affine_slice_iff (x₀, 0) hr D (fun x => u (x, T t.val) = v x)]
  apply Filter.eventually_congr
  filter_upwards [smoothClockPath_ae x₀ hr hT hmono ha P t] with x hx
  rw [hx, mul_right_inj' hat.ne']

/-- For a positive spatial dilation and continuous strictly increasing time map, initial trace
identification is preserved in both directions after multiplying the pulled-back datum by the
continuous amplitude, positive at the initial time. -/
theorem hasInitialTrace_smooth_clock_iff {n : ℕ} {D : Set (Space n)} {s c : ℝ}
    (x₀ : Space n) {r : ℝ} (hr : 0 < r) {T a : ℝ → ℝ}
    (hT : Continuous T) (hmono : StrictMono T) (ha : Continuous a)
    (P : HPath D (T s) (T c)) (hsc : s ≤ c) (v : ValueLp D) (has : 0 < a s) :
    HasInitialTrace (smoothClockPath x₀ hr hT hmono ha P) hsc
        (a s • affineValueMap (x₀, 0) hr D v) ↔
      HasInitialTrace P (hmono.monotone hsc) v := by
  let t₀ : ClosedTime (T s) (T c) := ⟨T s, le_rfl, hmono.monotone hsc⟩
  change a s • affineValueMap (x₀, 0) hr D (P t₀) =
    a s • affineValueMap (x₀, 0) hr D v ↔ P t₀ = v
  constructor
  · intro h
    have he := (smul_right_injective (ValueLp (affineSpace x₀ r ⁻¹' D)) has.ne') h
    apply Lp.ext
    have h₁ := (ae_le_affineValueMap_iff (x₀, 0) hr one_pos (P t₀) v).mp (by rw [he])
    have h₂ := (ae_le_affineValueMap_iff (x₀, 0) hr one_pos v (P t₀)).mp (by rw [he])
    filter_upwards [h₁, h₂] with x hx hy using le_antisymm hx hy
  · rintro rfl
    rfl

set_option maxHeartbeats 800000 in
/-- In dimension at least two and the energy exponent range, transport full energy on a closed
window with bounded open spatial carriers, smooth time and amplitude, a positive dilation and
positive time derivative. On the open time interval, the dual derivative is the pulled-back
derivative times a*T' with the inverse spatial Jacobian, plus the amplitude-derivative
contribution from the value. -/
theorem exists_isFullEnergyOn_smooth_clock {n : ℕ} {hn : 2 ≤ n} {p : Exponent}
    {hp : IsEnergyExponent n p} {D : Set (Space n)} {s c : ℝ} (hsc : s < c)
    (x₀ : Space n) {r : ℝ} (hr : 0 < r)
    {T a : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hJ : ∀ t, 0 < deriv T t)
    (ha : ContDiff ℝ ∞ a)
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hE : IsOpen (affineSpace x₀ r ⁻¹' D)} {hbE : Bornology.IsBounded (affineSpace x₀ r ⁻¹' D)}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {P : HPath D (T s) (T c)} {z : Time (T s) (T c) → Sobolev p hD}
    {d : Time (T s) (T c) → DirichletDual hn p hD hb}
    (hP : IsFullEnergyOn hn p hD hb hp u G P z d)
    (henergy : HasEnergyOn p D (T s) (T c) u G) :
    let hm := strictMono_of_deriv_pos hJ
    let P' := smoothClockPath x₀ hr hT.continuous hm ha.continuous P
    ∃ (J : DirichletSpace hn p hE hbE →L[ℝ] DirichletSpace hn p hD hb)
      (z' : Time s c → Sobolev p hE) (d' : Time s c → DirichletDual hn p hE hbE),
      (∀ w, (J w).scalarLp =ᵐ[spatialMeasure D] fun x =>
        w.scalarLp ((affineSpaceHomeomorph x₀ hr).symm x)) ∧
      IsFullEnergyOn hn p hE hbE hp (fun z => a z.2 * u (x₀ + r • z.1, T z.2))
        (fun z => (a z.2 * r) • G (x₀ + r • z.1, T z.2)) P' z' d' ∧
      ∀ t w, d' t w = (a t.val * deriv T t.val) * ((r ^ n)⁻¹ * d (clockTime hm t) (J w)) +
        deriv a t.val * DirichletSpace.hToDual hp
          (affineValueMap (x₀, 0) hr D (P (clockClosedTime hm (Time.toClosed t)))) w := by
  intro hm P'
  let V := clockTime (l := s) (r := c) hm
  let W := clockClosedTime (s := s) (c := c) hm
  have hW : Continuous W := (hT.continuous.comp continuous_subtype_val).subtype_mk _
  let L := affineValueMap (x₀, 0) hr D
  let I := DirichletSpace.hToDual (hn := hn) (ho := hE) (hb := hbE) hp
  obtain ⟨J, hpush⟩ := exists_affine_push_dirichlet (p := p) (hn := hn) (x₀, 0) hr hD hb hE hbE
  let Jstar : DirichletDual hn p hD hb →L[ℝ] DirichletDual hn p hE hbE :=
    (r ^ n)⁻¹ • (ContinuousLinearMap.compL ℝ _ _ ℝ).flip J
  obtain ⟨C, hC, hmap⟩ := map_clockTime_le hT hJ hsc.le
  have hV : Measurable V := (hT.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  have hVp : QuasiMeasurePreserving V (timeMeasure s c) (timeMeasure (T s) (T c)) :=
    ⟨hV.aemeasurable, (Measure.absolutelyContinuous_of_le hmap).trans Measure.smul_absolutelyContinuous⟩
  have hd : MemLp (d ∘ V) (ENNReal.ofReal p.conjugate) (timeMeasure s c) :=
    (hP.full.2.1.of_measure_le_smul hC hmap).comp_of_map hV.aemeasurable
  rw [← Exponent.dual_q] at hd
  let : CompactSpace (ClosedTime s c) := isCompact_iff_compactSpace.mp isCompact_Icc
  have htop {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {f : ClosedTime s c → E}
      (hf : Continuous f) : MemLp (fun t : Time s c => f (Time.toClosed t)) ⊤ (timeMeasure s c) := by
    obtain ⟨M, hM⟩ := (isCompact_range hf.norm).bddAbove
    have hm : Measurable (Time.toClosed : Time s c → ClosedTime s c) :=
      measurable_subtype_coe.subtype_mk
    apply memLp_top_of_bound ((hf.aestronglyMeasurable_of_compactSpace (μ := Measure.map Time.toClosed (timeMeasure s c))).comp_aemeasurable hm.aemeasurable) M
    exact Eventually.of_forall fun t => hM (mem_range_self (Time.toClosed t))
  let amp : ClosedTime s c → ℝ := fun t => a t.val * deriv T t.val
  have hamp : Continuous amp :=
    (ha.continuous.mul (hT.continuous_deriv (by simp))).comp continuous_subtype_val
  let reaction : ClosedTime s c → DirichletDual hn p hE hbE :=
    fun t => deriv a t.val • I (L (P (W t)))
  have hreaction : Continuous reaction :=
    ((ha.continuous_deriv (by simp)).comp continuous_subtype_val).smul
      (I.continuous.comp (L.continuous.comp (P.continuous.comp hW)))
  let da : Time s c → DirichletDual hn p hE hbE :=
    (fun t => amp (Time.toClosed t)) • (Jstar ∘ d ∘ V)
  let dr : Time s c → DirichletDual hn p hE hbE := reaction ∘ Time.toClosed
  let d' := da + dr
  have hda : MemLp da p.dual.q (timeMeasure s c) :=
    MemLp.smul (p := ⊤) (q := p.dual.q) (r := p.dual.q) (htop hamp) (Jstar.comp_memLp' hd)
  have hdr : MemLp dr p.dual.q (timeMeasure s c) := (htop hreaction).mono_exponent le_top
  have hd' : MemLp d' p.dual.q (timeMeasure s c) := MemLp.add (f := da) (g := dr) hda hdr
  have hder : HasDistributionalTimeDerivative hn p hE hbE
      ((isEnergyExponent_iff n p).mp hp) P' d' := by
    intro w φ hφ hcφ hsφ
    obtain ⟨ψ, hψ, hcψ, hsψ, hψeq⟩ := exists_clock_time_test hT hJ ha hφ hcφ hsφ
    let hcrit := (isEnergyExponent_iff n p).mp hp
    let w₂ := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hcrit w
    let w₂phys := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hcrit (J w)
    let X : Time (T s) (T c) → ℝ := fun t => inner ℝ (L (P.interior t)) w₂
    have hXeq (t : Time (T s) (T c)) :
        X t = (r ^ n)⁻¹ * inner ℝ (P.interior t) w₂phys :=
      inner_affineValueMap (hp := hp) (x₀, 0) hr J (fun w => (hpush w).1) w (P.interior t)
    have h : (∫ t, X t * deriv ψ t.val ∂timeMeasure (T s) (T c)) =
        -(∫ t, Jstar (d t) w * ψ t.val ∂timeMeasure (T s) (T c)) := by
      simp only [hXeq, show ∀ v : DirichletDual hn p hD hb, Jstar v w = (r ^ n)⁻¹ * v (J w)
        from fun _ => rfl, mul_assoc, integral_const_mul]
      rw [hP.full.2.2.2 (J w) ψ hψ hcψ hsψ, mul_neg]
    rw [integral_clockTime hT hJ (fun t => X t * deriv ψ t.val),
      integral_clockTime hT hJ (fun t => Jstar (d t) w * ψ t.val)] at h
    let F : Time s c → ℝ := fun t => a t.val * X (V t) * deriv φ t.val
    let R : Time s c → ℝ := fun t => deriv a t.val * X (V t) * φ t.val
    let S : Time s c → ℝ := fun t => (a t.val * deriv T t.val) * Jstar (d (V t)) w * φ t.val
    let Xc : ClosedTime s c → ℝ := fun t => inner ℝ (L (P (W t))) w₂
    have hXc : Continuous Xc := (L.continuous.comp (P.continuous.comp hW)).inner continuous_const
    have hX : MemLp (fun t : Time s c => X (V t)) ⊤ (timeMeasure s c) := by
      change MemLp (fun t : Time s c => Xc (Time.toClosed t)) ⊤ (timeMeasure s c)
      exact htop hXc
    have hφb (g : ℝ → ℝ) (h : Continuous g) :
        MemLp (fun t : Time s c => g t.val) ⊤ (timeMeasure s c) :=
      htop (h.comp continuous_subtype_val)
    have hFi : Integrable F (timeMeasure s c) := by
      have hAX : MemLp (fun t : Time s c => a t.val * X (V t)) ⊤ (timeMeasure s c) :=
        MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) (hφb a ha.continuous) hX
      exact (MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤)
        hAX (hφb (deriv φ) (hφ.continuous_deriv (by simp)))).integrable le_top
    have hRi : Integrable R (timeMeasure s c) := by
      have hAX : MemLp (fun t : Time s c => deriv a t.val * X (V t)) ⊤ (timeMeasure s c) :=
        MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) (hφb (deriv a) (ha.continuous_deriv (by simp))) hX
      exact (MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hAX (hφb φ hφ.continuous)).integrable le_top
    have hSi : Integrable S (timeMeasure s c) := by
      let eval : DirichletDual hn p hE hbE →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
      have hm : MemLp (fun t => Jstar (d (V t)) w) p.dual.q (timeMeasure s c) :=
        (eval.comp Jstar).comp_memLp' hd
      let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
      exact (MemLp.mul (p := ⊤) (q := p.dual.q) (r := p.dual.q)
        (hφb _ (ha.continuous.mul (hT.continuous_deriv (by simp)))) hm).integrable_mul
          ((hφb φ hφ.continuous).mono_exponent le_top :
            MemLp (fun t : Time s c => φ t.val) p.q (timeMeasure s c))
    have hL : (fun t : Time s c => deriv T t.val * (X (V t) * deriv ψ (T t.val))) =
        fun t => F t + R t := by
      funext t
      dsimp only [F, R]
      rw [mul_left_comm, (hψeq t.val t.property).2]
      ring
    have hR : (fun t : Time s c => deriv T t.val * (Jstar (d (V t)) w * ψ (T t.val))) = S := by
      funext t
      dsimp only [S]
      rw [(hψeq t.val t.property).1]
      ring
    change (∫ t, deriv T t.val * (X (V t) * deriv ψ (T t.val)) ∂timeMeasure s c) =
      -(∫ t, deriv T t.val * (Jstar (d (V t)) w * ψ (T t.val)) ∂timeMeasure s c) at h
    rw [hL, hR, integral_add hFi hRi] at h
    have hleft (t : Time s c) : inner ℝ (P'.interior t) w₂ * deriv φ t.val = F t := by
      change inner ℝ (a t.val • L (P.interior (V t))) w₂ * deriv φ t.val = F t
      rw [real_inner_smul_left]
    have hright (t : Time s c) : d' t w * φ t.val = S t + R t := by
      change ((a t.val * deriv T t.val) * Jstar (d (V t)) w +
        deriv a t.val * X (V t)) * φ t.val = _
      dsimp only [S, R]
      ring
    change (∫ t, inner ℝ (P'.interior t) w₂ * deriv φ t.val ∂timeMeasure s c) =
      -(∫ t, d' t w * φ t.val ∂timeMeasure s c)
    simp_rw [hleft, hright]
    rw [integral_add hSi hRi]
    linarith only [h]
  have hspatial := hasEnergyOn_affine (a := T s) (c := T c) (x₀, 0) hr one_pos one_pos
    (by simpa only [one_mul, zero_add] using henergy)
  have he := energyOn_time_chart hsc.le hT hJ ha.continuous hspatial
  have he' : HasEnergyOn p (affineSpace x₀ r ⁻¹' D) s c
      (fun z => a z.2 * u (x₀ + r • z.1, T z.2))
      (fun z => (a z.2 * r) • G (x₀ + r • z.1, T z.2)) := by
    simpa only [scaledValue, scaledGradient, affineSpaceTime, inv_one,
      div_one, one_mul, zero_add, smul_smul] using he
  obtain ⟨z', hz'⟩ := exists_fullEnergyOn_of_energyOn (P := P') hsc he'
    (hd := (Exponent.dual_q p) ▸ hd') (hder := hder) (hP := by
      filter_upwards [hVp.ae hP.slices] with t ht
      have hslice := (ae_affine_slice_iff (x₀, 0) hr D
        (fun x => u (x, T t.val) = P.interior (V t) x)).mpr ht.1
      filter_upwards [hslice, smoothClockPath_ae x₀ hr hT.continuous hm ha.continuous P (Time.toClosed t)]
        with x hx hpath
      change a t.val * u (affineSpace x₀ r x, T t.val) = P' (Time.toClosed t) x
      rw [hpath, hx]
      rfl)
  exact ⟨J, z', d', fun w => (hpush w).1, hz'.toIsFullEnergyOn, fun _ _ => rfl⟩

/-- A smooth multiplier of a compact test still has an integrable value
pairing in the local energy class. -/
private theorem integrable_value_mul_smooth_test {n : ℕ} {p : Exponent}
    {V : Set (Space n × ℝ)} {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hV : IsOpen V) (hw : HasEnergyOnOpen p V w G) {b : Space n × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (φ : Analysis.smoothTestSubmodule V) :
    Integrable (fun z => b z * w z * φ.val z) (volume.restrict V) := by
  have hs : tsupport (b * φ.val) ⊆ tsupport φ.val := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hn
    exact hz (mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hn))
  let ψ : Analysis.smoothTestSubmodule V :=
    ⟨b * φ.val, hb.mul φ.property.1, φ.property.2.1.isCompact.of_isClosed_subset
      (isClosed_tsupport _) hs, hs.trans φ.property.2.2⟩
  apply (Raw.HasEnergyOnOpen.integrable_value_mul_test hV hw ψ).congr
  exact Eventually.of_forall fun z => by
    change w z * (b z * φ.val z) = _
    ring

/-- Signed residual transport in the time variable.
Each test is pushed forward with the amplitude multiplier. -/
private theorem integral_weakResidual_time_chart {n : ℕ} {p : Exponent} {D : Set (Space n)}
    (hD : IsOpen D) {l c : ℝ} (hlc : l < c)
    {T a : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hJ : ∀ t, 0 < deriv T t)
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ t, 0 < a t)
    {A : StructureOperator n} {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : HasEnergyOnOpen p (spaceTimeCylinder D (T l) (T c)) u G)
    (hWeakTests : HasIntegrableTests A (spaceTimeCylinder D (T l) (T c)) u G)
    (hf : ∀ ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D (T l) (T c)),
      Integrable (fun z => f z * ψ.val z) (volume.restrict (spaceTimeCylinder D (T l) (T c))))
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D l c)) :
    let Q := spaceTimeCylinder D (T l) (T c)
    let V := spaceTimeCylinder D l c
    let B := smoothClockOperator A 0 1 T a one_pos (hT.of_le (by simp)) hJ ha.continuous ha0
    let Φ := fun z : Space n × ℝ => (z.1, T z.2)
    let w := fun z => a z.2 * u (Φ z)
    let Gw := fun z => a z.2 • G (Φ z)
    let g := fun z => a z.2 * deriv T z.2 * f (Φ z) + deriv a z.2 * u (Φ z)
    ∃ ψ : Analysis.smoothTestSubmodule Q,
      (∀ z, z.2 ∈ Ioo l c → ψ.val (Φ z) = a z.2 * φ.val z) ∧
      ((∀ z, 0 ≤ φ.val z) → ∀ z, 0 ≤ ψ.val z) ∧
      Integrable (fun z => g z * φ.val z) (volume.restrict V) ∧
      Integrable (weakIntegrand B w Gw φ.val) (volume.restrict V) ∧
      (∫ z in V, weakIntegrand B w Gw φ.val z) - (∫ z in V, g z * φ.val z) =
        (∫ z in Q, weakIntegrand A u G ψ.val z) - (∫ z in Q, f z * ψ.val z) := by
  intro Q V B Φ w Gw g
  have hV : IsOpen V := hD.prod isOpen_Ioo
  have hm := strictMono_of_deriv_pos hJ
  have himage := hT.continuous.image_Ioo_of_strictMono hm (a := l) (b := c)
  obtain ⟨θ, hθ, hi⟩ := exists_smooth_clock_inverse hT hJ l c
  obtain ⟨ψ, hψ, hψ0⟩ := exists_pushed_time_test D hT.continuous hθ ha
    (fun t => (ha0 t).le) (himage ▸ mapsTo_image _ _) hi φ
  have hμ (s t : ℝ) : cylinderMeasure D s t = volume.restrict (spaceTimeCylinder D s t) :=
    Measure.prod_restrict D (Ioo s t)
  let F := fun z => weakIntegrand A u G ψ.val z - f z * ψ.val z
  have hFweak := hWeakTests ψ
  have hFsrc := hf ψ
  have hF : Integrable F (cylinderMeasure D (T l) (T c)) := by
    rw [cylinderMeasure, Measure.prod_restrict]
    exact hFweak.sub hFsrc
  have hJF := memLp_clock_smul hlc.le hT hJ (hT.continuous_deriv (by simp))
    (memLp_one_iff_integrable.mpr hF)
  have hJF' : Integrable (fun z => deriv T z.2 * F (Φ z)) (volume.restrict V) := by
    simpa only [V, Φ, hμ, smul_eq_mul] using memLp_one_iff_integrable.mp hJF
  have hfPair : Integrable (fun z => a z.2 * deriv T z.2 * f (Φ z) * φ.val z)
      (volume.restrict V) := by
    have hfC : Integrable (fun z => f z * ψ.val z) (cylinderMeasure D (T l) (T c)) :=
      hμ _ _ ▸ hFsrc
    have h := memLp_clock_smul hlc.le hT hJ (hT.continuous_deriv (by simp))
      (memLp_one_iff_integrable.mpr hfC)
    rw [memLp_one_iff_integrable, hμ] at h
    apply h.congr
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    rw [smul_eq_mul, hψ z hz.2]
    ring
  have hrSmooth : ContDiff ℝ ∞ (fun z : Space n × ℝ => deriv a z.2 / a z.2) :=
    (((contDiff_infty_iff_deriv.mp ha).2).div ha (fun t => (ha0 t).ne')).comp contDiff_snd
  have hrPair := integrable_value_mul_smooth_test hV
    (rawEnergy_time_chart hlc hT hJ ha.continuous hu) hrSmooth φ
  have hrPair' : Integrable (fun z => deriv a z.2 * u (Φ z) * φ.val z) (volume.restrict V) :=
    hrPair.congr (Eventually.of_forall fun z => by
      change deriv a z.2 / a z.2 * (a z.2 * u (Φ z)) * φ.val z = _
      rw [← mul_assoc, div_mul_cancel₀ _ (ha0 z.2).ne'])
  have hg : Integrable (fun z => g z * φ.val z) (volume.restrict V) := by
    apply (hfPair.add hrPair').congr
    exact Eventually.of_forall fun z => (add_mul _ _ _).symm
  have hEq : (fun z => weakIntegrand B w Gw φ.val z - g z * φ.val z) =ᵐ[volume.restrict V]
      fun z => deriv T z.2 * F (Φ z) := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    obtain ⟨ht, hx⟩ := pushed_time_test_derivatives (hT.differentiable (by simp))
      (ha.differentiable (by simp)) (φ.property.1.differentiable (by simp))
      (ψ.property.1.differentiable (by simp)) hψ z hz.2 (hJ z.2).ne'
    have hBal := weakIntegrand_clock_at A (0 : Space n) (r := 1) (m := 1)
      T a (deriv a) one_pos (hT.of_le (by simp)) hJ ha.continuous ha0 one_pos u G φ.val ψ.val z
      (by simpa only [one_smul, zero_add, one_mul] using ht)
      (by simpa only [one_smul, zero_add, one_mul, div_one] using hx)
    simp only [one_smul, zero_add, mul_one, one_mul] at hBal
    change weakIntegrand B w Gw φ.val z = _ at hBal
    dsimp only [F]
    rw [hBal, show ψ.val (Φ z) = _ from hψ z hz.2]
    dsimp only [g]
    ring
  have hResidual := hJF'.congr hEq.symm
  have hWeak : Integrable (weakIntegrand B w Gw φ.val) (volume.restrict V) :=
    (hResidual.add hg).congr (Eventually.of_forall fun z => sub_add_cancel _ _)
  have hChange := integral_time_chart D himage
    (fun t _ => ((hT.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt)
    hm.injective.injOn (fun t _ => hJ t) F hF (memLp_one_iff_integrable.mp hJF)
  have hChange' : (∫ z in Q, F z) = ∫ z in V, deriv T z.2 * F (Φ z) := by
    simpa only [Q, V, Φ, hμ]
      using hChange
  refine ⟨ψ, hψ, hψ0, hg, hWeak, ?_⟩
  rw [← integral_sub hWeak hg, integral_congr_ae hEq, ← hChange']
  exact integral_sub hFweak hFsrc

/-- The spatial part of the chart for `eq:coefficient-scaling` (forthcoming revision of
arXiv:2610.26466) has unit time and height factors. -/
private theorem affineSpaceTime_one {n : ℕ} (x₀ : Space n) (r : ℝ) (z : Space n × ℝ) :
    affineSpaceTime x₀ 0 r 1 z = (x₀ + r • z.1, z.2) := by
  simp [affineSpaceTime, Equation.LocalEnergy.Scaling.affineSpace,
    Equation.LocalEnergy.Scaling.affineTime]

/-- Composing the spatial affine field with the time-only smooth clock
gives the joint field. -/
private theorem smoothClockOperator_spatial {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (x₀ : Space n) {r : ℝ} (hr : 0 < r) (T a : ℝ → ℝ)
    (hT : ContDiff ℝ 1 T) (hJ : ∀ t, 0 < deriv T t) (haC : Continuous a)
    (ha : ∀ t, 0 < a t) :
    smoothClockOperator (positiveTimedAffineOperator p A (x₀, 0) r 1 1 hr one_pos one_pos)
      0 1 T a one_pos hT hJ haC ha =
      smoothClockOperator A x₀ r T a hr hT hJ haC ha := by
  funext z ξ
  simp only [smoothClockOperator, positiveTimedAffineOperator, positiveAffineOperator,
    affineOperator, one_smul, zero_add, div_one, mul_one, affineSpaceTime_one, smul_smul]
  have hscale := affine_flux_factor p hr (q := 1) one_pos (s := 1) one_pos
  simp only [div_one] at hscale
  rw [← mul_assoc, mul_assoc (a z.2 * deriv T z.2), hscale]
  simp [div_eq_mul_inv, mul_comm, mul_assoc]

/-- The spatial normalization of the cylinders. -/
private theorem spatial_preimage_cylinder {n : ℕ} (x₀ : Space n) {r : ℝ} (hr : 0 < r)
    (D : Set (Space n)) (l c : ℝ) :
    affineSpaceTime x₀ 0 r 1 ⁻¹' spaceTimeCylinder ((fun x => x₀ + r • x) '' D) l c =
      spaceTimeCylinder D l c := by
  ext z
  have hInj : Function.Injective (fun x : Space n => x₀ + r • x) :=
    fun x y h => (smul_right_injective (Space n) hr.ne') (add_left_cancel h)
  simp [mem_preimage, affineSpaceTime_one, spaceTimeCylinder, hInj.mem_set_image]

/-- On a cylinder with open base, transform the signed weak residual of a structural energy pair
with test-integrable forcing by a positive spatial dilation, smooth time change with positive
derivative and smooth positive amplitude. The transformed residual includes the amplitude
derivative, its test integrals are finite, and the pushed test preserves nonnegativity. -/
theorem integral_weakResidual_smooth_clock {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) {l c : ℝ} (hlc : l < c)
    (x₀ : Space n) {r : ℝ} (hr : 0 < r)
    {T a : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hJ : ∀ t, 0 < deriv T t)
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ t, 0 < a t)
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : HasEnergyOnOpen p
      (spaceTimeCylinder ((fun x : Space n => x₀ + r • x) '' D) (T l) (T c)) u G)
    (hf : ∀ ψ : Analysis.smoothTestSubmodule
        (spaceTimeCylinder ((fun x : Space n => x₀ + r • x) '' D) (T l) (T c)),
      Integrable (fun z => f z * ψ.val z)
        (volume.restrict (spaceTimeCylinder ((fun x : Space n => x₀ + r • x) '' D) (T l) (T c))))
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D l c)) :
    let Q := spaceTimeCylinder ((fun x : Space n => x₀ + r • x) '' D) (T l) (T c)
    let V := spaceTimeCylinder D l c
    let B := smoothClockOperator A x₀ r T a hr (hT.of_le (by simp)) hJ ha.continuous ha0
    let Φ := fun z : Space n × ℝ => (x₀ + r • z.1, T z.2)
    let w := fun z => a z.2 * u (Φ z)
    let Gw := fun z => (a z.2 * r) • G (Φ z)
    let g := fun z => a z.2 * deriv T z.2 * f (Φ z) + deriv a z.2 * u (Φ z)
    ∃ ψ : Analysis.smoothTestSubmodule Q,
      (∀ z, z.2 ∈ Ioo l c → ψ.val (Φ z) = a z.2 * φ.val z) ∧
      ((∀ z, 0 ≤ φ.val z) → ∀ z, 0 ≤ ψ.val z) ∧
      (∀ z, z.2 ∈ Ioo l c → testTimeDerivative ψ.val (Φ z) =
        (deriv a z.2 * φ.val z + a z.2 * testTimeDerivative φ.val z) / deriv T z.2) ∧
      (∀ z, z.2 ∈ Ioo l c → testSpatialGradient ψ.val (Φ z) =
        (a z.2 / r) • testSpatialGradient φ.val z) ∧
      Integrable (weakIntegrand A u G ψ.val) (volume.restrict Q) ∧
      Integrable (fun z => g z * φ.val z) (volume.restrict V) ∧
      Integrable (weakIntegrand B w Gw φ.val) (volume.restrict V) ∧
      (∫ z in V, weakIntegrand B w Gw φ.val z) - (∫ z in V, g z * φ.val z) =
        (r ^ n)⁻¹ * ((∫ z in Q, weakIntegrand A u G ψ.val z) -
          (∫ z in Q, f z * ψ.val z)) := by
  intro Q V B Φ w Gw g
  have hpre := spatial_preimage_cylinder x₀ hr D (T l) (T c)
  let X := affineSpaceTime x₀ 0 r 1
  let Q₁ := spaceTimeCylinder D (T l) (T c)
  change X ⁻¹' Q = Q₁ at hpre
  let push (ψ₁ : Analysis.smoothTestSubmodule Q₁) :=
    affinePushTest (x₀, 0) hr one_pos Q (hpre.symm ▸ ψ₁)
  have hA := hasEnergyOnOpen_affine (x₀, 0) hr one_pos one_pos hu
  simp only at hA
  rw [hpre] at hA
  let := isPStructure_timedAffineOperator (p := p) (A := A) (ν := ν) (Λ := Λ)
    (x₀, 0) hr one_pos one_pos
  have hWeak := hasIntegrableTests_of_coherent
    (A := positiveTimedAffineOperator p A (x₀, 0) r 1 1 hr one_pos one_pos)
    (ν := positiveAffineTimeMultiplier p r 1 1 hr one_pos one_pos * ν)
    (Λ := positiveAffineTimeMultiplier p r 1 1 hr one_pos one_pos * Λ)
    (hD.prod isOpen_Ioo) hA.coherent
  have hSrc (ψ₁ : Analysis.smoothTestSubmodule Q₁) :
      Integrable (fun z => positiveAffineSource (x₀, 0) r 1 1 f hr one_pos one_pos z * ψ₁.val z)
        (volume.restrict Q₁) := by
    let e := affineSpaceTimeEquiv x₀ 0 hr one_pos
    have hm := e.memLp_map_measure_iff (μ := volume.restrict (X ⁻¹' Q))
      (g := fun z => f z * (push ψ₁).val z) (p := 1)
    rw [show (e : Space n × ℝ → Space n × ℝ) = X from coe_affineSpaceTimeEquiv _ _ _ _,
      intrinsic_affine_jacobian Q x₀ r 1 0 hr one_pos] at hm
    have hi := memLp_one_iff_integrable.mp
      (hm.mp (memLp_one_iff_integrable.mpr ((hf (push ψ₁)).smul_measure ENNReal.ofReal_ne_top)))
    rw [hpre] at hi
    apply hi.congr
    exact Eventually.of_forall fun z => by
      change f (X z) * Equation.LocalEnergy.Scaling.pushedTest x₀ 0 r 1
        (hpre.symm ▸ ψ₁ : Analysis.smoothTestSubmodule (X ⁻¹' Q)).val (X z) =
          positiveAffineSource (x₀, 0) r 1 1 f hr one_pos one_pos z * ψ₁.val z
      rw [Equation.LocalEnergy.Scaling.pushedTest,
        Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply x₀ 0 hr one_pos]
      simp only [positiveAffineSource, affineSource, div_one, one_mul]
      have hcast : (hpre.symm ▸ ψ₁ : Analysis.smoothTestSubmodule (X ⁻¹' Q)).val =
          ψ₁.val := Eq.recOn hpre.symm (motive := fun S h =>
            (h ▸ ψ₁ : Analysis.smoothTestSubmodule S).val = ψ₁.val) rfl
      rw [hcast]
  obtain ⟨ψ₁, hv, hpos, hg, hWeak', heq⟩ :=
    integral_weakResidual_time_chart hD hlc hT hJ ha ha0 hA hWeak hSrc φ
  let ψ₀ : Analysis.smoothTestSubmodule (X ⁻¹' Q) := hpre.symm ▸ ψ₁
  let ψ := affinePushTest (x₀, 0) hr one_pos Q ψ₀
  have hψ₀ : ψ₀.val = ψ₁.val :=
    Eq.recOn hpre.symm (motive := fun S h =>
      (h ▸ ψ₁ : Analysis.smoothTestSubmodule S).val = ψ₁.val) rfl
  have hval (z : Space n × ℝ) : ψ.val (affineSpaceTime x₀ 0 r 1 z) = ψ₁.val z := by
    change Equation.LocalEnergy.Scaling.pushedTest x₀ 0 r 1 ψ₀.val
      (affineSpaceTime x₀ 0 r 1 z) = _
    rw [Equation.LocalEnergy.Scaling.pushedTest,
      Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply x₀ 0 hr one_pos, hψ₀]
  have hψpos (hφ : ∀ z, 0 ≤ φ.val z) (z : Space n × ℝ) : 0 ≤ ψ.val z := by
    change 0 ≤ Equation.LocalEnergy.Scaling.pushedTest x₀ 0 r 1 ψ₀.val z
    unfold Equation.LocalEnergy.Scaling.pushedTest
    rw [hψ₀]
    exact hpos hφ _
  have hwInt := integral_weakIntegrand_affine (p := p) (A := A) (u := u) (G := G)
    (x₀, 0) hr one_pos one_pos ψ₀
  have hfInt := integral_source_affine (q := 1) (f := f) (x₀, 0) hr one_pos one_pos ψ₀
  simp only at hwInt hfInt
  rw [hψ₀] at hwInt hfInt
  rw [hpre] at hwInt hfInt
  have hnorm := smoothClockOperator_spatial p A x₀ hr T a (hT.of_le (by simp)) hJ ha.continuous ha0
  simp only [hnorm, scaledValue, scaledGradient, positiveAffineSource, affineSource,
    affineSpaceTime_one, inv_one, div_one, one_mul, zero_add, smul_smul] at hg hWeak' heq hwInt hfInt
  have hDeriv z hz := pushed_time_test_derivatives (hT.differentiable (by simp))
    (ha.differentiable (by simp)) (φ.property.1.differentiable (by simp))
    (ψ₁.property.1.differentiable (by simp)) hv z hz (hJ z.2).ne'
  have hΦ (z : Space n × ℝ) : Φ z = X (z.1, T z.2) :=
    (affineSpaceTime_one x₀ r (z.1, T z.2)).symm
  have hψForm : ψ.val = Equation.LocalEnergy.Scaling.pushedTest x₀ 0 r 1 ψ₁.val := by
    change Equation.LocalEnergy.Scaling.pushedTest x₀ 0 r 1 ψ₀.val = _
    rw [hψ₀]
  refine ⟨ψ, fun z hz => (congrArg ψ.val (hΦ z)).trans ((hval _).trans (hv z hz)),
    hψpos, ?_, ?_, hasIntegrableTests_of_coherent
      (ν := ν) (Λ := Λ) ((affineSpaceHomeomorph x₀ hr).isOpenMap _ hD |>.prod isOpen_Ioo)
      hu.coherent ψ, hg, hWeak', ?_⟩
  · intro z hz
    rw [hψForm, hΦ, Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest
      _ _ _ _ ψ₁.property.1,
      Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply x₀ 0 hr one_pos,
      inv_one, one_mul]
    exact (hDeriv z hz).1
  · intro z hz
    rw [hψForm, hΦ, Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest
      _ _ _ _ ψ₁.property.1,
      Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply x₀ 0 hr one_pos,
      (hDeriv z hz).2, smul_smul, div_eq_mul_inv, mul_comm]
  · dsimp only [V, B, w, Gw, g, Φ]
    rw [heq, hwInt, hfInt, mul_sub]

/-- The signed equation of `def:weak-solutions` tested against compact smooth
functions, with a source that is integrable against each such test. -/
structure IsLocallyForcedSupersolutionWith {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (Ω : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (f : Space n × ℝ → ℝ) : Prop where
  isOpen : IsOpen Ω
  rawEnergy : HasEnergyOnOpen p Ω u G
  integrableTests : HasIntegrableTests A Ω u G
  integrableSource : ∀ φ : Analysis.smoothTestSubmodule Ω,
    Integrable (fun z => f z * φ.val z) (volume.restrict Ω)
  nonnegResidual : ∀ φ : Analysis.smoothTestSubmodule Ω, (∀ z, 0 ≤ φ.val z) →
    (∫ z in Ω, f z * φ.val z) ≤ ∫ z in Ω, weakIntegrand A u G φ.val z

/-- Bounded forcing gives the compact-test carrier of `def:weak-solutions`. -/
theorem _root_.PParabolic.Coefficient.IsWeakSupersolutionWith.to_isLocallyForcedSupersolutionWith
    {n : ℕ} {p : Exponent} {A : StructureOperator n} {U : Set (Space n × ℝ)}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G f) :
    IsLocallyForcedSupersolutionWith p A U u G f :=
  ⟨hu.1.isOpen, hu.1.rawEnergy, hu.1.integrableTests,
    integrable_source_mul_test hu.1.source_memLp, hu.2⟩

section SmoothClock

variable {n : ℕ} {p : Exponent} {D : Set (Space n)} {l c : ℝ}
  (x₀ : Space n) {r : ℝ} (hr : 0 < r)
  {T a : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hJ : ∀ t, 0 < deriv T t)
  (ha : ContDiff ℝ ∞ a)
  {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}

local notation "Q" => spaceTimeCylinder ((fun x : Space n => x₀ + r • x) '' D) (T l) (T c)
local notation "V" => spaceTimeCylinder D l c
local notation "Φ" => (fun z : Space n × ℝ => (x₀ + r • Prod.fst z, T (Prod.snd z)))
local notation "w" => (fun z => a (Prod.snd z) * u (Φ z))
local notation "Gw" => (fun z => (a (Prod.snd z) * r) • G (Φ z))
local notation "g" => (fun z => a (Prod.snd z) * deriv T (Prod.snd z) * f (Φ z) +
  deriv a (Prod.snd z) * u (Φ z))

include hr hT hJ

/-- For a positive spatial dilation, continuous amplitude and the prescribed time chart, pull back
the open-cylinder Sobolev energy with gradient `(ar) • (G ∘ Φ)`. -/
theorem hasEnergyOnOpen_smooth_clock (hlc : l < c) (haC : Continuous a)
    (hu : HasEnergyOnOpen p Q u G) : HasEnergyOnOpen p V w Gw := by
  have h := hasEnergyOnOpen_affine (x₀, 0) hr one_pos one_pos hu
  simp only at h
  rw [spatial_preimage_cylinder x₀ hr D] at h
  simpa only [scaledValue, scaledGradient, affineSpaceTime_one, inv_one,
    div_one, one_mul, zero_add, smul_smul] using rawEnergy_time_chart hlc hT hJ haC h

include ha in
/-- In dimension at least two and the energy exponent range, the smooth chart transports full local
energy with the same transformed value and gradient. -/
theorem hasLocalFullEnergy_smooth_clock {hn : 2 ≤ n} {hp : IsEnergyExponent n p}
    (hu : HasEnergyOnOpen p Q u G)
    (hfull : HasLocalFullEnergy hn p hp Q u G) : HasLocalFullEnergy hn p hp V w Gw := by
  intro B hB hb hcB s b hsb hbox
  let X := affineSpaceHomeomorph x₀ hr
  let E := X '' B
  have hpre : affineSpace x₀ r ⁻¹' E = B := X.injective.preimage_image B
  have hE : IsOpen E := X.isOpenMap _ hB
  have hcE : IsCompact (closure E) := by
    rw [show closure E = X '' closure B from (Homeomorph.image_closure X B).symm]
    exact hcB.image X.continuous
  let hm := strictMono_of_deriv_pos hJ
  have hsub : closure E ×ˢ Icc (T s) (T b) ⊆ Q := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rw [show closure E = X '' closure B from (Homeomorph.image_closure X B).symm] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hs := hbox (show (y, s) ∈ closure B ×ˢ Icc s b from ⟨hy, le_rfl, hsb.le⟩)
    have hb' := hbox (show (y, b) ∈ closure B ×ˢ Icc s b from ⟨hy, hsb.le, le_rfl⟩)
    exact ⟨⟨y, hs.1, rfl⟩, (hm hs.2.1).trans_le ht.1, ht.2.trans_lt (hm hb'.2.2)⟩
  obtain ⟨P, z, d, hP⟩ := hfull E hE (hcE.isBounded.subset subset_closure)
    hcE (T s) (T b) (hm hsb) hsub
  obtain ⟨_, z', d', _, hfull', _⟩ := exists_isFullEnergyOn_smooth_clock
    (hE := hpre.symm ▸ hB) (hbE := hpre.symm ▸ hb) hsb x₀ hr hT hJ ha hP
    (hu.2.2 E hE hcE (T s) (T b) (hm hsb) hsub)
  have h : ∃ (S : Set (Space n)) (_ : S = B) (ho : IsOpen S) (hbounded : Bornology.IsBounded S)
      (P' : HPath S s b) (z' : Time s b → Sobolev p ho)
      (d' : Time s b → DirichletDual hn p ho hbounded),
      IsFullEnergyOn hn p ho hbounded hp w Gw P' z' d' :=
    ⟨_, hpre, _, _, _, z', d', hfull'⟩
  obtain ⟨S, rfl, _, _, P', z', d', hP'⟩ := h
  exact ⟨P', z', d', hP'⟩

include ha

omit ha in
/-- Spatial dilation and a smooth time change with positive derivative pull back volume null sets. -/
private theorem quasiMeasurePreserving_smooth_clock : QuasiMeasurePreserving Φ volume volume :=
  quasiMeasurePreserving_spaceTime x₀ hr
    (quasiMeasurePreserving_time (hT.continuous_deriv (by simp)).measurable
      (fun t => (hT.differentiable (by simp) t).hasDerivAt) hJ)

/-- For a structural field, a positive spatial scale and smooth positive amplitude satisfying the
intrinsic derivative relation with the smooth time chart of positive derivative, the transformed
field is almost everywhere a positive multiple of a structural representative with the original
bounds. -/
theorem exists_smoothClockOperator {ν Λ δ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] (ha0 : ∀ t, 0 < a t)
    (hscale : ∀ t, deriv T t = δ * a t^(p.val-2)*r^p.val) :
    ∃ B : StructureOperator n, IsPStructure p ν Λ B ∧
      (∀ᵐ z ∂volume, B z = chartField p A Φ (fun z => r * a z.2) (fun z => mul_pos hr (ha0 z.2)) z) ∧
      (∀ᵐ z ∂volume, (fun ξ => δ • B z ξ) = smoothClockOperator A x₀ r T a hr (hT.of_le (by simp)) hJ ha.continuous ha0 z) := by
  have hq := quasiMeasurePreserving_smooth_clock x₀ hr hT hJ
  obtain ⟨B, hB, heq⟩ := exists_chartField (p := p) (ν := ν) (Λ := Λ) A hq
    (fun z => mul_pos hr (ha0 z.2))
    (measurable_const.mul (ha.continuous.measurable.comp measurable_snd))
  refine ⟨B, hB, heq, ?_⟩
  filter_upwards [heq] with z hz
  rw [hz, (smoothClockOperator_intrinsic p A x₀ hr
    (hT.of_le (by simp)) hJ ha.continuous ha0 hscale).2]
  funext ξ
  simp only [chartField, smul_smul, mul_comm r]

/-- In dimension at least two and the energy exponent range, the smooth intrinsic clock with
positive dilation and amplitude transports a locally forced structural weak supersolution and
its full energy path on a cylinder with open base. The transformed source includes the amplitude
derivative. -/
theorem exists_isPathWeakSupersolution_smooth_clock {hn : 2 ≤ n} {hp : IsEnergyExponent n p}
    {ν Λ δ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hD : IsOpen D) (hlc : l < c) (ha0 : ∀ t, 0 < a t)
    (hscale : ∀ t, deriv T t = δ * a t^(p.val-2)*r^p.val)
    (hu : IsLocallyForcedSupersolutionWith p A Q u G f)
    (hfull : HasLocalFullEnergy hn p hp Q u G) :
    ∃ B : StructureOperator n, IsPStructure p ν Λ B ∧
      (∀ᵐ z ∂volume, (fun ξ => δ • B z ξ) =
        smoothClockOperator A x₀ r T a hr (hT.of_le (by simp)) hJ ha.continuous ha0 z) ∧
      IsLocallyForcedSupersolutionWith p (fun z ξ => δ • B z ξ) V w Gw g ∧
      HasLocalFullEnergy hn p hp V w Gw := by
  obtain ⟨B, hB, _, hEq⟩ := exists_smoothClockOperator (p := p) (ν := ν) (Λ := Λ)
    x₀ hr hT hJ ha A ha0 hscale
  have hV : IsOpen V := hD.prod isOpen_Ioo
  have henergy := hasEnergyOnOpen_smooth_clock x₀ hr hT hJ hlc ha.continuous hu.rawEnergy
  have hAgree : FieldsAgree V (fun z ξ => δ • B z ξ)
      (smoothClockOperator A x₀ r T a hr (hT.of_le (by simp)) hJ ha.continuous ha0) :=
    ae_mono Measure.restrict_le_self (hEq.mono fun _ hz ξ => congrFun hz ξ)
  have hTest (φ : Analysis.smoothTestSubmodule V) :=
    integral_weakResidual_smooth_clock (ν := ν) (Λ := Λ) (A := A) hD hlc x₀ hr hT hJ ha ha0
      hu.rawEnergy hu.integrableSource φ
  refine ⟨B, hB, hEq, ⟨hV, henergy, ?_, ?_, ?_⟩,
    hasLocalFullEnergy_smooth_clock x₀ hr hT hJ ha hu.rawEnergy hfull⟩
  · intro φ
    obtain ⟨_, _, _, _, _, _, _, hInt, _⟩ := hTest φ
    exact hInt.congr (hAgree.pairing φ.val).symm
  · intro φ
    obtain ⟨_, _, _, _, _, _, hInt, _, _⟩ := hTest φ
    exact hInt
  · intro φ hφ
    obtain ⟨ψ, _, hψ, _, _, _, _, _, hInt⟩ := hTest φ
    rw [integral_congr_ae (hAgree.pairing φ.val)]
    exact sub_nonneg.mp (hInt.symm ▸
      mul_nonneg (by positivity) (sub_nonneg.mpr (hu.nonnegResidual ψ (hψ hφ))))

/-- On a cylinder with open base, a positive spatial dilation, smooth intrinsic time change with
positive derivative and a smooth positive amplitude nondecreasing on the open time interval
transport an almost-everywhere nonnegative structural weak supersolution with its specified
gradient. -/
theorem exists_isWeakSupersolutionWith_smooth_clock {ν Λ δ : ℝ} {A : StructureOperator n}
    [IsPStructure p ν Λ A] (hD : IsOpen D) (hlc : l < c)
    (ha0 : ∀ t, 0 < a t) (hscale : ∀ t, deriv T t = δ * a t^(p.val-2)*r^p.val)
    (hmono : ∀ t ∈ Ioo l c, 0 ≤ deriv a t)
    (hu : IsWeakSupersolutionWith p A Q u G)
    (hNonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) :
    ∃ B : StructureOperator n, IsPStructure p ν Λ B ∧
      (∀ᵐ z ∂volume, (fun ξ => δ • B z ξ) = smoothClockOperator A x₀ r T a hr (hT.of_le (by simp)) hJ ha.continuous ha0 z) ∧
      IsWeakSupersolutionWith p (fun z ξ => δ • B z ξ) V w Gw := by
  obtain ⟨B, hB, _, hEq⟩ := exists_smoothClockOperator (p := p) (ν := ν) (Λ := Λ)
    x₀ hr hT hJ ha A ha0 hscale
  let : IsPStructure p ν Λ B := hB
  let : IsPStructure p (δ * ν) (δ * Λ) (fun z ξ => δ • B z ξ) :=
    isPStructure_smul (intrinsicClockMultiplier_pos hr hJ ha0 hscale)
  have hV : IsOpen V := hD.prod isOpen_Ioo
  refine ⟨B, hB, hEq, WeakData.of_rawEnergy (ν := δ * ν) (Λ := δ * Λ) hV
    (hasEnergyOnOpen_smooth_clock x₀ hr hT hJ hlc ha.continuous hu.1.rawEnergy) MemLp.zero, ?_⟩
  intro φ hφ
  obtain ⟨ψ, _, hψ, _, _, _, _, _, hInt⟩ :=
    integral_weakResidual_smooth_clock (ν := ν) (Λ := Λ) (A := A) hD hlc x₀ hr hT hJ ha ha0 hu.1.rawEnergy
        (integrable_source_mul_test hu.1.source_memLp) φ
  have hAgree : FieldsAgree V (fun z ξ => δ • B z ξ)
      (smoothClockOperator A x₀ r T a hr (hT.of_le (by simp)) hJ ha.continuous ha0) :=
    ae_mono Measure.restrict_le_self (hEq.mono fun _ hz ξ => congrFun hz ξ)
  have hq := (quasiMeasurePreserving_smooth_clock x₀ hr hT hJ).restrict
    (s := V) (t := Q) fun z hz =>
      ⟨⟨z.1, hz.1, rfl⟩, strictMono_of_deriv_pos hJ hz.2.1, strictMono_of_deriv_pos hJ hz.2.2⟩
  have hReaction : 0 ≤ ∫ z in V, deriv a z.2 * u (Φ z) * φ.val z := by
    apply integral_nonneg_of_ae
    filter_upwards [hq.ae hNonneg, ae_restrict_mem hV.measurableSet] with z hz ht
    exact mul_nonneg (mul_nonneg (hmono z.2 ht.2) hz) (hφ z)
  have hsign := mul_nonneg (by positivity : 0 ≤ (r ^ n)⁻¹) (sub_nonneg.mpr (hu.2 ψ (hψ hφ)))
  rw [← hInt] at hsign
  simp only [Pi.zero_apply, mul_zero, zero_add] at hsign
  rw [integral_congr_ae (hAgree.pairing φ.val)]
  simpa only [Pi.zero_apply, zero_mul, integral_zero] using hReaction.trans (sub_nonneg.mp hsign)

end SmoothClock

/-- The clock weak supersolution condition includes local energy, integrable tests, and a reaction
proportional to the value in the weak inequality. -/
@[expose] def IsClockSupersolutionWith {n : ℕ} (p : Exponent) (B : StructureOperator n)
    (V : Set (Space n × ℝ)) (w : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (reaction : ℝ) : Prop :=
  IsOpen V ∧ HasEnergyOnOpen p V w G ∧ HasIntegrableTests B V w G ∧
  ∀ φ : Analysis.smoothTestSubmodule V,
    Integrable (fun z => w z * φ.val z) (volume.restrict V) ∧
    ((∀ z, 0 ≤ φ.val z) →
      reaction * (∫ z in V, w z * φ.val z) ≤ ∫ z in V, weakIntegrand B w G φ.val z)

/-- For a structural field, a value nonnegative almost everywhere on the cylinder and a nonnegative
reaction coefficient, the clock inequality implies the homogeneous weak supersolution inequality
with the same gradient. -/
theorem IsClockSupersolutionWith.to_isWeakSupersolutionWith {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} {B : StructureOperator n} [IsPStructure p ν Λ B]
    {V : Set (Space n × ℝ)} {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {reaction : ℝ} (h : IsClockSupersolutionWith p B V w G reaction)
    (hr : 0 ≤ reaction) (hw : ∀ᵐ z ∂volume.restrict V, 0 ≤ w z) :
    IsWeakSupersolutionWith p B V w G := by
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) h.1 h.2.1 (by simp), ?_⟩
  intro φ hφ
  have hR : 0 ≤ ∫ z in V, w z * φ.val z :=
    integral_nonneg_of_ae (hw.mono fun z hz => mul_nonneg hz (hφ z))
  simpa only [Pi.zero_apply, zero_mul, integral_zero] using
    (mul_nonneg hr hR).trans ((h.2.2.2 φ).2 hφ)

/-- For a structural weak supersolution on a cylinder with open base, a smooth time change with
positive derivative, positive spatial dilation and smooth positive amplitude with constant
logarithmic derivative give a clock supersolution for the transformed field and gradient. -/
private theorem isClockSupersolutionWith_smooth_clock {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) {l c : ℝ} (hlc : l < c)
    (x₀ : Space n) {r : ℝ} (hr : 0 < r)
    {T a : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hJ : ∀ t, 0 < deriv T t)
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ t, 0 < a t) {reaction : ℝ}
    (hd : ∀ t, deriv a t = reaction * a t)
    {A B : StructureOperator n} [IsPStructure p ν Λ A]
    (heq : ∀ᵐ z ∂volume, B z = smoothClockOperator A x₀ r T a hr (hT.of_le (by simp)) hJ ha.continuous ha0 z)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A
      (spaceTimeCylinder ((fun x : Space n => x₀ + r • x) '' D) (T l) (T c)) u G) :
    let Φ := fun z : Space n × ℝ => (x₀ + r • z.1, T z.2)
    IsClockSupersolutionWith p B (spaceTimeCylinder D l c)
      (fun z => a z.2 * u (Φ z)) (fun z => (a z.2 * r) • G (Φ z)) reaction := by
  intro Φ
  let V := spaceTimeCylinder D l c
  have hV : IsOpen V := hD.prod isOpen_Ioo
  have hE := hasEnergyOnOpen_smooth_clock x₀ hr hT hJ hlc ha.continuous hu.1.rawEnergy
  refine ⟨hV, hE, ?_, ?_⟩
  · intro φ
    obtain ⟨_, _, _, _, _, _, _, hInt, _⟩ :=
      integral_weakResidual_smooth_clock (ν := ν) (Λ := Λ) (A := A) hD hlc x₀ hr hT hJ ha ha0 hu.1.rawEnergy
        (integrable_source_mul_test hu.1.source_memLp) φ
    have hagree : FieldsAgree V B (smoothClockOperator A x₀ r T a hr (hT.of_le (by simp)) hJ ha.continuous ha0) :=
      ae_mono Measure.restrict_le_self (heq.mono fun _ hz ξ => congrFun hz ξ)
    exact hInt.congr (hagree.pairing φ.val).symm
  · intro φ
    have hv := Raw.HasEnergyOnOpen.integrable_value_mul_test hV hE φ
    refine ⟨hv, ?_⟩
    intro hφ
    obtain ⟨ψ, _, hψ, _, _, _, _, _, hInt⟩ :=
      integral_weakResidual_smooth_clock (ν := ν) (Λ := Λ) (A := A) hD hlc x₀ hr hT hJ ha ha0 hu.1.rawEnergy
        (integrable_source_mul_test hu.1.source_memLp) φ
    have hagree : FieldsAgree V B (smoothClockOperator A x₀ r T a hr (hT.of_le (by simp)) hJ ha.continuous ha0) :=
      ae_mono Measure.restrict_le_self (heq.mono fun _ hz ξ => congrFun hz ξ)
    rw [integral_congr_ae (hagree.pairing φ.val)]
    apply sub_nonneg.mp
    have hsign := sub_nonneg.mpr (hu.2 ψ (hψ hφ))
    have hnon := mul_nonneg (by positivity : 0 ≤ (r ^ n)⁻¹) hsign
    rw [← hInt] at hnon
    simp only [Pi.zero_apply, mul_zero, zero_add, hd, mul_assoc, integral_const_mul] at hnon
    simpa only [V, Φ, ← mul_assoc] using hnon

/-- The a.e. weak integral is local to the support of the test used in the
coefficient equation `eq:coefficient-equation` (forthcoming revision of arXiv:2610.26466). -/
private theorem integral_weakIntegrand_eq_of_tsupport_subset {n : ℕ}
    (A : StructureOperator n) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    {φ : Space n × ℝ → ℝ} {U V : Set (Space n × ℝ)}
    (hU : tsupport φ ⊆ U) (hV : tsupport φ ⊆ V) :
    (∫ z in U, weakIntegrand A u G φ z) = ∫ z in V, weakIntegrand A u G φ z := by
  have hSupport : Function.support (weakIntegrand A u G φ) ⊆ tsupport φ := by
    intro z hz
    by_contra ht
    exact hz (weakIntegrand_eq_zero_of_notMem_tsupport ht)
  have hLocal (S : Set (Space n × ℝ)) (hS : tsupport φ ⊆ S) :
      (∫ z in S, weakIntegrand A u G φ z) = ∫ z, weakIntegrand A u G φ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      by_contra hf
      exact hz (hS (hSupport hf))
  exact (hLocal _ hU).trans (hLocal _ hV).symm

/-- On a cylinder with open base contained in the structural weak supersolution's domain after
transformation, push the compact smooth test by the smooth positive time derivative, positive
spatial dilation and smooth positive amplitude of constant logarithmic derivative to obtain the
signed reaction balance. -/
private theorem exists_clockReaction_test {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {D : Set (Space n)} (hD : IsOpen D) {l c : ℝ} (hlc : l < c)
    (x₀ : Space n) {r : ℝ} (hr : 0 < r)
    {T a : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hJ : ∀ t, 0 < deriv T t)
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ t, 0 < a t) {k : ℝ}
    (hd : ∀ t, deriv a t = k * a t)
    {A B : StructureOperator n} [IsPStructure p ν Λ A]
    (heq : ∀ᵐ z ∂volume,
      B z = smoothClockOperator A x₀ r T a hr (hT.of_le (by simp)) hJ ha.continuous ha0 z)
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G)
    (hsub : spaceTimeCylinder ((fun x : Space n => x₀ + r • x) '' D) (T l) (T c) ⊆ U)
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D l c)) :
    let Q := spaceTimeCylinder ((fun x : Space n => x₀ + r • x) '' D) (T l) (T c)
    let V := spaceTimeCylinder D l c
    let Φ := fun z : Space n × ℝ => (x₀ + r • z.1, T z.2)
    let w := fun z => a z.2 * u (Φ z)
    let Gw := fun z => (a z.2 * r) • G (Φ z)
    ∃ ψ : Analysis.smoothTestSubmodule U,
      tsupport ψ.val ⊆ Q ∧
      (∀ z, z.2 ∈ Ioo l c → ψ.val (Φ z) = a z.2 * φ.val z) ∧
      ((∀ z, 0 ≤ φ.val z) → ∀ z, 0 ≤ ψ.val z) ∧
      (∀ z, z.2 ∈ Ioo l c → testTimeDerivative ψ.val (Φ z) =
        (a z.2 / deriv T z.2) * (testTimeDerivative φ.val z + k * φ.val z)) ∧
      (∀ z, z.2 ∈ Ioo l c → testSpatialGradient ψ.val (Φ z) =
        (a z.2 / r) • testSpatialGradient φ.val z) ∧
      Integrable (weakIntegrand A u G ψ.val) (volume.restrict U) ∧
      Integrable (weakIntegrand B w Gw φ.val) (volume.restrict V) ∧
      Integrable (fun z => w z * φ.val z) (volume.restrict V) ∧
      (∫ z in V, weakIntegrand B w Gw φ.val z) - k * (∫ z in V, w z * φ.val z) =
        (r ^ n)⁻¹ * ∫ z in U, weakIntegrand A u G ψ.val z := by
  intro Q V Φ w Gw
  have hQ : IsOpen Q := ((affineSpaceHomeomorph x₀ hr).isOpenMap _ hD).prod isOpen_Ioo
  have hraw := (hu.restrict hQ hsub).1.rawEnergy
  obtain ⟨ψ, hval, hpos, hdt, hdx, _, _, hInt, hEq⟩ :=
    integral_weakResidual_smooth_clock (ν := ν) (Λ := Λ) (A := A) (f := 0)
      hD hlc x₀ hr hT hJ ha ha0 hraw (fun _ => by simp) φ
  let ψU : Analysis.smoothTestSubmodule U :=
    ⟨ψ.val, ψ.property.1, ψ.property.2.1, ψ.property.2.2.trans hsub⟩
  have hagree : FieldsAgree V B
      (smoothClockOperator A x₀ r T a hr (hT.of_le (by simp)) hJ ha.continuous ha0) :=
    ae_mono Measure.restrict_le_self (heq.mono fun _ hz ξ => congrFun hz ξ)
  have hw := Raw.HasEnergyOnOpen.integrable_value_mul_test (hD.prod isOpen_Ioo)
    (hasEnergyOnOpen_smooth_clock x₀ hr hT hJ hlc ha.continuous hraw) φ
  refine ⟨ψU, ψ.property.2.2, hval, hpos, ?_, hdx, hu.1.integrableTests ψU,
    hInt.congr (hagree.pairing φ.val).symm, hw, ?_⟩
  · intro z hz
    rw [show ψU.val = ψ.val from rfl, hdt z hz, hd]
    ring
  · rw [integral_congr_ae (hagree.pairing φ.val),
      integral_weakIntegrand_eq_of_tsupport_subset A u G
        (ψ.property.2.2.trans hsub) ψ.property.2.2]
    simp only [Pi.zero_apply, zero_mul, mul_zero, zero_add, integral_zero, sub_zero, hd] at hEq
    rw [← integral_const_mul]
    convert hEq using 2
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by dsimp only [w, Φ]; ring

/-- For p > 2 and a structural weak supersolution on a domain containing the cylinder with open
base, the exponential time change preserves the structural bounds and gives the weak reaction
κ*w with κ > 0. -/
theorem exists_isClockSupersolutionWith_exponential {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    (hp : 2 < p.val) (N κ S H : ℝ) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (Space n × ℝ)}
    (D : Set (Space n)) (hD : IsOpen D) (hUbox : D ×ˢ Ioo 0 H ⊆ U)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
    let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
    let Φ := fun z : Space n × ℝ => (z.1,S+q z.2)
    let a := fun z : Space n × ℝ => N⁻¹*Real.exp (κ*z.2)
    let V := D ×ˢ Ioo 0 (Θ (H-S))
    let w := fun z => a z * u (Φ z)
    let Gw := fun z => a z • G (Φ z)
    ∃ B : StructureOperator n, IsPStructure p ν Λ B ∧
      (∀ᵐ z ∂volume, B z = chartField p A Φ a
        (fun _z => mul_pos (inv_pos.mpr hN) (Real.exp_pos _)) z) ∧
      IsClockSupersolutionWith p B V w Gw κ ∧
      ∀ φ : Analysis.smoothTestSubmodule V,
        ∃ ψ : Analysis.smoothTestSubmodule U,
          tsupport ψ.val ⊆ D ×ˢ Ioo S H ∧
          (∀ z, ψ.val z = if S < z.2 then a (z.1, Θ (z.2-S)) * φ.val (z.1, Θ (z.2-S)) else 0) ∧
          ((∀ z, 0 ≤ φ.val z) → ∀ z, 0 ≤ ψ.val z) ∧
          (∀ z ∈ V, testTimeDerivative ψ.val (Φ z) =
            a z / (N^(2-p.val)*Real.exp (κ*(p.val-2)*z.2)) *
              (testTimeDerivative φ.val z + κ * φ.val z)) ∧
          (∀ z ∈ V, testSpatialGradient ψ.val (Φ z) = a z • testSpatialGradient φ.val z) ∧
          Integrable (weakIntegrand A u G ψ.val) (volume.restrict U) ∧
          Integrable (weakIntegrand B w Gw φ.val) (volume.restrict V) ∧
          Integrable (fun z => w z * φ.val z) (volume.restrict V) ∧
          (∫ z in V, weakIntegrand B w Gw φ.val z) =
            (∫ z in U, weakIntegrand A u G ψ.val z) + κ * (∫ z in V, w z * φ.val z) := by
  intro Θ q Φ a V w Gw
  let t := fun τ => S + q τ
  let amp := fun τ : ℝ => N⁻¹ * Real.exp (κ * τ)
  have ht : ContDiff ℝ ∞ t := by dsimp only [t, q]; fun_prop
  have ha : ContDiff ℝ ∞ amp := by dsimp only [amp]; fun_prop
  have ha0 (τ : ℝ) : 0 < amp τ := mul_pos (inv_pos.mpr hN) (Real.exp_pos _)
  have hclock := exponential_transport_clock_identities p.val N κ hp hN hκ
  have hd (τ : ℝ) : deriv t τ = N^(2-p.val)*Real.exp (κ*(p.val-2)*τ) :=
    ((hclock.1 τ).1.const_add S).deriv
  have hJ (τ : ℝ) : 0 < deriv t τ := by
    rw [hd]
    exact mul_pos (Real.rpow_pos_of_pos hN _) (Real.exp_pos _)
  have hscale (τ : ℝ) : deriv t τ = 1 * amp τ^(p.val-2) * (1 : ℝ)^p.val := by
    simp only [one_mul, Real.one_rpow, mul_one]
    apply (mul_left_cancel₀ (ha0 τ).ne')
    rw [hd]
    calc
      _ = amp τ^(p.val-1) := (hclock.1 τ).2.2.1
      _ = _ := by
        rw [show p.val - 1 = p.val - 2 + 1 by ring, Real.rpow_add_one (ha0 τ).ne', mul_comm]
  have hamp (τ : ℝ) : deriv amp τ = κ * amp τ := by
    have hlin : HasDerivAt (fun τ : ℝ => κ * τ) κ τ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id τ).const_mul κ
    have hder := ((Real.hasDerivAt_exp (κ * τ)).comp τ hlin).const_mul N⁻¹
    calc
      deriv amp τ = _ := hder.deriv
      _ = _ := by dsimp only [amp]; ring
  have hc : 0 < Θ (H-S) :=
    (exponential_transport_clock_interval_image p.val N κ (H-S) hp hN hκ (sub_pos.mpr hSH)).1
  have h0 : t 0 = S := by simp [t, q]
  have htop : t (Θ (H-S)) = H := by
    have hq : q (Θ (H-S)) = H-S := hclock.2 _ (sub_pos.mpr hSH)
    dsimp only [t]
    rw [hq]
    ring
  have hspace : (fun x : Space n => 0 + (1 : ℝ) • x) '' D = D := by simp
  have hsub : spaceTimeCylinder ((fun x : Space n => 0 + (1 : ℝ) • x) '' D)
      (t 0) (t (Θ (H-S))) ⊆ U := by
    rw [hspace, h0, htop]
    exact (Set.prod_mono Subset.rfl (Ioo_subset_Ioo hS.le le_rfl)).trans hUbox
  obtain ⟨B,hB,hEq,hOp⟩ := exists_smoothClockOperator (p := p) (ν := ν) (Λ := Λ)
    (0 : Space n) one_pos ht hJ ha A ha0 hscale
  have hOp' : ∀ᵐ z ∂volume, B z = smoothClockOperator A 0 1 t amp one_pos (ht.of_le (by simp)) hJ ha.continuous ha0 z := by
    simpa only [one_smul] using hOp
  refine ⟨B,hB,?_,?_,?_⟩
  · filter_upwards [hEq] with z hz
    funext ξ
    simpa only [chartField, one_smul, zero_add, one_mul, Φ, a, amp, t] using congrFun hz ξ
  · simpa only [one_smul, zero_add, mul_one, V, Φ, a, w, Gw, amp, t, spaceTimeCylinder] using
      isClockSupersolutionWith_smooth_clock (ν := ν) (Λ := Λ) hD hc (0 : Space n) one_pos ht hJ ha ha0 hamp
        hOp' (hu.restrict (by rw [hspace]; exact hD.prod isOpen_Ioo) hsub)

  · intro φ
    obtain ⟨ψ, hSupp, hVal, hPos, hTime, hSpace, hIntU, hIntV, hIntW, hBalance⟩ :=
      exists_clockReaction_test (ν := ν) (Λ := Λ) hD hc (0 : Space n) one_pos ht hJ ha
        ha0 hamp hOp' hu hsub φ
    have hSupp' : tsupport ψ.val ⊆ D ×ˢ Ioo S H := by
      simpa only [spaceTimeCylinder, hspace, h0, htop] using hSupp
    refine ⟨ψ, hSupp', ?_, hPos, ?_, ?_, hIntU, ?_, ?_, ?_⟩
    · intro z
      by_cases hs : S < z.2
      · rw [if_pos hs]
        let σ := Θ (z.2-S)
        have htz : t σ = z.2 := by
          dsimp only [t, σ]
          have hinv : q (Θ (z.2-S)) = z.2-S := hclock.2 _ (sub_pos.mpr hs)
          rw [hinv]
          ring
        have hmono := strictMono_of_deriv_pos hJ
        have hσ : 0 < σ := hmono.lt_iff_lt.mp (by rw [h0, htz]; exact hs)
        by_cases hh : z.2 < H
        · have hb : σ < Θ (H-S) := hmono.lt_iff_lt.mp (by rw [htz, htop]; exact hh)
          simpa only [zero_add, one_smul, htz, amp, a] using hVal (z.1, σ) ⟨hσ, hb⟩
        · have hnot : (z.1, σ) ∉ tsupport φ.val := fun hz =>
            hh (by
              rw [← htz, ← htop]
              exact hmono (φ.property.2.2 hz).2.2)
          rw [image_eq_zero_of_notMem_tsupport (fun hz => hh (hSupp' hz).2.2),
            image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      · rw [if_neg hs, image_eq_zero_of_notMem_tsupport (fun hz => hs (hSupp' hz).2.1)]
    · intro z hz
      simpa only [one_smul, zero_add, Φ, t, hd, amp, a] using hTime z hz.2
    · intro z hz
      simpa only [one_smul, zero_add, Φ, t, div_one, amp, a] using hSpace z hz.2
    · simpa only [one_smul, zero_add, mul_one, V, Φ, w, Gw, a, amp, t, spaceTimeCylinder] using hIntV
    · simpa only [one_smul, zero_add, V, Φ, w, a, amp, t, spaceTimeCylinder] using hIntW
    · apply (sub_eq_iff_eq_add).mp
      simpa only [one_smul, zero_add, mul_one, V, Φ, w, Gw, a, amp, t, spaceTimeCylinder, one_pow, inv_one,
        one_mul] using hBalance

/-- For p > 2 on a cylinder with open base, the exponential clock transforms a nonnegative
structural weak supersolution into a nonnegative weak supersolution on the new window, with the
same structural bounds. -/
theorem exists_isWeakSupersolutionWith_exponential {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    (hp : 2 < p.val) {c T : ℝ} (hc : 0 < c) (hcT : c < T)
    {U : Set (Space n × ℝ)} {D : Set (Space n)} (hD : IsOpen D)
    (hUbox : D ×ˢ Ioo 0 T ⊆ U)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G)
    (hNonneg : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo 0 T), 0 ≤ u z) :
    let V := D ×ˢ Ioo 0 (c*Real.log (T/c))
    let Φ := fun z : Space n × ℝ => (z.1,c*Real.exp (z.2/c))
    let a := fun z : Space n × ℝ => Real.exp (z.2/(c*(p.val-2)))
    let w := fun z => a z * u (Φ z)
    let Gw := fun z => a z • G (Φ z)
    ∃ B : StructureOperator n, IsPStructure p ν Λ B ∧
      (∀ᵐ z ∂volume, B z = chartField p A Φ a (fun _z => Real.exp_pos _) z) ∧
      IsWeakSupersolutionWith p B V w Gw ∧
      (∀ᵐ z ∂volume.restrict V, 0 ≤ w z) := by
  intro V Φ a w Gw
  let κ : ℝ := (c*(p.val-2))⁻¹
  have hp2 : 0 < p.val-2 := sub_pos.mpr hp
  have hκ : 0 < κ := inv_pos.mpr (mul_pos hc hp2)
  have hκp : κ*(p.val-2) = c⁻¹ := by
    dsimp only [κ]
    field_simp
  have hlog : Real.log (1+κ*(p.val-2)*1^(p.val-2)*(T-c))/(κ*(p.val-2)) =
      c*Real.log (T/c) := by
    rw [hκp, Real.one_rpow, mul_one, div_inv_eq_mul, mul_comm c]
    congr 1
    field_simp
    ring_nf
  have htime (s : ℝ) :
      c+(Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*1^(p.val-2)) = c*Real.exp (s/c) := by
    rw [hκp, Real.one_rpow, mul_one, div_inv_eq_mul, ← div_eq_inv_mul]
    ring
  have hamp (s : ℝ) : (1:ℝ)⁻¹*Real.exp (κ*s) = Real.exp (s/(c*(p.val-2))) := by
    simp only [inv_one, one_mul, κ, div_eq_inv_mul]
  have h := exists_isClockSupersolutionWith_exponential (p := p) (ν := ν) (Λ := Λ) A hp
    1 κ c T zero_lt_one hκ hc hcT D hD hUbox hu
  dsimp only at h
  obtain ⟨B,hB,hEq,hWeak,_⟩ := h
  let : IsPStructure p ν Λ B := hB
  have hq := exponential_transport_cylinder_quasiMeasurePreserving p.val 1 κ c T
    hp zero_lt_one hκ hcT D
  have hq' : QuasiMeasurePreserving Φ (volume.restrict V)
      (volume.restrict (D ×ˢ Ioo c T)) := by
    change QuasiMeasurePreserving _ _ _ at hq
    simpa only [V, Φ, hlog, htime] using hq
  have hNonnegC : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo c T), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo hc.le le_rfl))
      le_rfl) hNonneg
  have hw : ∀ᵐ z ∂volume.restrict V, 0 ≤ w z :=
    (hq'.ae hNonnegC).mono fun z hz => mul_nonneg (Real.exp_pos _).le hz
  have hWeak' : IsClockSupersolutionWith p B V w Gw κ := by
    simpa only [V, Φ, a, w, Gw, hlog, htime, hamp] using hWeak
  refine ⟨B,hB,?_,hWeak'.to_isWeakSupersolutionWith (ν := ν) (Λ := Λ)
    hκ.le hw,hw⟩
  filter_upwards [hEq] with z hz
  funext ξ
  simpa only [chartField, Φ, a, htime, hamp] using congrFun hz ξ

/-- The compact tests of `def:weak-solutions` have zero derivatives off their support. -/
private theorem testDerivatives_eq_zero_of_notMem_tsupport {n : ℕ}
    {φ : Space n × ℝ → ℝ} {z : Space n × ℝ} (hz : z ∉ tsupport φ) :
    testTimeDerivative φ z = 0 ∧ testSpatialGradient φ z = 0 := by
  have hd := fderiv_of_notMem_tsupport ℝ hz
  refine ⟨by simp only [testTimeDerivative, hd, zero_apply], ?_⟩
  apply PiLp.ext
  intro i
  simp only [testSpatialGradient, hd, zero_apply, HilbertVec.ofVec, PiLp.toLp_apply, PiLp.zero_apply]

/-- The signed pairing in `def:weak-solutions` is linear in the compact test. -/
private theorem weakIntegrand_const_smul_test {n : ℕ} (A : StructureOperator n)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (m : ℝ) {ψ : Space n × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z : Space n × ℝ) :
    weakIntegrand A u G (m • ψ) z = m * weakIntegrand A u G ψ z := by
  rw [weakIntegrand, weakIntegrand, Equation.LocalEnergy.Weak.testTimeDerivative_const_smul _ _ hψ,
    Equation.LocalEnergy.Weak.testSpatialGradient_const_smul _ _ hψ, real_inner_smul_right]
  ring

/-- In dimension at least one and for p < 2, the logarithmic time change for a structural weak
supersolution on the buffered cube preserves the bounds of the normalized field, with factor δ
on its flux in the weak pairing and reaction w/(2-p). -/
theorem exists_isClockSupersolutionWith_logarithmic {n : ℕ} (hn : 1 ≤ n) {p : Exponent}
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    (hp : p.val < 2) (M ρ δ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ)
    (y : Space n) (s : ℝ) {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G)
    (hVU : {x : Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ
      Ioo s (s+δ*M^(2-p.val)*ρ^p.val) ⊆ U) :
    let T := δ*M^(2-p.val)*ρ^p.val
    let C := cube (16 * ρ) y ×ˢ Ioo s (s + T)
    let Φ := fun z : Space n × ℝ => (y+ρ • z.1,s+T*(1-Real.exp (-z.2)))
    let a := fun z : Space n × ℝ => M⁻¹*Real.exp (z.2/(2-p.val))
    let V := cube (n := n) 16 0 ×ˢ Ioi (0 : ℝ)
    let w := fun z => a z * u (Φ z)
    let Gw := fun z => (ρ*a z) • G (Φ z)
    ∃ B : StructureOperator n, IsPStructure p ν Λ B ∧
      (∀ᵐ z ∂volume, B z = chartField p A Φ (fun z' => ρ*a z')
        (fun _z => mul_pos hρ (mul_pos (inv_pos.mpr hM) (Real.exp_pos _))) z) ∧
      IsPStructure p (δ * ν) (δ * Λ) (fun z ξ => δ • B z ξ) ∧
      IsClockSupersolutionWith p (fun z ξ => δ • B z ξ) V w Gw (2-p.val)⁻¹ ∧
      ((∀ᵐ z ∂volume.restrict C, 0 ≤ u z) → ∀ᵐ z ∂volume.restrict V, 0 ≤ w z) ∧
      (∀ z ∈ V, u (Φ z) = M * Real.exp (-z.2/(2-p.val)) * w z) ∧
      (∀ z ∈ V, G (Φ z) = (M * ρ⁻¹ * Real.exp (-z.2/(2-p.val))) • Gw z) ∧
      (∀ τ : ℝ, T * M^(p.val-2) * ρ^(-p.val) * Real.exp (-τ) *
        Real.exp ((2-p.val)*τ/(2-p.val)) = δ) ∧
      ∀ φ : Analysis.smoothTestSubmodule V,
        ∃ ψ : Analysis.smoothTestSubmodule U,
          tsupport ψ.val ⊆ C ∧
          ((∀ z, 0 ≤ φ.val z) → ∀ z, 0 ≤ ψ.val z) ∧
          (∀ z ∈ V, ψ.val (Φ z) = Real.exp (z.2/(2-p.val)) * φ.val z) ∧
          (∀ z ∈ V, testTimeDerivative ψ.val (Φ z) =
            (Real.exp (z.2/(2-p.val)) / (T * Real.exp (-z.2))) *
              (testTimeDerivative φ.val z + (2-p.val)⁻¹ * φ.val z)) ∧
          (∀ z ∈ V, testSpatialGradient ψ.val (Φ z) =
            (ρ⁻¹ * Real.exp (z.2/(2-p.val))) • testSpatialGradient φ.val z) ∧
          Integrable (weakIntegrand A u G ψ.val) (volume.restrict U) ∧
          (∫ z in V, weakIntegrand (fun z ξ => δ • B z ξ) w Gw φ.val z) -
            (2-p.val)⁻¹ * (∫ z in V, w z * φ.val z) =
              (M * ρ ^ n)⁻¹ * ∫ z in U, weakIntegrand A u G ψ.val z := by
  intro T C Φ a V w Gw
  let D := cube (n := n) 16 0
  let t := dr85Time s T
  let amp := fun τ : ℝ => M⁻¹ * Real.exp (τ / (2-p.val))
  have hD : IsOpen D := by
    dsimp only [D, cube]
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num)]
    exact Metric.isOpen_ball
  have hT : 0 < T := by dsimp only [T]; positivity
  have ht : ContDiff ℝ ∞ t := by
    change ContDiff ℝ ∞ (fun τ : ℝ => s + T * (1 - Real.exp (-τ)))
    fun_prop
  have ha : ContDiff ℝ ∞ amp := by dsimp only [amp]; fun_prop
  have ha0 (τ : ℝ) : 0 < amp τ := mul_pos (inv_pos.mpr hM) (Real.exp_pos _)
  have hd (τ : ℝ) : deriv t τ = T * Real.exp (-τ) :=
    (dr85_log_time_deriv (s := s) (T := T) (τ := τ)).deriv
  have hJ (τ : ℝ) : 0 < deriv t τ := by rw [hd]; exact mul_pos hT (Real.exp_pos _)
  have hscale (τ : ℝ) : deriv t τ = δ * amp τ^(p.val-2)*ρ^p.val := by
    have hexponent : τ / (2-p.val) * (p.val-2) = -τ := by
      field_simp [sub_ne_zero.mpr hp.ne']
      ring
    rw [hd]
    dsimp only [amp, T]
    rw [Real.mul_rpow (inv_nonneg.mpr hM.le) (Real.exp_pos _).le,
      Real.inv_rpow hM.le, ← Real.rpow_neg hM.le, show -(p.val-2) = 2-p.val by ring, ← Real.exp_mul, hexponent]
    ring
  have hamp (τ : ℝ) : deriv amp τ = (2-p.val)⁻¹ * amp τ := by
    have hlin : HasDerivAt (fun τ : ℝ => τ / (2-p.val)) (2-p.val)⁻¹ τ := by
      simpa only [id_eq, one_div] using (hasDerivAt_id τ).div_const (2-p.val)
    have hder := ((Real.hasDerivAt_exp (τ / (2-p.val))).comp τ hlin).const_mul M⁻¹
    calc
      deriv amp τ = _ := hder.deriv
      _ = _ := by dsimp only [amp]; ring
  obtain ⟨B,hB,hEq,hOp⟩ := exists_smoothClockOperator (p := p) (ν := ν) (Λ := Λ)
    y hρ ht hJ ha A ha0 hscale
  let Bδ : StructureOperator n := fun z ξ => δ • B z ξ
  let : IsPStructure p ν Λ B := hB
  let hBδ : IsPStructure p (δ*ν) (δ*Λ) Bδ := isPStructure_smul hδ
  have hspace : (fun x : Space n => y + ρ • x) '' D = dr85Cube (16 * ρ) y :=
    dr85_affine_cube_image y hρ
  have ht0 : t 0 = s := by simp [t, dr85Time]
  have hFiniteSub (height : ℝ) (hh : 0 < height) :
      spaceTimeCylinder ((fun x : Space n => y + ρ • x) '' D) (t 0) (t height) ⊆ C := by
    rw [hspace, ht0]
    exact Set.prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl
      ((dr85_time_coherence (s := s) hT).1 height hh).2.le)
  have hFinite (height : ℝ) (hh : 0 < height) :
      HasEnergyOnOpen p (spaceTimeCylinder D 0 height) w Gw := by
    have ho : IsOpen (spaceTimeCylinder ((fun x : Space n => y + ρ • x) '' D)
        (t 0) (t height)) := by
      rw [hspace]
      exact (dr85_cube_isOpen _ _).prod isOpen_Ioo
    simpa only [w, Gw, Φ, a, amp, t, dr85Time, mul_comm ρ] using
      hasEnergyOnOpen_smooth_clock y hρ ht hJ hh ha.continuous
        (hu.restrict ho ((hFiniteSub height hh).trans hVU)).1.rawEnergy
  have hV : IsOpen V := hD.prod isOpen_Ioi
  have hq : QuasiMeasurePreserving Φ (volume.restrict V) (volume.restrict C) := by
    have h := quasiMeasurePreserving_smooth_clock y hρ ht hJ
    apply h.restrict
    intro z hz
    refine ⟨?_, (dr85_time_coherence (s := s) hT).1 z.2 hz.2⟩
    change y + ρ • z.1 ∈ dr85Cube (16 * ρ) y
    rw [← hspace]
    exact ⟨z.1, hz.1, rfl⟩
  have hRaw := (hu.restrict ((dr85_cube_isOpen _ _).prod isOpen_Ioo) hVU).1.rawEnergy
  have hm : AEStronglyMeasurable (fun z : Space n × ℝ => a z) (volume.restrict V) :=
    (ha.continuous.comp continuous_snd).aestronglyMeasurable
  have henergy : HasEnergyOnOpen p V w Gw := by
    refine ⟨hm.mul (hRaw.1.comp_quasiMeasurePreserving hq),
      (aestronglyMeasurable_const.mul hm).smul (hRaw.2.1.comp_quasiMeasurePreserving hq), ?_⟩
    intro E hE hc b c hbc hbox
    let height := max 1 (c + 1)
    have hh : 0 < height := zero_lt_one.trans_le (le_max_left _ _)
    have hh' : c < height := (lt_add_one c).trans_le (le_max_right _ _)
    exact (hFinite height hh).2.2 E hE hc b c hbc fun z hz =>
      ⟨(hbox hz).1, (hbox hz).2, hz.2.2.trans_lt hh'⟩
  have htests := hasIntegrableTests_of_coherent (A := Bδ) (ν := δ*ν) (Λ := δ*Λ) hV henergy.coherent
  have hInv (τ : ℝ) : (M * Real.exp (-τ/(2-p.val))) * amp τ = 1 := by
    rw [neg_div]
    dsimp only [amp]
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos (τ/(2-p.val))).ne']
  have hTest (φ : Analysis.smoothTestSubmodule V) :
      ∃ ψ : Analysis.smoothTestSubmodule U,
        tsupport ψ.val ⊆ C ∧
        ((∀ z, 0 ≤ φ.val z) → ∀ z, 0 ≤ ψ.val z) ∧
        (∀ z ∈ V, ψ.val (Φ z) = Real.exp (z.2/(2-p.val)) * φ.val z) ∧
        (∀ z ∈ V, testTimeDerivative ψ.val (Φ z) =
          (Real.exp (z.2/(2-p.val)) / (T * Real.exp (-z.2))) *
            (testTimeDerivative φ.val z + (2-p.val)⁻¹ * φ.val z)) ∧
        (∀ z ∈ V, testSpatialGradient ψ.val (Φ z) =
          (ρ⁻¹ * Real.exp (z.2/(2-p.val))) • testSpatialGradient φ.val z) ∧
        Integrable (weakIntegrand A u G ψ.val) (volume.restrict U) ∧
        (∫ z in V, weakIntegrand Bδ w Gw φ.val z) -
          (2-p.val)⁻¹ * (∫ z in V, w z * φ.val z) =
            (M * ρ ^ n)⁻¹ * ∫ z in U, weakIntegrand A u G ψ.val z := by
    obtain ⟨b, hb⟩ := (φ.property.2.1.isCompact.image continuous_snd).bddAbove
    let height := max 1 (b + 1)
    have hh : 0 < height := zero_lt_one.trans_le (le_max_left _ _)
    let W := spaceTimeCylinder D 0 height
    let Q := spaceTimeCylinder ((fun x : Space n => y + ρ • x) '' D) (t 0) (t height)
    have hW : tsupport φ.val ⊆ W := fun z hz =>
      ⟨(φ.property.2.2 hz).1, (φ.property.2.2 hz).2,
        (hb ⟨z, hz, rfl⟩).trans_lt ((lt_add_one b).trans_le (le_max_right _ _))⟩
    let φ' : Analysis.smoothTestSubmodule W :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hW⟩
    obtain ⟨ψ, hSupp, hVal, hPos, hTime, hSpace, _, _, _, hBalance⟩ :=
      exists_clockReaction_test (ν := ν) (Λ := Λ) hD hh y hρ ht hJ ha ha0 hamp hOp hu
        ((hFiniteSub height hh).trans hVU) φ'
    let ψM := M • ψ
    have hψM : tsupport ψM.val ⊆ Q := by
      refine (closure_minimal ?_ (isClosed_tsupport ψ.val)).trans hSupp
      intro z hz
      apply subset_tsupport
      exact fun he => hz (by change M * ψ.val z = 0; rw [he, mul_zero])
    have hWeak := integral_weakIntegrand_eq_of_tsupport_subset Bδ w Gw hW φ.property.2.2
    have hLocal (S : Set (Space n × ℝ)) (hS : tsupport φ.val ⊆ S) :
        (∫ z in S, w z * φ.val z) = ∫ z, w z * φ.val z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hz' => hz (hS hz')), mul_zero]
    have hValue := (hLocal W hW).trans (hLocal V φ.property.2.2).symm
    have hBalance' : (∫ z in W, weakIntegrand Bδ w Gw φ.val z) -
        (2-p.val)⁻¹ * (∫ z in W, w z * φ.val z) =
          (ρ ^ n)⁻¹ * ∫ z in U, weakIntegrand A u G ψ.val z := by
      simpa only [Bδ, w, Gw, Φ, a, amp, t, dr85Time, mul_comm ρ] using hBalance
    have hOutside (z : Space n × ℝ) (hz : ¬ z.2 < height) :
        z ∉ tsupport φ.val ∧ Φ z ∉ Q := by
      refine ⟨fun h => hz (hW h).2.2, fun h => hz ((strictMono_of_deriv_pos hJ).lt_iff_lt.mp h.2.2)⟩
    have hAmp (τ : ℝ) : M * amp τ = Real.exp (τ/(2-p.val)) := by
      dsimp only [amp]
      rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
    refine ⟨ψM, hψM.trans (hFiniteSub height hh), fun hφ z => mul_nonneg hM.le (hPos hφ z),
      ?_, ?_, ?_, hu.1.integrableTests ψM, ?_⟩
    · intro z hz
      by_cases hb : z.2 < height
      · change M * ψ.val (y + ρ • z.1, t z.2) = _
        rw [show ψ.val (y + ρ • z.1, t z.2) = amp z.2 * φ.val z from hVal z ⟨hz.2, hb⟩,
          ← mul_assoc, hAmp]
      · obtain ⟨hnφ, hnψ⟩ := hOutside z hb
        rw [image_eq_zero_of_notMem_tsupport (fun h => hnψ (hψM h)),
          image_eq_zero_of_notMem_tsupport hnφ, mul_zero]
    · intro z hz
      by_cases hb : z.2 < height
      · change testTimeDerivative (M • ψ.val) (y + ρ • z.1, t z.2) = _
        have hhTime : testTimeDerivative ψ.val (y + ρ • z.1, t z.2) = _ := hTime z ⟨hz.2, hb⟩
        rw [Equation.LocalEnergy.Weak.testTimeDerivative_const_smul _ _ ψ.property.1,
          hhTime, hd, ← mul_assoc, ← mul_div_assoc, hAmp]
      · obtain ⟨hnφ, hnψ⟩ := hOutside z hb
        rw [(testDerivatives_eq_zero_of_notMem_tsupport (fun h => hnψ (hψM h))).1,
          (testDerivatives_eq_zero_of_notMem_tsupport hnφ).1,
          image_eq_zero_of_notMem_tsupport hnφ, mul_zero, add_zero, mul_zero]
    · intro z hz
      by_cases hb : z.2 < height
      · change testSpatialGradient (M • ψ.val) (y + ρ • z.1, t z.2) = _
        have hhSpace : testSpatialGradient ψ.val (y + ρ • z.1, t z.2) = _ := hSpace z ⟨hz.2, hb⟩
        rw [Equation.LocalEnergy.Weak.testSpatialGradient_const_smul _ _ ψ.property.1,
          hhSpace, smul_smul, ← mul_div_assoc, hAmp, div_eq_inv_mul]
      · obtain ⟨hnφ, hnψ⟩ := hOutside z hb
        rw [(testDerivatives_eq_zero_of_notMem_tsupport (fun h => hnψ (hψM h))).2,
          (testDerivatives_eq_zero_of_notMem_tsupport hnφ).2, smul_zero]
    · have hscaleTest (z : Space n × ℝ) :
          weakIntegrand A u G ψM.val z = M * weakIntegrand A u G ψ.val z :=
        weakIntegrand_const_smul_test A u G M ψ.property.1 z
      simp_rw [hscaleTest]
      rw [integral_const_mul, ← hWeak, ← hValue, hBalance', mul_inv, mul_assoc,
        mul_left_comm M⁻¹, inv_mul_cancel_left₀ hM.ne']
  refine ⟨B, hB, hEq, hBδ, ⟨hV, henergy, htests, ?_⟩,
    fun hu₀ => (hq.ae hu₀).mono fun z hz => mul_nonneg (ha0 z.2).le hz, ?_, ?_, ?_, hTest⟩
  · intro φ
    refine ⟨Raw.HasEnergyOnOpen.integrable_value_mul_test hV henergy φ, ?_⟩
    intro hφ
    obtain ⟨ψ, _, hψ, _, _, _, _, hBalance⟩ := hTest φ
    apply sub_nonneg.mp
    rw [hBalance]
    exact mul_nonneg (by positivity) (by simpa using hu.2 ψ (hψ hφ))
  · intro z _
    change u (Φ z) = _ * (amp z.2 * u (Φ z))
    rw [← mul_assoc, hInv, one_mul]
  · intro z _
    change G (Φ z) = _ • ((ρ * amp z.2) • G (Φ z))
    rw [smul_smul, show M * ρ⁻¹ * Real.exp (-z.2/(2-p.val)) * (ρ * amp z.2) =
        (ρ⁻¹ * ρ) * ((M * Real.exp (-z.2/(2-p.val))) * amp z.2) by ring,
      hInv, inv_mul_cancel₀ hρ.ne', mul_one, one_smul]
  · intro τ
    have hexp : (2-p.val)*τ/(2-p.val) = τ := by field_simp [sub_ne_zero.mpr hp.ne']
    rw [hexp, show T = δ * M^(2-p.val) * ρ^p.val from rfl]
    calc
      _ = δ * (M^(2-p.val)*M^(p.val-2)) * (ρ^p.val*ρ^(-p.val)) *
          (Real.exp (-τ)*Real.exp τ) := by ring
      _ = δ := by
        rw [← Real.rpow_add hM, ← Real.rpow_add hρ, ← Real.exp_add,
          show 2-p.val+(p.val-2) = 0 by ring, add_neg_cancel, neg_add_cancel,
          Real.rpow_zero, Real.rpow_zero, Real.exp_zero, mul_one, mul_one, mul_one]

end PParabolic.Coefficient.Continuity
