/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Coefficient.Weak
public import PParabolic.Equation.Scaling.Tests
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
import PParabolic.Regularity.Continuity.IntrinsicAffineEnergyTransport
import PParabolic.Regularity.Hot.OneStep

/-! Affine transport of coefficient weak tests, energy, and traces for
`eq:coefficient-scaling` and `eq:weak-harnack`. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient

open Equation.LocalEnergy.Scaling
open Equation.Internal.LocalEnergy.Scaling
open Equation.LocalEnergy.Weak (testTimeDerivative testSpatialGradient HasEnergyOn)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)
open Regularity.Internal.LocalEnergy.Weak
  (intrinsic_affine_jacobian affine_open_energy_translated affine_open_integral_change
   translated_pushedTest_open_mem)
open Regularity.Internal.LocalEnergy.Scaling (exists_affine_value_pullback)

variable {n : ℕ} {p : Exponent} {A : StructureOperator n} {U : Set (Space n × ℝ)}
  {u v f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
  (z₀ : Space n × ℝ) {r q s : ℝ} (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)

local notation "Φ" => affineSpaceTime (Prod.fst z₀) (Prod.snd z₀) r s
local notation "e" => affineSpaceTimeHomeomorph (Prod.fst z₀) (Prod.snd z₀) hr hs
local notation "pull" => scaledValue (Prod.fst z₀) (Prod.snd z₀) r s q
local notation "pullGrad" => scaledGradient (Prod.fst z₀) (Prod.snd z₀) r s q

/-- The extra constant multiplying the normalized field of `eq:coefficient-scaling`
when the positive affine time factor is (s). -/
def affineTimeMultiplier (p : Exponent) (r q s : ℝ) : ℝ :=
  s / (q ^ (2 - p.val) * r ^ p.val)

/-- The weak field of `eq:coefficient-scaling` for any positive clock factor. -/
def timedAffineOperator (p : Exponent) (A : StructureOperator n)
    (z₀ : Space n × ℝ) (r q s : ℝ) : StructureOperator n :=
  fun z ξ => affineTimeMultiplier p r q s • affineOperator p A z₀ r q s z ξ

/-- The source in the affine equation of `eq:coefficient-scaling`. -/
def affineSource (z₀ : Space n × ℝ) (r q s : ℝ) (f : Space n × ℝ → ℝ) :
    Space n × ℝ → ℝ :=
  fun z => (s / q) * f (affineSpaceTime z₀.1 z₀.2 r s z)

/-- The time multiplier of `eq:coefficient-scaling` on a positive affine chart. -/
def positiveAffineTimeMultiplier (p : Exponent) (r q s : ℝ)
    (_hr : 0 < r) (_hq : 0 < q) (_hs : 0 < s) : ℝ :=
  affineTimeMultiplier p r q s

/-- The clock formulas of `eq:coefficient-scaling` agree on positive charts. -/
theorem positiveAffineTimeMultiplier_eq_affineTimeMultiplier (p : Exponent) (r q s : ℝ)
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    positiveAffineTimeMultiplier p r q s hr hq hs = affineTimeMultiplier p r q s :=
  rfl

/-- The weak field of `eq:coefficient-scaling` on a positive affine chart. -/
def positiveTimedAffineOperator (p : Exponent) (A : StructureOperator n)
    (z₀ : Space n × ℝ) (r q s : ℝ) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    StructureOperator n :=
  fun z ξ => positiveAffineTimeMultiplier p r q s hr hq hs •
    positiveAffineOperator p A z₀ r q s hr hq hs z ξ

/-- The timed fields of `eq:coefficient-scaling` agree on positive charts. -/
theorem positiveTimedAffineOperator_eq_timedAffineOperator (p : Exponent) (A : StructureOperator n)
    (z₀ : Space n × ℝ) (r q s : ℝ) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    positiveTimedAffineOperator p A z₀ r q s hr hq hs = timedAffineOperator p A z₀ r q s :=
  rfl

/-- The transformed source of `eq:coefficient-scaling` on a positive affine chart. -/
def positiveAffineSource (z₀ : Space n × ℝ) (r q s : ℝ) (f : Space n × ℝ → ℝ)
    (_hr : 0 < r) (_hq : 0 < q) (_hs : 0 < s) : Space n × ℝ → ℝ :=
  affineSource z₀ r q s f

/-- The source pullback formulas of `eq:coefficient-scaling` agree on positive charts. -/
theorem positiveAffineSource_eq_affineSource (z₀ : Space n × ℝ) (r q s : ℝ)
    (f : Space n × ℝ → ℝ) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    positiveAffineSource z₀ r q s f hr hq hs = affineSource z₀ r q s f :=
  rfl

/-- The multiplier of `eq:coefficient-scaling` is positive. -/
theorem affineTimeMultiplier_pos (p : Exponent) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    0 < positiveAffineTimeMultiplier p r q s hr hq hs := by
  unfold positiveAffineTimeMultiplier affineTimeMultiplier
  positivity

/-- The intrinsic clock removes the extra multiplier in `eq:coefficient-scaling`. -/
theorem timedAffineOperator_intrinsic :
    positiveTimedAffineOperator p A z₀ r q (q ^ (2 - p.val) * r ^ p.val) hr hq (by positivity) =
      rescaledOperator p A z₀ r q hr hq := by
  have ht : 0 < q ^ (2 - p.val) * r ^ p.val := by positivity
  funext z ξ
  simp [positiveTimedAffineOperator, positiveAffineTimeMultiplier, affineTimeMultiplier,
    positiveAffineOperator, ht.ne', rescaledOperator]

/-- The equivalent combined flux factor for a general clock in `eq:coefficient-scaling`. -/
private theorem affine_flux_factor (p : Exponent) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    positiveAffineTimeMultiplier p r q s hr hq hs * (r / q) ^ (p.val - 1) = (s / q) * r⁻¹ := by
  have hrp : r ^ p.val = r ^ (p.val - 1) * r := by
    conv_lhs => rw [show p.val = (p.val - 1) + 1 by ring]
    rw [Real.rpow_add hr, Real.rpow_one]
  have hqp : q ^ (2 - p.val) * q ^ (p.val - 1) = q := by
    rw [← Real.rpow_add hq, show 2 - p.val + (p.val - 1) = 1 by ring, Real.rpow_one]
  have hqr : (q ^ (p.val - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  have hrr : (r ^ (p.val - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  unfold positiveAffineTimeMultiplier affineTimeMultiplier
  rw [Real.div_rpow hr.le hq.le, hrp]
  calc
    _ = s * r ^ (p.val - 1) / ((q ^ (2 - p.val) * q ^ (p.val - 1)) *
        (r ^ (p.val - 1) * r)) := by
      have hq' := (Real.rpow_pos_of_pos hq (2 - p.val)).ne'
      field_simp
    _ = _ := by rw [hqp]; field_simp

/-- Multiplication by the fixed positive clock factor in `eq:coefficient-scaling`
scales both structure constants. -/
private theorem isPStructure_smul {ν Λ δ : ℝ} [hA : IsPStructure p ν Λ A] (hδ : 0 < δ) :
    IsPStructure p (δ * ν) (δ * Λ) (fun z ξ => δ • A z ξ) where
  ν_pos := mul_pos hδ hA.ν_pos
  Λ_pos := mul_pos hδ hA.Λ_pos
  measurable ξ := (hA.measurable ξ).const_smul δ
  continuous := hA.continuous.mono fun _ h => h.const_smul δ
  coercive := hA.coercive.mono fun _ h ξ => by
    rw [real_inner_smul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h ξ) hδ.le
  growth := hA.growth.mono fun _ h ξ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h ξ) hδ.le
  strictMono := hA.strictMono.mono fun _ h ξ η hne => by
    rw [← smul_sub, real_inner_smul_left]
    exact mul_pos hδ (h ξ η hne)
  odd := hA.odd.mono fun _ h ξ => by rw [h ξ, smul_neg]

include hr hq hs in
/-- The weak field for a general positive time factor in `eq:coefficient-scaling`
has the original bounds multiplied by the fixed clock multiplier. -/
theorem isPStructure_timedAffineOperator {ν Λ : ℝ} [IsPStructure p ν Λ A] :
    IsPStructure p (positiveAffineTimeMultiplier p r q s hr hq hs * ν) (positiveAffineTimeMultiplier p r q s hr hq hs * Λ)
      (positiveTimedAffineOperator p A z₀ r q s hr hq hs) := by
  let := isPStructure_affineOperator p ν Λ A z₀ r q s hr hq hs
  exact isPStructure_smul (affineTimeMultiplier_pos p hr hq hs)

include hr hq hs in
/-- The weak field of `eq:coefficient-scaling` for any positive clock scales all three
Wiener constants, including the constant of `eq:coefficient-monotonicity`. -/
theorem isWienerStructure_timedAffineOperator {ν Λ ν₁ : ℝ} [IsWienerStructure p ν Λ ν₁ A] :
    let δ := positiveAffineTimeMultiplier p r q s hr hq hs
    IsWienerStructure p (δ * ν) (δ * Λ) (δ * ν₁) (positiveTimedAffineOperator p A z₀ r q s hr hq hs) := by
  let δ := positiveAffineTimeMultiplier p r q s hr hq hs
  let B := positiveAffineOperator p A z₀ r q s hr hq hs
  have hB := isWienerStructure_affineOperator p ν Λ ν₁ A z₀ r q s hr hq hs
  have hδ := affineTimeMultiplier_pos p hr hq hs
  refine {
    toIsPStructure := isPStructure_timedAffineOperator (ν := ν) (Λ := Λ) z₀ hr hq hs
    ν₁_pos := mul_pos hδ hB.ν₁_pos
    uniformMono := ?_ }
  intro hp
  filter_upwards [hB.uniformMono hp] with z hz
  intro ξ η
  change δ * ν₁ * ‖ξ - η‖ ^ p.val ≤ inner ℝ (δ • B z ξ - δ • B z η) (ξ - η)
  rw [← smul_sub, real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hz ξ η) hδ.le

include hr hq hs in
/-- The weak field of `eq:coefficient-scaling` for any positive clock inherits
`eq:resol-coefficient-continuity` at tolerance `ε` by applying it at `ε / δ`. -/
theorem isResolutivityStructure_timedAffineOperator {ν Λ : ℝ} [IsResolutivityStructure p ν Λ A] :
    let δ := positiveAffineTimeMultiplier p r q s hr hq hs
    IsResolutivityStructure p (δ * ν) (δ * Λ) (positiveTimedAffineOperator p A z₀ r q s hr hq hs) := by
  let δ := positiveAffineTimeMultiplier p r q s hr hq hs
  let B := positiveAffineOperator p A z₀ r q s hr hq hs
  have hB := isResolutivityStructure_affineOperator p ν Λ A z₀ r q s hr hq hs
  have hδ := affineTimeMultiplier_pos p hr hq hs
  refine {
    toIsPStructure := isPStructure_timedAffineOperator (ν := ν) (Λ := Λ) z₀ hr hq hs
    uniformContinuous := ?_ }
  intro ε hε
  obtain ⟨C, hC⟩ := hB.uniformContinuous (ε / δ) (div_pos hε hδ)
  refine ⟨δ * C, ?_⟩
  filter_upwards [hC] with z hz
  intro ξ η
  change ‖δ • B z ξ - δ • B z η‖ ≤
    ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + (δ * C) * ‖ξ - η‖ ^ (p.val - 1)
  have he : δ * (ε / δ) = ε := by
    rw [mul_comm, div_mul_cancel₀ _ hδ.ne']
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  calc
    _ ≤ δ * ((ε / δ) * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + C * ‖ξ - η‖ ^ (p.val - 1)) :=
      mul_le_mul_of_nonneg_left (hz ξ η) hδ.le
    _ = _ := by simp only [mul_add, ← mul_assoc, he]

include hr hs in
/-- A positive chart preserves and reflects restricted-volume events in
`eq:coefficient-scaling`. -/
theorem ae_affine_preimage_iff (U : Set (Space n × ℝ)) (F : Space n × ℝ → Prop) :
    (∀ᵐ z ∂volume.restrict (Φ ⁻¹' U), F (Φ z)) ↔ ∀ᵐ z ∂volume.restrict U, F z := by
  have hm := (affineSpaceTimeEquiv z₀.1 z₀.2 hr hs).measurableEmbedding.ae_map_iff
    (μ := volume.restrict (Φ ⁻¹' U)) (p := F)
  rw [coe_affineSpaceTimeEquiv, intrinsic_affine_jacobian U z₀.1 r s z₀.2 hr hs,
    Measure.ae_ennreal_smul_measure_iff (by positivity)] at hm
  exact hm.symm

include hr hq hs in
/-- Almost-everywhere order is preserved and reflected by `eq:coefficient-scaling`. -/
theorem ae_le_affine_iff :
    pull u ≤ᵐ[volume.restrict (Φ ⁻¹' U)] pull v ↔ u ≤ᵐ[volume.restrict U] v := by
  change (∀ᵐ z ∂volume.restrict (Φ ⁻¹' U), pull u z ≤ pull v z) ↔
    ∀ᵐ z ∂volume.restrict U, u z ≤ v z
  rw [← ae_affine_preimage_iff z₀ hr hs U (fun z => u z ≤ v z)]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ =>
    mul_le_mul_iff_right₀ (inv_pos.mpr hq))

include hr hs in
/-- The bounded source remains bounded on the affine domain of `eq:coefficient-scaling`. -/
theorem memLp_affineSource (hq : 0 < q) {k : ℝ≥0∞} (hf : MemLp f k (volume.restrict U)) :
    MemLp (positiveAffineSource z₀ r q s f hr hq hs) k (volume.restrict (Φ ⁻¹' U)) := by
  have hm := (affineSpaceTimeEquiv z₀.1 z₀.2 hr hs).memLp_map_measure_iff
    (μ := volume.restrict (Φ ⁻¹' U)) (g := f) (p := k)
  rw [coe_affineSpaceTimeEquiv, intrinsic_affine_jacobian U z₀.1 r s z₀.2 hr hs] at hm
  exact (hm.mp (hf.smul_measure ENNReal.ofReal_ne_top)).const_smul (s / q)

/-- The inverse chart of `eq:coefficient-scaling`, expressed as another affine chart. -/
private theorem affineSpaceTime_inverse :
    affineSpaceTime (-(r⁻¹ • z₀.1)) (-z₀.2 / s) r⁻¹ s⁻¹ = (e).symm := by
  funext z
  rw [affineSpaceTimeHomeomorph_symm_apply]
  apply Prod.ext
  · change -(r⁻¹ • z₀.1) + r⁻¹ • z.1 = r⁻¹ • (z.1 - z₀.1)
    rw [smul_sub, sub_eq_add_neg, add_comm]
  · change -z₀.2 / s + s⁻¹ * z.2 = (z.2 - z₀.2) / s
    ring

include hr hq hs in
/-- The pullback of raw open energy in `eq:coefficient-scaling` uses the designated gradient. -/
theorem hasEnergyOnOpen_affine (h : HasEnergyOnOpen p U u G) :
    HasEnergyOnOpen p (Φ ⁻¹' U) (pull u) (pullGrad G) := by
  obtain ⟨hu, hG⟩ :=
    affine_open_energy_translated p U u G h.1 h.coherent z₀.1 q r s z₀.2 hq hr hs
  exact hasEnergyOnOpen_of_coherent hu hG

include hr hq hs in
/-- Composing a chart and its inverse recovers the open set and the literal
value and gradient of `eq:coefficient-scaling`. -/
private theorem inverse_affine_data :
    affineSpaceTime (-(r⁻¹ • z₀.1)) (-z₀.2 / s) r⁻¹ s⁻¹ ⁻¹' (Φ ⁻¹' U) = U ∧
    scaledValue (-(r⁻¹ • z₀.1)) (-z₀.2 / s) r⁻¹ s⁻¹ q⁻¹ (pull u) = u ∧
    scaledGradient (-(r⁻¹ • z₀.1)) (-z₀.2 / s) r⁻¹ s⁻¹ q⁻¹ (pullGrad G) = G := by
  have he := affineSpaceTime_inverse z₀ hr hs
  have hset : affineSpaceTime (-(r⁻¹ • z₀.1)) (-z₀.2 / s) r⁻¹ s⁻¹ ⁻¹' (Φ ⁻¹' U) = U := by
    rw [he]
    ext x
    change e ((e).symm x) ∈ U ↔ x ∈ U
    rw [Homeomorph.apply_symm_apply]
  have hu : scaledValue (-(r⁻¹ • z₀.1)) (-z₀.2 / s) r⁻¹ s⁻¹ q⁻¹ (pull u) = u := by
    funext x
    change (q⁻¹)⁻¹ * (q⁻¹ * u (e (affineSpaceTime _ _ _ _ x))) = u x
    rw [he, Homeomorph.apply_symm_apply, inv_inv, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  have hG : scaledGradient (-(r⁻¹ • z₀.1)) (-z₀.2 / s) r⁻¹ s⁻¹ q⁻¹ (pullGrad G) = G := by
    funext x
    change (r⁻¹ / q⁻¹) • ((r / q) • G (e (affineSpaceTime _ _ _ _ x))) = G x
    rw [he, Homeomorph.apply_symm_apply, smul_smul,
      show (r⁻¹ / q⁻¹) * (r / q) = 1 by field_simp, one_smul]
  exact ⟨hset,hu,hG⟩

include hr hq hs in
/-- Raw open energy is preserved and reflected by the chart in `eq:coefficient-scaling`. -/
theorem hasEnergyOnOpen_affine_iff :
    HasEnergyOnOpen p (Φ ⁻¹' U) (pull u) (pullGrad G) ↔ HasEnergyOnOpen p U u G := by
  refine ⟨fun h => ?_, hasEnergyOnOpen_affine z₀ hr hq hs⟩
  have h' := hasEnergyOnOpen_affine (-(r⁻¹ • z₀.1), -z₀.2 / s)
    (inv_pos.mpr hr) (inv_pos.mpr hq) (inv_pos.mpr hs) h
  obtain ⟨hset,hu,hG⟩ := inverse_affine_data (U := U) (u := u) (G := G) z₀ hr hq hs
  rwa [hset,hu,hG] at h'

include hr hs in
/-- The test in physical coordinates in the change of variables of `eq:coefficient-scaling`. -/
def affinePushTest (U : Set (Space n × ℝ))
    (φ : Analysis.smoothTestSubmodule (Φ ⁻¹' U)) : Analysis.smoothTestSubmodule U :=
  ⟨pushedTest z₀.1 z₀.2 r s φ, by
    exact translated_pushedTest_open_mem U z₀.1 r s z₀.2 hr hs φ⟩

include hr hs in
/-- Every physical test of `eq:coefficient-scaling` also has a normalized test. -/
def affinePullTest (U : Set (Space n × ℝ)) (ψ : Analysis.smoothTestSubmodule U) :
    Analysis.smoothTestSubmodule (Φ ⁻¹' U) :=
  ⟨ψ.val ∘ Φ, ψ.property.1.comp (by unfold affineSpaceTime affineSpace affineTime; fun_prop), ψ.property.2.1.comp_homeomorph e, by
    change tsupport (ψ.val ∘ e) ⊆ e ⁻¹' U
    rw [tsupport_comp_eq_preimage]
    exact preimage_mono ψ.property.2.2⟩

/-- The inverse chart cancels on the tests of `eq:coefficient-scaling`. -/
@[simp] theorem affine_push_pull_test (U : Set (Space n × ℝ))
    (ψ : Analysis.smoothTestSubmodule U) :
    affinePushTest z₀ hr hs U (affinePullTest z₀ hr hs U ψ) = ψ := by
  apply Subtype.ext
  funext x
  change ψ.val (e (r⁻¹ • (x.1 - z₀.1), (x.2 - z₀.2) / s)) = ψ.val x
  rw [← affineSpaceTimeHomeomorph_symm_apply z₀.1 z₀.2 hr hs, Homeomorph.apply_symm_apply]

include hq in
/-- Pointwise pairing of the actual flux in the change of variables
of `eq:coefficient-scaling`. -/
theorem weakIntegrand_affine (φ : Analysis.smoothTestSubmodule (Φ ⁻¹' U))
    (z : Space n × ℝ) :
    weakIntegrand (positiveTimedAffineOperator p A z₀ r q s hr hq hs) (pull u) (pullGrad G) φ z =
      (s / q) * weakIntegrand A u G (affinePushTest z₀ hr hs U φ) (Φ z) := by
  change weakIntegrand _ _ _ _ _ =
    (s / q) * weakIntegrand A u G (pushedTest z₀.1 z₀.2 r s φ) (Φ z)
  rw [weakIntegrand, weakIntegrand,
    testTimeDerivative_pushedTest _ _ _ _ φ.property.1,
    testSpatialGradient_pushedTest _ _ _ _ φ.property.1,
    inverse_affineSpaceTime_apply _ _ hr hs]
  simp only [positiveTimedAffineOperator, positiveAffineOperator, affineOperator,
    scaledValue, scaledGradient, smul_smul, show (q / r) * (r / q) = 1 by field_simp, one_smul,
    affine_flux_factor p hr hq hs, real_inner_smul_left, real_inner_smul_right]
  change -(q⁻¹ * u (Φ z)) * testTimeDerivative φ z +
      ((s / q) * r⁻¹) * inner ℝ (A (Φ z) (G (Φ z))) (testSpatialGradient φ z) =
    (s / q) * (-u (Φ z) * (s⁻¹ * testTimeDerivative φ z) +
      r⁻¹ * inner ℝ (A (Φ z) (G (Φ z))) (testSpatialGradient φ z))
  field_simp

include hq in
/-- The test-integral factor is (1/(qr^n)) in `eq:coefficient-scaling`. -/
theorem integral_weakIntegrand_affine (φ : Analysis.smoothTestSubmodule (Φ ⁻¹' U)) :
    (∫ z in Φ ⁻¹' U, weakIntegrand (positiveTimedAffineOperator p A z₀ r q s hr hq hs)
      (pull u) (pullGrad G) φ z) =
    (q * r ^ n)⁻¹ * ∫ z in U, weakIntegrand A u G (affinePushTest z₀ hr hs U φ) z := by
  simp_rw [weakIntegrand_affine z₀ hr hq hs φ]
  rw [integral_const_mul, affine_open_integral_change U z₀.1 z₀.2 r s hr hs]
  field_simp

/-- The literal forcing pairing transforms with the same factor in
`eq:coefficient-scaling`. -/
theorem integral_source_affine (hq : 0 < q) (φ : Analysis.smoothTestSubmodule (Φ ⁻¹' U)) :
    (∫ z in Φ ⁻¹' U, positiveAffineSource z₀ r q s f hr hq hs z * φ.val z) =
    (q * r ^ n)⁻¹ * ∫ z in U, f z * (affinePushTest z₀ hr hs U φ).val z := by
  have h (z : Space n × ℝ) :
      positiveAffineSource z₀ r q s f hr hq hs z * φ.val z =
        (s / q) * (f (Φ z) * (affinePushTest z₀ hr hs U φ).val (Φ z)) := by
    change (s / q * f (Φ z)) * φ.val z =
      (s / q) * (f (Φ z) * pushedTest z₀.1 z₀.2 r s φ (Φ z))
    unfold pushedTest
    rw [inverse_affineSpaceTime_apply _ _ hr hs, mul_assoc]
  simp_rw [h]
  rw [integral_const_mul, affine_open_integral_change U z₀.1 z₀.2 r s hr hs
    (fun z => f z * (affinePushTest z₀ hr hs U φ).val z)]
  field_simp

include hr hq hs in
/-- The data of `eq:coefficient-scaling` transport in both directions
on the same coherent pair. -/
theorem weakData_affine_iff {ν Λ : ℝ} [IsPStructure p ν Λ A] :
    WeakData p (positiveTimedAffineOperator p A z₀ r q s hr hq hs) (Φ ⁻¹' U)
      (pull u) (pullGrad G) (positiveAffineSource z₀ r q s f hr hq hs) ↔ WeakData p A U u G f := by
  constructor
  · intro h
    have ho : IsOpen U := by
      have he : (e).symm ⁻¹' (Φ ⁻¹' U) = U := by
        ext x
        change e ((e).symm x) ∈ U ↔ x ∈ U
        rw [Homeomorph.apply_symm_apply]
      rw [← he]
      exact h.isOpen.preimage (e).symm.continuous
    have hsf : MemLp (f ∘ Φ) ∞ (volume.restrict (Φ ⁻¹' U)) := by
      have h' := h.source_memLp.const_smul (s / q)⁻¹
      convert h' using 1
      funext x
      simp only [Function.comp_apply, Pi.smul_apply, positiveAffineSource, affineSource, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (div_pos hs hq).ne', one_mul]
    have hm := (affineSpaceTimeEquiv z₀.1 z₀.2 hr hs).memLp_map_measure_iff
      (μ := volume.restrict (Φ ⁻¹' U)) (g := f) (p := ∞)
    rw [coe_affineSpaceTimeEquiv, intrinsic_affine_jacobian U z₀.1 r s z₀.2 hr hs] at hm
    let j : ℝ≥0∞ := ENNReal.ofReal ((r ^ n * s)⁻¹)
    have hj : j ≠ 0 := by dsimp [j]; positivity
    have hc : j⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hj
    have hf : MemLp f ∞ (volume.restrict U) := (hm.mpr hsf).of_measure_le_smul hc (le_of_eq (by
      change volume.restrict U = j⁻¹ • j • volume.restrict U
      rw [smul_smul, ENNReal.inv_mul_cancel hj ENNReal.ofReal_ne_top, one_smul]))
    exact WeakData.of_rawEnergy (ν := ν) (Λ := Λ) ho
      ((hasEnergyOnOpen_affine_iff z₀ hr hq hs).mp h.rawEnergy) hf
  · intro h
    let := isPStructure_timedAffineOperator (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ hr hq hs
    exact WeakData.of_rawEnergy (ν := positiveAffineTimeMultiplier p r q s hr hq hs * ν)
      (Λ := positiveAffineTimeMultiplier p r q s hr hq hs * Λ) (h.isOpen.preimage (e).continuous)
      (hasEnergyOnOpen_affine z₀ hr hq hs h.rawEnergy) (memLp_affineSource z₀ hr hs hq h.source_memLp)

/-- The weak supersolution with bounded forcing is invariant under the
affine change of variables of `eq:coefficient-scaling`. -/
theorem isWeakSupersolutionWith_affine_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsWeakSupersolutionWith p (positiveTimedAffineOperator p A z₀ r q s hr hq hs) (Φ ⁻¹' U)
      (pull u) (pullGrad G) (positiveAffineSource z₀ r q s f hr hq hs) ↔ IsWeakSupersolutionWith p A U u G f := by
  have hfac : 0 < (q * r ^ n)⁻¹ := by positivity
  constructor
  · intro h
    refine ⟨(weakData_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mp h.1, ?_⟩
    intro ψ hψ
    have ht := h.2 (affinePullTest z₀ hr hs U ψ) (fun z => hψ (Φ z))
    simpa only [integral_weakIntegrand_affine z₀ hr hq hs, integral_source_affine z₀ hr hs hq,
      affine_push_pull_test, mul_le_mul_iff_right₀ hfac] using ht
  · intro h
    refine ⟨(weakData_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mpr h.1, ?_⟩
    intro φ hφ
    rw [integral_weakIntegrand_affine z₀ hr hq hs, integral_source_affine z₀ hr hs hq,
      mul_le_mul_iff_right₀ hfac]
    apply h.2
    intro z
    change 0 ≤ pushedTest z₀.1 z₀.2 r s φ z
    exact hφ _

/-- The intrinsic specialization of the weak supersolution in `eq:coefficient-scaling`. -/
theorem isWeakSupersolutionWith_rescaled_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) :
    let s := q ^ (2 - p.val) * r ^ p.val
    IsWeakSupersolutionWith p (rescaledOperator p A z₀ r q hr hq) (affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U)
      (scaledValue z₀.1 z₀.2 r s q u) (scaledGradient z₀.1 z₀.2 r s q G) (positiveAffineSource z₀ r q s f hr hq
        (mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _))) ↔ IsWeakSupersolutionWith p A U u G f := by
  dsimp only
  rw [← timedAffineOperator_intrinsic (p := p) (A := A) z₀ hr hq]
  exact isWeakSupersolutionWith_affine_iff (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ hr hq (s := q ^ (2 - p.val) * r ^ p.val) (by positivity)

/-- The weak subsolution with bounded forcing is invariant under the
affine change of variables of `eq:coefficient-scaling`. -/
theorem isWeakSubsolutionWith_affine_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsWeakSubsolutionWith p (positiveTimedAffineOperator p A z₀ r q s hr hq hs) (Φ ⁻¹' U)
      (pull u) (pullGrad G) (positiveAffineSource z₀ r q s f hr hq hs) ↔ IsWeakSubsolutionWith p A U u G f := by
  have hfac : 0 < (q * r ^ n)⁻¹ := by positivity
  constructor
  · intro h
    refine ⟨(weakData_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mp h.1, ?_⟩
    intro ψ hψ
    have ht := h.2 (affinePullTest z₀ hr hs U ψ) (fun z => hψ (Φ z))
    simpa only [integral_weakIntegrand_affine z₀ hr hq hs, integral_source_affine z₀ hr hs hq,
      affine_push_pull_test, mul_le_mul_iff_right₀ hfac] using ht
  · intro h
    refine ⟨(weakData_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mpr h.1, ?_⟩
    intro φ hφ
    rw [integral_weakIntegrand_affine z₀ hr hq hs, integral_source_affine z₀ hr hs hq,
      mul_le_mul_iff_right₀ hfac]
    apply h.2
    intro z
    change 0 ≤ pushedTest z₀.1 z₀.2 r s φ z
    exact hφ _

/-- The intrinsic specialization of the weak subsolution in `eq:coefficient-scaling`. -/
theorem isWeakSubsolutionWith_rescaled_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) :
    let s := q ^ (2 - p.val) * r ^ p.val
    IsWeakSubsolutionWith p (rescaledOperator p A z₀ r q hr hq) (affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U)
      (scaledValue z₀.1 z₀.2 r s q u) (scaledGradient z₀.1 z₀.2 r s q G) (positiveAffineSource z₀ r q s f hr hq
        (mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _))) ↔ IsWeakSubsolutionWith p A U u G f := by
  dsimp only
  rw [← timedAffineOperator_intrinsic (p := p) (A := A) z₀ hr hq]
  exact isWeakSubsolutionWith_affine_iff (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ hr hq (s := q ^ (2 - p.val) * r ^ p.val) (by positivity)

/-- The weak solution with bounded forcing is invariant under the
affine change of variables of `eq:coefficient-scaling`. -/
theorem isWeakSolutionWith_affine_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsWeakSolutionWith p (positiveTimedAffineOperator p A z₀ r q s hr hq hs) (Φ ⁻¹' U)
      (pull u) (pullGrad G) (positiveAffineSource z₀ r q s f hr hq hs) ↔ IsWeakSolutionWith p A U u G f := by
  have hfac : 0 < (q * r ^ n)⁻¹ := by positivity
  constructor
  · intro h
    refine ⟨(weakData_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mp h.1, ?_⟩
    intro ψ
    have ht := h.2 (affinePullTest z₀ hr hs U ψ)
    simpa only [integral_weakIntegrand_affine z₀ hr hq hs, integral_source_affine z₀ hr hs hq,
      affine_push_pull_test, mul_right_inj' hfac.ne'] using ht
  · intro h
    refine ⟨(weakData_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mpr h.1, ?_⟩
    intro φ
    rw [integral_weakIntegrand_affine z₀ hr hq hs, integral_source_affine z₀ hr hs hq,
      mul_right_inj' hfac.ne']
    exact h.2 (affinePushTest z₀ hr hs U φ)

/-- The intrinsic specialization of the weak solution in `eq:coefficient-scaling`. -/
theorem isWeakSolutionWith_rescaled_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) :
    let s := q ^ (2 - p.val) * r ^ p.val
    IsWeakSolutionWith p (rescaledOperator p A z₀ r q hr hq) (affineSpaceTime z₀.1 z₀.2 r s ⁻¹' U)
      (scaledValue z₀.1 z₀.2 r s q u) (scaledGradient z₀.1 z₀.2 r s q G) (positiveAffineSource z₀ r q s f hr hq
        (mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _))) ↔ IsWeakSolutionWith p A U u G f := by
  dsimp only
  rw [← timedAffineOperator_intrinsic (p := p) (A := A) z₀ hr hq]
  exact isWeakSolutionWith_affine_iff (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ hr hq (s := q ^ (2 - p.val) * r ^ p.val) (by positivity)

/-- The test maps of `eq:coefficient-scaling` also cancel on the normalized side. -/
@[simp] theorem affine_pull_push_test (U : Set (Space n × ℝ))
    (φ : Analysis.smoothTestSubmodule (Φ ⁻¹' U)) :
    affinePullTest z₀ hr hs U (affinePushTest z₀ hr hs U φ) = φ := by
  apply Subtype.ext
  funext z
  change pushedTest z₀.1 z₀.2 r s φ (Φ z) = φ.val z
  unfold pushedTest
  rw [inverse_affineSpaceTime_apply _ _ hr hs]

/-- Every normalized gradient has an original-coordinate representative for
`eq:coefficient-scaling`. -/
private theorem scaledGradient_surjective (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    Function.Surjective (pullGrad) := by
  intro H
  use fun z => (q / r) • H ((affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs).symm z)
  funext z
  change (r / q) • ((q / r) • H ((affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs).symm
    (affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs z))) = H z
  rw [Homeomorph.symm_apply_apply, smul_smul,
    show (r / q) * (q / r) = 1 by field_simp, one_smul]

/-- The weak supersolution of `eq:coefficient-scaling` transports with
its existentially quantified coherent gradient. -/
theorem isWeakSupersolution_affine_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsWeakSupersolution p (positiveTimedAffineOperator p A z₀ r q s hr hq hs) (Φ ⁻¹' U)
      (pull u) (positiveAffineSource z₀ r q s f hr hq hs) ↔ IsWeakSupersolution p A U u f := by
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨G',rfl⟩ := scaledGradient_surjective z₀ hr hq hs H
    exact ⟨G', (isWeakSupersolutionWith_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mp h⟩
  · rintro ⟨G',h⟩
    exact ⟨pullGrad G', (isWeakSupersolutionWith_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mpr h⟩

/-- The weak subsolution of `eq:coefficient-scaling` transports with
its existentially quantified coherent gradient. -/
theorem isWeakSubsolution_affine_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsWeakSubsolution p (positiveTimedAffineOperator p A z₀ r q s hr hq hs) (Φ ⁻¹' U)
      (pull u) (positiveAffineSource z₀ r q s f hr hq hs) ↔ IsWeakSubsolution p A U u f := by
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨G',rfl⟩ := scaledGradient_surjective z₀ hr hq hs H
    exact ⟨G', (isWeakSubsolutionWith_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mp h⟩
  · rintro ⟨G',h⟩
    exact ⟨pullGrad G', (isWeakSubsolutionWith_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mpr h⟩

/-- The weak solution of `eq:coefficient-scaling` transports with
its existentially quantified coherent gradient. -/
theorem isWeakSolution_affine_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsWeakSolution p (positiveTimedAffineOperator p A z₀ r q s hr hq hs) (Φ ⁻¹' U)
      (pull u) (positiveAffineSource z₀ r q s f hr hq hs) ↔ IsWeakSolution p A U u f := by
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨G',rfl⟩ := scaledGradient_surjective z₀ hr hq hs H
    exact ⟨G', (isWeakSolutionWith_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mp h⟩
  · rintro ⟨G',h⟩
    exact ⟨pullGrad G', (isWeakSolutionWith_affine_iff (ν := ν) (Λ := Λ) z₀ hr hq hs).mpr h⟩

section Paths

open FunctionSpaces (ValueLp spatialMeasure DirichletSpace)
open FunctionSpaces.Evolution (Time ClosedTime HPath DirichletDual timeMeasure)
open FunctionSpaces.Internal.Evolution (HasDistributionalTimeDerivative)
open FunctionSpaces.Internal.Legacy.DirichletSpace (toValueLp)
open Regularity.Internal.LocalEnergy.Scaling
  (energyTimeAffine memLp_energyTimeAffine integral_energyTimeAffine
   exists_pushed_dirichlet_tests exists_affine_dirichlet_pullback)

variable {D E : Set (Space n)} {a c : ℝ} {hn : 2 ≤ n} {hp : IsEnergyExponent n p}

local notation "X" => affineSpace (Prod.fst z₀) r
local notation "T" t:arg => (Prod.snd z₀ + s * t)

/-- Spatial restricted-volume events on a slice in `eq:coefficient-scaling`. -/
theorem ae_affine_slice_iff (hr : 0 < r) (D : Set (Space n)) (F : Space n → Prop) :
    (∀ᵐ x ∂spatialMeasure (X ⁻¹' D), F (X x)) ↔ ∀ᵐ x ∂spatialMeasure D, F x :=
  ae_affineSpace_iff z₀.1 hr D F

/-- The order on raw slices at a fixed time is invariant under `eq:coefficient-scaling`. -/
theorem ae_le_slice_affine_iff (hr : 0 < r) (hq : 0 < q) (t : ℝ) :
    (∀ᵐ x ∂spatialMeasure (X ⁻¹' D), pull u (x,t) ≤ pull v (x,t)) ↔
      ∀ᵐ x ∂spatialMeasure D, u (x,T t) ≤ v (x,T t) := by
  rw [← ae_affine_slice_iff z₀ hr D (fun x => u (x,T t) ≤ v (x,T t))]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ =>
    mul_le_mul_iff_right₀ (inv_pos.mpr hq))

/-- The spatial pullback has a bounded realization on the L² pivot of
`eq:weak-harnack`. -/
theorem exists_affine_valueMap (hr : 0 < r) (D : Set (Space n)) :
    ∃! B : ValueLp D →L[ℝ] ValueLp (X ⁻¹' D),
      ∀ w, (B w : Space n → ℝ) =ᵐ[spatialMeasure (X ⁻¹' D)] fun x => w (X x) := by
  obtain ⟨B,hB,_⟩ := exists_affine_value_pullback z₀.1 hr D
  refine ⟨B, hB, fun C hC => ContinuousLinearMap.ext fun w => ?_⟩
  exact Lp.ext ((hC w).trans (hB w).symm)

/-- The spatial pullback on the L² pivot of `eq:weak-harnack`. -/
def affineValueMap (hr : 0 < r) (D : Set (Space n)) :
    ValueLp D →L[ℝ] ValueLp (X ⁻¹' D) :=
  Classical.choose (exists_affine_valueMap z₀ hr D).exists

/-- The L² map used for traces in `eq:coefficient-scaling` has the literal representative. -/
theorem affineValueMap_ae (hr : 0 < r) (w : ValueLp D) :
    (affineValueMap z₀ hr D w : Space n → ℝ) =ᵐ[spatialMeasure (X ⁻¹' D)] fun x => w (X x) :=
  Classical.choose_spec (exists_affine_valueMap z₀ hr D).exists w

/-- The spatial L² transport of `eq:coefficient-scaling` is uniquely
determined by the literal pullback of representatives. -/
theorem affineValueMap_eq_of_ae (hr : 0 < r)
    (B : ValueLp D →L[ℝ] ValueLp (X ⁻¹' D))
    (hB : ∀ w, (B w : Space n → ℝ) =ᵐ[spatialMeasure (X ⁻¹' D)] fun x => w (X x)) :
    B = affineValueMap z₀ hr D := by
  ext1 w
  exact Lp.ext ((hB w).trans (affineValueMap_ae z₀ hr w).symm)

/-- Spatial trace order is preserved and reflected by the L² map in `eq:coefficient-scaling`. -/
theorem ae_le_affineValueMap_iff (hr : 0 < r) (hq : 0 < q) (w v : ValueLp D) :
    (q⁻¹ • affineValueMap z₀ hr D w : ValueLp (X ⁻¹' D)) ≤ᵐ[spatialMeasure (X ⁻¹' D)]
      (q⁻¹ • affineValueMap z₀ hr D v : ValueLp (X ⁻¹' D)) ↔
      (w : Space n → ℝ) ≤ᵐ[spatialMeasure D] (v : Space n → ℝ) := by
  change (∀ᵐ x ∂spatialMeasure (X ⁻¹' D),
    (q⁻¹ • affineValueMap z₀ hr D w : ValueLp (X ⁻¹' D)) x ≤
    (q⁻¹ • affineValueMap z₀ hr D v : ValueLp (X ⁻¹' D)) x) ↔ _
  rw [← show (∀ᵐ x ∂spatialMeasure (X ⁻¹' D), w (X x) ≤ v (X x)) ↔
    (w : Space n → ℝ) ≤ᵐ[spatialMeasure D] (v : Space n → ℝ) from
      ae_affine_slice_iff z₀ hr D (fun x => w x ≤ v x)]
  apply Filter.eventually_congr
  filter_upwards [Lp.coeFn_smul q⁻¹ (affineValueMap z₀ hr D w),
    Lp.coeFn_smul q⁻¹ (affineValueMap z₀ hr D v), affineValueMap_ae z₀ hr w,
    affineValueMap_ae z₀ hr v] with x hw hv hw' hv'
  rw [hw,hv]
  change q⁻¹ * affineValueMap z₀ hr D w x ≤ q⁻¹ * affineValueMap z₀ hr D v x ↔ _
  rw [hw',hv',mul_le_mul_iff_right₀ (inv_pos.mpr hq)]

/-- The closed-time chart in `eq:coefficient-scaling` retains both endpoints. -/
def affineClosedTime (hs : 0 < s) (t : ClosedTime a c) :
    ClosedTime (T a) (T c) :=
  ⟨T t.val, add_le_add_right (mul_le_mul_of_nonneg_left t.property.1 hs.le) z₀.2,
    add_le_add_right (mul_le_mul_of_nonneg_left t.property.2 hs.le) z₀.2⟩

/-- Closed-time slices retain their temporal order in `eq:weak-harnack`. -/
theorem affineClosedTime_le_iff (hs : 0 < s) (t₁ t₂ : ClosedTime a c) :
    (affineClosedTime z₀ hs t₁).val ≤ (affineClosedTime z₀ hs t₂).val ↔ t₁.val ≤ t₂.val := by
  change z₀.2 + s * t₁.val ≤ z₀.2 + s * t₂.val ↔ _
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hs]

/-- The continuous L² path in the affine chart of `eq:coefficient-scaling`. -/
def affinePath (hr : 0 < r) (hs : 0 < s) (q : ℝ) (P : HPath D (T a) (T c)) :
    HPath (X ⁻¹' D) a c :=
  ⟨fun t => q⁻¹ • affineValueMap z₀ hr D (P (affineClosedTime z₀ hs t)), by
    have hc : Continuous (affineClosedTime z₀ hs (a := a) (c := c)) :=
      (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
    exact ((affineValueMap z₀ hr D).continuous.comp (P.continuous.comp hc)).const_smul q⁻¹⟩

/-- The continuous L² path of `eq:coefficient-scaling` on a positive affine chart. -/
def positiveAffinePath (hr : 0 < r) (hs : 0 < s) (q : ℝ) (_hq : 0 < q)
    (P : HPath D (T a) (T c)) : HPath (X ⁻¹' D) a c :=
  affinePath z₀ hr hs q P

/-- The L² paths of `eq:coefficient-scaling` agree on positive charts. -/
theorem positiveAffinePath_eq_affinePath (hr : 0 < r) (hs : 0 < s) (q : ℝ) (hq : 0 < q)
    (P : HPath D (T a) (T c)) :
    positiveAffinePath z₀ hr hs q hq P = affinePath z₀ hr hs q P :=
  rfl

/-- The selected L² trace at any closed time of `eq:coefficient-scaling`
is identified on exactly the corresponding slice. -/
theorem isIdentifiedSlice_affine_iff (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    (P : HPath D (T a) (T c)) (t : ClosedTime a c) :
    IsIdentifiedSlice (pull u) (positiveAffinePath z₀ hr hs q hq P) t ↔
      IsIdentifiedSlice u P (affineClosedTime z₀ hs t) := by
  let w := P (affineClosedTime z₀ hs t)
  change (∀ᵐ x ∂spatialMeasure (X ⁻¹' D),
    q⁻¹ * u (X x,T t.val) = (q⁻¹ • affineValueMap z₀ hr D w : ValueLp (X ⁻¹' D)) x) ↔
      ∀ᵐ x ∂spatialMeasure D, u (x,T t.val) = w x
  rw [← ae_affine_slice_iff z₀ hr D (fun x => u (x,T t.val) = w x)]
  apply Filter.eventually_congr
  filter_upwards [Lp.coeFn_smul q⁻¹ (affineValueMap z₀ hr D w),
    affineValueMap_ae z₀ hr w] with x hx hw
  rw [hx]
  change q⁻¹ * u (X x,T t.val) = q⁻¹ * affineValueMap z₀ hr D w x ↔ _
  rw [hw, mul_right_inj' (inv_ne_zero hq.ne')]

/-- Every prescribed initial trace in `eq:coefficient-scaling` transforms
as (q^{-1}) times its spatial pullback. This includes the zero trace. -/
theorem hasInitialTrace_affine_iff (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    (P : HPath D (T a) (T c)) (hac : a ≤ c) (w : ValueLp D) :
    HasInitialTrace (positiveAffinePath z₀ hr hs q hq P) hac (q⁻¹ • affineValueMap z₀ hr D w) ↔
      HasInitialTrace P (add_le_add_right (mul_le_mul_of_nonneg_left hac hs.le) z₀.2) w := by
  let t₀ : ClosedTime (T a) (T c) :=
    ⟨T a,le_rfl,add_le_add_right (mul_le_mul_of_nonneg_left hac hs.le) z₀.2⟩
  change q⁻¹ • affineValueMap z₀ hr D (P t₀) =
      q⁻¹ • affineValueMap z₀ hr D w ↔ P t₀ = w
  constructor
  · intro h
    apply Lp.ext
    have h₁ := (ae_le_affineValueMap_iff z₀ hr hq (P t₀) w).mp
      (by rw [h])
    have h₂ := (ae_le_affineValueMap_iff z₀ hr hq w (P t₀)).mp
      (by rw [h])
    filter_upwards [h₁,h₂] with x h₁ h₂
    exact le_antisymm h₁ h₂
  · intro h
    rw [h]

/-- For `eq:weak-harnack`, a physical Dirichlet test is obtained by composing
the normalized test with the inverse spatial map. -/
private theorem exists_affine_push_dirichlet (hr : 0 < r)
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (ho' : IsOpen (X ⁻¹' D)) (hb' : Bornology.IsBounded (X ⁻¹' D)) :
    ∃ J : DirichletSpace hn p ho' hb' →L[ℝ] DirichletSpace hn p ho hb,
      ∀ w, ((J w).scalarLp =ᵐ[spatialMeasure D] fun x =>
        w.scalarLp ((affineSpaceHomeomorph z₀.1 hr).symm x)) ∧
      ((J w).gradientLp =ᵐ[spatialMeasure D] fun x =>
        r⁻¹ • w.gradientLp ((affineSpaceHomeomorph z₀.1 hr).symm x)) := by
  let Y := affineSpace (-(r⁻¹ • z₀.1)) r⁻¹
  have hY : Y = (affineSpaceHomeomorph z₀.1 hr).symm := Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq z₀.1 hr
  have he : Y ⁻¹' (X ⁻¹' D) = D := by
    rw [hY]
    ext x
    change (affineSpaceHomeomorph z₀.1 hr) ((affineSpaceHomeomorph z₀.1 hr).symm x) ∈ D ↔ x ∈ D
    rw [Homeomorph.apply_symm_apply]
  obtain ⟨J,hJ⟩ := exists_affine_dirichlet_pullback hn p (-(r⁻¹ • z₀.1))
    (inv_pos.mpr hr) (X ⁻¹' D) ho' hb' (he.symm ▸ hb)
  have h :
      ∃ (E' : Set (Space n)) (_ : E' = D) (hoE : IsOpen E') (hbE : Bornology.IsBounded E')
        (J' : DirichletSpace hn p ho' hb' →L[ℝ] DirichletSpace hn p hoE hbE),
        ∀ w, ((J' w).scalarLp =ᵐ[spatialMeasure E'] fun x => w.scalarLp (Y x)) ∧
          ((J' w).gradientLp =ᵐ[spatialMeasure E'] fun x => r⁻¹ • w.gradientLp (Y x)) :=
    ⟨_, he, _, _, J, hJ⟩
  obtain ⟨E',rfl,_,_,J',hJ'⟩ := h
  exact ⟨J', fun w => by simpa only [hY] using hJ' w⟩

/-- The spatial Jacobian for the pivot pairing of `eq:weak-harnack`. -/
private theorem inner_affineValueMap (hr : 0 < r)
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {ho' : IsOpen (X ⁻¹' D)} {hb' : Bornology.IsBounded (X ⁻¹' D)}
    (J : DirichletSpace hn p ho' hb' →L[ℝ] DirichletSpace hn p ho hb)
    (hJ : ∀ w, (J w).scalarLp =ᵐ[spatialMeasure D] fun x =>
        w.scalarLp ((affineSpaceHomeomorph z₀.1 hr).symm x))
    (w : DirichletSpace hn p ho' hb') (b : ValueLp D) :
    inner ℝ (affineValueMap z₀ hr D b) (toValueLp ((isEnergyExponent_iff n p).mp hp) w) =
      (r ^ n)⁻¹ * inner ℝ b (toValueLp ((isEnergyExponent_iff n p).mp hp) (J w)) := by
  let hcrit := (isEnergyExponent_iff n p).mp hp
  have htest := (ae_affine_slice_iff z₀ hr D
      (fun x => (J w).scalarLp x = w.scalarLp ((affineSpaceHomeomorph z₀.1 hr).symm x))).mpr (hJ w)
  rw [L2.inner_def, L2.inner_def, ← integral_affineSpace z₀.1 hr D]
  apply integral_congr_ae
  filter_upwards [affineValueMap_ae z₀ hr b, DirichletSpace.toValueLp_ae hcrit w, htest,
    (ae_affine_slice_iff z₀ hr D
      (fun x => toValueLp hcrit (J w) x = (J w).scalarLp x)).mpr
      (DirichletSpace.toValueLp_ae hcrit (J w))] with x hx hw ht hphys
  change inner ℝ (affineValueMap z₀ hr D b x) (toValueLp hcrit w x) =
    inner ℝ (b (X x)) (toValueLp hcrit (J w) (X x))
  rw [hx,hw,hphys,ht]
  change inner ℝ (b (X x)) (w.scalarLp x) = inner ℝ (b (X x)) (w.scalarLp ((affineSpaceHomeomorph z₀.1 hr).symm ((affineSpaceHomeomorph z₀.1 hr) x)))
  rw [Homeomorph.symm_apply_apply]

/-- Pullback of a smooth compact time test for `eq:weak-harnack` and its derivative. -/
private theorem affine_time_test (hs : 0 < s) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Ioo a c) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo (T a) (T c) ∧
      (∀ t, ψ (T t) = φ t) ∧ (∀ t, deriv ψ (T t) = s⁻¹ * deriv φ t) := by
  let et := affineTimeHomeomorph z₀.2 hs
  let ψ := fun t : ℝ => φ ((t - z₀.2) / s)
  have hψeq : ψ = φ ∘ et.symm := by
    funext t
    rw [Function.comp_apply, affineTimeHomeomorph_symm_apply]
  have hinv (t : ℝ) : (T t - z₀.2) / s = t := by
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne']
  refine ⟨ψ, hφ.comp (by fun_prop), hψeq ▸ hcφ.comp_homeomorph et.symm, ?_, ?_, ?_⟩
  · rw [hψeq,tsupport_comp_eq_preimage]
    intro t ht
    have h := hsφ ht
    change et.symm t ∈ Ioo a c at h
    rw [← affineTime_preimage_Ioo z₀.2 hs] at h
    change et (et.symm t) ∈ Ioo (T a) (T c) at h
    simpa only [Homeomorph.apply_symm_apply] using h
  · intro t
    exact congrArg φ (hinv t)
  · intro t
    have hder := ((hφ.differentiable (by simp)) ((T t-z₀.2)/s)).hasDerivAt.comp (T t)
      (((hasDerivAt_id (T t)).sub_const z₀.2).div_const s)
    change HasDerivAt ψ _ (T t) at hder
    rw [hder.deriv, hinv, one_div, mul_comm]

/-- Full distributional derivatives of `eq:weak-harnack` transport by
precomposing with the inverse-chart Dirichlet test and multiplying by (s/(qr^n)). -/
theorem exists_affine_timeDerivative (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {ho' : IsOpen (X ⁻¹' D)} {hb' : Bornology.IsBounded (X ⁻¹' D)}
    {P : HPath D (T a) (T c)} {d : Time (T a) (T c) → DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (timeMeasure (T a) (T c)))
    (hder : HasDistributionalTimeDerivative hn p ho hb ((isEnergyExponent_iff n p).mp hp) P d) :
    ∃ (d' : Time a c → DirichletDual hn p ho' hb')
      (J : DirichletSpace hn p ho' hb' →L[ℝ] DirichletSpace hn p ho hb),
      MemLp d' p.dual.q (timeMeasure a c) ∧
      HasDistributionalTimeDerivative hn p ho' hb' ((isEnergyExponent_iff n p).mp hp)
        (positiveAffinePath z₀ hr hs q hq P) d' ∧
      (∀ w, ((J w).scalarLp =ᵐ[spatialMeasure D] fun x =>
        w.scalarLp ((affineSpaceHomeomorph z₀.1 hr).symm x)) ∧
        ((J w).gradientLp =ᵐ[spatialMeasure D] fun x =>
          r⁻¹ • w.gradientLp ((affineSpaceHomeomorph z₀.1 hr).symm x))) ∧
      ∀ᵐ t ∂timeMeasure a c, ∀ w,
        d' t w = ((s / q) * (r ^ n)⁻¹) * d (energyTimeAffine z₀.2 s hs a c t) (J w) := by
  obtain ⟨J,hJ⟩ := exists_affine_push_dirichlet (p := p) (hn := hn) z₀ hr ho hb ho' hb'
  let adj : DirichletDual hn p ho hb →L[ℝ] DirichletDual hn p ho' hb' :=
    (ContinuousLinearMap.compL ℝ _ _ ℝ).flip J
  let k := (s / q) * (r ^ n)⁻¹
  let d' : Time a c → DirichletDual hn p ho' hb' := fun t => k • adj (d (energyTimeAffine z₀.2 s hs a c t))
  refine ⟨d', J,
    (adj.comp_memLp' (memLp_energyTimeAffine z₀.2 s hs a c p.dual.q d hd)).const_smul k,
    ?_, hJ, Eventually.of_forall fun _ _ => rfl⟩
  intro w φ hφ hcφ hsφ
  obtain ⟨ψ,hψ,hcψ,hsψ,hval,hderiv⟩ := affine_time_test z₀ hs hφ hcφ hsφ
  let hcrit := (isEnergyExponent_iff n p).mp hp
  let F : Time (T a) (T c) → ℝ := fun t => inner ℝ (P.interior t) (toValueLp hcrit (J w))
  have hl (t : Time a c) :
      inner ℝ ((positiveAffinePath z₀ hr hs q hq P).interior t) (toValueLp hcrit w) * deriv φ t.val =
      k * (F (energyTimeAffine z₀.2 s hs a c t) * deriv ψ (energyTimeAffine z₀.2 s hs a c t).val) := by
    change inner ℝ (q⁻¹ • affineValueMap z₀ hr D (P.interior (energyTimeAffine z₀.2 s hs a c t)))
      (toValueLp hcrit w) * deriv φ t.val = k * (F (energyTimeAffine z₀.2 s hs a c t) * deriv ψ (T t.val))
    rw [real_inner_smul_left, inner_affineValueMap (hp := hp) z₀ hr J (fun w => (hJ w).1), hderiv]
    change q⁻¹ * ((r ^ n)⁻¹ * F (energyTimeAffine z₀.2 s hs a c t)) * _ = _
    dsimp only [k]
    field_simp
  have hh (t : Time a c) : d' t w * φ t.val = k * (d (energyTimeAffine z₀.2 s hs a c t) (J w) * ψ (energyTimeAffine z₀.2 s hs a c t).val) := by
    change (k * d (energyTimeAffine z₀.2 s hs a c t) (J w)) * φ t.val = k * (d (energyTimeAffine z₀.2 s hs a c t) (J w) * ψ (T t.val))
    rw [hval,mul_assoc]
  simp_rw [hl,hh]
  rw [integral_const_mul,integral_const_mul,
    integral_energyTimeAffine z₀.2 s hs a c (fun t => F t * deriv ψ t.val),
    integral_energyTimeAffine z₀.2 s hs a c (fun t => d t (J w) * ψ t.val)]
  change k * (s⁻¹ * (∫ t, F t * deriv ψ t.val ∂timeMeasure (T a) (T c))) = _
  rw [show (∫ t, F t * deriv ψ t.val ∂timeMeasure (T a) (T c)) =
    -(∫ t, d t (J w) * ψ t.val ∂timeMeasure (T a) (T c)) from hder (J w) ψ hψ hcψ hsψ]
  ring

/-- Restricted open-time null sets transport in the chart of `eq:weak-harnack`. -/
private theorem ae_time_affine_iff (hs : 0 < s) (F : Time (T a) (T c) → Prop) :
    (∀ᵐ t ∂timeMeasure a c, F (energyTimeAffine z₀.2 s hs a c t)) ↔ ∀ᵐ t ∂timeMeasure (T a) (T c), F t := by
  have hm : Measure.map (energyTimeAffine z₀.2 s hs a c) (timeMeasure a c) =
      ENNReal.ofReal s⁻¹ • timeMeasure (T a) (T c) := by
    apply (MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := T a) (b := T c))).map_injective
    rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable]
    simp only [timeMeasure]
    rw [map_comap_subtype_coe measurableSet_Ioo, Measure.map_map measurable_subtype_coe (energyTimeAffine z₀.2 s hs a c).measurable]
    change Measure.map (affineTime z₀.2 s ∘ (Subtype.val : Time a c → ℝ)) _ = _
    rw [← Measure.map_map (measurable_affineTime z₀.2 s) measurable_subtype_coe,
      map_comap_subtype_coe measurableSet_Ioo]
    have h := map_affineTime_restrict z₀.2 hs (Ioo (T a) (T c))
    rwa [affineTime_preimage_Ioo z₀.2 hs] at h
  have h := (energyTimeAffine z₀.2 s hs a c).measurableEmbedding.ae_map_iff (μ := timeMeasure a c) (p := F)
  rw [hm, Measure.ae_ennreal_smul_measure_iff (by positivity)] at h
  exact h.symm

/-- Cylinder energy in `eq:coefficient-scaling` preserves the value and the
coherent gradient at the same transformed times. -/
theorem hasEnergyOn_affine (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    (h : HasEnergyOn p D (T a) (T c) u G) :
    HasEnergyOn p (X ⁻¹' D) a c (pull u) (pullGrad G) := by
  have h' := hasEnergyOn_scaled h z₀.1 z₀.2 hr hs hq
  have ht (t : ℝ) : (T t - z₀.2) / s = t := by
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne']
  simpa only [ht] using h'

/-- Cylinder energy is preserved and reflected in `eq:coefficient-scaling`. -/
theorem hasEnergyOn_affine_iff (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    HasEnergyOn p (X ⁻¹' D) a c (pull u) (pullGrad G) ↔ HasEnergyOn p D (T a) (T c) u G := by
  refine ⟨fun h => ?_, hasEnergyOn_affine z₀ hr hq hs⟩
  let z₁ : Space n × ℝ := (-(r⁻¹ • z₀.1), -z₀.2 / s)
  have he : affineSpace z₁.1 r⁻¹ ⁻¹' (X ⁻¹' D) = D := by
    change affineSpace (-(r⁻¹ • z₀.1)) r⁻¹ ⁻¹' (X ⁻¹' D) = D
    rw [Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq z₀.1 hr]
    ext x
    change (affineSpaceHomeomorph z₀.1 hr) ((affineSpaceHomeomorph z₀.1 hr).symm x) ∈ D ↔ x ∈ D
    rw [Homeomorph.apply_symm_apply]
  have ht (t : ℝ) : z₁.2 + s⁻¹ * (T t) = t := by
    change -z₀.2 / s + s⁻¹ * (z₀.2 + s * t) = t
    field_simp
    ring
  have h' := hasEnergyOn_affine (D := X ⁻¹' D) (a := T a) (c := T c) (q := q⁻¹)
    (u := pull u) (G := pullGrad G) (p := p) z₁ (inv_pos.mpr hr) (inv_pos.mpr hq) (inv_pos.mpr hs) (by rwa [ht,ht])
  obtain ⟨_,hu,hG⟩ := inverse_affine_data (U := ∅) (u := u) (G := G) z₀ hr hq hs
  change HasEnergyOn p (affineSpace z₁.1 r⁻¹ ⁻¹' (X ⁻¹' D)) (T a) (T c)
    (scaledValue z₁.1 z₁.2 r⁻¹ s⁻¹ q⁻¹ (pull u))
    (scaledGradient z₁.1 z₁.2 r⁻¹ s⁻¹ q⁻¹ (pullGrad G)) at h'
  rwa [he,hu,hG] at h'

/-- The spatial pullback on each Lp component of the Sobolev graph in
`eq:coefficient-scaling`. -/
private theorem exists_affine_lp_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℝ≥0∞} [Fact (1 ≤ l)] (hr : 0 < r) :
    ∃ B : Lp E l (spatialMeasure D) →L[ℝ] Lp E l (spatialMeasure (X ⁻¹' D)),
      ∀ w, (B w : Space n → E) =ᵐ[spatialMeasure (X ⁻¹' D)] fun x => w (X x) := by
  let k := ENNReal.ofReal ((r ^ n)⁻¹)
  have hk : k ≠ ∞ := ENNReal.ofReal_ne_top
  have hm : MeasurePreserving X (spatialMeasure (X ⁻¹' D)) (k • spatialMeasure D) :=
    ⟨(affineSpaceHomeomorph z₀.1 hr).continuous.measurable, map_affineSpace_restrict z₀.1 hr D⟩
  let J : Lp E l (spatialMeasure D) →L[ℝ] Lp E l (k • spatialMeasure D) :=
    Lp.LpToLpOfMeasureLeSMul hk le_rfl
  let B := (Lp.compMeasurePreservingₗᵢ ℝ X hm).toContinuousLinearMap.comp J
  refine ⟨B, fun w => (Lp.coeFn_compMeasurePreserving (J w) hm).trans ?_⟩
  exact hm.quasiMeasurePreserving.ae_eq (Lp.coeFn_LpToLpOfMeasureLeSMul hk le_rfl w)

/-- The value and physical gradient pull back together on the full Sobolev graph
of `eq:coefficient-scaling`. -/
private theorem exists_affine_sobolev_pullback (hr : 0 < r) {ho : IsOpen D}
    {ho' : IsOpen (X ⁻¹' D)} :
    ∃ B : Sobolev p ho →L[ℝ] Sobolev p ho',
      ∀ w, (((B w).val.fst : Space n → ℝ) =ᵐ[spatialMeasure (X ⁻¹' D)] fun x => w.val.fst (X x)) ∧
        (((B w).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure (X ⁻¹' D)]
          fun x => r • w.val.snd (X x)) := by
  obtain ⟨V, hV⟩ := exists_affine_lp_pullback (E := ℝ) (l := p.q) (D := D) z₀ hr
  obtain ⟨F, hF⟩ := exists_affine_lp_pullback (E := HilbertVec n) (l := p.q) (D := D) z₀ hr
  let B : FunctionSpaces.SobolevLpPair p D →L[ℝ] FunctionSpaces.SobolevLpPair p (X ⁻¹' D) :=
    (WithLp.prodContinuousLinearEquiv p.q ℝ _ _).symm.toContinuousLinearMap.comp
      ((V.prodMap (r • F)).comp (WithLp.prodContinuousLinearEquiv p.q ℝ _ _).toContinuousLinearMap)
  have hgrad (w : Sobolev p ho) : ((B w.val).snd : Space n → HilbertVec n) =ᵐ[spatialMeasure (X ⁻¹' D)]
      fun x => r • w.val.snd (X x) := by
    exact (Lp.coeFn_smul r (F w.val.snd)).trans ((hF w.val.snd).mono fun _ hx => congrArg (r • ·) hx)
  have hB (w : Sobolev p ho) : B w.val ∈ FunctionSpaces.Internal.sobolevGraph p ho' := by
    have hw := hasWeakGradientOn_scaled w.property z₀.1 hr (K := 1) zero_lt_one
    simp only [inv_one, one_mul, div_one] at hw
    apply FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) (hV w.val.fst).symm
    intro i
    filter_upwards [hgrad w] with x hx
    change (B w.val).snd x = r • w.val.snd (z₀.1 + r • x) at hx
    simpa only [PiLp.smul_apply, smul_eq_mul] using congrArg (fun y : HilbertVec n => y i) hx.symm
  exact ⟨(B.comp (FunctionSpaces.Internal.sobolevGraph p ho).subtypeL).codRestrict
    (FunctionSpaces.Internal.sobolevGraph p ho') hB, fun w => ⟨hV w.val.fst, hgrad w⟩⟩

/-- The window of `eq:weak-harnack` retains its transformed pivot, Sobolev
profile on the same gradient, and full Dirichlet-dual time derivative. -/
theorem IsStrictFullEnergyOn.affine (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {ho' : IsOpen (X ⁻¹' D)} {hb' : Bornology.IsBounded (X ⁻¹' D)}
    {P : HPath D (T a) (T c)} {w : Time (T a) (T c) → Sobolev p ho}
    {d : Time (T a) (T c) → DirichletDual hn p ho hb}
    (h : IsStrictFullEnergyOn hn p ho hb hp u G P w d) :
    ∃ (w' : Time a c → Sobolev p ho') (d' : Time a c → DirichletDual hn p ho' hb'),
      IsStrictFullEnergyOn hn p ho' hb' hp (pull u) (pullGrad G)
        (positiveAffinePath z₀ hr hs q hq P) w' d' := by
  have hd : MemLp d p.dual.q (timeMeasure (T a) (T c)) := by
    rw [Exponent.dual_q]
    exact h.full.2.1
  obtain ⟨d', _, hd', hder', _, _⟩ :=
    exists_affine_timeDerivative (hp := hp) (ho' := ho') (hb' := hb') z₀ hr hq hs hd h.full.2.2.2
  have hsl := (ae_time_affine_iff (a := a) (c := c) z₀ hs
    (fun t => IsIdentifiedSlice u P (Time.toClosed t))).mpr (h.slices.mono fun _ ht => ht.1)
  have hP : ∀ᵐ t ∂timeMeasure a c, IsIdentifiedSlice (pull u) (positiveAffinePath z₀ hr hs q hq P) (Time.toClosed t) := by
    filter_upwards [hsl] with t ht
    exact (isIdentifiedSlice_affine_iff z₀ hr hq hs P (Time.toClosed t)).mpr ht
  obtain ⟨B, hB⟩ := exists_affine_sobolev_pullback (p := p) (ho := ho) (ho' := ho') z₀ hr
  let w' := fun t => q⁻¹ • B (w (energyTimeAffine z₀.2 s hs a c t))
  have hw' : MemLp w' p.q (timeMeasure a c) :=
    (B.comp_memLp' (memLp_energyTimeAffine z₀.2 s hs a c p.q w h.full.1)).const_smul q⁻¹
  have hac : a < c :=
    (mul_lt_mul_iff_right₀ hs).mp (lt_of_add_lt_add_left h.time_nonempty)
  have hshare := (ae_time_affine_iff z₀ hs (fun t =>
    ((w t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))).mpr h.full.2.2.1
  have hg := (ae_time_affine_iff z₀ hs (fun t =>
    (fun x => G (x, t.val)) =ᵐ[spatialMeasure D]
      ((w t).val.snd : Space n → HilbertVec n))).mpr (h.slices.mono fun _ ht => ht.2)
  rw [Exponent.dual_q] at hd'
  refine ⟨w', d', ⟨⟨⟨hw', hd', ?_, hder'⟩, ?_⟩, hac⟩⟩
  · filter_upwards [hshare] with t ht
    let τ := energyTimeAffine z₀.2 s hs a c t
    have hval := (ae_affine_slice_iff z₀ hr D (fun x => (w τ).val.fst x = P.interior τ x)).mpr ht
    change (↑↑(q⁻¹ • (B (w τ)).val.fst) : Space n → ℝ) =ᵐ[spatialMeasure (X ⁻¹' D)]
      (↑↑(q⁻¹ • affineValueMap z₀ hr D (P.interior τ)) : Space n → ℝ)
    filter_upwards [(hB (w τ)).1, hval, affineValueMap_ae z₀ hr (P.interior τ),
      Lp.coeFn_smul q⁻¹ (B (w τ)).val.fst,
      Lp.coeFn_smul q⁻¹ (affineValueMap z₀ hr D (P.interior τ))] with x hBx hv hPx hwx hqx
    rw [hwx, hqx, Pi.smul_apply, Pi.smul_apply, hBx, hPx, hv]
  · filter_upwards [hP, hg] with t ht hGt
    refine ⟨ht, ?_⟩
    let τ := energyTimeAffine z₀.2 s hs a c t
    have hgrad := (ae_affine_slice_iff z₀ hr D (fun x => G (x, τ.val) = (w τ).val.snd x)).mpr hGt
    change (fun x => (r / q) • G (X x, τ.val)) =ᵐ[spatialMeasure (X ⁻¹' D)]
      (↑↑(q⁻¹ • (B (w τ)).val.snd) : Space n → HilbertVec n)
    filter_upwards [(hB (w τ)).2, hgrad, Lp.coeFn_smul q⁻¹ (B (w τ)).val.snd] with x hBx hx hwx
    rw [hwx, Pi.smul_apply, hBx, hx, smul_smul, div_eq_mul_inv, mul_comm r]

/-- Full local energy of `eq:weak-harnack` transports on all precompact
windows of an affine chart. -/
theorem HasLocalFullEnergy.affine (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    (h : HasLocalFullEnergy hn p hp U u G) :
    HasLocalFullEnergy hn p hp (Φ ⁻¹' U) (pull u) (pullGrad G) := by
  intro D ho hb hc a c hac hsub
  let E := X '' D
  have he : X ⁻¹' E = D := (affineSpaceHomeomorph z₀.1 hr).injective.preimage_image D
  have hoE : IsOpen E := (affineSpaceHomeomorph z₀.1 hr).isOpenMap _ ho
  have hcE : IsCompact (closure E) := by
    change IsCompact (closure ((affineSpaceHomeomorph z₀.1 hr) '' D))
    rw [← Homeomorph.image_closure]
    exact hc.image (affineSpaceHomeomorph z₀.1 hr).continuous
  have hbE : Bornology.IsBounded E := hcE.isBounded.subset subset_closure
  have htime : T a < T c := add_lt_add_right (mul_lt_mul_of_pos_left hac hs) z₀.2
  have hsubE : closure E ×ˢ Icc (T a) (T c) ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change x ∈ closure ((affineSpaceHomeomorph z₀.1 hr) '' D) at hx
    rw [← Homeomorph.image_closure] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    let τ := (t - z₀.2) / s
    have hτ : τ ∈ Icc a c := ⟨(le_div_iff₀ hs).mpr (by
      have hh := ht.1
      change z₀.2 + s * a ≤ t at hh
      linarith only [hh]), (div_le_iff₀ hs).mpr (by
      have hh := ht.2
      change t ≤ z₀.2 + s * c at hh
      linarith only [hh])⟩
    have hm := hsub (show (y,τ) ∈ closure D ×ˢ Icc a c from ⟨hy,hτ⟩)
    have hT : T τ = t := by
      change z₀.2 + s * ((t-z₀.2)/s) = t
      rw [mul_div_cancel₀ _ hs.ne', add_sub_cancel]
    change ((affineSpaceHomeomorph z₀.1 hr) y, T τ) ∈ U at hm
    rwa [hT] at hm
  obtain ⟨P,w,d,hw⟩ := h E hoE hbE hcE (T a) (T c) htime hsubE
  have ho' : IsOpen (X ⁻¹' E) := he.symm ▸ ho
  have hb' : Bornology.IsBounded (X ⁻¹' E) := he.symm ▸ hb
  obtain ⟨w',d',hw'⟩ :=
    ((isStrictFullEnergyOn_iff_of_lt htime).mpr hw).affine z₀ hr hq hs (ho' := ho') (hb' := hb')
  have hfinal :
      ∃ (S : Set (Space n)) (_ : S = D) (oS : IsOpen S) (bS : Bornology.IsBounded S)
        (Q : HPath S a c) (z : Time a c → Sobolev p oS)
        (e' : Time a c → DirichletDual hn p oS bS),
        IsFullEnergyOn hn p oS bS hp (pull u) (pullGrad G) Q z e' :=
    ⟨_,he,_,_,_,w',d',hw'.toIsFullEnergyOn⟩
  obtain ⟨S,rfl,_,_,Q,z,e',hQ⟩ := hfinal
  exact ⟨Q,z,e',hQ⟩

/-- Full local paths in `eq:weak-harnack` are equivalent on both sides
of the positive affine chart. -/
theorem hasLocalFullEnergy_affine_iff (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    HasLocalFullEnergy hn p hp (Φ ⁻¹' U) (pull u) (pullGrad G) ↔
      HasLocalFullEnergy hn p hp U u G := by
  refine ⟨fun h => ?_, fun h => h.affine z₀ hr hq hs⟩
  have h' := h.affine (-(r⁻¹ • z₀.1), -z₀.2 / s)
    (inv_pos.mpr hr) (inv_pos.mpr hq) (inv_pos.mpr hs)
  obtain ⟨hset,hu,hG⟩ := inverse_affine_data (U := U) (u := u) (G := G) z₀ hr hq hs
  rwa [hset,hu,hG] at h'

/-- The path weak supersolution of `eq:weak-harnack` transports with
both its weak tests and its full local witnesses. -/
theorem isPathWeakSupersolution_affine_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsPathWeakSupersolution hn p hp (positiveTimedAffineOperator p A z₀ r q s hr hq hs) (Φ ⁻¹' U)
      (pull u) (pullGrad G) (positiveAffineSource z₀ r q s f hr hq hs) ↔
      IsPathWeakSupersolution hn p hp A U u G f := by
  have hw := isWeakSupersolutionWith_affine_iff
    (p := p) (A := A) (ν := ν) (Λ := Λ) (U := U) (u := u) (G := G) (f := f) z₀ hr hq hs
  constructor
  · intro h
    have h₁ := hw.mp h.1
    exact ⟨h₁, (hasLocalFullEnergy_affine_iff z₀ hr hq hs).mp h.2⟩
  · intro h
    exact ⟨hw.mpr h.1, h.2.affine z₀ hr hq hs⟩

/-- The path weak subsolution of `eq:weak-harnack` transports with
both its weak tests and its full local witnesses. -/
theorem isPathWeakSubsolution_affine_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsPathWeakSubsolution hn p hp (positiveTimedAffineOperator p A z₀ r q s hr hq hs) (Φ ⁻¹' U)
      (pull u) (pullGrad G) (positiveAffineSource z₀ r q s f hr hq hs) ↔
      IsPathWeakSubsolution hn p hp A U u G f := by
  have hw := isWeakSubsolutionWith_affine_iff
    (p := p) (A := A) (ν := ν) (Λ := Λ) (U := U) (u := u) (G := G) (f := f) z₀ hr hq hs
  constructor
  · intro h
    have h₁ := hw.mp h.1
    exact ⟨h₁, (hasLocalFullEnergy_affine_iff z₀ hr hq hs).mp h.2⟩
  · intro h
    exact ⟨hw.mpr h.1, h.2.affine z₀ hr hq hs⟩

/-- The path weak solution of `eq:weak-harnack` transports with
both its weak tests and its full local witnesses. -/
theorem isPathWeakSolution_affine_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsPathWeakSolution hn p hp (positiveTimedAffineOperator p A z₀ r q s hr hq hs) (Φ ⁻¹' U)
      (pull u) (pullGrad G) (positiveAffineSource z₀ r q s f hr hq hs) ↔
      IsPathWeakSolution hn p hp A U u G f := by
  have hw := isWeakSolutionWith_affine_iff
    (p := p) (A := A) (ν := ν) (Λ := Λ) (U := U) (u := u) (G := G) (f := f) z₀ hr hq hs
  constructor
  · intro h
    have h₁ := hw.mp h.1
    exact ⟨h₁, (hasLocalFullEnergy_affine_iff z₀ hr hq hs).mp h.2⟩
  · intro h
    exact ⟨hw.mpr h.1, h.2.affine z₀ hr hq hs⟩

/-- The intrinsic specialization of the path weak supersolution
of `eq:weak-harnack`. -/
theorem isPathWeakSupersolution_rescaled_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) :
    let τ := q ^ (2 - p.val) * r ^ p.val
    IsPathWeakSupersolution hn p hp (rescaledOperator p A z₀ r q hr hq)
      (affineSpaceTime z₀.1 z₀.2 r τ ⁻¹' U) (scaledValue z₀.1 z₀.2 r τ q u)
      (scaledGradient z₀.1 z₀.2 r τ q G) (positiveAffineSource z₀ r q τ f hr hq
        (mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _))) ↔
      IsPathWeakSupersolution hn p hp A U u G f := by
  dsimp only
  rw [← timedAffineOperator_intrinsic (p := p) (A := A) z₀ hr hq]
  exact isPathWeakSupersolution_affine_iff (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ hr hq
    (s := q ^ (2 - p.val) * r ^ p.val) (by positivity)

/-- The intrinsic specialization of the path weak subsolution
of `eq:weak-harnack`. -/
theorem isPathWeakSubsolution_rescaled_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) :
    let τ := q ^ (2 - p.val) * r ^ p.val
    IsPathWeakSubsolution hn p hp (rescaledOperator p A z₀ r q hr hq)
      (affineSpaceTime z₀.1 z₀.2 r τ ⁻¹' U) (scaledValue z₀.1 z₀.2 r τ q u)
      (scaledGradient z₀.1 z₀.2 r τ q G) (positiveAffineSource z₀ r q τ f hr hq
        (mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _))) ↔
      IsPathWeakSubsolution hn p hp A U u G f := by
  dsimp only
  rw [← timedAffineOperator_intrinsic (p := p) (A := A) z₀ hr hq]
  exact isPathWeakSubsolution_affine_iff (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ hr hq
    (s := q ^ (2 - p.val) * r ^ p.val) (by positivity)

/-- The intrinsic specialization of the path weak solution
of `eq:weak-harnack`. -/
theorem isPathWeakSolution_rescaled_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) :
    let τ := q ^ (2 - p.val) * r ^ p.val
    IsPathWeakSolution hn p hp (rescaledOperator p A z₀ r q hr hq)
      (affineSpaceTime z₀.1 z₀.2 r τ ⁻¹' U) (scaledValue z₀.1 z₀.2 r τ q u)
      (scaledGradient z₀.1 z₀.2 r τ q G) (positiveAffineSource z₀ r q τ f hr hq
        (mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _))) ↔
      IsPathWeakSolution hn p hp A U u G f := by
  dsimp only
  rw [← timedAffineOperator_intrinsic (p := p) (A := A) z₀ hr hq]
  exact isPathWeakSolution_affine_iff (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ hr hq
    (s := q ^ (2 - p.val) * r ^ p.val) (by positivity)

/-- The inverse spatial chart in `eq:coefficient-scaling` preserves boundedness. -/
private theorem isBounded_affineSpace_preimage (hr : 0 < r) (hb : Bornology.IsBounded D) :
    Bornology.IsBounded (X ⁻¹' D) := by
  let chart := affineSpaceHomeomorph z₀.1 hr
  have he : X ⁻¹' D = affineSpace (-(r⁻¹ • z₀.1)) r⁻¹ '' D := by
    rw [Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq z₀.1 hr]
    exact (chart.symm.image_eq_preimage_symm D).symm
  exact he.symm ▸ Regularity.Internal.LocalEnergy.Scaling.bounded_affine_image
    (-(r⁻¹ • z₀.1)) r⁻¹ hb

/-- A zero-lateral Bochner profile for `def:reduction` on any time interval
or ray pulls back with both of its spatial representatives. -/
theorem exists_zeroTraceProfile_affine (hn : 2 ≤ n) (hr : 0 < r) (_hq : 0 < q) (hs : 0 < s)
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (ho' : IsOpen (X ⁻¹' D)) (I : Set ℝ)
    {w : ℝ → SobolevZero p ho} (hw : MemLp w p.q (volume.restrict I)) :
    ∃ w' : ℝ → SobolevZero p ho',
      MemLp w' p.q (volume.restrict (affineTime z₀.2 s ⁻¹' I)) ∧
      ∀ t,
        ((w' t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure (X ⁻¹' D)]
          (fun x => q⁻¹ * (w (T t)).val.fst (X x)) ∧
        ((w' t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure (X ⁻¹' D)]
          (fun x => (r / q) • (w (T t)).val.snd (X x)) := by
  have hb' := isBounded_affineSpace_preimage z₀ hr hb
  obtain ⟨J,hJ⟩ := exists_affine_dirichlet_pullback hn p z₀.1 hr D ho hb hb'
  let j := DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := ho) (hb := hb)
  let j' := DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := ho') (hb := hb')
  let B : SobolevZero p ho →L[ℝ] SobolevZero p ho' :=
    j'.toContinuousLinearMap.comp (J.comp j.symm.toContinuousLinearMap)
  have hmap := (affineTimeEquiv z₀.2 hs).memLp_map_measure_iff
    (μ := volume.restrict (affineTime z₀.2 s ⁻¹' I)) (g := w) (p := p.q)
  rw [coe_affineTimeEquiv, map_affineTime_restrict z₀.2 hs] at hmap
  refine ⟨fun t => q⁻¹ • B (w (T t)),
    (B.comp_memLp' (hmap.mp (hw.smul_measure ENNReal.ofReal_ne_top))).const_smul q⁻¹, ?_⟩
  intro t
  have hh := hJ (j.symm (w (T t)))
  constructor
  · have hs' := Lp.coeFn_smul q⁻¹ (B (w (T t))).val.fst
    change (↑↑(q⁻¹ • (B (w (T t))).val.fst) : Space n → ℝ) =ᵐ[_] _
    filter_upwards [hh.1, hs'] with x hx hxs
    exact hxs.trans (congrArg (q⁻¹ * ·) hx)
  · have hs' := Lp.coeFn_smul q⁻¹ (B (w (T t))).val.snd
    change (↑↑(q⁻¹ • (B (w (T t))).val.snd) : Space n → HilbertVec n) =ᵐ[_] _
    filter_upwards [hh.2, hs'] with x hx hxs
    refine hxs.trans ?_
    change q⁻¹ • (J (j.symm (w (T t)))).gradientLp x = _
    rw [hx,smul_smul,div_eq_mul_inv,mul_comm q⁻¹ r]
    rfl

/-- The averaged initial squared discrepancy in `def:reduction`, using
the same forward interval and nonnegative integral as the reference carrier. -/
def initialSquareAverage (D : Set (Space n)) (b : ℝ) (u : Space n × ℝ → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal δ)⁻¹ * ∫⁻ t in Ioo b (b + δ),
    ∫⁻ x in D, ENNReal.ofReal ((u (x,t)) ^ 2)

/-- The averaged initial squared discrepancy of `def:reduction` at positive widths. -/
def positiveInitialSquareAverage (D : Set (Space n)) (b : ℝ) (u : Space n × ℝ → ℝ)
    (δ : ℝ) (_hδ : 0 < δ) : ℝ≥0∞ :=
  initialSquareAverage D b u δ

/-- The average formulas of `def:reduction` agree at every positive width. -/
theorem positiveInitialSquareAverage_eq_initialSquareAverage (D : Set (Space n)) (b : ℝ)
    (u : Space n × ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    positiveInitialSquareAverage D b u δ hδ = initialSquareAverage D b u δ :=
  rfl

/-- The averaged initial trace in `def:reduction` has the exact Jacobian
and time-width change of `eq:coefficient-scaling`. -/
theorem initialSquareAverage_affine (hr : 0 < r) (_hq : 0 < q) (hs : 0 < s)
    (δ : ℝ) (hδ : 0 < δ) :
    positiveInitialSquareAverage (X ⁻¹' D) a (pull u) δ hδ =
      (ENNReal.ofReal ((q⁻¹) ^ 2) * ENNReal.ofReal ((r ^ n)⁻¹)) *
        positiveInitialSquareAverage D (T a) u (s * δ) (mul_pos hs hδ) := by
  let k := ENNReal.ofReal ((q⁻¹) ^ 2) * ENNReal.ofReal ((r ^ n)⁻¹)
  let F : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in D, ENNReal.ofReal ((u (x,t)) ^ 2)
  have hk : k ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hx (t : ℝ) :
      (∫⁻ x in X ⁻¹' D, ENNReal.ofReal ((pull u (x,t)) ^ 2)) = k * F (T t) := by
    have hu (x : Space n) : ENNReal.ofReal ((pull u (x,t)) ^ 2) =
        ENNReal.ofReal ((q⁻¹)^2) * ENNReal.ofReal ((u (X x,T t))^2) := by
      change ENNReal.ofReal ((q⁻¹ * u (X x,T t)) ^ 2) = _
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hu]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hi := lintegral_map_equiv (μ := spatialMeasure (X ⁻¹' D))
      (fun x => ENNReal.ofReal ((u (x,T t))^2)) (affineSpaceEquiv z₀.1 hr)
    simp only [coe_affineSpaceEquiv] at hi
    rw [map_affineSpace_restrict z₀.1 hr D, lintegral_smul_measure] at hi
    rw [← hi, smul_eq_mul, ← mul_assoc]
  have hI : affineTime z₀.2 s ⁻¹' Ioo (T a) (T a + s * δ) = Ioo a (a + δ) := by
    have he : T a + s * δ = T (a + δ) := by ring
    rw [he, affineTime_preimage_Ioo z₀.2 hs]
  have hi := lintegral_map_equiv
    (μ := volume.restrict (affineTime z₀.2 s ⁻¹' Ioo (T a) (T a + s * δ)))
    F (affineTimeEquiv z₀.2 hs)
  simp only [coe_affineTimeEquiv] at hi
  rw [map_affineTime_restrict z₀.2 hs, lintegral_smul_measure, hI] at hi
  simp_rw [positiveInitialSquareAverage, initialSquareAverage, hx]
  rw [lintegral_const_mul' _ _ hk]
  change (ENNReal.ofReal δ)⁻¹ * (k * ∫⁻ t in Ioo a (a+δ), F (affineTime z₀.2 s t)) =
    k * ((ENNReal.ofReal (s * δ))⁻¹ * ∫⁻ t in Ioo (T a) (T a+s*δ), F t)
  rw [← hi, ENNReal.ofReal_mul hs.le,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_inv_of_pos hs, smul_eq_mul]
  ac_rfl

/-- A positive dilation of right-hand increments is continuous within the
right-hand filter used by `def:reduction`. -/
private theorem tendsto_mul_nhdsGT_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun x : ℝ => k * x) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : Continuous (fun x : ℝ => k * x) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · have he : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    exact he.mono fun _ hx => mul_pos hk hx

/-- Vanishing of the averaged bottom trace of `def:reduction` is equivalent
under the positive affine chart. -/
theorem tendsto_initialSquareAverage_affine_iff (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    Tendsto (fun δ : {δ : ℝ // 0 < δ} => positiveInitialSquareAverage (X ⁻¹' D) a (pull u) δ δ.2)
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ↔
      Tendsto (fun δ : {δ : ℝ // 0 < δ} => positiveInitialSquareAverage D (T a) u δ δ.2)
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  let k := ENNReal.ofReal ((q⁻¹) ^ 2) * ENNReal.ofReal ((r ^ n)⁻¹)
  have hk : k ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hk0 : k ≠ 0 := by dsimp [k]; positivity
  let l := Filter.comap (Subtype.val : {δ : ℝ // 0 < δ} → ℝ) (𝓝[>] (0 : ℝ))
  have hdilate (m : ℝ) (hm : 0 < m) :
      Tendsto (fun δ : {δ : ℝ // 0 < δ} => (⟨m * δ.val, mul_pos hm δ.2⟩ : {δ : ℝ // 0 < δ})) l l :=
    tendsto_comap_iff.mpr ((tendsto_mul_nhdsGT_zero hm).comp tendsto_comap)
  constructor
  · intro h
    have ht := ENNReal.Tendsto.const_mul (a := k⁻¹)
      (h.comp (hdilate s⁻¹ (inv_pos.mpr hs))) (Or.inr (ENNReal.inv_ne_top.mpr hk0))
    rw [mul_zero] at ht
    apply ht.congr
    intro δ
    change k⁻¹ * positiveInitialSquareAverage (X ⁻¹' D) a (pull u) (s⁻¹ * δ.val)
      (mul_pos (inv_pos.mpr hs) δ.2) = _
    rw [initialSquareAverage_affine z₀ hr hq hs,
      ← mul_assoc, ENNReal.inv_mul_cancel hk0 hk, one_mul]
    simp only [positiveInitialSquareAverage, initialSquareAverage, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  · intro h
    have ht := ENNReal.Tendsto.const_mul (a := k) (h.comp (hdilate s hs)) (Or.inr hk)
    rw [mul_zero] at ht
    exact ht.congr fun δ => (initialSquareAverage_affine z₀ hr hq hs δ δ.2).symm

/-- A single zero-lateral profile for the raw value of `def:reduction`
is preserved on the full continuation ray by `eq:coefficient-scaling`. -/
theorem exists_zeroTraceProfile_affine_ray (hn : 2 ≤ n) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (ho' : IsOpen (X ⁻¹' D))
    (h : ∃ w : ℝ → SobolevZero p ho, MemLp w p.q (volume.restrict (Ioi (T a))) ∧
      ∀ᵐ t ∂volume.restrict (Ioi (T a)),
        ((w t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t)) :
    ∃ w' : ℝ → SobolevZero p ho', MemLp w' p.q (volume.restrict (Ioi a)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi a),
        ((w' t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure (X ⁻¹' D)] fun x => pull u (x,t) := by
  obtain ⟨w,hw,hu⟩ := h
  obtain ⟨w',hw',hrep⟩ := exists_zeroTraceProfile_affine (q := q) z₀ hn hr hq hs
    ho hb ho' (Ioi (T a)) hw
  have he : affineTime z₀.2 s ⁻¹' Ioi (T a) = Ioi a := by
    ext t
    change z₀.2 + s * a < z₀.2 + s * t ↔ a < t
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hs]
  have htu := (ae_affineTime_iff z₀.2 hs (Ioi (T a))
    (fun t => ((w t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t))).mpr hu
  rw [he] at hw' htu
  refine ⟨w',hw',?_⟩
  filter_upwards [htu] with t ht
  have hx := (ae_affine_slice_iff z₀ hr D (fun x => (w (T t)).val.fst x = u (x,T t))).mpr ht
  exact (hrep t).1.trans (hx.mono fun _ hh => congrArg (q⁻¹ * ·) hh)

/-- The full-ray zero-lateral profile of `def:reduction` is equivalent
under the positive affine map, with one Bochner profile on each whole ray. -/
theorem exists_zeroTraceProfile_affine_ray_iff (hn : 2 ≤ n) (hr : 0 < r)
    (hq : 0 < q) (hs : 0 < s) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (ho' : IsOpen (X ⁻¹' D)) :
    (∃ w' : ℝ → SobolevZero p ho', MemLp w' p.q (volume.restrict (Ioi a)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi a),
        ((w' t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure (X ⁻¹' D)] fun x => pull u (x,t)) ↔
    (∃ w : ℝ → SobolevZero p ho, MemLp w p.q (volume.restrict (Ioi (T a))) ∧
      ∀ᵐ t ∂volume.restrict (Ioi (T a)),
        ((w t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x,t)) := by
  refine ⟨fun h => ?_, exists_zeroTraceProfile_affine_ray z₀ hn hr hq hs ho hb ho'⟩
  let z₁ : Space n × ℝ := (-(r⁻¹ • z₀.1), -z₀.2 / s)
  let E := affineSpace z₁.1 r⁻¹ ⁻¹' (X ⁻¹' D)
  have he : E = D := by
    change affineSpace (-(r⁻¹ • z₀.1)) r⁻¹ ⁻¹' (X ⁻¹' D) = D
    rw [Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq z₀.1 hr]
    ext x
    change (affineSpaceHomeomorph z₀.1 hr) ((affineSpaceHomeomorph z₀.1 hr).symm x) ∈ D ↔ x ∈ D
    rw [Homeomorph.apply_symm_apply]
  have ht : z₁.2 + s⁻¹ * (T a) = a := by
    change -z₀.2 / s + s⁻¹ * (z₀.2 + s * a) = a
    field_simp
    ring
  have hoE : IsOpen E := by rwa [he]
  have hb' := isBounded_affineSpace_preimage z₀ hr hb
  have hw := exists_zeroTraceProfile_affine_ray (D := X ⁻¹' D) (q := q⁻¹) (a := T a) (u := pull u)
    z₁ hn (inv_pos.mpr hr) (inv_pos.mpr hq) (inv_pos.mpr hs) ho' hb' hoE (by rwa [ht])
  have hu : scaledValue z₁.1 z₁.2 r⁻¹ s⁻¹ q⁻¹ (pull u) = u :=
    (inverse_affine_data (U := ∅) (u := u) (G := 0) z₀ hr hq hs).2.1
  rw [hu] at hw
  obtain ⟨w,hw,hrep⟩ := hw
  have hex :
      ∃ (E' : Set (Space n)) (_ : E' = D) (hoE : IsOpen E') (w' : ℝ → SobolevZero p hoE),
        MemLp w' p.q (volume.restrict (Ioi (T a))) ∧
        ∀ᵐ t ∂volume.restrict (Ioi (T a)),
          ((w' t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure E'] fun x => u (x,t) :=
    ⟨E,he,_,w,hw,hrep⟩
  obtain ⟨E',rfl,_,w',hw',hrep'⟩ := hex
  exact ⟨w',hw',hrep'⟩

/-- The chart of `eq:coefficient-scaling` transports the homogeneous equation of
`def:reduction` on the post-terminal open ray. A source at the terminal slice lies
outside the test domain. For homogeneity through the terminal time use
`isWeakSolutionWith_affine_iff` on the full reference ray minus the obstruction, with zero source. -/
theorem isWeakSolutionWith_affine_continuation_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) :
    IsWeakSolutionWith p (positiveTimedAffineOperator p A z₀ r q s hr hq hs)
      ((X ⁻¹' D) ×ˢ Ioi a) (pull u) (pullGrad G) ↔
      IsWeakSolutionWith p A (D ×ˢ Ioi (T a)) u G := by
  have he : Φ ⁻¹' (D ×ˢ Ioi (T a)) = (X ⁻¹' D) ×ˢ Ioi a := by
    ext z
    change (X z.1 ∈ D ∧ z₀.2 + s * a < z₀.2 + s * z.2) ↔ (X z.1 ∈ D ∧ a < z.2)
    rw [add_lt_add_iff_left,mul_lt_mul_iff_right₀ hs]
  have h := isWeakSolutionWith_affine_iff (ν := ν) (Λ := Λ) (A := A) (p := p)
    (U := D ×ˢ Ioi (T a)) (u := u) (G := G) (f := 0) z₀ hr hq hs
  simpa only [he, show positiveAffineSource z₀ r q s 0 hr hq hs = 0 by ext x; simp [positiveAffineSource, affineSource]] using h

/-- Intrinsic transport of the homogeneous equation of `def:reduction` on the
post-terminal open ray using the field of `eq:coefficient-scaling`. A source at the
terminal slice lies outside the test domain. For homogeneity through the terminal time use
`isWeakSolutionWith_rescaled_iff` on `(D ×ˢ Ioi b) \ K` with zero source, where `b` is
the reference initial time and `K` is the compact obstruction. -/
theorem isWeakSolutionWith_rescaled_continuation_iff {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hr : 0 < r) (hq : 0 < q) :
    let τ := q ^ (2 - p.val) * r ^ p.val
    IsWeakSolutionWith p (rescaledOperator p A z₀ r q hr hq) ((X ⁻¹' D) ×ˢ Ioi a)
      (scaledValue z₀.1 z₀.2 r τ q u) (scaledGradient z₀.1 z₀.2 r τ q G) ↔
      IsWeakSolutionWith p A (D ×ˢ Ioi (z₀.2 + τ * a)) u G := by
  dsimp only
  rw [← timedAffineOperator_intrinsic (p := p) (A := A) z₀ hr hq]
  exact isWeakSolutionWith_affine_continuation_iff (p := p) (A := A)
    (ν := ν) (Λ := Λ) z₀ hr hq (s := q ^ (2 - p.val) * r ^ p.val) (by positivity)

/-- At every closed time in `eq:weak-harnack`, order of the transported paths
is equivalent to order at the corresponding original time. -/
theorem ae_le_affinePath_iff (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    (P Q : HPath D (T a) (T c)) (t : ClosedTime a c) :
    (positiveAffinePath z₀ hr hs q hq P t : Space n → ℝ) ≤ᵐ[spatialMeasure (X ⁻¹' D)]
      (positiveAffinePath z₀ hr hs q hq Q t : Space n → ℝ) ↔
    (P (affineClosedTime z₀ hs t) : Space n → ℝ) ≤ᵐ[spatialMeasure D]
      (Q (affineClosedTime z₀ hs t) : Space n → ℝ) :=
  ae_le_affineValueMap_iff z₀ hr hq _ _

end Paths

end PParabolic.Coefficient
