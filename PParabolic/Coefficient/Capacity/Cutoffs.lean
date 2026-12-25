/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Cutoff.Spatial
public import PParabolic.Capacity.Coefficient.Measure
public import PParabolic.Equation.Coefficient.AffineTransport
public import PParabolic.Coefficient.Foundations.AffineReference
public import PParabolic.Coefficient.Capacity.ParabolicCapacity
public import PParabolic.Coefficient.Penalty.Definitions
public import PParabolic.Coefficient.WholeSpace.Exhaustion
import PParabolic.Coefficient.Wiener.Statements
import PParabolic.Coefficient.Equation.Scaling
import PParabolic.Regularity.Coefficient.Continuity.Clocks
import PParabolic.Coefficient.Capacity.Reference
import PParabolic.Coefficient.Penalty.Basic
import PParabolic.Coefficient.Penalty.Approximation
import PParabolic.Coefficient.Capacity.ParabolicCapacityCharacterization

import PParabolic.Coefficient.Obstacle.FluxCompactness
import PParabolic.Coefficient.Penalty.Limit
import PParabolic.Coefficient.Reception.Approximation
import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization

import PParabolic.Equation.Weak.Testing.TestDerivatives
import PParabolic.Capacity.MassMinimumTailComposition
import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.EnergyPath
import PParabolic.Coefficient.Reception.OuterObstacles

/-! Spatial and temporal cutoffs for `lem:cylinder-capacity`. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (smoothSpatialGradient)
open Regularity.Internal.LocalEnergy.Moser

/-- Each time ramp in `lem:cylinder-capacity` has derivative supported on its
transition interval. -/
private theorem bottom_cutoff_deriv_support {a b : ℝ} (hab : a < b) :
    tsupport (deriv (bottomCutoff a b)) ⊆ Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra ht'
  change ¬ (a ≤ t ∧ t ≤ b) at ht'
  rcases not_and_or.mp ht' with hleft | hright
  · have heq : bottomCutoff a b =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds (lt_of_not_ge hleft)] with u hu
      exact bottomCutoff_zero hab (by linarith only [mem_Iio.mp hu, hab])
    exact ht (by rw [heq.deriv_eq, deriv_const])
  · have heq : bottomCutoff a b =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (lt_of_not_ge hright)] with u hu
      exact bottomCutoff_one hab (mem_Ioi.mp hu).le
    exact ht (by rw [heq.deriv_eq, deriv_const])

/-- The derivative integral of a time ramp in `lem:cylinder-capacity` is
bounded uniformly in the ramp width. -/
private theorem bottom_cutoff_deriv_l1 {K a b : ℝ} (hab : a < b)
    (hK : ∀ x, |deriv Real.smoothTransition x| ≤ K) :
    Integrable (fun t => |deriv (bottomCutoff a b) t|) ∧
      (∫ t, |deriv (bottomCutoff a b) t|) ≤ 2 * K := by
  have hs := bottom_cutoff_deriv_support hab
  have hc : HasCompactSupport (deriv (bottomCutoff a b)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  have hi : Integrable (fun t => |deriv (bottomCutoff a b) t|) :=
    (((contDiff_bottomCutoff a b).continuous_deriv (by norm_num)).integrable_of_hasCompactSupport
      hc).abs
  have hz (t : ℝ) (ht : t ∉ Icc a b) : |deriv (bottomCutoff a b) t| = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hs h)), abs_zero]
  have hconst : IntegrableOn (fun _ : ℝ => 2 * K / (b - a)) (Icc a b) :=
    integrableOn_const measure_Icc_lt_top.ne
  refine ⟨hi, ?_⟩
  calc
    _ = ∫ t in Icc a b, |deriv (bottomCutoff a b) t| :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ _ in Icc a b, 2 * K / (b - a) :=
      integral_mono_ae hi.restrict hconst (ae_of_all _ (abs_deriv_bottomCutoff_le hab hK))
    _ = 2 * K := by
      simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
      field_simp [ne_of_gt (sub_pos.mpr hab)]

/-- The product of rising and falling ramps gives the time plateau in
`lem:cylinder-capacity` with uniformly bounded total variation. -/
private theorem cylinder_capacity_time_cutoff {K t s δ : ℝ}
    (hK : ∀ x, |deriv Real.smoothTransition x| ≤ K) (hδ : 0 < δ) :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ (∀ x, ζ x ∈ Icc 0 1) ∧
      (∀ x ∈ Ioo (t - δ / 4) (t + s + δ / 4), ζ x = 1) ∧
      tsupport ζ ⊆ Ioo (t - δ) (t + s + δ) ∧ (∫ x, |deriv ζ x|) ≤ 4 * K := by
  let a := t - 3 * δ / 4
  let b := t - δ / 4
  let c := t + s + δ / 4
  let d := t + s + 3 * δ / 4
  have hab : a < b := by dsimp [a, b]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  let L := bottomCutoff a b
  let U := bottomCutoff c d
  let ζ : ℝ → ℝ := fun x => L x * (1 - U x)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L := contDiff_bottomCutoff a b
  have hU : ContDiff ℝ (⊤ : ℕ∞) U := contDiff_bottomCutoff c d
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := hL.mul (contDiff_const.sub hU)
  have hs : Function.support ζ ⊆ Icc a d := by
    intro x hx
    by_contra hx'
    change ¬ (a ≤ x ∧ x ≤ d) at hx'
    rcases not_and_or.mp hx' with hleft | hright
    · have hzero : L x = 0 := bottomCutoff_zero hab (by linarith only [hleft, hab])
      exact hx (by simp [ζ, hzero])
    · have hone : U x = 1 := bottomCutoff_one hcd (le_of_not_ge hright)
      exact hx (by simp [ζ, hone])
  have hts : tsupport ζ ⊆ Icc a d := closure_minimal hs isClosed_Icc
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hLbounds (x : ℝ) : L x ∈ Icc 0 1 := bottomCutoff_bounds a b x
  have hUbounds (x : ℝ) : 1 - U x ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr (bottomCutoff_bounds c d x).2,
      sub_le_self _ (bottomCutoff_bounds c d x).1⟩
  refine ⟨ζ, hζ, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨mul_nonneg (hLbounds x).1 (hUbounds x).1,
      mul_le_one₀ (hLbounds x).2 (hUbounds x).1 (hUbounds x).2⟩
  · intro x hx
    have hl : L x = 1 := bottomCutoff_one hab hx.1.le
    have hu : U x = 0 := bottomCutoff_zero hcd (by
      have hxc : x < c := hx.2
      linarith only [hxc, hcd])
    simp [ζ, hl, hu]
  · intro x hx
    have hh := hts hx
    change t - 3 * δ / 4 ≤ x ∧ x ≤ t + s + 3 * δ / 4 at hh
    exact ⟨by linarith only [hh.1, hδ], by linarith only [hh.2, hδ]⟩
  · have hpoint (x : ℝ) : |deriv ζ x| ≤ |deriv L x| + |deriv U x| := by
      have hd : deriv ζ x = deriv L x * (1 - U x) - L x * deriv U x := by
        change deriv (L * (fun x => 1 - U x)) x = _
        rw [deriv_mul (hL.differentiable (by norm_num) x)
          ((hU.differentiable (by norm_num) x).const_sub 1), deriv_const_sub]
        ring
      rw [hd]
      calc
        _ ≤ |deriv L x * (1 - U x)| + |L x * deriv U x| := abs_sub _ _
        _ ≤ |deriv L x| + |deriv U x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hLbounds x).1, abs_of_nonneg (hUbounds x).1]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hUbounds x).2)
            (mul_le_of_le_one_left (abs_nonneg _) (hLbounds x).2)
    have hi : Integrable (fun x => |deriv ζ x|) :=
      ((hζ.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hc.deriv).abs
    obtain ⟨hiL, hL1⟩ := bottom_cutoff_deriv_l1 hab hK
    obtain ⟨hiU, hU1⟩ := bottom_cutoff_deriv_l1 hcd hK
    calc
      _ ≤ ∫ x, (|deriv L x| + |deriv U x|) :=
        integral_mono_ae hi (hiL.add hiU) (ae_of_all _ hpoint)
      _ = (∫ x, |deriv L x|) + ∫ x, |deriv U x| := integral_add hiL hiU
      _ ≤ 4 * K := by linarith only [hL1, hU1]

/-- The cylinder cutoffs in `lem:cylinder-capacity` with gradient and
total-variation bounds uniform in the radius and both time margins. -/
theorem cylinderCapacityCutoffs {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (R s t₀ t₁ c : ℝ), 0 < R → 0 < s → t₀ < t₁ → t₁ < c - s →
      ∃ δ, 0 < δ ∧ δ < s ∧ δ < t₁ - t₀ ∧ δ < c - (t₁ + s) ∧
        ∃ (φ : Space n → ℝ) (ζ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ ∧ ContDiff ℝ (⊤ : ℕ∞) ζ ∧
          (∀ x, φ x ∈ Icc 0 1) ∧ (∀ t, ζ t ∈ Icc 0 1) ∧
          tsupport φ ⊆ euclideanBall (2 * R) ∧ HasCompactSupport φ ∧
          closure (euclideanBall R) ⊆ interior {x | φ x = 1} ∧
          (∀ x, ‖smoothSpatialGradient φ x‖ ≤ C / R) ∧
          Icc t₁ (t₁ + s) ⊆ interior {t | ζ t = 1} ∧
          tsupport ζ ⊆ Ioo (t₁ - δ) (t₁ + s + δ) ∧
          volume (tsupport ζ) ≤ ENNReal.ofReal (3 * s) ∧ (∫ t, |deriv ζ t|) ≤ C := by
  obtain ⟨K, hK, hKd⟩ := exists_transition_derivative_bound
  refine ⟨16 * K + 1, by positivity, ?_⟩
  intro R s t₀ t₁ c hR hs h₀ h₁
  let m := min s (min (t₁ - t₀) (c - (t₁ + s)))
  let δ := m / 2
  have hm : 0 < m := lt_min hs (lt_min (sub_pos.mpr h₀) (by linarith only [h₁]))
  have hδ : 0 < δ := half_pos hm
  have hδm : δ < m := half_lt_self hm
  have hδs := hδm.trans_le (min_le_left s (min (t₁ - t₀) (c - (t₁ + s))))
  have hδ₀ := hδm.trans_le ((min_le_right s _).trans (min_le_left (t₁ - t₀) (c - (t₁ + s))))
  have hδ₁ := hδm.trans_le ((min_le_right s _).trans (min_le_right (t₁ - t₀) (c - (t₁ + s))))
  let r := 5 * R / 4
  have hRr : R < r := by dsimp [r]; linarith only [hR]
  have hr : 0 ≤ r := by dsimp [r]; linarith only [hR]
  have hrR : r < 2 * R := by dsimp [r]; linarith only [hR]
  obtain ⟨ζ, hζ, hζbounds, hζone, hζsupport, hζl1⟩ :=
    cylinder_capacity_time_cutoff (t := t₁) (s := s) hKd hδ
  refine ⟨δ, hδ, hδs, hδ₀, hδ₁, spatialCutoff r (2 * R), ζ, contDiff_spatialCutoff n _ _,
    hζ, spatialCutoff_bounds _ _, hζbounds, tsupport_spatialCutoff_subset hr hrR,
    hasCompactSupport_spatialCutoff hr hrR, ?_, ?_, ?_, hζsupport, ?_, ?_⟩
  · have hclosed : closure (euclideanBall R : Set (Space n)) ⊆ {x | spatialLength x ≤ R} :=
      closure_minimal (fun x hx => (show spatialLength x < R from hx).le)
        (isClosed_Iic.preimage Analysis.continuous_spatialLength)
    refine hclosed.trans (Subset.trans (b := euclideanBall r) ?_ ?_)
    · exact fun _ hx => lt_of_le_of_lt hx hRr
    · exact (Analysis.isOpen_euclideanBall r).subset_interior_iff.mpr fun x hx =>
        spatialCutoff_one hr hrR (show spatialLength x < r from hx).le
  · intro x
    calc
      _ ≤ 8 * K / (2 * R - r) := norm_smoothSpatialGradient_spatialCutoff_le hK hKd hr hrR x
      _ = (32 / 3) * K / R := by
        rw [show 2 * R - r = 3 * R / 4 by dsimp [r]; ring]
        field_simp
        ring
      _ ≤ (16 * K + 1) / R :=
        div_le_div_of_nonneg_right (by linarith only [hK]) hR.le
  · refine Subset.trans (b := Ioo (t₁ - δ / 4) (t₁ + s + δ / 4)) ?_ ?_
    · intro t ht
      exact ⟨by linarith only [ht.1, hδ], by linarith only [ht.2, hδ]⟩
    · exact isOpen_Ioo.subset_interior_iff.mpr hζone
  · refine (measure_mono hζsupport).trans ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hδs])
  · exact hζl1.trans (by linarith only [hK])

set_option linter.unusedVariables false in
open Equation.LocalEnergy.Scaling (affineSpaceTime affineSpaceTimeHomeomorph) in
/-- Height normalization in `lem:height-capacity` keeps the Wiener structure of the single
transformed field and transports the Riesz mass with factor equal to the height. -/
theorem _root_.PParabolic.Coefficient.Internal.heightCapacityNormalization {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : PParabolic.Coefficient.CapacityDatum n) :
    let s := d.height ^ (2 - p.val);
    let F := fun z : Space n × ℝ => (z.1, (z.2 - d.bottom) / s);
    let B := rescaledOperator p A (0, d.bottom) 1 d.height zero_lt_one d.height_pos;
    ∃ (hB : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) B),
      ∀ (u : Space n × ℝ → ℝ) (μ : Measure (continuation d.domain d.bottom)),
        IsRieszMeasure p A _ u μ → ∀ hs : 0 < s,
          ∃ μ' : Measure (continuation
              (d.affinePreimage (0, d.bottom) zero_lt_one d.height_pos hs).domain
              (d.affinePreimage (0, d.bottom) zero_lt_one d.height_pos hs).bottom),
            IsRieszMeasure p B _ (fun z => u (z.1, d.bottom + s * z.2) / d.height) μ' ∧
              Measure.map F (Measure.map Subtype.val μ) =
                ENNReal.ofReal d.height • Measure.map Subtype.val μ' := by
  intro s F B
  refine ⟨isWienerStructure_rescaledOperator p ν Λ _ A _ 1 d.height zero_lt_one d.height_pos,
    fun u μ hμ hs => ?_⟩
  obtain ⟨G, hG⟩ := hμ
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := d.domain.isOpen.prod isOpen_Ioi
  have hss : d.height ^ (2 - p.val) * (1 : ℝ) ^ p.val = s := by
    rw [Real.one_rpow, mul_one]
  obtain ⟨μ₀, η, hμ₀, hη, hmapμ⟩ :=
    (PParabolic.Coefficient.Internal.coefficientScalingMassTransport hn p (Or.inr hp) ν Λ ν₁ A
      ((0 : Space n), d.bottom) 1 d.height zero_lt_one d.height_pos U hU u G hG.1).2.2
      hG.to_weakSupersolution
  rw [one_pow, mul_one] at hmapμ
  have hΦ : Continuous (affineSpaceTime ((0 : Space n), d.bottom).1 ((0 : Space n), d.bottom).2 1
      (d.height ^ (2 - p.val) * 1 ^ p.val)) :=
    (affineSpaceTimeHomeomorph _ _ zero_lt_one (hss ▸ hs)).continuous
  have hF : F = fun z : Space n × ℝ => (z.1, (z.2 - d.bottom) / s) := rfl
  clear_value F s
  subst hss
  have hW : continuation (d.affinePreimage (0, d.bottom) zero_lt_one d.height_pos hs).domain
      (d.affinePreimage (0, d.bottom) zero_lt_one d.height_pos hs).bottom =
      affineSpaceTime ((0 : Space n), d.bottom).1 ((0 : Space n), d.bottom).2 1
        (d.height ^ (2 - p.val) * 1 ^ p.val) ⁻¹' U :=
    d.toReferenceCylinder.continuation_affinePreimage (0, d.bottom) zero_lt_one hs
  have hv : Equation.Internal.LocalEnergy.Scaling.scaledValue ((0 : Space n), d.bottom).1 ((0 : Space n), d.bottom).2 1
      (d.height ^ (2 - p.val) * 1 ^ p.val) d.height u =
      fun z => u (z.1, d.bottom + d.height ^ (2 - p.val) * 1 ^ p.val * z.2) / d.height := by
    funext z
    simp [Equation.Internal.LocalEnergy.Scaling.scaledValue, div_eq_inv_mul]
  rw [hv] at hη
  rw [hW]
  refine ⟨η, ⟨_, hη⟩, ?_⟩
  have hm : Measurable fun z : (affineSpaceTime ((0 : Space n), d.bottom).1
      ((0 : Space n), d.bottom).2 1 (d.height ^ (2 - p.val) * 1 ^ p.val) ⁻¹' U) =>
      affineSpaceTime ((0 : Space n), d.bottom).1 ((0 : Space n), d.bottom).2 1
        (d.height ^ (2 - p.val) * 1 ^ p.val) z.val :=
    (hΦ.comp continuous_subtype_val).measurable
  have hFm : Measurable F := by rw [hF]; fun_prop
  rw [hG.measure_eq hμ₀, hmapμ, Measure.map_map hFm measurable_subtype_coe,
    Measure.map_smul _ (hFm.comp measurable_subtype_coe).aemeasurable,
    Measure.map_map (hFm.comp measurable_subtype_coe) hm.subtype_mk]
  congr 2
  funext z
  have hs' : d.height ^ (2 - p.val) * 1 ^ p.val ≠ 0 := hs.ne'
  simp only [Function.comp_apply, hF, affineSpaceTime, Equation.LocalEnergy.Scaling.affineSpace,
    Equation.LocalEnergy.Scaling.affineTime, zero_add, one_smul, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hs']

set_option linter.unusedVariables false in
/-- Both heights use the same normalized field and the same Riesz mass factor. -/
theorem _root_.PParabolic.Coefficient.Internal.heightCapacityScaling {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : PParabolic.Coefficient.CapacityDatum n) {h : ℝ} (hh : 0 < h) (hha : h ≤ d.height) :
    let s := d.height ^ (2 - p.val);
    let F := fun z : Space n × ℝ => (z.1, (z.2 - d.bottom) / s);
    let B := rescaledOperator p A (0, d.bottom) 1 d.height zero_lt_one d.height_pos;
    ∃ hB : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) B, ∀ hs : 0 < s,
      PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A
          ({ d with height := h, height_pos := hh }) =
        d.height * (@PParabolic.Coefficient.parabolicCapacity n hn p (Or.inr hp) ν Λ ν₁ B hB
          (({ d with height := h, height_pos := hh } : CapacityDatum n).affinePreimage
            (0, d.bottom) zero_lt_one d.height_pos hs)) ∧
      PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d =
        d.height * (@PParabolic.Coefficient.parabolicCapacity n hn p (Or.inr hp) ν Λ ν₁ B hB
          (d.affinePreimage (0, d.bottom) zero_lt_one d.height_pos hs)) := by
  intro s F B
  let hB : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) B :=
    isWienerStructure_rescaledOperator p ν Λ _ A (0, d.bottom) 1 d.height zero_lt_one d.height_pos
  refine ⟨hB, fun hs => ?_⟩
  have transport (e : CapacityDatum n) (s' : ℝ)
      (hs' : s' = d.height ^ (2 - p.val) * (1 : ℝ) ^ p.val) (hpos : 0 < s') :
      Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A e =
        d.height * (@Coefficient.parabolicCapacity n hn p (Or.inr hp) ν Λ ν₁ B hB
          (e.affinePreimage (0, d.bottom) zero_lt_one d.height_pos hpos)) := by
    subst s'
    have htransport := Internal.coefficientCapacityTransport hn p (Or.inr hp) ν Λ ν₁ A e
      (0, d.bottom) 1 d.height zero_lt_one d.height_pos
    dsimp only at htransport
    simpa only [one_pow, mul_one] using htransport
  have hscale : s = d.height ^ (2 - p.val) * (1 : ℝ) ^ p.val := by
    rw [Real.one_rpow, mul_one]
  exact ⟨transport { d with height := h, height_pos := hh } s hscale hs,
    transport d s hscale hs⟩

section HeightComparison

open FunctionSpaces FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedInclusion sourceMixedAdjoint sourceMixedInclusion_injective sourceMixedInclusion_dense)
open Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative)
open PParabolic.Coefficient.Internal
open Analysis.Internal.PotentialTheory (restrictSmoothTest)
open Equation.LocalEnergy.Weak (testSpatialGradient_mul_time testTimeDerivative_mul_time)

variable {n : ℕ}

private theorem weighted_mass_of_finite_lateral_attainment {p : Exponent} {A : StructureOperator n}
    (D : Set (Space n)) (hD : IsOpen D) (hDc : IsCompact (closure D))
    (b T : ℝ) (ε : ℝ) (hε : 0 < ε) :
    let U := D ×ˢ Ioi b
    ∀ {u v : Space n × ℝ → ℝ} {μ η : Measure U},
    IsRieszMeasure p A U u μ →
    IsRieszMeasure p A U (fun z => min (u z) (v z + ε)) η →
    ContinuousOn u U →
    ContinuousOn u (closure D ×ˢ Icc b (T + 1)) →
    (∀ x ∈ closure D, u (x, b) = 0) →
    (∀ x ∈ frontier D, ∀ t ∈ Icc b (T + 1), u (x, t) = 0) →
    (∀ z ∈ U, 0 ≤ v z) →
    ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ D ×ˢ Ioo b T →
      (∀ z ∈ K, ε ≤ u z) →
      η (Subtype.val ⁻¹' K) ≤ μ (Subtype.val ⁻¹' {z | ε / 2 < u z} : Set U) := by
  intro U u v μ η hu hw hcontU hcont hbottom hside hv K hK hKT hKu
  let S := closure D ×ˢ Icc b (T + 1)
  let E := S ∩ {z | ε ≤ u z}
  have hS : IsCompact S := hDc.prod isCompact_Icc
  have hE : IsClosed E := hcont.preimage_isClosed_of_isClosed hS.isClosed isClosed_Ici
  have hEc : IsCompact E := hS.of_isClosed_subset hE inter_subset_left
  have hEU : E ⊆ U := by
    rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hεu⟩
    refine ⟨?_, ?_⟩
    · by_contra hnD
      have hf : x ∈ frontier D := ⟨hx, by simpa only [hD.interior_eq] using hnD⟩
      exact hε.not_ge ((hside x hf t ht) ▸ hεu)
    · apply lt_of_le_of_ne ht.1
      intro he
      change b = t at he
      subst t
      exact hε.not_ge ((hbottom x hx) ▸ hεu)
  have hKU : K ⊆ U := fun z hz => ⟨(hKT hz).1, (hKT hz).2.1⟩
  have hU : IsOpen U := hD.prod isOpen_Ioi
  let W := U ∩ {z | ε / 2 < u z}
  have hW : IsOpen W := hcontU.isOpen_inter_preimage hU isOpen_Ioi
  have hh : ε / 2 < ε := by linarith
  have hEW : E ⊆ W := fun z hz => ⟨hEU hz, hh.trans_le hz.2⟩
  have hKW : K ⊆ W := fun z hz => ⟨hKU hz, hh.trans_le (hKu z hz)⟩
  obtain ⟨χ, hχ, hχc, hχW, hχ01, hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff (hK.union hEc) hW (union_subset hKW hEW)
  have hχU : tsupport χ ⊆ U := hχW.trans inter_subset_left
  let θ (t : ℝ) : ℝ := Real.smoothTransition (2 * (T + 1 / 2 - t))
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hθone (t : ℝ) (ht : t < T) : θ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hθzero (t : ℝ) (ht : T + 1 / 2 < t) : θ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθanti : Antitone θ := fun s t hst =>
    Real.smoothTransition.monotone (by linarith)
  let f (z : Space n × ℝ) : ℝ := θ z.2 * χ z
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (hθ.comp contDiff_snd).mul hχ
  have hfs : tsupport f ⊆ tsupport χ :=
    closure_mono fun z hz hnot => hz (mul_eq_zero_of_right _ hnot)
  let φ : Analysis.smoothTestSubmodule U :=
    ⟨f, hf, hχc.of_isClosed_subset isClosed_closure hfs, hfs.trans hχU⟩
  have hφ (z : Space n × ℝ) : φ.val z ∈ Icc 0 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hχ01 z).1,
      mul_le_one₀ (Real.smoothTransition.le_one _) (hχ01 z).1 (hχ01 z).2⟩
  have hφK (z : U) (hz : z ∈ Subtype.val ⁻¹' K) : φ.val z.val = 1 := by
    change θ z.val.2 * χ z.val = 1
    rw [hθone _ (hKT hz).2.2, subset_of_mem_nhdsSet hχone (Or.inl hz), one_mul]
  let V := (U ∩ {z | z.2 < T + 1}) \ E
  have hV : IsOpen V := (hU.inter (isOpen_Iio.preimage continuous_snd)).sdiff hE
  have hVU : V ⊆ U := fun _ hz => hz.1.1
  have heq : EqOn (fun z => min (u z) (v z + ε)) u V := by
    intro z hz
    have hzS : z ∈ S := ⟨subset_closure hz.1.1.1, hz.1.1.2.le, hz.1.2.le⟩
    have hlt : u z < ε := lt_of_not_ge (fun h => hz.2 ⟨hzS, h⟩)
    exact min_eq_left (hlt.le.trans (le_add_of_nonneg_left (hv z hz.1.1)))
  have hderiv (z : Space n × ℝ) (hz : z ∈ U \ V) :
      testSpatialGradient φ.val z = 0 ∧ testTimeDerivative φ.val z ≤ 0 := by
    by_cases hlate : T + 1 ≤ z.2
    · have hnear : ∀ᶠ y : Space n × ℝ in 𝓝 z, T + 1 / 2 < y.2 :=
        (isOpen_Ioi.preimage continuous_snd).mem_nhds (show T + 1 / 2 < z.2 by linarith)
      have hzero : (fun _ : Space n × ℝ => (0 : ℝ)) =ᶠ[𝓝 z] φ.val := by
        filter_upwards [hnear] with y hy
        change 0 = θ y.2 * χ y
        rw [hθzero _ hy, zero_mul]
      have hfd : fderiv ℝ φ.val z = 0 := hzero.fderiv_eq.symm.trans (fderiv_const_apply _)
      constructor
      · apply PiLp.ext
        intro i
        simp [testSpatialGradient, hfd, HilbertVec.ofVec]
      · simp [testTimeDerivative, hfd]
    · have hzE : z ∈ E := by
        by_contra hnE
        exact hz.2 ⟨⟨hz.1, lt_of_not_ge hlate⟩, hnE⟩
      have hχnear : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
        eventually_nhdsSet_iff_forall.mp hχone z (Or.inr hzE)
      have hfd : fderiv ℝ χ z = 0 := hχnear.fderiv_eq.trans (fderiv_const_apply _)
      constructor
      · rw [testSpatialGradient_mul_time θ χ hθ hχ]
        have hx : testSpatialGradient χ z = 0 := by
          apply PiLp.ext
          intro i
          simp [testSpatialGradient, hfd, HilbertVec.ofVec]
        rw [hx, smul_zero]
      · rw [testTimeDerivative_mul_time θ χ hθ hχ]
        have hθd := hθanti.deriv_nonpos (x := z.2)
        simpa [testTimeDerivative, hfd, hχnear.self_of_nhds] using hθd
  obtain ⟨G, hG⟩ := hu
  obtain ⟨H, hH⟩ := hw
  have heqAE : (fun z => min (u z) (v z + ε)) =ᵐ[volume.restrict V] u := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz using heq hz
  have hgradV : H =ᵐ[volume.restrict V] G :=
    ((hH.restrict hV hVU).congr_value heqAE).1.gradient_ae_eq (hG.restrict hV hVU).1.coherent
  have hgrad : ∀ᵐ z ∂volume.restrict U, z ∈ V → H z = G z := by
    apply (ae_restrict_iff' hV.measurableSet).mp
    rwa [Measure.restrict_restrict_of_subset hVU]
  have hpair : weakIntegrand A (fun z => min (u z) (v z + ε)) H φ.val ≤ᵐ[volume.restrict U]
      weakIntegrand A u G φ.val := by
    filter_upwards [hgrad, ae_restrict_mem hU.measurableSet] with z hgrad hz
    by_cases hzV : z ∈ V
    · simp only [weakIntegrand, heq hzV, hgrad hzV, le_refl]
    · simp only [weakIntegrand, (hderiv z ⟨hz, hzV⟩).1, inner_zero_right, add_zero]
      exact mul_le_mul_of_nonpos_right (neg_le_neg (min_le_left _ _)) (hderiv z ⟨hz, hzV⟩).2
  have hi : (∫ z : U, φ.val z.val ∂η) ≤ ∫ z : U, φ.val z.val ∂μ := by
    rw [← hH.2.2.2 φ, ← hG.2.2.2 φ]
    exact integral_mono_ae (hH.1.integrableTests φ) (hG.1.integrableTests φ) hpair
  let : IsLocallyFiniteMeasure μ := hG.2.1
  let : IsLocallyFiniteMeasure η := hH.2.1
  have hK' : MeasurableSet (Subtype.val ⁻¹' K : Set U) :=
    hK.measurableSet.preimage continuous_subtype_val.measurable
  have hmass := (PParabolic.Capacity.Internal.Capacity.mass_minimum_cutoff_measure_bounds
    η _ hK' (fun z : U => φ.val z.val) (fun z => (hφ z.val).1)
    (fun z => (hφ z.val).2) hφK (restrictSmoothTest φ).integrable).1
  have hhigh : MeasurableSet (Subtype.val ⁻¹' W : Set U) :=
    hW.measurableSet.preimage continuous_subtype_val.measurable
  have hlim : ENNReal.ofReal (∫ z : U, φ.val z.val ∂μ) ≤ μ (Subtype.val ⁻¹' W) := by
    have hiφ : Integrable (fun z : U => φ.val z.val) μ := (restrictSmoothTest φ).integrable
    rw [ofReal_integral_eq_lintegral_ofReal hiφ
      (Eventually.of_forall fun z => (hφ z.val).1)]
    rw [← lintegral_indicator_one hhigh]
    apply lintegral_mono
    intro z
    change ENNReal.ofReal (f z.val) ≤ (Subtype.val ⁻¹' W : Set U).indicator (1 : U → ℝ≥0∞) z
    by_cases hz : z.val ∈ W
    · rw [indicator_of_mem (show z ∈ Subtype.val ⁻¹' W from hz)]
      exact ENNReal.ofReal_le_one.mpr (hφ z.val).2
    · rw [indicator_of_notMem (show z ∉ Subtype.val ⁻¹' W from hz)]
      have hz0 : f z.val = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hχW (hfs h)))
      rw [hz0, ENNReal.ofReal_zero]
  have hset : (Subtype.val ⁻¹' W : Set U) = Subtype.val ⁻¹' {z | ε / 2 < u z} := by
    ext z
    exact ⟨fun hz => hz.2, fun hz => ⟨z.property, hz⟩⟩
  rw [hset] at hlim
  exact hmass.trans ((ENNReal.ofReal_le_ofReal hi).trans hlim)

private theorem admissible_mass_le_upper_reaction (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (a b₀ : ℝ)
    (D : Set (Space n)) (hD : IsOpen D) (hDc : IsCompact (closure D))
    (b T : ℝ) (ε : ℝ) (hε : 0 < ε) :
    let U := D ×ˢ Ioi b
    ∀ {u v : Space n × ℝ → ℝ} {μ η : Measure U},
    IsRieszMeasure p A U u μ →
    IsRieszMeasure p A U v η →
    ContinuousOn u U →
    ContinuousOn u (closure D ×ˢ Icc b (T + 1)) →
    (∀ x ∈ closure D, u (x, b) = 0) →
    (∀ x ∈ frontier D, ∀ t ∈ Icc b (T + 1), u (x, t) = 0) →
    (∀ z ∈ U, u z ∈ Icc 0 a) →
    (∀ z ∈ U, v z ∈ Icc 0 b₀) →
    ∀ (K N : Set (Space n × ℝ)), IsCompact K → K ⊆ D ×ˢ Ioo b T →
      IsOpen N → K ⊆ N → N ⊆ U → (∀ z ∈ N, v z + ε ≤ u z) →
      η (Subtype.val ⁻¹' K) ≤ μ (Subtype.val ⁻¹' {z | ε / 2 < u z} : Set U) := by
  intro U u v μ η hu hv hcontU hcont hb hs hub hvb K N hK hKT hN hKN hNU hstrict
  let w (z : Space n × ℝ) := min (u z) (v z + ε)
  obtain ⟨G, hG⟩ := hv
  have hshift : IsRieszMeasureWith p A U (fun z => v z + ε) G η :=
    ⟨hG.1.add_const ε, hG.2.1, hG.2.2.1, fun φ =>
      (integral_weakIntegrand_add_const hG.1.integrableTests φ ε).trans (hG.2.2.2 φ)⟩
  have hw : Coefficient.IsWeakSupersolution p A U w :=
    Internal.capacity_weak_min hn p hp ν Λ ν₁ A (hD.prod isOpen_Ioi)
      hu.to_weakSupersolution ⟨G, hshift.to_weakSupersolution⟩ hub
      (fun z hz => ⟨add_nonneg (hvb z hz).1 hε.le, add_le_add_left (hvb z hz).2 ε⟩)
  obtain ⟨ρ, hρ, _⟩ := existsUnique_rieszMeasure hw
  have hρbound := weighted_mass_of_finite_lateral_attainment D hD hDc b T ε hε
    hu hρ hcontU hcont hb hs (fun z hz => (hvb z hz).1) K hK hKT
    (fun z hz => (le_add_of_nonneg_left (hvb z (hNU (hKN hz))).1).trans (hstrict z (hKN hz)))
  let i : N → U := Set.inclusion hNU
  have hi : MeasurableEmbedding i :=
    (Topology.IsOpenEmbedding.inclusion hNU (hN.preimage continuous_subtype_val)).measurableEmbedding
  have hlocal : IsRieszMeasure p A N (fun z => v z + ε) (ρ.comap i) :=
    (hρ.restrict hN hNU).congr_on (fun z hz => min_eq_right (hstrict z hz))
  have hm : ρ.comap i = η.comap i :=
    (existsUnique_rieszMeasure hlocal.to_weakSupersolution).unique hlocal ⟨G, hshift.restrict hN hNU⟩
  have hpre : i '' (Subtype.val ⁻¹' K) = (Subtype.val ⁻¹' K : Set U) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z.val, hKN hz⟩, hz, Subtype.ext rfl⟩
  have he := congrArg (fun m : Measure N => m (Subtype.val ⁻¹' K)) hm
  rw [hi.comap_apply, hi.comap_apply, hpre] at he
  rwa [← he]

private theorem integral_sub_scaled {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (a : ℝ) :
    (∫ x, f x - a * g x ∂μ) = (∫ x, f x ∂μ) - a * (∫ x, g x ∂μ) := by
  rw [integral_sub hf (hg.const_mul a), integral_const_mul]

set_option maxHeartbeats 3500000 in
/-- The pivot identity for the difference of two zero-initial mixed paths. -/
private theorem slab_difference_pivot_energy {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    {b T : ℝ} (hT : b < T) (a : ℝ) (P Q : HPath D.carrier b T)
    (hP₀ : HasInitialTrace P hT.le 0) (hQ₀ : HasInitialTrace Q hT.le 0)
    {Z Y : Time b T → MixedGraph p D.isOpen}
    {d e : Time b T → StrongDual ℝ (MixedGraph p D.isOpen)}
    (hZ : MemLp Z p.q (timeMeasure b T)) (hY : MemLp Y p.q (timeMeasure b T))
    (hZP : (fun t => sourceMixedInclusion p D.isOpen (Z t)) =ᵐ[timeMeasure b T] P.interior)
    (hYQ : (fun t => sourceMixedInclusion p D.isOpen (Y t)) =ᵐ[timeMeasure b T] Q.interior)
    (hd : MemLp d p.dual.q (timeMeasure b T)) (he : MemLp e p.dual.q (timeMeasure b T))
    (hPd : HasPivotDerivative (sourceMixedInclusion p D.isOpen) P d)
    (hQe : HasPivotDerivative (sourceMixedInclusion p D.isOpen) Q e) :
    (1 / 2 : ℝ) * ‖(P - a • Q) (terminalTime hT)‖ ^ 2 =
      ∫ t, (d t - a • e t) (Z t - a • Y t) ∂timeMeasure b T := by
  let m := timeMeasure b T
  let j := sourceMixedInclusion p D.isOpen
  let W := fun t => Z t - a • Y t
  let k := fun t => d t - a • e t
  have hjW : (fun t => j (W t)) =ᵐ[m] (P - a • Q).interior := by
    filter_upwards [hZP, hYQ] with t hp hq
    change j (Z t - a • Y t) = P.interior t - a • Q.interior t
    rw [map_sub, map_smul, hp, hq]
  have hk : MemLp k p.dual.q m := hd.sub (he.const_smul a)
  have hweak (w : MixedGraph p D.isOpen) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Ioo b T) :
      (∫ t, inner ℝ (j (W t)) (j w) * deriv φ t.val ∂m) =
        -(∫ t, k t w * φ t.val ∂m) := by
    have hder := FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T)
      (hφ.continuous_deriv (by simp)) ∞
    have hphi := FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T)
      hφ.continuous ∞
    let Lw := ContinuousLinearMap.apply ℝ ℝ w
    have hi (V : HPath D.carrier b T) :
        Integrable (fun t => inner ℝ (V.interior t) (j w) * deriv φ t.val) m := by
      have hV : MemLp V.interior 1 m := (Internal.slab_pivot_memLp_top V).mono_exponent le_top
      exact (((Lw.comp (sourceMixedAdjoint p D.isOpen)).comp_memLp' hV).integrable le_rfl).mul_of_top_left hder
    have hi' {r : Time b T → StrongDual ℝ (MixedGraph p D.isOpen)}
        (hr : MemLp r p.dual.q m) : Integrable (fun t => r t w * φ t.val) m :=
      ((Lw.comp_memLp' hr).integrable p.dual.q_one_lt.le).mul_of_top_left hphi
    have hleft : (∫ t, inner ℝ (j (W t)) (j w) * deriv φ t.val ∂m) =
        ∫ t, (inner ℝ (P.interior t) (j w) * deriv φ t.val -
          a * (inner ℝ (Q.interior t) (j w) * deriv φ t.val)) ∂m := by
      apply integral_congr_ae
      filter_upwards [hjW] with t ht
      calc
        _ = inner ℝ (P.interior t - a • Q.interior t) (j w) * deriv φ t.val :=
          congrArg (fun x : ValueLp D.carrier => inner ℝ x (j w) * deriv φ t.val) ht
        _ = _ := by rw [inner_sub_left, real_inner_smul_left, sub_mul, mul_assoc]
    have hright : (∫ t, k t w * φ t.val ∂m) =
        ∫ t, (d t w * φ t.val - a * (e t w * φ t.val)) ∂m := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change (d t w - a * e t w) * φ t.val = _
        rw [sub_mul, mul_assoc]
    let LP := fun t : Time b T => inner ℝ (P.interior t) (j w) * deriv φ t.val
    let LQ := fun t : Time b T => inner ℝ (Q.interior t) (j w) * deriv φ t.val
    let Rd := fun t : Time b T => d t w * φ t.val
    let Re := fun t : Time b T => e t w * φ t.val
    have hsP : (∫ t, LP t ∂m) = -(∫ t, Rd t ∂m) := hPd w φ hφ hcφ hsφ
    have hsQ : (∫ t, LQ t ∂m) = -(∫ t, Re t ∂m) := hQe w φ hφ hcφ hsφ
    calc
      _ = ∫ t, LP t - a * LQ t ∂m := hleft
      _ = (∫ t, LP t ∂m) - a * (∫ t, LQ t ∂m) := integral_sub_scaled (hi P) (hi Q) a
      _ = -(∫ t, Rd t ∂m) - a * (-(∫ t, Re t ∂m)) :=
        congrArg₂ (fun x y : ℝ => x - a * y) hsP hsQ
      _ = -((∫ t, Rd t ∂m) - a * (∫ t, Re t ∂m)) := by ring
      _ = -(∫ t, Rd t - a * Re t ∂m) := congrArg Neg.neg (integral_sub_scaled (hi' hd) (hi' he) a).symm
      _ = _ := congrArg Neg.neg hright.symm
  obtain ⟨V, ⟨hVW, _, _, hE, _⟩, _⟩ :=
    FunctionSpaces.Internal.Evolution.AbstractEnergy.existsUnique_energy_path j
      (sourceMixedInclusion_injective p D.isOpen) (sourceMixedInclusion_dense p D.isOpen D.isBounded)
      hT p (hZ.sub (hY.const_smul a)) hk
      ((Internal.slab_pivot_memLp_top (P - a • Q)).ae_eq hjW.symm) hweak
  have hV : V = P - a • Q := FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT V _
    (hVW.symm.trans hjW)
  have henergy := hE (initialTime hT) (terminalTime hT) hT.le
  change P (initialTime hT) = 0 at hP₀
  change Q (initialTime hT) = 0 at hQ₀
  have hstart : (P - a • Q) (initialTime hT) = 0 := by
    change P (initialTime hT) - a • Q (initialTime hT) = 0
    rw [hP₀, hQ₀, smul_zero, sub_zero]
  have hVi : V (initialTime hT) = 0 :=
    (congrArg (fun X : HPath D.carrier b T => X (initialTime hT)) hV).trans hstart
  have hVt : V (terminalTime hT) = (P - a • Q) (terminalTime hT) :=
    congrArg (fun X : HPath D.carrier b T => X (terminalTime hT)) hV
  simpa only [hVi, hVt, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero,
    timeSliceMeasure_initialTime_terminalTime, k, Pi.sub_apply, Pi.smul_apply] using henergy

set_option maxHeartbeats 1500000 in
private theorem slab_pair_energy {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ} (hT : b < T) (a : ℝ)
    {u v f g : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (hu : HasZeroSlabSolution p A D hT u G f)
    (hv : HasZeroSlabSolution p A D hT v H g)
    (P Q : HPath D.carrier b T)
    (hP₀ : HasInitialTrace P hT.le 0) (hQ₀ : HasInitialTrace Q hT.le 0)
    (hP : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t))
    (hQ : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice v Q (Time.toClosed t))
    (huTop : MemLp u ∞ (volume.restrict (spaceTimeCylinder D.carrier b T)))
    (hvTop : MemLp v ∞ (volume.restrict (spaceTimeCylinder D.carrier b T))) :
    let S := spaceTimeCylinder D.carrier b T
    let B := fun z => inner ℝ (A z (G z) - a • A z (H z)) (G z - a • H z)
    let L := fun z => (f z - a * g z) * (u z - a * v z)
    IntegrableOn L S ∧ IntegrableOn B S ∧
      (1 / 2 : ℝ) * ‖(P - a • Q) (terminalTime hT)‖ ^ 2 + (∫ z in S, B z) =
        ∫ z in S, L z := by
  dsimp only
  let S := spaceTimeCylinder D.carrier b T
  let m := timeMeasure b T
  let μ := spatialMeasure D.carrier
  let η := volume.restrict (Ioo b T)
  let j := sourceMixedInclusion p D.isOpen
  let B := fun z => inner ℝ (A z (G z) - a • A z (H z)) (G z - a • H z)
  let L := fun z => (f z - a * g z) * (u z - a * v z)
  obtain ⟨Z, hZ, hZP, hZG⟩ := Internal.slab_mixed_profile p D hu.2.1 P.interior (Internal.slab_pivot_memLp_top P) hP
  obtain ⟨Y, hY, hYQ, hYH⟩ := Internal.slab_mixed_profile p D hv.2.1 Q.interior (Internal.slab_pivot_memLp_top Q) hQ
  obtain ⟨d, hd, hPd, hdu⟩ := Internal.slab_reaction_balance p (ν := ν) (Λ := Λ) D hu.1 hu.2.1 P.interior
    (Internal.slab_pivot_memLp_top P) hP
  obtain ⟨e, he, hQe, hev⟩ := Internal.slab_reaction_balance p (ν := ν) (Λ := Λ) D hv.1 hv.2.1 Q.interior
    (Internal.slab_pivot_memLp_top Q) hQ
  let W := fun t => Z t - a • Y t
  let k := fun t => d t - a • e t
  have henergy : (1 / 2 : ℝ) * ‖(P - a • Q) (terminalTime hT)‖ ^ 2 =
      ∫ t, k t (W t) ∂m :=
    slab_difference_pivot_energy p D hT a P Q hP₀ hQ₀ hZ hY hZP hYQ hd he hPd hQe
  have hmeasure : μ.prod η = volume.restrict S := Internal.slab_measure D.carrier b T
  have hG := Internal.slab_gradient_memLp p (ν := ν) (Λ := Λ) D hu.1 hu.2.1
  have hH := Internal.slab_gradient_memLp p (ν := ν) (Λ := Λ) D hv.1 hv.2.1
  have hfluxG := Internal.slab_flux_memLp p (ν := ν) (Λ := Λ) D hu.1 hu.2.1
  have hfluxH := Internal.slab_flux_memLp p (ν := ν) (Λ := Λ) D hv.1 hv.2.1
  have hBi : Integrable B (μ.prod η) :=
    Analysis.Internal.integrable_dual_inner p (hfluxG.sub (hfluxH.const_smul a)) (hG.sub (hH.const_smul a))
  have hfTop : MemLp f ∞ (μ.prod η) := hmeasure.symm ▸ hu.1.1.source_memLp
  have hgTop : MemLp g ∞ (μ.prod η) := hmeasure.symm ▸ hv.1.1.source_memLp
  have huTop' : MemLp u ∞ (μ.prod η) := hmeasure.symm ▸ huTop
  have hvTop' : MemLp v ∞ (μ.prod η) := hmeasure.symm ▸ hvTop
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hLi : Integrable L (μ.prod η) :=
    ((hfTop.sub (hgTop.const_smul a)).integrable le_top).mul_of_top_left (huTop'.sub (hvTop'.const_smul a))
  have hsigned : ∀ᵐ t ∂m, k t (W t) = ∫ x, L (x,t.val) - B (x,t.val) ∂μ := by
    filter_upwards [hdu, hev, hZG, hYH, hZP, hYQ, hP, hQ] with t hdt het hGt hHt hPt hQt hUt hVt
    let w := W t
    have huval : ((Z t).val.snd : Space n → ℝ) =ᵐ[μ] fun x => u (x,t.val) := by
      change ((j (Z t) : ValueLp D.carrier) : Space n → ℝ) =ᵐ[μ] _
      rw [hPt]
      exact hUt.symm
    have hvval : ((Y t).val.snd : Space n → ℝ) =ᵐ[μ] fun x => v (x,t.val) := by
      change ((j (Y t) : ValueLp D.carrier) : Space n → ℝ) =ᵐ[μ] _
      rw [hQt]
      exact hVt.symm
    have hwval : (w.val.snd : Space n → ℝ) =ᵐ[μ] fun x => u (x,t.val) - a * v (x,t.val) := by
      change (((Z t).val.snd - a • (Y t).val.snd : ValueLp D.carrier) : Space n → ℝ) =ᵐ[μ] _
      exact (Lp.coeFn_sub _ _).trans (huval.sub ((Lp.coeFn_smul a _).trans (hvval.const_smul a)))
    have hwgrad : (w.val.fst.val.snd : Space n → HilbertVec n) =ᵐ[μ]
        fun x => G (x,t.val) - a • H (x,t.val) := by
      change (((Z t).val.fst.val.snd - a • (Y t).val.fst.val.snd :
        Lp (HilbertVec n) p.q μ) : Space n → HilbertVec n) =ᵐ[μ] _
      exact (Lp.coeFn_sub _ _).trans (hGt.sub ((Lp.coeFn_smul a _).trans (hHt.const_smul a)))
    let fU := fun x => f (x,t.val) * w.val.snd x
    let fV := fun x => g (x,t.val) * w.val.snd x
    let BU := fun x => inner ℝ (A (x,t.val) (G (x,t.val))) (w.val.fst.val.snd x)
    let BV := fun x => inner ℝ (A (x,t.val) (H (x,t.val))) (w.val.fst.val.snd x)
    have hfi : Integrable fU μ := (hdt w).2.1
    have hgi : Integrable fV μ := (het w).2.1
    have hBU : Integrable BU μ := (hdt w).1
    have hBV : Integrable BV μ := (het w).1
    have hEq : (fun x => L (x,t.val) - B (x,t.val)) =ᵐ[μ]
        fun x => (fU x - BU x) - a * (fV x - BV x) := by
      filter_upwards [hwval, hwgrad] with x hx hg
      simp only [L, B, fU, fV, BU, BV, ← hx, ← hg, inner_sub_left, real_inner_smul_left]
      ring
    have hduw : d t w = (∫ x, fU x ∂μ) - (∫ x, BU x ∂μ) := (hdt w).2.2
    have hevw : e t w = (∫ x, fV x ∂μ) - (∫ x, BV x ∂μ) := (het w).2.2
    have hduw' := hduw.trans (integral_sub hfi hBU).symm
    have hevw' := hevw.trans (integral_sub hgi hBV).symm
    calc
      k t (W t) = d t w - a * e t w := by
        change (d t - a • e t) w = _
        rw [sub_apply, smul_apply, smul_eq_mul]
      _ = (∫ x, fU x - BU x ∂μ) - a * (∫ x, fV x - BV x ∂μ) :=
        congrArg₂ (fun s t : ℝ => s - a * t) hduw' hevw'
      _ = ∫ x, (fU x - BU x) - a * (fV x - BV x) ∂μ :=
        (integral_sub_scaled (hfi.sub hBU) (hgi.sub hBV) a).symm
      _ = _ := (integral_congr_ae hEq).symm
  have henergy' : (1 / 2 : ℝ) * ‖(P - a • Q) (terminalTime hT)‖ ^ 2 =
      (∫ z, L z ∂μ.prod η) - (∫ z, B z ∂μ.prod η) := calc
    _ = ∫ t, k t (W t) ∂m := henergy
    _ = ∫ t, (∫ x, L (x,t.val) - B (x,t.val) ∂μ) ∂m := integral_congr_ae hsigned
    _ = ∫ t, (∫ x, L (x,t) - B (x,t) ∂μ) ∂η :=
      FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := b) (T := T)
        (fun t => ∫ x, L (x,t) - B (x,t) ∂μ)
    _ = ∫ z, L z - B z ∂μ.prod η := (integral_prod_symm _ (hLi.sub hBi)).symm
    _ = _ := integral_sub hLi hBi
  have hLvol : Integrable L (volume.restrict S) := by rwa [← hmeasure]
  have hBvol : Integrable B (volume.restrict S) := by rwa [← hmeasure]
  have hchange := congrArg (fun ρ : Measure (Space n × ℝ) =>
    (∫ z, L z ∂ρ) - (∫ z, B z ∂ρ)) hmeasure
  exact ⟨hLvol, hBvol, eq_sub_iff_add_eq.mp (henergy'.trans hchange)⟩

private theorem height_young (p : Exponent) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a X Y : ℝ, 0 ≤ a → 0 ≤ X → 0 ≤ Y →
      a * (Λ * Y ^ (p.val - 1) * X + Λ * X ^ (p.val - 1) * Y) ≤
        (ν / 2) * X ^ p.val + C * (a ^ p.val + a ^ p.conjugate) * Y ^ p.val := by
  let q := p.conjugate
  have hc : p.val.HolderConjugate q := Real.HolderConjugate.conjExponent p.one_lt
  have hq₀ : 0 < q := hc.symm.pos
  have hp₀ : 0 < p.val := p.pos
  let C₁ := (p.val * (ν / 4)) ^ (-q / p.val) / q * Λ ^ q
  let C₂ := (q * (ν / 4)) ^ (-p.val / q) / p.val * Λ ^ p.val
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁ + C₂ + 1, by positivity, ?_⟩
  intro a X Y ha hX hY
  have hq : (p.val - 1) * q = p.val := by
    change (p.val - 1) * (p.val / (p.val - 1)) = p.val
    field_simp [sub_ne_zero.mpr p.one_lt.ne']
  have h1 := Analysis.Internal.young_epsilon_reciprocal_power p.val q (ν / 4)
    X (Λ * a * Y ^ (p.val - 1)) hc (by positivity) hX
    (mul_nonneg (mul_nonneg hΛ.le ha) (Real.rpow_nonneg hY _))
  have h2 := Analysis.Internal.young_epsilon_reciprocal_power q p.val (ν / 4)
    (X ^ (p.val - 1)) (Λ * a * Y) hc.symm (by positivity) (Real.rpow_nonneg hX _)
    (mul_nonneg (mul_nonneg hΛ.le ha) hY)
  rw [Real.mul_rpow (mul_nonneg hΛ.le ha) (Real.rpow_nonneg hY _),
    Real.mul_rpow hΛ.le ha, ← Real.rpow_mul hY, hq] at h1
  rw [← Real.rpow_mul hX, hq, Real.mul_rpow (mul_nonneg hΛ.le ha) hY,
    Real.mul_rpow hΛ.le ha] at h2
  have h1' : a * (Λ * Y ^ (p.val - 1) * X) ≤
      (ν / 4) * X ^ p.val + C₁ * a ^ q * Y ^ p.val := by
    dsimp only [C₁]
    convert h1 using 1 <;> ring
  have h2' : a * (Λ * X ^ (p.val - 1) * Y) ≤
      (ν / 4) * X ^ p.val + C₂ * a ^ p.val * Y ^ p.val := by
    dsimp only [C₂]
    convert h2 using 1 <;> ring
  have hb : (C₁ * a ^ q + C₂ * a ^ p.val) * Y ^ p.val ≤
      (C₁ + C₂ + 1) * (a ^ p.val + a ^ q) * Y ^ p.val := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY _)
    have hA := Real.rpow_nonneg ha p.val
    have hB := Real.rpow_nonneg ha q
    linarith only [mul_nonneg hC₁ hA, mul_nonneg hC₂ hB, hA, hB]
  linarith only [h1', h2', hb]

private theorem penalty_cross_work {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : ReferenceDomain n} {b T : ℝ} (hT : b < T)
    {C a M : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hYoung : ∀ a X Y : ℝ, 0 ≤ a → 0 ≤ X → 0 ≤ Y →
      a * (Λ * Y ^ (p.val - 1) * X + Λ * X ^ (p.val - 1) * Y) ≤
        (ν / 2) * X ^ p.val + C * (a ^ p.val + a ^ p.conjugate) * Y ^ p.val)
    (ψ : Space n × ℝ → ℝ) (k : PositiveIndex)
    {u v : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    (hu : HasZeroSlabSolution p A D hT u G (penaltySource k (fun z => a * ψ z) u))
    (hv : HasZeroSlabSolution p A D hT v H (penaltySource k ψ v))
    (P Q : HPath D.carrier b T)
    (hP₀ : HasInitialTrace P hT.le 0) (hQ₀ : HasInitialTrace Q hT.le 0)
    (hP : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed t))
    (hQ : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice v Q (Time.toClosed t))
    (huTop : MemLp u ∞ (volume.restrict (spaceTimeCylinder D.carrier b T)))
    (hvTop : MemLp v ∞ (volume.restrict (spaceTimeCylinder D.carrier b T)))
    (hE₁ : (1 / 2 : ℝ) * ‖Q (terminalTime hT)‖ ^ 2 +
      ν * gradientEnergy p (spaceTimeCylinder D.carrier b T) H ≤ M) :
    IntegrableOn (fun z => penaltySource k (fun z => a * ψ z) u z * u z)
      (spaceTimeCylinder D.carrier b T) ∧
    (∫ z in spaceTimeCylinder D.carrier b T, penaltySource k (fun z => a * ψ z) u z * u z) ≤
      ((2 + 2 * Λ / ν) * C / ν * (a ^ p.val + a ^ p.conjugate) + 2 * a ^ (2 : ℕ)) * M := by
  let S := spaceTimeCylinder D.carrier b T
  let f := penaltySource k (fun z => a * ψ z) u
  let g := penaltySource k ψ v
  let E := gradientEnergy p S G
  let E₁ := gradientEnergy p S H
  let U := (1 / 2 : ℝ) * ‖P (terminalTime hT)‖ ^ 2
  let V := (1 / 2 : ℝ) * ‖Q (terminalTime hT)‖ ^ 2
  let W := (1 / 2 : ℝ) * ‖(P - a • Q) (terminalTime hT)‖ ^ 2
  let F := C * (a ^ p.val + a ^ p.conjugate)
  let B := fun z => inner ℝ (A z (G z) - a • A z (H z)) (G z - a • H z)
  have hν := IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hΛ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  obtain ⟨hLi, hBi, hpair⟩ := slab_pair_energy p (ν := ν) (Λ := Λ) A D hT a hu hv P Q hP₀ hQ₀ hP hQ huTop hvTop
  obtain ⟨hLself, hBself, hself⟩ := slab_pair_energy p (ν := ν) (Λ := Λ) A D hT 0 hu hv P Q hP₀ hQ₀ hP hQ huTop hvTop
  simp only [zero_smul, sub_zero, zero_mul] at hLself hBself hself
  refine ⟨hLself, ?_⟩
  have hG := Internal.slab_gradient_memLp p (ν := ν) (Λ := Λ) D hu.1 hu.2.1
  have hH := Internal.slab_gradient_memLp p (ν := ν) (Λ := Λ) D hv.1 hv.2.1
  rw [Internal.slab_measure] at hG hH
  have hGi : IntegrableOn (fun z => ‖G z‖ ^ p.val) S := by
    change Integrable (fun z => ‖G z‖ ^ p.val) _
    simpa only [p.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hHi : IntegrableOn (fun z => ‖H z‖ ^ p.val) S := by
    change Integrable (fun z => ‖H z‖ ^ p.val) _
    simpa only [p.q_toReal] using hH.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hE : 0 ≤ E := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hEpos : 0 ≤ E₁ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hwork : (∫ z in S, (f z - a * g z) * (u z - a * v z)) ≤ 0 := by
    apply integral_nonpos
    intro z
    have hmono : Antitone (fun s : ℝ => (k.val : ℝ) * max (a * ψ z - s) 0) := fun _ _ hst =>
      mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left hst _) le_rfl) (Nat.cast_nonneg _)
    have hf : a * g z = (k.val : ℝ) * max (a * ψ z - a * v z) 0 := by
      change a * ((k.val : ℝ) * max (ψ z - v z) 0) = _
      rw [mul_left_comm a, mul_max_of_nonneg _ _ ha.le, mul_sub, mul_zero]
    change (f z - a * g z) * (u z - a * v z) ≤ 0
    rw [hf]
    change (((k.val : ℝ) * max (a * ψ z - u z) 0) -
      ((k.val : ℝ) * max (a * ψ z - a * v z) 0)) * (u z - a * v z) ≤ 0
    rcases le_total (u z) (a * v z) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmono h)) (sub_nonpos.mpr h)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmono h)) (sub_nonneg.mpr h)
  have hco := ae_mono (μ := volume.restrict S) Measure.restrict_le_self
    (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hgrowth := ae_mono (μ := volume.restrict S) Measure.restrict_le_self
    (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hcross : (ν / 2) * E - F * E₁ ≤ ∫ z in S, B z := by
    change (ν / 2) * (∫ z in S, ‖G z‖ ^ p.val) - F * (∫ z in S, ‖H z‖ ^ p.val) ≤ _
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hGi.const_mul (ν / 2)) (hHi.const_mul F)]
    apply integral_mono_ae ((hGi.const_mul (ν / 2)).sub (hHi.const_mul F)) hBi
    filter_upwards [hco, hgrowth] with z hc hg
    have hbound (ξ ζ : HilbertVec n) : inner ℝ (A z ξ) ζ ≤ Λ * ‖ξ‖ ^ (p.val - 1) * ‖ζ‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg ξ) (norm_nonneg _))
    have hY := hYoung a ‖G z‖ ‖H z‖ ha.le (norm_nonneg _) (norm_nonneg _)
    have h11 := mul_nonneg (sq_nonneg a) ((mul_nonneg hν.le (Real.rpow_nonneg (norm_nonneg (H z)) _)).trans (hc (H z)))
    have h01 := mul_le_mul_of_nonneg_left (hbound (G z) (H z)) ha.le
    have h10 := mul_le_mul_of_nonneg_left (hbound (H z) (G z)) ha.le
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    change _ - (C * (a ^ p.val + a ^ p.conjugate)) * _ ≤ _
    linarith only [hc (G z), h11, h01, h10, hY]
  have hflux : (∫ z in S, inner ℝ (A z (G z)) (G z)) ≤ Λ * E := by
    change _ ≤ Λ * (∫ z in S, ‖G z‖ ^ p.val)
    rw [← integral_const_mul]
    apply integral_mono_ae hBself (hGi.const_mul Λ)
    filter_upwards [hgrowth] with z hz
    refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (hz (G z)) (norm_nonneg _)).trans_eq ?_)
    have hp : 0 ≤ p.val - 1 := sub_nonneg.mpr p.one_lt.le
    have hexp : p.val - 1 + 1 = p.val := sub_add_cancel _ _
    rw [← hexp, Real.rpow_add_of_nonneg (norm_nonneg _) hp zero_le_one,
      Real.rpow_one, mul_assoc]
    simp only [hexp]
  have hterminal : U ≤ 2 * W + 2 * a ^ (2 : ℕ) * V := by
    let x := P (terminalTime hT)
    let y := Q (terminalTime hT)
    have h := norm_add_le (x - a • y) (a • y)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg ha.le] at h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    have haux := sq_nonneg (‖x - a • y‖ - a * ‖y‖)
    change (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤
      2 * ((1 / 2 : ℝ) * ‖x - a • y‖ ^ 2) + 2 * a ^ (2 : ℕ) * ((1 / 2 : ℝ) * ‖y‖ ^ 2)
    linarith only [hsq, haux]
  change W + (∫ z in S, B z) = ∫ z in S, (f z - a * g z) * (u z - a * v z) at hpair
  change U + (∫ z in S, inner ℝ (A z (G z)) (G z)) = ∫ z in S, f z * u z at hself
  change V + ν * E₁ ≤ M at hE₁
  have hsmall : W + (ν / 2) * E ≤ F * E₁ := by linarith only [hpair, hwork, hcross]
  have hEM : E₁ ≤ M / ν := (le_div_iff₀ hν).mpr (by linarith only [hE₁, hV])
  have hW' : W ≤ F * (M / ν) := (by linarith only [hsmall, mul_nonneg (by positivity : 0 ≤ ν / 2) hE] :
    W ≤ F * E₁).trans (mul_le_mul_of_nonneg_left hEM hF)
  have hE' : E ≤ (2 / ν) * (F * (M / ν)) := by
    have hh : (ν / 2) * E ≤ F * (M / ν) :=
      (by linarith only [hsmall, hW] : (ν / 2) * E ≤ F * E₁).trans (mul_le_mul_of_nonneg_left hEM hF)
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    linarith only [hh]
  have hV' : V ≤ M := by linarith only [hE₁, mul_nonneg hν.le hEpos]
  change (∫ z in S, f z * u z) ≤ _
  calc
    _ ≤ 2 * W + 2 * a ^ (2 : ℕ) * V + Λ * E := by linarith only [hself, hflux, hterminal]
    _ ≤ 2 * (F * (M / ν)) + 2 * a ^ (2 : ℕ) * M + Λ * ((2 / ν) * (F * (M / ν))) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hW' (by norm_num))
        (mul_le_mul_of_nonneg_left hV' (by positivity))) (mul_le_mul_of_nonneg_left hE' hΛ.le)
    _ = _ := by dsimp only [F]; ring

private theorem penalty_high_mass {n : ℕ} (Q : ReferenceCylinder n) (k : PositiveIndex)
    (ψ u : Space n × ℝ → ℝ) (hψ : tsupport ψ ⊆ cylinder Q)
    (hu : ContinuousOn u (continuation Q.domain Q.bottom))
    (hu₀ : ∀ z ∈ continuation Q.domain Q.bottom, 0 ≤ u z)
    (r : ℝ) (hr : 0 < r)
    (hwork : IntegrableOn (fun z => penaltySource k ψ u z * u z)
      (spaceTimeCylinder Q.domain.carrier Q.bottom (Q.top + 1))) :
    ENNReal.ofReal r * penaltyMeasure Q (penaltySource k ψ u)
      (Subtype.val ⁻¹' {z | r < u z}) ≤
      ENNReal.ofReal (∫ z in spaceTimeCylinder Q.domain.carrier Q.bottom (Q.top + 1),
        penaltySource k ψ u z * u z) := by
  let Ω := continuation Q.domain Q.bottom
  let S := spaceTimeCylinder Q.domain.carrier Q.bottom (Q.top + 1)
  let f := penaltySource k ψ u
  let L : Space n × ℝ → ℝ := fun z => f z * u z
  let ρ : Measure Ω := volume.comap Subtype.val
  let V : Set Ω := Subtype.val ⁻¹' {z | r < u z}
  have hΩ : IsOpen Ω := isOpen_continuation _ _
  have hS : MeasurableSet S := (Q.domain.isOpen.prod isOpen_Ioo).measurableSet
  have hSΩ : S ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hVS : MeasurableSet V := (isOpen_Ioi.preimage (continuousOn_iff_continuous_domRestrict.mp hu)).measurableSet
  have hf₀ (z : Space n × ℝ) : 0 ≤ f z :=
    mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _)
  have hfzero (z : Space n × ℝ) (hz : z ∈ Ω) (hzS : z ∉ S) : f z = 0 := by
    have hzψ : z ∉ tsupport ψ := fun hzψ => hzS
      ⟨(hψ hzψ).1, (hψ hzψ).2.1, (hψ hzψ).2.2.trans (lt_add_one _)⟩
    simp [f, penaltySource, image_eq_zero_of_notMem_tsupport hzψ, hu₀ z hz]
  have hInd : Ω.indicator L = S.indicator L := by
    funext z
    by_cases hzS : z ∈ S
    · simp [Set.indicator_of_mem hzS, Set.indicator_of_mem (hSΩ hzS)]
    · by_cases hz : z ∈ Ω
      · simp [Set.indicator_of_notMem hzS, Set.indicator_of_mem hz, L, hfzero z hz hzS]
      · simp [Set.indicator_of_notMem hzS, Set.indicator_of_notMem hz]
  have hLi : IntegrableOn L Ω := by
    rw [← integrable_indicator_iff hΩ.measurableSet, hInd, integrable_indicator_iff hS]
    exact hwork
  have hLint : Integrable (fun z : Ω => L z.val) ρ :=
    (integrableOn_iff_comap_subtypeVal hΩ.measurableSet).mp hLi
  have hLcongr : (∫ z : Ω, L z.val ∂ρ) = ∫ z in S, L z := by
    rw [integral_subtype_comap hΩ.measurableSet L, ← integral_indicator hΩ.measurableSet,
      hInd, integral_indicator hS]
  change ENNReal.ofReal r * (ρ.withDensity (fun z : Ω => ENNReal.ofReal (f z.val))) V ≤
    ENNReal.ofReal (∫ z in S, L z)
  rw [← hLcongr, ofReal_integral_eq_lintegral_ofReal hLint
    (Eventually.of_forall fun z => mul_nonneg (hf₀ z.val) (hu₀ z.val z.property)),
    withDensity_apply _ hVS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ z in V, ENNReal.ofReal (L z.val) ∂ρ := by
      apply setLIntegral_mono' hVS
      intro z hz
      change r < u z.val at hz
      rw [← ENNReal.ofReal_mul hr.le]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right hz.le (hf₀ z.val)).trans_eq (mul_comm _ _))
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

private def multiplyObstacle {n : ℕ} {D : ReferenceDomain n} {b : ℝ}
    (ψ : ObstacleDatum D b) (a : ℝ) (ha : 0 < a) : ObstacleDatum D b where
  function z := a * ψ.function z
  nonneg z := mul_nonneg ha.le (ψ.nonneg z)
  bounded := by
    obtain ⟨m, hm⟩ := ψ.bounded
    exact ⟨a * m, by rintro _ ⟨z, rfl⟩; exact mul_le_mul_of_nonneg_left (hm ⟨z, rfl⟩) ha.le⟩
  compactSupport := by
    have he : Function.support (fun z => a * ψ.function z) = Function.support ψ.function := by
      ext z
      simp [Function.mem_support, ha.ne']
    change IsCompact (closure (Function.support (fun z => a * ψ.function z)))
    rw [he]
    exact ψ.compactSupport
  support_subset := by
    apply (closure_mono ?_).trans ψ.support_subset
    intro z hz hzero
    exact hz (mul_eq_zero_of_right _ hzero)

private theorem height_work_to_mass (p : Exponent) (hp : 2 < p.val)
    {c h M m W : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hh₁ : h ≤ 1) (hM : 0 ≤ M)
    (hm : (h / 4) * m ≤ W)
    (hW : W ≤ (c * ((2 * h) ^ p.val + (2 * h) ^ p.conjugate) + 2 * (2 * h) ^ (2 : ℕ)) * M) :
    m ≤ (4 * (c * ((2 : ℝ) ^ p.val + (2 : ℝ) ^ p.conjugate) + 8)) *
      (h ^ (p.val - 1) + h ^ (1 / (p.val - 1))) * M := by
  let q := p.conjugate
  have hqp : q - 1 = 1 / (p.val - 1) := by
    change p.val / (p.val - 1) - 1 = _
    field_simp [sub_ne_zero.mpr p.one_lt.ne']; ring
  have hq : q ≤ 2 := by
    change p.val / (p.val - 1) ≤ 2
    exact (div_le_iff₀ (by linarith : 0 < p.val - 1)).mpr (by linarith)
  have hsq : h ^ (2 : ℕ) ≤ h ^ q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh₁ (by exact_mod_cast hq)
  have hP : h ^ p.val = h * h ^ (p.val - 1) := by
    calc
      h ^ p.val = h ^ ((1 : ℝ) + (p.val - 1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hh, Real.rpow_one]
  have hQ : h ^ q = h * h ^ (1 / (p.val - 1)) := by
    calc
      h ^ q = h ^ ((1 : ℝ) + 1 / (p.val - 1)) := by congr 1; linarith only [hqp]
      _ = _ := by rw [Real.rpow_add hh, Real.rpow_one]
  change _ ≤ (4 * (c * ((2 : ℝ) ^ p.val + (2 : ℝ) ^ q) + 8)) * _ * M
  have hW' : W ≤ (c * ((2 : ℝ) ^ p.val * h ^ p.val + (2 : ℝ) ^ q * h ^ q) +
      8 * h ^ (2 : ℕ)) * M := by
    change _ ≤ (c * ((2 * h) ^ p.val + (2 * h) ^ q) + 2 * (2 * h) ^ (2 : ℕ)) * M at hW
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hh.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hh.le] at hW
    convert hW using 1; ring
  have hb : (c * ((2 : ℝ) ^ p.val * h ^ p.val + (2 : ℝ) ^ q * h ^ q) +
      8 * h ^ (2 : ℕ)) * M ≤
      (c * ((2 : ℝ) ^ p.val + (2 : ℝ) ^ q) + 8) * (h ^ p.val + h ^ q) * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    have hp₀ := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p.val))
      (Real.rpow_nonneg hh.le q)
    have hq₀ := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q))
      (Real.rpow_nonneg hh.le p.val)
    linarith only [hp₀, hq₀, hsq, Real.rpow_nonneg hh.le p.val]
  have hbound := hm.trans (hW'.trans hb)
  rw [hP, hQ] at hbound
  apply le_of_mul_le_mul_left _ (show 0 < h / 4 by positivity)
  convert hbound using 1; ring

set_option maxHeartbeats 1500000 in
/-- Uniform height comparison from the two finite-horizon penalty equations. -/
theorem _root_.PParabolic.Coefficient.Internal.unitHeightCapacityUpper {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        ∀ (d : PParabolic.Coefficient.CapacityDatum n), d.height ≤ 1 →
          PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d ≤
            C₁ * (d.height ^ (p.val - 1) + d.height ^ (1 / (p.val - 1))) *
              PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A
                ({ d with height := 1, height_pos := zero_lt_one }) := by
  by_cases hstruct : 0 < ν ∧ 0 < Λ
  · obtain ⟨C, hC, hY⟩ := height_young p hstruct.1 hstruct.2
    let c := (2 + 2 * Λ / ν) * C / ν
    have hc : 0 ≤ c := by obtain ⟨hν, hΛ⟩ := hstruct; dsimp [c]; positivity
    let C₁ := 4 * (c * ((2 : ℝ) ^ p.val + (2 : ℝ) ^ p.conjugate) + 8)
    have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
    refine ⟨C₁, hC₁, ?_⟩
    intro A _ d dh
    let d₁ : CapacityDatum n := { d with height := 1, height_pos := zero_lt_one }
    let h := d.height
    let a := 2 * h
    let ε := h / 2
    have hh : 0 < h := d.height_pos
    have ha : 0 < a := by dsimp [a]; positivity
    have hε : 0 < ε := by dsimp [ε]; positivity
    let Q := d.toReferenceCylinder
    let Ω := continuation Q.domain Q.bottom
    let T := Q.top + 1
    let S := spaceTimeCylinder Q.domain.carrier Q.bottom T
    have hT : Q.bottom < T := Q.bottom_lt_top.trans (lt_add_one _)
    have hSΩ : S ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
    have hΩ : IsOpen Ω := isOpen_continuation _ _
    have hKΩ : d.compactSet ⊆ Ω := d.subset.trans (cylinder_subset_continuation _)
    let cap := Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A
    obtain ⟨μ, w, hw, hμ, _, _, hm⟩ := ((parabolicCapacity_characterization hn p (Or.inr hp)
      ν Λ ν₁ A d (cap d)).mpr rfl).2.2
    obtain ⟨ψ, N, hfamily, hsmooth, _⟩ := generalOuterObstacles d₁
    let D (j : ℕ) : CapacityDatum n :=
      { d₁ with
        compactSet := N j
        isCompact := (hfamily.2.2.1 j).1
        subset := (hfamily.2.2.1 j).2.2.1 }
    have hDj : Tendsto (fun j => cap (D j)) atTop (𝓝 (cap d₁)) :=
      (decreasingCompactCapacity hn p (Or.inr hp) ν Λ ν₁ A D d₁
        (fun _ => ⟨rfl, rfl⟩) hfamily.1 hfamily.2.1.symm).2
    change cap d ≤ C₁ * (h ^ (p.val - 1) + h ^ (1 / (p.val - 1))) * cap d₁
    apply ge_of_tendsto (hDj.const_mul (C₁ * (h ^ (p.val - 1) + h ^ (1 / (p.val - 1)))))
    apply Eventually.of_forall
    intro j
    let φ := ψ j
    let φa := multiplyObstacle φ a ha
    have hφ : Continuous φ.function := (hsmooth j).1.continuous
    have hφa : Continuous φa.function := continuous_const.mul hφ
    have hφbound (z : Space n × ℝ) : φ.function z ≤ 1 := ((hfamily.2.2.1 j).2.2.2.2 z).1
    have hφplateau (z : Space n × ℝ) (hz : z ∈ d.compactSet) : φ.function z = 1 :=
      ((hfamily.2.2.1 j).2.2.2.2 z).2 hz
    have hφN : tsupport φ.function ⊆ N j := (hfamily.2.2.1 j).2.2.2.1
    have hφQ : tsupport φ.function ⊆ cylinder Q := hφN.trans (D j).subset
    have hφas : Function.support φa.function ⊆ Function.support φ.function := by
      intro z hz hzero
      exact hz (mul_eq_zero_of_right _ hzero)
    have hφaQ : tsupport φa.function ⊆ cylinder Q := (closure_mono hφas).trans hφQ
    have hφabound (z : Space n × ℝ) : φa.function z ≤ a := by
      exact (mul_le_mul_of_nonneg_left (hφbound z) ha.le).trans_eq (mul_one a)
    obtain ⟨Pa⟩ := Internal.exists_capacityObstacleApproximation hn p (Or.inr hp) ν Λ ν₁ A Q
      a ha φa hφa hφabound hφaQ
    obtain ⟨P₁⟩ := Internal.exists_capacityObstacleApproximation hn p (Or.inr hp) ν Λ ν₁ A Q
      1 zero_lt_one φ hφ hφbound hφQ
    have hlarge : ∀ᶠ k in atTop, ∀ z ∈ d.compactSet, h + ε < Pa.penalty k z := by
      have huni := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact d.isCompact).mp
        (Pa.locallyUniform.mono hKΩ)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni ε hε] with k hk z hz
      have habs := abs_lt.mp (by simpa only [Real.dist_eq] using hk z hz)
      have hdom := le_balayage_of_continuousOn p A φa hφa.continuousOn ⟨z, hKΩ hz⟩
      rw [← Pa.identifies ⟨z, hKΩ hz⟩] at hdom
      have hheight : a ≤ Pa.potential z := by
        apply EReal.coe_le_coe_iff.mp
        simpa only [φa, multiplyObstacle, hφplateau z hz, mul_one] using hdom
      dsimp [a, ε] at hheight habs ⊢
      linarith only [hheight, habs.2]
    obtain ⟨k, hk⟩ := hlarge.exists
    let u := Pa.penalty k
    let v := P₁.penalty k
    let H := P₁.penaltyGradient k
    let f := penaltySource k φa.function u
    let V := Ω ∩ {z | h + ε < u z}
    have hV : IsOpen V := (Pa.penaltyContinuous k).isOpen_inter_preimage hΩ isOpen_Ioi
    have hKV : d.compactSet ⊆ V := fun z hz => ⟨hKΩ hz, hk z hz⟩
    have hu := Pa.penaltyRay k
    have hv := P₁.penaltyRay k
    have hslabU := hu T hT
    have hslabV := hv T hT
    obtain ⟨P, hP₀, hP⟩ := hslabU.2.2
    obtain ⟨R, hR₀, hR⟩ := hslabV.2.2
    let : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.mpr (Q.domain.isBounded.prod (Metric.isBounded_Ioo _ _)).measure_lt_top.ne
    have hTop {s : Space n × ℝ → ℝ} {M : ℝ}
        (hcont : ContinuousOn s Ω) (hbound : ∀ z ∈ Ω, s z ∈ Icc 0 M) :
        MemLp s ∞ (volume.restrict S) :=
      MemLp.of_bound ((hcont.mono hSΩ).aestronglyMeasurable
        (Q.domain.isOpen.prod isOpen_Ioo).measurableSet) M
        ((ae_restrict_mem (Q.domain.isOpen.prod isOpen_Ioo).measurableSet).mono fun z hz =>
          (Real.norm_of_nonneg (hbound z (hSΩ hz)).1).trans_le (hbound z (hSΩ hz)).2)
    have hM : 0 ≤ cap (D j) :=
      ((parabolicCapacity_characterization hn p (Or.inr hp) ν Λ ν₁ A (D j) _).mpr rfl).1.1
    have hmono := capacityMonoSet hn p (Or.inr hp) ν Λ ν₁ A
      ⟨Q, 1, tsupport φ.function, zero_lt_one, φ.compactSupport, hφQ⟩ (D j) rfl rfl hφN
    have hmass := (penaltyCapacityAdmissibility hn p (Or.inr hp) ν Λ ν₁ A Q 1 zero_le_one
      φ hφ hφbound hφQ zero_lt_one k v H hv (P₁.closedZero k)).2.trans hmono
    have hE := penaltyFiniteEnergy hn p (Or.inr hp) ν Λ ν₁ A Q 1 zero_le_one φ hφ hφbound hφQ
      zero_lt_one k v H hv T hT R hR
    have hE₁ := hE.trans (by simpa only [one_mul] using hmass)
    obtain ⟨hint, hwork⟩ := penalty_cross_work p (ν := ν) (Λ := Λ) A hT hC ha hY φ.function k
      hslabU hslabV P R hP₀ hR₀ hP hR (hTop (Pa.penaltyContinuous k) (Pa.penaltyBounded k))
      (hTop (P₁.penaltyContinuous k) (P₁.penaltyBounded k)) hE₁
    obtain ⟨hcont, hb, hs⟩ := Pa.closedZero k T hT
    have hη := admissible_mass_le_upper_reaction hn p (Or.inr hp) ν Λ ν₁ A a h
      Q.domain.carrier Q.domain.isOpen Q.domain.isBounded.isCompact_closure Q.bottom Q.top ε hε
      (Pa.penaltyRiesz k) hμ (Pa.penaltyContinuous k) hcont hb hs (Pa.penaltyBounded k)
      (fun z hz => (hw ⟨z, hz⟩).2) d.compactSet V d.isCompact d.subset hV hKV inter_subset_left
      (fun z hz => (add_le_add_left ((hw ⟨z, hz.1⟩).2.2) ε).trans (show h + ε ≤ u z from hz.2.le))
    have hr : ε / 2 = h / 4 := by dsimp [ε]; ring
    have hm' : ENNReal.ofReal (cap d) = μ (Subtype.val ⁻¹' d.compactSet : Set Ω) := hm
    have hη' : ENNReal.ofReal ((h / 4) * cap d) ≤ ENNReal.ofReal (∫ z in S, f z * u z) := calc
      _ = ENNReal.ofReal ((ε / 2) * cap d) :=
        congrArg (fun t : ℝ => ENNReal.ofReal (t * cap d)) hr.symm
      _ = ENNReal.ofReal (ε / 2) * μ (Subtype.val ⁻¹' d.compactSet : Set Ω) :=
        (ENNReal.ofReal_mul (by positivity)).trans (congrArg (ENNReal.ofReal (ε / 2) * ·) hm')
      _ ≤ _ := (mul_le_mul_right hη (ENNReal.ofReal (ε / 2))).trans
        (penalty_high_mass Q k φa.function u hφaQ (Pa.penaltyContinuous k)
          (fun z hz => (Pa.penaltyBounded k z hz).1) (ε / 2) (by positivity) hint)
    have hwork₀ : 0 ≤ ∫ z in S, f z * u z := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (Q.domain.isOpen.prod isOpen_Ioo).measurableSet] with z hz
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _))
        (Pa.penaltyBounded k z (hSΩ hz)).1
    have hms := (ENNReal.ofReal_le_ofReal_iff hwork₀).mp hη'
    exact height_work_to_mass p hp hc hh dh hM hms hwork
  · refine ⟨1, zero_lt_one, ?_⟩
    intro A _
    exact (hstruct ⟨IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A),
      IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)⟩).elim

end HeightComparison

set_option linter.unusedVariables false in
/-- Normalize both heights in one coefficient field and apply the unit-height estimate. -/
theorem _root_.PParabolic.Coefficient.Internal.heightCapacityCommonNormalization {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        ∀ (d : PParabolic.Coefficient.CapacityDatum n) {h : ℝ} (hh : 0 < h) (hha : h ≤ d.height),
          PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A
            ({ d with height := h, height_pos := hh }) ≤
            C₁ * ((h / d.height) ^ (p.val - 1) + (h / d.height) ^ (1 / (p.val - 1))) *
              PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d := by
  obtain ⟨C₁, hC₁, hunit⟩ := unitHeightCapacityUpper hn p hp ν Λ ν₁
  refine ⟨C₁, hC₁, ?_⟩
  intro A _ d h hh hha
  have hs : 0 < d.height ^ (2 - p.val) := Real.rpow_pos_of_pos d.height_pos _
  let B := rescaledOperator p A (0, d.bottom) 1 d.height zero_lt_one d.height_pos
  obtain ⟨hB, hscale⟩ := heightCapacityScaling hn p hp ν Λ ν₁ A d hh hha
  obtain ⟨hsmall, hbase⟩ := hscale hs
  let e := ({ d with height := h, height_pos := hh } : CapacityDatum n).affinePreimage
    (0, d.bottom) zero_lt_one d.height_pos hs
  have he : e.height = h / d.height := rfl
  have he₁ : ({ e with height := 1, height_pos := zero_lt_one } : CapacityDatum n) =
      d.affinePreimage (0, d.bottom) zero_lt_one d.height_pos hs := by
    dsimp only [e, CapacityDatum.affinePreimage]
    congr 1
    exact (div_self d.height_pos.ne').symm
  have hratio : e.height ≤ 1 := (div_le_one d.height_pos).2 hha
  have hupper := @hunit B hB e hratio
  rw [he, he₁] at hupper
  rw [hsmall, hbase]
  exact (mul_le_mul_of_nonneg_left hupper d.height_pos.le).trans_eq (mul_left_comm _ _ _)

set_option linter.unusedVariables false in
/-- Compare two heights on the same finite reference, with constants uniform in the field. -/
theorem _root_.PParabolic.Coefficient.Internal.heightCapacityFiniteReference {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        ∀ (d : PParabolic.Coefficient.CapacityDatum n) {h : ℝ} (hh : 0 < h) (hha : h ≤ d.height),
          PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A
            ({ d with height := h, height_pos := hh }) ≤
            C₁ * ((h / d.height) ^ (p.val - 1) + (h / d.height) ^ (1 / (p.val - 1))) *
              PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d ∧
          C₁ * ((h / d.height) ^ (p.val - 1) + (h / d.height) ^ (1 / (p.val - 1))) *
              PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d ≤
            C₂ * (h / d.height) ^ (1 / (p.val - 1)) *
              PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d := by
  obtain ⟨C₁, hC₁, hupper⟩ := heightCapacityCommonNormalization hn p hp ν Λ ν₁
  have hp₁ : 1 ≤ p.val - 1 := by linarith only [hp]
  have hExponent : 1 / (p.val - 1) ≤ p.val - 1 :=
    (by simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hp₁ :
      1 / (p.val - 1) ≤ 1).trans hp₁
  refine ⟨C₁, 2 * C₁, hC₁, mul_pos two_pos hC₁, ?_⟩
  intro A _ d h hh hha
  refine ⟨hupper A d hh hha, ?_⟩
  have hPower := Real.rpow_le_rpow_of_exponent_ge (div_pos hh d.height_pos)
    ((div_le_one d.height_pos).2 hha) hExponent
  have hSum := (add_le_add hPower le_rfl).trans_eq (two_mul _).symm
  have hcap : 0 ≤ PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d :=
    ((parabolicCapacity_characterization hn p (Or.inr hp) ν Λ ν₁ A d _).mpr rfl).1.1
  calc
    _ ≤ C₁ * (2 * (h / d.height) ^ (1 / (p.val - 1))) *
        PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hC₁.le) hcap
    _ = _ := by rw [← mul_assoc C₁ 2, mul_comm C₁ 2]


section CompactEnergy

open FunctionSpaces.Evolution
open PParabolic.Coefficient.Internal

/-- Convert a finite extended gradient budget into the real energy of the same field. -/
private theorem gradient_energy_of_lintegral_le {n : ℕ} (p : Exponent)
    {U : Set (Space n × ℝ)} {G : Space n × ℝ → HilbertVec n}
    (hG : AEStronglyMeasurable G (volume.restrict U)) {B : ℝ} (hB : 0 ≤ B)
    (hE : (∫⁻ z in U, ENNReal.ofReal (‖G z‖ ^ p.val)) ≤ ENNReal.ofReal B) :
    IntegrableOn (fun z => ‖G z‖ ^ p.val) U ∧ gradientEnergy p U G ≤ B := by
  have h₀ : ∀ᵐ z ∂volume.restrict U, 0 ≤ ‖G z‖ ^ p.val :=
    Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hi := Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top
    (hG.norm.aemeasurable.pow_const p.val).aestronglyMeasurable h₀
    (hE.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀] at hE
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hB).mp hE⟩

/-- Drop the nonnegative terminal energy in the signed penalty estimate and
exhaust the continuation by the finite horizons of this same penalty ray. -/
private theorem cylinder_penalty_ray_budget {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 < a) (ψ : ObstacleDatum Q.domain Q.bottom)
    (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a)
    (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G) :
    IntegrableOn (fun z => ‖G z‖ ^ p.val) (continuation Q.domain Q.bottom) ∧
      gradientEnergy p (continuation Q.domain Q.bottom) G ≤
        (a / ν) * (∫ z in continuation Q.domain Q.bottom, penaltySource k ψ.function u z) := by
  let U := continuation Q.domain Q.bottom
  let f := penaltySource k ψ.function u
  let T (j : ℕ) := Q.bottom + (j : ℝ) + 1
  let S (j : ℕ) := spaceTimeCylinder Q.domain.carrier Q.bottom (T j)
  have hν := IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hT (j : ℕ) : Q.bottom < T j := by
    dsimp [T]
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hG : AEStronglyMeasurable G (volume.restrict U) := by
    rw [show U = ⋃ j, S j from (Internal.penalty_slab_cover Q.domain Q.bottom).symm,
      aestronglyMeasurable_iUnion_iff]
    exact fun j => (hu _ (hT j)).1.1.rawEnergy.2.1
  have hB : 0 ≤ (a / ν) * (∫ z in U, f z) :=
    mul_nonneg (div_nonneg ha.le hν.le)
      (integral_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  apply gradient_energy_of_lintegral_le p hG hB
  have hdir : Directed (· ⊆ ·) S := by
    apply Monotone.directed_le
    intro i j hij
    exact Internal.penalty_slab_subset Q.domain (by dsimp [T]; gcongr)
  conv_lhs =>
    rw [show U = ⋃ j, S j from (Internal.penalty_slab_cover Q.domain Q.bottom).symm,
      setLIntegral_iUnion_of_directed _ hdir]
  apply iSup_le
  intro j
  have hslab := hu _ (hT j)
  obtain ⟨P, _, hP⟩ := hslab.2.2
  have hE := penaltyFiniteEnergy hn p hp ν Λ ν₁ A Q a ha.le ψ hψ hψa hψQ ha
    k u G hu _ (hT j) P hP
  have hP₀ : 0 ≤ (1 / 2 : ℝ) * ‖P (terminalTime (hT j))‖ ^ 2 := by positivity
  have hle : gradientEnergy p (S j) G ≤ (a / ν) * (∫ z in U, f z) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm _ ν]
    exact (le_add_of_nonneg_left hP₀).trans hE
  have hmem := Internal.slab_gradient_memLp p (ν := ν) (Λ := Λ) Q.domain hslab.1 hslab.2.1
  rw [Internal.slab_measure] at hmem
  have hi : IntegrableOn (fun z => ‖G z‖ ^ p.val) (S j) := by
    change Integrable _ (volume.restrict (spaceTimeCylinder Q.domain.carrier Q.bottom (T j)))
    simpa only [p.q_toReal] using hmem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal hle

/-- On each relatively compact region, coefficient flux compactness gives an
almost everywhere subsequence for Fatou. Coherence identifies its gradient
with the gradient of the specified limit Riesz measure. -/
private theorem cylinder_gradient_budget_limit {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) (a : ℝ) (ha : 0 ≤ a)
    (v : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n)
    (hv : ∀ j, _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U (v j) (G j))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict U, v j z ∈ Icc 0 a)
    {w : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n} {μ : Measure U}
    (hw : IsRieszMeasureWith p A U w H μ)
    (hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (w z)))
    (B : ℕ → ℝ) {b : ℝ} (hb₀ : 0 ≤ b) (hB : Tendsto B atTop (𝓝 b))
    (hE : ∀ j, IntegrableOn (fun z => ‖G j z‖ ^ p.val) U ∧ gradientEnergy p U (G j) ≤ B j) :
    IntegrableOn (fun z => ‖H z‖ ^ p.val) U ∧ gradientEnergy p U H ≤ b := by
  obtain ⟨J, hJ, hlocal, _⟩ :=
    Internal.boundedSupersolutionFluxCompactness hn p hp ν Λ ν₁ A U hU a ha v G w hv hb hlim
  have hJH := hJ.1.gradient_ae_eq hw.1.coherent
  let f (j : ℕ) (z : Space n × ℝ) := ENNReal.ofReal (‖G j z‖ ^ p.val)
  let g (z : Space n × ℝ) := ENNReal.ofReal (‖H z‖ ^ p.val)
  have hbound (j : ℕ) : (∫⁻ z in U, f j z) ≤ ENNReal.ofReal (B j) := by
    rw [show (∫⁻ z in U, f j z) = ENNReal.ofReal (gradientEnergy p U (G j)) from
      (ofReal_integral_eq_lintegral_ofReal (hE j).1
        (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm]
    exact ENNReal.ofReal_le_ofReal (hE j).2
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K (j : ℕ) : Set (Space n × ℝ) := Subtype.val '' E j
  have hK (j : ℕ) : IsCompact (K j) := (E.isCompact j).image continuous_subtype_val
  have hKU (j : ℕ) : K j ⊆ U := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have hcover : (⋃ j, K j) = U := by
    apply subset_antisymm (iUnion_subset hKU)
    intro z hz
    obtain ⟨j, hj⟩ := E.exists_mem ⟨z, hz⟩
    exact mem_iUnion.mpr ⟨j, ⟨⟨z, hz⟩, hj, rfl⟩⟩
  have hdir : Directed (· ⊆ ·) K :=
    (show Monotone K from fun _ _ hij => image_mono (E.subset hij)).directed_le
  apply gradient_energy_of_lintegral_le p hw.1.rawEnergy.2.1 hb₀
  change (∫⁻ z in U, g z) ≤ _
  rw [← hcover, setLIntegral_iUnion_of_directed _ hdir]
  apply iSup_le
  intro j
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between (hK j) hU (hKU j)
  have hcl : closure (interior L) ⊆ L := closure_minimal interior_subset hL.isClosed
  obtain ⟨σ, hσ, hσlim⟩ := (hlocal (interior L) isOpen_interior
    (hL.of_isClosed_subset isClosed_closure hcl) (hcl.trans hLU)).1.exists_seq_tendsto_ae
  have hlimK : ∀ᵐ z ∂volume.restrict (K j), Tendsto (fun i => f (σ i) z) atTop (𝓝 (g z)) := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hKL) hσlim,
      ae_mono (Measure.restrict_mono_set _ (hKU j)) hJH] with z hz he
    change Tendsto _ _ (𝓝 (ENNReal.ofReal (‖H z‖ ^ p.val)))
    rw [← he]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const p.pos.le).continuousAt.tendsto.comp hz.norm)
  have hmeas (i : ℕ) : AEMeasurable (f (σ i)) (volume.restrict (K j)) :=
    by
      have hGm := (hv (σ i)).1.rawEnergy.2.1.mono_measure (Measure.restrict_mono_set _ (hKU j))
      exact (hGm.norm.aemeasurable.pow_const p.val).ennreal_ofReal
  have hBlim : Tendsto (fun i => ENNReal.ofReal (B (σ i))) atTop (𝓝 (ENNReal.ofReal b)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hB.comp hσ.tendsto_atTop)
  calc
    _ = ∫⁻ z in K j, liminf (fun i => f (σ i) z) atTop :=
      lintegral_congr_ae (hlimK.mono fun _ hz => hz.liminf_eq.symm)
    _ ≤ liminf (fun i => ∫⁻ z in K j, f (σ i) z) atTop := lintegral_liminf_le' hmeas
    _ ≤ liminf (fun i => ENNReal.ofReal (B (σ i))) atTop :=
      liminf_le_liminf (Eventually.of_forall fun i =>
        (lintegral_mono' (Measure.restrict_mono_set _ (hKU j)) le_rfl).trans (hbound (σ i)))
    _ = _ := hBlim.liminf_eq

/-- In dimension at least two and for a degenerate structural field, the compact cylinder potential
of a closed ball times a closed interval fitted in the doubled-ball reference cylinder has a
coherent gradient with total energy bounded by the obstacle height times its Riesz mass divided
by the coercivity constant. -/
theorem _root_.PParabolic.Coefficient.Internal.cylinderCapacityCompactEnergy {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] :
    ∀ (R s a t₀ t₁ c : ℝ), 0 < R → 0 < s → 0 < a → t₀ < t₁ → t₁ < c - s →
      ∀ (d : PParabolic.Coefficient.CapacityDatum n), d.height = a →
        d.domain.carrier = euclideanBall (2 * R) → d.bottom = t₀ → d.top = c →
        d.compactSet = closure (euclideanBall R) ×ˢ Icc t₁ (t₁ + s) →
        ∃ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
          (μ : Measure (continuation d.domain d.bottom)),
          (∀ z : continuation d.domain d.bottom,
            (u z.val : EReal) = PParabolic.Coefficient.Internal.continuationReduction p A d z) ∧
          IsRieszMeasureWith p A _ u G μ ∧
          IntegrableOn (fun z => ‖G z‖ ^ p.val) (continuation d.domain d.bottom) ∧
          gradientEnergy p (continuation d.domain d.bottom) G ≤
            (a / ν) * (μ (Subtype.val ⁻¹' d.compactSet)).toReal := by
  intro R s a t₀ t₁ c _ _ _ _ _ d hheight _ _ _ _
  let Q := d.toReferenceCylinder
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  have hν := IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hscale : 0 ≤ d.height / ν := div_nonneg d.height_pos.le hν.le
  let hpW : IsWienerExponent n p := Or.inr hp
  obtain ⟨ψ, N, hfamily, hsmooth, _⟩ := generalOuterObstacles d
  have hc (j : ℕ) : Continuous (ψ j).function := (hsmooth j).1.continuous
  have hψa (j : ℕ) (z : Space n × ℝ) : (ψ j).function z ≤ d.height :=
    ((hfamily.2.2.1 j).2.2.2.2 z).1
  have hψN (j : ℕ) : tsupport (ψ j).function ⊆ N j := (hfamily.2.2.1 j).2.2.2.1
  have hψQ (j : ℕ) : tsupport (ψ j).function ⊆ cylinder Q :=
    (hψN j).trans (hfamily.2.2.1 j).2.2.1
  let P (j : ℕ) : Internal.CapacityObstacleApproximation p A Q (ψ j) d.height :=
    Classical.choice (Internal.exists_capacityObstacleApproximation hn p hpW ν Λ ν₁ A Q
      d.height d.height_pos (ψ j) (hc j) (hψa j) (hψQ j))
  let v (j : ℕ) := (P j).potential
  let m (j : ℕ) := (P j).source
  have hv (j : ℕ) : IsObstaclePotential p A Q (ψ j) (v j) ∧ IsRieszMeasure p A U (v j) (m j) :=
    ⟨(P j).identifies, (P j).riesz⟩
  let M (j : ℕ) : ℝ := ((m j) (Subtype.val ⁻¹' cylinder Q)).toReal
  -- First pass the energy at fixed outer obstacle using its actual reaction mass.
  have houter (j : ℕ) : ∃ J, IsRieszMeasureWith p A U (v j) J (m j) ∧
      IntegrableOn (fun z => ‖J z‖ ^ p.val) U ∧
      gradientEnergy p U J ≤ (d.height / ν) * M j := by
    obtain ⟨J, hJ⟩ := (hv j).2
    have hm := (receptionFixedOuterMass hn p hpW ν Λ ν₁ A d ψ N hfamily j
      (P j).penalty (P j).penaltyGradient (v j) (m j) (hv j) (P j).penaltyRay
      (P j).converges (fun k => ((P j).penaltySupport k).trans (preimage_mono (hψN j)))).1
    let k (i : ℕ) : PositiveIndex := Internal.positiveIndexIso i
    let f (i : ℕ) := penaltySource (k i) (ψ j).function ((P j).penalty (k i))
    have hlim : ∀ᵐ z ∂volume.restrict U,
        Tendsto (fun i => (P j).penalty (k i) z) atTop (𝓝 (v j z)) :=
      (ae_restrict_mem hU.measurableSet).mono fun _ hz =>
        ((P j).locallyUniform.tendsto_at hz).comp Internal.positiveIndexIso.tendsto_atTop
    have hweak (i : ℕ) := (Internal.penaltyRayRieszMeasureWith p (ν := ν) (Λ := Λ) A Q
      d.height d.height_pos.le (ψ j) (hc j) (hψa j) (k i) _ _
      ((P j).penaltyRay (k i)) ((P j).penaltyContinuous (k i))
      (fun z hz => ((P j).penaltyBounded (k i) z hz).1)).to_weakSupersolution
    refine ⟨J, hJ, cylinder_gradient_budget_limit hn p hpW ν Λ ν₁ A hU
      d.height d.height_pos.le (fun i => (P j).penalty (k i))
      (fun i => (P j).penaltyGradient (k i)) hweak
      (fun i => (ae_restrict_mem hU.measurableSet).mono ((P j).penaltyBounded (k i)))
      hJ hlim (fun i => (d.height / ν) * (∫ z in U, f i z))
      (mul_nonneg hscale ENNReal.toReal_nonneg)
      (tendsto_const_nhds.mul (hm.comp Internal.positiveIndexIso.tendsto_atTop)) ?_⟩
    exact fun i => cylinder_penalty_ray_budget hn p hpW ν Λ ν₁ A Q d.height d.height_pos
      (ψ j) (hc j) (hψa j) (hψQ j) (k i) _ _ ((P j).penaltyRay (k i))
  -- Then shrink the outer obstacles on the same condenser.
  obtain ⟨w, μ, hw, hμ, _, hlim, _, hm, hmass⟩ :=
    receptionCompactMass hn p hpW ν Λ ν₁ A d ψ N hfamily hc v m hv
  obtain ⟨H, hH⟩ := hμ
  choose J hJ hJi hJE using houter
  have hcap : Tendsto M atTop (𝓝 ((μ (Subtype.val ⁻¹' d.compactSet)).toReal)) := by
    rw [hmass]
    exact hm
  have hbudget := cylinder_gradient_budget_limit hn p hpW ν Λ ν₁ A hU d.height d.height_pos.le
    v J (fun j => (hJ j).to_weakSupersolution)
    (fun j => (ae_restrict_mem hU.measurableSet).mono (P j).bounded)
    hH hlim (fun j => (d.height / ν) * M j) (mul_nonneg hscale ENNReal.toReal_nonneg)
    (tendsto_const_nhds.mul hcap) (fun j => ⟨hJi j, hJE j⟩)
  have hid := (compactPotential_characterization hn p hpW ν Λ ν₁ A d
    (fun z => w z.val)).mpr (funext hw)
  exact ⟨w, H, μ, fun z => (hid z).1, hH, hbudget.1, by simpa only [hheight] using hbudget.2⟩

end CompactEnergy

private theorem admissible_capacity_masses_eq_of_same_continuation {n : ℕ}
    (p : Exponent) (A : StructureOperator n) (d e : CapacityDatum n)
    (hD : d.domain = e.domain) (hb : d.bottom = e.bottom)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height) :
    admissibleCapacityMasses p A d = admissibleCapacityMasses p A e := by
  rcases d with ⟨⟨D, b, _, _⟩, a, K, _, _, _⟩
  rcases e with ⟨⟨E, c, _, _⟩, h, L, _, _, _⟩
  dsimp only at hD hb hK ha
  subst E c L h
  rfl

set_option linter.unusedVariables false in
/-- Transfer the finite height estimate to the two stabilized masses at one bottom. -/
theorem _root_.PParabolic.Coefficient.Internal.heightCapacityWholeSpaceTransfer {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (C₁ C₂ : ℝ)
    (hfinite : ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (d : PParabolic.Coefficient.CapacityDatum n) {h : ℝ} (hh : 0 < h) (hha : h ≤ d.height),
        PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A
          ({ d with height := h, height_pos := hh }) ≤
          C₁ * ((h / d.height) ^ (p.val - 1) + (h / d.height) ^ (1 / (p.val - 1))) *
            PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d ∧
        C₁ * ((h / d.height) ^ (p.val - 1) + (h / d.height) ^ (1 / (p.val - 1))) *
          PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d ≤
          C₂ * (h / d.height) ^ (1 / (p.val - 1)) *
            PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d) :
    ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (b : ℝ) (K : Set (Space n × ℝ)) (h a mh ma : ℝ), 0 < h → h ≤ a →
        PParabolic.Coefficient.Internal.IsWholeSpaceCompactCapacity p A b K h mh →
        PParabolic.Coefficient.Internal.IsWholeSpaceCompactCapacity p A b K a ma →
        mh ≤ C₁ * ((h / a) ^ (p.val - 1) + (h / a) ^ (1 / (p.val - 1))) * ma ∧
        C₁ * ((h / a) ^ (p.val - 1) + (h / a) ^ (1 / (p.val - 1))) * ma ≤
          C₂ * (h / a) ^ (1 / (p.val - 1)) * ma := by
  intro A _ b K h a mh ma hh hha hmh hma
  unfold Internal.IsWholeSpaceCompactCapacity at hmh hma
  obtain ⟨_, ⟨e, heD, heb, heK, heh, hemass⟩, d, hdD, hdb, hdK, hda, hdmass⟩ :=
    (hmh.and hma).exists
  have domain_eq {D E : ReferenceDomain n} (hDE : D.carrier = E.carrier) : D = E := by
    cases D
    cases E
    cases hDE
    rfl
  have hD : d.domain = e.domain := domain_eq (hdD.trans heD.symm)
  let dh : CapacityDatum n := { d with height := h, height_pos := hh }
  -- At height h both data give the same admissible sources on the continuation.
  have hmasses := admissible_capacity_masses_eq_of_same_continuation p A dh e
    hD (hdb.trans heb.symm) (hdK.trans heK.symm) heh.symm
  have he := (parabolicCapacity_characterization hn p (Or.inr hp) ν Λ ν₁ A e _).mpr rfl
  have hd := (parabolicCapacity_characterization hn p (Or.inr hp) ν Λ ν₁ A dh _).mpr rfl
  have hsmall : parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A dh = mh := by
    apply (ENNReal.ofReal_eq_ofReal_iff hd.1.1 hemass.1).mp
    rw [hd.2.1, hmasses, hemass.mass_eq he.1, he.2.1]
  have hbase := hdmass.mass_eq
    ((parabolicCapacity_characterization hn p (Or.inr hp) ν Λ ν₁ A d _).mpr rfl).1
  have hcompare := hfinite A d hh (show h ≤ d.height from hda ▸ hha)
  change parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A
    ({ d with height := h, height_pos := hh }) = mh at hsmall
  rwa [hsmall, ← hbase, hda] at hcompare

set_option linter.unusedVariables false in
/-- The same uniform height comparison holds on a finite reference and for the
stabilized whole-space compact capacities. -/
theorem _root_.PParabolic.Coefficient.Internal.heightCapacityInequalities {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        (∀ (d : PParabolic.Coefficient.CapacityDatum n) {h : ℝ} (hh : 0 < h) (hha : h ≤ d.height),
          PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A
            ({ d with height := h, height_pos := hh }) ≤
            C₁ * ((h / d.height) ^ (p.val - 1) + (h / d.height) ^ (1 / (p.val - 1))) *
              PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d ∧
          C₁ * ((h / d.height) ^ (p.val - 1) + (h / d.height) ^ (1 / (p.val - 1))) *
              PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d ≤
            C₂ * (h / d.height) ^ (1 / (p.val - 1)) *
              PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d) ∧
        (∀ (b : ℝ) (K : Set (Space n × ℝ)) (h a mh ma : ℝ), 0 < h → h ≤ a →
          PParabolic.Coefficient.Internal.IsWholeSpaceCompactCapacity p A b K h mh →
          PParabolic.Coefficient.Internal.IsWholeSpaceCompactCapacity p A b K a ma →
          mh ≤ C₁ * ((h / a) ^ (p.val - 1) + (h / a) ^ (1 / (p.val - 1))) * ma ∧
          C₁ * ((h / a) ^ (p.val - 1) + (h / a) ^ (1 / (p.val - 1))) * ma ≤
            C₂ * (h / a) ^ (1 / (p.val - 1)) * ma) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hfinite⟩ := heightCapacityFiniteReference hn p hp ν Λ ν₁
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro A _
  exact ⟨hfinite A, heightCapacityWholeSpaceTransfer hn p hp ν Λ ν₁ C₁ C₂ hfinite A⟩

section CylinderCutoff

open Equation.Internal.LocalEnergy.Weak.Trace
open FunctionSpaces.Internal (quantitativePhysicalBall_zero volume_quantitativePhysicalBall_le)

private theorem cylinder_cutoff_young (p : Exponent) {v a L R x : ℝ}
    (hv : 0 < v) (ha : 0 < a) (hL : 0 ≤ L) (hR : 0 < R) (hx : 0 ≤ x) :
    x ^ (p.val - 1) * (L / R) ≤
      (v / a) * x ^ p.val +
        ((p.conjugate * v) ^ (-(p.val - 1)) / p.val * L ^ p.val) *
          (a ^ (p.val - 1) / R ^ p.val) := by
  have hq : 0 < p.conjugate := p.real_holder_conjugate.symm.pos
  have hprod : (p.val - 1) * p.conjugate = p.val := by
    unfold Exponent.conjugate
    field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
  have hexp : -p.val / p.conjugate = -(p.val - 1) := by
    apply (div_eq_iff hq.ne').2
    rw [neg_mul, hprod]
  have hscale : p.conjugate * (v / a) = (p.conjugate * v) / a := by ring
  have hy := Analysis.Internal.young_epsilon_reciprocal_power p.conjugate p.val (v / a)
    (x ^ (p.val - 1)) (L / R) p.real_holder_conjugate.symm (div_pos hv ha)
    (Real.rpow_nonneg hx _) (div_nonneg hL hR.le)
  rw [← Real.rpow_mul hx, hprod, hexp, hscale, Real.div_rpow (mul_nonneg hq.le hv.le) ha.le,
    Real.rpow_neg ha.le, div_inv_eq_mul, Real.div_rpow hL hR.le] at hy
  convert hy using 1
  ring

private theorem cylinder_cutoff_upper_bounds {n : ℕ} {R s : ℝ}
    {T : Set ℝ} (hR : 0 < R) (hT : volume T ≤ ENNReal.ofReal (3 * s)) :
    let D := euclideanBall (n := n) (2 * R)
    volume D ≤ ENNReal.ofReal ((4 : ℝ) ^ n * R ^ n) ∧
      volume (D ×ˢ T) ≤ ENNReal.ofReal (3 * (4 : ℝ) ^ n * s * R ^ n) := by
  dsimp only
  have hball : volume (euclideanBall (n := n) (2 * R)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ n * R ^ n) := by
    have h := volume_quantitativePhysicalBall_le (0 : Space n) (R := 2 * R) (by positivity)
    rw [quantitativePhysicalBall_zero,
      show 2 * (2 * R) = 4 * R by ring, mul_pow] at h
    exact h
  refine ⟨hball, ?_⟩
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  calc
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n * R ^ n) * ENNReal.ofReal (3 * s) :=
      mul_le_mul' hball hT
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- The temporal majorant only uses the total variation of the time cutoff. -/
private theorem cylinder_cutoff_time_majorant {n : ℕ} {D : Set (Space n)} {b a : ℝ}
    (hD : volume D ≠ ⊤) (ha : 0 ≤ a) {k : ℝ → ℝ} (hk : Integrable k) :
    IntegrableOn (fun z : Space n × ℝ => a * |k z.2|) (D ×ˢ Ioi b) ∧
      (∫ z in D ×ˢ Ioi b, a * |k z.2|) ≤ a * volume.real D * ∫ t, |k t| := by
  let μ : Measure (Space n) := volume.restrict D
  let ρ : Measure ℝ := volume.restrict (Ioi b)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD
  have hμ : μ.prod ρ = volume.restrict (D ×ˢ Ioi b) := by
    dsimp [μ, ρ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hki : Integrable (fun t => |k t|) ρ := hk.abs.restrict
  constructor
  · rw [IntegrableOn, ← hμ]
    exact (integrable_const a : Integrable (fun _ : Space n => a) μ).mul_prod hki
  rw [← hμ, integral_prod_mul (fun _ : Space n => a) (fun t : ℝ => |k t|),
    integral_const, smul_eq_mul, show μ.real univ = volume.real D from
      measureReal_restrict_apply_univ D, mul_comm (volume.real D) a]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hk.abs (ae_of_all _ fun t => abs_nonneg (k t)))
    (mul_nonneg ha ENNReal.toReal_nonneg)

/-- Test the compact potential with the cylinder cutoffs and absorb half its Riesz mass. -/
theorem _root_.PParabolic.Coefficient.Internal.cylinderCapacityCoefficientCutoff {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        ∀ (R s a t₀ t₁ c : ℝ), 0 < R → 0 < s → 0 < a → t₀ < t₁ → t₁ < c - s →
          ∀ (d : PParabolic.Coefficient.CapacityDatum n), d.height = a →
            d.domain.carrier = euclideanBall (2 * R) → d.bottom = t₀ → d.top = c →
            d.compactSet = closure (euclideanBall R) ×ˢ Icc t₁ (t₁ + s) →
            PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d ≤
              C * (a * R ^ n + a ^ (p.val - 1) * s * R ^ ((n : ℝ) - p.val)) := by
  obtain ⟨K, hK, hcutoffs⟩ := cylinderCapacityCutoffs (n := n)
  let V : ℝ := (4 : ℝ) ^ n
  let v : ℝ := |ν| / 2
  let L : ℝ := |Λ| * K
  let B : ℝ := (p.conjugate * v) ^ (-(p.val - 1)) / p.val * L ^ p.val
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hL : 0 ≤ L := mul_nonneg (abs_nonneg _) hK.le
  have hB : 0 ≤ B := mul_nonneg
    (div_nonneg (Real.rpow_nonneg (mul_nonneg p.real_holder_conjugate.symm.pos.le
      (div_nonneg (abs_nonneg _) (by norm_num))) _) p.pos.le) (Real.rpow_nonneg hL _)
  let Cₜ := V * K
  let Cₓ := 3 * V * B
  have hCₜ : 0 ≤ Cₜ := mul_nonneg hV hK.le
  have hCₓ : 0 ≤ Cₓ := by dsimp [Cₓ]; positivity
  refine ⟨2 * (Cₜ + Cₓ + 1), by positivity, ?_⟩
  intro A hA R s a t₀ t₁ c hR hs ha h₀ h₁ d hda hdD hdb hdc hdK
  have hν := IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hv : v = ν / 2 := by simp only [v, abs_of_pos hν]
  have hvpos : 0 < v := by rw [hv]; exact half_pos hν
  obtain ⟨δ, _, _, hδ₀, _, φ, ζ, hφ, hζ, hφbounds, hζbounds, hφsupp, hφcompact,
    hφone, hφgrad, hζone, hζsupp, hζvol, hζvar⟩ := hcutoffs R s t₀ t₁ c hR hs h₀ h₁
  obtain ⟨u, G, μ, hu, hμ, hGi, henergy⟩ :=
    cylinderCapacityCompactEnergy hn p hp ν Λ ν₁ A R s a t₀ t₁ c hR hs ha h₀ h₁ d hda hdD hdb hdc hdK
  let U := continuation d.domain d.bottom
  let D := euclideanBall (n := n) (2 * R)
  let E := D ×ˢ tsupport ζ
  have hU : U = D ×ˢ Ioi t₀ := by simp only [U, continuation, hdD, hdb, D]
  have hDopen : IsOpen D := Analysis.isOpen_euclideanBall _
  have hEm : MeasurableSet E := hDopen.measurableSet.prod (isClosed_tsupport _).measurableSet
  have hζbottom : tsupport ζ ⊆ Ioi t₀ := fun t ht =>
    lt_trans (show t₀ < t₁ - δ by linarith only [hδ₀]) (hζsupp ht).1
  have hEU : E ⊆ U := by
    rw [hU]
    exact Set.prod_mono Subset.rfl hζbottom
  have hζcompact : HasCompactSupport ζ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hζsupp.trans Ioo_subset_Icc_self)
  let test : Analysis.smoothTestSubmodule U :=
    ⟨productTest φ ζ, contDiff_productTest hφ hζ, hasCompactSupport_productTest hφcompact hζcompact,
      tsupport_productTest.trans ((Set.prod_mono hφsupp Subset.rfl).trans hEU)⟩
  let M := PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d
  have hcap := (parabolicCapacity_characterization hn p (Or.inr hp) ν Λ ν₁ A d M).mpr rfl
  have hM : 0 ≤ M := hcap.1.1
  obtain ⟨η, w, hw, hη, _, hηsupp, hηmass⟩ := hcap.2.2
  have huw (z : U) : u z.val = w z.val :=
    EReal.coe_eq_coe_iff.mp ((hu z).trans (hw z).1.symm)
  have hab (z : U) : u z.val ∈ Icc 0 a := by rw [huw z, ← hda]; exact (hw z).2
  obtain ⟨H, hH⟩ := hη.congr_on (w := u) fun z hz => (huw ⟨z, hz⟩).symm
  have hμη := hμ.measure_eq hH
  have hmass : (μ (Subtype.val ⁻¹' d.compactSet)).toReal = M := by
    rw [hμη, ← hηmass, ENNReal.toReal_ofReal hM]
  rw [hmass] at henergy
  have hKae : ∀ᵐ z ∂μ, z.val ∈ d.compactSet := by
    rw [hμη]
    let : Measure.Regular η := hH.2.2.1
    have hηae : ∀ᵐ z ∂η, z ∈ η.support := mem_ae_iff.mpr η.support_mem_ae_of_regular
    exact hηae.mono fun _ hz => hηsupp hz
  have htestae : (fun z : U => test.val z.val) =ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [hKae] with z hz
    rw [hdK] at hz
    change φ z.val.1 * ζ z.val.2 = 1
    have hφz : z.val.1 ∈ {x | φ x = 1} := interior_subset (hφone hz.1)
    have hζz : z.val.2 ∈ {t | ζ t = 1} := interior_subset (hζone hz.2)
    change φ z.val.1 = 1 at hφz
    change ζ z.val.2 = 1 at hζz
    rw [hφz, hζz, one_mul]
  have hfull : μ univ = μ (Subtype.val ⁻¹' d.compactSet) :=
    (measure_congr (ae_eq_univ.mpr (mem_ae_iff.mp hKae))).symm
  have htest : (∫ z in U, weakIntegrand A u G test z) = M := by
    rw [hμ.2.2.2 test, integral_congr_ae htestae, integral_const, smul_eq_mul, mul_one,
      measureReal_def, hfull, hmass]
  obtain ⟨hDvol, hEvol⟩ := cylinder_cutoff_upper_bounds (n := n) hR hζvol
  have hDfinite : volume D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDvol
  have hDreal : volume.real D ≤ V * R ^ n := by
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hV (pow_nonneg hR.le _)) hDvol
  have hEfinite : volume E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEvol
  have hEreal : volume.real E ≤ 3 * V * s * R ^ n :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hEvol
  let time : Space n × ℝ → ℝ := fun z => a * |deriv ζ z.2|
  have hζi : Integrable (deriv ζ) :=
    (hζ.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hζcompact.deriv
  have htime := cylinder_cutoff_time_majorant (b := t₀) hDfinite ha.le hζi
  rw [← hU] at htime
  have htimeBound : (∫ z in U, time z) ≤ Cₜ * (a * R ^ n) := by
    refine htime.2.trans ?_
    have h := mul_le_mul hDreal hζvar (integral_nonneg (fun _ => abs_nonneg _))
      (mul_nonneg hV (pow_nonneg hR.le _))
    simpa only [Cₜ, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left h ha.le
  let F := B * (a ^ (p.val - 1) / R ^ p.val)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let band : Space n × ℝ → ℝ := E.indicator (fun _ => F)
  have hbandi : Integrable band (volume.restrict U) :=
    ((integrable_indicator_iff hEm).2 (integrableOn_const hEfinite)).restrict
  have hband : (∫ z in U, band z) = volume.real E * F := by
    change (∫ z in U, E.indicator (fun _ => F) z) = _
    rw [integral_indicator_const F hEm, smul_eq_mul, measureReal_restrict_apply hEm,
      inter_eq_left.mpr hEU]
  have hbandBound : (∫ z in U, band z) ≤ Cₓ * (a ^ (p.val - 1) * s * R ^ ((n : ℝ) - p.val)) := by
    rw [hband]
    refine (mul_le_mul_of_nonneg_right hEreal hF).trans_eq ?_
    rw [Real.rpow_sub hR, Real.rpow_natCast]
    dsimp [F, Cₓ]
    ring
  let energy : Space n × ℝ → ℝ := fun z => (v / a) * ‖G z‖ ^ p.val
  have heBound : (∫ z in U, energy z) ≤ M / 2 := by
    change (∫ z in U, (v / a) * ‖G z‖ ^ p.val) ≤ _
    rw [integral_const_mul, ← gradientEnergy]
    refine (mul_le_mul_of_nonneg_left henergy (div_nonneg hvpos.le ha.le)).trans_eq ?_
    rw [hv]
    field_simp [ha.ne', hν.ne']
  have hti : Integrable time (volume.restrict U) := htime.1
  have hei : Integrable energy (volume.restrict U) := hGi.const_mul (v / a)
  have hupper : M ≤ (∫ z in U, time z) + (∫ z in U, energy z) + ∫ z in U, band z := by
    rw [← htest, ← integral_add' hti hei, ← integral_add' (hti.add hei) hbandi]
    apply integral_mono_ae (hμ.1.integrableTests test) ((hti.add hei).add hbandi)
    have hgrowth := ae_mono (μ := volume.restrict U) Measure.restrict_le_self
      (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
    filter_upwards [hgrowth, ae_restrict_mem (isOpen_continuation _ _).measurableSet] with z hg hz
    have htimePoint : -u z * (φ z.1 * deriv ζ z.2) ≤ time z := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (hab ⟨z, hz⟩).1,
        abs_of_nonneg (hφbounds z.1).1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (hab ⟨z, hz⟩).2 (hφbounds z.1).2 (hφbounds z.1).1 ha.le).trans_eq
          (mul_one a)) (abs_nonneg _)
    have hflux : ζ z.2 * inner ℝ (A z (G z)) (smoothSpatialGradient φ z.1) ≤ energy z + band z := by
      by_cases hzE : z ∈ E
      · change _ ≤ energy z + E.indicator (fun _ => F) z
        rw [Set.indicator_of_mem hzE]
        calc
          _ ≤ ζ z.2 * (‖A z (G z)‖ * ‖smoothSpatialGradient φ z.1‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hζbounds z.2).1
          _ ≤ ‖A z (G z)‖ * ‖smoothSpatialGradient φ z.1‖ :=
            mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hζbounds z.2).2
          _ ≤ ‖G z‖ ^ (p.val - 1) * (L / R) := by
            have hg' := (hg (G z)).trans (mul_le_mul_of_nonneg_right (le_abs_self Λ)
              (Real.rpow_nonneg (norm_nonneg _) _))
            calc
              _ ≤ (|Λ| * ‖G z‖ ^ (p.val - 1)) * (K / R) :=
                mul_le_mul hg' (hφgrad z.1) (norm_nonneg _) (by positivity)
              _ = _ := by dsimp [L]; ring
          _ ≤ _ := cylinder_cutoff_young p hvpos ha hL hR (norm_nonneg _)
      · have hzD : z.1 ∈ D := (show z ∈ D ×ˢ Ioi t₀ by rwa [← hU]).1
        have hζzero : ζ z.2 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hzE ⟨hzD, ht⟩)
        change _ ≤ energy z + E.indicator (fun _ => F) z
        rw [hζzero, zero_mul, Set.indicator_of_notMem hzE, add_zero]
        dsimp [energy]
        positivity
    change weakIntegrand A u G (productTest φ ζ) z ≤ time z + energy z + band z
    rw [weakIntegrand, productTest_timeDerivative hφ hζ, productTest_spatialGradient hφ hζ,
      inner_smul_right]
    linarith only [htimePoint, hflux]
  have hₜ : 0 ≤ a * R ^ n := mul_nonneg ha.le (pow_nonneg hR.le _)
  have hₓ : 0 ≤ a ^ (p.val - 1) * s * R ^ ((n : ℝ) - p.val) := by positivity
  change M ≤ _
  nlinarith only [hupper, htimeBound, heBound, hbandBound, hₜ, hₓ,
    mul_nonneg hCₜ hₓ, mul_nonneg hCₓ hₜ]

end CylinderCutoff

/-- The finite-reference cylinder capacity bound with a uniform structural constant. -/
theorem _root_.PParabolic.Coefficient.Internal.cylinderCapacityEstimate {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        ∀ (R s a t₀ t₁ c : ℝ), 0 < R → 0 < s → 0 < a → t₀ < t₁ → t₁ < c - s →
          ∀ (d : PParabolic.Coefficient.CapacityDatum n), d.height = a →
            d.domain.carrier = euclideanBall (2 * R) → d.bottom = t₀ → d.top = c →
            d.compactSet = closure (euclideanBall R) ×ˢ Icc t₁ (t₁ + s) →
            PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A (d) ≤
              C * (a * R ^ n + a ^ (p.val - 1) * s * R ^ ((n : ℝ) - p.val)) :=
  cylinderCapacityCoefficientCutoff hn p hp ν Λ ν₁

set_option linter.unusedVariables false in
/-- Height comparison for compact sets in a common finite reference and at a fixed
bottom in whole space. -/
theorem _root_.PParabolic.Coefficient.Internal.heightCapacity {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        (∀ (d : PParabolic.Coefficient.CapacityDatum n) {h : ℝ} (hh : 0 < h) (hha : h ≤ d.height),
          PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A
            ({ d with height := h, height_pos := hh }) ≤
            C₁ * ((h / d.height) ^ (p.val - 1) + (h / d.height) ^ (1 / (p.val - 1))) *
              PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d ∧
          C₁ * ((h / d.height) ^ (p.val - 1) + (h / d.height) ^ (1 / (p.val - 1))) *
              PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d ≤
            C₂ * (h / d.height) ^ (1 / (p.val - 1)) *
              PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A d) ∧
        (∀ (b : ℝ) (K : Set (Space n × ℝ)) (h a mh ma : ℝ), 0 < h → h ≤ a →
          PParabolic.Coefficient.Internal.IsWholeSpaceCompactCapacity p A b K h mh →
          PParabolic.Coefficient.Internal.IsWholeSpaceCompactCapacity p A b K a ma →
          mh ≤ C₁ * ((h / a) ^ (p.val - 1) + (h / a) ^ (1 / (p.val - 1))) * ma ∧
          C₁ * ((h / a) ^ (p.val - 1) + (h / a) ^ (1 / (p.val - 1))) * ma ≤
            C₂ * (h / a) ^ (1 / (p.val - 1)) * ma) :=
  heightCapacityInequalities hn p hp ν Λ ν₁

/-- Transfer the finite cylinder estimate to the stabilized mass at the same bottom. -/
theorem _root_.PParabolic.Coefficient.Internal.cylinderCapacityWholeSpaceTransfer {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        ∀ (R s a t₀ t₁ c : ℝ), 0 < R → 0 < s → 0 < a → t₀ < t₁ → t₁ < c - s →
          ∀ (d : PParabolic.Coefficient.CapacityDatum n), d.height = a →
            d.domain.carrier = euclideanBall (2 * R) → d.bottom = t₀ → d.top = c →
            d.compactSet = closure (euclideanBall R) ×ˢ Icc t₁ (t₁ + s) →
            (∀ m : ℝ, PParabolic.Coefficient.Internal.IsWholeSpaceCompactCapacity
              p A d.bottom d.compactSet a m →
                m ≤ PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A (d)) ∧
            PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A (d) ≤
              C * (a * R ^ n + a ^ (p.val - 1) * s * R ^ ((n : ℝ) - p.val)) := by
  obtain ⟨C, hC, hfinite⟩ := cylinderCapacityEstimate hn p hp ν Λ ν₁
  refine ⟨C, hC, ?_⟩
  intro A _ R s a t₀ t₁ c hR hs ha hb ht d hda hdD hdb hdc hdK
  refine ⟨?_, hfinite A R s a t₀ t₁ c hR hs ha hb ht d hda hdD hdb hdc hdK⟩
  intro m hm
  unfold Internal.IsWholeSpaceCompactCapacity at hm
  obtain ⟨L, ⟨e, heD, heb, heK, hea, hemass⟩, hRL⟩ :=
    (hm.and (eventually_ge_atTop (2 * R))).exists
  have hsub : cylinder d.toReferenceCylinder ⊆
      spaceTimeCylinder e.domain.carrier d.bottom d.top := by
    intro z hz
    have hx : z.1 ∈ d.domain.carrier := hz.1
    rw [hdD] at hx
    refine ⟨?_, hz.2⟩
    rw [heD]
    exact (show spatialLength z.1 < 2 * R from hx).trans_le hRL
  -- Use the same artificial top as d. This leaves the large-ball continuation unchanged.
  let E : CapacityDatum n :=
    ⟨⟨e.domain, d.bottom, d.top, d.bottom_lt_top⟩, d.height, d.compactSet,
      d.height_pos, d.isCompact, d.subset.trans hsub⟩
  have heCap := (parabolicCapacity_characterization hn p (Or.inr hp) ν Λ ν₁ A e _).mpr rfl
  have hECap := (parabolicCapacity_characterization hn p (Or.inr hp) ν Λ ν₁ A E _).mpr rfl
  have hmE : m = parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A E := by
    apply (ENNReal.ofReal_eq_ofReal_iff hemass.1 hECap.1.1).mp
    rw [hemass.mass_eq heCap.1, heCap.2.1, hECap.2.1,
      admissible_capacity_masses_eq_of_same_continuation p A e E
        rfl heb heK (hea.trans hda.symm)]
  exact hmE.trans_le
    (Internal.capacityAntitoneReference hn p (Or.inr hp) ν Λ ν₁ A d E hsub rfl rfl)

/-- A single structural constant bounds the finite cylinder capacity and its
stabilized whole-space mass at the same bottom. -/
theorem _root_.PParabolic.Coefficient.Internal.cylinderCapacity {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        ∀ (R s a t₀ t₁ c : ℝ), 0 < R → 0 < s → 0 < a → t₀ < t₁ → t₁ < c - s →
          ∀ (d : PParabolic.Coefficient.CapacityDatum n), d.height = a →
            d.domain.carrier = euclideanBall (2 * R) → d.bottom = t₀ → d.top = c →
            d.compactSet = closure (euclideanBall R) ×ˢ Icc t₁ (t₁ + s) →
            PParabolic.Coefficient.parabolicCapacity hn p (Or.inr hp) ν Λ ν₁ A (d) ≤
              C * (a * R ^ n + a ^ (p.val - 1) * s * R ^ ((n : ℝ) - p.val)) ∧
            ∀ m : ℝ, PParabolic.Coefficient.Internal.IsWholeSpaceCompactCapacity
              p A d.bottom d.compactSet a m →
                m ≤ C * (a * R ^ n + a ^ (p.val - 1) * s * R ^ ((n : ℝ) - p.val)) := by
  obtain ⟨C, hC, htransfer⟩ := cylinderCapacityWholeSpaceTransfer hn p hp ν Λ ν₁
  refine ⟨C, hC, ?_⟩
  intro A _ R s a t₀ t₁ c hR hs ha hb ht d hda hdD hdb hdc hdK
  obtain ⟨hwhole, hfinite⟩ := htransfer A R s a t₀ t₁ c hR hs ha hb ht d hda hdD hdb hdc hdK
  exact ⟨hfinite, fun m hm => (hwhole m hm).trans hfinite⟩

end PParabolic.Coefficient.Internal
