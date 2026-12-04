/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Regularity.Degenerate.MeasureToPoint
import PParabolic.Regularity.Continuity.LocalSourceBounds
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : Prop :=
  Tendsto (fun r : ℝ =>
    (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r)).toReal⁻¹ *
      ∫ y, |u y-u z| ∂volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r))
    (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))

private def parabolicAverage {n : ℕ} (p : PParabolic.Exponent) (_u : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) (r : ℝ) (f : PParabolic.Space n × ℝ → ℝ) : ℝ :=
  (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r)).toReal⁻¹ *
    ∫ y, f y ∂volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r)

private theorem symmetricParabolicBox_eq_measureToPointCylinder {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) {r : ℝ} (_hr : 0 < r) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r =
      PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.1 z.2 r p := by
  ext y
  change ((∀ i, |y.1 i-z.1 i| < r) ∧ |y.2-z.2| < r^p.val) ↔
    (∀ i, |y.1 i-z.1 i| < r) ∧
      (z.2-Real.rpow r p.val < y.2 ∧ y.2 < z.2+Real.rpow r p.val)
  have hpow : r^p.val = Real.rpow r p.val := rfl
  constructor
  · rintro ⟨hx, ht⟩
    rw [hpow] at ht
    rw [abs_lt] at ht
    exact ⟨hx, by constructor <;> linarith⟩
  · rintro ⟨hx, ht⟩
    refine ⟨hx, ?_⟩
    rw [hpow]
    rw [abs_lt]
    constructor <;> linarith

private theorem symmetricParabolicBox_volume {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) {r : ℝ} (hr : 0 < r) :
    volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r) =
      ENNReal.ofReal ((2*r)^n * (2 * Real.rpow r p.val)) := by
  rw [symmetricParabolicBox_eq_measureToPointCylinder p z hr]
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCylinder_volume p z.1 z.2 hr.le

private theorem exists_compact_parabolic_box {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (z : U) :
    ∃ r : ℝ, 0 < r ∧
      IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)) ∧
      closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) ⊆ U := by
  obtain ⟨D, a, b, hD, hDc, hab, hDU, hzV⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU z
  let V := PParabolic.spaceTimeCylinder D a b
  have hVopen : IsOpen V := hD.prod isOpen_Ioo
  have hcl : closure V = closure D ×ˢ Icc a b := by
    simp only [V, PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  have hK : IsCompact (closure V) := by
    rw [hcl]
    exact hDc.prod isCompact_Icc
  have hVU : closure V ⊆ U := by
    rw [hcl]
    exact hDU
  have hzVmem : V ∈ 𝓝 z.val := hVopen.mem_nhds hzV
  have hQevent := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eventually_subset p z.val V hzVmem
  obtain ⟨r, hrpair⟩ := (hQevent.and self_mem_nhdsWithin).exists
  have hr : 0 < r := by simpa using hrpair.2
  have hQV : PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r ⊆ V := hrpair.1
  have hQclV : closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) ⊆ closure V :=
    closure_mono hQV
  have hQcompact : IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)) :=
    hK.of_isClosed_subset isClosed_closure hQclV
  exact ⟨r, hr, hQcompact, hQclV.trans hVU⟩

private theorem symmetricParabolicBox_volume_toReal {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) {r : ℝ} (hr : 0 < r) :
    (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r)).toReal =
      (2*r)^n * (2 * Real.rpow r p.val) := by
  rw [symmetricParabolicBox_volume p z hr]
  exact ENNReal.toReal_ofReal
    (mul_nonneg
      (pow_nonneg (mul_nonneg (by norm_num) hr.le) n)
      (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hr p.val).le))

private theorem symmetricParabolicBox_mem_nhds {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) {r : ℝ} (hr : 0 < r) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r ∈ 𝓝 z := by
  have hopen : IsOpen (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z r hr]
    exact Metric.isOpen_ball.preimage (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).continuous
  have hz : z ∈ PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r := by
    change (∀ i, |z.1 i-z.1 i| < r) ∧ |z.2-z.2| < r^p.val
    constructor
    · intro i
      simpa using hr
    · simpa using (Real.rpow_pos_of_pos hr p.val)
  exact hopen.mem_nhds hz

private theorem average_ge_of_ae_lower {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) {r c : ℝ} (hr : 0 < r)
    (hInt : Integrable u (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r)))
    (hfloor : ∀ᵐ y ∂volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r), c ≤ u y) :
    c ≤ parabolicAverage p u z r u := by
  let Q := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r
  let V := (volume Q).toReal
  have hQfinite : (volume.restrict Q) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ, symmetricParabolicBox_volume p z hr]
    exact ENNReal.ofReal_lt_top
  have hconstInt (c : ℝ) : Integrable (fun _ : PParabolic.Space n × ℝ => c)
      (volume.restrict Q) :=
    integrable_const_iff.mpr (Or.inr ⟨hQfinite⟩)
  have hV : 0 < V := by
    dsimp only [V, Q]
    rw [symmetricParabolicBox_volume_toReal p z hr]
    exact mul_pos (pow_pos (mul_pos (by norm_num) hr) n)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr p.val))
  have hmeasure : (volume.restrict Q).real Set.univ = V := by
    rw [measureReal_def, Measure.restrict_apply_univ]
  have hmono := integral_mono_ae (hconstInt c) hInt hfloor
  rw [integral_const, hmeasure, smul_eq_mul] at hmono
  change c ≤ V⁻¹ * ∫ y, u y ∂volume.restrict Q
  calc
    c ≤ (∫ y, u y ∂volume.restrict Q) / V :=
      (le_div_iff₀ hV).2 (by simpa [mul_comm] using hmono)
    _ = V⁻¹ * ∫ y, u y ∂volume.restrict Q := by ring

private theorem average_deviation_bound {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) {r : ℝ} (hr : 0 < r)
    (hInt : Integrable u (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r))) :
    |parabolicAverage p u z r u-u z| ≤
      parabolicAverage p u z r (fun y => |u y-u z|) := by
  let Q := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r
  let V := (volume Q).toReal
  have hQfinite : (volume.restrict Q) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ, symmetricParabolicBox_volume p z hr]
    exact ENNReal.ofReal_lt_top
  have hconstInt (c : ℝ) : Integrable (fun _ : PParabolic.Space n × ℝ => c)
      (volume.restrict Q) :=
    integrable_const_iff.mpr (Or.inr ⟨hQfinite⟩)
  have hV : 0 < V := by
    dsimp only [V, Q]
    rw [symmetricParabolicBox_volume_toReal p z hr]
    exact mul_pos (pow_pos (mul_pos (by norm_num) hr) n)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr p.val))
  have hmeasure : (volume.restrict Q).real Set.univ = V := by
    rw [measureReal_def, Measure.restrict_apply_univ]
  have hconst : (∫ y, u z ∂volume.restrict Q) = V * u z := by
    rw [integral_const, hmeasure, smul_eq_mul]
  have hsub :
      (∫ y, u y-u z ∂volume.restrict Q) =
        (∫ y, u y ∂volume.restrict Q)-V*u z := by
    rw [integral_sub hInt (hconstInt (u z)), hconst]
  have hmean : parabolicAverage p u z r u-u z =
      V⁻¹ * (∫ y, u y-u z ∂volume.restrict Q) := by
    change (volume Q).toReal⁻¹ * ∫ y, u y ∂volume.restrict Q-u z = _
    rw [show (volume Q).toReal = V by rfl]
    rw [hsub]
    field_simp [ne_of_gt hV]
  rw [hmean, abs_mul, abs_of_nonneg (inv_nonneg.mpr hV.le)]
  calc
    V⁻¹ * |∫ y, u y-u z ∂volume.restrict Q|
        ≤ V⁻¹ * ∫ y, |u y-u z| ∂volume.restrict Q :=
          mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_nonneg.mpr hV.le)
    _ = parabolicAverage p u z r (fun y => |u y-u z|) := rfl

private theorem parabolic_average_tendsto_value {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U u G) (z : U)
    (hLeb : PParabolic.Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint p u z.val) :
    Tendsto (fun r => parabolicAverage p u z.val r u)
      (𝓝[>] (0 : ℝ)) (𝓝 (u z.val)) := by
  obtain ⟨R, hR, hK, hKU⟩ := exists_compact_parabolic_box p U hU z
  have hIntOuter := (hRaw.1.integrableOn_compact hU hK hKU).1
  have hQmem := symmetricParabolicBox_mem_nhds p z.val hR
  have hsmall := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eventually_subset p z.val
    (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) hQmem
  have hIntEv : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Integrable u (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)) := by
    filter_upwards [hsmall] with r hsub
    have hIntOn : IntegrableOn u (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) volume :=
      hIntOuter.mono_set (hsub.trans subset_closure)
    exact hIntOn
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hsmallAvg := hLeb.eventually (Iio_mem_nhds hε)
  filter_upwards [hsmallAvg, hIntEv, self_mem_nhdsWithin] with r hrAvg hrInt hrpos
  have hbound := average_deviation_bound p u z.val hrpos hrInt
  have hdist : dist (parabolicAverage p u z.val r u) (u z.val) < ε := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hbound (by simpa [parabolicAverage, PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox] using hrAvg)
  exact hdist

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.canonicalLower_le_at_parabolicLebesguePoint {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U u G)
    (hLower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y)
    (z : U) (hLeb : PParabolic.Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint p u z.val) :
    PParabolic.essLiminf U u z ≤ (u z.val : EReal) := by
  have hWeak : PParabolic.IsWeakSupersolution p U u := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRaw))
  obtain ⟨_, _, hrep, _⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.canonical_representative_initial_paragraph _hn p U hU u hWeak hLower
  have hmean := Wiener.LocalEnergy.Weak.parabolic_average_tendsto_value p U hU u G hRaw z hLeb
  apply le_of_not_gt
  intro hbad
  have hbad' : (u z.val : EReal) <
      ⨆ r : {r : ℝ // 0 < r ∧
        IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)) ∧
        closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) ⊆ U},
        essInf (fun y => (u y : EReal))
          (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r.val)) := by
    rw [← hrep z]
    exact hbad
  obtain ⟨ρ, hρbad⟩ := (lt_iSup_iff).mp hbad'
  obtain ⟨c, huc, hcρ⟩ := EReal.exists_between_coe_real hρbad
  have hAEρE : ∀ᵐ y ∂volume.restrict
      (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val ρ.val),
      (c : EReal) < (u y : EReal) := ae_lt_of_lt_essInf hcρ
  have hAEρ : ∀ᵐ y ∂volume.restrict
      (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val ρ.val), c ≤ u y :=
    hAEρE.mono fun _ hy => (EReal.coe_lt_coe_iff.mp hy).le
  obtain ⟨S, hS, hSK, hSU⟩ := Wiener.LocalEnergy.Weak.exists_compact_parabolic_box p U hU z
  have hIntOuter := (hRaw.1.integrableOn_compact hU hSK hSU).1
  have hsmallS := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eventually_subset p z.val
    (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val S) (Wiener.LocalEnergy.Weak.symmetricParabolicBox_mem_nhds p z.val hS)
  have hρpos : 0 < ρ.val := ρ.property.1
  have hsmallρ := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eventually_subset p z.val
    (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val ρ.val)
    (Wiener.LocalEnergy.Weak.symmetricParabolicBox_mem_nhds p z.val hρpos)
  have hucReal : u z.val < c := EReal.coe_lt_coe_iff.mp huc
  have hmeanlt := hmean.eventually (Iio_mem_nhds hucReal)
  obtain ⟨r, ⟨hsubS, ⟨hsubρ, ⟨hrmean, hrpos'⟩⟩⟩⟩ :=
    (hsmallS.and (hsmallρ.and (hmeanlt.and self_mem_nhdsWithin))).exists
  have hrpos : 0 < r := by simpa using hrpos'
  have hIntOn : IntegrableOn u (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) volume :=
    hIntOuter.mono_set (hsubS.trans subset_closure)
  have hInt : Integrable u
      (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)) := hIntOn
  have hrestrict : volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) ≤
      volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val ρ.val) :=
    Measure.restrict_mono hsubρ le_rfl
  have hAEsmall := (Measure.absolutelyContinuous_of_le hrestrict).ae_le hAEρ
  have hmeanlower := Wiener.LocalEnergy.Weak.average_ge_of_ae_lower p u z.val hrpos hInt hAEsmall
  exact (not_le_of_gt hrmean) hmeanlower

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.canonical_representative_strict_drop_measure_choices {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U u G)
    (hLower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y)
    (z : U)
    (hstrict : PParabolic.essLiminf U u z < (u z.val : EReal)) :
    ∃ (R μ M a c ν : ℝ),
      0 < R ∧
      IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R)) ∧
      closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ U ∧
      ((μ : EReal) = essInf (fun y => (u y : EReal))
        (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R))) ∧
      (∀ᵐ y ∂volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R), μ ≤ u y) ∧
      (↑μ ≤ PParabolic.essLiminf U u z) ∧
      (PParabolic.essLiminf U u z < ((μ+M : ℝ) : EReal)) ∧
      (((μ+M : ℝ) : EReal) < (u z.val : EReal)) ∧
      0 < M ∧ 0 < a ∧ a < 1 ∧
      PParabolic.essLiminf U u z < ((μ+a*M : ℝ) : EReal) ∧
      0 < c ∧ c < 1 ∧ 0 < ν ∧ ν < 1 ∧
      (∀ (U' : Set (PParabolic.Space n × ℝ)), IsOpen U' →
        ∀ (x₀ : PParabolic.Space n) (t₀ r μ' : ℝ), 0 < r →
        closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) ⊆ U' →
        ∀ (u' : PParabolic.Space n × ℝ → ℝ) (G' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p U' u' G' →
        (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p), μ' ≤ u' y) →
        volume {y | y ∈ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p ∧ u' y ≤ μ'+M} ≤
          ENNReal.ofReal ν * volume (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) →
        ∀ᵐ y ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ (c*r) p), μ'+a*M ≤ u' y) := by
  obtain ⟨V, hV, m, hmV⟩ := hLower z.val z.property
  obtain ⟨O, hOV, hOopen, hzO⟩ := mem_nhds_iff.mp hV
  let W := O ∩ U
  have hWopen : IsOpen W := hOopen.inter hU
  have hzW : z.val ∈ W := ⟨hzO, z.property⟩
  let zW : W := ⟨z.val, hzW⟩
  obtain ⟨R, hR, hK, hRW⟩ := Wiener.LocalEnergy.Weak.exists_compact_parabolic_box p W hWopen zW
  have hRU : closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ U :=
    hRW.trans Set.inter_subset_right
  have hRO : closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ O :=
    hRW.trans Set.inter_subset_left
  have hQsubsetInter : PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R ⊆ O ∩ U := by
    intro y hy
    exact ⟨hRO (subset_closure hy), hRU (subset_closure hy)⟩
  have hOmeasure : (volume.restrict U).restrict O ≤ (volume.restrict U).restrict V :=
    Measure.restrict_mono hOV le_rfl
  have hmO : ∀ᵐ y ∂(volume.restrict U).restrict O, m ≤ u y :=
    (Measure.absolutelyContinuous_of_le hOmeasure).ae_le hmV
  have hQac : volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ≪
      (volume.restrict U).restrict O := by
    rw [Measure.restrict_restrict]
    · exact (Measure.restrict_mono hQsubsetInter le_rfl).absolutelyContinuous
    · exact hOopen.measurableSet
  have hmQ : ∀ᵐ y ∂volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R),
      m ≤ u y := hQac.ae_le hmO
  let μE := essInf (fun y => (u y : EReal))
    (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R))
  have hmLEμ : (m : EReal) ≤ μE :=
    le_essInf_of_ae_le (m : EReal) (hmQ.mono fun _ hy => EReal.coe_le_coe_iff.mpr hy)
  have hWeak : PParabolic.IsWeakSupersolution p U u := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRaw))
  obtain ⟨_, _, hrep, _⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.canonical_representative_initial_paragraph hn p U hU u hWeak hLower
  have hμLEstar : μE ≤ PParabolic.essLiminf U u z := by
    rw [hrep z]
    exact le_iSup_of_le ⟨R, hR, hK, hRU⟩ le_rfl
  have hμLtU : μE < (u z.val : EReal) := lt_of_le_of_lt hμLEstar hstrict
  have huLtTop : (u z.val : EReal) < ⊤ := by simp
  have hμtop : μE ≠ ⊤ := ne_of_lt (hμLtU.trans huLtTop)
  have hbotm : (⊥ : EReal) < (m : EReal) := by simp
  have hμbot : μE ≠ ⊥ := by
    intro h
    rw [h] at hmLEμ
    have hmBot : (m : EReal) ≤ (⊥ : EReal) := hmLEμ
    exact (not_le_of_gt hbotm) hmBot
  let μ := μE.toReal
  have hμcast : (μ : EReal) = μE := EReal.coe_toReal hμtop hμbot
  have hfloor : ∀ᵐ y ∂volume.restrict
      (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R), μ ≤ u y := by
    have hae : ∀ᵐ y ∂volume.restrict
        (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R), μE ≤ (u y : EReal) := ae_essInf_le
    filter_upwards [hae] with y hy
    rw [← hμcast] at hy
    exact EReal.coe_le_coe_iff.mp hy
  let uStar := PParabolic.essLiminf U u z
  have huStarTop : uStar ≠ ⊤ := ne_of_lt (hstrict.trans huLtTop)
  have hbotμ : (⊥ : EReal) < (μ : EReal) := by
    rw [hμcast]
    exact lt_of_lt_of_le hbotm hmLEμ
  have huStarBot : uStar ≠ ⊥ := by
    intro h
    have hμBot' : μE ≤ (⊥ : EReal) := hμLEstar.trans (le_of_eq h)
    have hμBot : (μ : EReal) ≤ (⊥ : EReal) := by
      rw [hμcast]
      exact hμBot'
    exact (not_le_of_gt hbotμ) hμBot
  have huStarCast : (uStar.toReal : EReal) = uStar :=
    EReal.coe_toReal huStarTop huStarBot
  have hμLEstarReal : μ ≤ uStar.toReal := by
    have hle : (μ : EReal) ≤ (uStar.toReal : EReal) := by
      rw [hμcast, huStarCast]
      exact hμLEstar
    exact EReal.coe_le_coe_iff.mp hle
  have huStarLt : uStar.toReal < u z.val := by
    have hlt : (uStar.toReal : EReal) < (u z.val : EReal) := by
      rw [huStarCast]
      exact hstrict
    exact EReal.coe_lt_coe_iff.mp hlt
  let M := (uStar.toReal + u z.val) / 2 - μ
  have hM : 0 < M := by dsimp [M]; linarith
  have hμMlower : uStar.toReal < μ+M := by dsimp [M]; linarith
  have hμMupper : μ+M < u z.val := by dsimp [M]; linarith
  have hratio0 : 0 ≤ (uStar.toReal-μ)/M :=
    div_nonneg (sub_nonneg.mpr hμLEstarReal) hM.le
  have hratio1 : (uStar.toReal-μ)/M < 1 := by
    apply (div_lt_one hM).2
    linarith
  let a := ((uStar.toReal-μ)/M+1)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hratioA : (uStar.toReal-μ)/M < a := by dsimp [a]; linarith
  have hdiff : uStar.toReal-μ < a*M := (div_lt_iff₀ hM).mp hratioA
  have hmuA : uStar.toReal < μ+a*M := by linarith
  obtain ⟨c, hc, hc1, hmeasureToPoint⟩ := PParabolic.IsWeakSupersolutionWith.measure_to_point p
  obtain ⟨ν, hν, hν1, hbound⟩ := hmeasureToPoint n hn a M ha ha1 hM
  refine ⟨R, μ, M, a, c, ν, hR, hK, hRU, ?_, hfloor, ?_, ?_, ?_, hM, ha, ha1,
    ?_, hc, hc1, hν, hν1, hbound⟩
  · exact hμcast
  · rw [hμcast]
    exact hμLEstar
  · change uStar < ((μ+M : ℝ) : EReal)
    rw [← huStarCast]
    exact EReal.coe_lt_coe_iff.mpr hμMlower
  · exact EReal.coe_lt_coe_iff.mpr hμMupper
  · change uStar < ((μ+a*M : ℝ) : EReal)
    rw [← huStarCast]
    exact EReal.coe_lt_coe_iff.mpr hmuA

end Wiener.LocalEnergy.Weak
