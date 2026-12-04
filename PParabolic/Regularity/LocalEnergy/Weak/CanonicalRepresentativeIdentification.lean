/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Regularity.LocalEnergy.Weak.CanonicalRepresentativeChoices
public import PParabolic.Regularity.Degenerate.MeasureToPoint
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

private theorem symmetricBox_eq_measureToPointCylinder {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) (r : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r =
      PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.1 z.2 r p := by
  ext y
  change ((∀ i, |y.1 i-z.1 i| < r) ∧ |y.2-z.2| < r^p.val) ↔
    (∀ i, |y.1 i-z.1 i| < r) ∧
      (z.2-Real.rpow r p.val < y.2 ∧ y.2 < z.2+Real.rpow r p.val)
  constructor
  · rintro ⟨hx, ht⟩
    have hp : r^p.val = Real.rpow r p.val := rfl
    have ht' : -Real.rpow r p.val < y.2-z.2 ∧ y.2-z.2 < Real.rpow r p.val := by
      simpa only [hp] using abs_lt.mp ht
    exact ⟨hx, by linarith, by linarith⟩
  · rintro ⟨hx, ht₁, ht₂⟩
    have hp : r^p.val = Real.rpow r p.val := rfl
    have ht' : -Real.rpow r p.val < y.2-z.2 ∧ y.2-z.2 < Real.rpow r p.val := by
      constructor <;> linarith
    exact ⟨hx, by simpa only [hp] using abs_lt.mpr ht'⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.canonical_representative_small_low_set_radius {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U u G) (z : U)
    (R μ M ν : ℝ)
    (hR : 0 < R)
    (hK : IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R)))
    (hRU : closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ U)
    (hν : 0 < ν) (hgap : μ + M < u z.val)
    (hLeb : PParabolic.Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint p u z.val) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      volume {y | y ∈ PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r ∧ u y ≤ μ+M} <
        ENNReal.ofReal ν * volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) := by
  let δ := u z.val - (μ+M)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hε : 0 < ν*δ := mul_pos hν hδ
  change Tendsto (fun r : ℝ =>
    (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)).toReal⁻¹ *
      ∫ y in PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r, |u y-u z.val|)
    (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) at hLeb
  have hsmallAvg := hLeb.eventually (Iio_mem_nhds hε)
  have hradius := Ioo_mem_nhdsGT hR
  obtain ⟨r, hrpair⟩ := (hsmallAvg.and hradius).exists
  have hr : 0 < r := by simpa using hrpair.2.1
  have hrR : r < R := hrpair.2.2
  have havgsmall := hrpair.1
  let Q := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r
  let A := {y | u y ≤ μ+M}
  let V := (volume Q).toReal
  have hQvol : volume Q =
      ENNReal.ofReal ((2*r)^n * (2*Real.rpow r p.val)) := by
    dsimp only [Q]
    rw [Wiener.LocalEnergy.Weak.symmetricBox_eq_measureToPointCylinder p z.val r]
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCylinder_volume p z.val.1 z.val.2 hr.le
  have hQvolfin : volume Q < ∞ := by
    rw [hQvol]
    exact ENNReal.ofReal_lt_top
  have hQvolpos : 0 < volume Q := by
    rw [hQvol]
    apply ENNReal.ofReal_pos.mpr
    exact mul_pos (pow_pos (mul_pos (by norm_num) hr) n)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr p.val))
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQvolfin.ne
  have hQR : Q ⊆ PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R := by
    intro y hy
    rcases hy with ⟨hx, ht⟩
    refine ⟨fun i => lt_of_lt_of_le (hx i) (le_of_lt hrR), ?_⟩
    exact lt_of_lt_of_le ht (Real.rpow_le_rpow hr.le hrR.le p.pos.le)
  have hqu : Q ⊆ U := fun y hy => hRU (subset_closure (hQR hy))
  have hIntOuter := (hRaw.1.integrableOn_compact hU hK hRU).1
  have hIntQ : Integrable u (volume.restrict Q) :=
    hIntOuter.mono_set (hQR.trans subset_closure)
  have hIntDiff : Integrable (fun y => u y-u z.val) (volume.restrict Q) :=
    hIntQ.sub (integrable_const (u z.val))
  have hIntAbs : Integrable (fun y => |u y-u z.val|) (volume.restrict Q) := by
    simpa only [Real.norm_eq_abs] using hIntDiff.norm
  have hQopen : IsOpen Q := by
    dsimp only [Q]
    rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z.val r hr]
    exact Metric.isOpen_ball.preimage (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).continuous
  have hAnull : NullMeasurableSet A (volume.restrict Q) := by
    dsimp only [A]
    exact nullMeasurableSet_le hIntQ.aestronglyMeasurable.aemeasurable aemeasurable_const
  have hAvol :
      volume {y | y ∈ Q ∧ u y ≤ μ+M} = (volume.restrict Q) A := by
    rw [Measure.restrict_apply' hQopen.measurableSet]
    congr 1
    ext y
    simp [A, and_comm]
  have hVpos : 0 < V := by
    dsimp only [V]
    exact ENNReal.toReal_pos (ne_of_gt hQvolpos) hQvolfin.ne
  have hVeq : V = (volume Q).toReal := rfl
  have hsetLower :
      δ * ((volume.restrict Q) A).toReal ≤
        ∫ y in A, |u y-u z.val| ∂(volume.restrict Q) := by
    calc
      δ * ((volume.restrict Q) A).toReal =
          ∫ y in A, δ ∂(volume.restrict Q) := by
            rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
            ring
      _ ≤ ∫ y in A, |u y-u z.val| ∂(volume.restrict Q) := by
        apply setIntegral_mono_on₀ (integrable_const _) hIntAbs.integrableOn hAnull
        intro y hy
        change u y ≤ μ+M at hy
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_trans hy hgap.le))]
        dsimp only [δ]
        linarith
  have hsetLe :
      (∫ y in A, |u y-u z.val| ∂(volume.restrict Q)) ≤
        ∫ y, |u y-u z.val| ∂(volume.restrict Q) :=
    setIntegral_le_integral hIntAbs (Eventually.of_forall (fun _ => abs_nonneg _))
  have hlowSubset : {y | y ∈ Q ∧ u y ≤ μ+M} ⊆ Q := fun _ hy => hy.1
  have hlowfin : volume {y | y ∈ Q ∧ u y ≤ μ+M} ≠ ∞ :=
    ne_top_of_le_ne_top hQvolfin.ne (measure_mono hlowSubset)
  have hsmall :
      volume {y | y ∈ Q ∧ u y ≤ μ+M} < ENNReal.ofReal ν * volume Q := by
    by_contra hnot
    have hmass : ENNReal.ofReal ν * volume Q ≤ volume {y | y ∈ Q ∧ u y ≤ μ+M} :=
      le_of_not_gt hnot
    have hmassReal := ENNReal.toReal_mono hlowfin hmass
    have hratio : ν * V ≤ ((volume.restrict Q) A).toReal := by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hν.le, hVeq, ← hAvol]
        using hmassReal
    have hI : δ*(ν*V) ≤ ∫ y, |u y-u z.val| ∂(volume.restrict Q) := by
      calc
        δ*(ν*V) ≤ δ*((volume.restrict Q) A).toReal :=
          mul_le_mul_of_nonneg_left hratio hδ.le
        _ ≤ ∫ y in A, |u y-u z.val| ∂(volume.restrict Q) := hsetLower
        _ ≤ ∫ y, |u y-u z.val| ∂(volume.restrict Q) := hsetLe
    have hI' : (ν*δ)*V ≤ ∫ y, |u y-u z.val| ∂(volume.restrict Q) := by
      nlinarith [hI]
    have havgLower : ν*δ ≤ V⁻¹ * ∫ y, |u y-u z.val| ∂(volume.restrict Q) := by
      calc
        ν*δ ≤ (∫ y, |u y-u z.val| ∂(volume.restrict Q)) / V :=
          (le_div_iff₀ hVpos).2 hI'
        _ = V⁻¹ * ∫ y, |u y-u z.val| ∂(volume.restrict Q) := by ring
    have havgsmall' :
        V⁻¹ * ∫ y, |u y-u z.val| ∂(volume.restrict Q) < ν*δ := by
      simpa only [V, Q] using havgsmall
    exact (not_lt_of_ge havgLower) havgsmall'
  refine ⟨r, hr, hrR, ?_⟩
  simpa only [Q] using hsmall

private theorem symmetricBox_subset_of_radii {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r ⊆
      PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z R := by
  intro y hy
  rcases hy with ⟨hx, ht⟩
  have hpow : r^p.val ≤ R^p.val := by
    rw [show r^p.val = Real.rpow r p.val by rfl,
      show R^p.val = Real.rpow R p.val by rfl]
    exact Real.rpow_le_rpow hr hrR p.pos.le
  exact ⟨fun i => lt_of_lt_of_le (hx i) hrR, lt_of_lt_of_le ht hpow⟩

private theorem canonical_representative_contradiction_of_strict_drop {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U u G)
    (hLower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y)
    (z : U) (hLeb : PParabolic.Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint p u z.val)
    (hstrict : PParabolic.essLiminf U u z < (u z.val : EReal)) : False := by
  obtain ⟨R, μ, M, a, c, ν, hR, hK, hRU, _, hfloor, _, _, hμMltu,
    hM, ha, ha1, hstarLt, hc, hc1, hν, hν1, hbound⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.canonical_representative_strict_drop_measure_choices hn p U hU u G hRaw hLower z hstrict
  have hgap : μ+M < u z.val := EReal.coe_lt_coe_iff.mp hμMltu
  obtain ⟨r, hr, hrR, hsmall⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.canonical_representative_small_low_set_radius p U hU u G hRaw z
      R μ M ν hR hK hRU hν hgap hLeb
  let Qr := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r
  let QR := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R
  let Qcr := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val (c*r)
  have hboxr := symmetricBox_eq_measureToPointCylinder p z.val r
  have hboxR := symmetricBox_eq_measureToPointCylinder p z.val R
  have hboxcr := symmetricBox_eq_measureToPointCylinder p z.val (c*r)
  have hsmallC :
      volume {y | y ∈ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p ∧ u y ≤ μ+M} <
        ENNReal.ofReal ν * volume (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p) := by
    simpa only [← hboxr] using hsmall
  have hfloorR : ∀ᵐ y ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 R p), μ ≤ u y := by
    simpa only [← hboxR] using hfloor
  have hsubrR : Qr ⊆ QR := by
    dsimp only [Qr, QR]
    exact symmetricBox_subset_of_radii p z.val hr.le hrR.le
  have hsubC : PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p ⊆
      PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 R p := by
    simpa only [← hboxr, ← hboxR] using hsubrR
  have hclosureR : closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 R p) ⊆ U := by
    simpa only [← hboxR] using hRU
  have hclosureSmall :
      closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p) ⊆ U :=
    (closure_mono hsubC).trans hclosureR
  have hrestrict : volume.restrict
      (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p) ≤
        volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 R p) :=
    Measure.restrict_mono hsubC le_rfl
  have hfloorSmall : ∀ᵐ y ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p), μ ≤ u y :=
    (Measure.absolutelyContinuous_of_le hrestrict).ae_le hfloorR
  have hsmallLe :
      volume {y | y ∈ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p ∧ u y ≤ μ+M} ≤
        ENNReal.ofReal ν * volume (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p) :=
    hsmallC.le
  have hpoint : ∀ᵐ y ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 (c*r) p), μ+a*M ≤ u y :=
    hbound U hU z.val.1 z.val.2 r μ hr hclosureSmall u G hRaw hfloorSmall hsmallLe
  have hcr : 0 < c*r := mul_pos hc hr
  have hcrR : c*r < R := by
    calc
      c*r < 1*r := mul_lt_mul_of_pos_right hc1 hr
      _ = r := one_mul r
      _ < R := hrR
  have hsubcrR : Qcr ⊆ QR := by
    dsimp only [Qcr, QR]
    exact symmetricBox_subset_of_radii p z.val hcr.le hcrR.le
  have hsubCr : PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 (c*r) p ⊆
      PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 R p := by
    simpa only [← hboxcr, ← hboxR] using hsubcrR
  have hclosureCr :
      closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 (c*r) p) ⊆ U :=
    (closure_mono hsubCr).trans hclosureR
  have hcompactR : IsCompact (closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 R p)) := by
    simpa only [← hboxR] using hK
  have hcompactCr : IsCompact
      (closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 (c*r) p)) :=
    hcompactR.of_isClosed_subset isClosed_closure (closure_mono hsubCr)
  have hrep : PParabolic.essLiminf U u z =
      ⨆ ρ : {ρ : ℝ // 0 < ρ ∧
        IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val ρ)) ∧
        closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val ρ) ⊆ U},
        essInf (fun y => (u y : EReal))
          (volume.restrict (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val ρ.val)) := by
    have hWeak : PParabolic.IsWeakSupersolution p U u := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRaw))
    obtain ⟨_, _, hrep, _⟩ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.canonical_representative_initial_paragraph hn p U hU u hWeak hLower
    exact hrep z
  have hcompactSym : IsCompact (closure Qcr) := by
    simpa only [← hboxcr] using hcompactCr
  have hclosureSym : closure Qcr ⊆ U := by
    simpa only [← hboxcr] using hclosureCr
  have hpointSym : ∀ᵐ y ∂volume.restrict Qcr, μ+a*M ≤ u y := by
    simpa only [← hboxcr] using hpoint
  have hess : (μ+a*M : EReal) ≤
      essInf (fun y => (u y : EReal)) (volume.restrict Qcr) :=
    le_essInf_of_ae_le _
      (hpointSym.mono fun _ hy => EReal.coe_le_coe_iff.mpr hy)
  have hcanonical : (μ+a*M : EReal) ≤ PParabolic.essLiminf U u z := by
    rw [hrep]
    exact le_iSup_of_le ⟨c*r, hcr, hcompactSym, hclosureSym⟩ hess
  exact (not_le_of_gt hstarLt) hcanonical

private theorem canonical_representative_value_le_canonicalLower {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U u G)
    (hLower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y)
    (z : U) (hLeb : PParabolic.Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint p u z.val) :
    (u z.val : EReal) ≤ PParabolic.essLiminf U u z := by
  by_contra hnot
  have hstrict : PParabolic.essLiminf U u z < (u z.val : EReal) :=
    lt_of_not_ge hnot
  exact (canonical_representative_contradiction_of_strict_drop
    hn p U hU u G hRaw hLower z hLeb hstrict).elim

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.canonical_representative_identification_at_parabolicLebesguePoint {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p U u G)
    (hLower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y)
    (z : U) (hLeb : PParabolic.Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint p u z.val) :
    PParabolic.essLiminf U u z = (u z.val : EReal) := by
  apply le_antisymm
  · exact PParabolic.Regularity.Internal.LocalEnergy.Weak.canonicalLower_le_at_parabolicLebesguePoint hn p U hU u G hRaw hLower z hLeb
  · exact Wiener.LocalEnergy.Weak.canonical_representative_value_le_canonicalLower hn p U hU u G hRaw hLower z hLeb

end Wiener.LocalEnergy.Weak
