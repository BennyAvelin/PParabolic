/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Regularity.Continuity.PerronLegacy.CenteredMeasureToPoint
public import PParabolic.Supersolutions.Resolutivity.Perron.CanonicalRepresentativeSuprema
public import PParabolic.Regularity.Continuity.PerronLegacy.DifferentiationInput
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Supersolutions.LocalRestriction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron


public section
noncomputable section

open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

namespace Wiener.Resolutivity.Perron

private theorem symmetricBox_eq_measureToPointCylinder {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) (r : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r =
      PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.1 z.2 r p := by
  ext y
  change ((∀ i, |y.1 i-z.1 i| < r) ∧ |y.2-z.2| < r^p.val) ↔
    ((∀ i, |y.1 i-z.1 i| < r) ∧
      (z.2-Real.rpow r p.val < y.2 ∧ y.2 < z.2+Real.rpow r p.val))
  have hp : r^p.val = Real.rpow r p.val := rfl
  constructor
  · rintro ⟨hx, ht⟩
    have ht' : -Real.rpow r p.val < y.2-z.2 ∧ y.2-z.2 < Real.rpow r p.val := by
      simpa only [hp] using abs_lt.mp ht
    exact ⟨hx, by constructor <;> linarith⟩
  · rintro ⟨hx, ht₁, ht₂⟩
    have ht' : -Real.rpow r p.val < y.2-z.2 ∧ y.2-z.2 < Real.rpow r p.val := by
      constructor <;> linarith
    exact ⟨hx, by simpa only [hp] using abs_lt.mpr ht'⟩

private theorem symmetricBox_subset_of_radii {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.Space n × ℝ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z r ⊆
      PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z R := by
  intro y hy
  have hpow : r^p.val ≤ R^p.val := by
    rw [show r^p.val = Real.rpow r p.val by rfl,
      show R^p.val = Real.rpow R p.val by rfl]
    exact Real.rpow_le_rpow hr hrR p.pos.le
  exact ⟨fun i => (hy.1 i).trans_le hrR, hy.2.trans_le hpow⟩

/-- Assuming `hu` is the weak supersolution condition and `hloc` gives local
essential boundedness, the canonical lower representative is finite everywhere,
lower semicontinuous, and equal to `u` almost everywhere. It also has the stated
local essential-infimum characterization in every spatial dimension. -/
theorem _root_.PParabolic.Supersolutions.Internal.Resolutivity.Perron.canonical_representative_identification_all_dimensions {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hloc : ∀ z : U, ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ z.val ∈ O ∧ O ⊆ U ∧
      ∃ M : ℝ, ∀ᵐ y ∂volume.restrict O, |u y| ≤ M) :
    (∀ z : U, PParabolic.essLiminf U u z ≠ ⊥ ∧
      PParabolic.essLiminf U u z ≠ ⊤) ∧
    LowerSemicontinuous (fun z : U =>
      (PParabolic.essLiminf U u z).toReal) ∧
    (∀ᵐ y ∂volume.restrict U, ∀ hy : y ∈ U,
      (PParabolic.essLiminf U u ⟨y,hy⟩).toReal = u y) ∧
    (∀ z : U,
      (PParabolic.essLiminf U u z).toReal =
        (⨆ s : Set (PParabolic.Space n × ℝ), ⨆ _hs : s ∈ 𝓝 z.val,
          essInf (fun y => (u y : EReal))
            ((volume.restrict U).restrict s)).toReal) ∧
    (∀ z : U, ∃ R : ℝ, 0 < R ∧
      IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R)) ∧
      closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ U ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        (PParabolic.essLiminf U u z).toReal =
          sSup (Set.range fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ ≤ r} =>
            essInf u (volume.restrict
              (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val ρ.val)))) := by
  have hsource := PParabolic.Supersolutions.Internal.LocalEnergy.Weak.canonical_lower_source_suprema p U hU u hloc
  rcases hsource with ⟨hcofinal, hfinite, hneighborhoods, hsmallFormula, hlsc⟩

  have hsmallR : ∀ z : U, ∃ R : ℝ, 0 < R ∧
      IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R)) ∧
      closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ U ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        (PParabolic.essLiminf U u z).toReal =
          sSup (Set.range fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ ≤ r} =>
            essInf u (volume.restrict
              (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val ρ.val))) := by
    intro z
    obtain ⟨O, hO, hzO, hOU, M₀, hM₀⟩ := hloc z
    obtain ⟨R, M, hR, hK, hRU, _, hbound⟩ :=
      PParabolic.Supersolutions.Internal.LocalEnergy.Weak.exists_centered_radius_with_local_bound p U hU u z
        ⟨O, hO, hzO, hOU, M₀, hM₀⟩
    refine ⟨R, hR, hK, hRU, ?_⟩
    intro r hr hrR
    let QR := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R
    let Qr := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r
    have hsub : Qr ⊆ QR := Wiener.Resolutivity.Perron.symmetricBox_subset_of_radii p z.val hr.le hrR
    have hKr : IsCompact (closure Qr) :=
      hK.of_isClosed_subset isClosed_closure (closure_mono hsub)
    have hUr : closure Qr ⊆ U := (closure_mono hsub).trans hRU
    have hboundr : ∀ᵐ y ∂volume.restrict Qr, |u y| ≤ M :=
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono_set volume hsub)).ae_le hbound
    exact hsmallFormula z r hr hKr hUr ⟨M, hboundr⟩

  have hLower : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ u y := by
    intro z hz
    obtain ⟨O, hO, hzO, hOU, M, hM⟩ := hloc ⟨z,hz⟩
    refine ⟨O, hO.mem_nhds hzO, -M, ?_⟩
    have hmeasure : (volume.restrict U).restrict O = volume.restrict O := by
      rw [Measure.restrict_restrict hO.measurableSet]
      rw [Set.inter_eq_left.mpr hOU]
    rw [hmeasure]
    filter_upwards [hM] with y hy
    exact (abs_le.mp hy).1

  have hparabolic :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.perron_parabolic_differentiation_low_set p U hU u hu hLower
  rcases hparabolic with ⟨_, ⟨G, hRaw, hLebAE⟩⟩

  have hle_at_point (z : U)
      (hLeb : PParabolic.Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint p u z.val) :
      PParabolic.essLiminf U u z ≤ (u z.val : EReal) := by
    by_contra hnot
    have hbad : (u z.val : EReal) <
        PParabolic.essLiminf U u z := lt_of_not_ge hnot
    rw [hcofinal z] at hbad
    obtain ⟨ρ, hρbad⟩ := (lt_iSup_iff).mp hbad
    obtain ⟨c, huc, hcρ⟩ := EReal.exists_between_coe_real hρbad
    have hρ : 0 < ρ.val := ρ.property.1
    let Qρ := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val ρ.val
    have hfloorE : ∀ᵐ y ∂volume.restrict Qρ, (c : EReal) < (u y : EReal) :=
      ae_lt_of_lt_essInf hcρ
    have hfloor : ∀ᵐ y ∂volume.restrict Qρ, c ≤ u y :=
      hfloorE.mono fun _ hy => (EReal.coe_lt_coe_iff.mp hy).le
    have hQopen : IsOpen Qρ := by
      change IsOpen (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val ρ.val)
      rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z.val ρ.val hρ]
      exact Metric.isOpen_ball.preimage
        (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).continuous
    have hzQ : z.val ∈ Qρ := by
      change (∀ i, |z.val.1 i-z.val.1 i| < ρ.val) ∧
        |z.val.2-z.val.2| < ρ.val^p.val
      constructor
      · intro i
        simpa using hρ
      · simpa using (Real.rpow_pos_of_pos hρ p.val)
    have hQmem : Qρ ∈ 𝓝 z.val := hQopen.mem_nhds hzQ
    have hsmall := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eventually_subset
      p z.val Qρ hQmem
    change Tendsto (fun r : ℝ =>
      (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)).toReal⁻¹ *
        ∫ y, |u y-u z.val| ∂volume.restrict
          (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) at hLeb
    have hδ : 0 < c-u z.val := by
      exact sub_pos.mpr (EReal.coe_lt_coe_iff.mp huc)
    have havg := hLeb.eventually (Iio_mem_nhds hδ)
    obtain ⟨r, ⟨hQrsub, ⟨havg, hrpos'⟩⟩⟩ :=
      (hsmall.and (havg.and self_mem_nhdsWithin)).exists
    have hr : 0 < r := by simpa using hrpos'
    let Qr := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r
    have hfloorR : ∀ᵐ y ∂volume.restrict Qr, c ≤ u y :=
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono_set volume hQrsub)).ae_le hfloor
    have hRawInt := (hRaw.1.integrableOn_compact hU ρ.property.2.1 ρ.property.2.2).1
    have hInt : Integrable u (volume.restrict Qr) :=
      hRawInt.mono_set (hQrsub.trans subset_closure)
    have hAbsLower : ∀ᵐ y ∂volume.restrict Qr,
        c-u z.val ≤ |u y-u z.val| := by
      filter_upwards [hfloorR] with y hy
      have hnonneg : 0 ≤ u y-u z.val := by linarith [EReal.coe_lt_coe_iff.mp huc]
      rw [abs_of_nonneg hnonneg]
      linarith
    have hvol : volume Qr = ENNReal.ofReal
        ((2*r)^n * (2*Real.rpow r p.val)) := by
      dsimp only [Qr]
      rw [Wiener.Resolutivity.Perron.symmetricBox_eq_measureToPointCylinder p z.val r]
      exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCylinder_volume p z.val.1 z.val.2 hr.le
    have hvolfin : (volume.restrict Qr) Set.univ < ∞ := by
      rw [Measure.restrict_apply_univ, hvol]
      exact ENNReal.ofReal_lt_top
    have hIntDiff : Integrable (fun y => u y-u z.val) (volume.restrict Qr) :=
      hInt.sub (integrable_const_iff.mpr (Or.inr ⟨hvolfin⟩))
    have hIntAbs : Integrable (fun y => |u y-u z.val|) (volume.restrict Qr) := by
      simpa only [Real.norm_eq_abs] using hIntDiff.norm
    have hconstInt : Integrable (fun _ : PParabolic.Space n × ℝ => c-u z.val)
        (volume.restrict Qr) :=
      integrable_const_iff.mpr (Or.inr ⟨hvolfin⟩)
    let V := (volume Qr).toReal
    have hVpos : 0 < V := by
      dsimp only [V]
      rw [hvol]
      apply ENNReal.toReal_pos
      · apply ne_of_gt
        apply ENNReal.ofReal_pos.mpr
        exact mul_pos
          (pow_pos (mul_pos (by norm_num) hr) n)
          (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr p.val))
      · exact ENNReal.ofReal_ne_top
    have hmeasure : (volume.restrict Qr).real Set.univ = V := by
      rw [measureReal_def, Measure.restrict_apply_univ]
    have hmono := integral_mono_ae hconstInt hIntAbs hAbsLower
    rw [integral_const, hmeasure, smul_eq_mul] at hmono
    have hmean : c-u z.val ≤ V⁻¹ *
        ∫ y, |u y-u z.val| ∂volume.restrict Qr := by
      calc
        c-u z.val ≤
            (∫ y, |u y-u z.val| ∂volume.restrict Qr) / V :=
          (le_div_iff₀ hVpos).2 (by simpa [mul_comm] using hmono)
        _ = V⁻¹ * ∫ y, |u y-u z.val| ∂volume.restrict Qr := by ring
    have havg' : V⁻¹ *
        ∫ y, |u y-u z.val| ∂volume.restrict Qr < c-u z.val := by
      simpa only [V, Qr] using havg
    exact (not_lt_of_ge hmean) havg'

  have hidentify (z : U)
      (hLeb : PParabolic.Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint p u z.val)
      (hdrop : PParabolic.essLiminf U u z <
        (u z.val : EReal) →
        ∃ R μ M a : ℝ, 0 < R ∧
          IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R)) ∧
          closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ U ∧
          (∀ᵐ y ∂volume.restrict
            (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R), μ ≤ u y) ∧
          (μ : EReal) ≤ PParabolic.essLiminf U u z ∧
          PParabolic.essLiminf U u z < ((μ+M : ℝ) : EReal) ∧
          ((μ+M : ℝ) : EReal) < (u z.val : EReal) ∧ 0 < M ∧ 0 < a ∧ a < 1 ∧
          PParabolic.essLiminf U u z < ((μ+a*M : ℝ) : EReal) ∧
          ∀ ν : ℝ, 0 < ν → ∃ r : ℝ, 0 < r ∧ r < R ∧
            volume {y | y ∈ PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r ∧
              u y ≤ μ+M} < ENNReal.ofReal ν *
                volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)):
      PParabolic.essLiminf U u z = (u z.val : EReal) := by
    apply le_antisymm
    · exact hle_at_point z hLeb
    · by_contra hnot
      have hstrict : PParabolic.essLiminf U u z <
          (u z.val : EReal) := lt_of_not_ge hnot
      rcases hdrop hstrict with
        ⟨R, μ, M, a, hR, hK, hRU, hfloor, _, hstarLtM, _, hM, ha, ha1,
          hstarLta, hsmall⟩
      obtain ⟨ν, hν, _, hmeasureToPoint⟩ :=
        PParabolic.Regularity.Internal.Resolutivity.Perron.exists_measureToPoint_centered_threshold n hn p a M ha ha1 hM
      obtain ⟨r, hr, hrR, hlow⟩ := hsmall ν hν
      let QR := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R
      let Qr := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r
      have hboxR := Wiener.Resolutivity.Perron.symmetricBox_eq_measureToPointCylinder p z.val R
      have hboxr := Wiener.Resolutivity.Perron.symmetricBox_eq_measureToPointCylinder p z.val r
      have hclosureR :
          closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 R p) ⊆ U := by
        simpa only [← hboxR] using hRU
      have hfloorBig : ∀ᵐ y ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 R p), μ ≤ u y := by
        simpa only [← hboxR] using hfloor
      have hsubSym : Qr ⊆ QR := Wiener.Resolutivity.Perron.symmetricBox_subset_of_radii p z.val hr.le hrR.le
      have hsubCyl : PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p ⊆
          PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 R p := by
        simpa only [← hboxr, ← hboxR] using hsubSym
      have hclosureSmall :
          closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p) ⊆ U :=
        (closure_mono hsubCyl).trans hclosureR
      have hfloorSmall : ∀ᵐ y ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p), μ ≤ u y :=
        (Measure.absolutelyContinuous_of_le
          (Measure.restrict_mono_set volume hsubCyl)).ae_le hfloorBig
      have hlowCyl :
          volume {y | y ∈ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder
              z.val.1 z.val.2 r p ∧ u y ≤ μ+M} ≤
            ENNReal.ofReal ν * volume
              (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder z.val.1 z.val.2 r p) := by
        have hlow' := hlow.le
        simpa only [← hboxr] using hlow'
      have hpointCyl := hmeasureToPoint r hr z.val.1 z.val.2 μ U hU hclosureSmall
        u hu hfloorSmall hlowCyl
      let c := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p
      have hcpos : 0 < c := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor_bounds p |>.1
      have hclt : c < 1 := lt_trans
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor_bounds p |>.2) (by norm_num)
      have hcr : 0 < c*r := mul_pos hcpos hr
      have hcrR : c*r < R := by
        have hcrr : c*r < r := by
          simpa only [one_mul] using mul_lt_mul_of_pos_right hclt hr
        exact lt_trans hcrr hrR
      have hboxcr := Wiener.Resolutivity.Perron.symmetricBox_eq_measureToPointCylinder p z.val
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r)
      have hpoint : ∀ᵐ y ∂volume.restrict
          (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r)), μ+a*M ≤ u y := by
        simpa only [← hboxcr] using hpointCyl
      have hsub : PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r) ⊆ QR :=
        Wiener.Resolutivity.Perron.symmetricBox_subset_of_radii p z.val hcr.le hcrR.le
      have hKcr : IsCompact (closure
          (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r))) :=
        hK.of_isClosed_subset isClosed_closure (closure_mono hsub)
      have hUcr : closure
          (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r)) ⊆ U :=
        (closure_mono hsub).trans hRU
      have hess : (μ+a*M : EReal) ≤ essInf
          (fun y => (u y : EReal))
          (volume.restrict
            (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val
              (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r))) :=
        le_essInf_of_ae_le _ (hpoint.mono fun _ hy => EReal.coe_le_coe_iff.mpr hy)
      have hstar : (μ+a*M : EReal) ≤
          PParabolic.essLiminf U u z := by
        rw [hcofinal z]
        exact le_iSup_of_le ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r,
          hcr, hKcr, hUcr⟩ hess
      exact (not_le_of_gt hstarLta) hstar

  have hAE : ∀ᵐ y ∂volume.restrict U, ∀ hy : y ∈ U,
      PParabolic.essLiminf U u ⟨y,hy⟩ = (u y : EReal) := by
    filter_upwards [hLebAE] with y hprops
    intro hy
    rcases hprops hy with ⟨hLeb, hdrop⟩
    exact hidentify ⟨y,hy⟩ hLeb hdrop

  have hAEreal : ∀ᵐ y ∂volume.restrict U, ∀ hy : y ∈ U,
      (PParabolic.essLiminf U u ⟨y,hy⟩).toReal = u y := by
    filter_upwards [hAE] with y hy
    intro hU'
    have heq := congrArg EReal.toReal (hy hU')
    simpa using heq

  refine ⟨hfinite, hlsc, hAEreal, ?_, hsmallR⟩
  intro z
  exact congrArg EReal.toReal (hneighborhoods z)

end Wiener.Resolutivity.Perron
