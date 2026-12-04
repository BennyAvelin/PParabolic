/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Capacity.Capacity.CompactReductionRiesz
import PParabolic.Equation.Weak.CarrierAdapters
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Wiener
namespace Wiener.Capacity

private theorem compact_reduction_riesz_measure_characterization {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let Spec : Measure (PParabolic.Capacity.continuation d) → Prop := fun μ =>
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
          (fun z =>
            (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Integrable
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z =>
                (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
              G φ) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          (∫ z in PParabolic.Capacity.continuation d,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z =>
                (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
              G φ z) =
            ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤
    ∃ μ : Measure (PParabolic.Capacity.continuation d), Spec μ ∧
      ∀ ν : Measure (PParabolic.Capacity.continuation d), Spec ν ↔ ν = μ := by
  classical
  dsimp only
  obtain ⟨μ, hμ, hμunique⟩ := PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_mass_source hn p hp d
  refine ⟨μ, hμ, ?_⟩
  intro ν
  constructor
  · intro hν
    exact hμunique ν hν
  · intro hEq
    subst ν
    exact hμ

private theorem compact_reduction_real_potential_weak {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d)
      (fun z =>
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  have hU : IsOpen U := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨_hsuper, u, huRep, huWeak, _hcanonical⟩ :=
    PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p hp d
  have hredBounds (z : U) :
      0 ≤ PParabolic.Capacity.reducedContinuation p d z ∧ PParabolic.Capacity.reducedContinuation p d z ≤ (d.height : EReal) :=
    (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 z
  have hredCoe (z : U) :
      ((PParabolic.Capacity.reducedContinuation p d z).toReal : EReal) = PParabolic.Capacity.reducedContinuation p d z := by
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) (hredBounds z).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hredBounds z).1)
  let realPotential : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have huPotential (z : U) : (u z.val : EReal) = (realPotential z.val : EReal) := by
    calc
      (u z.val : EReal) = PParabolic.Capacity.reducedContinuation p d z := huRep z
      _ = (realPotential z.val : EReal) := by
        simpa only [realPotential, PParabolic.Capacity.reducedContinuation] using (hredCoe z).symm
  have huReal (z : U) : u z.val = realPotential z.val := by
    apply le_antisymm
    · apply EReal.coe_le_coe_iff.mp
      rw [huPotential z]
    · apply EReal.coe_le_coe_iff.mp
      rw [← huPotential z]
  have huAE : u =ᵐ[volume.restrict U] realPotential := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact huReal ⟨z, hz⟩
  exact PParabolic.IsWeakSupersolution.congr_ae_open
    p U hU u realPotential huWeak huAE

theorem _root_.PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : PParabolic.CapacityDatum n) :
    let U := PParabolic.Capacity.continuation d
    let Q := PParabolic.Capacity.cylinder d
    let potential : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let SourceSpec (μ : Measure U) :=
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U potential G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ)
              (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z) =
              ∫ z : U, φ.val z.val ∂μ) ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤
    let CylinderSpec (ν : Measure Q) :=
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q potential G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ)
              (volume.restrict Q) ∧
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z) =
              ∫ z : Q, φ.val z.val ∂ν)
    ∃ μ : Measure U, SourceSpec μ ∧
      (∀ ν : Measure U, SourceSpec ν ↔ ν = μ) ∧
      ∃ ν : Measure Q, CylinderSpec ν ∧
        Measure.map (Subtype.val : Q → PParabolic.Space n × ℝ) ν =
          (Measure.map (Subtype.val : U → PParabolic.Space n × ℝ) μ).restrict Q ∧
        ν (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
        ν (Subtype.val ⁻¹' d.compactSet) = μ (Subtype.val ⁻¹' d.compactSet) ∧
        ∀ ρ : Measure Q, CylinderSpec ρ → ρ = ν := by
  classical
  dsimp only
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.cylinder d
  let potential : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hU : IsOpen U := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hQ : IsOpen Q := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom d.top)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hQU : Q ⊆ U := by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hz.1, hz.2.1⟩
  obtain ⟨μ, hμ, hμunique⟩ :=
    Wiener.Capacity.compact_reduction_riesz_measure_characterization hn p hp d
  obtain ⟨G, hG, hrep⟩ := hμ.2.2.1
  have hmass := hμ.2.2.2
  have hQweak : PParabolic.IsWeakSupersolution p Q potential := by
    exact PParabolic.IsWeakSupersolution.restrict_open
      p U Q hU hQ hQU potential
      (Wiener.Capacity.compact_reduction_real_potential_weak hn p hp d)
  have hQemb : MeasurableEmbedding (Subtype.val : Q → PParabolic.Space n × ℝ) :=
    MeasurableEmbedding.subtype_coe hQ.measurableSet
  have hUemb : MeasurableEmbedding (Subtype.val : U → PParabolic.Space n × ℝ) :=
    MeasurableEmbedding.subtype_coe hU.measurableSet
  let μambient : Measure (PParabolic.Space n × ℝ) := Measure.map (Subtype.val : U → PParabolic.Space n × ℝ) μ
  let μQ : Measure Q := Measure.comap (Subtype.val : Q → PParabolic.Space n × ℝ) μambient
  have hQlocal : IsLocallyFiniteMeasure μQ := by
    constructor
    intro x
    let xU : U := ⟨x.val, hQU x.property⟩
    obtain ⟨s, hs, hsfinite⟩ :=
      @IsLocallyFiniteMeasure.finiteAtNhds U _ _ μ hμ.1 xU
    obtain ⟨V, hVs, hVopen, hxV⟩ := mem_nhds_iff.mp hs
    let Qinside : Set U := Subtype.val ⁻¹' Q
    have hQinside : IsOpen Qinside := hQ.preimage continuous_subtype_val
    let V' : Set U := V ∩ Qinside
    have hV'open : IsOpen V' := hVopen.inter hQinside
    have hxV' : xU ∈ V' := ⟨hxV, x.property⟩
    let W : Set (PParabolic.Space n × ℝ) := Subtype.val '' V'
    have hWopen : IsOpen W := by
      exact hU.isOpenMap_subtype_val V' hV'open
    have hWQ : W ⊆ Q := by
      rintro z ⟨y, hy, rfl⟩
      exact hy.2
    let S : Set Q := Subtype.val ⁻¹' W
    have hSopen : IsOpen S := hWopen.preimage continuous_subtype_val
    have hxS : x ∈ S := by
      change x.val ∈ W
      exact ⟨xU, hxV', rfl⟩
    have himageS : (Subtype.val : Q → PParabolic.Space n × ℝ) '' S = W := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hz
        exact ⟨⟨z, hWQ hz⟩, hz, rfl⟩
    have hpreW : (Subtype.val : U → PParabolic.Space n × ℝ) ⁻¹' W = V' := by
      ext y
      constructor
      · rintro ⟨z, hz, heq⟩
        have hzy : z = y := Subtype.ext heq
        simpa [hzy] using hz
      · intro hy
        exact ⟨y, hy, rfl⟩
    refine ⟨S, hSopen.mem_nhds hxS, ?_⟩
    calc
      μQ S = μambient ((Subtype.val : Q → PParabolic.Space n × ℝ) '' S) :=
        Measure.comap_apply _ hQemb.injective
          (fun _ hs => hQemb.measurableSet_image' hs) μambient hSopen.measurableSet
      _ = μambient W := by rw [himageS]
      _ = μ V' := by
        change (Measure.map (Subtype.val : U → PParabolic.Space n × ℝ) μ) W = μ V'
        rw [Measure.map_apply hUemb.measurable hWopen.measurableSet, hpreW]
      _ ≤ μ s := by
        apply measure_mono
        exact Set.inter_subset_left.trans hVs
      _ < ⊤ := hsfinite
  have hQregular : Measure.Regular μQ := by
    let : LocallyCompactSpace Q := hQ.locallyCompactSpace
    let : IsLocallyFiniteMeasure μQ := hQlocal
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μQ
  have hGQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q potential G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hQU le_rfl), ?_⟩
    intro D hD b c hbc hcompact hsubset
    exact hG.2 D hD b c hbc hcompact (hsubset.trans hQU)
  have hmassEq : μQ (Subtype.val ⁻¹' d.compactSet) =
      μ (Subtype.val ⁻¹' d.compactSet) := by
    have hKmeas : MeasurableSet (Subtype.val ⁻¹' d.compactSet) :=
      d.isCompact.isClosed.measurableSet.preimage hQemb.measurable
    have hKimage : (Subtype.val : Q → PParabolic.Space n × ℝ) ''
        (Subtype.val ⁻¹' d.compactSet) = d.compactSet := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hz
        exact ⟨⟨z, d.subset hz⟩, hz, rfl⟩
    change (Measure.comap (Subtype.val : Q → PParabolic.Space n × ℝ) μambient)
      (Subtype.val ⁻¹' d.compactSet) = _
    rw [Measure.comap_apply _ hQemb.injective
      (fun _ hs => hQemb.measurableSet_image' hs) μambient hKmeas, hKimage,
      Measure.map_apply hUemb.measurable d.isCompact.isClosed.measurableSet]
  have hmassQ : μQ (Subtype.val ⁻¹' d.compactSet) < ⊤ := by
    rw [hmassEq]
    exact hmass
  have hQrep (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ)
          (volume.restrict Q) ∧
        (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z) =
          ∫ z : Q, φ.val z.val ∂μQ := by
    let φU : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hQU⟩
    have hInt := (hrep φU).1
    have hIntQ : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ)
        (volume.restrict Q) := by
      exact hInt.mono_measure (Measure.restrict_mono hQU le_rfl)
    have hzeroQ (z : PParabolic.Space n × ℝ) (hz : z ∉ Q) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p potential G φ.val
        (fun hs => hz (φ.property.2.2 hs))
    have hzeroU (z : PParabolic.Space n × ℝ) (hz : z ∉ U) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z = 0 :=
      hzeroQ z (fun hq => hz (hQU hq))
    have hleft :
        (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z) =
          ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z := by
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hzeroQ
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU).symm
    have hφzero (z : PParabolic.Space n × ℝ) (hz : z ∉ Q) : φ.val z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hz (φ.property.2.2 hs))
    have hmeasure :
        (∫ z : Q, φ.val z.val ∂μQ) = ∫ z : U, φ.val z.val ∂μ := by
      calc
        (∫ z : Q, φ.val z.val ∂μQ) = ∫ z in Q, φ.val z ∂μambient :=
          integral_subtype_comap hQ.measurableSet φ.val
        _ = ∫ z, φ.val z ∂μambient :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hφzero
        _ = ∫ z : U, φ.val z.val ∂μ := hUemb.integral_map φ.val
    refine ⟨hIntQ, ?_⟩
    calc
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z) =
          ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φU z := by
            simpa only [φU] using hleft
      _ = ∫ z : U, φU.val z.val ∂μ := (hrep φU).2
      _ = ∫ z : Q, φ.val z.val ∂μQ := by
            simpa only [φU] using hmeasure.symm
  have hQspec :
      IsLocallyFiniteMeasure μQ ∧ Measure.Regular μQ ∧
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q potential G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ)
              (volume.restrict Q) ∧
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z) =
              ∫ z : Q, φ.val z.val ∂μQ :=
    ⟨hQlocal, hQregular, G, hGQ, hQrep⟩
  obtain ⟨ν, hν, hνunique⟩ :=
    PParabolic.existsUnique_rieszMeasure p Q hQ potential hQweak
  have hμQeq : μQ = ν := hνunique μQ hQspec
  have hrestriction : Measure.map (Subtype.val : Q → PParabolic.Space n × ℝ) ν =
      (Measure.map (Subtype.val : U → PParabolic.Space n × ℝ) μ).restrict Q := by
    change Measure.map (Subtype.val : Q → PParabolic.Space n × ℝ) ν =
      μambient.restrict Q
    rw [← hμQeq]
    change Measure.map (Subtype.val : Q → PParabolic.Space n × ℝ)
      (Measure.comap (Subtype.val : Q → PParabolic.Space n × ℝ) μambient) = _
    exact map_comap_subtype_coe hQ.measurableSet μambient
  refine ⟨μ, hμ, hμunique, ν, hν, hrestriction, ?_, ?_, ?_⟩
  · rw [← hμQeq]
    exact hmassQ
  · rw [← hμQeq]
    exact hmassEq
  · exact hνunique

end Wiener.Capacity
