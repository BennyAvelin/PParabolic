/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Equation.Weak.ResidualSource
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
public import PParabolic.Equation.Weak.RawCoherentAdapters
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls

import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Analysis.FiniteLpConvergence
import PParabolic.Equation.Weak.RawEnergyAdapters

/-! Adapters between raw weak formulations and coherent local-energy data.-/

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

namespace Wiener.LocalEnergy.Weak

private theorem Raw.IsWeakSupersolutionOn.restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G) :
    PParabolic.IsWeakSupersolutionWith p V u G := by
  refine ⟨?_, ?_⟩
  · refine ⟨h.1.1.mono_measure (Measure.restrict_mono hVU le_rfl),
      h.1.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD hDc a b hab hDU
    exact h.1.2.2 D hD hDc a b hab (hDU.trans hVU)
  · intro φ hφ
    let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
    have hzeroV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hm => hy (φ.property.2.2 hm))
    have hzeroU (y : PParabolic.Space n × ℝ) (hy : y ∉ U) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G ψ.val
        (fun hm => hy (ψ.property.2.2 hm))
    have hEq :
        (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume) =
          ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val y ∂volume := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV,
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU]
    change 0 ≤ ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume
    rw [hEq]
    exact h.2 ψ (fun y => hφ y)

theorem _root_.PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.IsWeakSupersolution p U u ↔
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.IsWeakSupersolutionWith p U u G := by
  have _hU : IsOpen U := hU
  constructor
  · exact PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw
  · rintro ⟨G, hG⟩
    exact ⟨hG.1.localBochnerSobolev, ⟨G, hG.1.coherent, hG.2⟩⟩

theorem _root_.PParabolic.IsWeakSupersolution.restrict_open {n : ℕ} (p : PParabolic.Exponent)
    (U V : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u) :
    PParabolic.IsWeakSupersolution p V u := by
  have _ := hU
  obtain ⟨G, hG⟩ := (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mp hu
  exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p V hV u).mpr ⟨G, (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.restrict_open (h := hG) hVU)⟩

private theorem Raw.HasEnergyOnOpen.congr_ae_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (huv : u =ᵐ[volume.restrict U] v) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G := by
  refine ⟨h.1.congr huv, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  have hC : PParabolic.spaceTimeCylinder D a b ⊆ U := by
    intro z hz
    exact hDU ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  have hAE : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] v := huv.filter_mono (ae_mono hmeasure)
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (h.2.2 D hD hDc a b hab hDU)) hAE EventuallyEq.rfl)

private theorem Raw.IsWeakSupersolutionOn.congr_ae_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G)
    (huv : u =ᵐ[volume.restrict U] v) :
    PParabolic.IsWeakSupersolutionWith p U v G := by
  refine ⟨(Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen.congr_ae_open (h := h.1) huv), ?_⟩
  intro φ hφ
  have hAE : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[volume.restrict U] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ := by
    filter_upwards [huv] with y hy
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
  rw [← integral_congr_ae hAE]
  exact h.2 φ hφ

theorem _root_.PParabolic.IsWeakSupersolution.congr_ae_open {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) (huv : u =ᵐ[volume.restrict U] v) :
    PParabolic.IsWeakSupersolution p U v := by
  obtain ⟨G, hraw⟩ := (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU u).mp hu
  exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU v).mpr ⟨G, (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.congr_ae_open (h := hraw) huv)⟩

end Wiener.LocalEnergy.Weak

namespace PParabolic.IsWeakSupersolutionWith.Internal

/-- Translate a raw weak supersolution on a physical ball to the centred ball,
preserving its almost-everywhere bounds.
Used in (manuscript, `suff:persistence`) and (arXiv:2610.26466v1, `lem:capacity-time-slice`).-/
theorem translate_physicalBall_to_center_with_bounds {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (R s S M : ℝ)
    (_hR : 0 < R) (_hsS : s < S)
    (v : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.spaceTimeCylinder
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S) v G)
    (hbound : ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S),
      0 ≤ v z ∧ v z ≤ M) :
    PParabolic.IsWeakSupersolutionWith p
      (PParabolic.spaceTimeCylinder
        (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R) s S)
      (fun z => v (x0 + z.1, z.2)) (fun z => G (x0 + z.1, z.2)) ∧
      ∀ᵐ z ∂volume.restrict
        (PParabolic.spaceTimeCylinder
          (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R) s S),
        0 ≤ v (x0 + z.1, z.2) ∧ v (x0 + z.1, z.2) ≤ M := by
  let Qx := PParabolic.spaceTimeCylinder
    (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S
  let Q0 := PParabolic.spaceTimeCylinder
    (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R) s S
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    fun z => (x0, 0) + z
  have hT : T = (fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2)) := by
    funext z
    rcases z with ⟨y, t⟩
    simp [T]
  have hpre : T ⁻¹' Qx = Q0 := by
    ext z
    rcases z with ⟨y, t⟩
    simp [Qx, Q0, T, PParabolic.spaceTimeCylinder,
      PParabolic.FunctionSpaces.quantitativePhysicalBall]
  have hQx : IsOpen Qx := by
    exact (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 R).prod
      isOpen_Ioo
  have hQ0 : IsOpen Q0 := by
    exact (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : PParabolic.Space n) R).prod
      isOpen_Ioo
  have htranslated := PParabolic.IsWeakSupersolutionWith.Internal.translate
    (hu := hv) (x0, 0)
  have hweak0 : PParabolic.IsWeakSupersolutionWith p Q0
      (fun z => v (T z)) (fun z => G (T z)) := by
    rw [← hpre]
    exact htranslated

  have hboundFull : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
      z ∈ Qx → 0 ≤ v z ∧ v z ≤ M :=
    (ae_restrict_iff' hQx.measurableSet).mp hbound
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hboundTranslated : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)),
      T z ∈ Qx → 0 ≤ v (T z) ∧ v (T z) ≤ M := by
    exact (measurePreserving_add_left (volume : Measure (PParabolic.Space n × ℝ)) (x0, 0)).quasiMeasurePreserving.ae
      hboundFull
  have hbound0 : ∀ᵐ z ∂volume.restrict Q0,
      0 ≤ v (T z) ∧ v (T z) ≤ M := by
    apply (ae_restrict_iff' hQ0.measurableSet).2
    filter_upwards [hboundTranslated] with z hz
    intro hz0
    have hzx : T z ∈ Qx := by
      change z ∈ T ⁻¹' Qx
      rw [hpre]
      exact hz0
    exact hz hzx

  exact ⟨by simpa only [hT] using hweak0, by simpa only [hT] using hbound0⟩

end PParabolic.IsWeakSupersolutionWith.Internal
