/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation.Proof
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.Proof
public import PParabolic.GeneralReference.AdmissibleSources
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ParabolicCapacity
import PParabolic.Equation.Weak.RawCoherentAdapters

/-!
Sharp capacity and energy bounds for the selected clipped penalty family.
-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

/-- Convert a finite real gradient energy bound to its extended integral. -/
private theorem sharp_lintegral_eq_of_real_integral {n : ℕ}
    (p : PParabolic.Exponent) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Ω : Set (PParabolic.Space n × ℝ))
    (hG : Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict Ω)) :
    (∫⁻ z, ‖G z‖ₑ ^ p.val ∂volume.restrict Ω) =
      ENNReal.ofReal (∫ z, ‖G z‖ ^ p.val ∂volume.restrict Ω) := by
  calc
    _ = ∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict Ω := by
      apply lintegral_congr_ae
      filter_upwards with z
      rw [show ‖G z‖ₑ = ENNReal.ofReal ‖G z‖ by simp]
      exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt p.pos)
    _ = ENNReal.ofReal (∫ z, ‖G z‖ ^ p.val ∂volume.restrict Ω) :=
      (ofReal_integral_eq_lintegral_ofReal hG
        (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _)).symm

/-- For the
already fixed penalty family, prove exact admissibility and the sharp mass
and energy bounds at every positive height. At height zero the same family,
its residuals, measures, and energy vanish; no zero-height datum is formed. (manuscript, `lem:penalty`) -/
theorem sharp_capacity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Q : PParabolic.GeneralReference.ReferenceCylinder n)
    (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum Q.domain Q.bottom)
    (hsψ : tsupport ψ.function ⊆ PParabolic.GeneralReference.cylinder Q)
    (hψa : ∀ z, ψ.function z ≤ a)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f : ℕ → PParabolic.Space n × ℝ → ℝ) (M : ℕ → ℝ)
    (ν : ℕ → Measure (PParabolic.GeneralReference.continuation Q.domain Q.bottom))
    (V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (huBounds : ∀ j z, 0 ≤ u j z ∧ u j z ≤ a)
    (hGcoh : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
      p (PParabolic.GeneralReference.continuation Q.domain Q.bottom) (u j) (G j))
    (hzero : ∀ j, PParabolic.GeneralReference.HasZeroReferenceValues p Q.domain Q.bottom (u j))
    (hfdef : f = fun j z => ((j + 1 : ℕ) : ℝ) * max (ψ.function z - u j z) 0)
    (hMdef : M = fun j => ∫ z,
      f j z ∂volume.restrict (PParabolic.GeneralReference.continuation Q.domain Q.bottom))
    (henergy : ∀ j,
      Integrable (fun z => ‖G j z‖ ^ p.val)
        (volume.restrict (PParabolic.GeneralReference.continuation Q.domain Q.bottom)) ∧
      (∫ z in PParabolic.GeneralReference.continuation Q.domain Q.bottom,
        ‖G j z‖ ^ p.val) ≤ a * M j)
    (hVcont : ∀ j, ContinuousOn (V j)
      (PParabolic.GeneralReference.continuation Q.domain Q.bottom))
    (hVae : ∀ j, V j =ᵐ[volume.restrict
      (PParabolic.GeneralReference.continuation Q.domain Q.bottom)] (u j))
    (hνdata : ∀ j,
      (ν j) Set.univ < ⊤ ∧ IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j) ∧
      (ν j).support ⊆ {z | z.val ∈ tsupport ψ.function} ∧
      (ν j) Set.univ = ENNReal.ofReal (M j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.GeneralReference.continuation Q.domain Q.bottom),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val)
          (volume.restrict (PParabolic.GeneralReference.continuation Q.domain Q.bottom)) ∧
        (∫ z in PParabolic.GeneralReference.continuation Q.domain Q.bottom,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u j) (G j) φ.val z) =
          ∫ z, φ.val z.val ∂ν j)) :
    (a = 0 → ∀ j,
      u j = 0 ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation Q.domain Q.bottom, V j z = 0) ∧
      f j = 0 ∧ M j = 0 ∧ ν j = 0 ∧
      (∫⁻ z, ‖G j z‖ₑ ^ p.val ∂volume.restrict
        (PParabolic.GeneralReference.continuation Q.domain Q.bottom)) = 0) ∧
    (∀ ha' : 0 < a,
      let d : PParabolic.GeneralReference.CapacityDatum n :=
        { toReferenceCylinder := Q, height := a, compactSet := tsupport ψ.function,
          height_pos := ha', isCompact := ψ.compactSupport, subset := hsψ }
      ∀ j,
        ν j ∈ PParabolic.GeneralReference.admissibleSources p d ∧
        M j ≤ (PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal ∧
        (∫⁻ z, ‖G j z‖ₑ ^ p.val ∂volume.restrict
          (PParabolic.GeneralReference.continuation Q.domain Q.bottom)) ≤
          ENNReal.ofReal
            (a * (PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal)) := by
  classical
  let Ω := PParabolic.GeneralReference.continuation Q.domain Q.bottom
  have hΩopen : IsOpen Ω := by
    change IsOpen (Q.domain.carrier ×ˢ Ioi Q.bottom)
    exact Q.domain.geometry.1.prod isOpen_Ioi
  have hψzero (ha0 : a = 0) (z : PParabolic.Space n × ℝ) : ψ.function z = 0 := by
    apply le_antisymm
    · simpa [ha0] using hψa z
    · exact ψ.nonneg z
  have huzero (ha0 : a = 0) (j : ℕ) : u j = 0 := by
    funext z
    rcases huBounds j z with ⟨hlo, hhi⟩
    rw [ha0] at hhi
    exact le_antisymm hhi hlo
  have hzeroBranch (ha0 : a = 0) (j : ℕ) :
      u j = 0 ∧
      (∀ z ∈ Ω, V j z = 0) ∧ f j = 0 ∧ M j = 0 ∧ ν j = 0 ∧
      (∫⁻ z, ‖G j z‖ₑ ^ p.val ∂volume.restrict Ω) = 0 := by
    have hu0 := huzero ha0 j
    have hVae0 : V j =ᵐ[volume.restrict Ω] fun _ => 0 := by
      filter_upwards [hVae j] with z hz
      simpa [hu0] using hz
    have hVzero : ∀ z ∈ Ω, V j z = 0 := by
      have hEq := Measure.eqOn_open_of_ae_eq hVae0 hΩopen (hVcont j) continuousOn_const
      intro z hz
      exact hEq hz
    have hf0 : f j = 0 := by
      funext z
      rw [hfdef]
      simp [hu0, hψzero ha0]
    have hM0 : M j = 0 := by
      calc
        M j = ∫ z, f j z ∂volume.restrict Ω := by rw [hMdef]
        _ = 0 := by simp [hf0]
    have hνmass0 : (ν j) Set.univ = 0 := by
      rw [(hνdata j).2.2.2.2.1, hM0]
      simp
    have hν0 : ν j = 0 := Measure.measure_univ_eq_zero.mp hνmass0
    have hEreal0 :
        (∫ z in Ω, ‖G j z‖ ^ p.val) = 0 := by
      apply le_antisymm
      · have hbound := (henergy j).2
        simpa [ha0, hM0] using hbound
      · exact integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
    have hE0 := sharp_lintegral_eq_of_real_integral p (G j) Ω (henergy j).1
    rw [hEreal0] at hE0
    exact ⟨hu0, hVzero, hf0, hM0, hν0, by simpa using hE0⟩
  refine ⟨?_, ?_⟩
  · intro ha0 j
    exact hzeroBranch ha0 j
  · intro ha'
    dsimp only
    let d : PParabolic.GeneralReference.CapacityDatum n :=
      { toReferenceCylinder := Q, height := a, compactSet := tsupport ψ.function,
        height_pos := ha', isCompact := ψ.compactSupport, subset := hsψ }
    have hcapacity := PParabolic.Internal.TierC.parabolicCapacity_eq_sup
      hn p (Or.inr hp) d
    have hmax := hcapacity.2.1
    have hfinite := (PParabolic.Internal.TierC.capacitaryMeasure_continuation
      hn p (Or.inr hp) d).2.2.2.2
    have hcapNeTop :
        PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d ≠ ⊤ := ne_of_lt hfinite
    intro j
    rcases hνdata j with ⟨_hfiniteν, hνloc, hνreg, hνsupport, hνmass, hνpair⟩
    let _ : IsLocallyFiniteMeasure (ν j) := hνloc
    let _ : Measure.Regular (ν j) := hνreg
    have hraw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
      (hzero j).1 (hGcoh j)
    have hweak : PParabolic.IsWeakSupersolution p Ω (u j) := by
      refine ⟨hraw.hasLocalBochnerSobolev, G j, hGcoh j, ?_⟩
      intro φ hφ
      rw [(hνpair φ).2]
      exact integral_nonneg fun z => hφ z.val
    have hRiesz : PParabolic.IsRieszMeasure p Ω (u j) (ν j) := by
      exact ⟨hνloc, hνreg, G j, hGcoh j, hνpair⟩
    have hAdm : ν j ∈ PParabolic.GeneralReference.admissibleSources p d := by
      change (ν j).support ⊆ Subtype.val ⁻¹' d.compactSet ∧ _
      refine ⟨?_, u j, ?_, hweak, hRiesz, hzero j⟩
      · change (ν j).support ⊆
          {z : PParabolic.GeneralReference.continuation Q.domain Q.bottom |
            z.val ∈ tsupport ψ.function} at hνsupport
        exact hνsupport
      · intro z hz
        exact huBounds j z
    let K : Set Ω := Subtype.val ⁻¹' d.compactSet
    have hKclosed : IsClosed K := by
      change IsClosed (Subtype.val ⁻¹' tsupport ψ.function)
      exact (isClosed_tsupport _).preimage continuous_subtype_val
    have hKmeas : MeasurableSet K := hKclosed.measurableSet
    have hKcompl : Kᶜ ⊆ (ν j).supportᶜ := by
      intro z hz hzsupport
      apply hz
      change z.val ∈ tsupport ψ.function
      exact hνsupport hzsupport
    have hKnull : (ν j) Kᶜ = 0 := measure_mono_null hKcompl (by simp)
    have htotal : (ν j) Set.univ = (ν j) K := by
      calc
        (ν j) Set.univ = (ν j) (K ∪ Kᶜ) := by rw [union_compl_self]
        _ = (ν j) K + (ν j) Kᶜ := measure_union disjoint_compl_right hKmeas.compl
        _ = (ν j) K := by rw [hKnull, add_zero]
    have hcompactBound : (ν j) K ≤ PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d :=
      hmax (ν j) hAdm
    have hmassBound : ENNReal.ofReal (M j) ≤
        PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d := by
      calc
        ENNReal.ofReal (M j) = (ν j) Set.univ := hνmass.symm
        _ = (ν j) K := htotal
        _ ≤ PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d := hcompactBound
    have hMbound : M j ≤
        (PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hcapNeTop).mp hmassBound
    have henergyConv := sharp_lintegral_eq_of_real_integral p (G j) Ω (henergy j).1
    have henergyBound :
        (∫⁻ z, ‖G j z‖ₑ ^ p.val ∂volume.restrict Ω) ≤
          ENNReal.ofReal
            (a * (PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal) := by
      calc
        _ = ENNReal.ofReal (∫ z, ‖G j z‖ ^ p.val ∂volume.restrict Ω) := henergyConv
        _ ≤ ENNReal.ofReal (a * M j) := ENNReal.ofReal_le_ofReal (henergy j).2
        _ ≤ ENNReal.ofReal
            (a * (PParabolic.GeneralReference.parabolicCapacity hn p (Or.inr hp) d).toReal) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMbound ha)
    exact ⟨hAdm, hMbound, henergyBound⟩

end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

end
