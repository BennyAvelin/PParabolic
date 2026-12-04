/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ParabolicCapacity
import PParabolic.GeneralReference.Capacity.DatumExtensionality
import PParabolic.Capacity.Compact.DecreasingMass
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.BoxMassComparison
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.UnitHeightOuterApproximation
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation.Proof
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup.Proof

/-! Proof-specific passage from the finite-box estimate to the unit-height
capacity comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

/-- (manuscript, `lem:height-capacity`): one constant depending only on dimension and exponent
compares every height-ell compact capacity with its unit-height capacity on any
reference cylinder. -/
theorem unit_uniform_estimate {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : GeneralReference.CapacityDatum n) (ell : ℝ),
        (hell : 0 < ell) → (hellone : ell ≤ 1) →
        (GeneralReference.parabolicCapacity hn p (Or.inr hp)
          { d with height := ell, height_pos := hell }).toReal ≤
          C * (ell ^ (p.val - 1) + ell ^ (1 / (p.val - 1))) *
            (GeneralReference.parabolicCapacity hn p (Or.inr hp)
              { d with height := 1, height_pos := by norm_num }).toReal := by
  obtain ⟨C, hC, hBoxCompare⟩ :=
    box_mass_comparison hn p hp
  refine ⟨C, hC, ?_⟩
  intro d ell hell hellone
  let hpW : IsWienerExponent n p := Or.inr hp
  let dEll : GeneralReference.CapacityDatum n :=
    { d with height := ell, height_pos := hell }
  let dOne : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  obtain ⟨L, hL, hLQ, N, x0, ρ, s, T, Kj, hρ, hst, hboxes,
      hKj, hKinterior, hKjQ, hanti, hInter, hKjL, hKinteriorL,
      φ, hφsmooth, hφcompact, hφQ, hφL,
      vOne, vEll, wOne, wEll, hOneProfiles, hEllProfiles, hMeasures⟩ :=
    unit_outer_approximation hn p hp d ell hell hellone

  let dOneJ : ℕ → GeneralReference.CapacityDatum n := fun j =>
    { toReferenceCylinder := d.toReferenceCylinder
      height := 1
      compactSet := Kj j
      height_pos := by norm_num
      isCompact := hKj j
      subset := hKjQ j }
  let dEllJ : ℕ → GeneralReference.CapacityDatum n := fun j =>
    { toReferenceCylinder := d.toReferenceCylinder
      height := ell
      compactSet := Kj j
      height_pos := hell
      isCompact := hKj j
      subset := hKjQ j }

  have hKsubsetJ (j : ℕ) : d.compactSet ⊆ Kj j :=
    (hKinterior j).trans interior_subset

  have hBoxInterior (j : ℕ) (i : Fin (N j)) :
      (interior (Set.pi Set.univ (fun k : Fin n =>
        Icc (x0 j i k) (x0 j i k + ρ j i)))).Nonempty := by
    let y : Space n := fun k => x0 j i k + ρ j i / 2
    refine ⟨y, ?_⟩
    rw [interior_pi_set (Set.toFinite _)]
    intro k _
    change y k ∈ interior (Icc (x0 j i k) (x0 j i k + ρ j i))
    rw [interior_Icc]
    dsimp [y]
    constructor <;> linarith [hρ j i]

  have hBoxEquality (j : ℕ) :
      (dOneJ j).compactSet = ⋃ i : Fin (N j),
        (Set.pi Set.univ (fun k : Fin n =>
          Icc (x0 j i k) (x0 j i k + ρ j i)) ×ˢ Icc (s j i) (T j i)) := by
    simpa [dOneJ] using hboxes j

  have hBoxMassCompare (j : ℕ) :
      (GeneralReference.continuationMeasure hn p hpW (dEllJ j) Set.univ).toReal ≤
        C * (ell ^ (p.val - 1) + ell ^ (1 / (p.val - 1))) *
          (GeneralReference.continuationMeasure hn p hpW (dOneJ j) Set.univ).toReal := by
    have h := hBoxCompare (N := N j) (dOneJ j) ell ⟨hell, hellone⟩
      (x0 j) (fun i => fun k => x0 j i k + ρ j i)
      (s j) (T j) (hBoxInterior j) (hst j)
      (by simpa [dOneJ] using hboxes j)
    simpa [dOneJ, dEllJ] using h

  have hMeasureMassOne (j : ℕ) :
      GeneralReference.parabolicCapacity hn p hpW (dOneJ j) =
        GeneralReference.continuationMeasure hn p hpW (dOneJ j) Set.univ := by
    simpa [dOneJ, GeneralReference.parabolicCapacity] using
      (hMeasures j).2.2.2.2.1.symm

  have hMeasureMassEll (j : ℕ) :
      GeneralReference.parabolicCapacity hn p hpW (dEllJ j) =
        GeneralReference.continuationMeasure hn p hpW (dEllJ j) Set.univ := by
    simpa [dEllJ, GeneralReference.parabolicCapacity] using
      (hMeasures j).2.2.2.2.2.1.symm

  have hBoxCapacityCompare (j : ℕ) :
      (GeneralReference.parabolicCapacity hn p hpW (dEllJ j)).toReal ≤
        C * (ell ^ (p.val - 1) + ell ^ (1 / (p.val - 1))) *
          (GeneralReference.parabolicCapacity hn p hpW (dOneJ j)).toReal := by
    rw [hMeasureMassEll j, hMeasureMassOne j]
    exact hBoxMassCompare j

  have hAdmissibleMono (j : ℕ) :
      GeneralReference.admissibleSources p dEll ⊆
        GeneralReference.admissibleSources p (dEllJ j) := by
    intro ν hν
    change ν.support ⊆ Subtype.val ⁻¹' dEll.compactSet ∧
      ∃ u : Space n × ℝ → ℝ,
        (∀ z ∈ GeneralReference.continuation d.domain d.bottom,
          0 ≤ u z ∧ u z ≤ dEll.height) ∧
        IsWeakSupersolution p (GeneralReference.continuation d.domain d.bottom) u ∧
        IsRieszMeasure p (GeneralReference.continuation d.domain d.bottom) u ν ∧
        GeneralReference.HasZeroReferenceValues p d.domain d.bottom u at hν
    rcases hν with ⟨hSupport, u, hBound, hWeak, hRiesz, hZero⟩
    refine ⟨hSupport.trans (Set.preimage_mono (hKsubsetJ j)), u, ?_, hWeak, hRiesz, hZero⟩
    simpa [dEll, dEllJ] using hBound

  have hCapacityMono (j : ℕ) :
      GeneralReference.parabolicCapacity hn p hpW dEll ≤
        GeneralReference.parabolicCapacity hn p hpW (dEllJ j) := by
    have hEqEll := (parabolicCapacity_eq_sup hn p hpW dEll).2.2
    have hEqEllJ := (parabolicCapacity_eq_sup hn p hpW (dEllJ j)).2.2
    rw [hEqEll, hEqEllJ]
    apply sSup_le
    rintro m ⟨ν, hν, rfl⟩
    have hνJ := hAdmissibleMono j hν
    have hMassMono :
        ν (Subtype.val ⁻¹' dEll.compactSet) ≤
          ν (Subtype.val ⁻¹' (dEllJ j).compactSet) :=
      measure_mono (Set.preimage_mono (hKsubsetJ j))
    calc
      ν (Subtype.val ⁻¹' dEll.compactSet) ≤
          ν (Subtype.val ⁻¹' (dEllJ j).compactSet) := hMassMono
      _ ≤ GeneralReference.parabolicCapacity hn p hpW (dEllJ j) :=
        (parabolicCapacity_eq_sup hn p hpW (dEllJ j)).2.1 ν hνJ
      _ = sSup {m : ℝ≥0∞ | ∃ ν ∈ GeneralReference.admissibleSources p (dEllJ j),
          m = ν (Subtype.val ⁻¹' (dEllJ j).compactSet)} := hEqEllJ

  have hSequenceLimit :=
    GeneralReference.tendsto_capacitaryMeasure_mass_of_antitone hn p hpW d.toReferenceCylinder
      Kj hKj hanti (hKjQ 0)
  rcases hSequenceLimit with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hCapacityLimitSuffix⟩
  rcases hCapacityLimitSuffix with
    ⟨_, _, _, _, _, _, hCapacityToRealLimit⟩
  have hOneDatumSequence (j : ℕ) :
      GeneralReference.CapacityDatum.ofCompactUnitHeight d.toReferenceCylinder (Kj j) (hKj j)
        ((hanti (Nat.zero_le j)).trans (hKjQ 0)) = dOneJ j := by
    apply GeneralReference.CapacityDatum.ext_of_cylinder_compactSet_height
    · rfl
    · rfl
    · rfl
  have hOneDatumLimit :
      GeneralReference.CapacityDatum.ofCompactUnitHeight d.toReferenceCylinder (⋂ j, Kj j)
          ((hKj 0).of_isClosed_subset
            (isClosed_iInter fun j => (hKj j).isClosed) (iInter_subset Kj 0))
          ((iInter_subset Kj 0).trans (hKjQ 0)) = dOne := by
    apply GeneralReference.CapacityDatum.ext_of_cylinder_compactSet_height
    · rfl
    · rfl
    · simp [GeneralReference.CapacityDatum.ofCompactUnitHeight, dOne, hInter]
  have hCapacityLimit :
      Tendsto (fun j =>
        (GeneralReference.parabolicCapacity hn p hpW (dOneJ j)).toReal)
        atTop (𝓝 ((GeneralReference.parabolicCapacity hn p hpW dOne).toReal)) := by
    simpa only [hOneDatumSequence, hOneDatumLimit] using hCapacityToRealLimit

  have hEllJFinite (j : ℕ) :
      GeneralReference.parabolicCapacity hn p hpW (dEllJ j) < ⊤ := by
    simpa [dEllJ] using (hMeasures j).2.2.2.2.2.2.2.1

  have hRightLimit : Tendsto
      (fun j => C * (ell ^ (p.val - 1) + ell ^ (1 / (p.val - 1))) *
        (GeneralReference.parabolicCapacity hn p hpW (dOneJ j)).toReal)
      atTop (𝓝 (C * (ell ^ (p.val - 1) + ell ^ (1 / (p.val - 1))) *
        (GeneralReference.parabolicCapacity hn p hpW dOne).toReal)) := by
    exact hCapacityLimit.const_mul _

  have hLeftLE (j : ℕ) :
      (GeneralReference.parabolicCapacity hn p hpW dEll).toReal ≤
        C * (ell ^ (p.val - 1) + ell ^ (1 / (p.val - 1))) *
          (GeneralReference.parabolicCapacity hn p hpW (dOneJ j)).toReal := by
    calc
      (GeneralReference.parabolicCapacity hn p hpW dEll).toReal ≤
          (GeneralReference.parabolicCapacity hn p hpW (dEllJ j)).toReal := by
            exact ENNReal.toReal_mono
              (hEllJFinite j).ne (hCapacityMono j)
      _ ≤ _ := hBoxCapacityCompare j

  have hLimitComparison :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hRightLimit
      (Eventually.of_forall hLeftLE)
  simpa only [dEll, dOne] using hLimitComparison

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
