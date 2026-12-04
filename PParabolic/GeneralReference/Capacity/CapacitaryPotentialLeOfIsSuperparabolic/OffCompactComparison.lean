/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacitaryPotential

import PParabolic.GeneralReference.Capacity.CapacitaryPotentialLeOfIsSuperparabolic.InternalBoundary
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialLeOfIsSuperparabolic.OuterBoundary
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.Dirichlet.Comparison.OpenSetComparison
import PParabolic.Boundary.Regular.BarrierCharacterization

/-! Proof-specific comparison away from the compact obstacle for
`capacitaryPotential_le_of_isSuperparabolic`. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open PParabolic.GeneralReference
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC.CapacitaryPotentialLeOfIsSuperparabolic

/-- (manuscript, `lem:local-majorant-comparison`):
the fixed finite-reference capacitary potential is below every admissible
superparabolic majorant on the full cylinder. -/
theorem comparison_on_cylinder {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : GeneralReference.CapacityDatum n)
    (w : Space n × ℝ → EReal)
    (hw : IsSuperparabolic p (GeneralReference.cylinder d.toReferenceCylinder) w)
    (hw0 : ∀ z ∈ GeneralReference.cylinder d.toReferenceCylinder,
      (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ d.compactSet, (d.height : EReal) ≤ w z) :
    ∀ z : GeneralReference.cylinder d.toReferenceCylinder,
      (GeneralReference.capacitaryPotential hn p hp d z : EReal) ≤ w z.val := by
  obtain ⟨Pi, hcapI, _hcontI, hboundsI, hparaI, _hinnerI⟩ :=
    internal_boundary_limits hn p hp d w hw hw0 hwa
  obtain ⟨Po, hcapO, _hcontO, _hboundsO, _hparaO, _hinnerO, houter⟩ :=
    outer_boundary_limits hn p hp d w hw hw0 hwa
  let Q : Set (Space n × ℝ) := GeneralReference.cylinder d.toReferenceCylinder
  let U : Set (Space n × ℝ) := Q \ d.compactSet
  have hSame : ∀ z ∈ U, Pi z = Po z := by
    intro z hz
    let zQ : GeneralReference.cylinder d.toReferenceCylinder := ⟨z, hz.1⟩
    calc
      Pi z = GeneralReference.capacitaryPotential hn p hp d zQ := hcapI zQ
      _ = Po z := (hcapO zQ).symm
  have hQopen : IsOpen Q := by
    change IsOpen (d.domain.carrier ×ˢ Ioo d.bottom d.top)
    exact d.domain.geometry.1.prod isOpen_Ioo
  have hUopen : IsOpen U := hQopen.sdiff d.isCompact.isClosed
  have hUbounded : Bornology.IsBounded U := by
    apply (Bornology.IsBounded.prod d.domain.geometry.2.2.1
      (Metric.isBounded_Ioo d.bottom d.top)).subset
    exact sdiff_subset
  have hUQ : U ⊆ Q := sdiff_subset
  have hQcontinuation : Q ⊆ GeneralReference.continuation d.domain d.bottom := by
    intro z hz
    change z ∈ d.domain.carrier ×ˢ Ioo d.bottom d.top at hz
    change z ∈ d.domain.carrier ×ˢ Ioi d.bottom
    exact ⟨hz.1, hz.2.1⟩
  have hUcontinuation : U ⊆ GeneralReference.continuation d.domain d.bottom := by
    intro z hz
    exact hQcontinuation (hUQ hz)
  have hUoff : U ⊆ GeneralReference.continuation d.domain d.bottom \ d.compactSet := by
    intro z hz
    exact ⟨hUcontinuation hz, hz.2⟩
  have hWsuper : IsSuperparabolic p U w :=
    PParabolic.IsSuperparabolic.restrict_open hw hUopen hUQ
  have hPweak := PParabolic.IsWeakSolution.restrict_open hUoff Pi hparaI.2
  have hPparabolic : IsPParabolic p U Pi := ⟨hparaI.1.mono hUoff, hPweak⟩
  have hPsubWeak : IsWeakSubsolution p U Pi := by
    rcases hPweak with ⟨hlocal, G, hG, heq⟩
    exact ⟨hlocal, G, hG, fun φ hφ => (heq φ).le⟩
  have hPsub : IsSubparabolic p U (fun z => (Pi z : EReal)) :=
    PParabolic.Boundary.Internal.Comparison.continuous_weak_subsolution_is_subparabolic
      hn p U hUopen Pi hPparabolic.1 hPsubWeak
  have hBoundary : ∀ ζ ∈ frontier U, ζ.2 < d.top →
      ⊥ < Filter.liminf w (𝓝[U] ζ) ∧
        Filter.limsup (fun y => (Pi y : EReal)) (𝓝[U] ζ) < ⊤ ∧
        Filter.limsup (fun y => (Pi y : EReal)) (𝓝[U] ζ) ≤
          Filter.liminf w (𝓝[U] ζ) := by
    intro ζ hζ hζtop
    obtain ⟨hwlim, hPfinite, hPorder⟩ := houter ζ (by simpa [U, Q] using hζ) hζtop
    have heq : (fun y => (Pi y : EReal)) =ᶠ[𝓝[U] ζ]
        (fun y => (Po y : EReal)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact congrArg (fun r : ℝ => (r : EReal)) (hSame y hy)
    have hlimsup := Filter.limsup_congr heq
    refine ⟨(EReal.bot_lt_coe 0).trans_le hwlim, ?_, ?_⟩
    · rw [hlimsup]
      exact hPfinite
    · rw [hlimsup]
      exact hPorder
  have hcompare :=
    PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source
      hn p hp U hUopen hUbounded w (fun z => (Pi z : EReal)) hWsuper hPsub d.top hBoundary
  intro z
  by_cases hzK : z.val ∈ d.compactSet
  · let zCont : GeneralReference.continuation d.domain d.bottom :=
      ⟨z.val, hQcontinuation z.property⟩
    have hPiHeight : Pi z.val ≤ d.height := (hboundsI z.val zCont.property).2
    calc
      (GeneralReference.capacitaryPotential hn p hp d z : EReal) =
          (Pi z.val : EReal) := by rw [hcapI z]
      _ ≤ (d.height : EReal) := EReal.coe_le_coe_iff.mpr hPiHeight
      _ ≤ w z.val := hwa z.val hzK
  · have hzU : z.val ∈ U := ⟨z.property, hzK⟩
    have hzTop : z.val.2 < d.top := z.property.2.2
    calc
      (GeneralReference.capacitaryPotential hn p hp d z : EReal) =
          (Pi z.val : EReal) := by rw [hcapI z]
      _ ≤ w z.val := hcompare z.val hzU hzTop


end PParabolic.Internal.TierC.CapacitaryPotentialLeOfIsSuperparabolic

end
