/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.Balayage
public import PParabolic.Obstacle.Reduction.ContinuousEnvelope
public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.SingularContinuity
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- In dimension at least two and the Wiener exponent range, the balayage of a continuous compactly
supported obstacle has a real representative continuous on the continuation (forthcoming revision of arXiv:2610.26466,
`lem:penalty`). -/
theorem balayage_continuousOn {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (D : GeneralReference.ReferenceDomain n)
    (b : ℝ) (ψ : GeneralReference.ObstacleDatum D b)
    (hψ : Continuous ψ.function) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation D b,
        (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
      ContinuousOn u (GeneralReference.continuation D b) := by
  classical
  obtain ⟨u, huBal, _, _, _⟩ :=
    PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p hp D b ψ
  rcases hp with hpSingular | hpDegenerate
  · obtain ⟨v, hvBal, hvCont⟩ :=
      PParabolic.Internal.TierC.BalayageContinuousOn.exists_continuousOn_eq_balayage_of_singular hn p hpSingular D b ψ hψ
    have huCont : ContinuousOn u (GeneralReference.continuation D b) := by
      apply ContinuousOn.congr (f := v) hvCont
      intro z hz
      apply EReal.coe_injective
      exact (huBal ⟨z, hz⟩).trans (hvBal ⟨z, hz⟩).symm
    exact ⟨u, huBal, huCont⟩
  · obtain ⟨A, hA⟩ := ψ.bounded
    let a : ℝ := max 0 A
    have ha : 0 ≤ a := le_max_left _ _
    have hψa : ∀ z, ψ.function z ≤ a := by
      intro z
      exact (hA ⟨z, rfl⟩).trans (le_max_right _ _)
    have hK : IsCompact (tsupport ψ.function) := ψ.compactSupport
    have htimeBdd : BddAbove (Prod.snd '' tsupport ψ.function) :=
      hK.bddAbove_image continuous_snd.continuousOn
    obtain ⟨B, hB⟩ := htimeBdd
    let top : ℝ := max (b + 1) (B + 1)
    have hbtop : b < top := by
      dsimp [top]
      exact (by linarith : b < b + 1).trans_le (le_max_left _ _)
    let Q : GeneralReference.ReferenceCylinder n :=
      ⟨D, b, top, hbtop⟩
    have htopSupport : ∀ z ∈ tsupport ψ.function, z.2 < top := by
      intro z hz
      have hzB : z.2 ≤ B := hB ⟨z, hz, rfl⟩
      dsimp [top]
      exact (lt_of_le_of_lt hzB (by linarith : B < B + 1)).trans_le
        (le_max_right _ _)
    have hsψ : tsupport ψ.function ⊆ GeneralReference.cylinder Q := by
      intro z hz
      have hzΩ : z ∈ GeneralReference.continuation D b := ψ.support_subset hz
      exact ⟨hzΩ.1, hzΩ.2, htopSupport z hz⟩
    obtain ⟨_, _, _, _, U, _, _, _, _, hFamily⟩ :=
      exists_penalty_family_degenerate hn p hpDegenerate Q a ha ψ hψ hsψ hψa
    have hUcont : ContinuousOn U (closure D.carrier ×ˢ Ici b) := by
      exact hFamily.2.2.2.2.2.2.2.1
    have hUbal : ∀ z : GeneralReference.continuation D b,
        (U z.val : EReal) = GeneralReference.balayage p D b ψ z := by
      intro z
      have hzeta :
          (⟨z.val, z.property⟩ : GeneralReference.continuation D b) = z := by
        exact Subtype.eta z z.property
      rw [← hzeta]
      simpa [Q, GeneralReference.continuation] using
        hFamily.2.2.2.2.2.2.2.2.2.1 z.val z.property
    have hUcontΩ : ContinuousOn U (GeneralReference.continuation D b) :=
      hUcont.mono (by
        intro z hz
        change z.1 ∈ D.carrier ∧ b < z.2 at hz
        exact ⟨subset_closure hz.1, le_of_lt hz.2⟩)
    have huCont : ContinuousOn u (GeneralReference.continuation D b) := by
      apply ContinuousOn.congr (f := U) hUcontΩ
      intro z hz
      apply EReal.coe_injective
      exact (huBal ⟨z, hz⟩).trans (hUbal ⟨z, hz⟩).symm
    exact ⟨u, huBal, huCont⟩

end PParabolic.Internal.TierC
