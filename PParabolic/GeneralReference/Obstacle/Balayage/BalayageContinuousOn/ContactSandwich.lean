/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.ContactLowering
import PParabolic.Obstacle.Reduction.ContinuousEnvelope
public import PParabolic.Supersolutions.Classes
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
import Mathlib.Tactic

/-! Contact estimates for the balayage continuity proof. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace PParabolic.Internal.TierC.BalayageContinuousOn

/-- The lower Poisson replacement is shifted by the oscillation
of the obstacle on `closure O`; its local range is obtained from the actual
infimum and supremum of that obstacle range. -/
theorem contact_one_scale_poisson_sandwich {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Ω O : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (hO : IsOpen O)
    (hOΩ : O ⊆ Ω)
    (lo hi : PParabolic.Space n) (s t c : ℝ)
    (hlohi : ∀ i, lo i < hi i) (hst : s < t) (htc : t < c)
    (hCO : closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s c) ⊆ O)
    (ψ U : PParabolic.Space n × ℝ → ℝ) (a mBound MBound : ℝ)
    (hψ : Continuous ψ) (hmBound : 0 ≤ mBound)
    (hψrange : ∀ z ∈ O, mBound ≤ ψ z ∧ ψ z ≤ MBound)
    (hU : PParabolic.IsSuperparabolic p Ω (fun z => (U z : EReal)))
    (hUrange : ∀ z ∈ Ω, 0 ≤ U z ∧ U z ≤ a)
    (hchar : ∀ z ∈ Ω, (U z : EReal) =
      PParabolic.Analysis.Comparison.lowerRegularization Ω
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z) :
    ∃ H : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsPParabolic p
        (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) H ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t,
        sInf (ψ '' closure O) ≤ H z ∧ H z ≤ U z ∧
        U z ≤ H z + (sSup (ψ '' closure O) - sInf (ψ '' closure O)) ∧
        H z ≤ a) := by
  classical
  let Q := PParabolic.Analysis.Comparison.comparisonBox lo hi s t
  let C := PParabolic.Analysis.Comparison.comparisonBox lo hi s c
  let values := ψ '' closure O
  let m := sInf values
  let M := sSup values
  have hQC : Q ⊆ C := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans htc⟩
  have hQO : closure Q ⊆ O := (closure_mono hQC).trans hCO
  have hCnonempty : C.Nonempty := by
    let x : PParabolic.Space n := fun i => (lo i + hi i) / 2
    refine ⟨(x, (s + c) / 2), ?_⟩
    dsimp [C, PParabolic.Analysis.Comparison.comparisonBox, x]
    constructor
    · intro i
      constructor <;> linarith [hlohi i]
    · constructor <;> linarith [hst.trans htc]
  have hOnonempty : O.Nonempty := by
    obtain ⟨z, hz⟩ := hCnonempty
    exact ⟨z, hCO (subset_closure hz)⟩
  have hclosureOnonempty : (closure O).Nonempty := by
    obtain ⟨z, hz⟩ := hOnonempty
    exact ⟨z, subset_closure hz⟩
  have hclosureLower : ∀ z ∈ closure O, mBound ≤ ψ z := by
    exact closure_minimal (t := ψ ⁻¹' Ici mBound) (fun z hz => (hψrange z hz).1)
      (isClosed_Ici.preimage hψ)
  have hclosureUpper : ∀ z ∈ closure O, ψ z ≤ MBound := by
    exact closure_minimal (t := ψ ⁻¹' Iic MBound) (fun z hz => (hψrange z hz).2)
      (isClosed_Iic.preimage hψ)
  have hvaluesNonempty : values.Nonempty := by
    obtain ⟨z, hz⟩ := hclosureOnonempty
    exact ⟨ψ z, z, hz, rfl⟩
  have hvaluesBelow : BddBelow values := by
    refine ⟨mBound, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact hclosureLower z hz
  have hvaluesAbove : BddAbove values := by
    refine ⟨MBound, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact hclosureUpper z hz
  have hmBoundExt : mBound ≤ m := by
    apply le_csInf hvaluesNonempty
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    exact hclosureLower z hz
  have hMMBound : M ≤ MBound :=
    csSup_le hvaluesNonempty (by
      rintro y ⟨z, hz, rfl⟩
      exact hclosureUpper z hz)
  have hmM : m ≤ M := csInf_le_csSup hvaluesNonempty hvaluesBelow hvaluesAbove
  have hψrangeExtrema : ∀ z ∈ O, m ≤ ψ z ∧ ψ z ≤ M := by
    intro z hz
    have hzValues : ψ z ∈ values := ⟨z, subset_closure hz, rfl⟩
    exact ⟨csInf_le hvaluesBelow hzValues, le_csSup hvaluesAbove hzValues⟩
  have hOlowerU : ∀ z ∈ O, m ≤ U z := by
    intro z hz
    exact (hψrangeExtrema z hz).1 |>.trans
      ((PParabolic.GeneralReference.obstacle_le_and_le_majorants_of_envelope_formula
        p Ω hΩ ψ U hψ hchar).1 z (hOΩ hz))
  have ha : 0 ≤ a := by
    obtain ⟨z, hz⟩ := hOnonempty
    exact (hUrange z (hOΩ hz)).1.trans (hUrange z (hOΩ hz)).2
  have hUbounded : ∃ B : ℝ, ∀ z ∈ Ω, |U z| ≤ B := by
    refine ⟨a, ?_⟩
    intro z hz
    rw [abs_of_nonneg (hUrange z hz).1]
    exact (hUrange z hz).2
  obtain ⟨P, W, hPsuper, _hPbounded, hPbounds, _hPagree, hPparabolic,
      hWsuper, hWon, hWoff, _hWagree, _hWle⟩ :=
    PParabolic.Internal.TierC.BalayageContinuousOn.contact_local_lowering_extension
      hn p hp Ω O hΩ hO hOΩ lo hi s t c hlohi hst htc hCO U hU hUbounded m hOlowerU
  have hshiftNonneg : 0 ≤ M - m := sub_nonneg.mpr hmM
  have hshift := PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source
    p Ω W hWsuper (M - m)
  have hformulaOrder :=
    PParabolic.GeneralReference.obstacle_le_and_le_majorants_of_envelope_formula
      p Ω hΩ ψ U hψ hchar
  have hmajorant :
      (fun z => ((W z + (M - m) : ℝ) : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ := by
    refine ⟨hshift, ?_⟩
    intro z hz
    constructor
    · apply EReal.coe_nonneg.mpr
      by_cases hzO : z ∈ O
      · have hWz : W z = P z := hWon z hzO
        rw [hWz]
        linarith [(hPbounds z hzO).1, hmBound, hmBoundExt, hshiftNonneg]
      · rw [hWoff z hzO]
        linarith [(hUrange z hz).1, hshiftNonneg]
    · apply EReal.coe_le_coe_iff.mpr
      by_cases hzO : z ∈ O
      · rw [hWon z hzO]
        linarith [(hPbounds z hzO).1, (hψrangeExtrema z hzO).2]
      · rw [hWoff z hzO]
        linarith [(hformulaOrder.1 z hz), hshiftNonneg]
  have hUsqueeze : ∀ z ∈ Ω, U z ≤ W z + (M - m) := by
    intro z hz
    exact EReal.coe_le_coe_iff.mp (hformulaOrder.2 _ hmajorant z hz)
  refine ⟨P, hPparabolic, ?_⟩
  intro z hz
  have hzO : z ∈ O := hQO (subset_closure hz)
  have hzΩ : z ∈ Ω := hOΩ hzO
  have hWz : W z = P z := hWon z hzO
  refine ⟨(hPbounds z hzO).1, (hPbounds z hzO).2, ?_, ?_⟩
  · simpa only [hWz] using hUsqueeze z hzΩ
  · exact (hPbounds z hzO).2.trans (hUrange z hzΩ).2

/-- Bounded homogeneous solutions share one interior modulus, applied to their
continuous pointwise representatives. -/
theorem contact_same_homogeneous_modulus {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Q E : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q)
    (hE : IsCompact E) (hEQ : E ⊆ Q)
    (a : ℝ) (ha : 0 ≤ a) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsPParabolic p Q H →
      (∀ z ∈ Q, |H z| ≤ a) →
      ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → |H x - H y| < ε := by
  obtain ⟨δ, hδ, hmod⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity
      hn p (Or.inr hp)).2.1 Q hQ E hE hEQ a ha ε hε
  refine ⟨δ, hδ, ?_⟩
  intro H hH hbound
  have hboundAE : ∀ᵐ z ∂volume.restrict Q, |H z| ≤ a := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    exact hbound z hz
  obtain ⟨V, hVAE, hV, hVmod⟩ := hmod H hH.2 hboundAE
  have hsame : Set.EqOn V H Q :=
    Measure.eqOn_open_of_ae_eq hVAE hQ hV.1 hH.1
  intro x hx y hy hxy
  simpa only [hsame (hEQ hx), hsame (hEQ hy)] using hVmod x hx y hy hxy

end PParabolic.Internal.TierC.BalayageContinuousOn
