/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.GeneralReference.Balayage
public import PParabolic.Supersolutions.Classes
import PParabolic.Elliptic.Capacity.StationaryMajorant
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.SingularBoundaryCollar
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.SingularPasting
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Obstacle.Reduction.ContinuousEnvelope
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Singular continuity and translation estimates for balayage. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace PParabolic.Internal.TierC.BalayageContinuousOn

/-- The literal formula and the seam comparison give the
translation estimate on every point whose translate remains in the
continuation. -/
theorem singular_translation_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (D : Set (Space n)) (hD : IsOpen D) (b σ ε ρ : ℝ)
    (ψ u : Space n × ℝ → ℝ) (W : Space n → ℝ)
    (hψ : Continuous ψ)
    (hformula : ∀ z ∈ D ×ˢ Ioi b,
      (u z : EReal) = Analysis.Comparison.lowerRegularization (D ×ˢ Ioi b)
        (Supersolutions.Comparison.pointwiseReduction p (D ×ˢ Ioi b) ψ) z)
    (hu : IsSuperparabolic p (D ×ˢ Ioi b) (fun z => (u z : EReal)))
    (hu0 : ∀ z ∈ D ×ˢ Ioi b, 0 ≤ u z)
    (huW : ∀ z ∈ D ×ˢ Ioi b, u z ≤ W z.1)
    (hinit : ∀ z ∈ D ×ˢ Ioo b (b + σ), u z = 0)
    (hε : 0 < ε)
    (hcollar : ∀ x ∈ D, ∀ y ∉ D, dist x y < ρ → W x < ε)
    (a : Space n × ℝ) (ha : ‖a.1‖ < ρ) (hat : |a.2| < σ)
    (hshift : ∀ z, ψ z ≤ ψ (a + z) + ε) :
    ∀ z ∈ (D ×ˢ Ioi b) ∩ (fun z => a + z) ⁻¹' (D ×ˢ Ioi b),
      u z ≤ u (a + z) + ε := by
  let Ω := D ×ˢ Ioi b
  let G := Ω ∩ (fun z => a + z) ⁻¹' Ω
  have hΩ : IsOpen Ω := hD.prod isOpen_Ioi
  have hG : IsOpen G := hΩ.inter (hΩ.preimage (continuous_const.add continuous_id))
  have htransport := PParabolic.IsSuperparabolic.translate_space_time hn p hp Ω hΩ u hu a
  have hw := PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source p G
    (fun z => u (a + z)) (PParabolic.IsSuperparabolic.restrict_open htransport hG inter_subset_right) ε
  have hψu :=
    (PParabolic.GeneralReference.obstacle_le_and_le_majorants_of_envelope_formula p Ω hΩ ψ u hψ hformula).1
  apply PParabolic.Internal.TierC.BalayageContinuousOn.translation_pasted_comparison hn p hp Ω G hΩ hG inter_subset_left ψ u
    (fun z => u (a + z) + ε) hψ hformula hu hu0 hw
  · intro z hz
    exact ⟨add_nonneg (hu0 (a + z) hz.2) hε.le,
      (hshift z).trans (by linarith [hψu (a + z) hz.2])⟩
  · exact PParabolic.Internal.TierC.BalayageContinuousOn.singular_translation_seam D b σ ε ρ u W hu0 huW hinit hε hcollar
      a ha hat

/-- For the same formula representative, the two opposite
translation estimates imply uniform continuity on the whole continuation,
including its obstacle contact points. -/
theorem singular_translation_uniform_continuity {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b : ℝ)
    (ψ u : Space n × ℝ → ℝ) (W : Space n → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hformula : ∀ z ∈ D ×ˢ Ioi b,
      (u z : EReal) = Analysis.Comparison.lowerRegularization (D ×ˢ Ioi b)
        (Supersolutions.Comparison.pointwiseReduction p (D ×ˢ Ioi b) ψ) z)
    (hu : IsSuperparabolic p (D ×ˢ Ioi b) (fun z => (u z : EReal)))
    (hu0 : ∀ z ∈ D ×ˢ Ioi b, 0 ≤ u z)
    (hW : ContinuousOn W (closure D))
    (hWzero : ∀ x ∈ frontier D, W x = 0)
    (hWsuper : IsSuperparabolic p (D ×ˢ Ioi b) (fun z => (W z.1 : EReal)))
    (hWmajor : ∀ z ∈ D ×ˢ Ioi b, 0 ≤ W z.1 ∧ ψ z ≤ W z.1)
    (σ : ℝ) (hσ : 0 < σ)
    (hinit : ∀ z ∈ D ×ˢ Ioo b (b + σ), u z = 0) :
    UniformContinuousOn u (D ×ˢ Ioi b) := by
  let Ω := D ×ˢ Ioi b
  have hΩ : IsOpen Ω := hD.prod isOpen_Ioi
  have hleast := (PParabolic.GeneralReference.obstacle_le_and_le_majorants_of_envelope_formula p Ω hΩ ψ u hψ hformula).2
  have huW : ∀ z ∈ Ω, u z ≤ W z.1 := by
    intro z hz
    apply EReal.coe_le_coe_iff.mp
    exact hleast (fun z => (W z.1 : EReal))
      ⟨hWsuper, fun z hz => ⟨EReal.coe_nonneg.mpr (hWmajor z hz).1,
        EReal.coe_le_coe_iff.mpr (hWmajor z hz).2⟩⟩ z hz
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨η, hη, hψmod⟩ := Metric.uniformContinuous_iff.mp
    (hcψ.uniformContinuous_of_continuous hψ) (ε / 2) hhalf
  obtain ⟨ρ, hρ, hcollar⟩ :=
    (PParabolic.Internal.TierC.BalayageContinuousOn.singular_cap_zero_extension_collar D hD hDb W hW hWzero).2
      (ε / 2) hhalf
  let r := min η (min ρ σ)
  have hr : 0 < r := lt_min hη (lt_min hρ hσ)
  have hcompare : ∀ a : Space n × ℝ, ‖a‖ < r →
      ∀ z ∈ Ω ∩ (fun z => a + z) ⁻¹' Ω, u z ≤ u (a + z) + ε / 2 := by
    intro a ha
    have haη : ‖a‖ < η := ha.trans_le (min_le_left _ _)
    have haρ : ‖a‖ < ρ := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have haσ : ‖a‖ < σ := ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    apply singular_translation_comparison hn p hp D hD b σ (ε / 2) ρ ψ u W
      hψ hformula hu hu0 huW hinit hhalf hcollar a ((norm_fst_le a).trans_lt haρ)
      (by simpa only [Real.norm_eq_abs] using (norm_snd_le a).trans_lt haσ)
    intro z
    have hdist : dist z (a + z) = ‖a‖ := by
      have heq : z - (a + z) = -a := by abel
      rw [dist_eq_norm, heq, norm_neg]
    have hmod := hψmod (hdist ▸ haη)
    rw [Real.dist_eq] at hmod
    have hupper := (abs_sub_lt_iff.mp hmod).1
    linarith
  refine ⟨r, hr, ?_⟩
  intro x hx y hy hxy
  have hyx : ‖y - x‖ < r := by rwa [← dist_eq_norm, dist_comm]
  have hxy' : ‖x - y‖ < r := by rwa [← dist_eq_norm]
  have hforward := hcompare (y - x) hyx x ⟨hx, by
    change (y - x) + x ∈ Ω
    simpa only [sub_add_cancel] using hy⟩
  have hbackward := hcompare (x - y) hxy' y ⟨hy, by
    change (x - y) + y ∈ Ω
    simpa only [sub_add_cancel] using hx⟩
  simp only [sub_add_cancel] at hforward hbackward
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (abs_le.mpr ⟨?_, ?_⟩) (half_lt_self hε)
  · linarith
  · linarith

/-- In dimension at least two and the singular Wiener range, the continuation balayage of a
continuous compactly supported obstacle has a real representative continuous on the whole
continuation, including its contact set (forthcoming revision of arXiv:2610.26466, `lem:penalty`). -/
theorem exists_continuousOn_eq_balayage_of_singular {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) (hψ : Continuous ψ.function) :
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : GeneralReference.continuation D b,
        (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
      ContinuousOn u (GeneralReference.continuation D b) := by
  classical
  let Ω : Set (Space n × ℝ) := D.carrier ×ˢ Ioi b
  obtain ⟨u, hbal, hsuper, _, hu0, _⟩ :=
    PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p (Or.inl hp) D b ψ
  obtain ⟨u₁, hbal₁, _, _, _, _, _, ⟨σ, hσ, hstrip⟩, _⟩ :=
    balayage_properties hn p (Or.inl hp) D b ψ
  have huEq (z : GeneralReference.continuation D b) : u z.val = u₁ z.val := by
    apply EReal.coe_injective
    exact (hbal z).trans (hbal₁ z).symm
  have hformula : ∀ z ∈ Ω,
      (u z : EReal) = Analysis.Comparison.lowerRegularization Ω
        (Supersolutions.Comparison.pointwiseReduction p Ω ψ.function) z := by
    intro z hz
    have hz' : z ∈ GeneralReference.continuation D b := by
      simpa [Ω, GeneralReference.continuation] using hz
    simpa only [GeneralReference.balayage, GeneralReference.continuation, Ω] using
      hbal ⟨z, hz'⟩
  have hsuper' : IsSuperparabolic p Ω (fun z => (u z : EReal)) := by
    simpa only [Ω, GeneralReference.continuation] using hsuper
  have hu0' : ∀ z ∈ Ω, 0 ≤ u z := by
    intro z hz
    have hz' : z ∈ GeneralReference.continuation D b := by
      simpa [Ω, GeneralReference.continuation] using hz
    exact hu0 ⟨z, hz'⟩
  have hinit : ∀ z ∈ D.carrier ×ˢ Ioo b (b + σ), u z = 0 := by
    intro z hz
    have hzΩ : z ∈ Ω := ⟨hz.1, hz.2.1⟩
    have hz' : z ∈ GeneralReference.continuation D b := by
      simpa [Ω, GeneralReference.continuation] using hzΩ
    have hzCylinder : z ∈ spaceTimeCylinder D.carrier b (b + σ) := by
      simpa [spaceTimeCylinder] using hz
    exact (huEq ⟨z, hz'⟩).trans (hstrip z hzCylinder)
  rcases ψ.bounded with ⟨A, hA⟩
  let a : ℝ := max 0 A
  have ha : 0 ≤ a := le_max_left _ _
  have hψa : ∀ z : Space n × ℝ, ψ.function z ≤ a := by
    intro z
    exact (hA ⟨z, rfl⟩).trans (le_max_right _ _)
  have hK : IsCompact (tsupport ψ.function) := ψ.compactSupport
  obtain ⟨B, v, c, W, _, _, _, hvcont, hvzero, hvnonneg, _, hc, hWexpr,
      _, hWcont, hWsuper, _, hWcover, hWfrontier⟩ :=
    PParabolic.Elliptic.Internal.exists_stationary_poisson_majorant hn p (Or.inl hp) D b (tsupport ψ.function)
      hK ψ.support_subset a ha
  let w : Space n → ℝ := fun x => min a (c * v x)
  have hWzero : ∀ x ∈ frontier D.carrier, w x = 0 := by
    intro x hx
    apply EReal.coe_injective
    simpa only [hWexpr, w, EReal.coe_zero] using hWfrontier x hx b
  have hWcont' : ContinuousOn w (closure D.carrier) := by
    simpa only [w] using hWcont
  have hWsuper' : IsSuperparabolic p Ω (fun z => (w z.1 : EReal)) := by
    simpa only [GeneralReference.continuation, Ω, hWexpr, w] using hWsuper
  have hWmajor : ∀ z ∈ Ω, 0 ≤ w z.1 ∧ ψ.function z ≤ w z.1 := by
    intro z hz
    have hw0 : 0 ≤ w z.1 :=
      le_min ha (mul_nonneg hc (hvnonneg z.1 (subset_closure hz.1)))
    refine ⟨hw0, ?_⟩
    by_cases hzK : z ∈ tsupport ψ.function
    · have hcover := hWcover z hzK
      rw [hWexpr] at hcover
      have hcover' : a ≤ w z.1 := by
        exact EReal.coe_le_coe_iff.mp hcover
      exact (hψa z).trans hcover'
    · have hzero : ψ.function z = 0 := by
        by_contra hne
        exact hzK (subset_tsupport ψ.function (Function.mem_support.mpr hne))
      rw [hzero]
      exact hw0
  have hUC :=
    PParabolic.Internal.TierC.BalayageContinuousOn.singular_translation_uniform_continuity hn p (Or.inl hp)
      D.carrier D.geometry.1 D.geometry.2.2.1 b ψ.function u w
      hψ ψ.compactSupport hformula hsuper' hu0' hWcont' hWzero hWsuper'
      hWmajor σ hσ hinit
  refine ⟨u, ?_, ?_⟩
  · exact hbal
  · simpa only [GeneralReference.continuation, Ω] using hUC.continuousOn

end PParabolic.Internal.TierC.BalayageContinuousOn
