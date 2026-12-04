/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.Supersolutions.Classes
import PParabolic.Boundary.Necessity.MonotoneSupremum
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Analysis.Order.ERealSupremum
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import Mathlib.Topology.Order.MonotoneConvergence

/-! The selected clipped penalty family has a monotone real limit with the
uniform estimates and superparabolic and weak supersolution properties needed
by the degenerate penalty construction. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

/-- For the fixed,
pointwise ordered continuous penalty representatives, the one real supremum is
lower semicontinuous, comparison-superparabolic, locally bounded, and a weak
supersolution; the representatives converge pointwise to that same supremum. (manuscript, `lem:penalty`) -/
theorem monotone_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ) (ha : 0 ≤ a)
    (V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hVsuper : ∀ j, PParabolic.IsSuperparabolic p (D.carrier ×ˢ Ioi b)
      (fun z => (V j z : EReal)))
    (hVcont : ∀ j, ContinuousOn (V j) (D.carrier ×ˢ Ioi b))
    (hVbounds : ∀ j z, z ∈ D.carrier ×ˢ Ioi b → 0 ≤ V j z ∧ V j z ≤ a)
    (hVorder : ∀ j z, z ∈ D.carrier ×ˢ Ioi b → V j z ≤ V (j + 1) z) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      (∀ z, U z = sSup (range (fun j => V j z))) ∧
      LowerSemicontinuousOn (fun z => (U z : EReal)) (D.carrier ×ˢ Ioi b) ∧
      PParabolic.IsSuperparabolic p (D.carrier ×ˢ Ioi b)
        (fun z => (U z : EReal)) ∧
      PParabolic.IsWeakSupersolution p (D.carrier ×ˢ Ioi b) U ∧
      (∀ z ∈ D.carrier ×ˢ Ioi b, 0 ≤ U z ∧ U z ≤ a) ∧
      (∀ z ∈ D.carrier ×ˢ Ioi b,
        Tendsto (fun j => V j z) atTop (𝓝 (U z))) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  let U : PParabolic.Space n × ℝ → ℝ := fun z => sSup (range (fun j => V j z))
  have hΩ : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  have hrangeBound (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      BddAbove (range (fun j => V j z)) := by
    refine ⟨a, ?_⟩
    rintro y ⟨j, rfl⟩
    exact (hVbounds j z hz).2
  have hUrange (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ U z ∧ U z ≤ a := by
    constructor
    · exact (hVbounds 0 z hz).1 |>.trans (le_csSup (hrangeBound z hz) ⟨0, rfl⟩)
    · apply csSup_le (range_nonempty _)
      rintro y ⟨j, rfl⟩
      exact (hVbounds j z hz).2
  have hUeq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((U z : ℝ) : EReal) = ⨆ j, (V j z : EReal) := by
    exact PParabolic.Analysis.coe_sSup_range_eq_iSup (hrangeBound z hz)
  have hmonoE : ∀ j z, z ∈ Ω → (V j z : EReal) ≤ (V (j + 1) z : EReal) := by
    intro j z hz
    exact EReal.coe_le_coe_iff.mpr (hVorder j z hz)
  have hboundE : ∀ j z, z ∈ Ω →
      (0 : EReal) ≤ (V j z : EReal) ∧ (V j z : EReal) ≤ (a : EReal) := by
    intro j z hz
    exact ⟨EReal.coe_le_coe_iff.mpr (hVbounds j z hz).1,
      EReal.coe_le_coe_iff.mpr (hVbounds j z hz).2⟩
  have hsupE : PParabolic.IsSuperparabolic p Ω
      (fun z => ⨆ j, (V j z : EReal)) := by
    exact (PParabolic.Boundary.Internal.Necessity.bounded_pointwise_increasing_supremum_source
      hn p (Or.inr hp2) Ω hΩ (fun j z => (V j z : EReal)) a ha
      hVsuper hmonoE hboundE).1
  have hUsuper : PParabolic.IsSuperparabolic p Ω (fun z => (U z : EReal)) :=
    PParabolic.IsSuperparabolic.congr_on hsupE (fun z hz => (hUeq z hz).symm)
  have hVls (j : ℕ) : LowerSemicontinuous (fun z : Ω => (V j z.val : EReal)) := by
    change LowerSemicontinuous (Ω.domRestrict (fun z => (V j z : EReal)))
    apply lowerSemicontinuous_restrict_iff.mpr
    exact (continuous_coe_real_ereal.comp_continuousOn (hVcont j)).lowerSemicontinuousOn
  have hUsubLsc : LowerSemicontinuous (fun z : Ω => (U z.val : EReal)) := by
    have heq : (fun z : Ω => (U z.val : EReal)) =
        fun z => ⨆ j, (V j z.val : EReal) := by
      funext z
      exact hUeq z.val z.property
    rw [heq]
    exact lowerSemicontinuous_iSup hVls
  have hUlsc : LowerSemicontinuousOn (fun z => (U z : EReal)) Ω :=
    lowerSemicontinuous_restrict_iff.mp hUsubLsc
  have hlocal : ∀ z ∈ Ω, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ S ∩ Ω, |U y| ≤ M := by
    intro z hz
    refine ⟨univ, univ_mem, a, ?_⟩
    intro y hy
    have hUy := hUrange y hy.2
    exact abs_le.mpr ⟨(neg_nonpos.mpr ha).trans hUy.1, hUy.2⟩
  have hUweak : PParabolic.IsWeakSupersolution p Ω U :=
    PParabolic.IsSuperparabolic.isWeakSupersolution hn p (Or.inr hp2) Ω hΩ U hUsuper hlocal
  have hseqMono (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Monotone (fun j => V j z) := by
    intro i k hik
    induction hik with
    | refl => exact le_rfl
    | @step j hj ih => exact ih.trans (hVorder j z hz)
  refine ⟨U, ?_, hUlsc, hUsuper, hUweak, hUrange, ?_⟩
  · intro z
    rfl
  · intro z hz
    exact tendsto_atTop_isLUB (hseqMono z hz)
      ((hseqMono z hz).directed_le.directedOn_range.isLUB_csSup
        (range_nonempty _) (hrangeBound z hz))

end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate
end
