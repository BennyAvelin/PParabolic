/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Perron.PerronOrder
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Supersolutions.Explicit.BarrierEquations
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open Set Filter MeasureTheory Wiener Wiener.Comparison
open scoped Topology ENNReal

private theorem niu1_pParabolic_add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsPParabolic p
      (PParabolic.spaceTimeCylinder D b T) u) (c : ℝ) :
    PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D b T)
      (fun z => u z + c) := by
  rcases hu with ⟨huC, huW⟩
  rcases huW with ⟨huLocal, G, hG, hEq⟩
  let u' : PParabolic.Space n × ℝ → ℝ := fun z => u z + c
  have hLocal' : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D b T) u' := by
    refine ⟨huLocal.1.add aestronglyMeasurable_const, ?_⟩
    intro E hE a d had hcompact hsub
    have hEbound : Bornology.IsBounded E :=
      PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder had hcompact
    have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a d u' G := by
      exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded hEbound
        (hG.2 E hE a d had hcompact hsub) c
    exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p hE hEbound a d u'
      henergy.value_memLp.aestronglyMeasurable).mpr ⟨G, henergy⟩
  have hG' : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D b T) u' G := by
    refine ⟨hG.1, ?_⟩
    intro E hE a d had hcompact hsub
    have hEbound : Bornology.IsBounded E :=
      PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder had hcompact
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded hEbound
      (hG.2 E hE a d had hcompact hsub) c
  have hEq' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y in PParabolic.spaceTimeCylinder D b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y) = 0 := by
    intro φ
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      rfl
    have hEqMeasure :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
      rw [hmeasure]
      change (∫ y in PParabolic.spaceTimeCylinder D b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0
      exact hEq φ
    have hEqShift :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const]
      exact hEqMeasure
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y
      ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D b T)) = 0
    rw [← hmeasure]
    exact hEqShift
  refine ⟨huC.add continuousOn_const, hLocal', G, hG', hEq'⟩

private theorem niu1_superparabolic_add_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal} {c : ℝ}
    (hv : PParabolic.IsSuperparabolic p U v) :
    PParabolic.IsSuperparabolic p U (fun z => v z + (c : EReal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hv.1.add' continuousOn_const.lowerSemicontinuousOn fun z hz =>
      EReal.continuousAt_add
        (Or.inr (EReal.coe_ne_bot c)) (Or.inl (hv.2.1 z hz))
  · intro z hz hbot
    rcases EReal.add_eq_bot_iff.mp hbot with h | h
    · exact hv.2.1 z hz h
    · exact EReal.coe_ne_bot c h
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    refine ⟨hz, ?_⟩
    intro htop
    have hcoe : ((v z).toReal : EReal) = v z :=
      EReal.coe_toReal hfinite (hv.2.1 z hz)
    have heq : v z + (c : EReal) = ((v z).toReal + c : ℝ) := by
      rw [EReal.coe_add, hcoe]
    change v z + (c : EReal) = ⊤ at htop
    rw [heq] at htop
    exact EReal.coe_ne_top _ htop
  · intro a b s t hab hst hcl h hcont hpar hbd z hz
    let Q := PParabolic.Analysis.Comparison.comparisonBox a b s t
    have hpar' : PParabolic.IsPParabolic p
        (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t)
        (fun y => h y - c) := by
      change PParabolic.IsPParabolic p Q h at hpar
      simpa only [Q, sub_eq_add_neg] using
        niu1_pParabolic_add_const hpar (-c)
    have hbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
        ((h y - c : ℝ) : EReal) ≤ v y := by
      intro y hy
      have hyU := hcl
        (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy)
      by_cases hyTop : v y = ⊤
      · simp [hyTop]
      · have hyBot := hv.2.1 y hyU
        have hcoe : ((v y).toReal : EReal) = v y :=
          EReal.coe_toReal hyTop hyBot
        have hbdCast : (h y : EReal) ≤ ((v y).toReal + c : ℝ) := by
          rw [EReal.coe_add, hcoe]
          exact hbd y hy
        have hbReal : h y ≤ (v y).toReal + c :=
          EReal.coe_le_coe_iff.mp hbdCast
        have hsub : h y - c ≤ (v y).toReal := by linarith
        have hcast : ((h y - c : ℝ) : EReal) ≤
            ((v y).toReal : EReal) := by
          rw [EReal.coe_sub]
          exact EReal.coe_le_coe_iff.mpr hsub
        rw [hcoe] at hcast
        exact hcast
    have hinside := hv.2.2.2 a b s t hab hst hcl (fun y => h y - c)
      (hcont.sub continuousOn_const) hpar' hbd' z hz
    by_cases hzTop : v z = ⊤
    · simp [hzTop]
    · have hzBot := hv.2.1 z (hcl (subset_closure hz))
      have hcoe : ((v z).toReal : EReal) = v z := EReal.coe_toReal hzTop hzBot
      have hinsideCast : ((h z - c : ℝ) : EReal) ≤
          ((v z).toReal : EReal) := by
        rw [hcoe]
        exact hinside
      have hsub : h z - c ≤ (v z).toReal := EReal.coe_le_coe_iff.mp hinsideCast
      change (h z : EReal) ≤ v z + (c : EReal)
      rw [show v z + (c : EReal) = ((v z).toReal + c : ℝ) by
        rw [EReal.coe_add, hcoe]]
      exact EReal.coe_le_coe_iff.mpr (by linarith)

private def withTopOrderIso {α β : Type} [Preorder α] [Preorder β]
    (e : α ≃o β) : WithTop α ≃o WithTop β where
  toFun := WithTop.map e
  invFun := WithTop.map e.symm
  left_inv := by
    intro x
    cases x <;> simp
  right_inv := by
    intro x
    cases x <;> simp
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp

private def withBotOrderIso {α β : Type} [Preorder α] [Preorder β]
    (e : α ≃o β) : WithBot α ≃o WithBot β where
  toFun := WithBot.map e
  invFun := WithBot.map e.symm
  left_inv := by
    intro x
    cases x <;> simp
  right_inv := by
    intro x
    cases x <;> simp
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp

private def shiftIso (c : ℝ) : EReal ≃o EReal :=
  withBotOrderIso (withTopOrderIso (OrderIso.addRight c))

private theorem shiftIso_apply (c : ℝ) (x : EReal) : shiftIso c x = x + (c : EReal) := by
  cases x with
  | bot =>
    change (⊥ : EReal) = ⊥ + (c : EReal)
    simp
  | top =>
    change (⊤ : EReal) = ⊤ + (c : EReal)
    simp
  | coe a =>
    change ((a + c : ℝ) : EReal) = (a : EReal) + (c : EReal)
    exact EReal.coe_add a c

private theorem liminf_shift {α : Type} (F : Filter α) [NeBot F]
    (v : α → EReal) (c : ℝ) :
    Filter.liminf v F + (c : EReal) ≤ Filter.liminf (fun x => v x + (c : EReal)) F := by
  have h := EReal.le_liminf_add (f := F) (u := v) (v := fun _ => (c : EReal))
  change Filter.liminf v F + (c : EReal) ≤ Filter.liminf (v + fun _ => (c : EReal)) F
  simpa only [Filter.liminf_const] using h

private theorem limsup_shift {α : Type} (F : Filter α) [NeBot F]
    (v : α → EReal) (c : ℝ) :
    Filter.limsup (fun x => v x + (c : EReal)) F ≤ Filter.limsup v F + (c : EReal) := by
  have h := EReal.limsup_add_le (f := F) (u := v) (v := fun _ => (c : EReal))
    (Or.inr (by simpa only [Filter.limsup_const] using EReal.coe_ne_top c))
    (Or.inr (by simpa only [Filter.limsup_const] using EReal.coe_ne_bot c))
  change Filter.limsup (v + fun _ => (c : EReal)) F ≤ Filter.limsup v F + (c : EReal)
  simpa only [Filter.limsup_const] using h

private theorem upper_member_shift {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : C(frontier U, ℝ)) (c : ℝ)
    (v : PParabolic.Space n × ℝ → EReal)
    (hv : PParabolic.IsSuperparabolic p U v ∧ (∃ b : ℝ, ∀ z ∈ U, (b : EReal) ≤ v z) ∧
      ∀ ζ : frontier U, (f ζ : EReal) ≤ Filter.liminf v (𝓝[U] (ζ : PParabolic.Space n × ℝ))) :
    PParabolic.IsSuperparabolic p U (fun z => v z + (c : EReal)) ∧
      (∃ b : ℝ, ∀ z ∈ U, (b : EReal) ≤ v z + (c : EReal)) ∧
      ∀ ζ : frontier U, ((f ζ + c : ℝ) : EReal) ≤
        Filter.liminf (fun z => v z + (c : EReal)) (𝓝[U] (ζ : PParabolic.Space n × ℝ)) := by
  obtain ⟨hs, ⟨b,hb⟩, he⟩ := hv
  refine ⟨niu1_superparabolic_add_const hs, ⟨b+c, ?_⟩, ?_⟩
  · intro z hz
    have h := (shiftIso c).monotone (hb z hz)
    simpa only [shiftIso_apply, ← EReal.coe_add] using h
  · intro ζ
    let : NeBot (𝓝[U] (ζ : PParabolic.Space n × ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
    have h := (shiftIso c).monotone (he ζ)
    simp only [shiftIso_apply, ← EReal.coe_add] at h
    exact h.trans (liminf_shift _ v c)

private theorem lower_member_shift {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : C(frontier U, ℝ)) (c : ℝ)
    (v : PParabolic.Space n × ℝ → EReal)
    (hv : PParabolic.IsSubparabolic p U v ∧ (∃ b : ℝ, ∀ z ∈ U, v z ≤ (b : EReal)) ∧
      ∀ ζ : frontier U, Filter.limsup v (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal)) :
    PParabolic.IsSubparabolic p U (fun z => v z + (c : EReal)) ∧
      (∃ b : ℝ, ∀ z ∈ U, v z + (c : EReal) ≤ (b : EReal)) ∧
      ∀ ζ : frontier U, Filter.limsup (fun z => v z + (c : EReal))
        (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ ((f ζ + c : ℝ) : EReal) := by
  obtain ⟨hs, ⟨b,hb⟩, he⟩ := hv
  refine ⟨?_, ⟨b+c, ?_⟩, ?_⟩
  · change PParabolic.IsSuperparabolic p U (fun z => -(v z + (c : EReal)))
    have h := niu1_superparabolic_add_const (c := -c) hs
    have heq : (fun z => -(v z + (c : EReal))) =
        (fun z => -v z + ((-c : ℝ) : EReal)) := by
      funext z
      cases v z <;> simp [← EReal.coe_neg, ← EReal.coe_add, add_comm]
    rw [heq]
    exact h
  · intro z hz
    have h := (shiftIso c).monotone (hb z hz)
    simpa only [shiftIso_apply, ← EReal.coe_add] using h
  · intro ζ
    let : NeBot (𝓝[U] (ζ : PParabolic.Space n × ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
    have h := (shiftIso c).monotone (he ζ)
    simp only [shiftIso_apply, ← EReal.coe_add] at h
    exact (limsup_shift _ v c).trans h

private theorem shiftIso_symm_apply (c : ℝ) (x : EReal) :
    (shiftIso c).symm x = x + ((-c : ℝ) : EReal) := by
  change shiftIso (-c) x = _
  exact shiftIso_apply (-c) x

private theorem inf_sup_shift {X : Type} (A B : Set (X → EReal)) (c : ℝ)
    (hab : ∀ v ∈ A, (fun z => v z + (c : EReal)) ∈ B)
    (hba : ∀ v ∈ B, (fun z => v z + ((-c : ℝ) : EReal)) ∈ A)
    (z : X) :
    (⨅ v : B, v.1 z) = (⨅ v : A, v.1 z) + (c : EReal) ∧
    (⨆ v : B, v.1 z) = (⨆ v : A, v.1 z) + (c : EReal) := by
  have hi : (⨅ v : B, v.1 z) = (shiftIso c) (⨅ v : A, v.1 z) := by
    apply le_antisymm
    · rw [(shiftIso c).map_iInf]
      apply le_iInf
      intro v
      rw [shiftIso_apply]
      exact iInf_le (fun w : B => w.1 z) ⟨fun y => v.1 y + (c : EReal), hab v.1 v.2⟩
    · apply le_iInf
      intro v
      rw [← (shiftIso c).apply_symm_apply (v.1 z)]
      apply ((shiftIso c).le_iff_le).mpr
      have hm : (shiftIso c).symm (v.1 z) = (v.1 z + ((-c : ℝ) : EReal)) := shiftIso_symm_apply c _
      rw [hm]
      exact iInf_le (fun w : A => w.1 z) ⟨fun y => v.1 y + ((-c : ℝ) : EReal), hba v.1 v.2⟩
  have hs : (⨆ v : B, v.1 z) = (shiftIso c) (⨆ v : A, v.1 z) := by
    apply le_antisymm
    · apply iSup_le
      intro v
      rw [← (shiftIso c).apply_symm_apply (v.1 z)]
      apply ((shiftIso c).le_iff_le).mpr
      have hm : (shiftIso c).symm (v.1 z) = (v.1 z + ((-c : ℝ) : EReal)) := shiftIso_symm_apply c _
      rw [hm]
      exact le_iSup (fun w : A => w.1 z) ⟨fun y => v.1 y + ((-c : ℝ) : EReal), hba v.1 v.2⟩
    · rw [(shiftIso c).map_iSup]
      apply iSup_le
      intro v
      rw [shiftIso_apply]
      exact le_iSup (fun w : B => w.1 z) ⟨fun y => v.1 y + (c : EReal), hab v.1 v.2⟩
  simpa only [shiftIso_apply] using And.intro hi hs

/-- Translation by a real constant commutes with both literal Perron envelopes. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_literal_add_constant {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (f : C(frontier U, ℝ)) (c : ℝ) :
    let upper := fun h : C(frontier U, ℝ) =>
      {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSuperparabolic p U v ∧
        (∃ b : ℝ, ∀ z ∈ U, (b : EReal) ≤ v z) ∧
        ∀ ζ : frontier U, (h ζ : EReal) ≤ Filter.liminf v (𝓝[U] (ζ : PParabolic.Space n × ℝ))}
    let lower := fun h : C(frontier U, ℝ) =>
      {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSubparabolic p U v ∧
        (∃ b : ℝ, ∀ z ∈ U, v z ≤ (b : EReal)) ∧
        ∀ ζ : frontier U, Filter.limsup v (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (h ζ : EReal)}
    let g := f + ContinuousMap.const (frontier U) c
    ∀ z, (⨅ v : upper g, v.1 z) = (⨅ v : upper f, v.1 z) + (c : EReal) ∧
      (⨆ v : lower g, v.1 z) = (⨆ v : lower f, v.1 z) + (c : EReal) := by
  classical
  let upper := fun h : C(frontier U, ℝ) =>
      {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSuperparabolic p U v ∧
        (∃ b : ℝ, ∀ z ∈ U, (b : EReal) ≤ v z) ∧
        ∀ ζ : frontier U, (h ζ : EReal) ≤ Filter.liminf v (𝓝[U] (ζ : PParabolic.Space n × ℝ))}
  let lower := fun h : C(frontier U, ℝ) =>
      {v : PParabolic.Space n × ℝ → EReal | PParabolic.IsSubparabolic p U v ∧
        (∃ b : ℝ, ∀ z ∈ U, v z ≤ (b : EReal)) ∧
        ∀ ζ : frontier U, Filter.limsup v (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (h ζ : EReal)}
  let g := f + ContinuousMap.const (frontier U) c
  change ∀ z, (⨅ v : upper g, v.1 z) = (⨅ v : upper f, v.1 z) + (c : EReal) ∧
      (⨆ v : lower g, v.1 z) = (⨆ v : lower f, v.1 z) + (c : EReal)
  have ufor : ∀ v ∈ upper f, (fun z => v z + (c : EReal)) ∈ upper g := by
    intro v hv
    exact Wiener.PotentialTheory.upper_member_shift p U f c v hv
  have uback : ∀ v ∈ upper g, (fun z => v z + ((-c : ℝ) : EReal)) ∈ upper f := by
    intro v hv
    have h := Wiener.PotentialTheory.upper_member_shift p U g (-c) v hv
    change PParabolic.IsSuperparabolic p U (fun z => v z + ((-c : ℝ) : EReal)) ∧
      (∃ b : ℝ, ∀ z ∈ U, (b : EReal) ≤ v z + ((-c : ℝ) : EReal)) ∧
      ∀ ζ : frontier U, (f ζ : EReal) ≤ Filter.liminf (fun z => v z + ((-c : ℝ) : EReal)) (𝓝[U] (ζ : PParabolic.Space n × ℝ))
    simpa only [g, ContinuousMap.add_apply, ContinuousMap.const_apply, add_neg_cancel_right] using h
  have lfor : ∀ v ∈ lower f, (fun z => v z + (c : EReal)) ∈ lower g := by
    intro v hv
    exact Wiener.PotentialTheory.lower_member_shift p U f c v hv
  have lback : ∀ v ∈ lower g, (fun z => v z + ((-c : ℝ) : EReal)) ∈ lower f := by
    intro v hv
    have h := Wiener.PotentialTheory.lower_member_shift p U g (-c) v hv
    change PParabolic.IsSubparabolic p U (fun z => v z + ((-c : ℝ) : EReal)) ∧
      (∃ b : ℝ, ∀ z ∈ U, v z + ((-c : ℝ) : EReal) ≤ (b : EReal)) ∧
      ∀ ζ : frontier U, Filter.limsup (fun z => v z + ((-c : ℝ) : EReal)) (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal)
    simpa only [g, ContinuousMap.add_apply, ContinuousMap.const_apply, add_neg_cancel_right] using h
  intro z
  exact ⟨(Wiener.PotentialTheory.inf_sup_shift (upper f) (upper g) c ufor uback z).1,
    (Wiener.PotentialTheory.inf_sup_shift (lower f) (lower g) c lfor lback z).2⟩

end Wiener.PotentialTheory
