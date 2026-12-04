/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Sufficiency.LocalMajorantBoundaryComplete
public import PParabolic.Boundary.Sufficiency.FiniteFirstCrossing
import PParabolic.Boundary.Sufficiency.DivergenceRegularityLocalPerronBound
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.Capacity
open scoped Topology ENNReal BigOperators

private theorem pParabolic_add_const_on_cylinder_probe {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D b T) u)
    (c : ℝ) :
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
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D b T) := by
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
      ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D b T)) = 0
    rw [← hmeasure]
    exact hEqShift
  refine ⟨huC.add continuousOn_const, hLocal', G, hG', hEq'⟩

private theorem superparabolic_add_const_probe {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal} {c : ℝ}
    (hv : PParabolic.IsSuperparabolic p U v) :
    PParabolic.IsSuperparabolic p U (fun z => v z + (c : EReal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hv.1.add' continuousOn_const.lowerSemicontinuousOn fun z hz =>
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c)) (Or.inl (hv.2.1 z hz))
  · intro z hz hbot
    have hiff := EReal.add_eq_bot_iff.mp hbot
    rcases hiff with h | h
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
    exact (EReal.coe_ne_top _) htop
  · intro a b s t hab hst hcl h hcont hpar hbd z hz
    let Q := PParabolic.Analysis.Comparison.comparisonBox a b s t
    have hpar' : PParabolic.IsPParabolic p
        (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t) (fun y => h y-c) := by
      change PParabolic.IsPParabolic p Q h at hpar
      simpa only [Q, sub_eq_add_neg] using
        pParabolic_add_const_on_cylinder_probe hpar (-c)
    have hbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t, ((h y-c : ℝ) : EReal) ≤ v y := by
      intro y hy
      have hyU := hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy)
      by_cases hyTop : v y = ⊤
      · simp [hyTop]
      · have hyBot := hv.2.1 y hyU
        have hcoe : ((v y).toReal : EReal) = v y :=
          EReal.coe_toReal hyTop hyBot
        have hsum : v y + (c : EReal) = ((v y).toReal+c : ℝ) := by
          rw [EReal.coe_add, hcoe]
        have hbdCast : (h y : EReal) ≤ ((v y).toReal+c : ℝ) := by
          rw [EReal.coe_add, hcoe]
          exact hbd y hy
        have hbReal : h y ≤ (v y).toReal+c :=
          EReal.coe_le_coe_iff.mp hbdCast
        have hsub : h y-c ≤ (v y).toReal := by linarith
        have hcast : ((h y-c : ℝ) : EReal) ≤ ((v y).toReal : EReal) := by
          rw [EReal.coe_sub]
          exact EReal.coe_le_coe_iff.mpr hsub
        rw [hcoe] at hcast
        exact hcast
    have hinside := hv.2.2.2 a b s t hab hst hcl (fun y => h y-c)
      (hcont.sub continuousOn_const) hpar' hbd' z hz
    by_cases hzTop : v z = ⊤
    · simp [hzTop]
    · have hzBot := hv.2.1 z (hcl (subset_closure hz))
      have hcoe : ((v z).toReal : EReal) = v z := EReal.coe_toReal hzTop hzBot
      have hsum : v z + (c : EReal) = ((v z).toReal+c : ℝ) := by
        rw [EReal.coe_add, hcoe]
      have hinsideCast : ((h z-c : ℝ) : EReal) ≤ ((v z).toReal : EReal) := by
        rw [hcoe]
        exact hinside
      have hsub : h z-c ≤ (v z).toReal := EReal.coe_le_coe_iff.mp hinsideCast
      change (h z : EReal) ≤ v z + (c : EReal)
      rw [hsum]
      exact EReal.coe_le_coe_iff.mpr (by linarith)

private theorem shift_lower (x : EReal) (r s : ℝ) (h : (r : EReal) ≤ x) :
    ((r-s : ℝ) : EReal) ≤ x + ((-s : ℝ) : EReal) := by
  cases x with
  | bot => simp at h
  | top => simp
  | coe x =>
    have hh := EReal.coe_le_coe_iff.mp h
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

private theorem unshift_lower (x : EReal) (r s : ℝ)
    (h : (r : EReal) ≤ x + ((-s : ℝ) : EReal)) : ((r+s : ℝ) : EReal) ≤ x := by
  cases x with
  | bot => simp at h
  | top => simp
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    apply EReal.coe_le_coe_iff.mpr
    linarith

/-- Finite accumulation of the source compact reductions along nested receivers. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.finite_accumulation_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (a H : ℝ) (ha : 0 < a) (hH : a < H) (N : ℕ) (hN : 1 ≤ N)
    (δ : Fin N → ℝ) (hδ : ∀ i, 0 < δ i ∧ δ i ≤ a)
    (d : Fin N → PParabolic.CapacityDatum n) (hd : ∀ i, (d i).height = a)
    (G : Fin N → Set (PParabolic.Space n × ℝ)) (hG : ∀ i, G i ⊆ PParabolic.Capacity.cylinder (d i))
    (hrec : ∀ i z (hz : z ∈ G i),
      (δ i : EReal) ≤ PParabolic.capacitaryPotential p (d i) ⟨z, hG i hz⟩)
    (hchain : ∀ i j : Fin N, j.val = i.val + 1 → PParabolic.Capacity.cylinder (d j) ⊆ G i)
    (htotal : H-a < ∑ i : Fin N, δ i) :
    ∃ nstar : ℕ, 1 ≤ nstar ∧ nstar ≤ N ∧
      (∀ k, k < nstar → PParabolic.Boundary.Internal.Sufficiency.prefixSum δ k ≤ H-a) ∧
      H-a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar ∧ PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (nstar-1) ≤ H-a ∧
      PParabolic.Boundary.Internal.Sufficiency.prefixSum δ nstar ≤ H ∧
      (∀ k, k ≤ N → H-a < PParabolic.Boundary.Internal.Sufficiency.prefixSum δ k → nstar ≤ k) ∧
      ∀ w : PParabolic.Space n × ℝ → EReal,
        (∀ i, PParabolic.IsSuperparabolic p (PParabolic.Capacity.cylinder (d i)) w) →
        (∀ i z, z ∈ PParabolic.Capacity.cylinder (d i) → (0 : EReal) ≤ w z) →
        (∀ i, i.val < nstar → ∀ z ∈ (d i).compactSet, (H : EReal) ≤ w z) →
        ∀ i, i.val < nstar → ∀ z ∈ G i,
          (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (i.val+1) : EReal) ≤ w z := by
  classical
  obtain ⟨nstar,hstarpos,hstarle,hbefore,hcross,hprev,hupper,hmin,_hunique⟩ :=
    PParabolic.Boundary.Internal.Sufficiency.finite_first_crossing a H N δ ha hH hN hδ htotal
  refine ⟨nstar,hstarpos,hstarle,hbefore,hcross,hprev,hupper,hmin,?_⟩
  intro w hw hw0 hmaj
  have hind : ∀ k : ℕ, ∀ hk : k < nstar, ∀ hi : k < N,
      ∀ z ∈ G ⟨k,hi⟩, (PParabolic.Boundary.Internal.Sufficiency.prefixSum δ (k+1) : EReal) ≤ w z := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk hi
      let i : Fin N := ⟨k,hi⟩
      let S : ℝ := PParabolic.Boundary.Internal.Sufficiency.prefixSum δ k
      have hbound : ∀ z ∈ PParabolic.Capacity.cylinder (d i), (S : EReal) ≤ w z := by
        intro z hz
        by_cases hk0 : k = 0
        · subst k
          simpa [S] using hw0 i z hz
        · let j : Fin N := ⟨k-1,by omega⟩
          have hzj : z ∈ G j := hchain j i (by dsimp [j,i]; omega) hz
          have hv := ih (k-1) (by omega) (by omega) (by omega) z hzj
          simpa [S,j, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)] using hv
      let w' : PParabolic.Space n × ℝ → EReal := fun z => w z + ((-S : ℝ) : EReal)
      have hw' : PParabolic.IsSuperparabolic p (PParabolic.Capacity.cylinder (d i)) w' :=
        Wiener.Sufficiency.superparabolic_add_const_probe (c := -S) (hw i)
      have hw0' : ∀ z ∈ PParabolic.Capacity.cylinder (d i), (0 : EReal) ≤ w' z := by
        intro z hz
        have h := Wiener.Sufficiency.shift_lower (w z) S S (hbound z hz)
        simpa [w'] using h
      have hwa' : ∀ z ∈ (d i).compactSet, (a : EReal) ≤ w' z := by
        intro z hz
        have h := Wiener.Sufficiency.shift_lower (w z) H S (hmaj i hk z hz)
        have hs : a ≤ H-S := by dsimp [S]; linarith [hbefore k hk]
        exact (EReal.coe_le_coe_iff.mpr hs).trans h
      have hc := PParabolic.Boundary.Internal.Sufficiency.local_majorant_boundary_complete_source hn p hp (d i).radius (d i).bottom
        (d i).top a (d i).radius_pos (d i).bottom_lt_top ha (d i).compactSet
        (d i).isCompact (by simpa [PParabolic.Capacity.cylinder, PParabolic.spaceTimeCylinder] using (d i).subset)
        w' hw' (by simpa [PParabolic.Capacity.cylinder, PParabolic.spaceTimeCylinder] using hw0') hwa'
      intro z hz
      have hzQ : z ∈ PParabolic.Capacity.cylinder (d i) := hG i hz
      have hpw : PParabolic.capacitaryPotential p (d i) ⟨z,hzQ⟩ ≤ w' z := by
        simpa [PParabolic.capacitaryPotential, PParabolic.Capacity.obstacle, PParabolic.Capacity.cylinder, PParabolic.spaceTimeCylinder, hd i] using
          hc.2.2.2.2 z (by simpa [PParabolic.Capacity.cylinder, PParabolic.spaceTimeCylinder] using hzQ)
      have hinc : (δ i : EReal) ≤ w' z := (hrec i z hz).trans hpw
      have hout := Wiener.Sufficiency.unshift_lower (w z) (δ i) S hinc
      have hs := PParabolic.Boundary.Internal.Sufficiency.prefixSum_succ δ k hi
      simpa [i,S, add_comm, hs] using hout
  intro i hi z hz
  exact hind i.val hi i.isLt z hz
end Wiener.Sufficiency
end
