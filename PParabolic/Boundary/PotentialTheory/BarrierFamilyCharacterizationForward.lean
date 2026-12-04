/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.PerronOrder
public import PParabolic.Boundary.Regular.BarrierFamilyPerronBound
public import PParabolic.Supersolutions.Explicit.BarrierEquations
public import PParabolic.Supersolutions.Properties
public import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section

namespace Wiener.PotentialTheory

open Set Filter MeasureTheory Wiener
open Wiener.Comparison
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

private theorem niu1_ereal_neg_affine (x : EReal) (a b : ℝ) :
    -(x + ((a - b : ℝ) : EReal)) = -x - (a : EReal) + (b : EReal) := by
  cases x <;> simp [EReal.neg_add, EReal.coe_add, EReal.coe_neg,
    sub_eq_add_neg, add_assoc]

private theorem niu1_ereal_add_two_real (x : EReal) (a b : ℝ) :
    (x + (a : EReal)) + (b : EReal) = x + ((a + b : ℝ) : EReal) := by
  cases x <;> simp [EReal.coe_add, add_assoc]

private theorem niu1_ereal_add_const_lt {x : EReal} (hxbot : x ≠ ⊥)
    {a c : ℝ} (hax : (a : EReal) < x) :
    ((a + c : ℝ) : EReal) < x + (c : EReal) := by
  by_cases hxtop : x = ⊤
  · rw [hxtop]
    exact EReal.coe_lt_top _
  · have hcoe : ((x.toReal : ℝ) : EReal) = x := EReal.coe_toReal hxtop hxbot
    have hreal : a < x.toReal := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hcoe]
      exact hax
    have hrealadd : a + c < x.toReal + c := by linarith
    have hcast := EReal.coe_lt_coe_iff.mpr hrealadd
    simp only [EReal.coe_add, hcoe] at hcast
    exact hcast

private theorem niu1_ereal_add_const_le {x : EReal} (hxbot : x ≠ ⊥)
    (hxnonneg : (0 : EReal) ≤ x) (c : ℝ) :
    (c : EReal) ≤ x + (c : EReal) := by
  by_cases hxtop : x = ⊤
  · simp [hxtop]
  · have hcoe : ((x.toReal : ℝ) : EReal) = x := EReal.coe_toReal hxtop hxbot
    have hxreal : 0 ≤ x.toReal := by
      apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_zero, hcoe]
      exact hxnonneg
    have hreal : c ≤ x.toReal + c := by linarith
    have hcast := EReal.coe_le_coe_iff.mpr hreal
    rw [EReal.coe_add] at hcast
    rw [hcoe] at hcast
    exact hcast

private theorem niu1_eventually_add_const_lt {α : Type*} {l : Filter α}
    {v : α → EReal} {a c : ℝ}
    (hvbot : ∀ᶠ z in l, v z ≠ ⊥)
    (hva : ∀ᶠ z in l, (a : EReal) < v z) :
    ∀ᶠ z in l, ((a + c : ℝ) : EReal) < v z + (c : EReal) := by
  filter_upwards [hvbot, hva] with z hzbot hza
  exact niu1_ereal_add_const_lt hzbot hza

private theorem niu1_barrier_estimates {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ) (ξ0 : PParabolic.Space n × ℝ)
    (hξ0 : ξ0 ∈ frontier Θ) (w : ℕ → PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p Θ ξ0 w)
    (f : ContinuousMap (frontier Θ) ℝ) (ε : ℝ) (hε : 0 < ε) :
    letI : CompactSpace (frontier Θ) := isCompact_iff_compactSpace.mp
      (by rw [hΘ.frontier_eq]; exact hΘbdd.isCompact_closure.diff hΘ)
    ∃ δ : ℝ, 0 < δ ∧
      (∀ ξ : frontier Θ,
        Real.sqrt (PParabolic.spatialLength (ξ.val.1 - ξ0.1) ^ 2 + (ξ.val.2 - ξ0.2) ^ 2) < δ →
          |f ξ - f ⟨ξ0, hξ0⟩| < ε) ∧
      ∃ k j : ℕ, 1 ≤ k ∧ 1 / (k : ℝ) < δ ∧
        2 * ‖f‖ + 1 < (k : ℝ) ∧
        (∀ ξ ∈ frontier Θ,
          1 / (k : ℝ) ≤
              Real.sqrt (PParabolic.spatialLength (ξ.1 - ξ0.1) ^ 2 + (ξ.2 - ξ0.2) ^ 2) →
            (k : EReal) ≤ Filter.liminf (w j) (𝓝[Θ] ξ)) ∧
        (fun z => (w j z + (ε : EReal)) +
          (f ⟨ξ0, hξ0⟩ : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ f ∧
        (fun z => -w j z - (ε : EReal) +
          (f ⟨ξ0, hξ0⟩ : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ f ∧
        (∀ ξ : frontier Θ,
          Filter.liminf (fun z => (w j z + (ε : EReal)) +
            (f ⟨ξ0, hξ0⟩ : EReal)) (𝓝[Θ] ξ) ≥ (f ξ : EReal)) ∧
        Filter.limsup (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f)
          (𝓝[Θ] (ξ0 : PParabolic.Space n × ℝ)) ≤
            ((f ⟨ξ0, hξ0⟩ + ε : ℝ) : EReal) ∧
        Filter.liminf (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f)
          (𝓝[Θ] (ξ0 : PParabolic.Space n × ℝ)) ≥
            ((f ⟨ξ0, hξ0⟩ - ε : ℝ) : EReal) ∧
        (∀ z ∈ Θ, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f z ≤
          PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f z) := by
  classical
  let ξ00 : frontier Θ := ⟨ξ0, hξ0⟩
  let f0 : ℝ := f ξ00
  have hfrontCompact : IsCompact (frontier Θ) := by
    rw [hΘ.frontier_eq]
    exact hΘbdd.isCompact_closure.diff hΘ
  let : CompactSpace (frontier Θ) :=
    isCompact_iff_compactSpace.mp hfrontCompact
  have hcloseSet : IsOpen {ζ : frontier Θ | |f ζ - f ξ00| < ε} :=
    isOpen_lt ((f.continuous.sub continuous_const).abs) continuous_const
  obtain ⟨V, hVopen, hVpre⟩ := isOpen_induced_iff.mp hcloseSet
  have hξ0V : ξ0 ∈ V := by
    have hmem : ξ00 ∈ {ζ : frontier Θ | |f ζ - f ξ00| < ε} := by
      change |f ξ00 - f ξ00| < ε
      simpa only [sub_self, abs_zero] using hε
    rw [← hVpre] at hmem
    exact hmem
  obtain ⟨δ, hδ, hδV⟩ :=
    PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small ξ0 (hVopen.mem_nhds hξ0V)
  have hfabs (ζ : frontier Θ) : |f ζ| ≤ ‖f‖ := by
    have hnorm := ContinuousMap.norm_coe_le_norm f ζ
    simpa only [Real.norm_eq_abs] using hnorm
  have hNnonneg : 0 ≤ ‖f‖ := norm_nonneg _
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / δ) (2 * ‖f‖ + 1))
  have hkrec : 1 / δ < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hkheight : 2 * ‖f‖ + 1 < (k : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hk
  have hδk : 1 / (k : ℝ) < δ := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith [hNnonneg, hkheight]
    have hprod : 1 < δ * (k : ℝ) := by
      have h := (div_lt_iff₀ hδ).mp hkrec
      nlinarith
    apply (div_lt_iff₀ hkpos).2
    nlinarith
  have hkNat : 1 ≤ k := by
    exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by linarith [hNnonneg, hkheight])
  obtain ⟨j, hsep⟩ := PParabolic.Supersolutions.Internal.Comparison.barrierFamily_boundary_separation hw k hkNat
  let cU : ℝ := ε + f0
  let cV : ℝ := f0 - ε
  let cShiftV : ℝ := ε - f0
  let W : PParabolic.Space n × ℝ → EReal := fun z =>
    (w j z + (ε : EReal)) + (f0 : EReal)
  let Vlow : PParabolic.Space n × ℝ → EReal := fun z =>
    -w j z - (ε : EReal) + (f0 : EReal)
  have hWeq (z : PParabolic.Space n × ℝ) : W z = w j z + (cU : EReal) := by
    dsimp [W, cU, f0]
    exact niu1_ereal_add_two_real (w j z) ε (f ξ00)
  have hVeq (z : PParabolic.Space n × ℝ) :
      Vlow z = -(w j z + (cShiftV : EReal)) := by
    dsimp [Vlow, cShiftV]
    exact (niu1_ereal_neg_affine (w j z) ε f0).symm
  have hwSuper : PParabolic.IsSuperparabolic p Θ (w j) := (hw.1 j).2.1
  have hwPos : ∀ z ∈ Θ, 0 < w j z := (hw.1 j).1
  have hwBot : ∀ z ∈ Θ, w j z ≠ ⊥ := hwSuper.2.1
  have hWsuper : PParabolic.IsSuperparabolic p Θ W := by
    have hε := niu1_superparabolic_add_const (c := ε) hwSuper
    have hshift := niu1_superparabolic_add_const (c := f0) hε
    exact hshift
  have hVsuper : PParabolic.IsSuperparabolic p Θ
      (fun z => w j z + (cShiftV : EReal)) :=
    niu1_superparabolic_add_const (c := cShiftV) hwSuper
  have hVsub : PParabolic.IsSubparabolic p Θ Vlow := by
    change PParabolic.IsSuperparabolic p Θ (fun z => -Vlow z)
    have hnegEq : (fun z => -Vlow z) =
        (fun z => w j z + (cShiftV : EReal)) := by
      funext z
      rw [hVeq z]
      simp
    rw [hnegEq]
    exact hVsuper
  have hWlower : ∃ c : ℝ, ∀ z ∈ Θ, (c : EReal) ≤ W z := by
    refine ⟨cU, ?_⟩
    intro z hz
    have hnonneg : (0 : EReal) ≤ w j z := (hwPos z hz).le
    rw [hWeq z]
    exact niu1_ereal_add_const_le (hwBot z hz) hnonneg cU
  have hVupper : ∃ c : ℝ, ∀ z ∈ Θ, Vlow z ≤ (c : EReal) := by
    refine ⟨cV, ?_⟩
    intro z hz
    have hnonneg : (0 : EReal) ≤ w j z := (hwPos z hz).le
    have hshift := niu1_ereal_add_const_le (hwBot z hz) hnonneg cShiftV
    have hneg := EReal.neg_le_neg_iff.mpr hshift
    have hconst : (-(cShiftV : EReal)) = (cV : EReal) := by
      apply congrArg (fun x : ℝ => (x : EReal))
      dsimp [cV, cShiftV]
      ring
    calc
      Vlow z = -(w j z + (cShiftV : EReal)) := hVeq z
      _ ≤ -(cShiftV : EReal) := hneg
      _ = (cV : EReal) := hconst
  have hWboundary : ∀ ζ : frontier Θ,
      Filter.liminf W (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal) := by
    intro ζ
    by_cases hnear : Real.sqrt
        (PParabolic.spatialLength (ζ.val.1 - ξ0.1) ^ 2 + (ζ.val.2 - ξ0.2) ^ 2) <
          1 / (k : ℝ)
    · have hball : ζ.val ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall ξ0 δ := by
        change Real.sqrt (PParabolic.spatialLength (ζ.val.1 - ξ0.1) ^ 2 +
          (ζ.val.2 - ξ0.2) ^ 2) < δ
        exact lt_of_lt_of_le hnear hδk.le
      have hclose : |f ζ - f ξ00| < ε := by
        have hVζ := hδV hball
        have hmem : ζ ∈ {η : frontier Θ | |f η - f ξ00| < ε} := by
          rw [← hVpre]
          exact hVζ
        exact hmem
      have hfc : f ζ < cU := by
        dsimp [cU, f0]
        have := abs_lt.mp hclose
        linarith
      have hWevent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ),
          (cU : EReal) ≤ W z := by
        filter_upwards [eventually_mem_nhdsWithin] with z hz
        have hnonneg : (0 : EReal) ≤ w j z := (hwPos z hz).le
        rw [hWeq z]
        exact niu1_ereal_add_const_le (hwBot z hz) hnonneg cU
      apply (Filter.le_liminf_iff).2
      intro b hbf
      have hbc : b < (cU : EReal) :=
        hbf.trans (EReal.coe_lt_coe_iff.mpr hfc)
      filter_upwards [hWevent] with z hz
      exact hbc.trans_le hz
    · have hfar : 1 / (k : ℝ) ≤ Real.sqrt
        (PParabolic.spatialLength (ζ.val.1 - ξ0.1) ^ 2 + (ζ.val.2 - ξ0.2) ^ 2) :=
        le_of_not_gt hnear
      have hbar := hsep ζ.val ζ.property hfar
      apply (Filter.le_liminf_iff).2
      intro b hbf
      obtain ⟨s, hbs, hsf⟩ := EReal.exists_between_coe_real hbf
      have hsbound : s ≤ ‖f‖ := by
        have hsle : s ≤ f ζ := EReal.coe_le_coe_iff.mp hsf.le
        exact hsle.trans (le_trans (le_abs_self (f ζ)) (hfabs ζ))
      have hf0lower : -‖f‖ ≤ f0 := by
        have := hfabs ξ00
        exact (abs_le.mp this).1
      have hqk : (s - cU : EReal) < (k : EReal) := by
        apply EReal.coe_lt_coe_iff.mpr
        dsimp [cU, f0]
        linarith [hε, hkheight, hsbound, hf0lower]
      have hwEvent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ),
          (s - cU : EReal) < w j z :=
        (Filter.le_liminf_iff).1 hbar _ hqk
      have hshiftEvent := niu1_eventually_add_const_lt
        (l := 𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) (v := w j) (a := s - cU)
        (c := cU)
        (eventually_mem_nhdsWithin.mono (fun z hz => hwBot z hz)) hwEvent
      have hWevent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ), (s : EReal) < W z := by
        filter_upwards [hshiftEvent] with z hz
        have hsadd : ((s - cU) + cU : ℝ) = s := by ring
        have hz' : ((s : ℝ) : EReal) < w j z + (cU : EReal) := by
          rw [← hsadd]
          exact hz
        rw [hWeq z]
        exact hz'
      filter_upwards [hWevent] with z hz
      exact hbs.trans hz
  have hVboundary : ∀ ζ : frontier Θ,
      Filter.limsup Vlow (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal) := by
    intro ζ
    by_cases hnear : Real.sqrt
        (PParabolic.spatialLength (ζ.val.1 - ξ0.1) ^ 2 + (ζ.val.2 - ξ0.2) ^ 2) <
          1 / (k : ℝ)
    · have hball : ζ.val ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall ξ0 δ := by
        change Real.sqrt (PParabolic.spatialLength (ζ.val.1 - ξ0.1) ^ 2 +
          (ζ.val.2 - ξ0.2) ^ 2) < δ
        exact lt_of_lt_of_le hnear hδk.le
      have hclose : |f ζ - f ξ00| < ε := by
        have hVζ := hδV hball
        have hmem : ζ ∈ {η : frontier Θ | |f η - f ξ00| < ε} := by
          rw [← hVpre]
          exact hVζ
        exact hmem
      have hflow : cV < f ζ := by
        dsimp [cV, f0]
        have := abs_lt.mp hclose
        linarith
      have hVevent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ),
          Vlow z ≤ (cV : EReal) := by
        filter_upwards [eventually_mem_nhdsWithin] with z hz
        have hnonneg : (0 : EReal) ≤ w j z := (hwPos z hz).le
        have hshift := niu1_ereal_add_const_le (hwBot z hz) hnonneg cShiftV
        have hneg := EReal.neg_le_neg_iff.mpr hshift
        have hconst : (-(cShiftV : EReal)) = (cV : EReal) := by
          apply congrArg (fun x : ℝ => (x : EReal))
          dsimp [cV, cShiftV]
          ring
        calc
          Vlow z = -(w j z + (cShiftV : EReal)) := hVeq z
          _ ≤ -(cShiftV : EReal) := hneg
          _ = (cV : EReal) := hconst
      apply (Filter.limsup_le_iff).2
      intro b hfb
      have hcb : (cV : EReal) < b :=
        (EReal.coe_lt_coe_iff.mpr hflow).trans hfb
      filter_upwards [hVevent] with z hz
      exact hz.trans_lt hcb
    · have hfar : 1 / (k : ℝ) ≤ Real.sqrt
        (PParabolic.spatialLength (ζ.val.1 - ξ0.1) ^ 2 + (ζ.val.2 - ξ0.2) ^ 2) :=
        le_of_not_gt hnear
      have hbar := hsep ζ.val ζ.property hfar
      apply (Filter.limsup_le_iff).2
      intro b hfb
      obtain ⟨s, hfs, hsb⟩ :=
        EReal.exists_between_coe_real (show (f ζ : EReal) < b from hfb)
      have hsbound : -‖f‖ ≤ s := by
        have hfs' : f ζ ≤ s := EReal.coe_le_coe_iff.mp hfs.le
        have hfLower := (abs_le.mp (hfabs ζ)).1
        exact hfLower.trans hfs'
      have hf0upper : f0 ≤ ‖f‖ := (abs_le.mp (hfabs ξ00)).2
      have hqk : (cV - s : EReal) < (k : EReal) := by
        apply EReal.coe_lt_coe_iff.mpr
        dsimp [cV, f0]
        linarith [hkheight, hsbound, hf0upper, hε]
      have hwEvent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ),
          (cV - s : EReal) < w j z :=
        (Filter.le_liminf_iff).1 hbar _ hqk
      have hshiftEvent := niu1_eventually_add_const_lt
        (l := 𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) (v := w j) (a := cV - s)
        (c := cShiftV)
        (eventually_mem_nhdsWithin.mono (fun z hz => hwBot z hz)) hwEvent
      have hVevent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ), Vlow z < (s : EReal) := by
        filter_upwards [hshiftEvent] with z hz
        have hsum : ((cV - s) + cShiftV : ℝ) = -s := by
          dsimp [cV, cShiftV]
          ring
        have hneg := EReal.neg_lt_neg_iff.mpr hz
        calc
          Vlow z = -(w j z + (cShiftV : EReal)) := hVeq z
          _ < -((cV - s + cShiftV : ℝ) : EReal) := hneg
          _ = (s : EReal) := by rw [← EReal.coe_neg, hsum]; norm_num
      filter_upwards [hVevent] with z hz
      exact hz.trans hsb
  have hWclass : W ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ f := by
    change PParabolic.IsSuperparabolic p Θ W ∧
      (∃ c : ℝ, ∀ z ∈ Θ, (c : EReal) ≤ W z) ∧
      ∀ ζ : frontier Θ, Filter.liminf W (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)
    exact ⟨hWsuper, hWlower, hWboundary⟩
  have hVclass : Vlow ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ f := by
    change PParabolic.IsSubparabolic p Θ Vlow ∧
      (∃ c : ℝ, ∀ z ∈ Θ, Vlow z ≤ (c : EReal)) ∧
      ∀ ζ : frontier Θ, Filter.limsup Vlow (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal)
    exact ⟨hVsub, hVupper, hVboundary⟩
  have horder : ∀ z ∈ Θ,
      PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f z := by
    obtain ⟨_, _, _, _, _, hsiteOrder⟩ :=
      PParabolic.Boundary.Internal.PotentialTheory.barrierFamily_perronUseSite_source hn p hp Θ hΘne hΘ hΘbdd ξ0 hξ0 w hw f ε hε
    intro z hz
    exact (hsiteOrder z hz).2.1
  have hWenv : ∀ z ∈ Θ, PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f z ≤ W z := by
    intro z hz
    change (⨅ V : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ f, V.1 z) ≤ W z
    exact iInf_le (fun V : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ f => V.1 z)
      ⟨W, hWclass⟩
  have hVenv : ∀ z ∈ Θ, Vlow z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f z := by
    intro z hz
    change Vlow z ≤ (⨆ V : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ f, V.1 z)
    exact le_iSup_of_le ⟨Vlow, hVclass⟩ le_rfl
  have hWlimit : Tendsto W (𝓝[Θ] ξ0) (𝓝 (cU : EReal)) := by
    have hadd := EReal.continuousAt_add
      (p := ((0 : EReal), (cU : EReal)))
      (Or.inl (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_top _))
    have hpair : Tendsto (fun z => (w j z, (cU : EReal)))
        (𝓝[Θ] ξ0) (𝓝 ((0 : EReal), (cU : EReal))) := by
      simpa only [nhds_prod_eq] using
        (hw.1 j).2.2.prodMk tendsto_const_nhds
    have hsum : Tendsto (fun z => w j z + (cU : EReal))
        (𝓝[Θ] ξ0) (𝓝 (cU : EReal)) := by
      have := hadd.tendsto.comp hpair
      change Tendsto (fun z => w j z + (cU : EReal))
        (𝓝[Θ] ξ0) (𝓝 ((0 : EReal) + (cU : EReal))) at this
      simpa only [zero_add] using this
    exact hsum.congr'
      (Filter.Eventually.of_forall (fun z => (hWeq z).symm))
  have hVlimit : Tendsto Vlow (𝓝[Θ] ξ0) (𝓝 (cV : EReal)) := by
    have hneg : ContinuousAt (fun x : EReal => -x) (cShiftV : EReal) := by
      exact continuousAt_neg
    have hshift : -(cShiftV : EReal) = (cV : EReal) := by
      apply congrArg (fun x : ℝ => (x : EReal))
      dsimp [cShiftV, cV]
      ring
    have hsum : Tendsto (fun z => w j z + (cShiftV : EReal))
        (𝓝[Θ] ξ0) (𝓝 (cShiftV : EReal)) := by
      have hconst : Tendsto (fun _ : PParabolic.Space n × ℝ => (cShiftV : EReal))
          (𝓝[Θ] ξ0) (𝓝 (cShiftV : EReal)) := tendsto_const_nhds
      have hpairRaw := (hw.1 j).2.2.prodMk hconst
      have hpair : Tendsto (fun z => (w j z, (cShiftV : EReal)))
          (𝓝[Θ] ξ0) (𝓝 ((0 : EReal), (cShiftV : EReal))) := by
        simpa only [nhds_prod_eq] using hpairRaw
      have hadd := EReal.continuousAt_add
        (p := ((0 : EReal), (cShiftV : EReal)))
        (Or.inl (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_top _))
      have := hadd.tendsto.comp hpair
      change Tendsto (fun z => w j z + (cShiftV : EReal))
        (𝓝[Θ] ξ0) (𝓝 ((0 : EReal) + (cShiftV : EReal))) at this
      simpa only [zero_add] using this
    have hnegLim : Tendsto (fun z => -(w j z + (cShiftV : EReal)))
        (𝓝[Θ] ξ0) (𝓝 (cV : EReal)) := by
      have hlim' := hneg.tendsto.comp hsum
      change Tendsto (fun z => -(w j z + (cShiftV : EReal)))
        (𝓝[Θ] ξ0) (𝓝 (-(cShiftV : EReal))) at hlim'
      rw [hshift] at hlim'
      exact hlim'
    exact hnegLim.congr'
      (Filter.Eventually.of_forall (fun z => (hVeq z).symm))
  have hupperLim : Filter.limsup (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f)
      (𝓝[Θ] ξ0) ≤ (cU : EReal) := by
    apply (Filter.limsup_le_iff).2
    intro a ha
    have hev : ∀ᶠ z in 𝓝[Θ] ξ0, W z < a :=
      hWlimit.eventually (Iio_mem_nhds ha)
    filter_upwards [hev, eventually_mem_nhdsWithin] with z hWz hz
    exact (hWenv z hz).trans_lt hWz
  have hlowerLim : (cV : EReal) ≤
      Filter.liminf (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f) (𝓝[Θ] ξ0) := by
    apply (Filter.le_liminf_iff).2
    intro a ha
    have hev : ∀ᶠ z in 𝓝[Θ] ξ0, (a : EReal) < Vlow z :=
      hVlimit.eventually (Ioi_mem_nhds ha)
    filter_upwards [hev, eventually_mem_nhdsWithin] with z hVz hz
    exact hVz.trans_le (hVenv z hz)
  refine ⟨δ, hδ, ?_, k, j, hkNat, hδk, hkheight, hsep, hWclass,
    hVclass, hWboundary, ?_, ?_, horder⟩
  · intro ξ hdist
    have hball : ξ.val ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall ξ0 δ := by
      change Real.sqrt (PParabolic.spatialLength (ξ.val.1 - ξ0.1) ^ 2 +
        (ξ.val.2 - ξ0.2) ^ 2) < δ at hdist
      exact hdist
    have hVξ := hδV hball
    have hmem : ξ ∈ {η : frontier Θ | |f η - f ξ00| < ε} := by
      rw [← hVpre]
      exact hVξ
    exact hmem
  · have hconstU : (cU : EReal) =
        ((f ⟨ξ0, hξ0⟩ + ε : ℝ) : EReal) := by
      apply congrArg (fun x : ℝ => (x : EReal))
      dsimp [cU, f0]
      ring
    rw [hconstU] at hupperLim
    exact hupperLim
  · simpa [cV, f0] using hlowerLim

/-- The full forward barrier-family proof step: it produces the source
uniform-continuity scale and separated barrier, both Perron competitors,
their boundary and envelope estimates, and Perron regularity. -/
theorem _root_.PParabolic.Boundary.Internal.PotentialTheory.barrier_family_characterization_forward_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ) (ξ0 : PParabolic.Space n × ℝ)
    (hξ0 : ξ0 ∈ frontier Θ) (w : ℕ → PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p Θ ξ0 w)
    (f : ContinuousMap (frontier Θ) ℝ) (ε : ℝ) (hε : 0 < ε) :
    letI : CompactSpace (frontier Θ) := isCompact_iff_compactSpace.mp
      (by rw [hΘ.frontier_eq]; exact hΘbdd.isCompact_closure.diff hΘ)
    (∃ δ : ℝ, 0 < δ ∧
      (∀ ξ : frontier Θ,
        Real.sqrt (PParabolic.spatialLength (ξ.val.1 - ξ0.1) ^ 2 + (ξ.val.2 - ξ0.2) ^ 2) < δ →
          |f ξ - f ⟨ξ0, hξ0⟩| < ε) ∧
      ∃ k j : ℕ, 1 ≤ k ∧ 1 / (k : ℝ) < δ ∧
        2 * ‖f‖ + 1 < (k : ℝ) ∧
        (∀ ξ ∈ frontier Θ,
          1 / (k : ℝ) ≤
              Real.sqrt (PParabolic.spatialLength (ξ.1 - ξ0.1) ^ 2 + (ξ.2 - ξ0.2) ^ 2) →
            (k : EReal) ≤ Filter.liminf (w j) (𝓝[Θ] ξ)) ∧
        (fun z => (w j z + (ε : EReal)) +
          (f ⟨ξ0, hξ0⟩ : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ f ∧
        (fun z => -w j z - (ε : EReal) +
          (f ⟨ξ0, hξ0⟩ : EReal)) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ f ∧
        (∀ ξ : frontier Θ,
          Filter.liminf (fun z => (w j z + (ε : EReal)) +
            (f ⟨ξ0, hξ0⟩ : EReal)) (𝓝[Θ] ξ) ≥ (f ξ : EReal)) ∧
        Filter.limsup (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f)
          (𝓝[Θ] (ξ0 : PParabolic.Space n × ℝ)) ≤
            ((f ⟨ξ0, hξ0⟩ + ε : ℝ) : EReal) ∧
        Filter.liminf (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f)
          (𝓝[Θ] (ξ0 : PParabolic.Space n × ℝ)) ≥
            ((f ⟨ξ0, hξ0⟩ - ε : ℝ) : EReal) ∧
        (∀ z ∈ Θ, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f z ≤
          PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f z)) ∧
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨ξ0, hξ0⟩ := by
  classical
  have hstep := Wiener.PotentialTheory.niu1_barrier_estimates hn p hp Θ hΘne hΘ hΘbdd ξ0 hξ0 w hw f ε hε
  have hregular : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨ξ0, hξ0⟩ := by
    intro g
    apply (tendsto_order).2
    constructor
    · intro a ha
      obtain ⟨c, hac, hcf⟩ := EReal.exists_between_coe_real ha
      have hcfR : c < g ⟨ξ0, hξ0⟩ := EReal.coe_lt_coe_iff.mp hcf
      let η : ℝ := g ⟨ξ0, hξ0⟩ - c
      have hη : 0 < η := by dsimp [η]; linarith
      obtain ⟨_δ, _hδ, _hclose, _k, _j, _hk, _hrec, _hh, _hsep,
        _hW, _hV, _hboundary, _hupper, hlower, hord⟩ :=
          Wiener.PotentialTheory.niu1_barrier_estimates hn p hp Θ hΘne hΘ hΘbdd ξ0 hξ0 w hw g η hη
      have hlowerC : (c : EReal) ≤
          Filter.liminf (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g) (𝓝[Θ] (ξ0 : PParabolic.Space n × ℝ)) := by
        simpa [η] using hlower
      have hev : ∀ᶠ z in 𝓝[Θ] (ξ0 : PParabolic.Space n × ℝ),
          (a : EReal) < PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g z :=
        (Filter.le_liminf_iff).1 hlowerC _ hac
      have horderEvent : ∀ᶠ z in 𝓝[Θ] (ξ0 : PParabolic.Space n × ℝ),
          PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ g z :=
        Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => hord z hz)
      exact (hev.and horderEvent).mono fun z hz => lt_of_lt_of_le hz.1 hz.2
    · intro a ha
      obtain ⟨c, hfc, hca⟩ := EReal.exists_between_coe_real ha
      have hfcR : g ⟨ξ0, hξ0⟩ < c := EReal.coe_lt_coe_iff.mp hfc
      let η : ℝ := c - g ⟨ξ0, hξ0⟩
      have hη : 0 < η := by dsimp [η]; linarith
      obtain ⟨_δ, _hδ, _hclose, _k, _j, _hk, _hrec, _hh, _hsep,
        _hW, _hV, _hboundary, hupper, _hlower, _hord⟩ :=
          Wiener.PotentialTheory.niu1_barrier_estimates hn p hp Θ hΘne hΘ hΘbdd ξ0 hξ0 w hw g η hη
      have hupperC : Filter.limsup (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ g)
          (𝓝[Θ] (ξ0 : PParabolic.Space n × ℝ)) ≤ (c : EReal) := by
        simpa [η] using hupper
      exact (Filter.limsup_le_iff).1 hupperC _ hca
  exact ⟨hstep, hregular⟩

end Wiener.PotentialTheory
end
