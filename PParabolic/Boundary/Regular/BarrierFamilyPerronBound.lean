/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.PerronOrder
public import PParabolic.Supersolutions.Properties
public import PParabolic.Supersolutions.Explicit.BarrierEquations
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

private theorem perron_pParabolic_add_const_source {n : ℕ} {p : PParabolic.Exponent}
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

private theorem perron_superparabolic_add_const_source {n : ℕ} {p : PParabolic.Exponent}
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
        perron_pParabolic_add_const_source hpar (-c)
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

private theorem perron_ereal_neg_affine_source (x : EReal) (a b : ℝ) :
    -(x + ((a-b : ℝ) : EReal)) = -x - (a : EReal) + (b : EReal) := by
  cases x <;> simp [EReal.neg_add, EReal.coe_add, EReal.coe_neg,
    sub_eq_add_neg, add_assoc]

private theorem perron_ereal_add_two_real_source (x : EReal) (a b : ℝ) :
    (x + (a : EReal)) + (b : EReal) = x + ((a+b : ℝ) : EReal) := by
  cases x <;> simp [EReal.coe_add, add_assoc]

private theorem perron_ereal_add_const_lt_source {x : EReal}
    (hxbot : x ≠ ⊥) {a c : ℝ} (hax : (a : EReal) < x) :
    ((a+c : ℝ) : EReal) < x + (c : EReal) := by
  by_cases hxtop : x = ⊤
  · rw [hxtop]
    exact EReal.coe_lt_top _
  · have hcoe : ((x.toReal : ℝ) : EReal) = x := EReal.coe_toReal hxtop hxbot
    have hreal : a < x.toReal := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hcoe]
      exact hax
    have hrealadd : a+c < x.toReal+c := by linarith
    have hcast := EReal.coe_lt_coe_iff.mpr hrealadd
    simp only [EReal.coe_add, hcoe] at hcast
    exact hcast

private theorem perron_ereal_add_const_le_source {x : EReal}
    (hxbot : x ≠ ⊥) (hxnonneg : (0 : EReal) ≤ x) (c : ℝ) :
    (c : EReal) ≤ x + (c : EReal) := by
  by_cases hxtop : x = ⊤
  · simp [hxtop]
  · have hcoe : ((x.toReal : ℝ) : EReal) = x := EReal.coe_toReal hxtop hxbot
    have hxreal : 0 ≤ x.toReal := by
      apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_zero, hcoe]
      exact hxnonneg
    have hreal : c ≤ x.toReal+c := by linarith
    have hcast := EReal.coe_le_coe_iff.mpr hreal
    rw [EReal.coe_add] at hcast
    rw [hcoe] at hcast
    exact hcast

private theorem perron_eventually_add_const_lt_source {α : Type*} {l : Filter α}
    {v : α → EReal} {a c : ℝ}
    (hvbot : ∀ᶠ z in l, v z ≠ ⊥)
    (hva : ∀ᶠ z in l, (a : EReal) < v z) :
    ∀ᶠ z in l, ((a+c : ℝ) : EReal) < v z + (c : EReal) := by
  filter_upwards [hvbot, hva] with z hzbot hza
  exact perron_ereal_add_const_lt_source hzbot hza

theorem _root_.PParabolic.Boundary.Internal.PotentialTheory.barrierFamily_perronUseSite_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ) (ξ0 : PParabolic.Space n × ℝ)
    (hξ0 : ξ0 ∈ frontier Θ) (w : ℕ → PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p Θ ξ0 w) (f : ContinuousMap (frontier Θ) ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k j : ℕ, 1 ≤ k ∧
      (fun z => (w j z + (ε : EReal)) + (f ⟨ξ0, hξ0⟩ : EReal)) ∈
        PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ f ∧
      (fun z => -w j z - (ε : EReal) + (f ⟨ξ0, hξ0⟩ : EReal)) ∈
        PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ f ∧
      ∀ z ∈ Θ,
        (fun y => -w j y - (ε : EReal) + (f ⟨ξ0, hξ0⟩ : EReal)) z ≤
          PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f z ∧
        PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f z ≤ PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f z ∧
        PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f z ≤
          (fun y => (w j y + (ε : EReal)) + (f ⟨ξ0, hξ0⟩ : EReal)) z := by
  classical
  obtain ⟨mB, MB, _, _, _, hmB, _, hMB, _, _, _, _, _, _⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.perron_order_proof_step_source hn p hp Θ hΘne hΘ hΘbdd f
  let N : ℝ := max |mB| |MB|
  have hNnonneg : 0 ≤ N := by dsimp [N]; positivity
  have hfabs (ζ : frontier Θ) : |f ζ| ≤ N := by
    apply abs_le.mpr
    constructor
    · have hmAbs : -|mB| ≤ mB := neg_abs_le mB
      have hle : -N ≤ -|mB| := by dsimp [N]; exact neg_le_neg (le_max_left _ _)
      exact hle.trans (hmAbs.trans (hmB ζ))
    · exact (hMB ζ).trans (le_trans (le_abs_self MB) (by dsimp [N]; exact le_max_right _ _))
  let ξ00 : frontier Θ := ⟨ξ0, hξ0⟩
  let f0 : ℝ := f ξ00
  have hf0bound : |f0| ≤ N := by exact hfabs ξ00
  have hsmallset : IsOpen {ζ : frontier Θ | |f ζ - f ξ00| < ε} :=
    isOpen_lt ((f.continuous.sub continuous_const).abs) continuous_const
  obtain ⟨V, hVopen, hVpre⟩ := isOpen_induced_iff.mp hsmallset
  have hξ0V : ξ0 ∈ V := by
    have hmem : ξ00 ∈ {ζ : frontier Θ | |f ζ - f ξ00| < ε} := by
      change |f ξ00 - f ξ00| < ε
      simpa only [sub_self, abs_zero] using hε
    rw [← hVpre] at hmem
    exact hmem
  obtain ⟨ρ, hρ, hρV⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small ξ0 (hVopen.mem_nhds hξ0V)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / ρ) (2 * N + 1))
  have hkrec : 1 / ρ < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hkheight : 2 * N + 1 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith [hNnonneg, hkheight]
  have hρk : 1 / (k : ℝ) < ρ := by
    have hprod : 1 < ρ * (k : ℝ) := by
      have h := (div_lt_iff₀ hρ).mp hkrec
      nlinarith
    apply (div_lt_iff₀ hkpos).2
    nlinarith
  have hkNat : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by linarith [hkheight, hNnonneg])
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
    exact Wiener.PotentialTheory.perron_ereal_add_two_real_source (w j z) ε (f ξ00)
  have hVeq (z : PParabolic.Space n × ℝ) : Vlow z = -(w j z + (cShiftV : EReal)) := by
    dsimp [Vlow, cShiftV]
    exact (Wiener.PotentialTheory.perron_ereal_neg_affine_source (w j z) ε f0).symm
  have hwSuper : PParabolic.IsSuperparabolic p Θ (w j) := (hw.1 j).2.1
  have hwPos : ∀ z ∈ Θ, 0 < w j z := (hw.1 j).1
  have hwBot : ∀ z ∈ Θ, w j z ≠ ⊥ := hwSuper.2.1
  have hWsuper : PParabolic.IsSuperparabolic p Θ W := by
    have hε := Wiener.PotentialTheory.perron_superparabolic_add_const_source (c := ε) hwSuper
    have hshift := Wiener.PotentialTheory.perron_superparabolic_add_const_source (c := f0) hε
    exact hshift
  have hVsuper : PParabolic.IsSuperparabolic p Θ (fun z => w j z + (cShiftV : EReal)) :=
    Wiener.PotentialTheory.perron_superparabolic_add_const_source (c := cShiftV) hwSuper
  have hVsub : PParabolic.IsSubparabolic p Θ Vlow := by
    change PParabolic.IsSuperparabolic p Θ (fun z => -Vlow z)
    have hnegEq : (fun z => -Vlow z) = fun z => w j z + (cShiftV : EReal) := by
      funext z
      rw [hVeq z]
      simp
    rw [hnegEq]
    exact hVsuper
  have hWlowerBound : ∃ c : ℝ, ∀ z ∈ Θ, (c : EReal) ≤ W z := by
    refine ⟨cU, ?_⟩
    intro z hz
    have hnonneg : (0 : EReal) ≤ w j z := (hwPos z hz).le
    have hshift := Wiener.PotentialTheory.perron_ereal_add_const_le_source (hwBot z hz) hnonneg cU
    rw [hWeq z]
    exact hshift
  have hVupperBound : ∃ c : ℝ, ∀ z ∈ Θ, Vlow z ≤ (c : EReal) := by
    refine ⟨cV, ?_⟩
    intro z hz
    have hnonneg : (0 : EReal) ≤ w j z := (hwPos z hz).le
    have hshift := Wiener.PotentialTheory.perron_ereal_add_const_le_source (hwBot z hz) hnonneg cShiftV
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
    by_cases hnear : Real.sqrt (PParabolic.spatialLength (ζ.val.1-ξ0.1)^2+(ζ.val.2-ξ0.2)^2) < 1 / (k : ℝ)
    · have hρball : ζ.val ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall ξ0 ρ := by
        change Real.sqrt (PParabolic.spatialLength (ζ.val.1-ξ0.1)^2+(ζ.val.2-ξ0.2)^2) < ρ
        exact lt_of_lt_of_le hnear (le_of_lt hρk)
      have hVξ : ζ ∈ {η : frontier Θ | |f η - f ξ00| < ε} := by
        rw [← hVpre]
        exact hρV hρball
      change |f ζ - f ξ00| < ε at hVξ
      have hclose := abs_lt.mp hVξ
      have hfnear : f ζ < cU := by dsimp [cU, f0]; linarith
      have hWevent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ), (cU : EReal) ≤ W z := by
        filter_upwards [eventually_mem_nhdsWithin] with z hz
        have hpos := hwPos z hz
        have hnonneg : (0 : EReal) ≤ w j z := hpos.le
        have hshift := Wiener.PotentialTheory.perron_ereal_add_const_le_source (hwBot z hz) hnonneg cU
        rw [hWeq z]
        exact hshift
      apply (Filter.le_liminf_iff).2
      intro b hbf
      have hbc : b < (cU : EReal) :=
        hbf.trans (EReal.coe_lt_coe_iff.mpr hfnear)
      filter_upwards [hWevent] with z hz
      exact hbc.trans_le hz
    · have hfar : 1 / (k : ℝ) ≤
          Real.sqrt (PParabolic.spatialLength (ζ.val.1-ξ0.1)^2+(ζ.val.2-ξ0.2)^2) := le_of_not_gt hnear
      have hbar := hsep ζ.val ζ.property hfar
      apply (Filter.le_liminf_iff).2
      intro b hbf
      obtain ⟨s, hbs, hsf⟩ := EReal.exists_between_coe_real hbf
      have hqk : (s - cU : EReal) < (k : EReal) := by
        apply EReal.coe_lt_coe_iff.mpr
        have hsbound : s ≤ N := by
          have : (s : EReal) < (f ζ : EReal) := hsf
          have hsle : s ≤ f ζ := EReal.coe_le_coe_iff.mp this.le
          exact le_trans hsle (by have := hfabs ζ; exact (abs_le.mp this).2)
        have h0lower : -N ≤ f0 := by
          have := abs_le.mp hf0bound
          exact this.1
        dsimp [cU, f0]
        linarith [hε, hkheight, hsbound, h0lower]
      have hwEvent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ),
          (s - cU : EReal) < w j z := (Filter.le_liminf_iff).1 hbar _ hqk
      have hWEvent' := Wiener.PotentialTheory.perron_eventually_add_const_lt_source
        (l := 𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) (v := w j) (a := s-cU) (c := cU)
        (eventually_mem_nhdsWithin.mono (fun z hz => hwBot z hz)) hwEvent
      have hWevent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ), (s : EReal) < W z := by
        filter_upwards [hWEvent'] with z hz
        have hsadd : ((s-cU)+cU : ℝ) = s := by ring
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
    by_cases hnear : Real.sqrt (PParabolic.spatialLength (ζ.val.1-ξ0.1)^2+(ζ.val.2-ξ0.2)^2) < 1 / (k : ℝ)
    · have hρball : ζ.val ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall ξ0 ρ := by
        change Real.sqrt (PParabolic.spatialLength (ζ.val.1-ξ0.1)^2+(ζ.val.2-ξ0.2)^2) < ρ
        exact lt_of_lt_of_le hnear (le_of_lt hρk)
      have hVξ : ζ ∈ {η : frontier Θ | |f η - f ξ00| < ε} := by
        rw [← hVpre]
        exact hρV hρball
      change |f ζ - f ξ00| < ε at hVξ
      have hclose := abs_lt.mp hVξ
      have hflow : cV < f ζ := by dsimp [cV, f0]; linarith
      have hVevent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ), Vlow z ≤ (cV : EReal) := by
        filter_upwards [eventually_mem_nhdsWithin] with z hz
        have hpos := hwPos z hz
        have hnonneg : (0 : EReal) ≤ w j z := hpos.le
        have hshift := Wiener.PotentialTheory.perron_ereal_add_const_le_source (hwBot z hz) hnonneg cShiftV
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
    · have hfar : 1 / (k : ℝ) ≤
          Real.sqrt (PParabolic.spatialLength (ζ.val.1-ξ0.1)^2+(ζ.val.2-ξ0.2)^2) := le_of_not_gt hnear
      have hbar := hsep ζ.val ζ.property hfar
      apply (Filter.limsup_le_iff).2
      intro b hfb
      obtain ⟨s, hfs, hsb⟩ := EReal.exists_between_coe_real (show (f ζ : EReal) < b from hfb)
      have hqk : (cV - s : EReal) < (k : EReal) := by
        apply EReal.coe_lt_coe_iff.mpr
        have hsbound : -N ≤ s := by
          have hsge : f ζ ≤ s := EReal.coe_le_coe_iff.mp hfs.le
          have hfLower := (abs_le.mp (hfabs ζ)).1
          exact le_trans hfLower hsge
        have h0upper : f0 ≤ N := (abs_le.mp hf0bound).2
        dsimp [cV, f0]
        linarith [hkheight, hsbound, h0upper, hε]
      have hwEvent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ),
          (cV - s : EReal) < w j z := (Filter.le_liminf_iff).1 hbar _ hqk
      have hWEvent' := Wiener.PotentialTheory.perron_eventually_add_const_lt_source
        (l := 𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) (v := w j) (a := cV-s) (c := cShiftV)
        (eventually_mem_nhdsWithin.mono (fun z hz => hwBot z hz)) hwEvent
      have hVevent : ∀ᶠ z in 𝓝[Θ] (ζ : PParabolic.Space n × ℝ), Vlow z < (s : EReal) := by
        filter_upwards [hWEvent'] with z hz
        have hsum : ((cV-s)+cShiftV : ℝ) = -s := by
          dsimp [cV, cShiftV]
          ring
        have hneg := EReal.neg_lt_neg_iff.mpr hz
        calc
          Vlow z = -(w j z + (cShiftV : EReal)) := hVeq z
          _ < -((cV-s+cShiftV : ℝ) : EReal) := hneg
          _ = (s : EReal) := by rw [← EReal.coe_neg, hsum]; norm_num
      filter_upwards [hVevent] with z hz
      exact hz.trans hsb
  have hWclass : W ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ f := by
    change PParabolic.IsSuperparabolic p Θ W ∧
      (∃ c : ℝ, ∀ z ∈ Θ, (c : EReal) ≤ W z) ∧
      ∀ ζ : frontier Θ, Filter.liminf W (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)
    exact ⟨hWsuper, hWlowerBound, hWboundary⟩
  have hVclass : Vlow ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ f := by
    change PParabolic.IsSubparabolic p Θ Vlow ∧
      (∃ c : ℝ, ∀ z ∈ Θ, Vlow z ≤ (c : EReal)) ∧
      ∀ ζ : frontier Θ, Filter.limsup Vlow (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal)
    exact ⟨hVsub, hVupperBound, hVboundary⟩
  have hOrder := PParabolic.Perron.Internal.PotentialTheory.perron_order_source hn p hp Θ hΘne hΘ hΘbdd f
  refine ⟨k, j, hkNat, hWclass, hVclass, ?_⟩
  intro z hz
  exact (hOrder.2.2.2 Vlow hVclass W hWclass z hz)

end Wiener.PotentialTheory
