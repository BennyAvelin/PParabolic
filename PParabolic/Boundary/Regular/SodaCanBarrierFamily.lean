module

public import PParabolic.Boundary.Regular.BarrierCharacterization
public import PParabolic.Boundary.Regular.BarrierFamilyPerronBound
public import PParabolic.Boundary.PotentialTheory.BarrierFamilyCharacterizationForward
public import PParabolic.Dirichlet.Comparison.PastingTheorem
public import PParabolic.Supersolutions.Properties
public import PParabolic.Perron.Perron.SodaCanInterfaces
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolicLsc
import PParabolic.Analysis.EssentialLowerLimit
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Manuscript.SodaCan.Comparison

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace PParabolic.Boundary.Regular.SodaCan

/-- In dimension at least two, for every exponent the lower and upper Perron competitors for a
continuous datum on the frontier of a nonempty bounded open set are ordered throughout the set. -/
private theorem perronClass_order_all {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : ContinuousMap (frontier U) ℝ)
    (V W : PParabolic.Space n × ℝ → EReal)
    (hV : V ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f)
    (hW : W ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f) :
    ∀ z ∈ U, V z ≤ W z := by
  obtain ⟨hVsub, ⟨cV, hVbound⟩, hVboundary⟩ := hV
  obtain ⟨hWsuper, ⟨cW, hWbound⟩, hWboundary⟩ := hW
  have hclosure : IsCompact (closure U) := hUbdd.isCompact_closure
  obtain ⟨z₀, hz₀, hzmax⟩ := hclosure.exists_isMaxOn
    (hUne.mono subset_closure) continuous_snd.continuousOn
  let T : ℝ := z₀.2 + 1
  have hboundary (ξ : PParabolic.Space n × ℝ) (hξ : ξ ∈ frontier U)
      (_hξ : ξ.2 < T) :
      Filter.limsup V (𝓝[U] ξ) ≠ ⊤ ∧
        Filter.limsup V (𝓝[U] ξ) ≤ Filter.liminf W (𝓝[U] ξ) ∧
        Filter.liminf W (𝓝[U] ξ) ≠ ⊥ := by
    have hVboundEvent : ∀ᶠ y in 𝓝[U] (ξ : PParabolic.Space n × ℝ),
        V y ≤ (cV : EReal) :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun y hy => hVbound y hy)
    have hWboundEvent : ∀ᶠ y in 𝓝[U] (ξ : PParabolic.Space n × ℝ),
        (cW : EReal) ≤ W y :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun y hy => hWbound y hy)
    have hVlim := Filter.limsup_le_of_le (h := hVboundEvent)
    have hWlim := Filter.le_liminf_of_le (h := hWboundEvent)
    have hVtop : Filter.limsup V (𝓝[U] (ξ : PParabolic.Space n × ℝ)) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top cV) hVlim
    have hWbot : ⊥ < Filter.liminf W (𝓝[U] (ξ : PParabolic.Space n × ℝ)) :=
      (EReal.bot_lt_coe cW).trans_le hWlim
    exact ⟨hVtop, (hVboundary ⟨ξ, hξ⟩).trans (hWboundary ⟨ξ, hξ⟩), ne_of_gt hWbot⟩
  have hcmp := PParabolic.Manuscript.SodaCan.comparison_before
    (show 1 ≤ n by omega) p U hU hUne hUbdd T W V hWsuper hVsub hboundary
  intro z hz
  apply hcmp z hz
  have hzmax' := hzmax (subset_closure hz)
  dsimp [Prod.snd] at hzmax'
  dsimp [T]
  linarith

/-- The source lower envelope lies below the source upper envelope for every
exponent, by ordering each pair of competitors with `comparison_before`. -/
private theorem perronEnvelopes_order_all {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : ContinuousMap (frontier U) ℝ) :
    ∀ z ∈ U,
      PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z ≤
        PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z := by
  intro z hz
  change (⨆ V : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f,
      V.1 z) ≤
    (⨅ W : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U f,
      W.1 z)
  apply iSup_le
  intro V
  apply le_iInf
  intro W
  exact perronClass_order_all hn p U hUne hU hUbdd f V.1 W.1 V.2 W.2 z hz

/-- The source weak barrier family implies Perron regularity in the guarded
range. The call uses the full-frontier family definition and the actual
continuous-data Perron estimates from the cited BBGP15 application. -/
theorem barrierFamily_implies_regular_strict {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (PParabolic.Perron.SodaCan.criticalExponent n < p.val ∧ p.val < 2) ∨
      2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (ξ : PParabolic.Space n × ℝ)
    (hξ : ξ ∈ frontier U) (w : ℕ → PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p U ξ w) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨ξ, hξ⟩ := by
  have h := PParabolic.Boundary.Internal.PotentialTheory.barrier_family_characterization_forward_source
    hn p (by
      rcases hp with ⟨hp, hlt⟩ | hp
      · left
        constructor
        · simpa [PParabolic.Perron.SodaCan.criticalExponent] using hp
        · exact hlt
      · exact Or.inr hp)
    U hne hopen hbdd ξ hξ w hw (0 : ContinuousMap (frontier U) ℝ) 1 (by norm_num)
  exact h.2

/-- Exposes the actual cutoff, separated-trace and both Perron competitor
applications used by BBGP15 Theorem 3.3 in its guarded range. -/
def barrierFamily_useSite_strict {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (PParabolic.Perron.SodaCan.criticalExponent n < p.val ∧ p.val < 2) ∨
      2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (ξ : PParabolic.Space n × ℝ)
    (hξ : ξ ∈ frontier U) (w : ℕ → PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p U ξ w)
    (f : ContinuousMap (frontier U) ℝ) (ε : ℝ) (hε : 0 < ε) :=
  PParabolic.Boundary.Internal.PotentialTheory.barrier_family_characterization_forward_source
    hn p (by
      rcases hp with ⟨hp, hlt⟩ | hp
      · left
        constructor
        · simpa [PParabolic.Perron.SodaCan.criticalExponent] using hp
        · exact hlt
      · exact Or.inr hp)
    U hne hopen hbdd ξ hξ w hw f ε hε

/-! Local all-exponent Perron competitors for the source barrier family. -/

private theorem sc2_perron_pParabolic_add_const {n : ℕ} {p : PParabolic.Exponent}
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

private theorem sc2_perron_superparabolic_add_const {n : ℕ} {p : PParabolic.Exponent}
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
        sc2_perron_pParabolic_add_const hpar (-c)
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

private theorem sc2_perron_ereal_neg_affine (x : EReal) (a b : ℝ) :
    -(x + ((a-b : ℝ) : EReal)) = -x - (a : EReal) + (b : EReal) := by
  cases x <;> simp [EReal.neg_add, EReal.coe_add, EReal.coe_neg,
    sub_eq_add_neg, add_assoc]

private theorem sc2_perron_ereal_add_two_real (x : EReal) (a b : ℝ) :
    (x + (a : EReal)) + (b : EReal) = x + ((a+b : ℝ) : EReal) := by
  cases x <;> simp [EReal.coe_add, add_assoc]

private theorem sc2_perron_ereal_add_const_lt {x : EReal}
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

private theorem sc2_perron_ereal_add_const_le {x : EReal}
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

private theorem sc2_perron_eventually_add_const_lt {α : Type*} {l : Filter α}
    {v : α → EReal} {a c : ℝ}
    (hvbot : ∀ᶠ z in l, v z ≠ ⊥)
    (hva : ∀ᶠ z in l, (a : EReal) < v z) :
    ∀ᶠ z in l, ((a+c : ℝ) : EReal) < v z + (c : EReal) := by
  filter_upwards [hvbot, hva] with z hzbot hza
  exact sc2_perron_ereal_add_const_lt hzbot hza

theorem barrierFamily_perronUseSite_all {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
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
  have hfrontCompact : IsCompact (frontier Θ) :=
    hΘbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  letI : CompactSpace (frontier Θ) := isCompact_iff_compactSpace.mp hfrontCompact
  let N : ℝ := ‖f‖
  have hNnonneg : 0 ≤ N := by dsimp [N]; positivity
  have hfabs (ζ : frontier Θ) : |f ζ| ≤ N := by
    have hnorm := ContinuousMap.norm_coe_le_norm f ζ
    simpa only [Real.norm_eq_abs, N] using hnorm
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
    exact sc2_perron_ereal_add_two_real (w j z) ε (f ξ00)
  have hVeq (z : PParabolic.Space n × ℝ) : Vlow z = -(w j z + (cShiftV : EReal)) := by
    dsimp [Vlow, cShiftV]
    exact (sc2_perron_ereal_neg_affine (w j z) ε f0).symm
  have hwSuper : PParabolic.IsSuperparabolic p Θ (w j) := (hw.1 j).2.1
  have hwPos : ∀ z ∈ Θ, 0 < w j z := (hw.1 j).1
  have hwBot : ∀ z ∈ Θ, w j z ≠ ⊥ := hwSuper.2.1
  have hWsuper : PParabolic.IsSuperparabolic p Θ W := by
    have hε := sc2_perron_superparabolic_add_const (c := ε) hwSuper
    have hshift := sc2_perron_superparabolic_add_const (c := f0) hε
    exact hshift
  have hVsuper : PParabolic.IsSuperparabolic p Θ (fun z => w j z + (cShiftV : EReal)) :=
    sc2_perron_superparabolic_add_const (c := cShiftV) hwSuper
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
    have hshift := sc2_perron_ereal_add_const_le (hwBot z hz) hnonneg cU
    rw [hWeq z]
    exact hshift
  have hVupperBound : ∃ c : ℝ, ∀ z ∈ Θ, Vlow z ≤ (c : EReal) := by
    refine ⟨cV, ?_⟩
    intro z hz
    have hnonneg : (0 : EReal) ≤ w j z := (hwPos z hz).le
    have hshift := sc2_perron_ereal_add_const_le (hwBot z hz) hnonneg cShiftV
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
        have hshift := sc2_perron_ereal_add_const_le (hwBot z hz) hnonneg cU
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
      have hWEvent' := sc2_perron_eventually_add_const_lt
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
        have hshift := sc2_perron_ereal_add_const_le (hwBot z hz) hnonneg cShiftV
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
      have hWEvent' := sc2_perron_eventually_add_const_lt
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
  have hOrder := perronEnvelopes_order_all hn p Θ hΘne hΘ hΘbdd f
  refine ⟨k, j, hkNat, hWclass, hVclass, ?_⟩
  intro z hz
  have hVenv : Vlow z ≤
      PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ f z := by
    exact le_iSup_of_le ⟨Vlow, hVclass⟩ le_rfl
  have hWenv :
      PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ f z ≤ W z := by
    exact iInf_le (fun X : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ f => X.1 z)
      ⟨W, hWclass⟩
  exact ⟨hVenv, hOrder z hz, hWenv⟩

private theorem barrierFamily_envelope_limits_all {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (ξ : PParabolic.Space n × ℝ)
    (hξ : ξ ∈ frontier U) (w : ℕ → PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p U ξ w)
    (f : ContinuousMap (frontier U) ℝ) (ε : ℝ) (hε : 0 < ε) :
    Filter.limsup (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f)
        (𝓝[U] ξ) ≤ ((f ⟨ξ, hξ⟩ + ε : ℝ) : EReal) ∧
      ((f ⟨ξ, hξ⟩ - ε : ℝ) : EReal) ≤
        Filter.liminf (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f)
          (𝓝[U] ξ) := by
  classical
  obtain ⟨_k, j, _hk, hWclass, hVclass, hbracket⟩ :=
    barrierFamily_perronUseSite_all hn p U hUne hU hUbdd ξ hξ w hw f ε hε
  let ξ₀ : frontier U := ⟨ξ, hξ⟩
  let f₀ : ℝ := f ξ₀
  let cU : ℝ := ε + f₀
  let cV : ℝ := f₀ - ε
  let cShiftV : ℝ := ε - f₀
  let W : PParabolic.Space n × ℝ → EReal := fun z =>
    (w j z + (ε : EReal)) + (f₀ : EReal)
  let Vlow : PParabolic.Space n × ℝ → EReal := fun z =>
    -w j z - (ε : EReal) + (f₀ : EReal)
  have hWeq (z : PParabolic.Space n × ℝ) : W z = w j z + (cU : EReal) := by
    dsimp [W, cU, f₀]
    exact sc2_perron_ereal_add_two_real (w j z) ε (f ξ₀)
  have hVeq (z : PParabolic.Space n × ℝ) :
      Vlow z = -(w j z + (cShiftV : EReal)) := by
    dsimp [Vlow, cShiftV]
    exact (sc2_perron_ereal_neg_affine (w j z) ε f₀).symm
  have hWlimit : Tendsto W (𝓝[U] ξ) (𝓝 (cU : EReal)) := by
    have hadd := EReal.continuousAt_add
      (p := ((0 : EReal), (cU : EReal)))
      (Or.inl (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_top _))
    have hpair : Tendsto (fun z => (w j z, (cU : EReal)))
        (𝓝[U] ξ) (𝓝 ((0 : EReal), (cU : EReal))) := by
      simpa only [nhds_prod_eq] using (hw.1 j).2.2.prodMk tendsto_const_nhds
    have hsum : Tendsto (fun z => w j z + (cU : EReal))
        (𝓝[U] ξ) (𝓝 (cU : EReal)) := by
      have h := hadd.tendsto.comp hpair
      change Tendsto (fun z => w j z + (cU : EReal))
        (𝓝[U] ξ) (𝓝 ((0 : EReal) + (cU : EReal))) at h
      simpa only [zero_add] using h
    exact hsum.congr' (Filter.Eventually.of_forall fun z => (hWeq z).symm)
  have hVlimit : Tendsto Vlow (𝓝[U] ξ) (𝓝 (cV : EReal)) := by
    have hneg : ContinuousAt (fun x : EReal => -x) (cShiftV : EReal) :=
      continuousAt_neg
    have hshift : -(cShiftV : EReal) = (cV : EReal) := by
      apply congrArg (fun x : ℝ => (x : EReal))
      dsimp [cV, cShiftV]
      ring
    have hadd := EReal.continuousAt_add
      (p := ((0 : EReal), (cShiftV : EReal)))
      (Or.inl (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_top _))
    have hpair : Tendsto (fun z => (w j z, (cShiftV : EReal)))
        (𝓝[U] ξ) (𝓝 ((0 : EReal), (cShiftV : EReal))) := by
      simpa only [nhds_prod_eq] using (hw.1 j).2.2.prodMk tendsto_const_nhds
    have hsum : Tendsto (fun z => w j z + (cShiftV : EReal))
        (𝓝[U] ξ) (𝓝 (cShiftV : EReal)) := by
      have h := hadd.tendsto.comp hpair
      change Tendsto (fun z => w j z + (cShiftV : EReal))
        (𝓝[U] ξ) (𝓝 ((0 : EReal) + (cShiftV : EReal))) at h
      simpa only [zero_add] using h
    have hnegLim : Tendsto (fun z => -(w j z + (cShiftV : EReal)))
        (𝓝[U] ξ) (𝓝 (cV : EReal)) := by
      have h := hneg.tendsto.comp hsum
      change Tendsto (fun z => -(w j z + (cShiftV : EReal)))
        (𝓝[U] ξ) (𝓝 (-(cShiftV : EReal))) at h
      rw [hshift] at h
      exact h
    exact hnegLim.congr' (Filter.Eventually.of_forall fun z => (hVeq z).symm)
  have hWenv (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z ≤ W z :=
    (hbracket z hz).2.2
  have hVenv (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      Vlow z ≤ PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z :=
    (hbracket z hz).1
  have hupper : Filter.limsup
      (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f)
      (𝓝[U] ξ) ≤ (cU : EReal) := by
    apply (Filter.limsup_le_iff).2
    intro a ha
    have hev : ∀ᶠ z in 𝓝[U] ξ, W z < a := hWlimit.eventually (Iio_mem_nhds ha)
    filter_upwards [hev, eventually_mem_nhdsWithin] with z hWz hz
    exact (hWenv z hz).trans_lt hWz
  have hlower : (cV : EReal) ≤
      Filter.liminf (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f)
        (𝓝[U] ξ) := by
    apply (Filter.le_liminf_iff).2
    intro a ha
    have hev : ∀ᶠ z in 𝓝[U] ξ, a < Vlow z := hVlimit.eventually (Ioi_mem_nhds ha)
    filter_upwards [hev, eventually_mem_nhdsWithin] with z hVz hz
    exact hVz.trans_le (hVenv z hz)
  have hconstU : (cU : EReal) = ((f ξ₀ + ε : ℝ) : EReal) := by
    apply congrArg (fun x : ℝ => (x : EReal))
    dsimp [cU, f₀]
    ring
  have hconstV : (cV : EReal) = ((f ξ₀ - ε : ℝ) : EReal) := by
    apply congrArg (fun x : ℝ => (x : EReal))
    dsimp [cV, f₀]
  rw [hconstU] at hupper
  rw [hconstV] at hlower
  exact ⟨hupper, hlower⟩

/-- In dimension at least two, a barrier family at a frontier point of a nonempty bounded open set
implies Perron regularity there for every exponent. -/
theorem barrierFamily_implies_regular_all {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (ξ : PParabolic.Space n × ℝ)
    (hξ : ξ ∈ frontier U) (w : ℕ → PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p U ξ w) :
    PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨ξ, hξ⟩ := by
  intro g
  apply (tendsto_order).2
  constructor
  · intro a ha
    obtain ⟨c, hac, hcg⟩ := EReal.exists_between_coe_real ha
    have hcgR : c < g ⟨ξ, hξ⟩ := EReal.coe_lt_coe_iff.mp hcg
    let η : ℝ := g ⟨ξ, hξ⟩ - c
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨_hupper, hlower⟩ :=
      barrierFamily_envelope_limits_all hn p U hUne hU hUbdd ξ hξ w hw g η hη
    have hident : g ⟨ξ, hξ⟩ - η = c := by dsimp [η]; ring
    have hlowerC : (c : EReal) ≤
        Filter.liminf (PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g)
          (𝓝[U] ξ) := by
      rw [← hident]
      exact hlower
    have hev : ∀ᶠ z in 𝓝[U] ξ,
        (a : EReal) < PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z :=
      (Filter.le_liminf_iff).1 hlowerC _ hac
    have horder : ∀ z ∈ U,
        PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z ≤
          PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U g z :=
      perronEnvelopes_order_all hn p U hUne hU hUbdd g
    have horderEvent : ∀ᶠ z in 𝓝[U] ξ,
        PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U g z ≤
          PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U g z :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => horder z hz)
    exact (hev.and horderEvent).mono fun z hz => lt_of_lt_of_le hz.1 hz.2
  · intro a ha
    obtain ⟨c, hgc, hca⟩ := EReal.exists_between_coe_real ha
    have hgR : g ⟨ξ, hξ⟩ < c := EReal.coe_lt_coe_iff.mp hgc
    let η : ℝ := c - g ⟨ξ, hξ⟩
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨hupper, _hlower⟩ :=
      barrierFamily_envelope_limits_all hn p U hUne hU hUbdd ξ hξ w hw g η hη
    have hident : g ⟨ξ, hξ⟩ + η = c := by dsimp [η]; ring
    have hupperC : Filter.limsup
        (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U g)
        (𝓝[U] ξ) ≤ (c : EReal) := by
      rw [← hident]
      exact hupper
    exact (Filter.limsup_le_iff).1 hupperC _ hca


end PParabolic.Boundary.Regular.SodaCan

namespace PParabolic.Dirichlet.SodaCan

private theorem sc2_superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) :
    PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, he hz ▸ hfinite⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hcont hpara _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hbd y hy

private theorem sc2_superparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hy⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hy.1.1, ⟨hy.1.2, hy.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz

private theorem sc2_pasted_minimum_le_left {n : ℕ}
    (G : Set (PParabolic.Space n × ℝ)) (c : ℝ)
    (w : PParabolic.Space n × ℝ → EReal) (z : PParabolic.Space n × ℝ) :
    PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) w z ≤ c := by
  classical
  by_cases hz : z ∈ G
  · simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hz]
  · simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hz]

/-- Real constants give the source constant weak solutions for every p. -/
theorem constant_isPParabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (c : ℝ) :
    PParabolic.IsPParabolic p U (fun _ => c) :=
  (PParabolic.Supersolutions.Internal.Comparison.minimum_sign_and_constants
    p U hU).2.2.2 c

/-- The constant branch and local branch paste by their minimum when the
literal pasted function is lower semicontinuous. This is the consumed
constant case of BBGP15 Lemma 2.9 in the guarded exponent range. -/
theorem constant_minimum_paste_strict {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (PParabolic.Perron.SodaCan.criticalExponent n < p.val ∧ p.val < 2) ∨
      2 < p.val)
    (U G : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hG : IsOpen G)
    (hGU : G ⊆ U) (c : ℝ) (w : PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.IsSuperparabolic p G w)
    (hLSC : LowerSemicontinuousOn
      (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) w) U) :
    PParabolic.IsSuperparabolic p U
      (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) w) := by
  have hconst : PParabolic.IsSuperparabolic p U (fun _ => (c : EReal)) :=
    PParabolic.IsSuperparabolic.const p U hU c
  exact PParabolic.Dirichlet.Internal.Comparison.pasted_minimum_superparabolic_source
    hn (p := p) (by
      rcases hp with ⟨hp, hlt⟩ | hp
      · left
        constructor
        · simpa [PParabolic.Perron.SodaCan.criticalExponent] using hp
        · exact hlt
      · exact Or.inr hp)
    U G hU hG hGU (fun _ => (c : EReal)) w hconst hw hLSC

/-- In dimension at least two, paste a constant on an open set with a superparabolic function on an
open subset by taking their minimum there. If the pasted function is lower semicontinuous on the
larger set, it is superparabolic there for every exponent. -/
theorem constant_minimum_paste_all {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (U G : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hG : IsOpen G)
    (hGU : G ⊆ U) (c : ℝ) (w : PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.IsSuperparabolic p G w)
    (hLSC : LowerSemicontinuousOn
      (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) w) U) :
    PParabolic.IsSuperparabolic p U
      (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) w) := by
  classical
  let v : PParabolic.Space n × ℝ → EReal := fun _ => (c : EReal)
  let pasted : PParabolic.Space n × ℝ → EReal :=
    PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G v w
  have hconst : PParabolic.IsSuperparabolic p U v := PParabolic.IsSuperparabolic.const p U hU c
  have hpaste_le_v (z : PParabolic.Space n × ℝ) : pasted z ≤ v z := by
    simpa [pasted, v] using sc2_pasted_minimum_le_left G c w z
  refine ⟨hLSC, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hzG : z ∈ G
    · have hvc : v z ≠ ⊥ := hconst.2.1 z hz
      have hwc : w z ≠ ⊥ := hw.2.1 z hzG
      simpa [pasted, v, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using
        (ne_of_gt (lt_min (bot_lt_iff_ne_bot.mpr hvc) (bot_lt_iff_ne_bot.mpr hwc)))
    · simpa [pasted, v, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using
        hconst.2.1 z hz
  · apply hconst.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hvfinite⟩
    exact ⟨hz, ne_top_of_le_ne_top hvfinite (hpaste_le_v z)⟩
  · intro lo hi s t hlohi hst hbox h hcont hpara hbd
    let Q : Set (PParabolic.Space n × ℝ) :=
      PParabolic.Analysis.Comparison.comparisonBox lo hi s t
    let O : Set (PParabolic.Space n × ℝ) := Q ∩ G
    have hQopen : IsOpen Q := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
    have hOopen : IsOpen O := hQopen.inter hG
    have hOQ : O ⊆ Q := inter_subset_left
    have hOG : O ⊆ G := inter_subset_right
    have hOU : O ⊆ U := fun z hz => hbox (subset_closure hz.1)
    have hQcl : IsCompact (closure Q) := by
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst]
      exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
    have hOubdd : Bornology.IsBounded O := hQcl.isBounded.subset (hOQ.trans subset_closure)
    have hQtest_le_v : ∀ z ∈ Q, (h z : EReal) ≤ v z := by
      intro z hz
      apply hconst.2.2.2 lo hi s t hlohi hst hbox h hcont hpara ?_ z hz
      intro y hy
      exact (hbd y hy).trans (hpaste_le_v y)
    have hQtest_le_v_closure : ∀ z ∈ closure Q, (h z : EReal) ≤ v z := by
      intro z hz
      apply le_on_closure hQtest_le_v
        (continuous_coe_real_ereal.comp_continuousOn hcont) continuousOn_const hz
    have hWeakSub : PParabolic.IsWeakSubsolution p Q h := by
      rcases hpara.2 with ⟨hB, H, hH, heq⟩
      exact ⟨hB, H, hH, fun φ hφ => (heq φ).le⟩
    have hWeakNegSuper : PParabolic.IsWeakSupersolution p Q (fun z => -h z) :=
      (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p Q (fun z => -h z)).mpr (by
        simpa only [neg_neg] using hWeakSub)
    have hlower : ∀ z ∈ Q, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
        ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict Q).restrict V, m ≤ -h y := by
      intro z hz
      have hAt : ContinuousAt h z := (hcont z (subset_closure hz)).continuousAt
        (mem_of_superset (hQopen.mem_nhds hz) subset_closure)
      let m : ℝ := -h z - 1
      have hev : {y : PParabolic.Space n × ℝ | dist (h y) (h z) < 1} ∈ 𝓝 z :=
        hAt.eventually (Metric.ball_mem_nhds (h z) (by norm_num : (0 : ℝ) < 1))
      obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hev
      refine ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, m, ?_⟩
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      have hynear : dist (h y) (h z) < 1 := hrsub hy
      have hyabs : |h y - h z| < 1 := by simpa only [Real.dist_eq] using hynear
      have hylower := (abs_lt.mp hyabs).2
      dsimp [m]
      linarith
    obtain ⟨r, hrrep, hrSuper⟩ :=
      PParabolic.Supersolutions.Internal.Comparison.weak_to_superparabolic_lsc_source
        hn p Q hQopen (fun z => -h z) hWeakNegSuper hlower
    have hNegEq : EqOn r (fun z => -(h z : EReal)) Q := by
      intro z hz
      have hAt : ContinuousAt (fun y => -h y) z :=
        (hcont z (subset_closure hz)).neg.continuousAt
          (mem_of_superset (hQopen.mem_nhds hz) subset_closure)
      rw [hrrep ⟨z, hz⟩]
      simpa only [EReal.coe_neg] using
        (PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
          Q hQopen (fun y => -h y) ⟨z, hz⟩ hAt)
    have hNegSuper : PParabolic.IsSuperparabolic p Q (fun z => -(h z : EReal)) :=
      sc2_superparabolic_congr_on hrSuper hNegEq
    have hNegSuperO := sc2_superparabolic_restrict_open hNegSuper hOopen hOQ
    have hSubO : PParabolic.IsSubparabolic p O (fun z => (h z : EReal)) := by
      change PParabolic.IsSuperparabolic p O (fun z => -((h z : EReal)))
      simpa only [neg_neg] using hNegSuperO
    have hWsuperO : PParabolic.IsSuperparabolic p O w :=
      sc2_superparabolic_restrict_open hw hOopen hOG
    have hCastUSC : UpperSemicontinuousOn (fun z => (h z : EReal)) (closure Q) :=
      (continuous_coe_real_ereal.comp_continuousOn hcont).upperSemicontinuousOn
    have hBoundary : ∀ ζ ∈ frontier O, ζ.2 < t →
        Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) ≠ ⊤ ∧
        Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) ≤ Filter.liminf w (𝓝[O] ζ) ∧
        Filter.liminf w (𝓝[O] ζ) ≠ ⊥ := by
      intro ζ hζ hζt
      have hζQcl : ζ ∈ closure Q := (closure_mono hOQ) hζ.1
      have hζU : ζ ∈ U := hbox hζQcl
      have hζprod : ζ ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc s t := by
        simpa only [Q, PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst] using hζQcl
      have htime : s ≤ ζ.2 ∧ ζ.2 ≤ t := hζprod.2
      have hnotO : ζ ∉ O := by
        rw [hOopen.frontier_eq] at hζ
        exact hζ.2
      have hQboundary (hζnotQ : ζ ∉ Q) (hζt : ζ.2 < t) :
          ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t := by
        rw [PParabolic.Analysis.Comparison.comparisonBoundary]
        rcases eq_or_lt_of_le htime.1 with hEq | hgt
        · exact Or.inl ⟨hζprod.1, by simp [hEq]⟩
        · have hxnot : ζ.1 ∉ PParabolic.Analysis.Comparison.spatialBox lo hi := by
            intro hx
            apply hζnotQ
            change ζ.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ ζ.2 ∈ Ioo s t
            exact ⟨hx, hgt, hζt⟩
          have hxfront : ζ.1 ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
            rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).frontier_eq]
            exact ⟨hζprod.1, hxnot⟩
          exact Or.inr ⟨hxfront, htime.1, htime.2⟩
      have hζtest : (h ζ : EReal) ≤ pasted ζ := by
        by_cases hζQ : ζ ∈ Q
        · have hζG : ζ ∉ G := by
            intro hζG
            exact hnotO ⟨hζQ, hζG⟩
          have htest := hQtest_le_v_closure ζ hζQcl
          simpa [pasted, v, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hζG] using htest
        · exact hbd ζ (hQboundary hζQ hζt)
      have hWlower : (h ζ : EReal) ≤ Filter.liminf w (𝓝[O] ζ) := by
        have hPasteLeLiminfW : pasted ζ ≤ Filter.liminf w (𝓝[O] ζ) := by
          apply le_of_forall_lt
          intro a ha
          obtain ⟨r, har, hrp⟩ := EReal.exists_between_coe_real ha
          have hEvent := lowerSemicontinuousWithinAt_iff.mp (hLSC ζ hζU) (r : EReal) hrp
          have hEventO := hEvent.filter_mono (nhdsWithin_mono ζ hOU)
          have hPasteLeW : ∀ᶠ y in 𝓝[O] ζ, pasted y ≤ w y := by
            filter_upwards [eventually_mem_nhdsWithin] with y hy
            have hyG : y ∈ G := hy.2
            simpa [pasted, v, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hyG]
          have hEventW : ∀ᶠ y in 𝓝[O] ζ, (r : EReal) ≤ w y :=
            (hEventO.and hPasteLeW).mono fun y hy =>
              (show (r : EReal) ≤ w y from hy.1.le.trans hy.2)
          exact har.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hEventW)
        exact hζtest.trans hPasteLeLiminfW
      have hlimsup : Filter.limsup (fun z => (h z : EReal)) (𝓝[O] ζ) ≤ (h ζ : EReal) :=
        upperSemicontinuousWithinAt_iff_limsup_le.mp
          ((hCastUSC ζ hζQcl).mono (hOQ.trans subset_closure))
      exact ⟨ne_top_of_le_ne_top (EReal.coe_ne_top (h ζ)) hlimsup,
        hlimsup.trans hWlower,
        ne_of_gt ((EReal.bot_lt_coe (h ζ)).trans_le hWlower)⟩
    have hOcmp : ∀ z ∈ O, (h z : EReal) ≤ w z := by
      intro z hz
      by_cases hOne : O.Nonempty
      · have hcmp := PParabolic.Manuscript.SodaCan.comparison_before
          (show 1 ≤ n by omega) p O hOopen hOne hOubdd t w
          (fun y => (h y : EReal)) hWsuperO hSubO hBoundary
        apply hcmp z hz
        have hzQ : z ∈ Q := hz.1
        have hzTime : z.2 < t := hzQ.2.2
        linarith
      · exact False.elim (hOne ⟨z, hz⟩)
    intro z hz
    by_cases hzG : z ∈ G
    · have hzw : (h z : EReal) ≤ w z := hOcmp z ⟨hz, hzG⟩
      have hzc : (h z : EReal) ≤ v z := hQtest_le_v z hz
      simpa [pasted, v, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using
        (le_min hzc hzw)
    · simpa [pasted, v, PParabolic.Dirichlet.Internal.Comparison.pastedMinimum, hzG] using
        hQtest_le_v z hz

end PParabolic.Dirichlet.SodaCan

end
