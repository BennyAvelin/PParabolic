/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Vocabulary
public import PParabolic.Coefficient.Foundations.Geometry
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.Coefficient.Obstacle.Approximation
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Comparison.StoppedLocalization
import PParabolic.Coefficient.Regularity.FamilyModulus
import PParabolic.Coefficient.Comparison.StoppedSlab
import PParabolic.Coefficient.Equation.EnergyPathReflection
import PParabolic.Coefficient.Comparison.StoppedCylinders
import PParabolic.Coefficient.Obstacle.BoundedLimit
import all PParabolic.Perron.Capacity.SuperparabolicPointwiseCanonical

/-! Lower Poisson modification through the terminal slice. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace PParabolic.Coefficient.Internal

open Analysis.Comparison (comparisonBox comparisonBoundary spatialBox)
open Equation.Internal.Comparison
  (comparisonBox_closure spatialBox_isOpen spatialBox_closure_isCompact)
open Supersolutions.Internal.Comparison
  (exists_extended_comparisonBox boundaryMetricMinorant boundaryMetricMinorant_continuous
    boundaryMetricMinorant_isGLB boundaryMetricMinorant_le boundaryMetricMinorant_monotone
    boundaryMetricMinorant_tendsto)

variable {n : ℕ}

private theorem lower_poisson_boundary_subset (lo hi : Space n) {a b : ℝ} (hab : a < b) :
    comparisonBoundary lo hi a b ⊆ closure (comparisonBox lo hi a b) := by
  rw [comparisonBox_closure lo hi hab]
  rintro z (hz | hz)
  · have ht : z.2 = a := hz.2
    exact ⟨hz.1, ht.symm ▸ left_mem_Icc.mpr hab.le⟩
  · exact ⟨frontier_subset_closure hz.1, hz.2⟩

private theorem lower_poisson_box_dirichlet (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (lo hi : Space n) (hbox : ∀ i, lo i < hi i)
    (a b : ℝ) (hab : a < b) (hfit : closure (comparisonBox lo hi a b) ⊆ U) :
    (∀ f : C(comparisonBoundary lo hi a b, ℝ), ∃ h : Space n × ℝ → ℝ,
      ContinuousOn h (closure (comparisonBox lo hi a b)) ∧
        _root_.PParabolic.Coefficient.IsWeakSolution p A (comparisonBox lo hi a b) h ∧ ∀ z, h z.val = f z) ∧
    ∀ f g : Space n × ℝ → ℝ,
      ContinuousOn f (closure (comparisonBox lo hi a b)) →
      ContinuousOn g (closure (comparisonBox lo hi a b)) →
      _root_.PParabolic.Coefficient.IsWeakSolution p A (comparisonBox lo hi a b) f →
      _root_.PParabolic.Coefficient.IsWeakSolution p A (comparisonBox lo hi a b) g →
      (∀ z ∈ comparisonBoundary lo hi a b, f z ≤ g z) →
      ∀ z ∈ closure (comparisonBox lo hi a b), f z ≤ g z := by
  let l : Fin 1 → Space n := fun _ => lo
  let r : Fin 1 → Space n := fun _ => hi
  have hfaces (i : Fin n) : Function.Injective (fun js : Fin 1 × Bool =>
      if js.2 then r js.1 i else l js.1 i) := by
    rintro ⟨j, s⟩ ⟨k, t⟩ heq
    have hjk : j = k := Subsingleton.elim _ _
    subst k
    cases s <;> cases t
    · rfl
    · exact ((hbox i).ne heq).elim
    · exact ((hbox i).ne heq.symm).elim
    · rfl
  have hD : (⋃ j : Fin 1, spatialBox (l j) (r j)) = spatialBox lo hi := by
    ext x
    exact ⟨fun hx => (mem_iUnion.mp hx).elim fun _ hk => hk,
      fun hx => mem_iUnion.mpr ⟨0, hx⟩⟩
  have hfit' : closure (⋃ j : Fin 1, spatialBox (l j) (r j)) ×ˢ Icc a b ⊆ U := by
    rwa [hD, ← comparisonBox_closure lo hi hab]
  have hdir := Internal.fitted_dirichlet hn p hp ν Λ ν₁ A l r (fun _ => hbox)
    hfaces a b hab U hU hfit'
  dsimp only at hdir
  rw [hD, ← comparisonBox_closure lo hi hab] at hdir
  refine ⟨?_, hdir.2⟩
  intro f
  obtain ⟨h, hc, hs, hb, _⟩ := hdir.1 f
  exact ⟨h, hc, hs, hb⟩

private theorem lower_poisson_family_limit (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (C : Set (Space n × ℝ)) (hC : IsOpen C) (seq : ℕ → Space n × ℝ → ℝ)
    (hseq : ∀ k, _root_.PParabolic.Coefficient.IsParabolic p A C (seq k)) (M : ℝ)
    (hM : ∀ k z, z ∈ C → |seq k z| ≤ M)
    (h : Space n × ℝ → ℝ) (hlim : ∀ z ∈ C, Tendsto (fun k => seq k z) atTop (𝓝 (h z))) :
    _root_.PParabolic.Coefficient.IsParabolic p A C h := by
  have hmod (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKC : K ⊆ C) (e : ℝ) (he : 0 < e) :
      ∃ δ > 0, ∀ k x y, x ∈ K → y ∈ K → dist x y < δ → dist (seq k x) (seq k y) ≤ e := by
    obtain ⟨δ, hδ, hmod⟩ := Internal.sourceFreeFamilyModulus hn p hp ν Λ ν₁ (2 * M) C K hC hK hKC e he
    refine ⟨δ, hδ, ?_⟩
    intro k x y hx hy hxy
    have ha : ∀ᵐ z ∂volume.restrict C, seq k z + M ∈ Icc 0 (2 * M) := by
      filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
      have hb := abs_le.mp (hM k z hz)
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    obtain ⟨f, hf, hfae, hdist⟩ := hmod A _ ((hseq k).2.add_const M) ha
    have heq := Measure.eqOn_open_of_ae_eq hfae hC hf ((hseq k).1.add continuousOn_const)
    simpa only [heq (hKC hx), heq (hKC hy), Real.dist_eq, add_sub_add_right_eq_sub]
      using hdist x hx y hy hxy
  -- Pass the common modulus to the pointwise limit on a compact neighborhood.
  have hc : ContinuousOn h C := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro e he
    obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.mp hC x hx
    let K := Metric.closedBall x (r / 2)
    have hKC : K ⊆ C := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrC
    obtain ⟨δ, hδ, hδm⟩ := hmod K (isCompact_closedBall _ _) hKC (e / 2) (half_pos he)
    refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), ?_⟩
    intro y hy hyx
    have hyK : y ∈ K := (lt_min_iff.mp hyx).2.le
    have hxK : x ∈ K := Metric.mem_closedBall_self (half_pos hr).le
    have hdist : dist (h y) (h x) ≤ e / 2 :=
      le_of_tendsto ((hlim y hy).dist (hlim x hx))
        (Eventually.of_forall fun k => hδm k y x hyK hxK (lt_min_iff.mp hyx).1)
    exact hdist.trans_lt (half_lt_self he)
  have hweakLimit (f : ℕ → Space n × ℝ → ℝ) (g : Space n × ℝ → ℝ)
      (hf : ∀ k, _root_.PParabolic.Coefficient.IsWeakSolution p A C (f k)) (hfM : ∀ k z, z ∈ C → |f k z| ≤ M)
      (hfg : ∀ z ∈ C, Tendsto (fun k => f k z) atTop (𝓝 (g z))) :
      _root_.PParabolic.Coefficient.IsWeakSupersolution p A C g := by
    have hshift : _root_.PParabolic.Coefficient.IsWeakSupersolution p A C (fun z => g z + M) := by
      apply Internal.bounded_weak_supersolution_limit (by omega : 1 ≤ n) p ν Λ A C hC
        (fun k z => f k z + M) (fun z => g z + M)
      · exact fun k => (isWeakSolution_iff_super_and_sub.mp ((hf k).add_const M)).1
      · intro K hKC hK
        refine ⟨M + |M|, fun k => (ae_restrict_mem hK.measurableSet).mono ?_⟩
        intro z hz
        exact (abs_add_le (f k z) M).trans (add_le_add (hfM k z (hKC hz)) le_rfl)
      · exact (ae_restrict_mem hC.measurableSet).mono fun z hz => (hfg z hz).add_const M
    simpa only [add_assoc, add_neg_cancel, add_zero] using hshift.add_const (-M)
  have hup := hweakLimit seq h (fun k => (hseq k).2) hM hlim
  have hneg : _root_.PParabolic.Coefficient.IsWeakSupersolution p A C (-h) :=
    hweakLimit (fun k => -(seq k)) (-h)
      (fun k => by simpa only [neg_zero] using (hseq k).2.neg (ν := ν) (Λ := Λ))
      (fun k z hz => by simpa only [Pi.neg_apply, abs_neg] using hM k z hz)
      (fun z hz => (hlim z hz).neg)
  exact ⟨hc, isWeakSolution_iff_super_and_sub.mpr
    ⟨hup, by simpa only [neg_neg, neg_zero] using hneg.neg (ν := ν) (Λ := Λ)⟩⟩


private theorem lower_poisson_parabolic_super (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {f : Space n × ℝ → ℝ}
    (hf : _root_.PParabolic.Coefficient.IsParabolic p A U f) :
    _root_.PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (f z : EReal)) := by
  refine ⟨hU, (continuous_coe_real_ereal.comp_continuousOn hf.1).lowerSemicontinuousOn,
    fun z _ => EReal.coe_ne_bot (f z), fun z hz => subset_closure ⟨hz, EReal.coe_ne_top (f z)⟩, ?_⟩
  intro l r s t _ hst hR q hq hpar hbd z hz
  have hopen : IsOpen (comparisonBox l r s t) := (spatialBox_isOpen l r).prod isOpen_Ioo
  have hfc := hf.1.mono hR
  obtain ⟨G, hG⟩ := hpar.2
  obtain ⟨H, hH⟩ := hf.2.restrict hopen (subset_closure.trans hR)
  have hcl := comparisonBox_closure l r hst
  exact EReal.coe_le_coe_iff.mpr (Internal.compactWeakOrder hn p hp ν Λ ν₁ A
    (spatialBox l r) (spatialBox_isOpen l r)
    ((spatialBox_closure_isCompact l r).isBounded.subset subset_closure) s t hst
    q f G H (Or.inr hG) hH (hq.mono subset_closure) (hfc.mono subset_closure)
    (Or.inl ⟨hcl ▸ hq, hcl ▸ hfc, fun y hy => EReal.coe_le_coe_iff.mp (hbd y hy)⟩) z hz)

private theorem lower_poisson_parabolic_sub (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {f : Space n × ℝ → ℝ}
    (hf : _root_.PParabolic.Coefficient.IsParabolic p A U f) :
    _root_.PParabolic.Coefficient.IsSubparabolic p A U (fun z => (f z : EReal)) := by
  change _root_.PParabolic.Coefficient.IsSuperparabolic p A U (fun z => -(f z : EReal))
  simp only [← EReal.coe_neg]
  exact lower_poisson_parabolic_super hn p hp ν Λ ν₁ A hU (f := -f)
    ⟨hf.1.neg, by simpa only [neg_zero] using hf.2.neg (ν := ν) (Λ := Λ)⟩

private theorem lower_poisson_paste_comparison (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (lo hi : Space n) (a b c : ℝ) (hbc : b < c)
    (v h w : Space n × ℝ → ℝ)
    (hv : _root_.PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (v z : EReal)))
    (hh : _root_.PParabolic.Coefficient.IsParabolic p A (comparisonBox lo hi a c) h)
    (hw : LowerSemicontinuousOn (fun z => (w z : EReal)) U)
    (hle : ∀ z ∈ U, w z ≤ v z)
    (hin : EqOn w h (spatialBox lo hi ×ˢ Ioc a b))
    (hout : EqOn w v (spatialBox lo hi ×ˢ Ioc a b)ᶜ) :
    _root_.PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (w z : EReal)) := by
  let S := spatialBox lo hi ×ˢ Ioc a b
  let C := comparisonBox lo hi a c
  have hSC : S ⊆ C := fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans_lt hbc⟩
  refine ⟨hv.1, hw, fun z _ => EReal.coe_ne_bot (w z),
    fun z hz => subset_closure ⟨hz, EReal.coe_ne_top (w z)⟩, ?_⟩
  intro l r s t hlr hst hfit q hq hqp hbd
  let R := comparisonBox l r s t
  let Q := comparisonBox lo hi a b
  let O := R ∩ Q
  have hRo : IsOpen R := (spatialBox_isOpen l r).prod isOpen_Ioo
  have hQo : IsOpen Q := (spatialBox_isOpen lo hi).prod isOpen_Ioo
  have hOo : IsOpen O := hRo.inter hQo
  have hOR : O ⊆ R := inter_subset_left
  have hOS : O ⊆ S := fun _ hz => ⟨hz.2.1, hz.2.2.1, hz.2.2.2.le⟩
  have hOC := hOS.trans hSC
  have hORcl := hOR.trans subset_closure
  have hOU := hORcl.trans hfit
  have hObdd : Bornology.IsBounded O := by
    have hcR : IsCompact (closure R) := by
      rw [show R = comparisonBox l r s t from rfl, comparisonBox_closure l r hst]
      exact (spatialBox_closure_isCompact l r).prod isCompact_Icc
    exact hcR.isBounded.subset hORcl
  have hqv : ∀ z ∈ R, (q z : EReal) ≤ (v z : EReal) :=
    hv.2.2.2.2 l r s t hlr hst hfit q hq hqp fun z hz =>
      (hbd z hz).trans (EReal.coe_le_coe_iff.mpr (hle z (hfit (lower_poisson_boundary_subset l r hst hz))))
  have hfront : ∀ z ∈ frontier O, z.2 < min b t →
      (⊥ : EReal) < liminf (fun y => (h y : EReal)) (𝓝[O] z) ∧
        limsup (fun y => (q y : EReal)) (𝓝[O] z) < ⊤ ∧
        limsup (fun y => (q y : EReal)) (𝓝[O] z) ≤
          liminf (fun y => (h y : EReal)) (𝓝[O] z) := by
    intro z hz hzt
    have hzRcl := closure_mono hOR (frontier_subset_closure hz)
    have hzU := hfit hzRcl
    have hzw : (q z : EReal) ≤ (w z : EReal) := by
      by_cases hzR : z ∈ R
      · have hzS : z ∉ S := fun hy =>
          ((hOo.frontier_eq ▸ hz).2 : z ∉ O)
            ⟨hzR, hy.1, hy.2.1, hzt.trans_le (min_le_left _ _)⟩
        rw [hout hzS]
        exact hqv z hzR
      · apply hbd
        have hprod : z ∈ closure (spatialBox l r) ×ˢ Icc s t :=
          comparisonBox_closure l r hst ▸ hzRcl
        rcases eq_or_lt_of_le hprod.2.1 with htime | htime
        · exact Or.inl ⟨hprod.1, htime.symm⟩
        · have hx : z.1 ∉ spatialBox l r := fun hx =>
            hzR ⟨hx, htime, hzt.trans_le (min_le_right _ _)⟩
          exact Or.inr ⟨by rw [(spatialBox_isOpen l r).frontier_eq]; exact ⟨hprod.1, hx⟩,
            hprod.2⟩
    -- Inside the intersection the lower semicontinuous patch equals the lift.
    have hl := lowerSemicontinuousWithinAt_iff_le_liminf.mp ((hw z hzU).mono hOU)
    have heq : (fun y => (w y : EReal)) =ᶠ[𝓝[O] z] fun y => (h y : EReal) :=
      eventually_mem_nhdsWithin.mono fun y hy => congrArg (fun x : ℝ => (x : EReal)) (hin (hOS hy))
    rw [Filter.liminf_congr heq] at hl
    have hu := upperSemicontinuousWithinAt_iff_limsup_le.mp
      (((continuous_coe_real_ereal.comp_continuousOn hq).upperSemicontinuousOn z hzRcl).mono hORcl)
    exact ⟨(EReal.bot_lt_coe _).trans_le hl, hu.trans_lt (EReal.coe_lt_top _),
      hu.trans (hzw.trans hl)⟩
  have hqh : ∀ z ∈ O, q z ≤ h z := by
    have hhO : _root_.PParabolic.Coefficient.IsParabolic p A O h := ⟨hh.1.mono hOC, hh.2.restrict hOo hOC⟩
    have hqO : _root_.PParabolic.Coefficient.IsParabolic p A O q := ⟨hqp.1.mono hOR, hqp.2.restrict hOo hOR⟩
    have horder := stoppedOpenSetComparison hn p hp ν Λ ν₁ A O hOo hObdd (min b t)
      (fun z => (h z : EReal)) (fun z => (q z : EReal))
      (lower_poisson_parabolic_super hn p hp ν Λ ν₁ A hOo hhO)
      (lower_poisson_parabolic_sub hn p hp ν Λ ν₁ A hOo hqO) hfront
    exact fun z hz => EReal.coe_le_coe_iff.mp (horder z hz (lt_min hz.2.2.2 hz.1.2.2))
  intro z hz
  change (q z : EReal) ≤ (w z : EReal)
  by_cases hzS : z ∈ S
  · have hcl : z ∈ closure O := by
      have hOeq : O = (spatialBox l r ∩ spatialBox lo hi) ×ˢ Ioo (max s a) (min t b) := by
        ext y
        change (y.1 ∈ spatialBox l r ∧ s < y.2 ∧ y.2 < t) ∧
            (y.1 ∈ spatialBox lo hi ∧ a < y.2 ∧ y.2 < b) ↔ _
        simp only [mem_prod, mem_inter_iff, mem_Ioo, max_lt_iff, lt_min_iff]
        tauto
      have hlo : max s a < z.2 := max_lt hz.2.1 hzS.2.1
      have hhi : z.2 ≤ min t b := le_min hz.2.2.le hzS.2.2
      rw [hOeq, closure_prod_eq, closure_Ioo (hlo.trans_le hhi).ne]
      exact ⟨subset_closure ⟨hz.1, hzS.1⟩, hlo.le, hhi⟩
    -- The extended lift and the box test are both continuous at this point.
    have hzRcl := closure_mono hOR hcl
    let : NeBot (𝓝[O] z) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have horder := le_of_tendsto_of_tendsto ((hq z hzRcl).mono hORcl)
      ((hh.1 z (hSC hzS)).mono hOC)
      (eventually_mem_nhdsWithin.mono fun y hy => hqh y hy)
    rw [hin hzS]
    exact EReal.coe_le_coe_iff.mpr horder
  · rw [hout hzS]
    exact hqv z hz

/-- The lower replacement uses the value of the extended homogeneous solution on the
terminal slice of the original box. -/
theorem lowerPoissonModification (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (U : Set (Space n × ℝ))
    (hU : IsOpen U) (lo hi : Space n) (hbox : ∀ i, lo i < hi i) (a b : ℝ) (hab : a < b)
    (hfit : closure (comparisonBox lo hi a b) ⊆ U) (v : Space n × ℝ → ℝ)
    (hv : Coefficient.IsSuperparabolic p A U (fun z => (v z : EReal)))
    (hbound : ∃ M : ℝ, ∀ z ∈ U, |v z| ≤ M) :
    ∃ (c : ℝ) (w h : Space n × ℝ → ℝ), b < c ∧ closure (comparisonBox lo hi a c) ⊆ U ∧
      Coefficient.IsParabolic p A (comparisonBox lo hi a c) h ∧
      Coefficient.IsSuperparabolic p A U (fun z => (w z : EReal)) ∧
      (∃ M : ℝ, ∀ z ∈ U, |w z| ≤ M) ∧ (∀ z ∈ U, w z ≤ v z) ∧
      (∀ z ∈ spatialBox lo hi ×ˢ Ioc a b, w z = h z) ∧
      (∀ z ∈ U \ (spatialBox lo hi ×ˢ Ioc a b), w z = v z) := by
  classical
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨c, hbc, _, hfitC⟩ := exists_extended_comparisonBox U hU lo hi a b hab hfit
  have hac := hab.trans hbc
  let C := comparisonBox lo hi a c
  let B := comparisonBoundary lo hi a c
  have hCo : IsOpen C := (spatialBox_isOpen lo hi).prod isOpen_Ioo
  have hBC : B ⊆ closure C := lower_poisson_boundary_subset lo hi hac
  have hBU := hBC.trans hfitC
  have hne : B.Nonempty :=
    ⟨((lo + hi) / 2, a), Or.inl ⟨subset_closure (fun i =>
      ⟨left_lt_add_div_two.mpr (hbox i), add_div_two_lt_right.mpr (hbox i)⟩), rfl⟩⟩
  have hlower : BddBelow (v '' B) := by
    refine ⟨-M, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (abs_le.mp (hM z (hBU hz))).1
  let g := boundaryMetricMinorant lo hi a c hbox hac hne v hlower
  have hgCont (k : ℕ) : Continuous (g k) :=
    boundaryMetricMinorant_continuous lo hi a c hbox hac hne v hlower k
  have hgLower (k : ℕ) (z : Space n × ℝ) : -M ≤ g k z := by
    apply (boundaryMetricMinorant_isGLB lo hi a c hbox hac hne v hlower k z).2
    rintro y ⟨x, _, rfl⟩
    exact (abs_le.mp (hM x (hBU x.property))).1.trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)))
  have hgUpper (k : ℕ) (z : Space n × ℝ) (hz : z ∈ B) : g k z ≤ v z :=
    boundaryMetricMinorant_le lo hi a c hbox hac hne v hlower k z hz
  have hgLim (z : Space n × ℝ) (hz : z ∈ B) : Tendsto (fun k => g k z) atTop (𝓝 (v z)) := by
    apply boundaryMetricMinorant_tendsto lo hi a c hbox hac hne v hlower ?_ z hz
    intro y hy r hr
    exact ((hv.2.1 y (hBU hy) (r : EReal) (EReal.coe_lt_coe_iff.mpr hr)).filter_mono
      (nhdsWithin_mono y hBU)).mono fun _ ht => EReal.coe_lt_coe_iff.mp ht
  obtain ⟨hsolve, horder⟩ := lower_poisson_box_dirichlet hn p hp ν Λ ν₁ A U hU
    lo hi hbox a c hac hfitC
  let f (k : ℕ) : C(B, ℝ) := ⟨fun z => g k z, (hgCont k).comp continuous_subtype_val⟩
  choose seq hseqC hseqW hseqB using fun k => hsolve (f k)
  have htrace (k : ℕ) (z : Space n × ℝ) (hz : z ∈ B) : seq k z = g k z := hseqB k ⟨z, hz⟩
  have hseqPar (k : ℕ) : _root_.PParabolic.Coefficient.IsParabolic p A C (seq k) :=
    ⟨(hseqC k).mono subset_closure, hseqW k⟩
  have hmono (z : Space n × ℝ) (hz : z ∈ closure C) : Monotone (fun k => seq k z) := by
    intro i j hij
    apply horder _ _ (hseqC i) (hseqC j) (hseqW i) (hseqW j) ?_ z hz
    intro y hy
    rw [htrace i y hy, htrace j y hy]
    exact boundaryMetricMinorant_monotone lo hi a c hbox hac hne v hlower y hij
  have hlow (k : ℕ) (z : Space n × ℝ) (hz : z ∈ closure C) : -M ≤ seq k z := by
    have hconst := (realConstants hn p hp ν Λ ν₁ A C hCo (-M)).1.2
    apply horder _ _ continuousOn_const (hseqC k) hconst (hseqW k) ?_ z hz
    intro y hy
    rw [htrace k y hy]
    exact hgLower k y
  have hupp (k : ℕ) (z : Space n × ℝ) (hz : z ∈ C) : seq k z ≤ v z :=
    EReal.coe_le_coe_iff.mp (hv.2.2.2.2 lo hi a c hbox hac hfitC (seq k) (hseqC k)
      (hseqPar k) (fun y hy => EReal.coe_le_coe_iff.mpr ((htrace k y hy).le.trans (hgUpper k y hy)))
      z hz)
  have hseqM (k : ℕ) (z : Space n × ℝ) (hz : z ∈ C) : |seq k z| ≤ M :=
    abs_le.mpr ⟨hlow k z (subset_closure hz),
      (hupp k z hz).trans (abs_le.mp (hM z (hfitC (subset_closure hz)))).2⟩
  let h (z : Space n × ℝ) := ⨆ k, seq k z
  have hlim (z : Space n × ℝ) (hz : z ∈ C) : Tendsto (fun k => seq k z) atTop (𝓝 (h z)) :=
    tendsto_atTop_ciSup (hmono z (subset_closure hz))
      ⟨v z, by rintro _ ⟨k, rfl⟩; exact hupp k z hz⟩
  have hseqLe (k : ℕ) (z : Space n × ℝ) (hz : z ∈ C) : seq k z ≤ h z :=
    ge_of_tendsto (hlim z hz) (eventually_atTop.mpr ⟨k, fun _ hj => hmono z (subset_closure hz) hj⟩)
  have hhLe (z : Space n × ℝ) (hz : z ∈ C) : h z ≤ v z :=
    le_of_tendsto' (hlim z hz) (fun k => hupp k z hz)
  have hhM (z : Space n × ℝ) (hz : z ∈ C) : |h z| ≤ M :=
    le_of_tendsto' (hlim z hz).abs (fun k => hseqM k z hz)
  have hh := lower_poisson_family_limit hn p hp ν Λ ν₁ A C hCo seq hseqPar M hseqM h hlim
  let S := spatialBox lo hi ×ˢ Ioc a b
  let K := closure (comparisonBox lo hi a b)
  let w := S.piecewise h v
  have hKC : K ⊆ closure C := closure_mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hbc⟩
  have hKclosed : IsClosed K := isClosed_closure
  have hSK : S ⊆ K := by
    intro z hz
    change z ∈ closure (comparisonBox lo hi a b)
    rw [comparisonBox_closure lo hi hab]
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2⟩
  have hSC : S ⊆ C := fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans_lt hbc⟩
  have hin : EqOn w h S := fun _ => piecewise_eq_of_mem _ _ _
  have hout : EqOn w v Sᶜ := fun _ => piecewise_eq_of_notMem _ _ _
  have hle (z : Space n × ℝ) (_ : z ∈ U) : w z ≤ v z := by
    by_cases hz : z ∈ S
    · exact (hin hz).le.trans (hhLe z (hSC hz))
    · exact (hout hz).le
  have hlsc : LowerSemicontinuousOn (fun z => (w z : EReal)) U := by
    intro z hz r hr
    change r < (w z : EReal) at hr
    have hvnear := hv.2.1 z hz r (hr.trans_le (EReal.coe_le_coe_iff.mpr (hle z hz)))
    by_cases hzS : z ∈ S
    · have hcont : ContinuousWithinAt (fun y => (h y : EReal)) C z :=
        (continuous_coe_real_ereal.comp_continuousOn hh.1) z (hSC hzS)
      have hrh : r < (h z : EReal) := by rwa [hin hzS] at hr
      have hnear := hcont.eventually (eventually_gt_nhds hrh)
      rw [eventually_nhdsWithin_iff] at hnear
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hvnear] with y hy hyv
      change r < (w y : EReal)
      by_cases hyS : y ∈ S
      · simpa only [hin hyS] using hy (hSC hyS)
      · simpa only [hout hyS] using hyv
    · by_cases hzK : z ∈ K
      · have hzB : z ∈ B := by
          have hpK : z ∈ closure (spatialBox lo hi) ×ˢ Icc a b :=
            comparisonBox_closure lo hi hab ▸ hzK
          rcases eq_or_lt_of_le hpK.2.1 with htime | htime
          · exact Or.inl ⟨hpK.1, htime.symm⟩
          · have hx : z.1 ∉ spatialBox lo hi := fun hx => hzS ⟨hx, htime, hpK.2.2⟩
            exact Or.inr ⟨by rw [(spatialBox_isOpen lo hi).frontier_eq]; exact ⟨hpK.1, hx⟩,
              hpK.2.1, hpK.2.2.trans hbc.le⟩
        have hrg : r < (v z : EReal) := by rwa [hout hzS] at hr
        obtain ⟨k, hk⟩ := ((EReal.tendsto_coe.mpr (hgLim z hzB)).eventually
          (eventually_gt_nhds hrg)).exists
        rw [← htrace k z hzB] at hk
        have hcont : ContinuousWithinAt (fun y => (seq k y : EReal)) (closure C) z :=
          (continuous_coe_real_ereal.comp_continuousOn (hseqC k)) z (hKC hzK)
        have hnear := hcont.eventually (eventually_gt_nhds hk)
        rw [eventually_nhdsWithin_iff] at hnear
        filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hvnear] with y hy hyv
        change r < (w y : EReal)
        by_cases hyS : y ∈ S
        · rw [hin hyS]
          exact (hy (subset_closure (hSC hyS))).trans_le
            (EReal.coe_le_coe_iff.mpr (hseqLe k y (hSC hyS)))
        · simpa only [hout hyS] using hyv
      · have hnear : ∀ᶠ y in 𝓝 z, y ∉ K := hKclosed.isOpen_compl.mem_nhds hzK
        filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hvnear] with y hy hyv
        change r < (w y : EReal)
        simpa only [hout (fun hyS => hy (hSK hyS))] using hyv
  have hw := lower_poisson_paste_comparison hn p hp ν Λ ν₁ A U lo hi a b c hbc
    v h w hv hh hlsc hle hin hout
  refine ⟨c, w, h, hbc, hfitC, hh, hw, ⟨M, ?_⟩, hle, fun _ hz => hin hz, fun _ hz => hout hz.2⟩
  intro z hz
  by_cases hzS : z ∈ S
  · rw [hin hzS]
    exact hhM z (hSC hzS)
  · rw [hout hzS]
    exact hM z hz

open FunctionSpaces (ValueLp spatialMeasure smoothSpatialGradient)
open FunctionSpaces.Evolution
  (HPath Time initialTime timeMeasure tendsto_cappedEnergyTimeKernel_integral_moving_center)
open Equation.LocalEnergy.Weak (testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak
  (ae_spatial_sections ae_timeMeasure_iff cappedEnergyTimeWindow cappedEnergyTimeWindow_contDiff
    cappedEnergyTimeWindow_support cappedEnergyTimeWindow_unit_interval cappedEnergyTimeKernel
    cappedEnergyTimeWindow_deriv cappedEnergyTimeKernel_support integral_cappedEnergyTimeWindow_deriv)
open Equation.Internal.LocalEnergy.Weak.Trace
  (productTest contDiff_productTest hasCompactSupport_productTest tsupport_productTest
    productTest_timeDerivative productTest_spatialGradient)

/-- The signed smooth window across a zero strip gives a nonnegative right trace
of a scalar pairing. -/
private theorem lower_poisson_scalar_trace {a b T : ℝ} (hab : a < b) (hbT : b < T)
    {F J L : ℝ → ℝ} (hF : IntegrableOn F (Ioo a T)) (hJ : IntegrableOn J (Ioo a T))
    (hL : Continuous L) (hcL : HasCompactSupport L)
    (hzero : F =ᵐ[volume.restrict (Ioo a b)] 0)
    (hright : F =ᵐ[volume.restrict (Ioo b T)] L)
    (hweak : ∀ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a T → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      (∫ t in Ioo a T, F t * deriv θ t) ≤ ∫ t in Ioo a T, J t * θ t) :
    0 ≤ L b := by
  let d := min (b - a) (T - b) / 4
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hab) (sub_pos.mpr hbT)) (by norm_num)
  let ε (j : ℕ) := d / ((j : ℝ) + 1)
  have he (j) : 0 < ε j := div_pos hd (by positivity)
  have hed (j) : ε j ≤ d := div_le_self hd.le (by norm_num)
  have helim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul d)
  let θ (j : ℕ) := cappedEnergyTimeWindow (b - 3 * ε j) (b + ε j) (ε j)
  have hgap (j) : b - 3 * ε j + ε j ≤ b + ε j := by linarith only [he j]
  have hleft (j) : a < b - 3 * ε j + ε j := by
    have hh := hed j
    dsimp only [d] at hh
    linarith only [hh, min_le_left (b - a) (T - b), hab]
  have hupper (j) : b + 2 * ε j < T := by
    have hh := hed j
    dsimp only [d] at hh
    linarith only [hh, min_le_right (b - a) (T - b), hbT]
  have hθ (j) : ContDiff ℝ (⊤ : ℕ∞) (θ j) := cappedEnergyTimeWindow_contDiff _ _ _
  have hs (j) : tsupport (θ j) ⊆ Icc (b - 3 * ε j + ε j) (b + 2 * ε j) :=
    (cappedEnergyTimeWindow_support (he j) (hgap j)).trans
      (Icc_subset_Icc le_rfl (by ring_nf; rfl))
  have hθ01 (j) := cappedEnergyTimeWindow_unit_interval (he j) (hgap j)
  have hjlim : Tendsto (fun j => ∫ t in Ioo a T, J t * θ j t) atTop (𝓝 0) := by
    have hz : (∫ _ : ℝ in Ioo a T, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← hz]
    apply tendsto_integral_of_dominated_convergence (fun t => ‖J t‖)
    · exact fun j => hJ.1.mul (hθ j).continuous.aestronglyMeasurable
    · exact hJ.norm
    · intro j
      exact ae_of_all _ fun t => by
        rw [norm_mul, Real.norm_eq_abs (θ j t), abs_of_nonneg (hθ01 j t).1]
        exact mul_le_of_le_one_right (norm_nonneg _) (hθ01 j t).2
    · filter_upwards [ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ b by simp [ae_iff])] with t ht
      apply tendsto_const_nhds.congr'
      filter_upwards [helim.eventually (gt_mem_nhds (half_pos (abs_pos.mpr (sub_ne_zero.mpr ht))))] with j hj
      have hz : θ j t = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        obtain ⟨hl, hu⟩ := hs j hmem
        rcases lt_or_gt_of_ne ht with h | h
        · rw [abs_of_neg (sub_neg.mpr h)] at hj
          linarith only [hj, hl]
        · rw [abs_of_pos (sub_pos.mpr h)] at hj
          linarith only [hj, hu]
      simp only [hz, mul_zero]
  have hsign (j) : (∫ t, L t * cappedEnergyTimeKernel (ε j) (b + ε j - t)) +
      (∫ t in Ioo a T, J t * θ j t) ≥ 0 := by
    let rise := fun t => cappedEnergyTimeKernel (ε j) (b - 3 * ε j + ε j - t)
    let fall := fun t => cappedEnergyTimeKernel (ε j) (b + ε j - t)
    have hder (t : ℝ) : deriv (θ j) t = rise t - fall t :=
      cappedEnergyTimeWindow_deriv _ _ _ _
    have hkr (t : ℝ) : rise t ≠ 0 → t ∈ Ioo a b := by
      intro ht
      obtain ⟨hl, hu⟩ := cappedEnergyTimeKernel_support (he j) ht
      exact ⟨by linarith only [hleft j, hu], by linarith only [hl, he j]⟩
    have hkf (t : ℝ) : fall t ≠ 0 → t ∈ Icc b (b + 2 * ε j) := by
      intro ht
      obtain ⟨hl, hu⟩ := cappedEnergyTimeKernel_support (he j) ht
      exact ⟨by linarith only [hu, he j], by linarith only [hl]⟩
    have hki (C : ℝ) : IntegrableOn (fun t => F t * cappedEnergyTimeKernel (ε j) (C - t))
        (Ioo a T) := (integral_cappedEnergyTimeWindow_deriv
          (a := a) (b := T) (τ := C) (he j) hF).2.1
    have hr : (∫ t in Ioo a T, F t * rise t) = 0 := by
      have hzero' := (ae_restrict_iff' measurableSet_Ioo).mp hzero
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_of_ae hzero'] with t ht
      by_cases hr : rise t = 0
      · simp only [hr, mul_zero, Pi.zero_apply]
      · simp only [ht (hkr t hr), Pi.zero_apply, zero_mul]
    have hf : (∫ t in Ioo a T, F t * fall t) = ∫ t, L t * fall t := by
      have hright' := (ae_restrict_iff' measurableSet_Ioo).mp hright
      have heq : (fun t => F t * fall t) =ᵐ[volume.restrict (Ioo a T)] fun t => L t * fall t := by
        filter_upwards [ae_restrict_of_ae hright',
          ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ b by simp [ae_iff])] with t ht htb
        by_cases hz : fall t = 0
        · simp only [hz, mul_zero]
        · obtain ⟨hl, hu⟩ := hkf t hz
          rw [ht ⟨lt_of_le_of_ne hl htb.symm, hu.trans_lt (hupper j)⟩]
      rw [integral_congr_ae heq]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      have hz : fall t = 0 := by
        by_contra hn
        obtain ⟨hl, hu⟩ := hkf t hn
        exact ht ⟨hab.trans_le hl, hu.trans_lt (hupper j)⟩
      rw [hz, mul_zero]
    have hw := hweak (θ j) (hθ j)
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs j))
      (fun t ht => ⟨(hleft j).trans_le (hs j ht).1, (hs j ht).2.trans_lt (hupper j)⟩)
      (hθ01 j)
    simp_rw [hder, mul_sub] at hw
    rw [integral_sub (hki _) (hki _), hr, hf, zero_sub] at hw
    linarith only [hw]
  have hlim := tendsto_cappedEnergyTimeKernel_integral_moving_center hL hcL b he helim
  exact ge_of_tendsto (by simpa only [add_zero] using hlim.add hjlim)
    (Eventually.of_forall hsign)

/-- The scalar distribution inequality obtained by testing with a nonnegative spatial
factor times a time cutoff, on a slab strictly inside the available times. -/
private theorem lower_poisson_pairing_trace {D : Set (Space n)} {a b T : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hab : a < b) (hbT : b < T)
    {p : Exponent} {A : StructureOperator n} {w h : Space n × ℝ → ℝ}
    (hw : Coefficient.IsWeakSupersolution p A (D ×ˢ Ioo a T) w)
    (hbound : ∃ M : ℝ, ∀ z ∈ D ×ˢ Ioo a T, |w z| ≤ M)
    (hzero : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), w z = 0)
    (hpart : ∀ z ∈ D ×ˢ Ioo b T, w z = h z)
    (hnonpos : ∀ z ∈ D ×ˢ Ioo b T, h z ≤ 0)
    (P : HPath D b T)
    (hslices : ∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice h P (Time.toClosed t))
    (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) (hψ₀ : ∀ x, 0 ≤ ψ x) :
    (∫ x in D, (P (initialTime hbT)) x * ψ x) = 0 := by
  let α := (a + b) / 2
  let β := (b + T) / 2
  have haα : a < α := by dsimp [α]; linarith only [hab]
  have hαb : α < b := by dsimp [α]; linarith only [hab]
  have hbβ : b < β := by dsimp [β]; linarith only [hbT]
  have hβT : β < T := by dsimp [β]; linarith only [hbT]
  let Q := D ×ˢ Ioo a T
  let V := D ×ˢ Ioo α β
  have hVQ : V ⊆ Q := prod_mono Subset.rfl (Ioo_subset_Ioo haα.le hβT.le)
  let μx := spatialMeasure D
  let μ := μx.prod (volume.restrict (Ioo a T))
  let μV := μx.prod (volume.restrict (Ioo α β))
  have hμ : μ = volume.restrict Q := by
    rw [show μ = (volume.restrict D).prod (volume.restrict (Ioo a T)) from rfl,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hμV : μV = volume.restrict V := by
    rw [show μV = (volume.restrict D).prod (volume.restrict (Ioo α β)) from rfl,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    (μx.prod (volume.restrict (Ioo a T))))
  have hμV_le : μV ≤ μ := by
    rw [hμV, hμ]
    exact Measure.restrict_mono hVQ le_rfl
  obtain ⟨G, hG⟩ := hw
  obtain ⟨M, hM⟩ := hbound
  have hwi : Integrable w μ := by
    have hm : MemLp w ⊤ μ := by
      have hm : AEStronglyMeasurable w μ := hμ.symm ▸ hG.1.localBochnerSobolev.1
      have ha : ∀ᵐ z ∂μ, z ∈ Q := hμ.symm ▸ ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet
      exact MemLp.of_bound hm M (ha.mono fun z hz => by
        simpa only [Real.norm_eq_abs] using hM z hz)
    exact hm.integrable le_top
  let f : Space n × ℝ → ℝ := fun z => w z * ψ z.1
  let g : Space n × ℝ → ℝ := fun z => inner ℝ (A z (G z)) (smoothSpatialGradient ψ z.1)
  have hfi : Integrable f μ := by
    obtain ⟨C, hC⟩ := hcψ.exists_bound_of_continuous hψ.continuous
    exact hwi.mul_bdd (hψ.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hC z.1)
  have hfiV : Integrable f μV := hfi.mono_measure hμV_le
  obtain ⟨η, hη, hcη, hsη, _, hηone⟩ := Analysis.Internal.exists_smooth_compact_cutoff
    isCompact_Icc isOpen_Ioo (show Icc α β ⊆ Ioo a T by
      intro t ht
      exact ⟨haα.trans_le ht.1, ht.2.trans_lt hβT⟩)
  let test (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
      {s t : ℝ} (hsθ : tsupport θ ⊆ Ioo s t) : Analysis.smoothTestSubmodule (D ×ˢ Ioo s t) :=
    ⟨productTest ψ θ, contDiff_productTest hψ hθ, hasCompactSupport_productTest hcψ hcθ,
      tsupport_productTest.trans (prod_mono hsψ hsθ)⟩
  have hexpand (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (z : Space n × ℝ) :
      weakIntegrand A w G (productTest ψ θ) z = -(f z * deriv θ z.2) + g z * θ z.2 := by
    rw [weakIntegrand, productTest_timeDerivative hψ hθ, productTest_spatialGradient hψ hθ,
      real_inner_smul_right]
    dsimp only [f, g]
    ring
  have htimeInt {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ) :
      Integrable (fun z => f z * deriv θ z.2) μ := by
    have hcont := hθ.continuous_deriv (by simp)
    obtain ⟨C, hC⟩ := hcθ.deriv.exists_bound_of_continuous hcont
    exact hfi.mul_bdd (hcont.comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun z => hC z.2)
  -- On the inner slab the auxiliary time cutoff is one, so its test supplies flux integrability.
  have hgi : Integrable g μV := by
    have hi := (hG.1.integrableTests (test η hη hcη hsη)).mono_measure
      (Measure.restrict_mono hVQ le_rfl)
    rw [← hμV] at hi
    have hηtime := (htimeInt hη hcη).mono_measure hμV_le
    apply (hi.add hηtime).congr
    filter_upwards [show ∀ᵐ z ∂μV, z ∈ V from hμV ▸
      ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
    change weakIntegrand A w G (productTest ψ η) z + f z * deriv η z.2 = g z
    have hηz : η z.2 = 1 := hηone.self_of_nhdsSet _ (Ioo_subset_Icc_self hz.2)
    rw [hexpand η hη, hηz, mul_one]
    abel
  let F : ℝ → ℝ := fun t => ∫ x, f (x,t) ∂μx
  let J : ℝ → ℝ := fun t => ∫ x, g (x,t) ∂μx
  let ψ₂m : MemLp ψ 2 μx := (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D
  let ψ₂ : ValueLp D := ψ₂m.toLp ψ
  let L : ℝ → ℝ := fun t => η t * inner ℝ (P (projIcc b T hbT.le t)) ψ₂
  have hL : Continuous L := hη.continuous.mul
    ((P.continuous.comp continuous_projIcc).inner continuous_const)
  have hcL : HasCompactSupport L := hcη.mul_right
  have hF0 : F =ᵐ[volume.restrict (Ioo α b)] 0 := by
    have h0 : ∀ᵐ z ∂μx.prod (volume.restrict (Ioo α b)), w z = 0 := by
      change ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo α b)), w z = 0
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ae_mono (Measure.restrict_mono (prod_mono Subset.rfl
        (Ioo_subset_Ioo haα.le le_rfl)) le_rfl) hzero
    filter_upwards [ae_spatial_sections h0] with t ht
    apply integral_eq_zero_of_ae
    filter_upwards [ht] with x hx
    simp only [f, hx, zero_mul, Pi.zero_apply]
  have hFL : F =ᵐ[volume.restrict (Ioo b β)] L := by
    have hslice : ∀ᵐ t ∂volume.restrict (Ioo b T),
        (fun x => h (x,t)) =ᵐ[μx] (P (projIcc b T hbT.le t) : Space n → ℝ) := by
      apply ae_timeMeasure_iff.mp
      filter_upwards [hslices] with t ht
      rw [show projIcc b T hbT.le t.val = Time.toClosed t from
        projIcc_of_mem hbT.le (Time.toClosed t).property]
      exact ht
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hβT.le) le_rfl) hslice,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hηt : η t = 1 := hηone.self_of_nhdsSet _ ⟨hαb.le.trans htI.1.le, htI.2.le⟩
    change (∫ x, w (x,t) * ψ x ∂μx) = η t * inner ℝ (P (projIcc b T hbT.le t)) ψ₂
    rw [hηt, one_mul, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht, ψ₂m.coeFn_toLp, ae_restrict_mem hD.measurableSet] with x hx hψx hxD
    rw [hpart (x,t) ⟨hxD, htI.1, htI.2.trans hβT⟩, hx, Real.inner_apply, hψx, mul_comm]
  have hscalar : ∀ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo α β → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      (∫ t in Ioo α β, F t * deriv θ t) ≤ ∫ t in Ioo α β, J t * θ t := by
    intro θ hθ hcθ hsθ hθ01
    let φ := test θ hθ hcθ hsθ
    have hφ₀ : ∀ z, 0 ≤ φ.val z := fun z => mul_nonneg (hψ₀ z.1) (hθ01 z.2).1
    have hsign := (hG.restrict (hD.prod isOpen_Ioo) hVQ).2 φ hφ₀
    change (∫ z in V, (0 : ℝ) * φ.val z) ≤
      ∫ z in V, weakIntegrand A w G (productTest ψ θ) z at hsign
    rw [← hμV] at hsign
    simp only [zero_mul, integral_zero, hexpand θ hθ] at hsign
    have hi := (htimeInt hθ hcθ).mono_measure hμV_le
    have hj : Integrable (fun z => g z * θ z.2) μV :=
      hgi.mul_bdd ((hθ.continuous.comp continuous_snd).aestronglyMeasurable)
        (ae_of_all _ fun z => by
          change |θ z.2| ≤ 1
          rw [abs_of_nonneg (hθ01 z.2).1]
          exact (hθ01 z.2).2)
    have hFub : (∫ z, f z * deriv θ z.2 ∂μV) = ∫ t in Ioo α β, F t * deriv θ t := by
      rw [integral_prod_symm _ hi]
      exact integral_congr_ae (ae_of_all _ fun t =>
        integral_mul_const (deriv θ t) (fun x => f (x,t)))
    have hJub : (∫ z, g z * θ z.2 ∂μV) = ∫ t in Ioo α β, J t * θ t := by
      rw [integral_prod_symm _ hj]
      exact integral_congr_ae (ae_of_all _ fun t =>
        integral_mul_const (θ t) (fun x => g (x,t)))
    have hiNeg : Integrable (fun z => -(f z * deriv θ z.2)) μV := hi.neg
    rw [integral_add hiNeg hj, integral_neg, hFub, hJub] at hsign
    linarith only [hsign]
  have hp := lower_poisson_scalar_trace hαb hbβ hfiV.integral_prod_right hgi.integral_prod_right
    hL hcL hF0 hFL hscalar
  have hLb : L b = ∫ x in D, (P (initialTime hbT)) x * ψ x := by
    have hηb : η b = 1 := hηone.self_of_nhdsSet _ ⟨hαb.le, hbβ.le⟩
    change η b * inner ℝ (P (projIcc b T hbT.le b)) ψ₂ = _
    rw [hηb, one_mul, show projIcc b T hbT.le b = initialTime hbT from
      projIcc_of_mem hbT.le (initialTime hbT).property, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ψ₂m.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, mul_comm]
  have hLnonpos : L =ᵐ[volume.restrict (Icc b β)] fun t => min (L t) 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hFL, ae_restrict_mem measurableSet_Ioo] with t ht htI
    apply (min_eq_left ?_).symm
    rw [← ht]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hz : (x,t) ∈ D ×ˢ Ioo b T := ⟨hx, htI.1, htI.2.trans hβT⟩
    exact mul_nonpos_of_nonpos_of_nonneg (hpart (x,t) hz ▸ hnonpos (x,t) hz) (hψ₀ x)
  have heq := Measure.eqOn_Icc_of_ae_eq volume hbβ.ne hLnonpos
    hL.continuousOn (hL.min continuous_const).continuousOn (left_mem_Icc.mpr hbβ.le)
  have hn := heq.trans_le (min_le_right (L b) 0)
  rw [← hLb]
  exact le_antisymm hn hp

/-- The bounded lower replacement on a zero strip has zero incoming
(L^2) trace for its nonpositive homogeneous part. -/
theorem lowerPoissonZeroIncoming (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (lo hi : Space n) (hbox : ∀ i, lo i < hi i)
    (a b T : ℝ) (hab : a < b) (hbT : b < T) (hfit : comparisonBox lo hi a T ⊆ U)
    (w h : Space n × ℝ → ℝ)
    (hw : Coefficient.IsSuperparabolic p A U (fun z => (w z : EReal)))
    (hbound : ∃ M : ℝ, ∀ z ∈ U, |w z| ≤ M)
    (hzero : ∀ᵐ z ∂volume.restrict (comparisonBox lo hi a b), w z = 0)
    (hpart : ∀ z ∈ comparisonBox lo hi b T, w z = h z)
    (hnonpos : ∀ z ∈ comparisonBox lo hi b T, h z ≤ 0)
    (hsol : Coefficient.IsParabolic p A (comparisonBox lo hi b T) h)
    (P : HPath (spatialBox lo hi) b T)
    (hslices : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
      IsIdentifiedSlice h P ⟨t.val, t.property.1.le, t.property.2.le⟩) :
    HasInitialTrace P hbT.le 0 := by
  have _ := hbox
  have _ := hsol
  let D := spatialBox lo hi
  have hD : IsOpen D := spatialBox_isOpen lo hi
  have hDb : Bornology.IsBounded D :=
    (spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  have hlocal : Internal.locallyBoundedValues U w := by
    obtain ⟨M, hM⟩ := hbound
    intro z _
    exact ⟨M, (show ∀ᶠ y in 𝓝[U] z, y ∈ U from self_mem_nhdsWithin).mono hM⟩
  have hwWeak := (locallyBoundedSuperparabolicWeak hn p hp ν Λ ν₁ A U hU w hlocal hw).restrict
    (hD.prod isOpen_Ioo) hfit
  let r := P (initialTime hbT)
  have hpair (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) (hψ₀ : ∀ x, 0 ≤ ψ x) :
      (∫ x in D, r x * ψ x) = 0 :=
    lower_poisson_pairing_trace hD hDb hab hbT hwWeak
      (hbound.imp fun _ hM z hz => hM z (hfit hz)) hzero hpart hnonpos P hslices ψ hψ hcψ hsψ hψ₀
  have hir (ψ : Space n → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
      Integrable (fun x => r x * ψ x) (spatialMeasure D) := by
    have hm : MemLp ψ 2 (spatialMeasure D) := (hψ.memLp_of_hasCompactSupport hcψ).restrict D
    exact (Lp.memLp r).integrable_mul hm
  have hlocalR : LocallyIntegrableOn (r : Space n → ℝ) D volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp r).locallyIntegrable (by norm_num))
  have hrZero := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocalR (fun ψ hψ hcψ hsψ => by
    obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone⟩ :=
      Analysis.Internal.exists_smooth_compact_cutoff hcψ.isCompact hD hsψ
    obtain ⟨C, hC⟩ := hcψ.exists_bound_of_continuous hψ.continuous
    let ζ : Space n → ℝ := fun x => |C| * χ x
    have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := contDiff_const.mul hχ
    have hcζ : HasCompactSupport ζ := hcχ.mul_left
    have hsζ : tsupport ζ ⊆ D := tsupport_mul_subset_right.trans hsχ
    have hζ₀ (x) : 0 ≤ ζ x := mul_nonneg (abs_nonneg _) (hχ01 x).1
    have hadd (x) : 0 ≤ ψ x + ζ x := by
      by_cases hx : x ∈ tsupport ψ
      · have hb := (abs_le.mp (show |ψ x| ≤ C from hC x)).1
        have hχx : χ x = 1 := hχone.self_of_nhdsSet x hx
        dsimp only [ζ]
        rw [hχx, mul_one]
        linarith only [hb, le_abs_self C]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_add]
        exact hζ₀ x
    have hsum := hpair (ψ + ζ) (hψ.add hζ) (hcψ.add hcζ)
      ((tsupport_add ψ ζ).trans (union_subset hsψ hsζ)) hadd
    have hζpair := hpair ζ hζ hcζ hsζ hζ₀
    simp only [Pi.add_apply, mul_add] at hsum
    rw [integral_add (hir ψ hψ.continuous hcψ) (hir ζ hζ.continuous hcζ), hζpair, add_zero] at hsum
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hsψ hm)), zero_smul])]
    simpa only [smul_eq_mul, mul_comm] using hsum)
  change r = 0
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae hrZero, ae_restrict_mem hD.measurableSet,
    Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hxD hz
  exact (hx hxD).trans hz.symm

open scoped ENNReal

open FunctionSpaces (DirichletSpace)
open FunctionSpaces.Evolution (ClosedTime timeSliceMeasure)
open Equation.LocalEnergy.Weak (cylinderMeasure)
open Equation.Internal.LocalEnergy.Weak (memLp_timeMeasure_iff)
open Equation.Internal.LocalEnergy.Weak.Trace
  (weakIdentity_of_supportedSmooth ofSupportedSmooth_scalar_ae ofSupportedSmooth_gradient_ae)

/-- The homogeneous equation and zero lateral profile give an identified energy
path whose squared norm is nonincreasing. -/
private theorem lower_poisson_energy_path (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (lo hi : Space n) {b T : ℝ} (hbT : b < T) (h : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n)
    (hsol : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (comparisonBox lo hi b T) h G 0)
    (hzeroLateral : HasZeroLateralProfileOn p (spatialBox_isOpen lo hi) (Ioo b T) h G)
    (Q : Time b T → ValueLp (spatialBox lo hi)) (hQ : MemLp Q ∞ (timeMeasure b T))
    (hQrep : ∀ᵐ t ∂timeMeasure b T, (fun x => h (x,t.val)) =ᵐ[spatialMeasure (spatialBox lo hi)] Q t) :
    ∃ P : HPath (spatialBox lo hi) b T,
      (∀ᵐ t ∂timeMeasure b T, IsIdentifiedSlice h P (Time.toClosed t)) ∧
      ∀ s t : ClosedTime b T, s.val ≤ t.val → ‖P t‖ ≤ ‖P s‖ := by
  let D := spatialBox lo hi
  have hD : IsOpen D := spatialBox_isOpen lo hi
  have hDb : Bornology.IsBounded D :=
    (spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  let he := (IsWienerExponent.singular_threshold_and_energy hn p hp).2
  let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
    (hn := hn) (p := p) (ho := hD) (hb := hDb) he
  let e := DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := hD) (hb := hDb)
  obtain ⟨w, hw, hrep⟩ := hzeroLateral
  let Z (t : Time b T) := e.symm (w t.val)
  have hZ : MemLp Z p.q (timeMeasure b T) :=
    e.symm.toContinuousLinearMap.comp_memLp' (memLp_timeMeasure_iff.mpr hw)
  have hjQ : (fun t => j (Z t)) =ᵐ[timeMeasure b T] Q := by
    filter_upwards [ae_timeMeasure_iff.mpr hrep, hQrep] with t ht hs
    exact Lp.ext (((DirichletSpace.toValueLp_ae he (Z t)).trans ht.1).trans hs)
  have hμ : cylinderMeasure D b T = volume.restrict (comparisonBox lo hi b T) :=
    Measure.prod_restrict D (Ioo b T)
  have hGmeas : AEStronglyMeasurable G (cylinderMeasure D b T) :=
    hμ.symm ▸ hsol.1.rawEnergy.2.1
  -- The lateral profile gives global integrability of the gradient in the weak equation.
  let grad : SobolevZero p hD →L[ℝ] Lp (HilbertVec n) p.q (spatialMeasure D) :=
    (WithLp.sndL p.q ℝ _ _).comp (FunctionSpaces.zeroTraceGraph p hD).subtypeL
  have hGLp : MemLp G p.q (cylinderMeasure D b T) := by
    have hnorm := Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne hGmeas
      (fun t => grad (w t)) (hrep.mono fun _ ht => ht.2)
    exact ⟨hGmeas, hnorm ▸ (grad.comp_memLp' hw).2⟩
  have hflux := memLp_flux p (ν := ν) (Λ := Λ) A (hμ ▸ Measure.restrict_le_self) hGLp
  obtain ⟨d, hd, hdraw⟩ := exists_source_flux_dual (hn := hn) (ho := hD) (hb := hDb)
    (f := 0) hflux MemLp.zero
  have hder : Internal.HasEnergyDerivative j Q d := by
    apply weakIdentity_of_supportedSmooth he hQ hd
    intro ψ hψ hcψ hsψ η hη hcη hsη
    let v := DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := hD) (hb := hDb) ψ hψ hcψ hsψ
    have hval : (j v : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
      (DirichletSpace.toValueLp_ae he v).trans (ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ)
    have hgrad : (v.gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        smoothSpatialGradient ψ := ofSupportedSmooth_gradient_ae ψ hψ hcψ hsψ
    have hleft : (∫ t, inner ℝ (Q t) (j v) * deriv η t.val ∂timeMeasure b T) =
        ∫ t : Time b T, (∫ x, h (x,t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
          ∂timeMeasure b T := by
      apply integral_congr_ae
      filter_upwards [hQrep] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht, hval] with x hx hv
      change h (x,t.val) = Q t x at hx
      simp only [← hx, hv, Real.inner_apply, mul_comm]
    have hright : (∫ t, d t v * η t.val ∂timeMeasure b T) =
        ∫ t : Time b T, ((∫ x, (0 : Space n × ℝ → ℝ) (x,t.val) * ψ x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (smoothSpatialGradient ψ x)
            ∂spatialMeasure D)) * η t.val ∂timeMeasure b T := by
      apply integral_congr_ae
      filter_upwards [hdraw] with t ht
      rw [ht v, integral_congr_ae
        (hgrad.mono fun x hx => congrArg (inner ℝ (A (x,t.val) (G (x,t.val)))) hx)]
      simp only [Pi.zero_apply, zero_mul, integral_zero]
    change (∫ t, inner ℝ (Q t) (j v) * deriv η t.val ∂timeMeasure b T) =
      -(∫ t, d t v * η t.val ∂timeMeasure b T)
    rw [hleft, hright]
    exact hsol.integral_tensor_identity (ν := ν) (Λ := Λ) ψ hψ hcψ hsψ η hη hcη hsη
  have hH : MemLp (fun t => j (Z t)) ∞ (timeMeasure b T) := hQ.ae_eq hjQ.symm
  have hweak : Internal.HasEnergyDerivative j (fun t => j (Z t)) d := by
    intro v η hη hcη hsη
    rw [← hder v η hη hcη hsη]
    exact integral_congr_ae (hjQ.mono fun t ht =>
      congrArg (fun y : ValueLp D => inner ℝ y (j v) * deriv η t.val) ht)
  obtain ⟨P, ⟨hP, henergy⟩, _⟩ := Internal.existsUnique_fullEnergyPath j
    (DirichletSpace.toValueLp_injective he) (DirichletSpace.denseRange_toValueContinuousLinearMap he)
    p b T hbT Z d hZ hd hH hweak
  -- On each identified slice, the negative dual pairing is the coercive flux work.
  have hν := IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hcoerc : ∀ᵐ z ∂cylinderMeasure D b T, 0 ≤ inner ℝ (A z (G z)) (G z) := by
    rw [hμ]
    filter_upwards [ae_mono Measure.restrict_le_self
      (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
    exact (mul_nonneg hν.le (Real.rpow_nonneg (norm_nonneg _) _)).trans (hz (G z))
  have hsign : ∀ᵐ t ∂timeMeasure b T, d t (Z t) ≤ 0 := by
    filter_upwards [hdraw, ae_timeMeasure_iff.mpr hrep,
      ae_timeMeasure_iff.mpr (ae_spatial_sections hcoerc)] with t ht hwt hpos
    rw [ht (Z t)]
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub, neg_nonpos]
    apply integral_nonneg_of_ae
    filter_upwards [hwt.2, hpos] with x hx hnonneg
    change 0 ≤ inner ℝ (A (x,t.val) (G (x,t.val))) ((w t.val).val.snd x)
    rwa [hx]
  refine ⟨P, ?_, ?_⟩
  · filter_upwards [hQrep, hjQ.symm.trans hP] with t ht hPQt
    exact ht.trans (congrArg (fun r : ValueLp D => (r : Space n → ℝ)) hPQt).eventuallyEq
  · intro s t hst
    have hE := henergy s t hst
    have hint : (∫ τ, d τ (Z τ) ∂timeSliceMeasure s t) ≤ 0 :=
      integral_nonpos_of_ae (ae_restrict_of_ae hsign)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [hE, hint])

/-- A homogeneous lower lift with zero lateral profile and zero incoming trace
vanishes through its terminal slice. -/
theorem lowerPoissonZeroEnergy (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (lo hi : Space n) (hbox : ∀ i, lo i < hi i) (b T c : ℝ) (hbT : b < T) (hTc : T < c)
    (h : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hsol : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (comparisonBox lo hi b T) h G 0)
    (hzeroLateral : HasZeroLateralProfileOn p (Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      (Ioo b T) h G)
    (hcont : ContinuousOn h (comparisonBox lo hi b c)) (P : HPath (spatialBox lo hi) b T)
    (hslices : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
      IsIdentifiedSlice h P ⟨t.val, t.property.1.le, t.property.2.le⟩)
    (hinitial : HasInitialTrace P hbT.le 0) : ∀ z ∈ spatialBox lo hi ×ˢ Ioc b T, h z = 0 := by
  have _ := hbox
  let D := spatialBox lo hi
  have hD : IsOpen D := spatialBox_isOpen lo hi
  obtain ⟨R, hR, hnorm⟩ := lower_poisson_energy_path hn p hp ν Λ ν₁ A lo hi hbT h G hsol
    hzeroLateral P.interior (P.memLp_interior ∞) hslices
  have hRP : R = P :=
    FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbT R P (by
      filter_upwards [hR, hslices] with t ht hs
      exact Lp.ext (ht.symm.trans hs))
  have hP0 (t : ClosedTime b T) : P t = 0 := by
    have hle := hnorm (initialTime hbT) t t.property.1
    rw [hRP, show P (initialTime hbT) = 0 from hinitial, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hμ : cylinderMeasure D b T = volume.restrict (comparisonBox lo hi b T) :=
    Measure.prod_restrict D (Ioo b T)
  have hsec : ∀ᵐ t ∂timeMeasure b T, (fun x => h (x,t.val)) =ᵐ[spatialMeasure D] 0 := by
    filter_upwards [hslices] with t ht
    exact ht.trans (hP0 _ ▸ Lp.coeFn_zero ℝ 2 (spatialMeasure D))
  have hae : h =ᵐ[volume.restrict (comparisonBox lo hi b T)] 0 := by
    rw [← hμ]
    have hmeas : AEStronglyMeasurable h (cylinderMeasure D b T) := hμ.symm ▸ hsol.1.rawEnergy.1
    exact FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hmeas aestronglyMeasurable_zero (ae_timeMeasure_iff.mp hsec)
  have hsub : comparisonBox lo hi b T ⊆ comparisonBox lo hi b c :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hTc⟩
  have hpoint := Measure.eqOn_open_of_ae_eq hae (hD.prod isOpen_Ioo)
    (hcont.mono hsub) continuousOn_const
  have hhalf : spatialBox lo hi ×ˢ Ioc b T ⊆ comparisonBox lo hi b c :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans_lt hTc⟩
  apply hpoint.of_subset_closure (hcont.mono hhalf) continuousOn_const
    (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.le⟩)
  intro z hz
  rw [comparisonBox_closure lo hi hbT]
  exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2⟩

-- These spatial profile lemmas do not depend on the coefficient field.
open private coordinateBox_zeroTrace_profile_of_collar zeroTraceProfile_of_ae_graph
  from PParabolic.Perron.Capacity.SuperparabolicPointwiseCanonical

/-- The extension across the zero collar gives a zero-trace profile for the
physical gradient of the homogeneous solution. -/
private theorem lower_poisson_collar_profile (p : Exponent) (A : StructureOperator n)
    {D : Set (Space n)} (hD : IsOpen D) (hDc : IsCompact (closure D))
    (lo hi : Space n) (hbox : ∀ i, lo i < hi i) (hKD : closure (spatialBox lo hi) ⊆ D)
    {b T : ℝ} (hbT : b < T) {V : Set (Space n × ℝ)} (hfit : closure D ×ˢ Icc b T ⊆ V)
    {w h : Space n × ℝ → ℝ} {F G : Space n × ℝ → HilbertVec n}
    (hw : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A V w F)
    (hsol : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (comparisonBox lo hi b T) h G)
    (hpart : EqOn w h (comparisonBox lo hi b T))
    (hcollar : ∀ᵐ z ∂cylinderMeasure D b T, z.1 ∉ closure (spatialBox lo hi) → w z = 0) :
    HasZeroLateralProfileOn p (spatialBox_isOpen lo hi) (Ioo b T) h G := by
  let B := spatialBox lo hi
  have hB : IsOpen B := spatialBox_isOpen lo hi
  have hBD : B ⊆ D := subset_closure.trans hKD
  have hBox : IsOpen (comparisonBox lo hi b T) := hB.prod isOpen_Ioo
  have hμ : cylinderMeasure B b T = volume.restrict (comparisonBox lo hi b T) :=
    Measure.prod_restrict B (Ioo b T)
  have he := hw.1.rawEnergy.2.2 D hD hDc b T hbT hfit
  have hWh : w =ᵐ[cylinderMeasure B b T] h := by
    rw [hμ]
    exact (ae_restrict_mem hBox.measurableSet).mono fun z hz => hpart hz
  have hsub : comparisonBox lo hi b T ⊆ V := fun z hz =>
    hfit ⟨subset_closure (hKD (subset_closure hz.1)), Ioo_subset_Icc_self hz.2⟩
  have hcoh : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (comparisonBox lo hi b T) h F := by
    refine ⟨hw.1.coherent.1.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
    intro E hE s t hst hc hEV
    have hl := hw.1.coherent.2 E hE s t hst hc (hEV.trans hsub)
    have hle : cylinderMeasure E s t ≤ cylinderMeasure B b T := by
      rw [hμ, show cylinderMeasure E s t = volume.restrict (spaceTimeCylinder E s t) from
        Measure.prod_restrict E (Ioo s t)]
      exact Measure.restrict_mono (subset_closure.trans hEV) le_rfl
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae hl (ae_mono hle hWh) EventuallyEq.rfl
  have hFG : F =ᵐ[cylinderMeasure B b T] G :=
    hμ.symm ▸ (hsol.1.gradient_ae_eq hcoh).symm
  obtain ⟨z, hz, hzid⟩ := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
    hD (hDc.isBounded.subset subset_closure) he
  have hzero : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂spatialMeasure D,
      x ∉ closure B → (z t).val.fst x = 0 := by
    filter_upwards [ae_spatial_sections hcollar, hzid] with t ht hzt
    filter_upwards [ht, hzt.1] with x hx hxe hxB
    exact hxe.trans (hx hxB)
  obtain ⟨Z, hZ, hZgraph, hZval, hZgrad⟩ :=
    coordinateBox_zeroTrace_profile_of_collar (volume.restrict (Ioo b T)) p lo hi hbox
      hD hKD z hz hzero
  obtain ⟨W, hW, hWid⟩ := zeroTraceProfile_of_ae_graph
    (volume.restrict (Ioo b T)) p hB Z hZ hZgraph
  refine ⟨W, hW, ?_⟩
  filter_upwards [hWid, hzid, ae_spatial_sections hWh, ae_spatial_sections hFG]
    with t ht hzt hwh hfg
  rw [ht]
  have hval : ((z t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure B] fun x => w (x,t) :=
    ae_mono (Measure.restrict_mono hBD le_rfl) hzt.1
  have hgrad : ((z t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure B] fun x => F (x,t) :=
    ae_mono (Measure.restrict_mono hBD le_rfl) hzt.2
  exact ⟨(hZval t).trans (hval.trans hwh), (hZgrad t).trans (hgrad.trans hfg)⟩

/-- A uniformly bounded value has a uniformly bounded family of pivot slices. -/
private theorem lower_poisson_bounded_slices (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {D : Set (Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {b T : ℝ} {h : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (hlat : HasZeroLateralProfileOn p hD (Ioo b T) h G)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ z ∂cylinderMeasure D b T, |h z| ≤ M) :
    ∃ Q : Time b T → ValueLp D, MemLp Q ∞ (timeMeasure b T) ∧
      ∀ᵐ t ∂timeMeasure b T, (fun x => h (x,t.val)) =ᵐ[spatialMeasure D] Q t := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let he := (IsWienerExponent.singular_threshold_and_energy hn p hp).2
  let j := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
    (hn := hn) (p := p) (ho := hD) (hb := hDb) he
  let e := DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := hD) (hb := hDb)
  obtain ⟨w, hw, hwid⟩ := hlat
  let Q (t : ℝ) : ValueLp D := j (e.symm (w t))
  have hQm : AEStronglyMeasurable Q (volume.restrict (Ioo b T)) :=
    (j.comp e.symm.toContinuousLinearMap).continuous.comp_aestronglyMeasurable hw.1
  have hQid : ∀ᵐ t ∂volume.restrict (Ioo b T), (Q t : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => h (x,t) := hwid.mono fun t ht =>
    (DirichletSpace.toValueLp_ae he (e.symm (w t))).trans ht.1
  have hQbound : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ‖Q t‖ ≤ (measureUnivNNReal (spatialMeasure D) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * M := by
    filter_upwards [hQid, ae_spatial_sections hbound] with t ht hMt
    apply Lp.norm_le_of_ae_bound hM
    filter_upwards [ht, hMt] with x hx hMx
    simpa only [hx, Real.norm_eq_abs] using hMx
  exact ⟨fun t => Q t.val, (memLp_timeMeasure_iff (b := b) (T := T)).mpr
    (MemLp.of_bound hQm _ hQbound), ae_timeMeasure_iff.mpr (hQid.mono fun _ ht => ht.symm)⟩

/-- The lower Poisson replacement removes exceptional values
of a nonpositive, almost-everywhere zero superparabolic function through the top. -/
theorem superparabolicNullRigidity (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (U : Set (Space n × ℝ))
    (hU : IsOpen U) (lo hi : Space n) (hbox : ∀ i, lo i < hi i) (a T δ : ℝ)
    (haT : a < T) (hδ : 0 < δ) (hfit : closure (comparisonBox lo hi a (T + δ)) ⊆ U)
    (v : (Space n × ℝ) → ℝ) (hv : Coefficient.IsSuperparabolic p A U (fun z => (v z : EReal)))
    (hbound : ∃ M : ℝ, ∀ z ∈ U, |v z| ≤ M)
    (hle : ∀ z ∈ comparisonBox lo hi a (T + δ), v z ≤ 0)
    (hae : ∀ᵐ z ∂volume.restrict (comparisonBox lo hi a T), v z = 0) :
    ∀ z ∈ spatialBox lo hi ×ˢ Ioc a T, v z = 0 := by
  intro q hq
  let D := spatialBox lo hi
  let l : Space n := fun i => (lo i + q.1 i) / 2
  let r : Space n := fun i => (q.1 i + hi i) / 2
  let B := spatialBox l r
  let b := (a + q.2) / 2
  let d := T + δ
  have hTd : T < d := lt_add_of_pos_right _ hδ
  have had : a < d := haT.trans hTd
  have hab : a < b := left_lt_add_div_two.mpr hq.2.1
  have hbq : b < q.2 := add_div_two_lt_right.mpr hq.2.1
  have hbT : b < T := hbq.trans_le hq.2.2
  have hbd : b < d := hbT.trans hTd
  have hqB : q.1 ∈ B := fun i =>
    ⟨add_div_two_lt_right.mpr (hq.1 i).1, left_lt_add_div_two.mpr (hq.1 i).2⟩
  have hlr (i : Fin n) : l i < r i := by
    dsimp [l, r]
    linarith only [hbox i]
  have hKD : closure B ⊆ D := by
    intro x hx i
    have hxi := Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds l r hx i
    exact ⟨(left_lt_add_div_two.mpr (hq.1 i).1).trans_le hxi.1,
      hxi.2.trans_lt (add_div_two_lt_right.mpr (hq.1 i).2)⟩
  have hBD : B ⊆ D := subset_closure.trans hKD
  have hD : IsOpen D := spatialBox_isOpen lo hi
  have hB : IsOpen B := spatialBox_isOpen l r
  have hsmallfit : closure (comparisonBox l r b d) ⊆ U := by
    apply Subset.trans _ hfit
    rw [comparisonBox_closure l r hbd, comparisonBox_closure lo hi had]
    exact prod_mono (hKD.trans subset_closure) (Icc_subset_Icc hab.le le_rfl)
  obtain ⟨c, w, h, hdc, _hfitc, hpar, hw, hwbound, hwle, hwactive, hwinactive⟩ :=
    lowerPoissonModification hn p hp ν Λ ν₁ A U hU l r hlr b d hbd hsmallfit v hv hbound
  have hUouter : D ×ˢ Ioo a d ⊆ U := subset_closure.trans hfit
  have hUV : comparisonBox lo hi a T ⊆ U :=
    (prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl hTd.le)).trans hUouter
  have hUC : closure D ×ˢ Icc b T ⊆ U := by
    apply Subset.trans _ hfit
    rw [comparisonBox_closure lo hi had]
    exact prod_mono Subset.rfl (Icc_subset_Icc hab.le hTd.le)
  have hsub : comparisonBox l r b T ⊆ comparisonBox l r b c :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans (hTd.trans hdc)⟩
  have hpart : EqOn w h (comparisonBox l r b T) :=
    fun z hz => hwactive z ⟨hz.1, hz.2.1, hz.2.2.le.trans hTd.le⟩
  have hnonpos (z) (hz : z ∈ comparisonBox l r b T) : h z ≤ 0 := by
    have hzD : z ∈ D ×ˢ Ioo a d := ⟨hBD hz.1, hab.trans hz.2.1, hz.2.2.trans hTd⟩
    exact (hpart hz ▸ hwle z (hUouter hzD)).trans (hle z hzD)
  obtain ⟨G, hG⟩ := hpar.2.restrict (hB.prod isOpen_Ioo) hsub
  have hstripfit : comparisonBox l r a T ⊆ U := fun z hz => hUV ⟨hBD hz.1, hz.2⟩
  have hstrip : ∀ᵐ z ∂volume.restrict (comparisonBox l r a b), w z = 0 := by
    have hstripSub : comparisonBox l r a b ⊆ comparisonBox lo hi a T :=
      fun z hz => ⟨hBD hz.1, hz.2.1, hz.2.2.trans hbT⟩
    filter_upwards [ae_mono (Measure.restrict_mono hstripSub le_rfl) hae,
      ae_restrict_mem (hB.prod isOpen_Ioo).measurableSet] with z hz hzI
    exact (hwinactive z ⟨hUV (hstripSub hzI), fun hzB => hzI.2.2.not_ge hzB.2.1.le⟩).trans hz
  have hcollar : ∀ᵐ z ∂cylinderMeasure D b T, z.1 ∉ closure B → w z = 0 := by
    rw [show cylinderMeasure D b T = volume.restrict (D ×ˢ Ioo b T) from
      Measure.prod_restrict D (Ioo b T)]
    have hcollarSub : D ×ˢ Ioo b T ⊆ comparisonBox lo hi a T :=
      prod_mono Subset.rfl (Ioo_subset_Ioo hab.le le_rfl)
    filter_upwards [ae_mono (Measure.restrict_mono hcollarSub le_rfl) hae,
      ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz hzI hzB
    exact (hwinactive z ⟨hUV (hcollarSub hzI), fun hm => hzB (subset_closure hm.1)⟩).trans hz
  obtain ⟨M, hM⟩ := hwbound
  have hwlocal : Internal.locallyBoundedValues U w := fun z _ =>
    ⟨M, (show ∀ᶠ y in 𝓝[U] z, y ∈ U from self_mem_nhdsWithin).mono hM⟩
  obtain ⟨F, hF⟩ := locallyBoundedSuperparabolicWeak hn p hp ν Λ ν₁ A U hU w hwlocal hw
  have hlat := lower_poisson_collar_profile p A hD (spatialBox_closure_isCompact lo hi)
    l r hlr hKD hbT hUC hF hG hpart hcollar
  have hμ : cylinderMeasure B b T = volume.restrict (comparisonBox l r b T) :=
    Measure.prod_restrict B (Ioo b T)
  have hhbound : ∀ᵐ z ∂cylinderMeasure B b T, |h z| ≤ |M| := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (hB.prod isOpen_Ioo).measurableSet] with z hz
    exact (hpart hz ▸ hM z (hUV ⟨hBD hz.1, hab.trans hz.2.1, hz.2.2⟩)).trans (le_abs_self M)
  obtain ⟨Q, hQ, hQrep⟩ := lower_poisson_bounded_slices hn p hp hB
    ((spatialBox_closure_isCompact l r).isBounded.subset subset_closure)
    hlat (abs_nonneg M) hhbound
  obtain ⟨P, hP, _⟩ := lower_poisson_energy_path hn p hp ν Λ ν₁ A l r hbT h G hG hlat Q hQ hQrep
  have hinitial := lowerPoissonZeroIncoming hn p hp ν Λ ν₁ A U hU l r hlr a b T
    hab hbT hstripfit w h hw ⟨M, hM⟩ hstrip (fun _ hz => hpart hz) hnonpos
    ⟨hpar.1.mono hsub, ⟨G, hG⟩⟩ P hP
  have htop := lowerPoissonZeroEnergy hn p hp ν Λ ν₁ A l r hlr b T c hbT (hTd.trans hdc)
    h G hG hlat hpar.1 P hP hinitial
  have hwq : w q = 0 := (hwactive q ⟨hqB, hbq, hq.2.2.trans hTd.le⟩).trans
    (htop q ⟨hqB, hbq, hq.2.2⟩)
  have hqd : q ∈ comparisonBox lo hi a d := ⟨hq.1, hq.2.1, hq.2.2.trans_lt hTd⟩
  exact le_antisymm (hle q hqd) (hwq ▸ hwle q (hUouter hqd))

open Coefficient.Internal (locallyBoundedValues)
open private exists_centered_comparisonBox_closure_subset_ball from
  PParabolic.Perron.Capacity.SuperparabolicPointwiseCanonical

/-- A locally bounded superparabolic function agrees pointwise
with its full essential lower-limit representative. -/
theorem pointwiseCanonical (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : (Space n × ℝ) → ℝ) (hb : locallyBoundedValues U u)
    (hu : Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal))) :
    ∀ z : U, (u z.val : EReal) = essLiminf U u z := by
  intro z
  obtain ⟨M, hM⟩ := hb z.val z.property
  rw [hU.nhdsWithin_eq z.property] at hM
  let S : Set (Space n × ℝ) := {y | |u y| ≤ M}
  have hS : S ∈ 𝓝 z.val := hM
  have hreal := Perron.Internal.Capacity.real_lowerSemicontinuousOn_of_ereal U u hu.2.1
  obtain ⟨l, hl, hlow, hhigh⟩ :=
    Regularity.Internal.LocalEnergy.Singular.Lower.canonical_easy_sandwich U hU u z hreal
      ⟨S, M, hS, fun _ hy => hy.1⟩
  refine le_antisymm hlow (hhigh.trans (EReal.coe_le_coe_iff.mpr ?_))
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  have hcl : (c : EReal) < pastEssLiminf U u z := hl.symm ▸ EReal.coe_lt_coe_iff.mpr hc
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hcl
  obtain ⟨hN, hess⟩ := lt_iSup_iff.mp hN
  let Past : Set (Space n × ℝ) := {y | y.2 < z.val.2}
  have hPast : ∀ᵐ y ∂(volume.restrict U).restrict (N ∩ Past), c < u y :=
    (ae_lt_of_lt_essInf hess).mono fun _ hy => EReal.coe_lt_coe_iff.mp hy
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hS hN) (hU.mem_nhds z.property))
  let V := Metric.ball z.val r
  have hV : IsOpen V := Metric.isOpen_ball
  have hVU : V ⊆ U := fun _ hy => (hrsub hy).2
  obtain ⟨lo, hi, a, b, hcenter, ha, hbtop, hfit⟩ :=
    exists_centered_comparisonBox_closure_subset_ball z.val hr
  let T := z.val.2
  let δ := b - T
  have hδ : 0 < δ := sub_pos.mpr hbtop
  have htop : T + δ = b := add_sub_cancel _ _
  have hfit' : closure (comparisonBox lo hi a (T + δ)) ⊆ V := htop.symm ▸ hfit
  have hback : comparisonBox lo hi a T ⊆ V := by
    intro y hy
    exact hfit (subset_closure ⟨hy.1, hy.2.1, hy.2.2.trans hbtop⟩)
  have hbackPast : comparisonBox lo hi a T ⊆ N ∩ Past :=
    fun y hy => ⟨(hrsub (hback hy)).1.2, hy.2.2⟩
  have hmeas : volume.restrict (comparisonBox lo hi a T) ≤
      (volume.restrict U).restrict (N ∩ Past) := by
    rw [← Measure.restrict_restrict_of_subset (hback.trans hVU)]
    exact Measure.restrict_mono hbackPast le_rfl
  have hAE : ∀ᵐ y ∂volume.restrict (comparisonBox lo hi a T), c < u y := ae_mono hmeas hPast
  let v : Space n × ℝ → ℝ := fun y => min (u y) c - c
  have hcSuper := (realConstants hn p hp ν Λ ν₁ A V hV c).2.1
  have hcoe : ∀ y, (↑(min (u y) c) : EReal) = min (u y : EReal) (c : EReal) :=
    fun y => (show Monotone (fun x : ℝ => (x : EReal)) from
      fun _ _ h => EReal.coe_le_coe_iff.mpr h).map_min
  have hmin : Coefficient.IsSuperparabolic p A V (fun y => (↑(min (u y) c) : EReal)) := by
    simpa only [hcoe] using (hu.restrict hV hVU).min hcSuper
  have hv : Coefficient.IsSuperparabolic p A V (fun y => (v y : EReal)) := by
    simpa only [v, sub_eq_add_neg, EReal.coe_add] using
      (constantShift p A V hV (fun y => min (u y) c)
        (fun y => (↑(min (u y) c) : EReal)) (-c)).2.2.2.1.mp hmin
  have hvbound : ∃ K : ℝ, ∀ y ∈ V, |v y| ≤ K := by
    refine ⟨|M| + |c|, fun y hy => ?_⟩
    have hyM : |u y| ≤ M := (hrsub hy).1.1
    change |min (u y) c - c| ≤ |M| + |c|
    rcases le_total (u y) c with h | h
    · rw [min_eq_left h]
      exact (abs_sub (u y) c).trans (add_le_add (hyM.trans (le_abs_self M)) le_rfl)
    · rw [min_eq_right h, sub_self, abs_zero]
      exact add_nonneg (abs_nonneg M) (abs_nonneg c)
  have hvzero : ∀ᵐ y ∂volume.restrict (comparisonBox lo hi a T), v y = 0 :=
    hAE.mono fun y hy => by
      change min (u y) c - c = 0
      rw [min_eq_right hy.le, sub_self]
  have hpoint := superparabolicNullRigidity hn p hp ν Λ ν₁ A V hV lo hi
    (fun i => (hcenter i).1.trans (hcenter i).2) a T δ ha hδ hfit' v hv hvbound
    (fun _ _ => sub_nonpos.mpr (min_le_right _ _)) hvzero z.val ⟨hcenter, ha, le_rfl⟩
  exact min_eq_right_iff.mp (sub_eq_zero.mp hpoint)

/-- `eq:past-representative`. A locally bounded superparabolic function agrees
pointwise with its backward essential lower-limit representative. -/
theorem pastRepresentative (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : (Space n × ℝ) → ℝ) (hb : locallyBoundedValues U u)
    (hu : Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal))) :
    ∀ z : U, (u z.val : EReal) = pastEssLiminf U u z := by
  have hweak := locallyBoundedSuperparabolicWeak hn p hp ν Λ ν₁ A U hU u hb hu
  intro z
  exact (pointwiseCanonical hn p hp ν Λ ν₁ A U hU u hb hu z).trans
    (liaoCanonicalBackward p ν Λ A U hU u hb hweak z)

end PParabolic.Coefficient.Internal
