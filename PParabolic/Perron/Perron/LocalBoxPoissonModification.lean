/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Resolutivity.Perron.ContinuousLocalComparison
public import PParabolic.Perron.Perron.EnvelopeTranslation
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.Supersolutions.ConstantFutureExtension
public import PParabolic.Regularity.Singular.GoodBottomComparisonSource
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section
namespace Wiener.Resolutivity.Perron
open Set MeasureTheory Filter Wiener Comparison LocalEnergy.Weak
open scoped Topology ENNReal

/-- The literal replacement on the open slab and its terminal face. -/
@[expose] def _root_.PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement {n : ℕ}
    (lo hi : PParabolic.Space n) (a b : ℝ) (h u : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Space n × ℝ → ℝ := by
  classical
  exact fun z => if z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc a b then h z else u z

private theorem dp11_box_open {n : ℕ} (lo hi : PParabolic.Space n) (s t : ℝ) :
    IsOpen (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) :=
  (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo

private theorem dp11_closure_point_before_top_is_boundary {n : ℕ}
    (lo hi : PParabolic.Space n) (s t : ℝ) (_hlohi : ∀ i, lo i < hi i) (hst : s < t)
    (z : PParabolic.Space n × ℝ) (hzcl : z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t))
    (hznot : z ∉ PParabolic.Analysis.Comparison.comparisonBox lo hi s t) (hzt : z.2 < t) :
    z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst] at hzcl
  rcases z with ⟨x,τ⟩
  rcases hzcl with ⟨hxcl,⟨hsτ,hτt⟩⟩
  by_cases hxin : x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi
  · have hτeq : τ = s := le_antisymm (le_of_not_gt (by
      intro hτ
      apply hznot
      exact ⟨hxin,hτ,hzt⟩)) hsτ
    exact Or.inl ⟨hxcl, by simp [hτeq]⟩
  · apply Or.inr
    rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi).frontier_eq]
    exact ⟨⟨hxcl,hxin⟩,hsτ,hτt⟩

private theorem dp11_boundary_subset_closure_box {n : ℕ}
    (lo hi : PParabolic.Space n) (s t : ℝ) (hst : s < t)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t) :
    z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi hst]
  rcases hz with hbot | hside
  · exact ⟨hbot.1, by rw [hbot.2]; exact ⟨le_rfl,hst.le⟩⟩
  · exact ⟨frontier_subset_closure hside.1,hside.2⟩

private theorem dp11_intersection_frontier {n : ℕ}
    (rlo rhi blo bhi : PParabolic.Space n) (rs rt a b : ℝ)
    (hr : ∀ i, rlo i < rhi i) (hb : ∀ i, blo i < bhi i)
    (hrs : rs < rt) (hab : a < b)
    (R : Set (PParabolic.Space n × ℝ)) (_hR : R = PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt)
    (Q : Set (PParabolic.Space n × ℝ)) (_hQ : Q = PParabolic.Analysis.Comparison.comparisonBox blo bhi a b)
    (O : Set (PParabolic.Space n × ℝ)) (hO : O = R ∩ Q) (hOo : IsOpen O)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ frontier O) (hzt : z.2 < min rt b) :
    z ∈ PParabolic.Analysis.Comparison.comparisonBoundary rlo rhi rs rt ∨
      z ∈ PParabolic.Analysis.Comparison.comparisonBoundary blo bhi a b := by
  rw [hOo.frontier_eq] at hz
  have hzcl : z ∈ closure O := hz.1
  have hznot : z ∉ O := hz.2
  have hzRcl : z ∈ closure R := closure_mono (by rw [hO]; exact inter_subset_left) hzcl
  have hzQcl : z ∈ closure Q := closure_mono (by rw [hO]; exact inter_subset_right) hzcl
  have hztR : z.2 < rt := hzt.trans_le (min_le_left _ _)
  have hztQ : z.2 < b := hzt.trans_le (min_le_right _ _)
  by_cases hzR : z ∈ R
  · have hzQ : z ∉ Q := by
      intro hzQ
      exact hznot (by rw [hO]; exact ⟨hzR,hzQ⟩)
    right
    rw [_hQ] at hzQcl hzQ
    exact dp11_closure_point_before_top_is_boundary blo bhi a b hb hab z hzQcl hzQ hztQ
  · left
    rw [_hR] at hzRcl hzR
    exact dp11_closure_point_before_top_is_boundary rlo rhi rs rt hr hrs z hzRcl hzR hztR

private theorem dp11_pParabolic_add_const {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D a b) u) (c : ℝ) :
    PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D a b) (fun z => u z + c) := by
  rcases hu with ⟨huC,huW⟩
  rcases huW with ⟨huLocal,G,hG,hEq⟩
  let u' : PParabolic.Space n × ℝ → ℝ := fun z => u z+c
  have hLocal' : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.spaceTimeCylinder D a b) u' := by
    refine ⟨huLocal.1.add aestronglyMeasurable_const,?_⟩
    intro E hE s t hst hcompact hsub
    have hEbdd : Bornology.IsBounded E :=
      PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hst hcompact
    have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E s t u' G :=
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded hEbdd (hG.2 E hE s t hst hcompact hsub) c
    exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p hE hEbdd s t u'
      henergy.value_memLp.aestronglyMeasurable).mpr ⟨G,henergy⟩
  have hG' : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u' G := by
    refine ⟨hG.1,?_⟩
    intro E hE s t hst hcompact hsub
    have hEbdd : Bornology.IsBounded E :=
      PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hst hcompact
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded hEbdd (hG.2 E hE s t hst hcompact hsub) c
  have hEq' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b),
      (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y) = 0 := by
    intro φ
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      rfl
    have hEqMeasure :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
      rw [hmeasure]
      exact hEq φ
    have hEqShift :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const]
      exact hEqMeasure
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y
      ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) = 0
    rw [← hmeasure]
    exact hEqShift
  exact ⟨huC.add continuousOn_const,hLocal',G,hG',hEq'⟩

private theorem dp11_weakSub_of_solution {n : ℕ} {p : PParabolic.Exponent}
    {V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p V u) : PParabolic.IsWeakSubsolution p V u := by
  rcases hu with ⟨hlocal,G,hG,heq⟩
  exact ⟨hlocal,G,hG,fun φ _ => (heq φ).le⟩

private theorem dp11_weakSuper_of_solution {n : ℕ} {p : PParabolic.Exponent}
    {V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p V u) : PParabolic.IsWeakSupersolution p V u := by
  rcases hu with ⟨hlocal,G,hG,heq⟩
  exact ⟨hlocal,G,hG,fun φ _ => (heq φ).ge⟩

/-- Increasing Dirichlet replacements preserve comparison on every
coordinate test box, for the full exponent range. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Perron.perron_DP11 {n : ℕ} (p : PParabolic.Exponent)
    (_hn : 1 ≤ n)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (_huBound : ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M)
    (blo bhi : PParabolic.Space n) (hbbox : ∀ i, blo i < bhi i)
    (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (_hBcl : closure (PParabolic.Analysis.Comparison.spatialBox blo bhi) ×ˢ Icc a c ⊆ U)
    (hk : ℕ → PParabolic.Space n × ℝ → ℝ) (gk : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hhkC : ∀ k, ContinuousOn (hk k) (closure (PParabolic.Analysis.Comparison.spatialBox blo bhi) ×ˢ Icc a c))
    (hhkW : ∀ k, PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox blo bhi a c) (hk k))
    (hhkMono : ∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBox blo bhi a c → hk k z ≤ hk (k+1) z)
    (hhku : ∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBox blo bhi a c → hk k z ≤ u z)
    (_hgC : ∀ k, ContinuousOn (gk k) (PParabolic.Analysis.Comparison.comparisonBoundary blo bhi a c))
    (hgMono : ∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary blo bhi a c →
      gk k z ≤ gk (k+1) z)
    (hhkg : ∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary blo bhi a c → hk k z = gk k z)
    (hglim : ∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary blo bhi a c →
      Tendsto (fun k => gk k z) atTop (𝓝 (u z)))
    (h : PParabolic.Space n × ℝ → ℝ)
    (hhC : ContinuousOn h (PParabolic.Analysis.Comparison.comparisonBox blo bhi a c))
    (hhlim : ∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox blo bhi a c →
      Tendsto (fun k => hk k z) atTop (𝓝 (h z)))
    (rlo rhi : PParabolic.Space n) (rs rt : ℝ)
    (hrbox : ∀ i, rlo i < rhi i) (hrtime : rs < rt)
    (hRcl : closure (PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt) ⊆ U)
    (q : PParabolic.Space n × ℝ → ℝ)
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt)))
    (hqW : PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt) q)
    (hqbd : ∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary rlo rhi rs rt →
      q z ≤ PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement blo bhi a b h u z) :
    ∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt →
      q z ≤ PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement blo bhi a b h u z := by
  classical
  let R : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox blo bhi a b
  let Qc : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox blo bhi a c
  let P : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.spatialBox blo bhi ×ˢ Ioc a b
  let patch : PParabolic.Space n × ℝ → ℝ := PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement blo bhi a b h u
  have hQopen : IsOpen Q := Wiener.Resolutivity.Perron.dp11_box_open blo bhi a b
  have hRopen : IsOpen R := Wiener.Resolutivity.Perron.dp11_box_open rlo rhi rs rt
  have hhu : ∀ z ∈ Qc, h z ≤ u z := by
    intro z hz
    exact le_of_tendsto (hhlim z hz) (Eventually.of_forall fun k => hhku k z hz)
  have hpatchLe : ∀ z ∈ U, patch z ≤ u z := by
    intro z hz
    by_cases hzP : z ∈ P
    · have hzQc : z ∈ Qc := by
        rcases hzP with ⟨hx,ht⟩
        exact ⟨hx,ht.1,lt_of_le_of_lt ht.2 hbc⟩
      change (if z ∈ P then h z else u z) ≤ u z
      rw [if_pos hzP]
      exact hhu z hzQc
    · change (if z ∈ P then h z else u z) ≤ u z
      rw [if_neg hzP]
  have hqleU : ∀ z ∈ R, q z ≤ u z := by
    intro z hz
    have hqbdU : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary rlo rhi rs rt,
        (q y : EReal) ≤ (u y : EReal) := by
      intro y hy
      have hyU := hRcl (Wiener.Resolutivity.Perron.dp11_boundary_subset_closure_box rlo rhi rs rt hrtime y hy)
      have hp := hqbd y hy
      have hle : patch y ≤ u y := hpatchLe y hyU
      exact EReal.coe_le_coe_iff.mpr (hp.trans hle)
    exact EReal.coe_le_coe_iff.mp
      (hu.2.2.2 rlo rhi rs rt hrbox hrtime hRcl q
        hqC ⟨hqC.mono (fun y hy => subset_closure hy),hqW⟩ hqbdU z hz)
  have hQbox : Q = PParabolic.Analysis.Comparison.comparisonBox blo bhi a b := rfl
  have hRbox : R = PParabolic.Analysis.Comparison.comparisonBox rlo rhi rs rt := rfl
  have hOeq : R ∩ Q = PParabolic.Analysis.Comparison.comparisonBox (fun i => max (rlo i) (blo i))
      (fun i => min (rhi i) (bhi i)) (max rs a) (min rt b) := by
    ext z
    rcases z with ⟨x,t⟩
    change (((∀ i, rlo i < x i ∧ x i < rhi i) ∧ rs < t ∧ t < rt) ∧
      ((∀ i, blo i < x i ∧ x i < bhi i) ∧ a < t ∧ t < b)) ↔ _
    constructor
    · rintro ⟨⟨hrx,hrs,hrt⟩,⟨hbx,hat,hbt⟩⟩
      refine ⟨?_, ⟨max_lt_iff.mpr ⟨hrs,hat⟩,
        lt_min_iff.mpr ⟨hrt,hbt⟩⟩⟩
      intro i
      exact ⟨max_lt_iff.mpr ⟨(hrx i).1,(hbx i).1⟩,
        lt_min_iff.mpr ⟨(hrx i).2,(hbx i).2⟩⟩
    · rintro ⟨hx,⟨hst,htend⟩⟩
      refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
      · intro i
        exact ⟨lt_of_le_of_lt (le_max_left _ _) (hx i).1,
          lt_of_lt_of_le (hx i).2 (min_le_left _ _)⟩
      · exact lt_of_le_of_lt (le_max_left _ _) hst
      · exact htend.trans_le (min_le_left _ _)
      · intro i
        exact ⟨lt_of_le_of_lt (le_max_right _ _) (hx i).1,
          lt_of_lt_of_le (hx i).2 (min_le_right _ _)⟩
      · exact lt_of_le_of_lt (le_max_right _ _) hst
      · exact htend.trans_le (min_le_right _ _)
  have hOopen' : IsOpen (R ∩ Q) := hRopen.inter hQopen
  have hQclosure : closure Q = closure (PParabolic.Analysis.Comparison.spatialBox blo bhi) ×ˢ Icc a b :=
    PParabolic.Equation.Internal.Comparison.comparisonBox_closure blo bhi hab
  have hRclosure : closure R = closure (PParabolic.Analysis.Comparison.spatialBox rlo rhi) ×ˢ Icc rs rt :=
    PParabolic.Equation.Internal.Comparison.comparisonBox_closure rlo rhi hrtime
  have hqboundaryLower : ∀ z, z ∈ closure R → z.2 < rt → q z ≤ u z := by
    intro z hzcl hzt
    by_cases hzR : z ∈ R
    · exact hqleU z hzR
    · have hzbd : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary rlo rhi rs rt :=
        Wiener.Resolutivity.Perron.dp11_closure_point_before_top_is_boundary rlo rhi rs rt hrbox hrtime z
          hzcl hzR hzt
      exact (hqbd z hzbd).trans (hpatchLe z (hRcl hzcl))
  have hQboundary_data : ∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBoundary blo bhi a b →
      z ∈ PParabolic.Analysis.Comparison.comparisonBoundary blo bhi a c := by
    intro z hz
    rcases hz with hbottom | hlateral
    · exact Or.inl ⟨hbottom.1, hbottom.2⟩
    · exact Or.inr ⟨hlateral.1,hlateral.2.1,hlateral.2.2.trans hbc.le⟩
  have hActiveInterior : ∀ z, z ∈ R ∩ Q → q z ≤ h z := by
    intro z hz
    rcases z with ⟨x,t⟩
    have hzO : (x,t) ∈ R ∩ Q := hz
    by_contra hnot
    have hεpos : 0 < (q (x,t)-h (x,t))/2 := by linarith
    let ε : ℝ := (q (x,t)-h (x,t))/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let dlo : PParabolic.Space n := fun i => max (rlo i) (blo i)
    let dhi : PParabolic.Space n := fun i => min (rhi i) (bhi i)
    let s0 : ℝ := max rs a
    let t0 : ℝ := min rt b
    let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi
    have hzD : x ∈ D := by
      have hzO' := hzO
      rw [hOeq] at hzO'
      exact hzO'.1
    have htrt : t < rt := hzO.1.2.2
    have htb : t < b := hzO.2.2.2
    have hst : s0 < t := by
      exact max_lt_iff.mpr ⟨hzO.1.2.1,hzO.2.2.1⟩
    have htlt0 : t < min rt b := lt_min_iff.mpr ⟨htrt,htb⟩
    have hs0t0 : s0 < t0 := hst.trans htlt0
    let t1 : ℝ := (t + t0) / 2
    have htt1 : t < t1 := by dsimp [t1]; linarith
    have ht1t0 : t1 < t0 := by dsimp [t1]; linarith
    have hs0t1 : s0 < t1 := hst.trans htt1
    have hDopen : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
    have hDbdd : Bornology.IsBounded D :=
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).isBounded.subset subset_closure
    let S : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox dlo dhi s0 t1
    have hSsub : S ⊆ R ∩ Q := by
      intro y hy
      rw [hOeq]
      exact ⟨hy.1,hy.2.1,lt_trans hy.2.2 ht1t0⟩
    have hSclosure : closure S ⊆ closure R ∩ closure Q := by
      intro y hy
      exact ⟨closure_mono (fun z hz => (hSsub hz).1) hy,
        closure_mono (fun z hz => (hSsub hz).2) hy⟩
    have hSopen : IsOpen S := Wiener.Resolutivity.Perron.dp11_box_open dlo dhi s0 t1
    have hPclosure : ∀ y, y ∈ PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1 →
        y ∈ closure (R ∩ Q) := by
      intro y hy
      exact closure_mono hSsub (Wiener.Resolutivity.Perron.dp11_boundary_subset_closure_box dlo dhi s0 t1 hs0t1 y hy)
    have hPsubfrontier : PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1 ⊆ frontier (R ∩ Q) := by
      intro y hy
      have hyclO := hPclosure y hy
      have hynotO : y ∉ R ∩ Q := by
        rcases hy with hbot | hside
        · intro hmem
          have htime : max rs a < y.2 := max_lt_iff.mpr ⟨hmem.1.2.1,hmem.2.2.1⟩
          exact (not_lt_of_ge (le_of_eq hbot.2)) htime
        · intro hmem
          have hx : y.1 ∈ D := by
            intro i
            exact ⟨max_lt_iff.mpr ⟨(hmem.1.1 i).1,(hmem.2.1 i).1⟩,
              lt_min_iff.mpr ⟨(hmem.1.1 i).2,(hmem.2.1 i).2⟩⟩
          have hnot : y.1 ∉ D := by
            have hfront : y.1 ∈ frontier D := hside.1
            rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi).frontier_eq] at hfront
            exact hfront.2
          exact hnot hx
      rw [hOopen'.frontier_eq]
      exact ⟨hyclO, hynotO⟩
    have hboundaryInherited : ∀ y, y ∈ PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1 →
        y ∈ PParabolic.Analysis.Comparison.comparisonBoundary rlo rhi rs rt ∨
        y ∈ PParabolic.Analysis.Comparison.comparisonBoundary blo bhi a b := by
      intro y hy
      have hyfront := hPsubfrontier hy
      have hyt : y.2 < min rt b := by
        rcases hy with hbot | hside
        · rw [hbot.2]
          exact hs0t0
        · exact lt_of_le_of_lt hside.2.2 ht1t0
      exact Wiener.Resolutivity.Perron.dp11_intersection_frontier rlo rhi blo bhi rs rt a b
        hrbox hbbox hrtime hab R hRbox Q hQbox (R∩Q) rfl hOopen' y hyfront hyt
    have hmonoP : ∀ k y, y ∈ PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1 →
        hk k y ≤ hk (k+1) y := by
      intro k y hy
      have hor := hboundaryInherited y hy
      by_cases hyQbd : y ∈ PParabolic.Analysis.Comparison.comparisonBoundary blo bhi a b
      · have hyQcb := hQboundary_data y hyQbd
        rw [hhkg k y hyQcb,hhkg (k+1) y hyQcb]
        exact hgMono k y hyQcb
      · have hyQcl : y ∈ closure Q := closure_mono inter_subset_right (hPclosure y hy)
        have hyt : y.2 < b := by
          have hyt0 : y.2 < min rt b := by
            rcases hy with hbot | hside
            · rw [hbot.2]
              exact hs0t0
            · exact lt_of_le_of_lt hside.2.2 ht1t0
          exact hyt0.trans_le (min_le_right _ _)
        have hyQ : y ∈ Q := by
          by_contra hyQ
          exact hyQbd (Wiener.Resolutivity.Perron.dp11_closure_point_before_top_is_boundary blo bhi a b hbbox hab
            y hyQcl hyQ hyt)
        have hyQc : y ∈ Qc := by
          rcases hyQ with ⟨hyx,hya,hyb⟩
          exact ⟨hyx,hya,lt_trans hyb hbc⟩
        exact hhkMono k y hyQc
    have hPcompact : IsCompact (PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1) := by
      have hclosed : IsClosed (PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1) := by
        change IsClosed ((closure D ×ˢ {s0}) ∪ (frontier D ×ˢ Icc s0 t1))
        exact (isClosed_closure.prod isClosed_singleton).union
          (isClosed_frontier.prod isClosed_Icc)
      have hK : IsCompact (closure D ×ˢ Icc s0 t1) :=
        (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).prod isCompact_Icc
      apply hK.of_isClosed_subset hclosed
      intro y hy
      rcases hy with hbot | hside
      · exact ⟨hbot.1, by rw [hbot.2]; exact ⟨le_rfl,hs0t1.le⟩⟩
      · exact ⟨frontier_subset_closure hside.1,hside.2⟩
    have hPnonempty : (PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1).Nonempty := by
      exact ⟨(x,s0),Or.inl ⟨subset_closure hzD,rfl⟩⟩
    let Ptype : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1
    let : CompactSpace Ptype := isCompact_iff_compactSpace.mp hPcompact
    have hqP : ContinuousOn q (PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1) :=
      hqC.mono (fun y hy => hSclosure
        (Wiener.Resolutivity.Perron.dp11_boundary_subset_closure_box dlo dhi s0 t1 hs0t1 y hy) |>.1)
    have hhP (k : ℕ) : ContinuousOn (hk k) (PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1) :=
      (hhkC k).mono (by
        intro y hy
        have hyc := hSclosure
          (Wiener.Resolutivity.Perron.dp11_boundary_subset_closure_box dlo dhi s0 t1 hs0t1 y hy)
        rw [hQclosure] at hyc
        exact ⟨hyc.2.1,hyc.2.2.1,hyc.2.2.2.trans hbc.le⟩)
    have hqPt : Continuous (fun y : Ptype => q y.1) :=
      (continuousOn_iff_continuous_domRestrict).mp hqP
    have hhkPt (k : ℕ) : Continuous (fun y : Ptype => hk k y.1) :=
      (continuousOn_iff_continuous_domRestrict).mp (hhP k)
    let Ocut : ℕ → Set Ptype := fun k =>
      {y | q y.1 - hk k y.1 < ε}
    have hOcutopen (k : ℕ) : IsOpen (Ocut k) := by
      change IsOpen ((fun y : Ptype => q y.1-hk k y.1) ⁻¹' Iio ε)
      exact isOpen_Iio.preimage (hqPt.sub (hhkPt k))
    have hcover : (Set.univ : Set Ptype) ⊆ ⋃ k, Ocut k := by
      intro y _
      let z := y.1
      have hzOcl : z ∈ closure (R ∩ Q) := hPclosure z y.property
      have hzRcl : z ∈ closure R := closure_mono inter_subset_left hzOcl
      have hzQcl : z ∈ closure Q := closure_mono inter_subset_right hzOcl
      have hzt : z.2 < min rt b := by
        rcases y.property with hbot | hside
        · rw [hbot.2]
          exact hs0t0
        · exact lt_of_le_of_lt hside.2.2 ht1t0
      have hor := hboundaryInherited z y.property
      by_cases hzQbd : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary blo bhi a b
      · have hzQcb := hQboundary_data z hzQbd
        have hL : Tendsto (fun k => hk k z) atTop (𝓝 (u z)) := by
          have heq : (fun k => hk k z) = (fun k => gk k z) := by
            funext k
            exact hhkg k z hzQcb
          rw [heq]
          exact hglim z hzQcb
        have hqzu := hqboundaryLower z hzRcl (hzt.trans_le (min_le_left _ _))
        have hnear := hL.eventually
          (Ioi_mem_nhds (by linarith : u z - ε < u z))
        have hEvent : ∀ᶠ k in atTop, q z - hk k z < ε := by
          filter_upwards [hnear] with k hk
          linarith
        obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp hEvent
        refine mem_iUnion.mpr ⟨J,?_⟩
        change q y.1-hk J y.1 < ε
        exact hJ J le_rfl
      · have hzRbd := hor.resolve_right hzQbd
        have hzQ : z ∈ Q := by
          by_contra hzQnot
          exact hzQbd (Wiener.Resolutivity.Perron.dp11_closure_point_before_top_is_boundary blo bhi a b hbbox hab
            z hzQcl hzQnot (hzt.trans_le (min_le_right _ _)))
        have hzQc : z ∈ Qc := by
          rcases hzQ with ⟨hzx,hza,hzb⟩
          exact ⟨hzx,hza,lt_trans hzb hbc⟩
        have hzP : z ∈ P := ⟨hzQ.1,hzQ.2.1,le_of_lt hzQ.2.2⟩
        have hqzh : q z ≤ h z := by
          have hp := hqbd z hzRbd
          have hpatch : PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement blo bhi a b h u z = h z := by
            change (if z ∈ PParabolic.Analysis.Comparison.spatialBox blo bhi ×ˢ Ioc a b then h z else u z) = h z
            exact if_pos (by simpa [P] using hzP)
          rw [hpatch] at hp
          exact hp
        have hL := hhlim z hzQc
        have hnear := hL.eventually
          (Ioi_mem_nhds (by linarith : h z - ε < h z))
        have hEvent : ∀ᶠ k in atTop, q z - hk k z < ε := by
          filter_upwards [hnear] with k hk
          linarith
        obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp hEvent
        refine mem_iUnion.mpr ⟨J,?_⟩
        change q y.1-hk J y.1 < ε
        exact hJ J le_rfl
    obtain ⟨Sfinite,hScover⟩ := isCompact_univ.elim_finite_subcover Ocut hOcutopen hcover
    have hSnonempty : Sfinite.Nonempty := by
      by_contra hempty
      have hEq : Sfinite = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      obtain ⟨y,hy⟩ := hPnonempty
      have hmem : (⟨y,hy⟩ : Ptype) ∈ (Set.univ : Set Ptype) := Set.mem_univ _
      have hcov := hScover hmem
      simp [hEq] at hcov
    let K : ℕ := Sfinite.max' hSnonempty
    have hKboundary : ∀ y, y ∈ PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1 →
        q y - ε ≤ hk K y := by
      intro y hy
      let yy : Ptype := ⟨y,hy⟩
      obtain ⟨i,hiS,hyi⟩ := Set.mem_iUnion₂.mp (hScover (Set.mem_univ yy))
      have hiK : i ≤ K := Finset.le_max' Sfinite i hiS
      have hineq : q y-hk i y < ε := hyi
      have hki (j : ℕ) (hij : i ≤ j) : hk i y ≤ hk j y := by
        induction hij with
        | refl => exact le_rfl
        | @step j hij ih => exact ih.trans (hmonoP j y hy)
      have hkiK := hki K hiK
      linarith
    have hSwidth : s0 < t1 := hs0t1
    have hSclosureFormula : closure S = closure D ×ˢ Icc s0 t1 :=
      PParabolic.Equation.Internal.Comparison.comparisonBox_closure dlo dhi hSwidth
    have hSinsideR : S ⊆ R := fun y hy => (hSsub hy).1
    have hSinsideQ : S ⊆ Q := fun y hy => (hSsub hy).2
    have hqScont : ContinuousOn q (closure D ×ˢ Icc s0 t1) := by
      rw [← hSclosureFormula]
      exact hqC.mono (closure_mono hSinsideR)
    have hhkScont : ContinuousOn (hk K) (closure D ×ˢ Icc s0 t1) := by
      rw [← hSclosureFormula]
      have hsubset : closure S ⊆ closure (PParabolic.Analysis.Comparison.spatialBox blo bhi) ×ˢ Icc a c := by
        rw [hSclosureFormula]
        have hDsubB : D ⊆ PParabolic.Analysis.Comparison.spatialBox blo bhi := by
          intro x hx i
          exact ⟨lt_of_le_of_lt (le_max_right _ _) (hx i).1,
            lt_of_lt_of_le (hx i).2 (min_le_right _ _)⟩
        have hsp : closure D ⊆ closure (PParabolic.Analysis.Comparison.spatialBox blo bhi) := closure_mono hDsubB
        have htupper : t1 < c := (ht1t0.trans_le (min_le_right rt b)).trans hbc
        refine Set.prod_mono hsp ?_
        intro τ hτ
        exact ⟨(le_max_right rs a).trans hτ.1,hτ.2.trans htupper.le⟩
      exact (hhkC K).mono hsubset
    have hqSparaOpen : PParabolic.IsPParabolic p S q := by
      have hqRpara : PParabolic.IsPParabolic p R q := ⟨hqC.mono subset_closure,hqW⟩
      exact PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p R S hSinsideR q hqRpara
    have hScyl : S = PParabolic.spaceTimeCylinder D s0 t1 := by
      ext z
      rcases z with ⟨x,τ⟩
      rfl
    have hqSpara : PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D s0 t1) q := by
      rw [← hScyl]
      exact hqSparaOpen
    have hhkSparaOpen : PParabolic.IsPParabolic p S (hk K) := by
      have hhkQcont : ContinuousOn (hk K) Qc := (hhkC K).mono (by
        intro y hy
        exact ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩)
      have hhkQpara : PParabolic.IsPParabolic p Qc (hk K) := ⟨hhkQcont,hhkW K⟩
      have hSinsideQc : S ⊆ Qc := by
        intro y hy
        have hyQ := hSinsideQ hy
        exact ⟨hyQ.1,hyQ.2.1,lt_trans hyQ.2.2 hbc⟩
      exact PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p Qc S hSinsideQc (hk K) hhkQpara
    have hhkSpara : PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D s0 t1) (hk K) := by
      rw [← hScyl]
      exact hhkSparaOpen
    have hqShiftPara : PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D s0 t1) (fun y => q y-ε) := by
      have := Wiener.Resolutivity.Perron.dp11_pParabolic_add_const hqSpara (-ε)
      simpa only [sub_eq_add_neg] using this
    have hbdShift : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary dlo dhi s0 t1,
        q y-ε ≤ hk K y := hKboundary
    have hcomp := PParabolic.Supersolutions.Internal.Comparison.perron_continuous_local_comparison p D hDopen hDbdd s0 t1 hSwidth
      (fun y => q y-ε) (hk K) (hqScont.sub continuousOn_const) hhkScont
      (Wiener.Resolutivity.Perron.dp11_weakSub_of_solution hqShiftPara.2)
      (Wiener.Resolutivity.Perron.dp11_weakSuper_of_solution hhkSpara.2) hbdShift
    have hzS : (x,t) ∈ S := by
      exact ⟨hzD,hst,htt1⟩
    have hineq := hcomp (x,t)
      ⟨subset_closure hzD,⟨hst.le,htt1.le⟩⟩
    have hKh : hk K (x,t) ≤ h (x,t) := by
      have hzQc : (x,t) ∈ Qc := ⟨hzO.2.1,hzO.2.2.1,lt_trans htb hbc⟩
      have hmono (j : ℕ) (hKj : K ≤ j) : hk K (x,t) ≤ hk j (x,t) := by
        induction hKj with
        | refl => exact le_rfl
        | @step j hKj ih => exact ih.trans (hhkMono j (x,t) hzQc)
      exact ge_of_tendsto (hhlim (x,t) hzQc)
        (eventually_atTop.2 ⟨K,fun j hKj => hmono j hKj⟩)
    have hqBound : q (x,t)-ε ≤ h (x,t) := hineq.trans hKh
    have hbad : q (x,t) ≤ h (x,t) := by
      dsimp [ε] at hqBound
      linarith
    exact hnot hbad
  intro z hzR
  have hzRbound := hRcl (subset_closure hzR)
  by_cases hzP : z ∈ P
  · rcases z with ⟨x,t⟩
    rcases hzP with ⟨hx,hat,hbt⟩
    by_cases htb : t < b
    · have hzQ : (x,t) ∈ Q := ⟨hx,hat,htb⟩
      have hactive : (x,t) ∈ PParabolic.Analysis.Comparison.spatialBox blo bhi ×ˢ Ioc a b :=
        ⟨hx,hat,le_of_lt htb⟩
      simpa only [PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement,if_pos hactive] using
        hActiveInterior (x,t) ⟨hzR,hzQ⟩
    · have htb' : t = b := le_antisymm hbt (le_of_not_gt htb)
      subst t
      have hxR : x ∈ PParabolic.Analysis.Comparison.spatialBox rlo rhi := hzR.1
      have hrsb : rs < b := hzR.2.1
      have hrtb : b < rt := hzR.2.2
      let dlo : PParabolic.Space n := fun i => max (rlo i) (blo i)
      let dhi : PParabolic.Space n := fun i => min (rhi i) (bhi i)
      let s0 : ℝ := max rs a
      have hbStart : s0 < b := max_lt_iff.mpr ⟨hrsb,hab⟩
      have hD : x ∈ PParabolic.Analysis.Comparison.spatialBox dlo dhi := by
        intro i
        exact ⟨max_lt_iff.mpr ⟨(hxR i).1,(hx i).1⟩,
          lt_min_iff.mpr ⟨(hxR i).2,(hx i).2⟩⟩
      have hclO : (x,b) ∈ closure (R ∩ Q) := by
        rw [hOeq, min_eq_right hrtb.le, PParabolic.Equation.Internal.Comparison.comparisonBox_closure dlo dhi hbStart]
        exact ⟨subset_closure hD,hbStart.le,le_rfl⟩
      have hqT : Tendsto q (𝓝[R∩Q] (x,b)) (𝓝 (q (x,b))) := by
        have hxcl : (x,b) ∈ closure R := by
          rw [hRclosure]
          exact ⟨subset_closure hxR,hrsb.le,hrtb.le⟩
        have hOsubR : R ∩ Q ⊆ closure R := by
          intro y hy
          exact subset_closure hy.1
        exact (hqC (x,b) hxcl).mono_left (nhdsWithin_mono (x,b) hOsubR)
      have hhT : Tendsto h (𝓝[R∩Q] (x,b)) (𝓝 (h (x,b))) := by
        have hxQc : (x,b) ∈ Qc := ⟨hx,hab, hbc⟩
        have hOsubQc : R ∩ Q ⊆ Qc := by
          intro y hy
          rcases hy.2 with ⟨hyx,hya,hyb⟩
          exact ⟨hyx,hya,lt_trans hyb hbc⟩
        exact (hhC (x,b) hxQc).mono_left (nhdsWithin_mono (x,b) hOsubQc)
      have hnebot : NeBot (𝓝[R∩Q] (x,b)) := mem_closure_iff_nhdsWithin_neBot.mp hclO
      have hineq : ∀ᶠ y in 𝓝[R∩Q] (x,b), q y ≤ h y :=
        eventually_nhdsWithin_of_forall (fun y hy => hActiveInterior y hy)
      have htop := le_of_tendsto_of_tendsto hqT hhT hineq
      have hactive : (x,b) ∈ P := ⟨hx,hab,le_rfl⟩
      have hactive' : (x,b) ∈ PParabolic.Analysis.Comparison.spatialBox blo bhi ×ˢ Ioc a b := by
        simpa [P] using hactive
      simpa only [PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement,if_pos hactive'] using htop
  · have hzP' : z ∉ PParabolic.Analysis.Comparison.spatialBox blo bhi ×ˢ Ioc a b := by
      simpa [P] using hzP
    simpa only [PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement,if_neg hzP'] using hqleU z hzR
end Wiener.Resolutivity.Perron
end
