/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactCapacity
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContact
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactShrinkingTopCutoffs
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCubeContinuity
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardApproximation
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
import PParabolic.Equation.Analysis.SmoothApproximation.BallDilationTimeL2
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Analysis.EnergyDiagonal
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Comparison
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Pointwise order of the original obstacles orders both raw reductions
and their lower regularizations on the same domain. -/
private theorem compact_potential_obstacle_monotonicity {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (ψ₁ ψ₂ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ z ∈ Ω, ψ₁ z ≤ ψ₂ z) :
    (∀ z, PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ₁ z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ₂ z) ∧
    (∀ z, PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ₁) z ≤
      PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ₂) z) := by
  have hred (z : PParabolic.Space n × ℝ) : PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ₁ z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ₂ z := by
    unfold PParabolic.Supersolutions.Comparison.pointwiseReduction
    apply le_iInf
    intro v
    have hv : v.val ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ₁ := by
      refine ⟨v.property.1,?_⟩
      intro y hy
      exact ⟨(v.property.2 y hy).1,
        (EReal.coe_le_coe_iff.mpr (hψ y hy)).trans (v.property.2 y hy).2⟩
    exact iInf_le (fun w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ₁ => w.val z) ⟨v.val,hv⟩
  refine ⟨hred,?_⟩
  intro z
  unfold PParabolic.Analysis.Comparison.lowerRegularization PParabolic.Analysis.Internal.Comparison.ballInfimum
  exact iSup_mono fun r => iInf_mono fun y => hred y.val
/-- Every selected box's potential is dominated by the original compact
potential, whose pre-top values therefore attain the obstacle height. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_potential_selected_box_preTop {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (s T : ℝ) (hs : d.bottom < s) (hsT : s < T)
    (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hbox : (Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))) ×ˢ Icc s T ⊆
      d.compactSet) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Icc s T).indicator (fun _ => d.height)
    let Ω := PParabolic.Capacity.continuation d
    (∀ z, PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z) ∧
    (∀ z, PParabolic.balayage p d.radius d.bottom ψ z ≤
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z) ∧
    ∀ z ∈ C ×ˢ Ioo s T,
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z = (d.height : EReal) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Icc s T).indicator (fun _ => d.height)
  let Ω := PParabolic.Capacity.continuation d
  have hCball : C ⊆ PParabolic.euclideanBall d.radius := by
    intro x hx
    have hz : (x,s) ∈ d.compactSet := hbox ⟨hx,le_rfl,hsT.le⟩
    exact (d.subset hz).1
  have horder : ∀ z ∈ Ω, ψ z ≤ PParabolic.Capacity.obstacle d z := by
    intro z _
    by_cases hz : z ∈ C ×ˢ Icc s T
    · have hzK : z ∈ d.compactSet := hbox hz
      simp [ψ,PParabolic.Capacity.obstacle,hz,hzK]
    · have hnonneg : 0 ≤ PParabolic.Capacity.obstacle d z := by
        by_cases hzK : z ∈ d.compactSet <;> simp [PParabolic.Capacity.obstacle,hzK,d.height_pos.le]
      simpa [ψ,hz] using hnonneg
  obtain ⟨hraw,hreg⟩ := Wiener.Necessity.compact_potential_obstacle_monotonicity p Ω ψ (PParabolic.Capacity.obstacle d) horder
  have hbal (z : PParabolic.Space n × ℝ) : PParabolic.balayage p d.radius d.bottom ψ z ≤
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := hreg z
  refine ⟨hraw,hbal,?_⟩
  intro z hz
  have hzΩ : z ∈ Ω := ⟨hCball hz.1,lt_trans hs hz.2.1⟩
  have hsingle := PParabolic.Capacity.Internal.Necessity.box_contact_preTop_contact_from_source_data hn p hp d.radius d.bottom s T
    d.height d.radius_pos hs hsT d.height_pos lo hi hCInterior hCball z hz
  have hupper := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hzΩ⟩
  apply le_antisymm hupper.2
  rw [← hsingle]
  exact hbal z

/-- The single-box tube is also a lower tube for every compact obstacle
containing that box, with the upper bound of the actual union potential. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_potential_selected_box_top_tube {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (s T : ℝ) (hs : d.bottom < s) (hsT : s < T)
    (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hbox : (Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))) ×ˢ Icc s T ⊆
      d.compactSet) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
    ∀ ε : ℝ, 0 < ε → ∃ (N : Set (PParabolic.Space n)) (δ : ℝ),
      IsOpen N ∧ C ⊆ N ∧ N ⊆ PParabolic.euclideanBall d.radius ∧ 0 < δ ∧ d.bottom < T-δ ∧
      ∀ x ∈ N, ∀ t ∈ Ioo (T-δ) (T+δ),
        ((d.height-ε : ℝ) : EReal) ≤
          PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t) ∧
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t) ≤ (d.height : EReal) := by
  classical
  dsimp only
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Icc s T).indicator (fun _ => d.height)
  have hCball : C ⊆ PParabolic.euclideanBall d.radius := by
    intro x hx
    have hz : (x,s) ∈ d.compactSet := hbox ⟨hx,le_rfl,hsT.le⟩
    exact (d.subset hz).1
  have horder : ∀ z ∈ PParabolic.Capacity.continuation d, ψ z ≤ PParabolic.Capacity.obstacle d z := by
    intro z _
    by_cases hz : z ∈ C ×ˢ Icc s T
    · have hzK : z ∈ d.compactSet := hbox hz
      simp [ψ,PParabolic.Capacity.obstacle,hz,hzK]
    · have hnonneg : 0 ≤ PParabolic.Capacity.obstacle d z := by
        by_cases hzK : z ∈ d.compactSet <;> simp [PParabolic.Capacity.obstacle,hzK,d.height_pos.le]
      simpa [ψ,hz] using hnonneg
  have hmono := (Wiener.Necessity.compact_potential_obstacle_monotonicity p (PParabolic.Capacity.continuation d)
    ψ (PParabolic.Capacity.obstacle d) horder).2
  obtain ⟨dlo,dhi,_hD,_hmargin,_hcube,_hcompact,_hbounded,hball,htube⟩ :=
    PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_tube_and_spatial_cutoffs hn p hp d.radius d.bottom s T
      d.height d.radius_pos hs hsT d.height_pos lo hi hCInterior hCube hCball
  intro ε hε
  obtain ⟨N,δ,η,hN,hCN,hND,hδ,htubeN,_hη,_hcη,_hsη,_hη01,_hηone⟩ := htube ε hε
  let δ' := min δ ((T-d.bottom)/2)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hbottom : d.bottom < T-δ' := by
    have h := min_le_right δ ((T-d.bottom)/2)
    linarith [h]
  have hNball : N ⊆ PParabolic.euclideanBall d.radius :=
    hND.trans (subset_closure.trans hball)
  refine ⟨N,δ',hN,hCN,hNball,hδ',hbottom,?_⟩
  intro x hx t ht
  have ht' : t ∈ Ioo (T-δ) (T+δ) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hzΩ : (x,t) ∈ PParabolic.Capacity.continuation d := ⟨hNball hx,hbottom.trans ht.1⟩
  have hlow := (htubeN x hx t ht').1
  have hupper := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨(x,t),hzΩ⟩
  exact ⟨hlow.trans (hmono (x,t)),hupper.2⟩

/-- Selected boxes retain contact through their top for the containing potential. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_potential_selected_box_contact {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (s T : ℝ) (hs : d.bottom < s) (hsT : s < T)
    (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hbox : (Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))) ×ˢ Icc s T ⊆
      d.compactSet) :
    ∀ z ∈ (Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))) ×ˢ Ioc s T,
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z = (d.height : EReal) := by
  intro z hz
  by_cases ht : z.2 < T
  · exact (PParabolic.Capacity.Internal.Necessity.compact_potential_selected_box_preTop hn p hp d s T hs hsT lo hi hCInterior hbox).2.2
      z ⟨hz.1,hz.2.1,ht⟩
  have ht : z.2 = T := le_antisymm hz.2.2 (le_of_not_gt ht)
  have hCball : z.1 ∈ PParabolic.euclideanBall d.radius := by
    have hmem : (z.1,s) ∈ d.compactSet := hbox ⟨hz.1,le_rfl,hsT.le⟩
    exact (d.subset hmem).1
  have hzΩ : z ∈ PParabolic.Capacity.continuation d := ⟨hCball,lt_trans hs hz.2.1⟩
  let P := PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z
  have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hzΩ⟩
  have htop : P ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hb.2
  have hbot : P ≠ ⊥ := by
    apply ne_of_gt
    exact lt_of_lt_of_le (EReal.bot_lt_coe (0:ℝ)) hb.1
  have he : (P.toReal : EReal) = P := EReal.coe_toReal htop hbot
  have hl : d.height ≤ P.toReal := by
    by_contra hnle
    let ε := (d.height-P.toReal)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N,δ,_hN,hCN,_hball,hδ,_hbottom,htube⟩ :=
      PParabolic.Capacity.Internal.Necessity.compact_potential_selected_box_top_tube hn p hp d s T hs hsT lo hi hCInterior hCube hbox ε hε
    have hT : z.2 ∈ Ioo (T-δ) (T+δ) := by rw [ht]; constructor <;> linarith
    have hh := (htube z.1 (hCN hz.1) z.2 hT).1
    change ((d.height-ε : ℝ) : EReal) ≤ P at hh
    rw [← he,EReal.coe_le_coe_iff] at hh
    dsimp [ε] at hh
    linarith
  apply le_antisymm hb.2
  change (d.height : EReal) ≤ P
  rw [← he]
  exact EReal.coe_le_coe_iff.mpr hl

end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The actual finite-cube compact potential has a continuous spatial slice
at every future time other than the finitely many source bottom times. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_spatial_continuity_off_bottoms
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    ∀ t ∈ Ioi d.bottom, (∀ j, t ≠ s j) →
      ContinuousOn (fun x => (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,t)).toReal) (PParabolic.euclideanBall d.radius) := by
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hopen : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hoffOpen : IsOpen (U \ d.compactSet) := hopen.sdiff d.isCompact.isClosed
  have hoff : ContinuousOn P (U \ d.compactSet) :=
    (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.2.2.2.2.1.1
  have hsub (j : Fin N) :
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) ⊆ d.compactSet := by
    intro z hz
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hz⟩
  intro t ht hnot
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hz : (x,t) ∈ U := ⟨hx,ht⟩
  have hAt : ContinuousAt P (x,t) := by
    by_cases hzK : (x,t) ∈ d.compactSet
    · rw [hK] at hzK
      obtain ⟨j,hj⟩ := mem_iUnion.mp hzK
      let lo : PParabolic.Space n := x0 j
      let hi : PParabolic.Space n := fun i => x0 j i + r j
      let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
      have hx0 : lo ∈ C := by
        intro i _
        exact ⟨le_rfl,by dsimp [lo,hi]; linarith [hr j]⟩
      have hbs : d.bottom < s j := by
        have hzS : (lo,s j) ∈ d.compactSet := hsub j ⟨hx0,le_rfl,(hst j).le⟩
        exact (d.subset hzS).2.1
      have hCint : (interior C).Nonempty := by
        let y : PParabolic.Space n := fun i => x0 j i + r j/2
        refine ⟨y,?_⟩
        rw [show C = Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) from rfl,
          interior_pi_set (Set.toFinite _)]
        intro i _
        change y i ∈ interior (Icc (lo i) (hi i))
        rw [interior_Icc]
        dsimp [y,lo,hi]
        constructor <;> linarith [hr j]
      have hCube : ∀ i k, hi i-lo i = hi k-lo k := by
        intro i k
        dsimp [hi,lo]
        ring
      have htime : t ∈ Ioc (s j) (T j) := ⟨lt_of_le_of_ne hj.2.1 (Ne.symm (hnot j)),hj.2.2⟩
      have hval := PParabolic.Capacity.Internal.Necessity.compact_potential_selected_box_contact hn p (Or.inr hp) d (s j) (T j)
        hbs (hst j) lo hi hCint hCube (hsub j) (x,t) ⟨hj.1,htime⟩
      have hreal : P (x,t) = d.height := by
        change (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal = d.height
        rw [hval,EReal.toReal_coe]
      exact PParabolic.Capacity.Internal.Necessity.compactPotential_continuous_at_height_contact p d (x,t) hz hreal
    · exact (hoff (x,t) ⟨hz,hzK⟩).continuousAt (hoffOpen.mem_nhds ⟨hz,hzK⟩)
  exact hAt.comp (x := x) (continuous_id.prodMk continuous_const).continuousAt
private theorem compactPotential_height_forward_source_admissibility_partial
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda τ a c : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hτ : 0 < τ)
    (hba : d.bottom < a) (hac : a < c)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) :
    ∃ GOne GLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) POne GOne ∧
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) PLambda GLambda ∧
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let D : PParabolic.Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z - q z)/τ)
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
      (lambda • (∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • GOne (z.1,s)) -
        ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • GLambda (z.1,s))
    let U := PParabolic.Capacity.continuation d
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let K : Set U := Subtype.val ⁻¹' d.compactSet
    (∀ t ∈ Ioi d.bottom, (∀ j, t ≠ s j) →
      ContinuousOn (fun x => POne (x,t)) (PParabolic.euclideanBall d.radius) ∧
      ContinuousOn (fun x => PLambda (x,t)) (PParabolic.euclideanBall d.radius)) ∧
    ContinuousOn avg U ∧
    (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        HasDerivAt (fun t => avg (x,t)) ((avg (x,t)-q (x,t))/τ) t) ∧
    ContinuousOn (fun z : U => v z.val) K ∧
    MemLp D 2 (volume.restrict Q) ∧ MemLp G p.q (volume.restrict Q) ∧
    ∃ ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
      (∀ j, tsupport (ψ j).val ⊆ Q) ∧
      TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val) (fun z : U => v z.val) atTop K ∧
      (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2 (volume.restrict Q)) ∧
      (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q (volume.restrict Q)) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - D)
        2 (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - G)
        p.q (volume.restrict Q)) atTop (𝓝 0) := by
  dsimp only
  have happrox := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_smooth_approximation hn p hp d lambda τ a c
    hlambda hτ hba hac N x0 r s T hr hst hK hKQ θ hθ hcθ hsθ
  have hcont := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous hn p hp d lambda τ
    hlambda hτ N x0 r s T hr hst hK θ hθ.continuous
  have htime := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_time_composition hn p hp d lambda hlambda hτ
    a c hba θ hθ hcθ hac hsθ
  dsimp only at happrox hcont htime
  obtain ⟨G1,G2,hR1,hR2,hvcont,hD,hG,φ,hSupp,hUni,hDt,hDx,hDconv,hGconv⟩ := happrox
  refine ⟨G1,G2,hR1,hR2,?_,hcont.1,?_,hvcont,hD,hG,φ,hSupp,hUni,hDt,hDx,hDconv,hGconv⟩
  · intro t ht hnot
    constructor
    · exact PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_spatial_continuity_off_bottoms hn p hp
        { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
          compactSet := d.compactSet, radius_pos := d.radius_pos,
          bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
          isCompact := d.isCompact, subset := d.subset }
        N x0 r s T hr hst hK t ht hnot
    · exact PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_spatial_continuity_off_bottoms hn p hp
        { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
          compactSet := d.compactSet, radius_pos := d.radius_pos,
          bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
          isCompact := d.isCompact, subset := d.subset }
        N x0 r s T hr hst hK t ht hnot
  · filter_upwards [htime.2.1] with x hx
    filter_upwards [hx] with t ht
    exact ht.1

/-- Any actual source gradient represents the same compactly supported Riesz measure. -/
private theorem compactPotential_riesz_original_gradient {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) = ∫ z : U, φ.val z.val ∂μ := by
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨_hweak,_hbound,⟨μ,hμl,hμr,⟨G0,hG0,hμrep⟩,hsupport⟩,_hrest⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d
  obtain ⟨hi,ν,hνl,hνr,hνrep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hRaw) hU)
  obtain ⟨ρ,_hρ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hU P (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRaw))
  have hμeq : μ = ρ := huniq μ ⟨hμl,hμr,G0,hG0,hμrep⟩
  have hνeq : ν = ρ := huniq ν ⟨hνl,hνr,G,hRaw.1.hasCoherentSpatialGradient,
    fun φ => ⟨hi φ,hνrep φ⟩⟩
  have hνμ : ν = μ := hνeq.trans hμeq.symm
  have hKsub : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1,(d.subset hz).2.1⟩
  let e : d.compactSet → U := fun z => ⟨z.val,hKsub z.property⟩
  have he : Continuous e := by fun_prop
  have hrange : Set.range e = (Subtype.val ⁻¹' d.compactSet : Set U) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hcompact : IsCompact (Subtype.val ⁻¹' d.compactSet : Set U) := by
    rw [← hrange]
    exact @isCompact_range d.compactSet U inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) e he
  let : IsLocallyFiniteMeasure μ := hμl
  have hfinite : μ (Subtype.val ⁻¹' d.compactSet) < ⊤ := hcompact.measure_lt_top
  refine ⟨μ,hμl,hμr,hsupport,hfinite,?_⟩
  intro φ
  exact ⟨hi φ,(hνrep φ).trans (by rw [hνμ])⟩

/-- Uniform convergence on a finite-measure source set passes its integrals. -/
private theorem tendsto_source_integral_of_uniform_on_set {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (K : Set α) (hK : MeasurableSet K)
    (hμ : μ K < ∞) (f : ℕ → α → ℝ) (g : α → ℝ)
    (hfi : ∀ j, Integrable (f j) (μ.restrict K))
    (hgi : Integrable g (μ.restrict K))
    (hconv : TendstoUniformlyOn f g atTop K) :
    Tendsto (fun j => ∫ x, f j x ∂μ.restrict K) atTop
      (𝓝 (∫ x, g x ∂μ.restrict K)) := by
  let ν := μ.restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hμ.ne
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε / (ν.real univ + 1)
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) δ hδ] with j hj
  have hpoint : ∀ᵐ x ∂ν, ‖f j x-g x‖ ≤ δ := by
    filter_upwards [ae_restrict_mem hK] with x hx
    have h := hj x hx
    rw [Real.dist_eq] at h
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact le_of_lt h
  have hi := norm_integral_le_of_norm_le_const (μ := ν) hpoint
  rw [integral_sub (hfi j) hgi] at hi
  rw [Real.dist_eq]
  calc
    |(∫ x, f j x ∂ν) - (∫ x, g x ∂ν)| =
        ‖(∫ x, f j x ∂ν) - (∫ x, g x ∂ν)‖ := by
          rw [Real.norm_eq_abs]
    _ ≤ δ * ν.real univ := hi
    _ < ε := by
      dsimp [δ]
      have hden : 0 < ν.real univ + 1 := by linarith
      have hrat : ν.real univ / (ν.real univ + 1) < 1 :=
        (div_lt_one hden).2 (by linarith)
      have : (ε / (ν.real univ + 1)) * ν.real univ =
          ε * (ν.real univ / (ν.real univ + 1)) := by ring
      rw [this]
      nlinarith
/-- Uniform approximation on the original compact source passes the actual Riesz pairing. -/
private theorem compactPotential_uniform_source_pairing {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G)
    (v : PParabolic.Capacity.continuation d → ℝ) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d))
    (hcont : ContinuousOn v (Subtype.val ⁻¹' d.compactSet))
    (hconv : TendstoUniformlyOn (fun j (z : PParabolic.Capacity.continuation d) => (φ j).val z.val) v
      atTop (Subtype.val ⁻¹' d.compactSet)) :
    ∃ μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ)
          (volume.restrict (PParabolic.Capacity.continuation d)) ∧
        (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ z) =
          ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
      Integrable v μ ∧
      Tendsto (fun j => ∫ z : PParabolic.Capacity.continuation d, (φ j).val z.val ∂μ)
        atTop (𝓝 (∫ z, v z ∂μ)) := by
  let U := PParabolic.Capacity.continuation d
  let K : Set U := Subtype.val ⁻¹' d.compactSet
  obtain ⟨μ,hμl,hμr,hsupp,hfin,hrep⟩ := compactPotential_riesz_original_gradient hn p hp d G hRaw
  let : IsLocallyFiniteMeasure μ := hμl
  have hKU : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1,(d.subset hz).2.1⟩
  let e : d.compactSet → U := fun z => ⟨z.val,hKU z.property⟩
  have he : Continuous e := by fun_prop
  have hrange : Set.range e = K := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hcompact : IsCompact K := by
    rw [← hrange]
    exact @isCompact_range d.compactSet U inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) e he
  have hmeas : MeasurableSet K := hcompact.isClosed.measurableSet
  have hzero : μ Kᶜ = 0 := by
    apply le_antisymm
    · exact (measure_mono (compl_subset_compl.mpr hsupp)).trans_eq μ.measure_compl_support
    · exact zero_le
  have haek : ∀ᵐ z ∂μ, z ∈ K := by
    have hh := (measure_eq_zero_iff_ae_notMem).mp hzero
    filter_upwards [hh] with z hz
    exact not_not.mp hz
  have hrestrict : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem haek
  have hv : Integrable v (μ.restrict K) := hcont.integrableOn_compact hcompact
  have hφ (j : ℕ) : Integrable (fun z : U => (φ j).val z.val) (μ.restrict K) :=
    (PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ (φ j)).restrict
  have hlim := tendsto_source_integral_of_uniform_on_set μ K hmeas hfin _ v hφ hv hconv
  rw [hrestrict] at hv hlim
  exact ⟨μ,hμl,hμr,hsupp,hrep,hv,hlim⟩

private theorem height_forward_approximation_with_source_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda τ a c : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hτ : 0 < τ)
    (hba : d.bottom < a) (hac : a < c)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) :
    ∃ GOne GLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) POne GOne ∧
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) PLambda GLambda ∧
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let D : PParabolic.Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z - q z)/τ)
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
      (lambda • (∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • GOne (z.1,s)) -
        ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • GLambda (z.1,s))
    let U := PParabolic.Capacity.continuation d
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let K : Set U := Subtype.val ⁻¹' d.compactSet
    Integrable (fun z => ‖GOne z‖ ^ p.val) (volume.restrict U) ∧
    Integrable (fun z => ‖GLambda z‖ ^ p.val) (volume.restrict U) ∧
    ContinuousOn (fun z : U => v z.val) K ∧
    MemLp D 2 (volume.restrict Q) ∧ MemLp G p.q (volume.restrict Q) ∧
    ∃ ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
      (∀ j, tsupport (ψ j).val ⊆ Q) ∧
      TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val) (fun z : U => v z.val) atTop K ∧
      (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2 (volume.restrict Q)) ∧
      (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q (volume.restrict Q)) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - D)
        2 (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - G)
        p.q (volume.restrict Q)) atTop (𝓝 0) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
  let D : PParabolic.Space n × ℝ → ℝ := fun z =>
    deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
  let B := PParabolic.euclideanBall (n := n) d.radius
  let Q := B ×ˢ Ioo a c
  let U := PParabolic.Capacity.continuation d
  obtain ⟨H1,H2,hR1,hR2,hE1,hE2,hsl⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_cutoff_zeroTrace_slices hn p hp d lambda hlambda
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
    (lambda • (∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • H1 (z.1,s)) -
      ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • H2 (z.1,s))
  have htime := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_time_composition hn p hp d lambda hlambda hτ
    a c hba θ hθ hcθ hac hsθ
  have hcont := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous hn p hp d lambda τ hlambda hτ
    N x0 r s T hr hst hK θ hθ.continuous
  have hV : MemLp v p.q (volume.restrict Q) := htime.2.2.1.1
  have hD : MemLp D 2 (volume.restrict Q) := htime.2.2.1.2.2
  have hH1 : MemLp H1 p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hR1.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hE1
  have hH2 : MemLp H2 p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hR2.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hE2
  have ha1 := PParabolic.Capacity.Internal.Necessity.memLp_forward_average_on_future_slab p B (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
    d.bottom a c τ hba hτ H1 hH1
  have ha2 := PParabolic.Capacity.Internal.Necessity.memLp_forward_average_on_future_slab p B (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
    d.bottom a c τ hba hτ H2 hH2
  obtain ⟨C,hC⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hcθ.norm
  have hθtop : MemLp (fun z : PParabolic.Space n × ℝ => θ z.2) ∞ (volume.restrict Q) :=
    memLp_top_of_bound (hθ.continuous.comp continuous_snd).aestronglyMeasurable C
      (Eventually.of_forall fun z => hC (mem_range_self z.2))
  have hG : MemLp G p.q (volume.restrict Q) := ((ha1.const_smul lambda).sub ha2).smul hθtop
  obtain ⟨M,hM,hMbound⟩ := htime.2.2.2.2.1
  obtain ⟨a',c',haa,hac',hc'c,hsupport⟩ := htime.2.2.2.2.2.1
  have hslices : ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction B p.q,
        (fun x => v (x,t)) =ᵐ[volume.restrict B] u.toFun ∧
        (fun x => G (x,t)) =ᵐ[volume.restrict B] fun x => PParabolic.HilbertVec.ofVec (u.grad x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hsl τ t hτ (hba.trans ht.1) (θ t)
  have hts : ∃ aa cc : ℝ, a < aa ∧ aa < cc ∧ cc < c ∧
      ∀ᵐ z ∂volume.restrict Q, z.2 ∉ Icc aa cc → v z = 0 := by
    exact ⟨a',c',haa,hac',hc'c,Eventually.of_forall fun z hz => (hsupport z hz).1⟩
  have hweak : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z, v z * fderiv ℝ φ z (0,1) ∂volume.restrict Q) =
        -(∫ z, D z * φ z ∂volume.restrict Q) := by
    intro φ hφ hcφ hsφ
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using (htime.2.2.2.2.2.2 φ hφ hcφ hsφ).1
  have hmixed := PParabolic.Equation.Internal.exists_ball_smooth_mixed_uniform_L2_time_approximation p (0 : PParabolic.Space n)
    d.radius d.radius_pos a c hac v G D M hM
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hV)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hG)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hD)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hMbound.mono (fun _ h => h.1))
    (by rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero]; exact hslices)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hts)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      (hcont.2.1.mono (show Q ⊆ U from fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩)))
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hweak)
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hmixed
  obtain ⟨aa,cc,vseq,haa',hacc,hcc,hreg,hvlim,hcoord,hgradlim,htimelim,hpositive,huniform⟩ := hmixed
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩
  have hvsQ (j : ℕ) : tsupport (vseq j) ⊆ Q := by
    intro z hz
    have hs := (hreg j).2.2.1 hz
    exact ⟨hs.1,haa'.trans_le hs.2.1,lt_of_le_of_lt hs.2.2 hcc⟩
  let ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U := fun j =>
    ⟨vseq j,(hreg j).1,(hreg j).2.1,(hvsQ j).trans hQU⟩
  have hvU : ContinuousOn (fun z : U => v z.val) (Subtype.val ⁻¹' d.compactSet) := by
    apply hcont.2.1.comp continuous_subtype_val.continuousOn
    intro z _
    exact z.property
  have huni := huniform d.compactSet d.isCompact hKQ
  have huniU : TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val)
      (fun z : U => v z.val) atTop (Subtype.val ⁻¹' d.compactSet) := by
    rw [Metric.tendstoUniformlyOn_iff] at huni ⊢
    intro ε hε
    filter_upwards [huni ε hε] with j hj z hz
    exact hj z.val hz
  refine ⟨H1,H2,hR1,hR2,hE1,hE2,hvU,hD,hG,ψ,?_,huniU,?_,?_,?_,?_⟩
  · exact hvsQ
  · intro j
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative (hreg j).1 (hreg j).2.1 2 (volume.restrict Q)
  · intro j
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (hreg j).1 (hreg j).2.1 p.q (volume.restrict Q)
  · change Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (vseq j) z - D z)
        2 (volume.restrict Q)) atTop (𝓝 0)
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using htimelim
  · change Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (vseq j) z - G z)
        p.q (volume.restrict Q)) atTop (𝓝 0)
    exact hgradlim

/-- Strong time and spatial gradient approximation passes the weak energy pairing. -/
private theorem weak_pairing_tendsto_of_strong_tests {n : ℕ} (p : PParabolic.Exponent)
    (Q : Set (PParabolic.Space n × ℝ)) (P : PParabolic.Space n × ℝ → ℝ)
    (H L : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (D : PParabolic.Space n × ℝ → ℝ)
    (φ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hP : MemLp P 2 (volume.restrict Q))
    (hH : MemLp H p.q (volume.restrict Q))
    (hL : MemLp L p.q (volume.restrict Q))
    (hD : MemLp D 2 (volume.restrict Q))
    (ht : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j)) 2 (volume.restrict Q))
    (hg : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j)) p.q (volume.restrict Q))
    (htlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j)-D)
      2 (volume.restrict Q)) atTop (𝓝 0))
    (hglim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j)-L)
      p.q (volume.restrict Q)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j) z) atTop
      (𝓝 (∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z))) := by
  let μ := volume.restrict Q
  have hzero : Tendsto (fun _ : ℕ => eLpNorm (P-P) 2 μ) atTop (𝓝 0) := by
    simp only [sub_self,eLpNorm_zero]
    exact tendsto_const_nhds
  have htime := PParabolic.Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_eLpNorm
    (fun _ : ℕ => hP) ht hP hD hzero htlim
  have hflux := PParabolic.Equation.Internal.memLp_pFlux p hH
  have hzeroG : Tendsto (fun _ : ℕ => eLpNorm
      (fun z => PParabolic.Equation.pFlux p (H z)-PParabolic.Equation.pFlux p (H z)) p.dual.q μ) atTop (𝓝 0) := by
    have hz : (fun z => PParabolic.Equation.pFlux p (H z)-PParabolic.Equation.pFlux p (H z)) =
        (0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) := by funext z; exact sub_self _
    rw [hz,eLpNorm_zero]
    exact tendsto_const_nhds
  have hspace := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p hflux hL
    (Eventually.of_forall fun j => ⟨hflux,hg j⟩) hzeroG hglim
  have htimeInt (j : ℕ) : Integrable (fun z => -P z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z) μ :=
    by
      convert (hP.integrable_mul (ht j)).neg using 1
      funext z
      simp only [Pi.neg_apply,Pi.mul_apply,neg_mul]
  have hspaceInt (j : ℕ) : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hflux (hg j)
  have htimeFinal : Integrable (fun z => -P z * D z) μ :=
    by
      convert (hP.integrable_mul hD).neg using 1
      funext z
      simp only [Pi.neg_apply,Pi.mul_apply,neg_mul]
  have hspaceFinal : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hflux hL
  dsimp only [μ] at htimeInt hspaceInt htimeFinal hspaceFinal
  have hsum := htime.neg.add hspace
  have heq (j : ℕ) : (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j) z) =
      -(∫ z in Q, P z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z) +
        ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z) := by
    change (∫ z in Q, -P z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z +
      inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z)) = _
    rw [integral_add (htimeInt j) (hspaceInt j)]
    simp only [neg_mul,integral_neg]
  have heqFinal : (∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z)) =
      -(∫ z in Q, P z*D z) + ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z) := by
    rw [integral_add htimeFinal hspaceFinal]
    simp only [neg_mul,integral_neg]
  simpa only [heq,heqFinal] using hsum

/-- Actual compact Riesz and energy pairings have the same regularized limit. -/
private theorem compactPotential_source_weak_pairing_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (Q : Set (PParabolic.Space n × ℝ)) (hQbounded : Bornology.IsBounded Q)
    (hQU : Q ⊆ PParabolic.Capacity.continuation d)
    (H L : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (D : PParabolic.Space n × ℝ → ℝ)
    (hRaw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H)
    (hEnergy : Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)))
    (v : PParabolic.Capacity.continuation d → ℝ) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d))
    (hcont : ContinuousOn v (Subtype.val ⁻¹' d.compactSet))
    (hconv : TendstoUniformlyOn (fun j (z : PParabolic.Capacity.continuation d) => (φ j).val z.val) v
      atTop (Subtype.val ⁻¹' d.compactSet))
    (hsupport : ∀ j, tsupport (φ j).val ⊆ Q)
    (hL : MemLp L p.q (volume.restrict Q)) (hD : MemLp D 2 (volume.restrict Q))
    (ht : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val) 2 (volume.restrict Q))
    (hg : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val) p.q (volume.restrict Q))
    (htlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val-D)
      2 (volume.restrict Q)) atTop (𝓝 0))
    (hglim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val-L)
      p.q (volume.restrict Q)) atTop (𝓝 0)) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧ Integrable v μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ z) = ∫ z : U, φ.val z.val ∂μ) ∧
      Tendsto (fun j => ∫ z : U, (φ j).val z.val ∂μ) atTop (𝓝 (∫ z, v z ∂μ)) ∧
      Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z) atTop
        (𝓝 (∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z))) ∧
      (∫ z, v z ∂μ) = ∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z) := by
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hPmeas : AEStronglyMeasurable P (volume.restrict Q) :=
    hRaw.1.1.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hP : MemLp P 2 (volume.restrict Q) := by
    apply MemLp.of_bound hPmeas d.height
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet |>.filter_mono
      (ae_mono (Measure.restrict_mono hQU le_rfl))] with z hz
    have hb := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 z hz
    change ‖P z‖ ≤ d.height
    rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact hb.2
  have hHm : MemLp H p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hRaw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergy
  have hHQ := hHm.mono_measure (Measure.restrict_mono hQU le_rfl)
  obtain ⟨μ,hμl,hμr,hsupp,hrep,hvi,hsource⟩ :=
    compactPotential_uniform_source_pairing hn p hp d H hRaw v φ hcont hconv
  have henergy := weak_pairing_tendsto_of_strong_tests p Q P H L D
    (fun j => (φ j).val) hP hHQ hL hD ht hg htlim hglim
  have heq (j : ℕ) : (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z) =
      ∫ z : U, (φ j).val z.val ∂μ := by
    calc
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P H (φ j).val
            (fun hzφ => hz (hsupport j hzφ)))
      _ = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P H (φ j).val
            (fun hzφ => hz (hQU (hsupport j hzφ))))).symm
      _ = _ := (hrep (φ j)).2
  have hsource' : Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z)
      atTop (𝓝 (∫ z : U, v z ∂μ)) := by
    simpa only [heq] using hsource
  have hidentity := tendsto_nhds_unique hsource' henergy
  exact ⟨μ,hμl,hμr,hsupp,hvi,fun φ => (hrep φ).2,hsource,henergy,hidentity⟩

private theorem height_comparison_forward_admissibility_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda τ a c : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hτ : 0 < τ)
    (hba : d.bottom < a) (hac : a < c)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) :
    ∃ GOne GLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) POne GOne ∧
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) PLambda GLambda ∧
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let D : PParabolic.Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z - q z)/τ)
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
      (lambda • (∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • GOne (z.1,s)) -
        ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • GLambda (z.1,s))
    let U := PParabolic.Capacity.continuation d
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let K : Set U := Subtype.val ⁻¹' d.compactSet
    Integrable (fun z => ‖GOne z‖ ^ p.val) (volume.restrict U) ∧
    Integrable (fun z => ‖GLambda z‖ ^ p.val) (volume.restrict U) ∧
    (∀ t ∈ Ioi d.bottom, (∀ j, t ≠ s j) →
      ContinuousOn (fun x => POne (x,t)) (PParabolic.euclideanBall d.radius) ∧
      ContinuousOn (fun x => PLambda (x,t)) (PParabolic.euclideanBall d.radius)) ∧
    ContinuousOn avg U ∧
    (∀ aa cc : ℝ, d.bottom < aa → aa < cc →
      ∀ χ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        tsupport χ ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo aa cc →
        (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo aa cc,
          avg z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z) =
          -(∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo aa cc, ((avg z-q z)/τ) * χ z)) ∧
    (∀ aa cc : ℝ, d.bottom < aa →
      MemLp (fun z => (avg z - q z)/τ) 2
        (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo aa cc))) ∧
    (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        HasDerivAt (fun t => avg (x,t)) ((avg (x,t)-q (x,t))/τ) t) ∧
    ContinuousOn (fun z : U => v z.val) K ∧
    MemLp D 2 (volume.restrict Q) ∧ MemLp G p.q (volume.restrict Q) ∧
    (∀ χ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ Q →
      (∫ z in Q, v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z) =
        -(∫ z in Q, D z * χ z)) ∧
    ∃ ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
      (∀ j, tsupport (ψ j).val ⊆ Q) ∧
      TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val) (fun z : U => v z.val) atTop K ∧
      (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2 (volume.restrict Q)) ∧
      (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q (volume.restrict Q)) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - D)
        2 (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - G)
        p.q (volume.restrict Q)) atTop (𝓝 0) ∧
      ∃ μOne μLambda : Measure U,
        IsLocallyFiniteMeasure μOne ∧ Measure.Regular μOne ∧ μOne.support ⊆ K ∧
        IsLocallyFiniteMeasure μLambda ∧ Measure.Regular μLambda ∧ μLambda.support ⊆ K ∧
        Integrable (fun z : U => v z.val) μOne ∧ Integrable (fun z : U => v z.val) μLambda ∧
        (∀ χ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne GOne χ z) = ∫ z : U, χ.val z.val ∂μOne) ∧
        (∀ χ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda GLambda χ z) = ∫ z : U, χ.val z.val ∂μLambda) ∧
        Tendsto (fun j => ∫ z : U, (ψ j).val z.val ∂μOne) atTop
          (𝓝 (∫ z : U, v z.val ∂μOne)) ∧
        Tendsto (fun j => ∫ z : U, (ψ j).val z.val ∂μLambda) atTop
          (𝓝 (∫ z : U, v z.val ∂μLambda)) ∧
        Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne GOne (ψ j).val z) atTop
          (𝓝 (∫ z in Q, -POne z * D z + inner ℝ (PParabolic.Equation.pFlux p (GOne z)) (G z))) ∧
        Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda GLambda (ψ j).val z) atTop
          (𝓝 (∫ z in Q, -PLambda z * D z + inner ℝ (PParabolic.Equation.pFlux p (GLambda z)) (G z))) ∧
        (∫ z : U, v z.val ∂μOne) =
          ∫ z in Q, -POne z * D z + inner ℝ (PParabolic.Equation.pFlux p (GOne z)) (G z) ∧
        (∫ z : U, v z.val ∂μLambda) =
          ∫ z in Q, -PLambda z * D z + inner ℝ (PParabolic.Equation.pFlux p (GLambda z)) (G z) ∧
        Tendsto (fun j => (-lambda) * (∫ z : U, (ψ j).val z.val ∂μOne)) atTop
          (𝓝 ((-lambda) * (∫ z : U, v z.val ∂μOne))) ∧
        Tendsto (fun j => (-lambda) * (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne GOne (ψ j).val z)) atTop
          (𝓝 ((-lambda) * (∫ z in Q, -POne z * D z + inner ℝ (PParabolic.Equation.pFlux p (GOne z)) (G z)))) ∧
        (-lambda) * (∫ z : U, v z.val ∂μOne) =
          (-lambda) * (∫ z in Q, -POne z * D z + inner ℝ (PParabolic.Equation.pFlux p (GOne z)) (G z)) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos, bottom_lt_top := d.bottom_lt_top,
      height_pos := by norm_num, isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos, bottom_lt_top := d.bottom_lt_top,
      height_pos := hlambda.1, isCompact := d.isCompact, subset := d.subset }
  let U := PParabolic.Capacity.continuation d
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
  have hQbounded : Bornology.IsBounded Q :=
    (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (Metric.isBounded_Ioo _ _)
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩
  have happrox := height_forward_approximation_with_source_energy hn p hp d lambda τ a c
    hlambda hτ hba hac N x0 r s T hr hst hK hKQ θ hθ hcθ hsθ
  have hcont := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous hn p hp d lambda τ
    hlambda hτ N x0 r s T hr hst hK θ hθ.continuous
  have htime := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_time_composition hn p hp d lambda hlambda hτ
    a c hba θ hθ hcθ hac hsθ
  dsimp only at happrox hcont htime
  obtain ⟨G1,G2,hR1,hR2,hE1,hE2,hvcont,hD,hG,φ,hSupp,hUni,hDt,hDx,hDconv,hGconv⟩ := happrox
  have hS1 := compactPotential_source_weak_pairing_limit hn p hp dOne Q hQbounded hQU
    G1 _ _ hR1 hE1 _ φ hvcont hUni hSupp hG hD hDt hDx hDconv hGconv
  have hS2 := compactPotential_source_weak_pairing_limit hn p hp dLambda Q hQbounded hQU
    G2 _ _ hR2 hE2 _ φ hvcont hUni hSupp hG hD hDt hDx hDconv hGconv
  obtain ⟨μ1,hμ1l,hμ1r,hμ1s,hμ1i,hμ1rep,hμ1lim,hE1lim,hE1eq⟩ := hS1
  obtain ⟨μ2,hμ2l,hμ2r,hμ2s,hμ2i,hμ2rep,hμ2lim,hE2lim,hE2eq⟩ := hS2
  refine ⟨G1,G2,hR1,hR2,hE1,hE2,?_,hcont.1,?_,?_,?_,hvcont,hD,hG,?_,φ,hSupp,hUni,hDt,hDx,hDconv,hGconv,
    μ1,μ2,hμ1l,hμ1r,hμ1s,hμ2l,hμ2r,hμ2s,hμ1i,hμ2i,hμ1rep,hμ2rep,
    hμ1lim,hμ2lim,hE1lim,hE2lim,hE1eq,hE2eq,hμ1lim.const_mul (-lambda),hE1lim.const_mul (-lambda),?_⟩
  · intro t ht hnot
    exact ⟨PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_spatial_continuity_off_bottoms hn p hp dOne
        N x0 r s T hr hst hK t ht hnot,
      PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_spatial_continuity_off_bottoms hn p hp dLambda
        N x0 r s T hr hst hK t ht hnot⟩
  · intro aa cc hba' hac' χ hχ hcχ hsχ
    let P1 : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let P2 : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * P1 z - P2 z
    have hsource1 := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dOne
    have hsource2 := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) dLambda
    have hm1 : AEStronglyMeasurable P1 ((volume.restrict (PParabolic.euclideanBall d.radius)).prod
        (volume.restrict (Ioi d.bottom))) := by
      rw [Measure.prod_restrict]
      exact hsource1.2.1.1.1
    have hm2 : AEStronglyMeasurable P2 ((volume.restrict (PParabolic.euclideanBall d.radius)).prod
        (volume.restrict (Ioi d.bottom))) := by
      rw [Measure.prod_restrict]
      exact hsource2.2.1.1.1
    have hbound := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_pointwise_bound hn p hp d lambda hlambda
    dsimp only at hbound
    have hw : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
        IntegrableOn (fun t => q (x,t) * Real.exp (-t/τ)) (Ioi d.bottom) := by
      filter_upwards [hm1.prodMk_left, hm2.prodMk_left,
        ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet] with x hx1 hx2 hxball
      have hm : AEStronglyMeasurable (fun t => q (x,t))
          (volume.restrict (Ioi d.bottom)) := (hx1.const_mul lambda).sub hx2
      have hb (t : ℝ) (ht : t ∈ Ioi d.bottom) : |q (x,t)| ≤ lambda :=
        hbound (x,t) ⟨hxball,ht⟩
      exact PParabolic.Capacity.Internal.Necessity.integrableOn_weighted_future_of_bounded hτ hm hb
    have hlp := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_memLp hn p hp d lambda hlambda hτ aa cc hba'
    dsimp only at hlp
    have heq := PParabolic.Capacity.Internal.Necessity.forward_exponential_cutoff_spacetime_parts (PParabolic.euclideanBall d.radius)
      d.bottom aa cc τ hτ hba' hac' q hw (fun _ => 1) contDiff_const χ hχ hcχ hsχ
    simp only [deriv_const, zero_mul, one_mul, zero_add] at heq
    exact heq hlp.2.2.1 hlp.2.2.2.1
  · intro aa cc hba'
    exact (PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_memLp hn p hp d lambda hlambda hτ aa cc hba').2.2.2.1
  · filter_upwards [htime.2.1] with x hx
    filter_upwards [hx] with t ht
    exact ht.1
  · intro χ hχ hc hs
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using (htime.2.2.2.2.2.2 χ hχ hc hs).1
  · exact congrArg (fun x : ℝ => (-lambda)*x) hE1eq

end Wiener.Necessity
end
