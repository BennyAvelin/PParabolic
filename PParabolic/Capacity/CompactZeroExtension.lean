/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.FiniteCapacityStabilization
import PParabolic.Capacity.CompactReductionWeak
import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.Capacity.WholeSpace.WholeSpaceStabilization
public import PParabolic.Capacity.WholeSpace.WholeSpaceCompactApproximationOuterLimitUse
import PParabolic.Capacity.DecreasingCompactCutoffs
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal
namespace Wiener.Capacity

private theorem compact_support_time_window {n : ℕ} (R b T : ℝ) (hbT : b < T)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSbox : S ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T) :
    ∃ t₁ t₂ : ℝ, b < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < T ∧
      S ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
  by_cases hne : S.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨y,hy,hmax⟩ := hS.exists_isMaxOn hne continuous_snd.continuousOn
    refine ⟨x.2,y.2,(hSbox hx).2.1,?_,(hSbox hy).2.2,?_⟩
    · exact hmin hy
    · intro z hz
      exact ⟨(hSbox hz).1,hmin hz,hmax hz⟩
  · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨(b+T)/2,(b+T)/2,by linarith,le_rfl,by linarith,?_⟩
    rw [hSempty]
    exact empty_subset _

/-- Finite-ball compact capacities stabilize at a radius depending only on
p, the source height and its enclosing spatial and time bounds. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_potential_zero_extension_stabilizes {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3
    ∀ d d' : PParabolic.CapacityDatum n,
      d.compactSet = K → d'.compactSet = K → d.height = a → d'.height = a →
      d.bottom = b → d'.bottom = b → L₀ ≤ d.radius → d.radius ≤ d'.radius →
      t₂ < d.top → t₂ < d'.top →
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d.radius) b (t₂+1),
        PParabolic.balayage p.val d.radius d.bottom (PParabolic.Capacity.obstacle d) z =
          PParabolic.balayage p.val d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z) ∧
      (∀ z ∈ (PParabolic.euclideanBall d'.radius \ closure (PParabolic.euclideanBall d.radius)) ×ˢ Ioo b (t₂+1),
        PParabolic.balayage p.val d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z = 0) ∧
      (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) d)
          (Subtype.val ⁻¹' d.compactSet) =
        (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) d')
          (Subtype.val ⁻¹' d'.compactSet) := by
  classical
  dsimp only
  let T := t₂ + 1
  let R' := R + 1
  let C : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R' ×ˢ Ioo b T
  have hR' : 0 < R' := by dsimp [R']; linarith
  have hbT : b < T := by dsimp [T]; linarith
  have hCopen : IsOpen C := (PParabolic.Analysis.isOpen_euclideanBall R').prod isOpen_Ioo
  have hKC : K ⊆ C := by
    intro z hz
    have h := hKbox hz
    have hx : PParabolic.spatialLength z.1 < R := h.1
    refine ⟨?_,hbt₁.trans_le h.2.1,by dsimp [T]; linarith [h.2.2]⟩
    change PParabolic.spatialLength z.1 < R + 1
    linarith
  obtain ⟨h,S,hScompact,hSC,hcut,hanti,hevent⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs C hCopen K hK hKC
  obtain ⟨s₁,s₂,hbs₁,hs₁s₂,hs₂T,hSwindow⟩ :=
    Wiener.Capacity.compact_support_time_window R' b T hbT S hScompact hSC
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => a * h j z
  have hψcont (j : ℕ) : Continuous (ψ j) := continuous_const.mul (hcut j).1.continuous
  have hψsupport (j : ℕ) : tsupport (ψ j) ⊆ S :=
    tsupport_mul_subset_right.trans (hcut j).2.2.1
  have hψbounds (j : ℕ) (z : PParabolic.Space n × ℝ) : 0 ≤ ψ j z ∧ ψ j z ≤ a := by
    have h := (hcut j).2.2.2.2 z
    exact ⟨mul_nonneg ha.le h.1, by simpa [ψ] using mul_le_mul_of_nonneg_left h.2 ha.le⟩
  have hψK (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : ψ j z = a := by
    have hz1 : h j z = 1 := interior_subset (s := {z | h j z = 1}) ((hcut j).2.2.2.1 hz)
    simp [ψ,hz1]
  have hψanti (z : PParabolic.Space n × ℝ) : Antitone (fun j => ψ j z) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (hanti z hij) ha.le
  have hInter : (⋂ j, tsupport (ψ j)) = K := by
    ext z
    constructor
    · intro hz
      by_contra hzK
      have hO : IsOpen ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := isOpen_compl_singleton
      have hKO : K ⊆ ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := by
        intro y hy hyz
        exact hzK (by simpa only [Set.mem_singleton_iff] using hyz ▸ hy)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hevent ({z}ᶜ) hO hKO)
      have hzN : z ∈ tsupport (h N) := tsupport_mul_subset_right (by simpa only [ψ] using ((Set.mem_iInter.mp hz) N))
      exact hN N le_rfl hzN (by simp)
    · intro hzK
      apply Set.mem_iInter.mpr
      intro j
      apply subset_tsupport
      change ψ j z ≠ 0
      rw [hψK j z hzK]
      exact ha.ne'
  have hprop := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property R' a b T ha.le hbT.le
  intro d d' hdK hd'K hda hd'a hdb hd'b hL hLL' _hdt _hd't
  have hLR : R' < d.radius := by dsimp [R',T] at hprop ⊢; linarith
  have hLR' : R' < d'.radius := hLR.trans_le hLL'
  have hLlarge : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val R' a b T + 2 < d.radius := by
    dsimp [R',T] at hL ⊢
    linarith
  let O : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d.radius) b T
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder d.radius b
  let Ω' : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder d'.radius b
  have hO : IsOpen O := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hOΩ : O ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hOΩ' : O ⊆ Ω' := fun _ hz => ⟨lt_of_lt_of_le hz.1 hLL',hz.2.1⟩
  have hSO : S ⊆ O := by
    intro z hz
    have h := hSC hz
    exact ⟨lt_trans h.1 hLR,h.2⟩
  have hKΩ : K ⊆ Ω := hKC.trans (fun _ hz => ⟨lt_trans hz.1 hLR,hz.2.1⟩)
  have hKΩ' : K ⊆ Ω' := hKC.trans (fun _ hz => ⟨lt_trans hz.1 hLR',hz.2.1⟩)
  have hSΩ : S ⊆ Ω := hSO.trans hOΩ
  have hSΩ' : S ⊆ Ω' := hSO.trans hOΩ'
  have hKO : K ⊆ O := hKC.trans (fun _ hz => ⟨lt_trans hz.1 hLR,hz.2⟩)
  have hE := PParabolic.Capacity.Internal.Necessity.decreasing_outer_obstacle_E10_application_source hn p.val (Or.inr p.property)
    d.radius b a d.radius_pos ha.le K hK hKΩ S hScompact hSΩ ψ
    hψcont hψsupport hψbounds hψK hψanti hInter
  have hE' := PParabolic.Capacity.Internal.Necessity.decreasing_outer_obstacle_E10_application_source hn p.val (Or.inr p.property)
    d'.radius b a d'.radius_pos ha.le K hK hKΩ' S hScompact hSΩ' ψ
    hψcont hψsupport hψbounds hψK hψanti hInter
  obtain ⟨_U,_G,_H,_μ,_ν,_u,_μS,_hp,_hm,_hr,hlim,_hrest⟩ := hE
  obtain ⟨_U',_G',_H',_μ',_ν',_u',_μS',_hp',_hm',_hr',hlim',_hrest'⟩ := hE'
  have hψeq (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ O) :
      PParabolic.balayage p.val d.radius b (ψ j) z =
        PParabolic.balayage p.val d'.radius b (ψ j) z := by
    have hstab := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn p R' d.radius d'.radius a b s₁ s₂ T
      hR' hbs₁ hs₁s₂ hs₂T hLlarge hLL' (ψ j) (hψcont j) (hψbounds j)
      ((hψsupport j).trans hSwindow)
    obtain ⟨_hfam,_hfin,_hlong,_hcont,U,V,_hUc,_hVc,hred,hred',hext⟩ := hstab
    have hz' : z.1 ∈ PParabolic.euclideanBall d'.radius := lt_of_lt_of_le hz.1 hLL'
    have ht : z.2 ∈ Icc b T := ⟨hz.2.1.le,hz.2.2.le⟩
    have he := congrFun (hext z.2 ht) z.1
    rw [indicator_of_mem hz.1,indicator_of_mem hz'] at he
    exact (hred z ⟨hz.1,hz.2.1,hz.2.2.le⟩).2.1.trans
      ((congrArg (fun x : ℝ => (x : EReal)) he).trans
        (hred' z ⟨hz',hz.2.1,hz.2.2.le⟩).2.1.symm)
  have hPE : ∀ᵐ z ∂volume.restrict O,
      PParabolic.balayage p.val d.radius b (K.indicator (fun _ => a)) z =
        PParabolic.balayage p.val d'.radius b (K.indicator (fun _ => a)) z := by
    have hlimO := hlim.filter_mono (ae_mono (Measure.restrict_mono hOΩ le_rfl))
    have hlimO' := hlim'.filter_mono (ae_mono (Measure.restrict_mono hOΩ' le_rfl))
    filter_upwards [hlimO,hlimO',ae_restrict_mem hO.measurableSet] with z hz hz' hzo
    have heq : (fun j => PParabolic.balayage p.val d.radius b (ψ j) z) =
        (fun j => PParabolic.balayage p.val d'.radius b (ψ j) z) := funext (fun j => hψeq j z hzo)
    rw [heq] at hz
    exact tendsto_nhds_unique hz hz'
  have hO₁ : O ⊆ PParabolic.Capacity.continuation d := by simpa only [PParabolic.Capacity.continuation,hdb] using hOΩ
  have hO₂ : O ⊆ PParabolic.Capacity.continuation d' := by simpa only [PParabolic.Capacity.continuation,hd'b] using hOΩ'
  obtain ⟨_hs₁,u₁,hu₁rep,_hu₁weak,hu₁canon⟩ := PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p.val (Or.inr p.property) d
  obtain ⟨_hs₂,u₂,hu₂rep,_hu₂weak,hu₂canon⟩ := PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p.val (Or.inr p.property) d'
  have huAE : u₁ =ᵐ[volume.restrict O] u₂ := by
    filter_upwards [hPE,ae_restrict_mem hO.measurableSet] with z hz hzO
    apply EReal.coe_injective
    calc
      (u₁ z : EReal) = PParabolic.balayage p.val d.radius d.bottom (PParabolic.Capacity.obstacle d) z := hu₁rep ⟨z,hO₁ hzO⟩
      _ = PParabolic.balayage p.val d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z := by
        simpa only [PParabolic.Capacity.obstacle,hdK,hd'K,hda,hd'a,hdb,hd'b] using hz
      _ = (u₂ z : EReal) := (hu₂rep ⟨z,hO₂ hzO⟩).symm
  have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ O) :
      PParabolic.balayage p.val d.radius d.bottom (PParabolic.Capacity.obstacle d) z =
        PParabolic.balayage p.val d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z := by
    calc
      _ = PParabolic.essLiminf (PParabolic.Capacity.continuation d) u₁ ⟨z,hO₁ hz⟩ :=
        (hu₁canon ⟨z,hO₁ hz⟩).symm
      _ = PParabolic.essLiminf O u₁ ⟨z,hz⟩ :=
        (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open (PParabolic.Capacity.continuation d) O hO hO₁ u₁ z hz (hO₁ hz)).1.symm
      _ = PParabolic.essLiminf O u₂ ⟨z,hz⟩ :=
        PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae O huAE ⟨z,hz⟩
      _ = PParabolic.essLiminf (PParabolic.Capacity.continuation d') u₂ ⟨z,hO₂ hz⟩ :=
        (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open (PParabolic.Capacity.continuation d') O hO hO₂ u₂ z hz (hO₂ hz)).1
      _ = _ := hu₂canon ⟨z,hO₂ hz⟩
  let Z : Set (PParabolic.Space n × ℝ) := (PParabolic.euclideanBall d'.radius \ closure (PParabolic.euclideanBall d.radius)) ×ˢ Ioo b T
  have hZ : IsOpen Z := ((PParabolic.Analysis.isOpen_euclideanBall d'.radius).sdiff isClosed_closure).prod isOpen_Ioo
  have hZΩ' : Z ⊆ Ω' := fun _ hz => ⟨hz.1.1,hz.2.1⟩
  have hZ₂ : Z ⊆ PParabolic.Capacity.continuation d' := by simpa only [PParabolic.Capacity.continuation,hd'b] using hZΩ'
  have hψzero (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Z) :
      PParabolic.balayage p.val d'.radius b (ψ j) z = 0 := by
    have hstab := PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn p R' d.radius d'.radius a b s₁ s₂ T
      hR' hbs₁ hs₁s₂ hs₂T hLlarge hLL' (ψ j) (hψcont j) (hψbounds j)
      ((hψsupport j).trans hSwindow)
    obtain ⟨_hfam,_hfin,_hlong,_hcont,U,V,_hUc,_hVc,_hred,hred',hext⟩ := hstab
    have hnot : z.1 ∉ PParabolic.euclideanBall d.radius := fun hx => hz.1.2 (subset_closure hx)
    have he := congrFun (hext z.2 ⟨hz.2.1.le,hz.2.2.le⟩) z.1
    rw [indicator_of_notMem hnot, indicator_of_mem hz.1.1] at he
    calc
      _ = (V z : EReal) := (hred' z ⟨hz.1.1,hz.2.1,hz.2.2.le⟩).2.1
      _ = 0 := by rw [← he]; rfl
  have hPEzero : ∀ᵐ z ∂volume.restrict Z,
      PParabolic.balayage p.val d'.radius b (K.indicator (fun _ => a)) z = 0 := by
    have hlimZ := hlim'.filter_mono (ae_mono (Measure.restrict_mono hZΩ' le_rfl))
    filter_upwards [hlimZ,ae_restrict_mem hZ.measurableSet] with z hz hzZ
    have hzero : Tendsto (fun j => PParabolic.balayage p.val d'.radius b (ψ j) z)
        atTop (𝓝 (0 : EReal)) := by
      simpa only [hψzero _ z hzZ] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : EReal)) atTop (𝓝 0))
    exact tendsto_nhds_unique hz hzero
  have hu₂zero : u₂ =ᵐ[volume.restrict Z] (fun _ => 0) := by
    filter_upwards [hPEzero,ae_restrict_mem hZ.measurableSet] with z hz hzZ
    apply EReal.coe_injective
    calc
      (u₂ z : EReal) = PParabolic.balayage p.val d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z := hu₂rep ⟨z,hZ₂ hzZ⟩
      _ = 0 := by simpa only [PParabolic.Capacity.obstacle,hd'K,hd'a,hd'b] using hz
      _ = ((0 : ℝ) : EReal) := rfl
  have hzero (z : PParabolic.Space n × ℝ) (hz : z ∈ Z) :
      PParabolic.balayage p.val d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z = 0 := by
    calc
      _ = PParabolic.essLiminf (PParabolic.Capacity.continuation d') u₂ ⟨z,hZ₂ hz⟩ :=
        (hu₂canon ⟨z,hZ₂ hz⟩).symm
      _ = PParabolic.essLiminf Z u₂ ⟨z,hz⟩ :=
        (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open (PParabolic.Capacity.continuation d') Z hZ hZ₂ u₂ z hz (hZ₂ hz)).1.symm
      _ = PParabolic.essLiminf Z (fun _ => (0 : ℝ)) ⟨z,hz⟩ :=
        PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Z hu₂zero ⟨z,hz⟩
      _ = (0 : EReal) := by
        simpa only [EReal.coe_zero] using
          PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt Z hZ (fun _ => (0 : ℝ)) ⟨z,hz⟩ continuousAt_const
  refine ⟨hpoint, hzero, ?_⟩
  exact PParabolic.Capacity.Internal.Capacity.compact_capacity_eventually_stable_in_balls hn p R a b t₁ t₂ hR ha hbt₁ ht₁t₂ K hK hKbox
    d d' hdK hd'K hda hd'a hdb hd'b hL hLL' _hdt _hd't

end Wiener.Capacity
