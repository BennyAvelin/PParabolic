/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CapacityLocality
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
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_capacity_eventually_stable_in_balls {n : ℕ} (hn : 2 ≤ n)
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
  apply PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_locality hn p.val (Or.inr p.property) d d'
    (hdK.trans hd'K.symm) O hO
    (by simpa only [PParabolic.Capacity.continuation,hdb] using hOΩ)
    (by simpa only [PParabolic.Capacity.continuation,hd'b] using hOΩ')
    (by simpa only [hdK] using hKO)
  filter_upwards [hPE] with z hz
  simpa only [PParabolic.Capacity.obstacle,hdK,hd'K,hda,hd'a,hdb,hd'b] using congrArg EReal.toReal hz

end Wiener.Capacity
