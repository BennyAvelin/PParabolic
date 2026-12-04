/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Regular.BarrierLocalityPasting
public import PParabolic.Boundary.Regular.BarrierLocalityForward
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Filter Wiener
open scoped Topology
namespace Wiener.Comparison

/-- The source's truncated distance glues continuously across the interface. -/
private theorem barrier_locality_distance_extension {n : ℕ}
    (U B : Set (PParabolic.Space n × ℝ)) (hB : IsOpen B) (ξ : PParabolic.Space n × ℝ)
    (hξB : ξ ∈ B) (d : PParabolic.Space n × ℝ → ℝ) (m : ℝ) (hm : 0 < m)
    (hd : ContinuousOn d (closure (U ∩ B)))
    (hzero : ∀ z ∈ closure (U ∩ B), 0 ≤ d z ∧ (d z = 0 ↔ z = ξ))
    (hinterface : ∀ z ∈ closure (U ∩ B) ∩ frontier B, m ≤ d z) :
    let dt : PParabolic.Space n × ℝ → ℝ := by classical exact fun z => if z ∈ B then min (d z) m else m
    ContinuousOn dt (closure U) ∧
    (∀ z ∈ closure U, 0 ≤ dt z ∧ (dt z = 0 ↔ z = ξ)) := by
  classical
  let G := U ∩ B
  let dt : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ B then min (d z) m else m
  have hclB (z : PParabolic.Space n × ℝ) (hz : z ∈ closure U) (hzB : z ∈ B) : z ∈ closure G := by
    apply mem_closure_iff_nhds.mpr
    intro N hN
    obtain ⟨y,hyN,hyU⟩ := mem_closure_iff_nhds.mp hz (N ∩ B)
      (inter_mem hN (hB.mem_nhds hzB))
    exact ⟨y,hyN.1,hyU,hyN.2⟩
  have hGsub : closure G ⊆ closure U := closure_mono inter_subset_left
  have hGsubB : closure G ⊆ closure B := closure_mono inter_subset_right
  have hval (z : PParabolic.Space n × ℝ) (hz : z ∈ closure G) : dt z = min (d z) m := by
    by_cases hzB : z ∈ B
    · simp [dt,hzB]
    · have hzfront : z ∈ frontier B := by rw [hB.frontier_eq]; exact ⟨hGsubB hz,hzB⟩
      have hmd := hinterface z ⟨hz,hzfront⟩
      simp [dt,hzB,min_eq_right hmd]
  have hcG : ContinuousOn dt (closure G) :=
    (hd.inf continuousOn_const).congr (fun z hz => hval z hz)
  have hcO : ContinuousOn dt (closure U ∩ Bᶜ) :=
    (continuousOn_const (c := m)).congr (fun z hz => by
      have hnot : z ∉ B := hz.2
      simp [dt,hnot])
  have hcover : closure G ∪ (closure U ∩ Bᶜ) = closure U := by
    apply Set.Subset.antisymm
    · exact union_subset hGsub inter_subset_left
    · intro z hz
      by_cases hzB : z ∈ B
      · exact Or.inl (hclB z hz hzB)
      · exact Or.inr ⟨hz,hzB⟩
  have hc := hcG.union_of_isClosed hcO isClosed_closure
    (isClosed_closure.inter hB.isClosed_compl)
  rw [hcover] at hc
  refine ⟨hc, ?_⟩
  intro z hz
  by_cases hzB : z ∈ B
  · have hzG := hclB z hz hzB
    have hz0 := hzero z hzG
    have hnon : 0 ≤ dt z := by simp [dt,hzB,le_min hz0.1 hm.le]
    refine ⟨hnon, ?_⟩
    constructor
    · intro h
      by_contra hne
      have hdpos : 0 < d z := lt_of_le_of_ne hz0.1 (Ne.symm (fun hd0 => hne (hz0.2.mp hd0)))
      have hh : 0 < dt z := by simp [dt,hzB,lt_min hdpos hm]
      linarith
    · intro he
      have hd0 : d z = 0 := hz0.2.mpr he
      simp [hzB,hd0,hm.le]
  · refine ⟨?_,?_⟩
    · simpa [dt,hzB] using hm.le
    · constructor
      · intro he
        have : m = 0 := by simpa [dt,hzB] using he
        linarith
      · intro he
        subst z
        exact (hzB hξB).elim

/-- The source pasting is positive and retains the local zero limit. -/
private theorem barrier_locality_paste_positive_zero {n : ℕ} (p : PParabolic.Exponent)
    (U B : Set (PParabolic.Space n × ℝ)) (hB : IsOpen B) (ξ : PParabolic.Space n × ℝ)
    (hξB : ξ ∈ B) (w : ℕ → PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p (U ∩ B) ξ w) (j : ℕ) (a : ℝ) (ha : 0 < a) :
    (∀ z ∈ U, 0 < PParabolic.Dirichlet.Internal.Comparison.pastedMinimum (U ∩ B) (fun _ => (a : EReal)) (w j) z) ∧
    Tendsto (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum (U ∩ B) (fun _ => (a : EReal)) (w j))
      (𝓝[U] ξ) (𝓝 0) := by
  classical
  have haE : (0 : EReal) < (a : EReal) := EReal.coe_pos.mpr ha
  constructor
  · intro z hz
    by_cases hzG : z ∈ U ∩ B
    · simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,hzG] using lt_min haE ((hw.1 j).1 z hzG)
    · simpa [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,hzG] using haE
  · have hBnhds : B ∈ 𝓝 ξ := hB.mem_nhds hξB
    have hBU : B ∈ 𝓝[U] ξ := (Filter.eventually_of_mem hBnhds (fun _ h => h)).filter_mono nhdsWithin_le_nhds
    have hfilters : 𝓝[U ∩ B] ξ = 𝓝[U] ξ := by
      simpa only [inter_comm] using (nhdsWithin_inter_of_mem hBU)
    have hW : Tendsto (w j) (𝓝[U] ξ) (𝓝 0) := by
      simpa only [hfilters] using (hw.1 j).2.2
    have hmin : Tendsto (fun z => min (a : EReal) (w j z)) (𝓝[U] ξ) (𝓝 0) := by
      have hh := (tendsto_const_nhds : Tendsto (fun _ : PParabolic.Space n × ℝ => (a : EReal)) (𝓝[U] ξ) (𝓝 (a : EReal))).min hW
      simpa [min_eq_right haE.le] using hh
    apply hmin.congr'
    filter_upwards [self_mem_nhdsWithin,hBU] with z hzU hzB
    simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,hzU,hzB]

/-- A superparabolic pasted minimum is continuous when the local factor is. -/
private theorem pasted_constant_continuous_of_super {n : ℕ} (p : PParabolic.Exponent)
    (U G : Set (PParabolic.Space n × ℝ)) (hG : IsOpen G)
    (v : PParabolic.Space n × ℝ → EReal) (hv : ContinuousOn v G) (c : ℝ)
    (hsuper : PParabolic.IsSuperparabolic p U (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) v)) :
    ContinuousOn (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) v) U := by
  classical
  intro z hz
  by_cases hzG : z ∈ G
  · have hGn : G ∈ 𝓝 z := hG.mem_nhds hzG
    have hh : ContinuousWithinAt (fun y => min (c : EReal) (v y)) G z :=
      (continuousOn_const.inf hv) z hzG
    have hh' : ContinuousWithinAt (fun y => min (c : EReal) (v y)) U z :=
      hh.continuousAt hGn |>.continuousWithinAt
    apply hh'.congr_of_eventuallyEq
    · have hGe : ∀ᶠ y in 𝓝[U] z, y ∈ G :=
        (Filter.eventually_of_mem hGn (fun _ hy => hy)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hGe] with y hy
      simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,hy]
    · simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,hzG]
  · have hzval : PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) v z = (c : EReal) := by
      simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,hzG]
    change Tendsto (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) v) (𝓝[U] z)
      (𝓝 (PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) v z))
    apply tendsto_order.2
    constructor
    · intro a ha
      exact (lowerSemicontinuousWithinAt_iff.mp (hsuper.1 z hz)) a ha
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with y _hy
      have hle : PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (c : EReal)) v y ≤ (c : EReal) := by
        by_cases hyG : y ∈ G
        · simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,hyG]
        · simp [PParabolic.Dirichlet.Internal.Comparison.pastedMinimum,hyG]
      rw [hzval] at ha
      exact lt_of_le_of_lt hle ha

/-- The source's local family pastes to a strong global barrier family. -/
private theorem barrier_locality_reverse_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U B : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) (hB : IsOpen B) (ξ : PParabolic.Space n × ℝ)
    (hξ : ξ ∈ frontier U) (hξB : ξ ∈ B)
    (w : ℕ → PParabolic.Space n × ℝ → EReal) (d : PParabolic.Space n × ℝ → ℝ)
    (hw : PParabolic.Supersolutions.Internal.Comparison.IsBarrierFamily p (U ∩ B) ξ w)
    (hwcont : ∀ j, ContinuousOn (w j) (U ∩ B))
    (hd : ContinuousOn d (closure (U ∩ B)))
    (hzero : ∀ z ∈ closure (U ∩ B), 0 ≤ d z ∧ (d z = 0 ↔ z = ξ))
    (hgrowth : ∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ U ∩ B, ((k : ℝ)*d z : EReal) ≤ w j z) :
    let G := U ∩ B
    let I := closure G ∩ frontier B
    ∃ m : ℝ, 0 < m ∧
      (I.Nonempty → ∃ z ∈ I, d z = m ∧ ∀ y ∈ I, m ≤ d y) ∧
      (I = ∅ → m = 1) ∧
      ∃ (dt : PParabolic.Space n × ℝ → ℝ) (J : ℕ → ℕ) (W : ℕ → PParabolic.Space n × ℝ → EReal),
        (∀ z ∈ closure U, dt z = (by classical exact if z ∈ B then min (d z) m else m)) ∧
        ContinuousOn dt (closure U) ∧
        (∀ z ∈ closure U, 0 ≤ dt z ∧ (dt z = 0 ↔ z = ξ)) ∧
        (∀ (j : ℕ) z, W j z = PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (((j+1 : ℝ)*m : ℝ) : EReal)) (w (J j)) z) ∧
        (∀ (j : ℕ) z, z ∈ G → (((j+1 : ℝ)*d z : ℝ) : EReal) ≤ w (J j) z) ∧
        (∀ (j : ℕ) z, z ∈ I → (((j+1 : ℝ)*m : ℝ) : EReal) ≤
          Filter.liminf (w (J j)) (𝓝[G] z)) ∧
        (∀ (j : ℕ) z, z ∈ G → W j z = min (w (J j) z) (((j+1 : ℝ)*m : ℝ) : EReal)) ∧
        (∀ (j : ℕ) z, z ∈ U → z ∉ B → W j z = (((j+1 : ℝ)*m : ℝ) : EReal)) ∧
        (∀ (j : ℕ) z, z ∈ U → (((j+1 : ℝ)*dt z : ℝ) : EReal) ≤ W j z) ∧
        (∀ j, ContinuousOn (W j) U ∧ PParabolic.IsSuperparabolic p U (W j) ∧
          (∀ z ∈ U, 0 < W j z) ∧ Tendsto (W j) (𝓝[U] ξ) (𝓝 0)) ∧
        PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p U ξ W ∧
        PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨ξ,hξ⟩ := by
  classical
  let G := U ∩ B
  let I := closure G ∩ frontier B
  have hG : IsOpen G := hU.inter hB
  obtain ⟨m,hm,hmmin,hmempty,hmuse⟩ :=
    PParabolic.Boundary.Internal.Comparison.barrier_locality_pasting_use_source hn p hp U B hU hbdd hB ξ hξ hξB w d hw hwcont hd hzero hgrowth
  have hinterface : ∀ z ∈ I, m ≤ d z := by
    by_cases hI : I.Nonempty
    · obtain ⟨_z,_hz,_he,hmin⟩ := hmmin hI
      intro y hy
      exact hmin y hy
    · have he : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hI
      simp [he]
  let dt : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ B then min (d z) m else m
  have hdt := barrier_locality_distance_extension U B hB ξ hξB d m hm hd hzero hinterface
  choose J hbound hins hout hsuper using fun j : ℕ => hmuse (j+1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hbound hins hout hsuper
  let W : ℕ → PParabolic.Space n × ℝ → EReal := fun j =>
    PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (((j+1 : ℝ)*m : ℝ) : EReal)) (w (J j))
  have hWposzero (j : ℕ) := barrier_locality_paste_positive_zero p U B hB ξ hξB w hw (J j)
    ((j+1 : ℝ)*m) (by positivity)
  have hinterfaceBound (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ I) :
      (((j+1 : ℝ)*m : ℝ) : EReal) ≤ Filter.liminf (w (J j)) (𝓝[G] z) := by
    have hzG : z ∈ closure G := hz.1
    let : (𝓝[G] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzG
    have ht : Tendsto (fun y => (((j+1 : ℝ)*d y : ℝ) : EReal))
        (𝓝[G] z) (𝓝 (((j+1 : ℝ)*d z : ℝ) : EReal)) :=
      ((continuous_coe_real_ereal.comp_continuousOn (continuousOn_const.mul hd)) z hzG).mono_left
        (nhdsWithin_mono z subset_closure)
    have hev : (fun y => (((j+1 : ℝ)*d y : ℝ) : EReal)) ≤ᶠ[𝓝[G] z] w (J j) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hbound j y hy
    have hlim := Filter.liminf_le_liminf hev
    rw [ht.liminf_eq] at hlim
    have hk : (0 : ℝ) ≤ j+1 := by positivity
    exact (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (hinterface z hz) hk)).trans hlim
  have hWcont (j : ℕ) : ContinuousOn (W j) U :=
    pasted_constant_continuous_of_super p U G hG (w (J j)) (hwcont (J j)) ((j+1 : ℝ)*m) (hsuper j)
  have hWbound (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (((j+1 : ℝ)*dt z : ℝ) : EReal) ≤ W j z := by
    have hk : (0 : ℝ) ≤ j+1 := by positivity
    by_cases hzG : z ∈ G
    · have hzB : z ∈ B := hzG.2
      have hmin1 : (j+1 : ℝ)*min (d z) m ≤ (j+1 : ℝ)*d z :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hk
      have hmin2 : (j+1 : ℝ)*min (d z) m ≤ (j+1 : ℝ)*m :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hk
      change (((j+1 : ℝ)*dt z : ℝ) : EReal) ≤
        PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (((j+1 : ℝ)*m : ℝ) : EReal)) (w (J j)) z
      rw [hins j z hzG]
      simp only [dt, if_pos hzB]
      exact le_min ((EReal.coe_le_coe_iff.mpr hmin1).trans (hbound j z hzG))
        (EReal.coe_le_coe_iff.mpr hmin2)
    · have hzB : z ∉ B := fun hb => hzG ⟨hz,hb⟩
      change (((j+1 : ℝ)*dt z : ℝ) : EReal) ≤
        PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G (fun _ => (((j+1 : ℝ)*m : ℝ) : EReal)) (w (J j)) z
      rw [hout j z hz hzB]
      simp [dt,hzB]
  have hgW : ∀ k : ℕ, 1 ≤ k → ∃ j, ∀ z ∈ U, ((k : ℝ)*dt z : EReal) ≤ W j z := by
    intro k _hk
    refine ⟨k, ?_⟩
    intro z hz
    have hreal : (k : ℝ)*dt z ≤ (k+1 : ℝ)*dt z := by
      have hd0 := (hdt.2 z (subset_closure hz)).1
      nlinarith
    exact (EReal.coe_le_coe_iff.mpr hreal).trans (hWbound k z hz)
  have hsep := PParabolic.Boundary.Internal.Comparison.strong_growth_boundary_separation_on_closure U hbdd ξ dt hdt.1 hdt.2 W hgW
  have hstrong : PParabolic.Supersolutions.Internal.Comparison.IsStrongBarrierFamily p U ξ W := by
    refine ⟨⟨?_,hsep⟩,hWcont,dt,hdt.1,hdt.2,hgW⟩
    intro j
    exact ⟨(hWposzero j).1,hsuper j,(hWposzero j).2⟩
  have hregular := ((PParabolic.Boundary.Internal.Comparison.barrier_characterization_source hn p hp U hne hU hbdd ξ hξ).2).mpr ⟨W,hstrong⟩
  refine ⟨m,hm,hmmin,hmempty,dt,J,W,?_,hdt.1,hdt.2,?_,?_,hinterfaceBound,?_,?_,hWbound,?_,hstrong,hregular⟩
  · intro z _hz
    rfl
  · intro j z
    rfl
  · intro j z hz
    exact hbound j z hz
  · intro j z hz
    exact hins j z hz
  · intro j z hz hnot
    exact hout j z hz hnot
  · intro j
    exact ⟨hWcont j,hsuper j,(hWposzero j).1,(hWposzero j).2⟩

/-- Regularity is local for the source Euclidean ball intersection. -/
theorem _root_.PParabolic.Boundary.Internal.Comparison.barrier_locality_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hne : U.Nonempty) (hopen : IsOpen U)
    (hbdd : Bornology.IsBounded U) (ξ c : PParabolic.Space n × ℝ) (r : ℝ)
    (hξ : ξ ∈ frontier U) (hξball : ξ ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall c r) :
    let G := U ∩ PParabolic.Analysis.Internal.Comparison.spaceTimeBall c r
    ∃ hξG : ξ ∈ frontier G,
      (PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p U ⟨ξ,hξ⟩ ↔
       PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p G ⟨ξ,hξG⟩) := by
  let B := PParabolic.Analysis.Internal.Comparison.spaceTimeBall c r
  let G := U ∩ B
  have hBopen : IsOpen B := PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall c r
  have hGopen : IsOpen G := hopen.inter hBopen
  have hGcl : ξ ∈ closure G := by
    apply mem_closure_iff_nhds.mpr
    intro N hN
    have hnb : N ∩ B ∈ 𝓝 ξ := inter_mem hN (hBopen.mem_nhds hξball)
    obtain ⟨z,hzN,hzU⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hξ) (N ∩ B) hnb
    exact ⟨z,hzN.1,hzU,hzN.2⟩
  have hnotU : ξ ∉ U := by
    rw [hopen.frontier_eq] at hξ
    exact hξ.2
  have hξG : ξ ∈ frontier G := by
    rw [hGopen.frontier_eq]
    exact ⟨hGcl,fun h => hnotU h.1⟩
  have hGne : G.Nonempty := by
    by_contra h
    have he : G = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [he,closure_empty] at hGcl
    exact hGcl
  refine ⟨hξG, ?_⟩
  constructor
  · intro hreg
    obtain ⟨_hξG,_hfamily,hregG⟩ :=
      PParabolic.Boundary.Internal.Comparison.barrier_locality_forward_source hn p hp U hne hopen hbdd ξ c r hξ hξball hreg
    exact hregG
  · intro hregG
    obtain ⟨w,hw⟩ := ((PParabolic.Boundary.Internal.Comparison.barrier_characterization_source hn p hp G hGne hGopen
      (hbdd.subset inter_subset_left) ξ hξG).2).mp hregG
    obtain ⟨d,hd,hzero,hgrowth⟩ := hw.2.2
    have h := Wiener.Comparison.barrier_locality_reverse_source hn p hp U B hne hopen hbdd hBopen ξ hξ hξball
      w d hw.1 hw.2.1 hd hzero hgrowth
    obtain ⟨_m,_hm,_hmmin,_hmempty,_dt,_J,_W,_heq,_hc,_hz,_hshape,_hbound,_hinterface,_hin,_hout,_hg,_hregularity,_hs,hreg⟩ := h
    exact hreg

end Wiener.Comparison
