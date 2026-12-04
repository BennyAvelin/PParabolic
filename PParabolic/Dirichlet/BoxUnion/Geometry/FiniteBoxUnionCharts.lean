/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.LipschitzBoundary
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set Wiener
open scoped Topology
namespace Wiener.Comparison

/-- Closure membership retains the non-strict coordinate inequalities. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds {n : ℕ} (a b : PParabolic.Space n)
    {x : PParabolic.Space n} (hx : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b)) :
    ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  have hc : IsClosed {y : PParabolic.Space n | ∀ i, a i ≤ y i ∧ y i ≤ b i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
  have hs : PParabolic.Analysis.Comparison.spatialBox a b ⊆ {y : PParabolic.Space n | ∀ i, a i ≤ y i ∧ y i ≤ b i} := by
    intro y hy
    exact fun i => ⟨(hy i).1.le,(hy i).2.le⟩
  exact closure_minimal hs hc hx

/-- Globally distinct faces admit a common unit direction into every active face. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_box_faces_common_inward_unit {n N : ℕ} (hn : 2 ≤ n)
    (a b : Fin N → PParabolic.Space n)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i)) (x : PParabolic.Space n) :
    ∃ e : PParabolic.HilbertVec n, ‖e‖ = 1 ∧
      ∀ j i, (x i = a j i → 0 < e i) ∧ (x i = b j i → e i < 0) := by
  classical
  have hno (i : Fin n) (j k : Fin N) : a j i ≠ b k i := by
    intro he
    have hh : (j,false) = (k,true) := hfaces i (by simpa only [Bool.false_eq_true, if_false, if_true] using he)
    have hh' := congrArg Prod.snd hh
    cases hh'
  let v : PParabolic.HilbertVec n := PParabolic.HilbertVec.ofVec (fun i => if ∃ j, x i = a j i then 1 else -1)
  have hvne : v ≠ 0 := by
    intro he
    let i : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hn⟩
    have hh := congrArg (fun w : PParabolic.HilbertVec n => w i) he
    change (if ∃ j, x i = a j i then (1 : ℝ) else -1) = 0 at hh
    split_ifs at hh <;> norm_num at hh
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  · intro j i
    constructor
    · intro hx
      have hh : ∃ j, x i = a j i := ⟨j,hx⟩
      change 0 < ‖v‖⁻¹ * (if ∃ j, x i = a j i then (1 : ℝ) else -1)
      rw [if_pos hh, mul_one]
      exact inv_pos.mpr hv
    · intro hx
      have hh : ¬ ∃ k, x i = a k i := by
        rintro ⟨k,hk⟩
        exact hno i k j (hk.symm.trans hx)
      change ‖v‖⁻¹ * (if ∃ j, x i = a j i then (1 : ℝ) else -1) < 0
      rw [if_neg hh, mul_neg_one]
      exact neg_neg_of_pos (inv_pos.mpr hv)


/-- Distinct faces prevent two boxes from touching without overlapping. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_box_closure_inter_implies_inter {n N : ℕ}
    (a b : Fin N → PParabolic.Space n) (hab : ∀ j i, a j i < b j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i)) (j k : Fin N)
    (hcl : (closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ∩
      closure (PParabolic.Analysis.Comparison.spatialBox (a k) (b k))).Nonempty) :
    (PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ∩ PParabolic.Analysis.Comparison.spatialBox (a k) (b k)).Nonempty := by
  obtain ⟨x,hxj,hxk⟩ := hcl
  have hj := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds (a j) (b j) hxj
  have hk := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds (a k) (b k) hxk
  have hcross (s t : Fin N) (i : Fin n) (hh : a s i ≤ b t i) : a s i < b t i := by
    apply lt_of_le_of_ne hh
    intro he
    have hh' : (s,false) = (t,true) := hfaces i (by simpa only [Bool.false_eq_true, if_false, if_true] using he)
    have hf := congrArg Prod.snd hh'
    cases hf
  have hgap (i : Fin n) : max (a j i) (a k i) < min (b j i) (b k i) := by
    exact max_lt (lt_min (hab j i) (hcross j k i ((hj i).1.trans (hk i).2)))
      (lt_min (hcross k j i ((hk i).1.trans (hj i).2)) (hab k i))
  let y : PParabolic.Space n := fun i => (max (a j i) (a k i) + min (b j i) (b k i))/2
  have hy (i : Fin n) : max (a j i) (a k i) < y i ∧ y i < min (b j i) (b k i) := by
    dsimp only [y]
    exact ⟨left_lt_add_div_two.mpr (hgap i), add_div_two_lt_right.mpr (hgap i)⟩
  refine ⟨y, ?_, ?_⟩
  · intro i
    exact ⟨(le_max_left _ _).trans_lt (hy i).1, (hy i).2.trans_le (min_le_left _ _)⟩
  · intro i
    exact ⟨(le_max_right _ _).trans_lt (hy i).1, (hy i).2.trans_le (min_le_right _ _)⟩


/-- A finite nonempty supremum preserves a common Lipschitz constant. -/
private theorem finite_sup_lipschitz {E ι : Type*} [PseudoMetricSpace E]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) (K : NNReal)
    (hf : ∀ i ∈ s, LipschitzWith K (f i)) :
    LipschitzWith K (fun z => sSup ((fun i => f i z) '' s)) := by
  apply LipschitzWith.of_le_add_mul K
  intro x y
  obtain ⟨i,hi,heq⟩ := (hs.to_set.image (fun i => f i x)).csSup_mem
    (s.finite_toSet.image (fun i => f i x))
  rw [← heq]
  exact (hf i hi).le_add_mul x y |>.trans
    (add_le_add (le_csSup (s.finite_toSet.image (fun i => f i y)).bddAbove
      ⟨i,hi,rfl⟩) le_rfl)

/-- A finite nonempty infimum preserves a common Lipschitz constant. -/
private theorem finite_inf_lipschitz {E ι : Type*} [PseudoMetricSpace E]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → E → ℝ) (K : NNReal)
    (hf : ∀ i ∈ s, LipschitzWith K (f i)) :
    LipschitzWith K (fun z => sInf ((fun i => f i z) '' s)) := by
  apply LipschitzWith.of_le_add_mul K
  intro x y
  obtain ⟨i,hi,heq⟩ := (hs.to_set.image (fun i => f i y)).csInf_mem
    (s.finite_toSet.image (fun i => f i y))
  rw [← heq]
  exact (csInf_le (s.finite_toSet.image (fun i => f i x)).bddBelow ⟨i,hi,rfl⟩).trans
    ((hf i hi).le_add_mul x y)

/-- One Euclidean neighborhood discards nonincident boxes and inactive faces. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_box_active_neighborhood {n N : ℕ} (a b : Fin N → PParabolic.Space n)
    (x : PParabolic.Space n) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
      (∀ j, x ∉ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) → y ∉ PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ∧
      (∀ j, x ∈ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) → ∀ i,
        (x i ≠ a j i → a j i < y i) ∧ (x i ≠ b j i → y i < b j i)) := by
  let H : PParabolic.HilbertVec n → PParabolic.Space n := fun z => x + z.toVec
  have hH : Continuous H := continuous_const.add (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  have hH0 : H 0 = x := by
    funext i
    change x i + (0 : ℝ) = x i
    exact add_zero _
  have hevent : ∀ᶠ z in 𝓝 (0 : PParabolic.HilbertVec n),
      (∀ j, x ∉ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) → H z ∉ PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ∧
      (∀ j, x ∈ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) → ∀ i,
        (x i ≠ a j i → a j i < H z i) ∧ (x i ≠ b j i → H z i < b j i)) := by
    apply Filter.Eventually.and
    · apply Filter.eventually_all.mpr
      intro j
      by_cases hx : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
      · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hx))
      · have hh : (H ⁻¹' (closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)))ᶜ) ∈ 𝓝 (0 : PParabolic.HilbertVec n) :=
          ((isClosed_closure.isOpen_compl).preimage hH).mem_nhds (by simpa only [mem_preimage,hH0,mem_compl_iff] using hx)
        filter_upwards [hh] with z hz
        exact fun _ hy => hz (subset_closure hy)
    · apply Filter.eventually_all.mpr
      intro j
      by_cases hx : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j))
      · have hb := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds (a j) (b j) hx
        have hi : ∀ i, ∀ᶠ z in 𝓝 (0 : PParabolic.HilbertVec n),
            (x i ≠ a j i → a j i < H z i) ∧ (x i ≠ b j i → H z i < b j i) := by
          intro i
          apply Filter.Eventually.and
          · by_cases he : x i = a j i
            · exact Filter.Eventually.of_forall (fun _ h => False.elim (h he))
            · have hlt : a j i < x i := lt_of_le_of_ne (hb i).1 (Ne.symm he)
              have hh := (isOpen_Ioi.preimage ((continuous_apply i).comp hH)).mem_nhds
                (show H 0 i ∈ Ioi (a j i) from by rw [hH0]; exact hlt)
              filter_upwards [hh] with z hz
              exact fun _ => hz
          · by_cases he : x i = b j i
            · exact Filter.Eventually.of_forall (fun _ h => False.elim (h he))
            · have hlt : x i < b j i := lt_of_le_of_ne (hb i).2 he
              have hh := (isOpen_Iio.preimage ((continuous_apply i).comp hH)).mem_nhds
                (show H 0 i ∈ Iio (b j i) from by rw [hH0]; exact hlt)
              filter_upwards [hh] with z hz
              exact fun _ => hz
        filter_upwards [Filter.eventually_all.mpr hi] with z hz
        exact fun _ => hz
      · exact Filter.Eventually.of_forall (fun _ h => False.elim (hx h))
  obtain ⟨r,hr,hrP⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨r,hr,?_⟩
  intro y hy
  have heq : H (PParabolic.HilbertVec.ofVec (y-x)) = y := by
    change x + (y-x) = y
    abel
  have hh := hrP (show PParabolic.HilbertVec.ofVec (y-x) ∈ Metric.ball 0 r from by
    simpa only [Metric.mem_ball,dist_zero_right] using hy)
  simpa only [mem_ofPred_eq, heq] using hh



/-- Actual active-coordinate max-linear data for each incident box. -/
private theorem exists_distinct_box_local_max_data {n N : ℕ} (hn : 2 ≤ n)
    (a b : Fin N → PParabolic.Space n) (hab : ∀ j i, a j i < b j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i))
    (x : PParabolic.Space n) (hx : x ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) :
    ∃ (r : ℝ) (e : PParabolic.HilbertVec n) (J : Finset (Fin N)) (m : Fin N → ℕ)
      (L : (j : Fin N) → Fin (m j) → PParabolic.HilbertVec n →L[ℝ] ℝ),
      0 < r ∧ ‖e‖ = 1 ∧ J.Nonempty ∧
      (∀ j, j ∈ J ↔ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) ∧
      (∀ j ∈ J, 0 < m j) ∧
      (∀ j ∈ J, ∀ i, (x i = a j i → 0 < e i) ∧ (x i = b j i → e i < 0)) ∧
      (∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
        ∀ j, j ∉ J → y ∉ PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ∧
      (∀ j ∈ J, ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
        (y ∈ PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ↔
          sSup (Set.range (fun k : Fin (m j) =>
            L j k (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))))) <
          inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)))) := by
  classical
  have hopen (j : Fin N) : IsOpen (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
    change IsOpen {y : PParabolic.Space n | ∀ i, y ∈ (fun z : PParabolic.Space n => z i) ⁻¹' Ioo (a j i) (b j i)}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
  have hxnot : x ∉ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) := by
    rw [(isOpen_iUnion hopen).frontier_eq] at hx
    exact hx.2
  let J := Finset.univ.filter (fun j => x ∈ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)))
  have hJ (j : Fin N) : j ∈ J ↔ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
    simp only [J,Finset.mem_filter,Finset.mem_univ,true_and]
  have hJne : J.Nonempty := by
    have hh := frontier_subset_closure hx
    rw [closure_iUnion_of_finite] at hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact ⟨j,(hJ j).mpr hj⟩
  let A (j : Fin N) : Finset (Fin n) :=
    Finset.univ.filter (fun i => x i = a j i ∨ x i = b j i)
  have hA (j : Fin N) (i : Fin n) : i ∈ A j ↔ x i = a j i ∨ x i = b j i := by
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
  have hAne (j : Fin N) (hj : j ∈ J) : (A j).Nonempty := by
    by_contra hh
    have hnone : ∀ i, ¬ (x i = a j i ∨ x i = b j i) := by
      intro i hi
      exact hh ⟨i,(hA j i).mpr hi⟩
    have hb := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds (a j) (b j) ((hJ j).mp hj)
    apply hxnot
    refine mem_iUnion.mpr ⟨j,?_⟩
    intro i
    exact ⟨lt_of_le_of_ne (hb i).1 (Ne.symm (fun h => hnone i (Or.inl h))),
      lt_of_le_of_ne (hb i).2 (fun h => hnone i (Or.inr h))⟩
  obtain ⟨e,he,hin⟩ := PParabolic.Dirichlet.Internal.Comparison.distinct_box_faces_common_inward_unit hn a b hfaces x
  obtain ⟨r,hr,hloc⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_box_active_neighborhood a b x
  let m : Fin N → ℕ := fun j => (A j).card
  let q (j : Fin N) (k : Fin (m j)) : Fin n := ((A j).equivFin.symm k).val
  have hq (j : Fin N) (k : Fin (m j)) : q j k ∈ A j := ((A j).equivFin.symm k).property
  have hqsurj (j : Fin N) (i : Fin n) (hi : i ∈ A j) : ∃ k, q j k = i := by
    refine ⟨(A j).equivFin ⟨i,hi⟩,?_⟩
    simp only [q,Equiv.symm_apply_apply]
  let L (j : Fin N) (k : Fin (m j)) : PParabolic.HilbertVec n →L[ℝ] ℝ :=
    (-(e (q j k))⁻¹) • PiLp.proj 2 (fun _ : Fin n => ℝ) (q j k)
  refine ⟨r,e,J,m,L,hr,he,hJne,hJ,fun j hj => Finset.card_pos.mpr (hAne j hj),
    fun j _ => hin j, ?_, ?_⟩
  · intro y hy j hj
    exact (hloc y hy).1 j (fun h => hj ((hJ j).mpr h))
  · intro j hj y hy
    have : Nonempty (Fin (m j)) := ⟨⟨0,Finset.card_pos.mpr (hAne j hj)⟩⟩
    let w := PParabolic.HilbertVec.ofVec (y-x)
    let T := inner ℝ e w
    have htang (i : Fin n) : (PParabolic.Analysis.Internal.tangentialPart e w) i = y i - x i - T * e i := rfl
    have hcoordinate (k : Fin (m j)) :
        L j k (PParabolic.Analysis.Internal.tangentialPart e w) < T ↔
          a j (q j k) < y (q j k) ∧ y (q j k) < b j (q j k) := by
      let i := q j k
      change -(e i)⁻¹ * (PParabolic.Analysis.Internal.tangentialPart e w) i < T ↔ a j i < y i ∧ y i < b j i
      rw [show -(e i)⁻¹ * (PParabolic.Analysis.Internal.tangentialPart e w) i = -(PParabolic.Analysis.Internal.tangentialPart e w i) / e i by ring]
      rcases (hA j i).mp (hq j k) with hlow | hupp
      · have hepos := (hin j i).1 hlow
        have hother : y i < b j i := (hloc y hy).2 j ((hJ j).mp hj) i |>.2
          (by rw [hlow]; exact (hab j i).ne)
        rw [div_lt_iff₀ hepos,htang]
        constructor
        · intro hh
          exact ⟨by linarith only [hh,hlow],hother⟩
        · intro hh
          linarith only [hh.1,hlow]
      · have heneg := (hin j i).2 hupp
        have hother : a j i < y i := (hloc y hy).2 j ((hJ j).mp hj) i |>.1
          (by rw [hupp]; exact (hab j i).ne.symm)
        rw [div_lt_iff_of_neg heneg,htang]
        constructor
        · intro hh
          exact ⟨hother,by linarith only [hh,hupp]⟩
        · intro hh
          linarith only [hh.2,hupp]
    constructor
    · intro hbox
      apply (Set.finite_range _).csSup_lt_iff (Set.range_nonempty _) |>.mpr
      rintro v ⟨k,rfl⟩
      exact (hcoordinate k).mpr (hbox (q j k))
    · intro hsup i
      by_cases hi : i ∈ A j
      · obtain ⟨k,hk⟩ := hqsurj j i hi
        have hh := (Set.finite_range _).csSup_lt_iff (Set.range_nonempty _) |>.mp hsup
        have hh' := (hcoordinate k).mp (hh _ ⟨k,rfl⟩)
        simpa only [hk] using hh'
      · have hn := not_or.mp (fun h => hi ((hA j i).mpr h))
        exact ⟨(hloc y hy).2 j ((hJ j).mp hj) i |>.1 hn.1,
          (hloc y hy).2 j ((hJ j).mp hj) i |>.2 hn.2⟩

/-- Incident boxes give actual finite max-affine epigraphs; their minimum
is the local graph of the literal union. All chart data are produced. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_affine_charts {n N : ℕ} (hn : 2 ≤ n)
    (a b : Fin N → PParabolic.Space n) (hab : ∀ j i, a j i < b j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i)) :
    let D := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)
    PParabolic.Analysis.HasLipschitzBoundary D ∧
    ∀ x ∈ frontier D, ∃ (r : ℝ) (e : PParabolic.HilbertVec n)
      (J : Finset (Fin N)) (m : Fin N → ℕ)
      (L : (j : Fin N) → Fin (m j) → PParabolic.HilbertVec n →L[ℝ] ℝ)
      (c : (j : Fin N) → Fin (m j) → ℝ) (K : NNReal),
      0 < r ∧ ‖e‖ = 1 ∧ J.Nonempty ∧
      (∀ j, j ∈ J ↔ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) ∧
      (∀ j ∈ J, 0 < m j) ∧
      (∀ j ∈ J, ∀ i, (x i = a j i → 0 < e i) ∧
        (x i = b j i → e i < 0)) ∧
      (∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
        ∀ j, j ∉ J → y ∉ PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ∧
      (∀ j ∈ J, ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
        (y ∈ PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ↔
          sSup (Set.range (fun k : Fin (m j) =>
            L j k (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) + c j k)) <
          inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)))) ∧
      let g := fun z : PParabolic.HilbertVec n => sInf ((fun j : Fin N =>
        sSup (Set.range (fun k : Fin (m j) => L j k z + c j k))) '' J)
      LipschitzWith K g ∧ g 0 = 0 ∧
      ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
        (y ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) <
          inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))) := by
  dsimp only
  have hlocal : ∀ x ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)), ∃ (r : ℝ) (e : PParabolic.HilbertVec n)
      (J : Finset (Fin N)) (m : Fin N → ℕ)
      (L : (j : Fin N) → Fin (m j) → PParabolic.HilbertVec n →L[ℝ] ℝ)
      (c : (j : Fin N) → Fin (m j) → ℝ) (K : NNReal),
      0 < r ∧ ‖e‖ = 1 ∧ J.Nonempty ∧
      (∀ j, j ∈ J ↔ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) ∧
      (∀ j ∈ J, 0 < m j) ∧
      (∀ j ∈ J, ∀ i, (x i = a j i → 0 < e i) ∧
        (x i = b j i → e i < 0)) ∧
      (∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
        ∀ j, j ∉ J → y ∉ PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ∧
      (∀ j ∈ J, ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
        (y ∈ PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ↔
          sSup (Set.range (fun k : Fin (m j) =>
            L j k (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) + c j k)) <
          inner ℝ e (PParabolic.HilbertVec.ofVec (y-x)))) ∧
      let g := fun z : PParabolic.HilbertVec n => sInf ((fun j : Fin N =>
        sSup (Set.range (fun k : Fin (m j) => L j k z + c j k))) '' J)
      LipschitzWith K g ∧ g 0 = 0 ∧
      ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r →
        (y ∈ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) <
          inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))) := by
    intro x hx
    obtain ⟨r,e,J,m,L,hr,he,hJ,hJmem,hm,hin,hexcl,hbox⟩ :=
      Wiener.Comparison.exists_distinct_box_local_max_data hn a b hab hfaces x hx
    obtain ⟨K,hK⟩ := (Set.finite_range (fun q : (j : Fin N) × Fin (m j) => ‖L q.1 q.2‖₊)).bddAbove
    have hL (j : Fin N) (k : Fin (m j)) : LipschitzWith K (L j k) := by
      have hnorm : ‖L j k‖₊ ≤ K := hK ⟨⟨j,k⟩,rfl⟩
      exact (L j k).lipschitz.weaken hnorm
    let F : Fin N → PParabolic.HilbertVec n → ℝ := fun j z => sSup (Set.range (fun k : Fin (m j) => L j k z))
    have hF (j : Fin N) (hj : j ∈ J) : LipschitzWith K (F j) := by
      have : Nonempty (Fin (m j)) := ⟨⟨0,hm j hj⟩⟩
      have hh := Wiener.Comparison.finite_sup_lipschitz Finset.univ Finset.univ_nonempty
        (fun k : Fin (m j) => fun z => L j k z) K (fun k _ => hL j k)
      simpa only [Finset.coe_univ, Set.image_univ] using hh
    have hF0 (j : Fin N) (hj : j ∈ J) : F j 0 = 0 := by
      have : Nonempty (Fin (m j)) := ⟨⟨0,hm j hj⟩⟩
      simp only [F,map_zero,Set.range_const,csSup_singleton]
    let g : PParabolic.HilbertVec n → ℝ := fun z => sInf ((fun j => F j z) '' J)
    have hg : LipschitzWith K g := Wiener.Comparison.finite_inf_lipschitz J hJ F K hF
    have hg0 : g 0 = 0 := by
      have hzero : (fun j => F j 0) '' (J : Set (Fin N)) = {0} := by
        ext t
        constructor
        · rintro ⟨j,hj,rfl⟩
          exact hF0 j hj
        · intro ht
          have ht' : t = 0 := ht
          obtain ⟨j,hj⟩ := hJ
          exact ⟨j,hj,(hF0 j hj).trans ht'.symm⟩
      change sInf ((fun j => F j 0) '' (J : Set (Fin N))) = 0
      rw [hzero,csInf_singleton]
    have hgraph (y : PParabolic.Space n) (hy : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < r) :
        (y ∈ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ↔
          g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))) := by
      change y ∈ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) ↔ sInf _ < _
      rw [csInf_lt_iff (J.finite_toSet.image _).bddBelow (hJ.to_set.image _)]
      constructor
      · intro hyD
        obtain ⟨j,hyj⟩ := mem_iUnion.mp hyD
        have hj : j ∈ J := by
          by_contra hh
          exact hexcl y hy j hh hyj
        exact ⟨_,⟨j,hj,rfl⟩,(hbox j hj y hy).mp hyj⟩
      · rintro ⟨v,⟨j,hj,rfl⟩,hv⟩
        exact mem_iUnion.mpr ⟨j,(hbox j hj y hy).mpr hv⟩
    refine ⟨r,e,J,m,L,fun _ _ => 0,K,hr,he,hJ,hJmem,hm,hin,hexcl,?_,?_⟩
    · simpa only [add_zero] using hbox
    · simpa only [add_zero] using (show LipschitzWith K g ∧ g 0 = 0 ∧ _ from ⟨hg,hg0,hgraph⟩)
  refine ⟨?_,hlocal⟩
  intro x hx
  obtain ⟨r,e,J,m,L,c,K,hr,he,_hJ,_hJmem,_hm,_hin,_hexcl,_hbox,hg⟩ := hlocal x hx
  exact ⟨r,hr,e,he,K,_,hg⟩

end Wiener.Comparison
