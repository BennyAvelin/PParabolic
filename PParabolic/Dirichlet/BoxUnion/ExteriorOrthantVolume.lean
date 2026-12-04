/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
public import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set Wiener MeasureTheory Filter
open scoped Topology ENNReal

/-- At every boundary point, one signed orthant misses the whole box union. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_exterior_orthant {n N : ℕ}
    (a b : Fin N → PParabolic.Space n)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i))
    (x : PParabolic.Space n) (hx : x ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) :
    ∃ (s : Fin n → ℝ) (r : ℝ), 0 < r ∧ (∀ i, s i = -1 ∨ s i = 1) ∧
      ∀ y : PParabolic.Space n, (∀ i, 0 < s i * (y i - x i) ∧ s i * (y i - x i) < r) →
        y ∉ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) := by
  classical
  let s : Fin n → ℝ := fun i => if ∃ j, x i = a j i then -1 else 1
  obtain ⟨R,hR,hnear⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_box_active_neighborhood a b x
  let r : ℝ := R / ((n : ℝ) + 1)
  have hr : 0 < r := div_pos hR (by positivity)
  refine ⟨s,r,hr,?_,?_⟩
  · intro i
    dsimp [s]
    split_ifs <;> simp
  · intro y hy hyD
    have habs (i : Fin n) : ‖(PParabolic.HilbertVec.ofVec (y-x)) i‖ ≤ r := by
      have hi := hy i
      dsimp [s] at hi
      split_ifs at hi <;> simp_all only [neg_mul, one_mul, Pi.sub_apply, Real.norm_eq_abs] <;>
        rw [abs_le] <;> constructor <;> linarith [hi.1, hi.2]
    have hnorm : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < R := by
      have hs : (∑ i : Fin n, ‖(PParabolic.HilbertVec.ofVec (y-x)) i‖) ≤ (n : ℝ) * r := by
        calc
          _ ≤ ∑ _i : Fin n, r := Finset.sum_le_sum (fun i _ => habs i)
          _ = (n : ℝ) * r := by simp
      have hn := PParabolic.FunctionSpaces.Internal.hilbertVec_norm_le_sum (PParabolic.HilbertVec.ofVec (y-x))
      have hnr : (n : ℝ) * r < R := by
        dsimp [r]
        have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [← mul_div_assoc, div_lt_iff₀ hd]
        nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
      exact hn.trans_lt (hs.trans_lt hnr)
    obtain ⟨j,hyj⟩ := mem_iUnion.mp hyD
    have hxc : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
      by_contra h
      exact (hnear y hnorm).1 j h hyj
    have hxnot : x ∉ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j) := by
      intro hxD
      have hopen : IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
        apply isOpen_iUnion
        intro k
        change IsOpen {z : PParabolic.Space n | ∀ i, z ∈ (fun y : PParabolic.Space n => y i) ⁻¹' Ioo (a k i) (b k i)}
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
      have hxint : x ∈ interior (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) := by
        rwa [hopen.interior_eq]
      exact (disjoint_left.mp (disjoint_interior_frontier (s := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)))) hxint hx
    have hxj : x ∉ PParabolic.Analysis.Comparison.spatialBox (a j) (b j) := fun h => hxnot (mem_iUnion.mpr ⟨j,h⟩)
    have hbounds := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds (a j) (b j) hxc
    have hactive : ∃ i, x i = a j i ∨ x i = b j i := by
      by_contra h
      push Not at h
      apply hxj
      intro i
      exact ⟨lt_of_le_of_ne (hbounds i).1 (Ne.symm (h i).1),
        lt_of_le_of_ne (hbounds i).2 (h i).2⟩
    obtain ⟨i,hi | hi⟩ := hactive
    · have hs : s i = -1 := by
        dsimp [s]
        rw [if_pos ⟨j,hi⟩]
      have hh := (hy i).1
      rw [hs] at hh
      have hj := (hyj i).1
      linarith
    · have hno : ¬ ∃ k, x i = a k i := by
        rintro ⟨k,hk⟩
        have he : (k,false) = (j,true) := hfaces i (by simpa using hk.symm.trans hi)
        have he' := congrArg Prod.snd he
        cases he'
      have hs : s i = 1 := by simp [s,hno]
      have hh := (hy i).1
      rw [hs, one_mul] at hh
      have hj := (hyj i).2
      linarith
/-- The coordinate hyperplanes through the centre are Lebesgue null. -/
private theorem ae_ne_center_coordinate {n : ℕ} (x : PParabolic.Space n) :
    ∀ᵐ y : PParabolic.Space n ∂volume, ∀ i, y i ≠ x i := by
  apply Filter.eventually_all.mpr
  intro i
  rw [ae_iff, volume_pi]
  simpa only [not_not] using Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i (x i)

private def flip {n : ℕ} (s : Fin n → Bool) (x y : PParabolic.Space n) : PParabolic.Space n :=
  fun i => x i + if s i then -(y i-x i) else y i-x i

private theorem flip_measurePreserving {n : ℕ} (s : Fin n → Bool) (x : PParabolic.Space n) :
    MeasurePreserving (flip s x) (volume : Measure (PParabolic.Space n)) volume := by
  have hsgn : MeasurePreserving (fun y : PParabolic.Space n => fun i => if s i then -y i else y i)
      (volume : Measure (PParabolic.Space n)) volume := by
    rw [volume_pi]
    apply measurePreserving_pi (fun _ : Fin n => (volume : Measure ℝ))
      (fun _ : Fin n => (volume : Measure ℝ)) (f := fun i y => if s i then -y else y)
    intro i
    split_ifs
    · exact Measure.measurePreserving_neg volume
    · exact MeasurePreserving.id volume
  have hb := (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) x).comp
    (hsgn.comp (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) (-x)))
  convert hb using 1
  funext y i
  simp only [flip, Function.comp_apply, Pi.add_apply, Pi.neg_apply]
  split_ifs <;> ring

private theorem flip_length {n : ℕ} (s : Fin n → Bool) (x y : PParabolic.Space n) :
    PParabolic.spatialLength (flip s x y - x) = PParabolic.spatialLength (y-x) := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  have hsq : ‖PParabolic.HilbertVec.ofVec (flip s x y - x)‖ ^ 2 =
      ‖PParabolic.HilbertVec.ofVec (y-x)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    change ‖(flip s x y) i-x i‖ ^ 2 = ‖y i-x i‖ ^ 2
    simp only [flip]
    split_ifs <;> simp only [Real.norm_eq_abs, sq_abs] <;> ring
  nlinarith [norm_nonneg (PParabolic.HilbertVec.ofVec (flip s x y-x)), norm_nonneg (PParabolic.HilbertVec.ofVec (y-x))]

@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.ballOrthant {n : ℕ} (x : PParabolic.Space n) (r : ℝ) (s : Fin n → Bool) : Set (PParabolic.Space n) :=
  {y | PParabolic.spatialLength (y-x) < r ∧ ∀ i, if s i then y i < x i else x i < y i}

private theorem ballOrthant_open {n : ℕ} (x : PParabolic.Space n) (r : ℝ) (s : Fin n → Bool) :
    IsOpen (PParabolic.Dirichlet.Internal.Comparison.ballOrthant x r s) := by
  have hd : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength (y-x)) := by
    simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  change IsOpen ({y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r} ∩
    {y : PParabolic.Space n | ∀ i, if s i then y i < x i else x i < y i})
  apply IsOpen.inter (isOpen_lt hd continuous_const)
  simp only [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  split_ifs
  · exact isOpen_lt (continuous_apply i) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply i)

private theorem flip_preimage_orthant {n : ℕ} (x : PParabolic.Space n) (r : ℝ) (s : Fin n → Bool) :
    flip s x ⁻¹' PParabolic.Dirichlet.Internal.Comparison.ballOrthant x r (fun _ => false) = PParabolic.Dirichlet.Internal.Comparison.ballOrthant x r s := by
  ext y
  simp only [mem_preimage, PParabolic.Dirichlet.Internal.Comparison.ballOrthant, mem_ofPred_eq, Bool.false_eq_true, if_false, flip_length]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  simp only [flip]
  split_ifs <;> constructor <;> intro h <;> linarith

private theorem ballOrthant_volume_eq {n : ℕ} (x : PParabolic.Space n) (r : ℝ) (s : Fin n → Bool) :
    volume (PParabolic.Dirichlet.Internal.Comparison.ballOrthant x r s) = volume (PParabolic.Dirichlet.Internal.Comparison.ballOrthant x r (fun _ => false)) := by
  rw [← flip_preimage_orthant]
  exact (flip_measurePreserving s x).measure_preimage
    (ballOrthant_open x r (fun _ => false)).measurableSet.nullMeasurableSet

private theorem ballOrthant_pairwise {n : ℕ} (x : PParabolic.Space n) (r : ℝ) :
    Pairwise (Function.onFun Disjoint (PParabolic.Dirichlet.Internal.Comparison.ballOrthant x r)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro y hs ht
  have hne : ∃ i, s i ≠ t i := by
    by_contra h
    apply hst
    funext i
    by_contra hne
    exact h ⟨i,hne⟩
  obtain ⟨i,hi⟩ := hne
  have hs' := hs.2 i
  have ht' := ht.2 i
  cases hsi : s i <;> cases hti : t i <;> simp_all <;> linarith

private theorem ballOrthant_partition_ae {n : ℕ} (x : PParabolic.Space n) (r : ℝ) :
    (⋃ s, PParabolic.Dirichlet.Internal.Comparison.ballOrthant x r s) =ᵐ[volume] {y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r} := by
  filter_upwards [ae_ne_center_coordinate x] with y hy
  apply propext
  constructor
  · intro h
    obtain ⟨s,hs⟩ := mem_iUnion.mp h
    exact hs.1
  · intro h
    let s : Fin n → Bool := fun i => decide (y i < x i)
    apply mem_iUnion.mpr
    refine ⟨s,h,?_⟩
    intro i
    dsimp [s]
    split_ifs with hi
    · exact of_decide_eq_true hi
    · have hn : ¬ y i < x i := by simpa using hi
      exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (hy i))

private theorem ballOrthant_measure_identity {n : ℕ} (x : PParabolic.Space n) (r : ℝ) :
    volume {y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r} =
      (2 : ℝ≥0∞)^n * volume (PParabolic.Dirichlet.Internal.Comparison.ballOrthant x r (fun _ => false)) := by
  classical
  rw [← measure_congr (ballOrthant_partition_ae x r),
    measure_iUnion (ballOrthant_pairwise x r) (fun s => (ballOrthant_open x r s).measurableSet),
    tsum_fintype]
  simp only [ballOrthant_volume_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Every open orthant occupies exactly one part in 2^n of a centered ball. -/
private theorem ball_orthant_volume {n : ℕ} (x : PParabolic.Space n) (r : ℝ) (s : Fin n → Bool) :
    volume (PParabolic.Dirichlet.Internal.Comparison.ballOrthant x r s) = (2 : ℝ≥0∞)⁻¹^n *
      volume {y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r} := by
  rw [ballOrthant_volume_eq, ballOrthant_measure_identity]
  rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_pow, one_mul]

/-- Exterior orthant and sharp lower bound for the complement in every smaller ball. -/
private theorem distinct_box_union_exterior_orthant_volume {n N : ℕ}
    (a b : Fin N → PParabolic.Space n)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i))
    (x : PParabolic.Space n) (hx : x ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) :
    ∃ (s : Fin n → ℝ) (r₀ : ℝ), 0 < r₀ ∧ (∀ i, s i = -1 ∨ s i = 1) ∧
      (∀ y : PParabolic.Space n, (∀ i, 0 < s i * (y i-x i) ∧ s i * (y i-x i) < r₀) →
        y ∉ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ∧
      (∀ r, 0 < r → r < r₀ →
        (2 : ℝ≥0∞)⁻¹^n * volume {y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r} ≤
          volume ({y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r} \ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)))) := by
  classical
  obtain ⟨s,r₀,hr₀,hs,houtside⟩ := PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_exterior_orthant a b hfaces x hx
  refine ⟨s,r₀,hr₀,hs,houtside,?_⟩
  intro r _hr hrr
  let σ : Fin n → Bool := fun i => decide (s i = -1)
  rw [← ball_orthant_volume x r σ]
  apply measure_mono
  intro y hy
  refine ⟨hy.1, ?_⟩
  apply houtside y
  intro i
  have hcoord := PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (y-x)) i
  change ‖y i-x i‖ ≤ ‖PParabolic.HilbertVec.ofVec (y-x)‖ at hcoord
  rw [← PParabolic.Analysis.spatialLength_eq_norm] at hcoord
  have hc : |y i-x i| < r₀ := by
    rw [← Real.norm_eq_abs]
    exact hcoord.trans_lt (hy.1.trans hrr)
  have hor := hy.2 i
  dsimp [σ] at hor
  rcases hs i with hneg | hpos
  · have hor' : y i < x i := by simpa [hneg] using hor
    rw [hneg]
    simp only [neg_mul, one_mul]
    constructor <;> rw [abs_lt] at hc <;> linarith
  · have hor' : x i < y i := by
      simpa only [hpos, show (1 : ℝ) ≠ -1 by norm_num, decide_false, Bool.false_eq_true, if_false] using hor
    rw [hpos, one_mul]
    constructor <;> rw [abs_lt] at hc <;> linarith

private theorem distinct_box_union_orthant_volume_step {n N : ℕ}
    (a b : Fin N → PParabolic.Space n)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then b q.1 i else a q.1 i))
    (x : PParabolic.Space n) (hx : x ∈ frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))) :
    (∃ (s : Fin n → ℝ) (r₀ : ℝ), 0 < r₀ ∧ (∀ i, s i = -1 ∨ s i = 1) ∧
      (∀ y : PParabolic.Space n, (∀ i, 0 < s i * (y i-x i) ∧ s i * (y i-x i) < r₀) →
        y ∉ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j)) ∧
      (∀ r, 0 < r → r < r₀ →
        (2 : ℝ≥0∞)⁻¹^n * volume {y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r} ≤
          volume ({y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r} \ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (a j) (b j))))) ∧
    (∀ (r : ℝ) (σ : Fin n → Bool),
      volume (PParabolic.Dirichlet.Internal.Comparison.ballOrthant x r σ) = (2 : ℝ≥0∞)⁻¹^n *
        volume {y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r}) := by
  exact ⟨distinct_box_union_exterior_orthant_volume a b hfaces x hx,
    fun r σ => ball_orthant_volume x r σ⟩

end Wiener.Comparison
