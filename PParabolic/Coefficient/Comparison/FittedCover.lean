/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Comparison.FittedGeometry
import PParabolic.Supersolutions.TimeTopology.EarliestPerturbedCover

/-!
Covers a compact set by a finite union of fitted coordinate boxes whose closure lies
in a given open neighborhood. The theorem `exists_fitted_boxes_with_density` also
gives exterior cones and uniform exterior density for nonempty fitted subunions.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace PParabolic.Coefficient.Internal

open Analysis.Comparison (spatialBox)

variable {n : ℕ}

private theorem exists_fitted_cover (K U : Set (Space n)) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ F : FittedBoxes n, K ⊆ F.base ∧ closure F.base ⊆ U := by
  by_cases hne : K.Nonempty
  · obtain ⟨N, a, b, _, _, _, hstrict, hdistinct, hcover, hclosure, _⟩ :=
      Supersolutions.Internal.Comparison.exists_robust_distinct_spatial_cover K U hK hne hU hKU
    refine ⟨⟨N, a, b, hstrict, hdistinct⟩, hcover, ?_⟩
    change closure (⋃ j, spatialBox (a j) (b j)) ⊆ U
    rw [closure_iUnion_of_finite]
    exact iUnion_subset hclosure
  · let F : FittedBoxes n := ⟨0, Fin.elim0, Fin.elim0,
        fun j => Fin.elim0 j, fun _ q => Fin.elim0 q.1⟩
    have hbase : F.base = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨j, _⟩ := mem_iUnion.mp hx
      exact Fin.elim0 j
    refine ⟨F, ?_, ?_⟩
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact empty_subset _
    · rw [hbase, closure_empty]
      exact empty_subset _

theorem isOpen_spatialBox (a b : Space n) : IsOpen (spatialBox a b) := by
  change IsOpen {x : Space n | ∀ i, x ∈ (fun y : Space n => y i) ⁻¹' Ioo (a i) (b i)}
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))

private theorem exists_opposite_face_gap (F : FittedBoxes n) (i₀ : Fin n) (j₀ : Fin F.count) :
    ∃ δ > 0, ∀ (i : Fin n) (j k : Fin F.count), 2 * δ ≤ |F.lo j i - F.hi k i| := by
  classical
  let gap (q : Fin n × Fin F.count × Fin F.count) := |F.lo q.2.1 q.1 - F.hi q.2.2 q.1|
  have hpos (q : Fin n × Fin F.count × Fin F.count) : 0 < gap q := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun h => ?_)
    have he : (q.2.1, false) = (q.2.2, true) := F.distinct q.1 (by simpa using h)
    cases congrArg Prod.snd he
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ gap
    ⟨(i₀, j₀, j₀), Finset.mem_univ _⟩
  refine ⟨gap p / 2, div_pos (hpos p) (by norm_num), fun i j k => ?_⟩
  calc
    2 * (gap p / 2) = gap p := by ring
    _ ≤ gap (i, j, k) := hp _ (Finset.mem_univ _)

/-- At every exterior point, the same coordinate width works for an outward orthant. -/
private theorem exists_uniform_exterior_orthants (F : FittedBoxes n)
    (I : Finset (Fin F.count)) (hI : I.Nonempty) (i₀ : Fin n) :
    ∃ δ > 0, ∀ x ∉ (⋃ j ∈ I, spatialBox (F.lo j) (F.hi j)),
      ∃ s : Space n, (∀ i, s i = -1 ∨ s i = 1) ∧
        ∀ y : Space n, (∀ i, 0 < s i * (y i - x i) ∧ |y i - x i| < δ) →
          y ∉ ⋃ j ∈ I, spatialBox (F.lo j) (F.hi j) := by
  classical
  obtain ⟨j₀, _⟩ := hI
  obtain ⟨δ, hδ, hgap⟩ := exists_opposite_face_gap F i₀ j₀
  refine ⟨δ, hδ, fun x hx => ?_⟩
  let nearLower (i : Fin n) : Prop := ∃ j, 0 ≤ F.lo j i - x i ∧ F.lo j i - x i < δ
  let s : Space n := fun i => if nearLower i then -1 else 1
  refine ⟨s, fun i => by dsimp [s]; split_ifs <;> simp, fun y hy hyS => ?_⟩
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hyS
  have hxj : x ∉ spatialBox (F.lo j) (F.hi j) :=
    fun h => hx (mem_iUnion₂.mpr ⟨j, hj, h⟩)
  change ¬ (∀ i, F.lo j i < x i ∧ x i < F.hi j i) at hxj
  push Not at hxj
  obtain ⟨i, hbad⟩ := hxj
  have hsign := (hy i).1
  have hdist := abs_lt.mp (hy i).2
  by_cases hlo : x i ≤ F.lo j i
  · have hs : s i = -1 := if_pos ⟨j, by linarith, by linarith [(hyj i).1]⟩
    rw [hs] at hsign
    linarith [(hyj i).1]
  · have hhi := hbad (lt_of_not_ge hlo)
    have hn : ¬ nearLower i := by
      rintro ⟨k, hk, hk'⟩
      have hnonneg : 0 ≤ F.lo k i - F.hi j i := by linarith
      have hsep := hgap i k j
      rw [abs_of_nonneg hnonneg] at hsep
      linarith [(hyj i).2]
    have hs : s i = 1 := if_neg hn
    rw [hs] at hsign
    linarith [(hyj i).2]

private theorem abs_coord_le_spatial_length (v : Space n) (i : Fin n) :
    |v i| ≤ spatialLength v := by
  rw [Analysis.spatialLength_eq_norm]
  exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (HilbertVec.ofVec v) i)

private theorem spatial_length_add_le (u v : Space n) :
    spatialLength (u + v) ≤ spatialLength u + spatialLength v := by
  simp only [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_add]
  exact norm_add_le _ _

/-- The diagonal of every signed orthant gives a unit axis with fixed aperture. -/
private theorem orthant_balls {x s : Space n} (hn : 0 < n) (hs : ∀ i, s i = -1 ∨ s i = 1)
    (δ : ℝ) :
    ∃ e : Space n, spatialLength e = 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) (δ / 2),
        ∀ y : Space n, spatialLength (y - (x + t • e)) < (1 / (2 * Real.sqrt n)) * t →
          ∀ i, 0 < s i * (y i - x i) ∧ |y i - x i| < δ := by
  let L : ℝ := Real.sqrt n
  let e : Space n := L⁻¹ • s
  have hL : 1 ≤ L := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hsq (i : Fin n) : s i ^ 2 = 1 := by rcases hs i with h | h <;> rw [h] <;> norm_num
  have hslen : spatialLength s = L := by
    unfold spatialLength L
    simp only [hsq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one]
  have helen : spatialLength e = 1 := by
    rw [Analysis.spatialLength_smul, abs_of_pos (inv_pos.mpr hLpos), hslen, inv_mul_cancel₀ hLpos.ne']
  have hcoeff : 1 / (2 * L) ≤ (1 / 2 : ℝ) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨e, helen, fun t ht y hy i => ?_⟩
  have htpos := ht.1
  have htlt := ht.2
  have hterr : |y i - (x i + t * (L⁻¹ * s i))| < (1 / (2 * L)) * t :=
    (abs_coord_le_spatial_length (y - (x + t • e)) i).trans_lt hy
  have hsmall : (1 / (2 * L)) * t ≤ t / 2 := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm t] using
      mul_le_mul_of_nonneg_right hcoeff htpos.le
  have hcenter : spatialLength (t • e) = t := by
    rw [Analysis.spatialLength_smul, abs_of_pos htpos, helen, mul_one]
  have hdiff : y - x = (y - (x + t • e)) + t • e := by abel
  have hnear : spatialLength (y - x) < δ := by
    rw [hdiff]
    apply (spatial_length_add_le _ _).trans_lt
    rw [hcenter]
    linarith
  refine ⟨?_, (abs_coord_le_spatial_length (y - x) i).trans_lt hnear⟩
  have hhalf : (1 / (2 * L)) * t = (t * L⁻¹) / 2 := by
    field_simp [hLpos.ne']
  rw [hhalf, abs_lt] at hterr
  have hm : 0 < t * L⁻¹ := mul_pos htpos (inv_pos.mpr hLpos)
  rcases hs i with hi | hi
  · rw [hi] at hterr ⊢
    linarith [hterr.2]
  · rw [hi] at hterr ⊢
    linarith [hterr.1]

private theorem volume_spatial_ball_eq (x : Space n) (r : ℝ) :
    volume {y | spatialLength (y - x) < r} =
      volume (Metric.ball (HilbertVec.ofVec x) r) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  congr 1
  ext y
  change spatialLength (y - x) < r ↔ dist (HilbertVec.ofVec y) (HilbertVec.ofVec x) < r
  rw [Analysis.spatialLength_eq_norm, dist_eq_norm, ← HilbertVec.ofVecL_apply, map_sub,
    HilbertVec.ofVecL_apply, HilbertVec.ofVecL_apply]

private theorem exterior_density_of_uniform_balls {S : Set (Space n)} {α R : ℝ}
    (hα : 0 < α) (hαle : α ≤ 1) (hR : 0 < R)
    (hballs : ∀ x ∈ frontier S, ∃ e : Space n, spatialLength e = 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) R, {y | spatialLength (y - (x + t • e)) < α * t} ⊆ Sᶜ) :
    HasExteriorDensity S := by
  refine ⟨(α / 2)^n, R, pow_pos (by positivity) _, hR, fun x hx r hr => ?_⟩
  obtain ⟨e, he, hball⟩ := hballs x hx
  have hr' : r / 2 ∈ Ioo (0 : ℝ) R := ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩
  let c := x + (r / 2) • e
  have hsub : {y | spatialLength (y - c) < (α / 2) * r} ⊆
      {y | spatialLength (y - x) < r} \ S := by
    intro y hy
    change spatialLength (y - c) < (α / 2) * r at hy
    have hy' : spatialLength (y - c) < α * (r / 2) := by linarith
    refine ⟨?_, hball (r / 2) hr' hy'⟩
    change spatialLength (y - x) < r
    have hdiff : y - x = (y - c) + (r / 2) • e := by dsimp [c]; abel
    rw [hdiff]
    apply (spatial_length_add_le _ _).trans_lt
    rw [Analysis.spatialLength_smul, abs_of_pos hr'.1, he, mul_one]
    have hrad := mul_le_mul_of_nonneg_right hαle hr'.1.le
    linarith
  calc
    ENNReal.ofReal ((α / 2)^n) * volume {y | spatialLength (y - x) < r} =
        volume {y | spatialLength (y - c) < (α / 2) * r} := by
      rw [volume_spatial_ball_eq, volume_spatial_ball_eq,
        Measure.addHaar_ball_mul_of_pos volume (HilbertVec.ofVec c) (by positivity : 0 < α / 2),
        Measure.addHaar_ball_center volume (HilbertVec.ofVec x)]
      congr 2
      simp
    _ ≤ _ := measure_mono hsub

private theorem fitted_subunion_geometry (F : FittedBoxes n) (I : Finset (Fin F.count))
    (hI : I.Nonempty) :
    let S := ⋃ j ∈ I, spatialBox (F.lo j) (F.hi j)
    HasExteriorDensity S ∧ ∀ x ∈ frontier S, HasExteriorConeAt S x := by
  let S := ⋃ j ∈ I, spatialBox (F.lo j) (F.hi j)
  change HasExteriorDensity S ∧ ∀ x ∈ frontier S, HasExteriorConeAt S x
  by_cases hn : 0 < n
  · have hS : IsOpen S := isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_spatialBox _ _
    obtain ⟨δ, hδ, horthant⟩ := exists_uniform_exterior_orthants F I hI ⟨0, hn⟩
    let α : ℝ := 1 / (2 * Real.sqrt n)
    have hL : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hα : 0 < α := div_pos one_pos (by linarith)
    have hαle : α ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2 * Real.sqrt n)).mpr (by linarith)
    have hR : 0 < δ / 2 := by positivity
    have hballs (x : Space n) (hx : x ∈ frontier S) :
        ∃ e : Space n, spatialLength e = 1 ∧
          ∀ t ∈ Ioo (0 : ℝ) (δ / 2),
            {y | spatialLength (y - (x + t • e)) < α * t} ⊆ Sᶜ := by
      rw [hS.frontier_eq] at hx
      obtain ⟨s, hs, hout⟩ := horthant x hx.2
      obtain ⟨e, he, hext⟩ := orthant_balls (x := x) hn hs δ
      exact ⟨e, he, fun t ht y hy => hout y (hext t ht y hy)⟩
    refine ⟨exterior_density_of_uniform_balls hα hαle hR hballs, fun x hx => ?_⟩
    obtain ⟨e, he, hext⟩ := hballs x hx
    exact ⟨e, α, δ / 2, he, hα, hR, hext⟩
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    obtain ⟨j, hj⟩ := hI
    have hS : S = univ := eq_univ_of_forall fun x =>
      mem_iUnion₂.mpr ⟨j, hj, fun i => Fin.elim0 i⟩
    rw [hS]
    constructor
    · refine ⟨1, 1, one_pos, one_pos, fun x hx => ?_⟩
      simp only [frontier_univ, mem_empty_iff_false] at hx
    · simp only [frontier_univ, mem_empty_iff_false, false_implies, implies_true]

/-- A compact set has a fitted box cover inside its open neighborhood, and every fitted
subunion has exterior cones and uniform exterior density. -/
theorem exists_fitted_boxes_with_density {n : ℕ} (K U : Set (Space n))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    (∃ F : FittedBoxes n, K ⊆ F.base ∧ closure F.base ⊆ U) ∧
      ∀ (F : FittedBoxes n) (I : Finset (Fin F.count)), I.Nonempty →
        let S := ⋃ j ∈ I, spatialBox (F.lo j) (F.hi j)
        HasExteriorDensity S ∧ ∀ x ∈ frontier S, HasExteriorConeAt S x :=
  ⟨exists_fitted_cover K U hK hU hKU, fitted_subunion_geometry⟩

end PParabolic.Coefficient.Internal
