/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.Analysis.BoxIntegral.Partition.Split
namespace BoxIntegral
end BoxIntegral
namespace BoxIntegral.Box
end BoxIntegral.Box
namespace BoxIntegral.SeparatedBoxes
end BoxIntegral.SeparatedBoxes
namespace EuclideanSpace
end EuclideanSpace
namespace Set
end Set

public section


open MeasureTheory Metric Set Bornology

namespace NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every half-difference has norm at most half the diameter. -/
private theorem norm_half_sub_le_half_diam {A : Set E} (hA : IsBounded A)
    {x y : E} (hx : x ∈ A) (hy : y ∈ A) :
    ‖(1 / 2 : ℝ) • (x - y)‖ ≤ diam A / 2 := by
  rw [norm_smul, Real.norm_eq_abs]
  norm_num
  have h := dist_le_diam_of_mem hA hx hy
  rw [dist_eq_norm] at h
  linarith

/-- The half-difference image is contained in the sharp comparison ball. -/
private theorem half_sub_image_subset_closedBall {A : Set E} (hA : IsBounded A) :
    (fun p : E × E => (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A) ⊆
      closedBall (0 : E) (diam A / 2) := by
  rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  simpa only [mem_closedBall, dist_zero_right] using
    norm_half_sub_le_half_diam hA hx hy

/-- The half-difference image is symmetric without any hypothesis on the input set. -/
private theorem neg_mem_half_sub_image {A : Set E} {z : E}
    (hz : z ∈ (fun p : E × E => (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A)) :
    -z ∈ (fun p : E × E => (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A) := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hz
  refine ⟨(y, x), ⟨hy, hx⟩, ?_⟩
  simp only [← neg_sub x y, smul_neg]

/-- Compact inputs yield a compact half-difference set, suitable for a compact-set
Brunn--Minkowski theorem. -/
private theorem isCompact_half_sub_image {A : Set E} (hA : IsCompact A) :
    IsCompact ((fun p : E × E => (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A)) := by
  apply (hA.prod hA).image
  exact (continuous_fst.sub continuous_snd).const_smul (1 / 2 : ℝ)

/-- Central symmetry supplies the opposite point needed for the half-diameter radius. -/
private theorem subset_closedBall_half_diam_of_symmetric {A : Set E} (hA : IsBounded A)
    (c : E) (hsymm : ∀ x ∈ A, 2 • c - x ∈ A) :
    A ⊆ closedBall c (diam A / 2) := by
  intro x hx
  have h := dist_le_diam_of_mem hA hx (hsymm x hx)
  have heq : x - (2 • c - x) = (2 : ℝ) • (x - c) := by
    simp only [two_smul]
    abel
  rw [dist_eq_norm, heq, norm_smul] at h
  norm_num at h
  rw [mem_closedBall, dist_eq_norm]
  linarith

end NormedSpace

namespace EuclideanSpace

variable {d : ℕ} [NeZero d]

/-- The volume of the sharp comparison ball, including the zero-diameter endpoint. -/
private theorem volume_closedBall_half_diam (A : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) :
    volume (closedBall c (diam A / 2)) =
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ENNReal.ofReal (diam A / 2) ^ d := by
  rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  exact mul_comm _ _

/-- Upper geometric half of the Brunn--Minkowski isodiametric argument. -/
private theorem volume_half_sub_image_le {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsBounded A) :
    volume ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A)) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ENNReal.ofReal (diam A / 2) ^ d := by
  calc
    _ ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (diam A / 2)) :=
      measure_mono (NormedSpace.half_sub_image_subset_closedBall hA)
    _ = _ := volume_closedBall_half_diam A 0

/-- Sharp isodiametric inequality for sets centrally symmetric about a specified center.
This is a component result; general sets require the Brunn--Minkowski lower bound. -/
private theorem volume_le_unitBall_mul_half_diam_pow_of_symmetric
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsBounded A)
    (c : EuclideanSpace ℝ (Fin d)) (hsymm : ∀ x ∈ A, 2 • c - x ∈ A) :
    volume A ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      ENNReal.ofReal (diam A / 2) ^ d := by
  calc
    _ ≤ volume (closedBall c (diam A / 2)) :=
      measure_mono (NormedSpace.subset_closedBall_half_diam_of_symmetric hA c hsymm)
    _ = _ := volume_closedBall_half_diam A c

end EuclideanSpace


open MeasureTheory Metric Set Bornology
open scoped Pointwise
namespace Real

/-- Translation invariance in image form, without a measurability restriction. -/
private theorem volume_image_add_const (A : Set ℝ) (b : ℝ) :
    volume ((fun x => x + b) '' A) = volume A := by
  have heq : (fun x => x + b) '' A = (fun x => x + (-b)) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x - b, hx, sub_add_cancel x b⟩
  rw [heq, measure_preimage_add_right]

/-- One-dimensional compact Brunn--Minkowski: the endpoint translates overlap
only at one point and both lie in the sumset. -/
private theorem volume_add_volume_le_volume_sum_image
    {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hneA : A.Nonempty) (hneB : B.Nonempty) :
    volume A + volume B ≤ volume ((fun p : ℝ × ℝ => p.1 + p.2) '' (A ×ˢ B)) := by
  let a := sSup A
  let b := sInf B
  have ha : a ∈ A := hA.sSup_mem hneA
  have hb : b ∈ B := hB.sInf_mem hneB
  let S := (fun x => x + b) '' A
  let T := (fun y => y + a) '' B
  have hT : MeasurableSet T := (hB.image (continuous_id.add_const a)).measurableSet
  have hnull : volume (S ∩ T) = 0 := by
    apply measure_mono_null (t := {a + b}) _ (measure_singleton _)
    rintro z ⟨⟨x, hx, rfl⟩, y, hy, heq⟩
    have hxle : x ≤ a := le_csSup hA.bddAbove hx
    have hyle : b ≤ y := csInf_le hB.bddBelow hy
    simp only [mem_singleton_iff]
    linarith
  have hsub : S ∪ T ⊆ (fun p : ℝ × ℝ => p.1 + p.2) '' (A ×ˢ B) := by
    rintro z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨(x, b), ⟨hx, hb⟩, rfl⟩
    · exact ⟨(a, y), ⟨ha, hy⟩, add_comm a y⟩
  have hu := measure_union_add_inter (μ := volume) S hT
  rw [hnull, add_zero] at hu
  calc
    volume A + volume B = volume S + volume T := by
      rw [volume_image_add_const, volume_image_add_const]
    _ = volume (S ∪ T) := hu.symm
    _ ≤ _ := measure_mono hsub

/-- The compact half-difference lower bound in dimension one. -/
private theorem volume_le_volume_half_sub_image {A : Set ℝ} (hA : IsCompact A) :
    volume A ≤ volume ((fun p : ℝ × ℝ => (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A)) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  have h := volume_add_volume_le_volume_sum_image hA hA.neg hne hne.neg
  rw [(volume : Measure ℝ).measure_neg] at h
  have heq : (fun p : ℝ × ℝ => (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A) =
      (1 / 2 : ℝ) • ((fun p : ℝ × ℝ => p.1 + p.2) '' (A ×ˢ (-A))) := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨x - y, ⟨(x, -y), ⟨hx, by simpa using hy⟩, by simp [sub_eq_add_neg]⟩, rfl⟩
    · rintro ⟨w, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩
      exact ⟨(x, -y), ⟨hx, by simpa using hy⟩, by simp⟩
  rw [heq, Measure.addHaar_smul]
  norm_num only [Module.finrank_self, pow_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]
  calc
    volume A = (1 / 2 : ENNReal) * (volume A + volume A) := by
      rw [mul_add, ← add_mul]
      simp only [one_div, ENNReal.inv_two_add_inv_two, one_mul]
    _ ≤ _ := mul_le_mul_right h _

/-- Sharp real-line diameter bound, with the radius form used in the Euclidean theorem. -/
private theorem volume_le_unitBall_mul_half_diam (A : Set ℝ) (hA : IsBounded A) :
    volume A ≤ volume (ball (0 : ℝ) 1) * ENNReal.ofReal (diam A / 2) := by
  have h := volume_le_diam A
  rw [← ENNReal.ofReal_toReal hA.ediam_ne_top] at h
  calc
    volume A ≤ ENNReal.ofReal (diam A) := h
    _ = volume (ball (0 : ℝ) 1) * ENNReal.ofReal (diam A / 2) := by
      rw [Real.volume_ball, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 * 1)]
      congr 1
      ring

end Real

namespace EuclideanSpace

/-- Sharp isodiametric inequality in the one-dimensional Euclidean carrier. -/
private theorem volume_le_unitBall_mul_half_diam_pow_fin_one
    (A : Set (EuclideanSpace ℝ (Fin 1))) (hA : IsBounded A) :
    volume A ≤ volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) *
      ENNReal.ofReal (diam A / 2) ^ 1 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  have hm : volume (e '' A) = volume A := by
    have heq : e '' A = e.symm ⁻¹' A := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    rw [heq]
    exact e.symm.measurePreserving.measure_preimage_emb
      e.symm.toMeasurableEquiv.measurableEmbedding A
  have hb : volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) =
      volume (ball (0 : ℝ) 1) := by
    have hh := e.measurePreserving.measure_preimage_emb
      e.toMeasurableEquiv.measurableEmbedding (ball (0 : ℝ) 1)
    have heq : e ⁻¹' ball (0 : ℝ) 1 = ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      ext x
      simp only [mem_preimage, mem_ball, dist_zero_right, e.norm_map]
    exact heq ▸ hh
  have h := Real.volume_le_unitBall_mul_half_diam (e '' A)
    (e.lipschitz.isBounded_image hA)
  rw [hm, e.isometry.diam_image] at h
  rw [hb, pow_one]
  exact h

end EuclideanSpace

namespace EuclideanSpace

/-- Compact half-difference Brunn--Minkowski in the exact one-dimensional Euclidean model. -/
private theorem volume_le_volume_half_sub_image_fin_one
    {A : Set (EuclideanSpace ℝ (Fin 1))} (hA : IsCompact A) :
    volume A ≤ volume ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A)) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  have hm (S : Set (EuclideanSpace ℝ (Fin 1))) : volume (e '' S) = volume S := by
    have heq : e '' S = e.symm ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    rw [heq]
    exact e.symm.measurePreserving.measure_preimage_emb
      e.symm.toMeasurableEquiv.measurableEmbedding S
  have heq : e '' ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
        (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A)) =
      (fun p : ℝ × ℝ => (1 / 2 : ℝ) • (p.1 - p.2)) '' ((e '' A) ×ˢ (e '' A)) := by
    ext z
    constructor
    · rintro ⟨w, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩
      exact ⟨(e x, e y), ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, by simp⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
      exact ⟨(1 / 2 : ℝ) • (x - y), ⟨(x, y), ⟨hx, hy⟩, rfl⟩, by simp⟩
  have h := Real.volume_le_volume_half_sub_image (hA.image e.continuous)
  rw [hm, ← heq, hm] at h
  exact h

end EuclideanSpace


open MeasureTheory Set

namespace Set

/-- Midpoint sums of nonempty coordinate boxes are the box of midpoint endpoints. -/
private theorem half_add_image_Icc_pi {ι : Type*} (a b c e : ι → ℝ)
    (hab : a ≤ b) (hce : c ≤ e) :
    (fun p : (ι → ℝ) × (ι → ℝ) => (1 / 2 : ℝ) • (p.1 + p.2)) ''
      (Icc a b ×ˢ Icc c e) =
      Icc (fun i => (a i + c i) / 2) (fun i => (b i + e i) / 2) := by
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hax, hxb⟩, ⟨hcy, hye⟩⟩, rfl⟩
    constructor <;> intro i
    · change (a i + c i) / 2 ≤ (1 / 2 : ℝ) * (x i + y i)
      linarith [hax i, hcy i]
    · change (1 / 2 : ℝ) * (x i + y i) ≤ (b i + e i) / 2
      linarith [hxb i, hye i]
  · rintro ⟨hl, hu⟩
    let x : ι → ℝ := fun i => max (a i) (2 * z i - e i)
    let y : ι → ℝ := fun i => 2 * z i - x i
    have hx : x ∈ Icc a b := by
      constructor
      · intro i
        exact le_max_left _ _
      · intro i
        exact max_le (hab i) (by linarith [hu i])
    have hy : y ∈ Icc c e := by
      constructor
      · intro i
        change c i ≤ 2 * z i - max (a i) (2 * z i - e i)
        rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
        exact max_le (by linarith [hl i]) (by linarith [hce i])
      · intro i
        have h := le_max_right (a i) (2 * z i - e i)
        change 2 * z i - max (a i) (2 * z i - e i) ≤ e i
        linarith
    refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
    ext i
    change (1 / 2 : ℝ) * (x i + (2 * z i - x i)) = z i
    ring

end Set

namespace Real

/-- Root-free multiplicative midpoint Brunn--Minkowski for one coordinate box pair.
This is the base case for an equal-volume finite-box splitting proof. -/
private theorem volume_Icc_mul_volume_Icc_le_volume_half_add_sq
    {ι : Type*} [Fintype ι] (a b c e : ι → ℝ) (hab : a ≤ b) (hce : c ≤ e) :
    volume (Icc a b) * volume (Icc c e) ≤
      volume ((fun p : (ι → ℝ) × (ι → ℝ) => (1 / 2 : ℝ) • (p.1 + p.2)) ''
        (Icc a b ×ˢ Icc c e)) ^ 2 := by
  rw [half_add_image_Icc_pi a b c e hab hce]
  simp only [volume_Icc_pi]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro i _
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (hab i)),
    ← ENNReal.ofReal_pow (by linarith [hab i, hce i])]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg ((b i - a i) - (e i - c i))]

end Real

namespace Real

/-- Separated midpoint pieces can be added in the finite-box splitting induction.
Their possible overlap is confined to a coordinate hyperplane of zero volume. -/
private theorem volume_half_add_pieces_add_le
    {ι : Type*} [Fintype ι] (i : ι) (a b : ℝ)
    {A₀ A₁ B₀ B₁ : Set (ι → ℝ)}
    (hA₁ : IsCompact A₁) (hB₁ : IsCompact B₁)
    (hAl : ∀ x ∈ A₀, x i ≤ a) (hAr : ∀ x ∈ A₁, a ≤ x i)
    (hBl : ∀ y ∈ B₀, y i ≤ b) (hBr : ∀ y ∈ B₁, b ≤ y i) :
    volume ((fun p : (ι → ℝ) × (ι → ℝ) => (1 / 2 : ℝ) • (p.1 + p.2)) ''
      (A₀ ×ˢ B₀)) +
    volume ((fun p : (ι → ℝ) × (ι → ℝ) => (1 / 2 : ℝ) • (p.1 + p.2)) ''
      (A₁ ×ˢ B₁)) ≤
    volume ((fun p : (ι → ℝ) × (ι → ℝ) => (1 / 2 : ℝ) • (p.1 + p.2)) ''
      ((A₀ ∪ A₁) ×ˢ (B₀ ∪ B₁))) := by
  let f : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) := fun p => (1 / 2 : ℝ) • (p.1 + p.2)
  let S := f '' (A₀ ×ˢ B₀)
  let T := f '' (A₁ ×ˢ B₁)
  have hT : MeasurableSet T := ((hA₁.prod hB₁).image
    ((continuous_fst.add continuous_snd).const_smul (1 / 2 : ℝ))).measurableSet
  have hn : volume (S ∩ T) = 0 := by
    apply measure_mono_null (t := {z : ι → ℝ | z i = (a + b) / 2}) _
      (Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i ((a + b) / 2))
    rintro z ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, hz⟩, ⟨⟨u, v⟩, ⟨hu, hv⟩, hw⟩⟩
    have hz' := congrFun hz i
    have hw' := congrFun hw i
    change (1 / 2 : ℝ) * (x i + y i) = z i at hz'
    change (1 / 2 : ℝ) * (u i + v i) = z i at hw'
    change z i = (a + b) / 2
    linarith [hAl x hx, hAr u hu, hBl y hy, hBr v hv]
  have hsub : S ∪ T ⊆ f '' ((A₀ ∪ A₁) ×ˢ (B₀ ∪ B₁)) := by
    rintro z (⟨p, ⟨hp, hq⟩, rfl⟩ | ⟨p, ⟨hp, hq⟩, rfl⟩)
    · exact ⟨p, ⟨Or.inl hp, Or.inl hq⟩, rfl⟩
    · exact ⟨p, ⟨Or.inr hp, Or.inr hq⟩, rfl⟩
  have hu := measure_union_add_inter (μ := volume) S hT
  rw [hn, add_zero] at hu
  exact hu.symm.trans_le (measure_mono hsub)

end Real

namespace Real

/-- Equal-volume single-box base case of midpoint Brunn--Minkowski. -/
private theorem volume_Icc_le_volume_half_add_of_volume_eq
    {ι : Type*} [Fintype ι] (a b c e : ι → ℝ) (hab : a ≤ b) (hce : c ≤ e)
    (hvol : volume (Icc a b) = volume (Icc c e)) :
    volume (Icc a b) ≤
      volume ((fun p : (ι → ℝ) × (ι → ℝ) => (1 / 2 : ℝ) • (p.1 + p.2)) ''
        (Icc a b ×ˢ Icc c e)) := by
  apply (ENNReal.pow_le_pow_left_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
  have h := volume_Icc_mul_volume_Icc_le_volume_half_add_sq a b c e hab hce
  simpa only [← hvol, pow_two] using h

end Real


open MeasureTheory Metric Set Bornology Filter
open scoped Topology

namespace NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Half-differences of closed neighborhoods stay in the same-radius neighborhood
of the compact half-difference set. -/
private theorem half_sub_image_cthickening_subset {A : Set E} (hA : IsCompact A)
    {r : ℝ} (hr : 0 ≤ r) :
    (fun p : E × E => (1 / 2 : ℝ) • (p.1 - p.2)) ''
      (cthickening r A ×ˢ cthickening r A) ⊆
      cthickening r ((fun p : E × E => (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A)) := by
  rw [hA.cthickening_eq_biUnion_closedBall hr]
  rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
  obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp hy
  refine mem_cthickening_of_dist_le _ ((1 / 2 : ℝ) • (a - b)) r _ ?_ ?_
  · exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  rw [dist_eq_norm, ← smul_sub, norm_smul]
  have heq : (x - y) - (a - b) = (x - a) - (y - b) := by abel
  rw [heq]
  have hn := norm_sub_le (x - a) (y - b)
  rw [mem_closedBall, dist_eq_norm] at hxa hyb
  norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

end NormedSpace

namespace Real

/-- Finite closed coordinate-box outer approximations of a compact set.
The metric here is the coordinate sup metric; no Hausdorff metric is transported. -/
private theorem exists_finite_box_cover_subset_cthickening {ι : Type*} [Fintype ι]
    {K : Set (ι → ℝ)} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ S : Set (ι → ℝ), S ⊆ K ∧ S.Finite ∧
      K ⊆ ⋃ x ∈ S, Icc (fun i => x i - r) (fun i => x i + r) ∧
      (⋃ x ∈ S, Icc (fun i => x i - r) (fun i => x i + r)) ⊆ cthickening r K := by
  obtain ⟨S, hSK, hSf, hcover⟩ := hK.elim_finite_subcover_image
    (c := fun x => ball x r) (fun _ _ => isOpen_ball)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hr⟩)
  have heq (x : ι → ℝ) :
      Icc (fun i => x i - r) (fun i => x i + r) = closedBall x r := by
    rw [closedBall_pi _ hr.le]
    simp only [Real.closedBall_eq_Icc, ← pi_univ_Icc]
  refine ⟨S, hSK, hSf, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion₂.mpr ⟨y, hy, (heq y).symm ▸ ball_subset_closedBall hxy⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    rw [heq y] at hxy
    exact mem_cthickening_of_dist_le x y r K (hSK hy) hxy

end Real

namespace MeasureTheory

/-- Any outer approximations trapped in shrinking compact neighborhoods have
convergent volume, without a measurability requirement on the approximations. -/
private theorem tendsto_volume_of_subset_cthickening
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsCompact K)
    {U : ℕ → Set E} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hKU : ∀ n, K ⊆ U n) (hUK : ∀ n, U n ⊆ cthickening (r n) K) :
    Tendsto (fun n => volume (U n)) atTop (𝓝 (volume K)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_measure_cthickening_of_isCompact (μ := volume) hK).comp hr)
  · exact fun n => measure_mono (hKU n)
  · exact fun n => measure_mono (hUK n)

end MeasureTheory

namespace MeasureTheory

/-- Half-difference volumes also converge for compact outer approximations.
This controls the sumset side when passing a box-union inequality to compact sets. -/
private theorem tendsto_volume_half_sub_image_of_subset_cthickening
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsCompact K)
    {U : ℕ → Set E} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hrnonneg : ∀ n, 0 ≤ r n) (hKU : ∀ n, K ⊆ U n)
    (hUK : ∀ n, U n ⊆ cthickening (r n) K) :
    Tendsto (fun n => volume ((fun p : E × E => (1 / 2 : ℝ) • (p.1 - p.2)) ''
      (U n ×ˢ U n))) atTop
      (𝓝 (volume ((fun p : E × E => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K)))) := by
  have hC : IsCompact ((fun p : E × E => (1 / 2 : ℝ) • (p.1 - p.2)) ''
      (K ×ˢ K)) :=
    (hK.prod hK).image ((continuous_fst.sub continuous_snd).const_smul (1 / 2 : ℝ))
  apply tendsto_volume_of_subset_cthickening hC hr
  · intro n z hz
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hz
    exact ⟨(x, y), ⟨hKU n hx, hKU n hy⟩, rfl⟩
  · intro n z hz
    apply NormedSpace.half_sub_image_cthickening_subset hK (hrnonneg n)
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hz
    exact ⟨(x, y), ⟨hUK n hx, hUK n hy⟩, rfl⟩

end MeasureTheory


open MeasureTheory Metric Set Bornology Filter
open scoped Topology
namespace Real

/-- Coordinate halfspace masses of a compact set vary continuously with the cut. -/
private theorem continuous_integral_compact_coordinate_cut
    {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} (hK : IsCompact K) (i : ι) :
    Continuous (fun c : ℝ => ∫ x in K, if x i ≤ c then (1 : ℝ) else 0) := by
  let μ : Measure (ι → ℝ) := volume.restrict K
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top⟩
  apply continuous_iff_continuousAt.mpr
  intro c
  apply continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun t =>
      ((measurable_const.indicator
        (isClosed_le (continuous_apply i) continuous_const).measurableSet).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro t
    apply Eventually.of_forall
    intro x
    split_ifs <;> norm_num
  · exact integrable_const 1
  · have hne : ∀ᵐ x : ι → ℝ ∂volume, x i ≠ c := by
      rw [ae_iff, volume_pi]
      simpa only [not_not] using
        Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i c
    filter_upwards [ae_restrict_of_ae hne] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · apply (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hlt] with t ht
      have ht' : x i < t := ht
      simp only [if_pos ht'.le]
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hgt] with t ht
      have ht' : t < x i := ht
      simp only [if_neg ht'.not_ge]

/-- A coordinate hyperplane cuts any prescribed fraction of a compact set's volume. -/
private theorem exists_compact_coordinate_cut_volume
    {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} (hK : IsCompact K) (i : ι)
    {t : ℝ} (ht0 : 0 ≤ t) (htK : t ≤ (volume K).toReal) :
    ∃ c : ℝ, (volume (K ∩ {x | x i ≤ c})).toReal = t := by
  let f : ℝ → ℝ := fun c => ∫ x in K, if x i ≤ c then (1 : ℝ) else 0
  obtain ⟨l, hl⟩ := (hK.image (continuous_apply i)).bddBelow
  obtain ⟨u, hu⟩ := (hK.image (continuous_apply i)).bddAbove
  have hlo : f (l - 1) = 0 := by
    have heq : f (l - 1) = ∫ _x in K, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hxl : l ≤ x i := hl ⟨x, hx, rfl⟩
      exact if_neg (by linarith)
    rw [heq, integral_zero]
  have hhi : f u = (volume K).toReal := by
    have heq : f u = ∫ _x in K, (1 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact if_pos (hu ⟨x, hx, rfl⟩)
    rw [heq]
    simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
  have hrange := intermediate_value_univ (l - 1) u
    (continuous_integral_compact_coordinate_cut hK i)
  obtain ⟨c, hc⟩ := hrange (show t ∈ Icc (f (l - 1)) (f u) by
    rw [hlo, hhi]; exact ⟨ht0, htK⟩)
  refine ⟨c, ?_⟩
  have hid : f c = (volume (K ∩ {x | x i ≤ c})).toReal := by
    change (∫ x, ({x | x i ≤ c}).indicator (fun _ => (1 : ℝ)) x ∂volume.restrict K) = _
    rw [integral_indicator_const (μ := volume.restrict K) (1 : ℝ)
      (isClosed_le (continuous_apply i) continuous_const).measurableSet]
    simp only [smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply
      (isClosed_le (continuous_apply i) continuous_const).measurableSet, inter_comm]
  exact hid.symm.trans hc

/-- The matched-volume coordinate cut in ENNReal form; compactness ensures that
real-valued measure introduces no finiteness loophole. -/
private theorem exists_compact_coordinate_cut_volume_ennreal
    {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} (hK : IsCompact K) (i : ι)
    {t : ENNReal} (htK : t ≤ volume K) :
    ∃ c : ℝ, volume (K ∩ {x | x i ≤ c}) = t := by
  have hfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have htfin : t ≠ ⊤ := ne_top_of_le_ne_top hfin htK
  obtain ⟨c, hc⟩ := exists_compact_coordinate_cut_volume hK i
    ENNReal.toReal_nonneg (ENNReal.toReal_mono hfin htK)
  refine ⟨c, (ENNReal.toReal_eq_toReal_iff' ?_ htfin).mp hc⟩
  exact ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)

end Real


open Set MeasureTheory Function
open scoped Classical
namespace BoxIntegral
namespace Box
variable {ι : Type*}

/-- The positive-width lower part of a box cut by a coordinate hyperplane. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.BoxIntegral.Box.clipLower (I : Box ι) (i : ι) (c : ℝ) (h : I.lower i < c) : Box ι where
  lower := I.lower
  upper := update I.upper i (min c (I.upper i))
  lower_lt_upper := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [update_self] using lt_min h (I.lower_lt_upper i)
    · simpa only [update_of_ne hj] using I.lower_lt_upper j

/-- The positive-width upper part of a box cut by a coordinate hyperplane. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.BoxIntegral.Box.clipUpper (I : Box ι) (i : ι) (c : ℝ) (h : c < I.upper i) : Box ι where
  lower := update I.lower i (max c (I.lower i))
  upper := I.upper
  lower_lt_upper := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [update_self] using max_lt h (I.lower_lt_upper i)
    · simpa only [update_of_ne hj] using I.lower_lt_upper j

private theorem clipLower_bounds (I : Box ι) (i : ι) (c : ℝ) (h : I.lower i < c) :
    I.lower ≤ ((PParabolic.Analysis.Internal.BoxIntegral.Box.clipLower (I := I) i c h)).lower ∧ ((PParabolic.Analysis.Internal.BoxIntegral.Box.clipLower (I := I) i c h)).upper ≤ I.upper := by
  constructor
  · exact le_rfl
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [PParabolic.Analysis.Internal.BoxIntegral.Box.clipLower, update_self] using (min_le_right c (I.upper i))
    · simp only [PParabolic.Analysis.Internal.BoxIntegral.Box.clipLower, update_of_ne hj, le_refl]

private theorem clipUpper_bounds (I : Box ι) (i : ι) (c : ℝ) (h : c < I.upper i) :
    I.lower ≤ ((PParabolic.Analysis.Internal.BoxIntegral.Box.clipUpper (I := I) i c h)).lower ∧ ((PParabolic.Analysis.Internal.BoxIntegral.Box.clipUpper (I := I) i c h)).upper ≤ I.upper := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [PParabolic.Analysis.Internal.BoxIntegral.Box.clipUpper, update_self] using (le_max_right c (I.lower i))
    · simp only [PParabolic.Analysis.Internal.BoxIntegral.Box.clipUpper, update_of_ne hj, le_refl]
  · exact le_rfl

private theorem clipLower_Icc (I : Box ι) (i : ι) (c : ℝ) (h : I.lower i < c) :
    ((PParabolic.Analysis.Internal.BoxIntegral.Box.clipLower (I := I) i c h)).Icc = I.Icc ∩ {x | x i ≤ c} := by
  ext x
  change (I.lower ≤ x ∧ x ≤ update I.upper i (min c (I.upper i))) ↔
    (I.lower ≤ x ∧ x ≤ I.upper) ∧ x i ≤ c
  simp only [le_update_iff, le_min_iff]
  constructor
  · rintro ⟨hl, ⟨hc, hi⟩, ho⟩
    refine ⟨⟨hl, ?_⟩, hc⟩
    intro j
    by_cases hj : j = i
    · simpa only [hj] using hi
    · exact ho j hj
  · rintro ⟨⟨hl, hu⟩, hc⟩
    exact ⟨hl, ⟨hc, hu i⟩, fun j _ => hu j⟩

private theorem clipUpper_Icc (I : Box ι) (i : ι) (c : ℝ) (h : c < I.upper i) :
    ((PParabolic.Analysis.Internal.BoxIntegral.Box.clipUpper (I := I) i c h)).Icc = I.Icc ∩ {x | c ≤ x i} := by
  ext x
  change (update I.lower i (max c (I.lower i)) ≤ x ∧ x ≤ I.upper) ↔
    (I.lower ≤ x ∧ x ≤ I.upper) ∧ c ≤ x i
  simp only [update_le_iff, max_le_iff]
  constructor
  · rintro ⟨⟨⟨hc, hi⟩, ho⟩, hu⟩
    refine ⟨⟨?_, hu⟩, hc⟩
    intro j
    by_cases hj : j = i
    · simpa only [hj] using hi
    · exact ho j hj
  · rintro ⟨⟨hl, hu⟩, hc⟩
    exact ⟨⟨⟨hc, hl i⟩, fun j _ => hl j⟩, hu⟩

end Box

/-- A finite family whose distinct boxes have disjoint interiors, expressed by a
separating coordinate. This condition is preserved when boxes are clipped. -/
@[expose] def _root_.PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes {ι : Type*} (s : Finset (Box ι)) : Prop :=
  ∀ I ∈ s, ∀ J ∈ s, I ≠ J → ∃ i, I.upper i ≤ J.lower i ∨ J.upper i ≤ I.lower i

/-- Union of the closed cells of a finite box family. -/
@[expose] def _root_.PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion {ι : Type*} (s : Finset (Box ι)) : Set (ι → ℝ) :=
  ⋃ I ∈ s, I.Icc

/-- Nondegenerate lower pieces; each original box contributes at most one piece. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.BoxIntegral.lowerClips {ι : Type*} (s : Finset (Box ι)) (i : ι) (c : ℝ) :
    Finset (Box ι) :=
  (s.filter (fun I => I.lower i < c)).attach.image
    (fun I => (PParabolic.Analysis.Internal.BoxIntegral.Box.clipLower (I := I.val) i c ((Finset.mem_filter (s := s) (p := fun I => I.lower i < c) (a := I.val)).mp I.property).2))

/-- Nondegenerate upper pieces; each original box contributes at most one piece. -/
@[expose] noncomputable def _root_.PParabolic.Analysis.Internal.BoxIntegral.upperClips {ι : Type*} (s : Finset (Box ι)) (i : ι) (c : ℝ) :
    Finset (Box ι) :=
  (s.filter (fun I => c < I.upper i)).attach.image
    (fun I => (PParabolic.Analysis.Internal.BoxIntegral.Box.clipUpper (I := I.val) i c ((Finset.mem_filter (s := s) (p := fun I => c < I.upper i) (a := I.val)).mp I.property).2))

private theorem mem_lowerClips {ι : Type*} {s : Finset (Box ι)} {i : ι} {c : ℝ} {J : Box ι} :
    J ∈ PParabolic.Analysis.Internal.BoxIntegral.lowerClips s i c ↔ ∃ I ∈ s, ∃ h : I.lower i < c, (PParabolic.Analysis.Internal.BoxIntegral.Box.clipLower (I := I) i c h) = J := by
  simp only [PParabolic.Analysis.Internal.BoxIntegral.lowerClips, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨I.val, (Finset.mem_filter.mp I.property).1, _, rfl⟩
  · rintro ⟨I, hI, h, rfl⟩
    exact ⟨⟨I, Finset.mem_filter.mpr ⟨hI, h⟩⟩, rfl⟩

private theorem mem_upperClips {ι : Type*} {s : Finset (Box ι)} {i : ι} {c : ℝ} {J : Box ι} :
    J ∈ PParabolic.Analysis.Internal.BoxIntegral.upperClips s i c ↔ ∃ I ∈ s, ∃ h : c < I.upper i, (PParabolic.Analysis.Internal.BoxIntegral.Box.clipUpper (I := I) i c h) = J := by
  simp only [PParabolic.Analysis.Internal.BoxIntegral.upperClips, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨I.val, (Finset.mem_filter.mp I.property).1, _, rfl⟩
  · rintro ⟨I, hI, h, rfl⟩
    exact ⟨⟨I, Finset.mem_filter.mpr ⟨hI, h⟩⟩, rfl⟩

private theorem card_lowerClips_le {ι : Type*} (s : Finset (Box ι)) (i : ι) (c : ℝ) :
    (PParabolic.Analysis.Internal.BoxIntegral.lowerClips s i c).card ≤ (s.filter (fun I => I.lower i < c)).card := by
  exact Finset.card_image_le.trans_eq Finset.card_attach

private theorem card_upperClips_le {ι : Type*} (s : Finset (Box ι)) (i : ι) (c : ℝ) :
    (PParabolic.Analysis.Internal.BoxIntegral.upperClips s i c).card ≤ (s.filter (fun I => c < I.upper i)).card := by
  exact Finset.card_image_le.trans_eq Finset.card_attach


private theorem SeparatedBoxes.lowerClips {ι : Type*} {s : Finset (Box ι)} (hs : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes s)
    (i : ι) (c : ℝ) : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes (PParabolic.Analysis.Internal.BoxIntegral.lowerClips s i c) := by
  rintro I hI J hJ hIJ
  obtain ⟨A, hA, ha, rfl⟩ := mem_lowerClips.mp hI
  obtain ⟨B, hB, hb, rfl⟩ := mem_lowerClips.mp hJ
  have hAB : A ≠ B := by rintro rfl; exact hIJ rfl
  obtain ⟨j, hj | hj⟩ := hs A hA B hB hAB
  · exact ⟨j, Or.inl (((A.clipLower_bounds i c ha).2 j).trans
      (hj.trans ((B.clipLower_bounds i c hb).1 j)))⟩
  · exact ⟨j, Or.inr (((B.clipLower_bounds i c hb).2 j).trans
      (hj.trans ((A.clipLower_bounds i c ha).1 j)))⟩

private theorem SeparatedBoxes.upperClips {ι : Type*} {s : Finset (Box ι)} (hs : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes s)
    (i : ι) (c : ℝ) : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes (PParabolic.Analysis.Internal.BoxIntegral.upperClips s i c) := by
  rintro I hI J hJ hIJ
  obtain ⟨A, hA, ha, rfl⟩ := mem_upperClips.mp hI
  obtain ⟨B, hB, hb, rfl⟩ := mem_upperClips.mp hJ
  have hAB : A ≠ B := by rintro rfl; exact hIJ rfl
  obtain ⟨j, hj | hj⟩ := hs A hA B hB hAB
  · exact ⟨j, Or.inl (((A.clipUpper_bounds i c ha).2 j).trans
      (hj.trans ((B.clipUpper_bounds i c hb).1 j)))⟩
  · exact ⟨j, Or.inr (((B.clipUpper_bounds i c hb).2 j).trans
      (hj.trans ((A.clipUpper_bounds i c ha).1 j)))⟩

/-- Both children have strictly fewer cells; crossing cells need not be excluded. -/
private theorem SeparatedBoxes.exists_cut_card_lt {ι : Type*} {s : Finset (Box ι)}
    (hs : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes s) (hcard : 1 < s.card) :
    ∃ i c, (PParabolic.Analysis.Internal.BoxIntegral.lowerClips s i c).card < s.card ∧ (PParabolic.Analysis.Internal.BoxIntegral.upperClips s i c).card < s.card := by
  obtain ⟨I, hI, J, hJ, hIJ⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨i, hij | hji⟩ := hs I hI J hJ hIJ
  · refine ⟨i, I.upper i, ?_, ?_⟩
    · exact (card_lowerClips_le s i _).trans_lt (Finset.card_lt_card
        (Finset.filter_ssubset.mpr ⟨J, hJ, not_lt.mpr hij⟩))
    · exact (card_upperClips_le s i _).trans_lt (Finset.card_lt_card
        (Finset.filter_ssubset.mpr ⟨I, hI, lt_irrefl _⟩))
  · refine ⟨i, J.upper i, ?_, ?_⟩
    · exact (card_lowerClips_le s i _).trans_lt (Finset.card_lt_card
        (Finset.filter_ssubset.mpr ⟨I, hI, not_lt.mpr hji⟩))
    · exact (card_upperClips_le s i _).trans_lt (Finset.card_lt_card
        (Finset.filter_ssubset.mpr ⟨J, hJ, lt_irrefl _⟩))

private theorem isCompact_closedBoxUnion {ι : Type*} [Fintype ι] (s : Finset (Box ι)) :
    IsCompact (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) :=
  s.isCompact_biUnion (fun I _ => I.isCompact_Icc)

private theorem closedBoxUnion_lowerClips_subset {ι : Type*} (s : Finset (Box ι)) (i : ι) (c : ℝ) :
    PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips s i c) ⊆ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s ∩ {x | x i ≤ c} := by
  rintro x hx
  obtain ⟨J, hJ, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨I, hI, h, rfl⟩ := mem_lowerClips.mp hJ
  rw [I.clipLower_Icc i c h] at hx
  exact ⟨mem_iUnion₂.mpr ⟨I, hI, hx.1⟩, hx.2⟩

private theorem closedBoxUnion_upperClips_subset {ι : Type*} (s : Finset (Box ι)) (i : ι) (c : ℝ) :
    PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.upperClips s i c) ⊆ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s ∩ {x | c ≤ x i} := by
  rintro x hx
  obtain ⟨J, hJ, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨I, hI, h, rfl⟩ := mem_upperClips.mp hJ
  rw [I.clipUpper_Icc i c h] at hx
  exact ⟨mem_iUnion₂.mpr ⟨I, hI, hx.1⟩, hx.2⟩

private theorem mem_closedBoxUnion_lowerClips_of_lt {ι : Type*} {s : Finset (Box ι)} {i : ι} {c : ℝ}
    {x : ι → ℝ} (hx : x ∈ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) (hxc : x i < c) :
    x ∈ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips s i c) := by
  obtain ⟨I, hI, hx⟩ := mem_iUnion₂.mp hx
  have h : I.lower i < c := (hx.1 i).trans_lt hxc
  refine mem_iUnion₂.mpr ⟨(PParabolic.Analysis.Internal.BoxIntegral.Box.clipLower (I := I) i c h), mem_lowerClips.mpr ⟨I, hI, h, rfl⟩, ?_⟩
  rw [I.clipLower_Icc i c h]
  exact ⟨hx, hxc.le⟩

private theorem mem_closedBoxUnion_upperClips_of_lt {ι : Type*} {s : Finset (Box ι)} {i : ι} {c : ℝ}
    {x : ι → ℝ} (hx : x ∈ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) (hcx : c < x i) :
    x ∈ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.upperClips s i c) := by
  obtain ⟨I, hI, hx⟩ := mem_iUnion₂.mp hx
  have h : c < I.upper i := hcx.trans_le (hx.2 i)
  refine mem_iUnion₂.mpr ⟨(PParabolic.Analysis.Internal.BoxIntegral.Box.clipUpper (I := I) i c h), mem_upperClips.mpr ⟨I, hI, h, rfl⟩, ?_⟩
  rw [I.clipUpper_Icc i c h]
  exact ⟨hx, hcx.le⟩

private theorem volume_lowerClips {ι : Type*} [Fintype ι] (s : Finset (Box ι)) (i : ι) (c : ℝ) :
    volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips s i c)) = volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s ∩ {x | x i ≤ c}) := by
  apply measure_congr
  have hne : ∀ᵐ x : ι → ℝ ∂volume, x i ≠ c := by
    rw [ae_iff, volume_pi]
    simpa only [not_not] using Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i c
  filter_upwards [hne] with x hx
  apply propext
  constructor
  · intro h
    exact closedBoxUnion_lowerClips_subset s i c h
  · intro h
    exact mem_closedBoxUnion_lowerClips_of_lt h.1 (lt_of_le_of_ne h.2 hx)

private theorem volume_upperClips {ι : Type*} [Fintype ι] (s : Finset (Box ι)) (i : ι) (c : ℝ) :
    volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.upperClips s i c)) = volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s ∩ {x | c ≤ x i}) := by
  apply measure_congr
  have hne : ∀ᵐ x : ι → ℝ ∂volume, x i ≠ c := by
    rw [ae_iff, volume_pi]
    simpa only [not_not] using Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i c
  filter_upwards [hne] with x hx
  apply propext
  constructor
  · intro h
    exact closedBoxUnion_upperClips_subset s i c h
  · intro h
    exact mem_closedBoxUnion_upperClips_of_lt h.1 (lt_of_le_of_ne h.2 hx.symm)

private theorem volume_coordinate_halves_add {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    (hK : MeasurableSet K) (i : ι) (c : ℝ) :
    volume (K ∩ {x | x i ≤ c}) + volume (K ∩ {x | c ≤ x i}) = volume K := by
  have hnull : volume ((K ∩ {x | x i ≤ c}) ∩ (K ∩ {x | c ≤ x i})) = 0 := by
    apply measure_mono_null (t := {x : ι → ℝ | x i = c}) _
      (Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i c)
    exact fun x hx => le_antisymm hx.1.2 hx.2.2
  have hu : (K ∩ {x | x i ≤ c}) ∪ (K ∩ {x | c ≤ x i}) = K := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => h.elim And.left And.left, fun hx => (le_total (x i) c).elim
      (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)⟩
  have h := measure_union_add_inter (μ := volume) (t := K ∩ {x | c ≤ x i})
    (K ∩ {x | x i ≤ c})
    (hK.inter (isClosed_le continuous_const (continuous_apply i)).measurableSet)
  rw [hnull, add_zero, hu] at h
  exact h.symm

private theorem volume_clips_add {ι : Type*} [Fintype ι] (s : Finset (Box ι)) (i : ι) (c : ℝ) :
    volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips s i c)) + volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.upperClips s i c)) =
      volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) := by
  rw [volume_lowerClips, volume_upperClips]
  exact volume_coordinate_halves_add (isCompact_closedBoxUnion s).measurableSet i c

end BoxIntegral

namespace Set
/-- Literal midpoint image of a pair of sets. -/
@[expose] def _root_.PParabolic.Analysis.Internal.Set.midpointSum {E : Type*} [Add E] [SMul ℝ E] (A B : Set E) : Set E :=
  (fun p : E × E => (1 / 2 : ℝ) • (p.1 + p.2)) '' (A ×ˢ B)

private theorem midpointSum_comm {E : Type*} [AddCommMonoid E] [SMul ℝ E] (A B : Set E) :
    PParabolic.Analysis.Internal.Set.midpointSum A B = PParabolic.Analysis.Internal.Set.midpointSum B A := by
  ext z
  constructor <;> rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  · exact ⟨(y, x), ⟨hy, hx⟩, by simp only [add_comm]⟩
  · exact ⟨(y, x), ⟨hy, hx⟩, by simp only [add_comm]⟩

private theorem midpointSum_mono {E : Type*} [Add E] [SMul ℝ E]
    {A B C D : Set E} (hA : A ⊆ C) (hB : B ⊆ D) :
    PParabolic.Analysis.Internal.Set.midpointSum A B ⊆ PParabolic.Analysis.Internal.Set.midpointSum C D := by
  rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact ⟨(x, y), ⟨hA hx, hB hy⟩, rfl⟩
end Set

namespace BoxIntegral
open Set MeasureTheory
open scoped Classical

/-- Equal-volume midpoint Brunn--Minkowski for finite box families with disjoint interiors. -/
private theorem volume_closedBoxUnion_le_volume_midpointSum
    {ι : Type*} [Fintype ι] {s t : Finset (Box ι)}
    (hs : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes s) (ht : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes t)
    (hvol : volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) = volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion t)) :
    volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) ≤ volume (PParabolic.Analysis.Internal.Set.midpointSum (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion t)) := by
  have main (n : ℕ) : ∀ (s t : Finset (Box ι)), s.card + t.card = n →
      PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes s → PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes t →
      volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) = volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion t) →
      volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) ≤ volume (PParabolic.Analysis.Internal.Set.midpointSum (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion t)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s t hsum hs ht hv
      have step (u v : Finset (Box ι)) (huv : u.card + v.card = n)
          (hu : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes u) (hv : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes v)
          (heq : volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion u) = volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion v)) (hlarge : 1 < u.card) :
          volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion u) ≤ volume (PParabolic.Analysis.Internal.Set.midpointSum (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion u) (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion v)) := by
        obtain ⟨i, c, hcl, hcr⟩ := (BoxIntegral.SeparatedBoxes.exists_cut_card_lt (hs := hu) hlarge)
        have hle : volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips u i c)) ≤ volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion v) := by
          rw [← heq]
          exact measure_mono (fun _ hx => (closedBoxUnion_lowerClips_subset u i c hx).1)
        obtain ⟨d, hd⟩ := Real.exists_compact_coordinate_cut_volume_ennreal
          (isCompact_closedBoxUnion v) i hle
        have heq0 : volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips u i c)) =
            volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips v i d)) := by
          rw [volume_lowerClips v i d, hd]
        have heq1 : volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.upperClips u i c)) =
            volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.upperClips v i d)) := by
          have hf : volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips u i c)) ≠ ⊤ :=
            (isCompact_closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips u i c)).measure_lt_top.ne
          apply (ENNReal.add_right_inj hf).mp
          rw [volume_clips_add, heq0, volume_clips_add, heq]
        have hvl : (PParabolic.Analysis.Internal.BoxIntegral.lowerClips v i d).card ≤ v.card :=
          (card_lowerClips_le v i d).trans (Finset.card_filter_le _ _)
        have hvr : (PParabolic.Analysis.Internal.BoxIntegral.upperClips v i d).card ≤ v.card :=
          (card_upperClips_le v i d).trans (Finset.card_filter_le _ _)
        have h0 := ih ((PParabolic.Analysis.Internal.BoxIntegral.lowerClips u i c).card + (PParabolic.Analysis.Internal.BoxIntegral.lowerClips v i d).card) (by omega)
          (PParabolic.Analysis.Internal.BoxIntegral.lowerClips u i c) (PParabolic.Analysis.Internal.BoxIntegral.lowerClips v i d) rfl ((BoxIntegral.SeparatedBoxes.lowerClips (hs := hu) i c)) ((BoxIntegral.SeparatedBoxes.lowerClips (hs := hv) i d)) heq0
        have h1 := ih ((PParabolic.Analysis.Internal.BoxIntegral.upperClips u i c).card + (PParabolic.Analysis.Internal.BoxIntegral.upperClips v i d).card) (by omega)
          (PParabolic.Analysis.Internal.BoxIntegral.upperClips u i c) (PParabolic.Analysis.Internal.BoxIntegral.upperClips v i d) rfl ((BoxIntegral.SeparatedBoxes.upperClips (hs := hu) i c)) ((BoxIntegral.SeparatedBoxes.upperClips (hs := hv) i d)) heq1
        have hglue := Real.volume_half_add_pieces_add_le i c d
          (isCompact_closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.upperClips u i c))
          (isCompact_closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.upperClips v i d))
          (fun _ hx => (closedBoxUnion_lowerClips_subset u i c hx).2)
          (fun _ hx => (closedBoxUnion_upperClips_subset u i c hx).2)
          (fun _ hx => (closedBoxUnion_lowerClips_subset v i d hx).2)
          (fun _ hx => (closedBoxUnion_upperClips_subset v i d hx).2)
        have hsubU : PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips u i c) ∪ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.upperClips u i c) ⊆
            PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion u := by
          rintro x (hx | hx)
          · exact (closedBoxUnion_lowerClips_subset u i c hx).1
          · exact (closedBoxUnion_upperClips_subset u i c hx).1
        have hsubV : PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips v i d) ∪ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.upperClips v i d) ⊆
            PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion v := by
          rintro x (hx | hx)
          · exact (closedBoxUnion_lowerClips_subset v i d hx).1
          · exact (closedBoxUnion_upperClips_subset v i d hx).1
        calc
          volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion u) = volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.lowerClips u i c)) +
              volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (PParabolic.Analysis.Internal.BoxIntegral.upperClips u i c)) := (volume_clips_add u i c).symm
          _ ≤ _ := add_le_add h0 h1
          _ ≤ _ := hglue
          _ ≤ _ := measure_mono (midpointSum_mono hsubU hsubV)
      by_cases hlarge : 1 < s.card
      · exact step s t hsum hs ht hv hlarge
      by_cases hlarge' : 1 < t.card
      · have hh := step t s (by omega) ht hs hv.symm hlarge'
        rw [midpointSum_comm, ← hv] at hh
        exact hh
      by_cases hse : s = ∅
      · subst s
        simp [PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion]
      by_cases hte : t = ∅
      · subst t
        have hz : volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) = 0 := by simpa [PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion] using hv
        rw [hz]
        exact zero_le
      obtain ⟨I, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hse); omega)
      obtain ⟨J, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hte); omega)
      have hv' : volume (Icc I.lower I.upper) = volume (Icc J.lower J.upper) := by
        simpa [PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion, Box.Icc_def] using hv
      simpa [PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion, PParabolic.Analysis.Internal.Set.midpointSum, Box.Icc_def] using
        Real.volume_Icc_le_volume_half_add_of_volume_eq I.lower I.upper J.lower J.upper
          I.lower_le_upper J.lower_le_upper hv'
  exact main _ s t rfl hs ht hvol

end BoxIntegral

namespace BoxIntegral
open Set Function
open scoped Classical

private theorem Box.exists_separating_coordinate_of_disjoint {ι : Type*} {I J : Box ι}
    (hd : Disjoint (I : Set (ι → ℝ)) J) :
    ∃ i, I.upper i ≤ J.lower i ∨ J.upper i ≤ I.lower i := by
  by_contra hn
  push Not at hn
  let x : ι → ℝ := fun i => min (I.upper i) (J.upper i)
  have hxI : x ∈ I := fun i => ⟨lt_min (I.lower_lt_upper i) (hn i).2, min_le_left _ _⟩
  have hxJ : x ∈ J := fun i => ⟨lt_min (hn i).1 (J.lower_lt_upper i), min_le_right _ _⟩
  exact Set.disjoint_left.mp hd hxI hxJ

theorem _root_.PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes.mono {ι : Type*} {s t : Finset (Box ι)}
    (ht : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes t) (hst : s ⊆ t) : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes s := by
  intro I hI J hJ hIJ
  exact ht I (hst hI) J (hst hJ) hIJ

private theorem Prepartition.separatedBoxes {ι : Type*} {I : Box ι} (π : Prepartition I) :
    PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes π.boxes := by
  intro J hJ L hL hJL
  exact Box.exists_separating_coordinate_of_disjoint (π.disjoint_coe_of_mem hJ hL hJL)

private theorem Box.closure_coe_eq_Icc {ι : Type*} (I : Box ι) :
    closure (I : Set (ι → ℝ)) = I.Icc := by
  simp only [Box.coe_eq_pi, closure_pi_set, closure_Ioc (I.lower_ne_upper _),
    Box.Icc_eq_pi]

/-- Every finite union of positive-width closed boxes admits an exact finite
refinement with disjoint interiors. -/
private theorem exists_separated_closedBoxUnion_eq {ι : Type*} [Fintype ι] (s : Finset (Box ι)) :
    ∃ r : Finset (Box ι), PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes r ∧ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion r = PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s := by
  obtain ⟨I, hI⟩ := s.finite_toSet.bddAbove
  obtain ⟨h, hh⟩ := (Prepartition.eventually_not_disjoint_imp_le_of_mem_splitMany s).exists
  let π := Prepartition.splitMany I h
  let r := π.boxes.filter (fun J => ∃ L ∈ s, J ≤ L)
  have hsep : PParabolic.Analysis.Internal.BoxIntegral.SeparatedBoxes r := π.separatedBoxes.mono (Finset.filter_subset _ _)
  have hsets : (⋃ J ∈ r, (J : Set (ι → ℝ))) = ⋃ J ∈ s, (J : Set (ι → ℝ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨J, hJ, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨_, L, hL, hJL⟩ := Finset.mem_filter.mp hJ
      exact mem_iUnion₂.mpr ⟨L, hL, hJL hx⟩
    · intro hx
      obtain ⟨J, hJ, hx⟩ := mem_iUnion₂.mp hx
      have hxI : x ∈ I := hI hJ hx
      have hxπ : x ∈ π.iUnion := by
        rw [Prepartition.iUnion_splitMany]
        exact hxI
      obtain ⟨L, hL, hxL⟩ := π.mem_iUnion.mp hxπ
      have hLJ : L ≤ J := hh I J hJ L hL
        (Box.not_disjoint_coe_iff_nonempty_inter.mpr ⟨x, hx, hxL⟩)
      exact mem_iUnion₂.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, J, hJ, hLJ⟩, hxL⟩
  refine ⟨r, hsep, ?_⟩
  have hc := congrArg closure hsets
  simpa only [Finset.closure_biUnion, Box.closure_coe_eq_Icc, PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion] using hc

/-- Equal-volume midpoint Brunn--Minkowski for arbitrary finite closed-box unions. -/
private theorem volume_closedBoxUnion_le_volume_midpointSum_of_volume_eq
    {ι : Type*} [Fintype ι] (s t : Finset (Box ι))
    (hvol : volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) = volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion t)) :
    volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) ≤ volume (PParabolic.Analysis.Internal.Set.midpointSum (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion t)) := by
  obtain ⟨r, hr, hrs⟩ := exists_separated_closedBoxUnion_eq s
  obtain ⟨q, hq, hqt⟩ := exists_separated_closedBoxUnion_eq t
  have hv : volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion r) = volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion q) := by
    rw [hrs, hqt, hvol]
  have hh := volume_closedBoxUnion_le_volume_midpointSum hr hq hv
  simpa only [hrs, hqt] using hh

end BoxIntegral

namespace Set
open scoped Pointwise
private theorem midpointSum_neg {E : Type*} [AddCommGroup E] [DistribSMul ℝ E] (A : Set E) :
    PParabolic.Analysis.Internal.Set.midpointSum A (-A) = (fun p : E × E => (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A) := by
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨(x, -y), ⟨hx, by simpa only [mem_neg, neg_neg] using hy⟩, by simp only [sub_neg_eq_add]⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨(x, -y), ⟨hx, by simpa only [mem_neg, neg_neg] using hy⟩, by simp only [sub_eq_add_neg]⟩
end Set

namespace BoxIntegral
open Set MeasureTheory
open scoped Classical Pointwise

/-- Reflection of a coordinate box, with its endpoints reversed. -/
@[expose] def _root_.PParabolic.Analysis.Internal.BoxIntegral.Box.negBox {ι : Type*} (I : Box ι) : Box ι where
  lower := -I.upper
  upper := -I.lower
  lower_lt_upper := fun i => neg_lt_neg (I.lower_lt_upper i)

private theorem Box.negBox_Icc {ι : Type*} (I : Box ι) : (PParabolic.Analysis.Internal.BoxIntegral.Box.negBox (I := I)).Icc = -I.Icc := by
  ext x
  simp only [Box.Icc_def, Set.mem_neg, mem_Icc]
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> intro i
    · have := hu i
      change x i ≤ -I.lower i at this
      change I.lower i ≤ -x i
      linarith
    · have := hl i
      change -I.upper i ≤ x i at this
      change -x i ≤ I.upper i
      linarith
  · rintro ⟨hl, hu⟩
    constructor <;> intro i
    · have := hu i
      change -x i ≤ I.upper i at this
      change -I.upper i ≤ x i
      linarith
    · have := hl i
      change I.lower i ≤ -x i at this
      change x i ≤ -I.lower i
      linarith

private theorem closedBoxUnion_negBox {ι : Type*} (s : Finset (Box ι)) :
    PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (s.image PParabolic.Analysis.Internal.BoxIntegral.Box.negBox) = -PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, hJ, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
    rw [I.negBox_Icc] at hx
    exact mem_iUnion₂.mpr ⟨I, hI, hx⟩
  · intro hx
    obtain ⟨I, hI, hx⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨(PParabolic.Analysis.Internal.BoxIntegral.Box.negBox (I := I)), Finset.mem_image.mpr ⟨I, hI, rfl⟩, ?_⟩
    rw [I.negBox_Icc]
    exact hx

/-- The needed half-difference lower bound for any finite closed-box union. -/
private theorem volume_closedBoxUnion_le_volume_half_sub_image
    {ι : Type*} [Fintype ι] (s : Finset (Box ι)) :
    volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) ≤ volume ((fun p : (ι → ℝ) × (ι → ℝ) =>
      (1 / 2 : ℝ) • (p.1 - p.2)) '' (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s ×ˢ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s)) := by
  have hv : volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) = volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion (s.image PParabolic.Analysis.Internal.BoxIntegral.Box.negBox)) := by
    rw [closedBoxUnion_negBox, (volume : Measure (ι → ℝ)).measure_neg]
  have hh := volume_closedBoxUnion_le_volume_midpointSum_of_volume_eq s (s.image PParabolic.Analysis.Internal.BoxIntegral.Box.negBox) hv
  rw [closedBoxUnion_negBox, midpointSum_neg] at hh
  exact hh

end BoxIntegral

namespace BoxIntegral
open Set Metric MeasureTheory Filter
open scoped Classical Topology

/-- Compact coordinate sets have finite closed-box outer covers at any positive scale. -/
private theorem exists_closedBoxUnion_outer {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (Box ι), K ⊆ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s ∧ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s ⊆ cthickening r K := by
  obtain ⟨S, _hSK, hSf, hcover, hsmall⟩ :=
    Real.exists_finite_box_cover_subset_cthickening hK hr
  let b (x : ι → ℝ) : Box ι :=
    ⟨(fun i => x i - r), (fun i => x i + r), fun i => by linarith⟩
  let s := hSf.toFinset.image b
  have heq : PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s = ⋃ x ∈ S, Icc (fun i => x i - r) (fun i => x i + r) := by
    ext z
    constructor
    · intro hz
      obtain ⟨J, hJ, hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hJ
      exact mem_iUnion₂.mpr ⟨x, hSf.mem_toFinset.mp hx, hz⟩
    · intro hz
      obtain ⟨x, hx, hz⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨b x, Finset.mem_image.mpr ⟨x, hSf.mem_toFinset.mpr hx, rfl⟩, hz⟩
  refine ⟨s, ?_, ?_⟩
  · rw [heq]
    exact hcover
  · rw [heq]
    exact hsmall

/-- Compact-set half-difference Brunn--Minkowski in coordinate Lebesgue space. -/
private theorem volume_le_volume_half_sub_image_of_isCompact_pi
    {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} (hK : IsCompact K) :
    volume K ≤ volume ((fun p : (ι → ℝ) × (ι → ℝ) =>
      (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K)) := by
  have hC := NormedSpace.isCompact_half_sub_image hK
  have hlim := tendsto_measure_cthickening_of_isCompact (μ := volume) hC
  apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (hlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨s, hKs, hsK⟩ := exists_closedBoxUnion_outer hK hr
  calc
    volume K ≤ volume (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s) := measure_mono hKs
    _ ≤ volume ((fun p : (ι → ℝ) × (ι → ℝ) => (1 / 2 : ℝ) • (p.1 - p.2)) ''
        (PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s ×ˢ PParabolic.Analysis.Internal.BoxIntegral.closedBoxUnion s)) := volume_closedBoxUnion_le_volume_half_sub_image s
    _ ≤ volume (cthickening r ((fun p : (ι → ℝ) × (ι → ℝ) =>
        (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K))) := by
      apply measure_mono
      rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      apply NormedSpace.half_sub_image_cthickening_subset hK (le_of_lt hr)
      exact ⟨(x, y), ⟨hsK hx, hsK hy⟩, rfl⟩

end BoxIntegral

namespace EuclideanSpace
open MeasureTheory Metric Set Bornology

/-- Compact half-difference Brunn--Minkowski in the Euclidean carrier. -/
private theorem volume_le_volume_half_sub_image_of_isCompact {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A) :
    volume A ≤ volume ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A)) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hm (S : Set (EuclideanSpace ℝ (Fin d))) : volume (e '' S) = volume S := by
    have heq : e '' S = e.symm ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    rw [heq]
    exact (PiLp.volume_preserving_toLp (Fin d)).measure_preimage_emb
      e.symm.toHomeomorph.measurableEmbedding S
  have heq : e '' ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (1 / 2 : ℝ) • (p.1 - p.2)) '' (A ×ˢ A)) =
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (1 / 2 : ℝ) • (p.1 - p.2)) ''
        ((e '' A) ×ˢ (e '' A)) := by
    ext z
    constructor
    · rintro ⟨w, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩
      exact ⟨(e x, e y), ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, by simp⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
      exact ⟨(1 / 2 : ℝ) • (x - y), ⟨(x, y), ⟨hx, hy⟩, rfl⟩, by simp⟩
  have h := BoxIntegral.volume_le_volume_half_sub_image_of_isCompact_pi (hA.image e.continuous)
  rw [hm, ← heq, hm] at h
  exact h

/-- Sharp Euclidean isodiametric inequality for compact sets. -/
private theorem volume_le_unitBall_mul_half_diam_pow_of_isCompact {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A) :
    volume A ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      ENNReal.ofReal (diam A / 2) ^ d := by
  exact (volume_le_volume_half_sub_image_of_isCompact hA).trans
    (volume_half_sub_image_le hA.isBounded)

/-- Sharp Euclidean isodiametric inequality for every bounded set, without
measurability or symmetry assumptions. Closure preserves diameter. -/
private theorem volume_le_unitBall_mul_half_diam_pow {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsBounded A) :
    volume A ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      ENNReal.ofReal (diam A / 2) ^ d := by
  have h := volume_le_unitBall_mul_half_diam_pow_of_isCompact hA.isCompact_closure
  rw [diam_closure] at h
  exact (measure_mono subset_closure).trans h

end EuclideanSpace

namespace EuclideanSpace
open MeasureTheory Metric Set Bornology

/-- Sharp Euclidean diameter-power coefficient, in the normalization form. -/
private theorem volume_le_unitBall_div_two_pow_mul_ediam_pow_of_isBounded
    {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsBounded A) :
    volume A ≤ (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ENNReal) ^ d) *
      ediam A ^ d := by
  have h := volume_le_unitBall_mul_half_diam_pow hA
  have heq : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ENNReal.ofReal (diam A / 2) ^ d =
      (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ENNReal) ^ d) * ediam A ^ d := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
      show ENNReal.ofReal (diam A) = ediam A from ENNReal.ofReal_toReal hA.ediam_ne_top]
    simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
    ac_rfl
  exact heq ▸ h

/-- Sharp isodiametric bound for all sets, using extended diameter. For unbounded
sets the right side is infinite; the substantive bounded case is proved above. -/
theorem _root_.PParabolic.Analysis.Internal.EuclideanSpace.volume_le_unitBall_div_two_pow_mul_ediam_pow {d : ℕ} [NeZero d]
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    volume A ≤ (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ENNReal) ^ d) *
      ediam A ^ d := by
  by_cases hA : IsBounded A
  · exact EuclideanSpace.volume_le_unitBall_div_two_pow_mul_ediam_pow_of_isBounded hA
  have hball : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (measure_ball_pos volume 0 zero_lt_one).ne'
  have hc : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ENNReal) ^ d ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hball, ENNReal.pow_ne_top (by norm_num)⟩
  rw [ediam_of_unbounded hA, ENNReal.top_pow (NeZero.ne d), ENNReal.mul_top hc]
  exact le_top

end EuclideanSpace
