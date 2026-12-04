/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.BackgroundCubePoincare
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Wiener

/-- The positive-measure zero-set step for the literal cube mean. -/
private theorem dr6_1_zero_set_mean_control {n : ℕ} {a β : ℝ} (_ha : 0 < a)
    (hβ : 0 < β) (_hβ1 : β ≤ 1) (E : Set (PParabolic.Space n))
    (_hEmeas : MeasurableSet E)
    (hEsub : E ⊆ {x : PParabolic.Space n | ∀ i, |x i| < a})
    (hsize : β * (volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal ≤
      (volume E).toReal)
    (u : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < a})
    (hzero : ∀ᵐ x ∂volume.restrict E, u x = 0) :
    (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u x|) ≤
      (1+β⁻¹) * (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
        |u x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
          ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y|) := by
  let K : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < a}
  let R : ℝ := (n : ℝ)*a+1
  have hsub : K ⊆ PParabolic.FunctionSpaces.Internal.poincareBall (0 : PParabolic.Space n) R := by
    intro x hx
    have hn := PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs x
    have hsum : (∑ i : Fin n, |x i|) ≤ (n : ℝ)*a := by
      calc
        _ ≤ ∑ _i : Fin n, a := Finset.sum_le_sum (fun i _ => (hx i).le)
        _ = (n : ℝ)*a := by simp
    change ‖PParabolic.HilbertVec.ofVec (x-0)‖ < R
    simp only [sub_zero]
    dsimp [R]
    linarith
  have hfinite : volume K ≠ ⊤ := by
    apply ne_of_lt
    exact (measure_mono hsub).trans_lt (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top 0 R)
  change (∫ x in K, |u x|) ≤ (1+β⁻¹) *
    (∫ x in K, |u x-(volume K).toReal⁻¹*∫ y in K, u y|)
  exact PParabolic.Regularity.Internal.zero_set_mean_oscillation K E hfinite hEsub β hβ hsize u hzero
    ((volume K).toReal⁻¹ * ∫ y in K, u y)

end Wiener



namespace Wiener

/-- The literal cube restriction is the finite product of interval restrictions. -/
private theorem dr6_1_cube_restrict_measure {n : ℕ} {a : ℝ} :
    volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < a} =
      Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioo (-a) a)) := by
  have hK : {x : PParabolic.Space n | ∀ i, |x i| < a} =
      Set.univ.pi (fun _ : Fin n => Set.Ioo (-a) a) := by
    ext x
    simp [abs_lt]
  rw [volume_pi, hK]
  exact Measure.restrict_pi_pi (fun _ : Fin n => volume)
    (fun _ : Fin n => Set.Ioo (-a) a)

end Wiener

namespace Wiener

/-- The literal cube has its expected Lebesgue volume. -/
theorem _root_.PParabolic.Regularity.Internal.dr6_1_cube_volume {n : ℕ} {a : ℝ} (ha : 0 < a) :
    (volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal = (2*a)^n := by
  have hK : {x : PParabolic.Space n | ∀ i, |x i| < a} =
      Set.univ.pi (fun _ : Fin n => Set.Ioo (-a) a) := by
    ext x
    simp [abs_lt]
  rw [hK, Real.volume_pi_Ioo_toReal]
  · simp [Finset.prod_const, two_mul]
  · intro i
    dsimp
    linarith

end Wiener

namespace Wiener

/-- Coordinatewise scalar factors combine into one scalar on a finite product. -/
private theorem dr6_1_pi_scaled_measure {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (c : ι → ℝ≥0∞) (μ : (i : ι) → Measure (α i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (c i • μ i)] :
    Measure.pi (fun i => c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.pi_pi, Measure.smul_apply, smul_eq_mul]
  rw [← Finset.prod_mul_distrib]

end Wiener

namespace Wiener

/-- The coordinate map which takes one endpoint in every coordinate has the
product of the corresponding one-coordinate marginals. -/
private theorem dr6_1_mixed_coordinate_pushforward {n : ℕ} {a : ℝ} (_ha : 0 < a)
    (i : Fin n) (t : ℝ) :
    let I : Set ℝ := Set.Ioo (-a) a
    let μ : Measure ℝ := volume.restrict I
    let ν : Fin n → Measure ℝ := fun j => if j = i then Measure.dirac t else μ
    let c : Fin n → ℝ≥0∞ := fun j => if j = i then (μ.prod μ) Set.univ else μ Set.univ
    (Measure.pi (fun _ : Fin n => μ.prod μ)).map
      (fun x j => if j = i then t else if j < i then (x j).2 else (x j).1) =
      (∏ j, c j) • Measure.pi ν := by
  classical
  let I : Set ℝ := Set.Ioo (-a) a
  let μ : Measure ℝ := volume.restrict I
  let μ₂ : Measure (ℝ × ℝ) := μ.prod μ
  let ν : Fin n → Measure ℝ := fun j => if j = i then Measure.dirac t else μ
  let c : Fin n → ℝ≥0∞ := fun j => if j = i then μ₂ Set.univ else μ Set.univ
  let f : (j : Fin n) → ℝ × ℝ → ℝ := fun j z =>
    if j = i then t else if j < i then z.2 else z.1
  have hfmeas (j : Fin n) : Measurable (f j) := by
    by_cases hj : j = i
    · subst j; simp [f]
    · by_cases hjlt : j < i
      · simp [f, hj, hjlt]; fun_prop
      · simp [f, hj, hjlt]; fun_prop
  have hnu (j : Fin n) : IsFiniteMeasure (ν j) := by
    dsimp [ν]
    split_ifs <;> infer_instance
  have hmass : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
  have hmass₂ : μ₂ Set.univ ≠ ∞ := measure_ne_top μ₂ Set.univ
  have hc (j : Fin n) : c j ≠ ∞ := by
    dsimp [c]
    split_ifs <;> assumption
  have hmap (j : Fin n) : μ₂.map (f j) = c j • ν j := by
    by_cases hj : j = i
    · subst j
      simp [f, c, ν, μ₂, Measure.map_const]
    · by_cases hjlt : j < i
      · simp [f, c, ν, μ₂, hj, hjlt, Measure.map_snd_prod]
      · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hjlt) (Ne.symm hj)
        simp [f, c, ν, μ₂, hj, hjlt, Measure.map_fst_prod]
  have hscale (j : Fin n) : IsFiniteMeasure (c j • ν j) :=
    @Measure.smul_finite ℝ (inferInstance) (ν j) (hnu j) (c j) (hc j)
  have hmapSigma (j : Fin n) : SigmaFinite (μ₂.map (f j)) := by
    rw [hmap j]
    exact (hscale j).toSigmaFinite
  have hpi := @Measure.pi_map_pi (Fin n) (inferInstance : Fintype (Fin n))
    (fun _ : Fin n => ℝ × ℝ)
    (fun _ : Fin n => ℝ) (fun _ => inferInstance) (fun _ : Fin n => μ₂)
    (fun _ => inferInstance) f hmapSigma (fun j => (hfmeas j).aemeasurable)
  change (Measure.pi (fun _ : Fin n => μ₂)).map
      (fun x j => f j (x j)) = (∏ j, c j) • Measure.pi ν
  rw [hpi]
  have hpiScaled := @dr6_1_pi_scaled_measure (Fin n) (inferInstance : Fintype (Fin n))
    (fun _ : Fin n => ℝ)
    (fun _ => inferInstance) c ν (fun j => (hnu j).toSigmaFinite)
    (fun j => (hscale j).toSigmaFinite)
  calc
    _ = Measure.pi (fun j => c j • ν j) := congrArg Measure.pi (funext hmap)
    _ = _ := hpiScaled

end Wiener

namespace Wiener

private def dr6_1_path {n : ℕ} (k : ℕ) (x y : PParabolic.Space n) : PParabolic.Space n :=
  fun j => if (j : ℕ) < k then y j else x j

/-- Coordinate telescoping reduces a smooth cube pair difference to the
one-coordinate fundamental theorem. -/
private theorem dr6_1_smooth_pair_telescoping {n : ℕ}
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x y : PParabolic.Space n) :
    |f x-f y| ≤ ∑ i : Fin n,
      |y i-x i| *
        (∫ t : ℝ in 0..1,
          |fderiv ℝ f
            (AffineMap.lineMap (dr6_1_path (i : ℕ) x y)
              (dr6_1_path (i : ℕ) x y + (y i-x i) • PParabolic.FunctionSpaces.Internal.basisVec i) t)
            (PParabolic.FunctionSpaces.Internal.basisVec i)|) := by
  let F : ℕ → ℝ := fun k => f (dr6_1_path k x y)
  have hx : dr6_1_path 0 x y = x := by
    funext j
    simp [dr6_1_path]
  have hy : dr6_1_path n x y = y := by
    funext j
    simp [dr6_1_path, j.isLt]
  have htel : (∑ i ∈ Finset.range n, (F i-F (i+1))) = F 0-F n := by
    have hh := Finset.sum_range_sub (fun k => -F k) n
    calc
      (∑ i ∈ Finset.range n, (F i-F (i+1))) =
          ∑ i ∈ Finset.range n, (-F (i+1)-(-F i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = -F n-(-F 0) := hh
      _ = F 0-F n := by ring
  have hsum : |f x-f y| ≤ ∑ i ∈ Finset.range n, |F i-F (i+1)| := by
    have hleft : f x = F 0 := by simp [F, hx]
    have hright : f y = F n := by simp [F, hy]
    calc
      |f x-f y| = |F 0-F n| := by rw [hleft, hright]
      _ = |∑ i ∈ Finset.range n, (F i-F (i+1))| := by rw [htel]
      _ ≤ ∑ i ∈ Finset.range n, |F i-F (i+1)| := Finset.abs_sum_le_sum_abs _ _
  have hterm (i : Fin n) :
      |F (i : ℕ)-F ((i : ℕ)+1)| ≤
        |y i-x i| *
          (∫ t : ℝ in 0..1,
            |fderiv ℝ f
              (AffineMap.lineMap (dr6_1_path (i : ℕ) x y)
                (dr6_1_path (i : ℕ) x y + (y i-x i) • PParabolic.FunctionSpaces.Internal.basisVec i) t)
              (PParabolic.FunctionSpaces.Internal.basisVec i)|) := by
    have hstep : dr6_1_path ((i : ℕ)+1) x y =
        dr6_1_path (i : ℕ) x y + (y i-x i) • PParabolic.FunctionSpaces.Internal.basisVec i := by
      funext k
      by_cases hki : k = i
      · subst k
        simp [dr6_1_path, PParabolic.FunctionSpaces.Internal.basisVec]
      · have hlt : k < i ∨ i < k := lt_or_gt_of_ne hki
        rcases hlt with hlt | hlt
        · have hlt' : (k : ℕ) < (i : ℕ) := hlt
          have hnotRev : ¬ i < k := not_lt_of_ge hlt.le
          simp [dr6_1_path, PParabolic.FunctionSpaces.Internal.basisVec, hlt', hki, hnotRev]
        · have hlt' : (i : ℕ) < (k : ℕ) := hlt
          have hnotlt : ¬ (k : ℕ) < (i : ℕ) := not_lt.mpr (le_of_lt hlt')
          have hnotSucc : ¬ (k : ℕ) < (i : ℕ)+1 := by omega
          simp [dr6_1_path, PParabolic.FunctionSpaces.Internal.basisVec, hnotlt, hnotSucc, hki]
    have hftc := PParabolic.Regularity.Internal.smooth_coordinate_fundamental f hf
      (dr6_1_path (i : ℕ) x y) i (y i-x i)
    have hfstep : F ((i : ℕ)+1)=
        f (dr6_1_path (i : ℕ) x y+(y i-x i) • PParabolic.FunctionSpaces.Internal.basisVec i) := by
      dsimp [F]
      rw [hstep]
    rw [show F (i : ℕ)=f (dr6_1_path (i : ℕ) x y) by rfl, hfstep]
    simpa only [abs_sub_comm] using hftc
  have hsum' : (∑ i ∈ Finset.range n, |F i-F (i+1)|) =
      ∑ i : Fin n, |F (i : ℕ)-F ((i : ℕ)+1)| := by
    rw [← Fin.sum_univ_eq_sum_range]
  calc
    |f x-f y| ≤ ∑ i ∈ Finset.range n, |F i-F (i+1)| := hsum
    _ = ∑ i : Fin n, |F (i : ℕ)-F ((i : ℕ)+1)| := hsum'
    _ ≤ ∑ i : Fin n, |y i-x i| *
        (∫ t : ℝ in 0..1,
          |fderiv ℝ f
            (AffineMap.lineMap (dr6_1_path (i : ℕ) x y)
              (dr6_1_path (i : ℕ) x y+(y i-x i) • PParabolic.FunctionSpaces.Internal.basisVec i) t)
            (PParabolic.FunctionSpaces.Internal.basisVec i)|) := Finset.sum_le_sum (fun i _ => hterm i)

end Wiener

namespace Wiener

/-- In the product with a dummy interval coordinate at every position, use
that coordinate only in the selected slot and take endpoints elsewhere. -/
private theorem dr6_1_coordinate_slice_pushforward {n : ℕ} {a : ℝ}
    (i : Fin n) :
    let I : Set ℝ := Set.Ioo (-a) a
    let μ : Measure ℝ := volume.restrict I
    let μ₂ : Measure (ℝ × ℝ) := μ.prod μ
    let τ : Fin n → Measure ℝ := fun j => if j = i then μ else Measure.dirac 0
    let c : Fin n → ℝ≥0∞ := fun j => if j = i then μ₂ Set.univ else μ Set.univ
    (Measure.pi (fun j => μ₂.prod (τ j))).map
      (fun z j => if j = i then (z j).2 else if j < i then (z j).1.2 else (z j).1.1) =
      (∏ j, c j) • Measure.pi (fun _ : Fin n => μ) := by
  classical
  let I : Set ℝ := Set.Ioo (-a) a
  let μ : Measure ℝ := volume.restrict I
  let μ₂ : Measure (ℝ × ℝ) := μ.prod μ
  let τ : Fin n → Measure ℝ := fun j => if j = i then μ else Measure.dirac 0
  let c : Fin n → ℝ≥0∞ := fun j => if j = i then μ₂ Set.univ else μ Set.univ
  let lam : Fin n → Measure ((ℝ × ℝ) × ℝ) := fun j => μ₂.prod (τ j)
  let : ∀ j : Fin n, SigmaFinite (τ j) := by
    intro j
    dsimp [τ]
    split_ifs <;> infer_instance
  let f : (j : Fin n) → ((ℝ × ℝ) × ℝ) → ℝ := fun j z =>
    if j = i then z.2 else if j < i then z.1.2 else z.1.1
  have hfmeas (j : Fin n) : Measurable (f j) := by
    by_cases hj : j = i
    · subst j; simp [f]; exact measurable_snd
    · by_cases hjlt : j < i
      · simp [f, hj, hjlt]; fun_prop
      · simp [f, hj, hjlt]; fun_prop
  have hnu : IsFiniteMeasure (μ : Measure ℝ) := by infer_instance
  have hτ (j : Fin n) : IsFiniteMeasure (τ j) := by
    dsimp [τ]
    split_ifs <;> infer_instance
  have hμ₂ : IsFiniteMeasure μ₂ := inferInstance
  have hmass : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
  have hmass₂ : μ₂ Set.univ ≠ ∞ := measure_ne_top μ₂ Set.univ
  have hc (j : Fin n) : c j ≠ ∞ := by
    dsimp [c]
    split_ifs <;> assumption
  let q : Measure ((ℝ × ℝ) × ℝ) := μ₂.prod (Measure.dirac (0 : ℝ))
  have hqfst : q.map Prod.fst = μ₂ := by
    simp [q, Measure.map_fst_prod]
  have hpairfst : q.map (fun z => z.1.1) = μ Set.univ • μ := by
    change q.map (Prod.fst ∘ Prod.fst) = μ Set.univ • μ
    rw [← Measure.map_map measurable_fst measurable_fst, hqfst, Measure.map_fst_prod]
  have hpairsnd : q.map (fun z => z.1.2) = μ Set.univ • μ := by
    change q.map (Prod.snd ∘ Prod.fst) = μ Set.univ • μ
    rw [← Measure.map_map measurable_snd measurable_fst, hqfst, Measure.map_snd_prod]
  have hmap (j : Fin n) : (lam j).map (f j) = c j • μ := by
    by_cases hj : j = i
    · subst j
      simp [f, c, τ, lam, μ₂, Measure.map_snd_prod]
    · by_cases hjlt : j < i
      · simp [f, c, τ, lam, hj, hjlt, q, hpairsnd]
      · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hjlt) (Ne.symm hj)
        simp [f, c, τ, lam, hj, hjlt, q, hpairfst]
  have hscale (j : Fin n) : IsFiniteMeasure (c j • μ) :=
    @Measure.smul_finite ℝ (inferInstance) μ hnu (c j) (hc j)
  have hmapSigma (j : Fin n) : SigmaFinite ((lam j).map (f j)) := by
    rw [hmap j]
    exact (hscale j).toSigmaFinite
  have hpi := @Measure.pi_map_pi (Fin n) (inferInstance : Fintype (Fin n))
    (fun _ : Fin n => (ℝ × ℝ) × ℝ) (fun _ : Fin n => ℝ)
    (fun _ => inferInstance) lam (fun _ => inferInstance) f hmapSigma
    (fun j => (hfmeas j).aemeasurable)
  have hscaled := @dr6_1_pi_scaled_measure (Fin n) (inferInstance : Fintype (Fin n))
    (fun _ : Fin n => ℝ) (fun _ => inferInstance) c (fun _ => μ)
    (fun _ => hnu.toSigmaFinite) (fun j => (hscale j).toSigmaFinite)
  change (Measure.pi lam).map (fun z j => f j (z j)) =
      (∏ j, c j) • Measure.pi (fun _ : Fin n => μ)
  rw [hpi]
  calc
    _ = Measure.pi (fun j => c j • μ) := congrArg Measure.pi (funext hmap)
    _ = _ := hscaled

end Wiener

namespace Wiener

/-- The selected coordinate contributes two unused endpoint masses; all
other coordinates contribute one. -/
private theorem dr6_1_slice_product_mass {n : ℕ} (i : Fin n)
    (μ : Measure ℝ) [SFinite μ] :
    (∏ j : Fin n, if j = i then (μ.prod μ) Set.univ else μ Set.univ) =
      (μ Set.univ)^(n+1) := by
  have hpair : (μ.prod μ) Set.univ = μ Set.univ * μ Set.univ := by
    have hu : (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ := by
      ext z
      simp
    rw [hu, Measure.prod_prod]
  rw [hpair]
  rw [← Finset.prod_erase_mul Finset.univ (fun j : Fin n =>
    if j = i then μ Set.univ * μ Set.univ else μ Set.univ) (a := i) (by simp)]
  have herase : (∏ j ∈ Finset.univ.erase i,
      if j = i then μ Set.univ * μ Set.univ else μ Set.univ) =
      (μ Set.univ)^(n-1) := by
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, μ Set.univ := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hji]
      _ = (μ Set.univ)^(n-1) := by
        simp [Finset.prod_const, Finset.card_erase_of_mem]
  rw [herase]
  simp only [if_true]
  have hn : 1 ≤ n := Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt i.isLt)
  calc
    (μ Set.univ)^(n-1) * (μ Set.univ * μ Set.univ) =
        (μ Set.univ)^(n-1) * (μ Set.univ)^2 := by rw [pow_two]
    _ = (μ Set.univ)^(n-1+2) := by rw [← pow_add]
    _ = (μ Set.univ)^(n+1) := by congr 1; omega

end Wiener

namespace Wiener

/-- A coordinate segment between points of the cube is bounded by the full
coordinate derivative integral on the cube. -/
private theorem dr6_1_smooth_segment_le_full_coordinate_integral {n : ℕ} {a : ℝ}
    (ha : 0 < a) (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : PParabolic.Space n) (i : Fin n) (h : ℝ)
    (hx : |x i| < a) (hy : |x i+h| < a) :
    (|f (x+h • PParabolic.FunctionSpaces.Internal.basisVec i)-f x| ≤
      ∫ s in Set.Ioo (-a) a,
        |fderiv ℝ f (x+(s-x i) • PParabolic.FunctionSpaces.Internal.basisVec i) (PParabolic.FunctionSpaces.Internal.basisVec i)|) ∧
    (|h| * (∫ t : ℝ in 0..1,
      |fderiv ℝ f
        (AffineMap.lineMap x (x+h • PParabolic.FunctionSpaces.Internal.basisVec i) t) (PParabolic.FunctionSpaces.Internal.basisVec i)|) ≤
      ∫ s in Set.Ioo (-a) a,
        |fderiv ℝ f (x+(s-x i) • PParabolic.FunctionSpaces.Internal.basisVec i) (PParabolic.FunctionSpaces.Internal.basisVec i)|) := by
  let g : ℝ → ℝ := fun s =>
    |fderiv ℝ f (x+(s-x i) • PParabolic.FunctionSpaces.Internal.basisVec i) (PParabolic.FunctionSpaces.Internal.basisVec i)|
  have hgcont : Continuous g := by
    dsimp [g]
    have harg : Continuous (fun s : ℝ => x+(s-x i) • PParabolic.FunctionSpaces.Internal.basisVec i) := by fun_prop
    exact (((hf.continuous_fderiv (by norm_num)).comp harg).clm_apply
      continuous_const).abs
  have hgint (b c : ℝ) : IntervalIntegrable g volume b c :=
    hgcont.intervalIntegrable b c
  have hline (t : ℝ) :
      AffineMap.lineMap x (x+h • PParabolic.FunctionSpaces.Internal.basisVec i) t = x+(h*t) • PParabolic.FunctionSpaces.Internal.basisVec i := by
    simp only [AffineMap.lineMap_apply_module]
    module
  have hpoint (t : ℝ) : x+(h*t) • PParabolic.FunctionSpaces.Internal.basisVec i =
      x+((x i+h*t)-x i) • PParabolic.FunctionSpaces.Internal.basisVec i := by
    congr 1
    ring
  have hparam : (∫ t : ℝ in 0..1,
      |fderiv ℝ f (AffineMap.lineMap x (x+h • PParabolic.FunctionSpaces.Internal.basisVec i) t) (PParabolic.FunctionSpaces.Internal.basisVec i)|) =
      ∫ t : ℝ in 0..1, g (x i+h*t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [g, hline, hpoint]
  have hfund := PParabolic.Regularity.Internal.smooth_coordinate_fundamental f hf x i h
  have hchange : h * (∫ t : ℝ in 0..1, g (x i+h*t)) =
      ∫ s : ℝ in x i..x i+h, g s := by
    simpa only [smul_eq_mul, zero_mul, mul_zero, add_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := (1:ℝ))
        g h (x i))
  have hlow : -a ≤ x i := by have := abs_lt.mp hx; linarith
  have hhigh : x i ≤ a := by have := abs_lt.mp hx; linarith
  have hlow' : -a ≤ x i+h := by have := abs_lt.mp hy; linarith
  have hhigh' : x i+h ≤ a := by have := abs_lt.mp hy; linarith
  have hfull :
      (∫ s : ℝ in -a..a, g s) = ∫ s in Set.Ioo (-a) a, g s := by
    calc
      _ = ∫ s in Set.Ioc (-a) a, g s :=
        intervalIntegral.integral_of_le (by linarith)
      _ = _ := by rw [integral_Ioc_eq_integral_Ioo]
  by_cases hh : 0 ≤ h
  · have habs : |h| = h := abs_of_nonneg hh
    rw [habs, hparam] at hfund
    rw [hchange] at hfund
    have hmono : (∫ s : ℝ in x i..x i+h, g s) ≤ ∫ s : ℝ in -a..a, g s :=
      intervalIntegral.integral_mono_interval hlow (by linarith) (by linarith [hhigh'])
        (ae_of_all _ (fun s => abs_nonneg _)) (hgint (-a) a)
    rw [hfull] at hmono
    constructor
    · simpa [g, sub_eq_add_neg, abs_sub_comm] using hfund.trans hmono
    · calc
        |h| * (∫ t : ℝ in 0..1,
            |fderiv ℝ f (AffineMap.lineMap x (x+h • PParabolic.FunctionSpaces.Internal.basisVec i) t) (PParabolic.FunctionSpaces.Internal.basisVec i)|) =
            h * (∫ t : ℝ in 0..1, g (x i+h*t)) := by rw [habs, hparam]
        _ = ∫ s : ℝ in x i..x i+h, g s := hchange
        _ ≤ ∫ s in Set.Ioo (-a) a, g s := hmono
  · have hneg : h ≤ 0 := le_of_not_ge hh
    have habs : |h| = -h := abs_of_nonpos hneg
    rw [habs, hparam] at hfund
    have hchangeRev : (-h) * (∫ t : ℝ in 0..1, g (x i+h*t)) =
        ∫ s : ℝ in x i+h..x i, g s := by
      calc
        _ = -(h * (∫ t : ℝ in 0..1, g (x i+h*t))) := by ring
        _ = -(∫ s : ℝ in x i..x i+h, g s) := congrArg Neg.neg hchange
        _ = ∫ s : ℝ in x i+h..x i, g s := by
          rw [← intervalIntegral.integral_symm]
    rw [hchangeRev] at hfund
    have hmono : (∫ s : ℝ in x i+h..x i, g s) ≤ ∫ s : ℝ in -a..a, g s :=
      intervalIntegral.integral_mono_interval hlow' (by linarith) hhigh
        (ae_of_all _ (fun s => abs_nonneg _)) (hgint (-a) a)
    rw [hfull] at hmono
    constructor
    · simpa [g, sub_eq_add_neg, abs_sub_comm] using hfund.trans hmono
    · calc
        |h| * (∫ t : ℝ in 0..1,
            |fderiv ℝ f (AffineMap.lineMap x (x+h • PParabolic.FunctionSpaces.Internal.basisVec i) t) (PParabolic.FunctionSpaces.Internal.basisVec i)|) =
            (-h) * (∫ t : ℝ in 0..1, g (x i+h*t)) := by rw [habs, hparam]
        _ = ∫ s : ℝ in x i+h..x i, g s := hchangeRev
        _ ≤ ∫ s in Set.Ioo (-a) a, g s := hmono

end Wiener

namespace Wiener

/-- Integrating one full coordinate derivative against the endpoint pair and
its selected coordinate variable produces the sharp cube factor. -/
private theorem dr6_1_global_slice_integral {n : ℕ} {a : ℝ} (i : Fin n)
    (g : PParabolic.Space n → ℝ)
    (hg : Integrable g (Measure.pi (fun _ : Fin n =>
      MeasureTheory.volume.restrict (Set.Ioo (-a) a)))) :
    (Measure.map (fun z : ((PParabolic.Space n × PParabolic.Space n) × ℝ) =>
      fun j => if j = i then z.2 else if j < i then z.1.2 j else z.1.1 j)
        (((Measure.pi (fun _ : Fin n => MeasureTheory.volume.restrict
          (Set.Ioo (-a) a))).prod
          (Measure.pi (fun _ : Fin n => MeasureTheory.volume.restrict
            (Set.Ioo (-a) a)))).prod
          (MeasureTheory.volume.restrict (Set.Ioo (-a) a))) =
        ((MeasureTheory.volume.restrict (Set.Ioo (-a) a)) Set.univ)^(n+1) •
          Measure.pi (fun _ : Fin n => MeasureTheory.volume.restrict (Set.Ioo (-a) a))) ∧
    (∫ z : ((PParabolic.Space n × PParabolic.Space n) × ℝ),
      g (fun j => if j = i then z.2 else if j < i then z.1.2 j else z.1.1 j)
        ∂(((Measure.pi (fun _ : Fin n => MeasureTheory.volume.restrict
          (Set.Ioo (-a) a))).prod
          (Measure.pi (fun _ : Fin n => MeasureTheory.volume.restrict
            (Set.Ioo (-a) a)))).prod
          (MeasureTheory.volume.restrict (Set.Ioo (-a) a))) =
      ((MeasureTheory.volume.restrict (Set.Ioo (-a) a)) Set.univ).toReal^(n+1) *
        (∫ z, g z ∂Measure.pi (fun _ : Fin n =>
          MeasureTheory.volume.restrict (Set.Ioo (-a) a))) ) := by
  classical
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo (-a) a)
  let μ₂ : Measure (ℝ × ℝ) := μ.prod μ
  let τ : Fin n → Measure ℝ := fun j => if j = i then μ else Measure.dirac 0
  let lam : Fin n → Measure ((ℝ × ℝ) × ℝ) := fun j => μ₂.prod (τ j)
  let : ∀ j : Fin n, SigmaFinite (τ j) := by
    intro j
    dsimp [τ]
    split_ifs <;> infer_instance
  let split : (Fin n → ((ℝ × ℝ) × ℝ)) →
      (Fin n → (ℝ × ℝ)) × (Fin n → ℝ) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let pairs : (Fin n → (ℝ × ℝ)) → PParabolic.Space n × PParabolic.Space n :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let output : ((PParabolic.Space n × PParabolic.Space n) × ℝ) → PParabolic.Space n := fun z j =>
    if j = i then z.2 else if j < i then z.1.2 j else z.1.1 j
  let slice : (Fin n → ((ℝ × ℝ) × ℝ)) → PParabolic.Space n := fun z j =>
    if j = i then (z j).2 else if j < i then (z j).1.2 else (z j).1.1
  have hsplit0 := measurePreserving_arrowProdEquivProdArrow
      (ℝ × ℝ) ℝ (Fin n) (fun _ : Fin n => μ₂) τ
  have hsplitEq :
      (MeasurableEquiv.arrowProdEquivProdArrow (ℝ × ℝ) ℝ (Fin n) :
        (Fin n → ((ℝ × ℝ) × ℝ)) →
          (Fin n → (ℝ × ℝ)) × (Fin n → ℝ)) = split := by
    funext z
    apply Prod.ext <;> funext j <;> rfl
  have hsplit : MeasurePreserving split (Measure.pi lam)
      ((Measure.pi (fun _ : Fin n => μ₂)).prod (Measure.pi τ)) :=
    hsplit0.congr (by fun_prop)
      (Filter.Eventually.of_forall fun z => congrFun hsplitEq z)
  have hpairs0 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ : Fin n => μ) (fun _ : Fin n => μ)
  have hpairsEq :
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n) :
        (Fin n → (ℝ × ℝ)) → (Fin n → ℝ) × (Fin n → ℝ)) = pairs := by
    funext z
    apply Prod.ext <;> funext j <;> rfl
  have hpairs : MeasurePreserving pairs (Measure.pi (fun _ : Fin n => μ₂))
      ((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin n => μ))) :=
    hpairs0.congr (by fun_prop)
      (Filter.Eventually.of_forall fun z => congrFun hpairsEq z)
  have heval : MeasurePreserving (fun z : Fin n → ℝ => z i) (Measure.pi τ) μ := by
    refine ⟨measurable_pi_apply i, ?_⟩
    rw [Measure.pi_map_eval]
    have hprod : ∏ j ∈ Finset.univ.erase i, τ j Set.univ = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [τ, hji]
    rw [hprod]
    simp [τ]
  let combine : ((Fin n → (ℝ × ℝ)) × (Fin n → ℝ)) →
      (PParabolic.Space n × PParabolic.Space n) × ℝ := fun z => (pairs z.1, z.2 i)
  have hcombine : MeasurePreserving combine
      ((Measure.pi (fun _ : Fin n => μ₂)).prod (Measure.pi τ))
      (((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin n => μ))).prod μ) := by
    refine ⟨by fun_prop, ?_⟩
    calc
      Measure.map combine _ =
          (Measure.map pairs (Measure.pi (fun _ : Fin n => μ₂))).prod
            (Measure.map (fun z : Fin n → ℝ => z i) (Measure.pi τ)) :=
        (Measure.map_prod_map _ _ hpairs.measurable (measurable_pi_apply i)).symm
      _ = _ := by rw [hpairs.map_eq, heval.map_eq]
  have hglobal := hcombine.comp hsplit
  have houts : (output ∘ combine ∘ split) = slice := by
    funext z j
    by_cases hji : j = i
    · subst j
      simp [output, combine, split, pairs, slice]
    · by_cases hjlt : j < i <;> simp [output, combine, split, pairs, slice, hji, hjlt]
  have houtput : Measurable output := by
    apply measurable_pi_lambda
    intro j
    by_cases hji : j = i
    · simp [output, hji]
      fun_prop
    · by_cases hjlt : j < i <;> simp [output, hji, hjlt] <;> fun_prop
  have hpush : Measure.map output
      ((((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin n => μ))).prod μ)) =
      ((μ Set.univ)^(n+1)) • Measure.pi (fun _ : Fin n => μ) := by
    rw [← hglobal.map_eq, Measure.map_map houtput hglobal.measurable]
    have hcoord := dr6_1_coordinate_slice_pushforward (a := a) i
    have hcoord' : Measure.map slice (Measure.pi lam) =
        (∏ j : Fin n, if j = i then (μ.prod μ) Set.univ else μ Set.univ) •
          Measure.pi (fun _ : Fin n => μ) := by
      simpa [slice, lam, μ, μ₂, τ] using hcoord
    rw [houts]
    rw [dr6_1_slice_product_mass i μ] at hcoord'
    simpa [μ] using hcoord'
  constructor
  · exact hpush
  · have hmass : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
    have hscale : (μ Set.univ)^(n+1) ≠ ∞ := ENNReal.pow_ne_top hmass
    have hgm : AEStronglyMeasurable g (Measure.map output
        ((((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin n => μ))).prod μ))) := by
      rw [hpush]
      exact (hg.smul_measure hscale).aestronglyMeasurable
    have hint := integral_map (houtput.aemeasurable) hgm
    calc
      _ = ∫ z, g z ∂Measure.map output
            ((((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin n => μ))).prod μ)) :=
          hint.symm
      _ = _ := by
        rw [hpush, integral_smul_measure]
        simp only [smul_eq_mul, μ, ENNReal.toReal_pow]

end Wiener

namespace Wiener

private def dr6_1_pair_slice {n : ℕ} (i : Fin n)
    (x y : PParabolic.Space n) (t : ℝ) : PParabolic.Space n :=
  fun j => if j = i then t else if j < i then y j else x j

/-- The smooth endpoint-pair difference is bounded by the sum of the full
one-coordinate derivative integrals along the coordinate telescoping paths. -/
private theorem dr6_1_smooth_pair_full_coordinate_integrals {n : ℕ} {a : ℝ}
    (ha : 0 < a) (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x y : PParabolic.Space n) (hx : ∀ j, |x j| < a) (hy : ∀ j, |y j| < a) :
    |f x-f y| ≤ ∑ i : Fin n,
      ∫ t in Set.Ioo (-a) a,
        |fderiv ℝ f (dr6_1_pair_slice i x y t) (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
  have htel := dr6_1_smooth_pair_telescoping f hf x y
  have hterm (i : Fin n) :
      |y i-x i| * (∫ t : ℝ in 0..1,
        |fderiv ℝ f
          (AffineMap.lineMap (dr6_1_path (i : ℕ) x y)
            (dr6_1_path (i : ℕ) x y+(y i-x i) • PParabolic.FunctionSpaces.Internal.basisVec i) t)
          (PParabolic.FunctionSpaces.Internal.basisVec i)|) ≤
        ∫ t in Set.Ioo (-a) a,
          |fderiv ℝ f (dr6_1_pair_slice i x y t) (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
    let b := dr6_1_path (i : ℕ) x y
    have hbi : b i = x i := by simp [b, dr6_1_path]
    have hslice (t : ℝ) :
        b+(t-b i) • PParabolic.FunctionSpaces.Internal.basisVec i = dr6_1_pair_slice i x y t := by
      funext j
      by_cases hji : j=i
      · subst j
        simp [dr6_1_pair_slice, b, hbi, PParabolic.FunctionSpaces.Internal.basisVec]
      · have hlt : j < i ∨ i < j := lt_or_gt_of_ne hji
        rcases hlt with hlt | hgt
        · have hnotRev : ¬ i < j := not_lt_of_ge hlt.le
          simp [dr6_1_pair_slice, b, dr6_1_path, PParabolic.FunctionSpaces.Internal.basisVec, hji, hlt]
        · have hnotlt : ¬ j < i := not_lt.mpr hgt.le
          simp [dr6_1_pair_slice, b, dr6_1_path, PParabolic.FunctionSpaces.Internal.basisVec, hji, hnotlt]
    have hseg := dr6_1_smooth_segment_le_full_coordinate_integral
      ha f hf b i (y i-x i) (by simpa [hbi] using hx i) (by
        rw [show b i+(y i-x i)=y i by rw [hbi]; ring]
        exact hy i)
    have hfull : (∫ t in Set.Ioo (-a) a,
        |fderiv ℝ f (b+(t-b i) • PParabolic.FunctionSpaces.Internal.basisVec i) (PParabolic.FunctionSpaces.Internal.basisVec i)|) =
        ∫ t in Set.Ioo (-a) a,
          |fderiv ℝ f (dr6_1_pair_slice i x y t) (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change |fderiv ℝ f (b+(t-b i) • PParabolic.FunctionSpaces.Internal.basisVec i) (PParabolic.FunctionSpaces.Internal.basisVec i)| =
        |fderiv ℝ f (dr6_1_pair_slice i x y t) (PParabolic.FunctionSpaces.Internal.basisVec i)|
      rw [hslice t]
    calc
      _ = |y i-x i| * (∫ t : ℝ in 0..1,
          |fderiv ℝ f
            (AffineMap.lineMap b (b+(y i-x i) • PParabolic.FunctionSpaces.Internal.basisVec i) t)
            (PParabolic.FunctionSpaces.Internal.basisVec i)|) := by rfl
      _ ≤ ∫ t in Set.Ioo (-a) a,
          |fderiv ℝ f (b+(t-b i) • PParabolic.FunctionSpaces.Internal.basisVec i) (PParabolic.FunctionSpaces.Internal.basisVec i)| := hseg.2
      _ = _ := hfull
  calc
    |f x-f y| ≤ ∑ i : Fin n,
        |y i-x i| * (∫ t : ℝ in 0..1,
          |fderiv ℝ f
            (AffineMap.lineMap (dr6_1_path (i : ℕ) x y)
              (dr6_1_path (i : ℕ) x y+(y i-x i) • PParabolic.FunctionSpaces.Internal.basisVec i) t)
            (PParabolic.FunctionSpaces.Internal.basisVec i)|) := htel
    _ ≤ ∑ i : Fin n,
        ∫ t in Set.Ioo (-a) a,
          |fderiv ℝ f (dr6_1_pair_slice i x y t) (PParabolic.FunctionSpaces.Internal.basisVec i)| :=
      Finset.sum_le_sum (fun i _ => hterm i)

end Wiener
namespace Wiener

private theorem dr6_1_smooth_pair_double_integral_bound {n : ℕ} {a : ℝ}
    (ha : 0 < a) (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
      ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, |f x-f y|) ≤
      (2*a)^(n+1) * ∑ i : Fin n,
        ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
          |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
  classical
  let K : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < a}
  let μ : Measure ℝ := volume.restrict (Set.Ioo (-a) a)
  let ν : Measure (PParabolic.Space n) := Measure.pi (fun _ : Fin n => μ)
  have hKopen : IsOpen K := by
    have heq : K = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < a} := by
      ext x
      simp [K]
    rw [heq]
    exact isOpen_iInter_of_finite (fun i =>
      isOpen_lt (continuous_apply i).abs continuous_const)
  have hKmeas : MeasurableSet K := hKopen.measurableSet
  let R : ℝ := (n : ℝ)*a+1
  have hsub : K ⊆ PParabolic.FunctionSpaces.Internal.poincareBall (0 : PParabolic.Space n) R := by
    intro x hx
    have hn := PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs x
    have hsum : (∑ i : Fin n, |x i|) ≤ (n : ℝ)*a := by
      calc
        _ ≤ ∑ _i : Fin n, a := Finset.sum_le_sum (fun i _ => (hx i).le)
        _ = (n : ℝ)*a := by simp
    change ‖PParabolic.HilbertVec.ofVec (x-0)‖ < R
    simp only [sub_zero]
    dsimp [R]
    linarith
  have hpair : Integrable (fun z : PParabolic.Space n × PParabolic.Space n => |f z.1-f z.2|)
      (ν.prod ν) := by
    have hc : Continuous (fun z : PParabolic.Space n × PParabolic.Space n => |f z.1-f z.2|) := by
      fun_prop
    have hball := PParabolic.FunctionSpaces.Internal.integrableOn_continuous_pair_poincareBall (0 : PParabolic.Space n) R hc
    have hsmall : IntegrableOn (fun z : PParabolic.Space n × PParabolic.Space n => |f z.1-f z.2|)
        (K ×ˢ K) (volume.prod volume) :=
      hball.mono_set (Set.prod_mono hsub hsub)
    have hres : Integrable (fun z : PParabolic.Space n × PParabolic.Space n => |f z.1-f z.2|)
        ((volume.restrict K).prod (volume.restrict K)) := by
      simpa only [IntegrableOn, ← Measure.prod_restrict] using! hsmall
    simpa only [show ν = volume.restrict K from
      (dr6_1_cube_restrict_measure (n := n) (a := a)).symm] using hres
  have hg (i : Fin n) :
      Integrable (fun x : PParabolic.Space n => |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)|) ν := by
    have hgcont : Continuous (fun x : PParabolic.Space n =>
        |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)|) := by
      exact ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).abs
    have hball := PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall (0 : PParabolic.Space n) R hgcont
    have hsmall := hball.mono_set hsub
    have hres : Integrable (fun x : PParabolic.Space n =>
        |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)|) (volume.restrict K) := hsmall
    simpa only [show ν = volume.restrict K from
      (dr6_1_cube_restrict_measure (n := n) (a := a)).symm] using hres
  let out (i : Fin n) : ((PParabolic.Space n × PParabolic.Space n) × ℝ) → PParabolic.Space n := fun z =>
    fun j => if j = i then z.2 else if j < i then z.1.2 j else z.1.1 j
  have hout (i : Fin n) : Measurable (out i) := by
    apply measurable_pi_lambda
    intro j
    by_cases hji : j = i
    · simp [out, hji]
      fun_prop
    · by_cases hjlt : j < i <;> simp [out, hji, hjlt] <;> fun_prop
  have hmass : (μ Set.univ).toReal = 2*a := by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    rw [Real.volume_Ioo]
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ a - -a)]
    ring
  let M := (ν.prod ν).prod μ
  have hGi (i : Fin n) :
      Integrable (fun z : ((PParabolic.Space n × PParabolic.Space n) × ℝ) =>
        |fderiv ℝ f (out i z) (PParabolic.FunctionSpaces.Internal.basisVec i)|) M := by
    let gi : PParabolic.Space n → ℝ := fun x => |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)|
    have hglob := dr6_1_global_slice_integral (a := a) i gi (hg i)
    have hscale : (μ Set.univ)^(n+1) ≠ ∞ :=
      ENNReal.pow_ne_top (measure_ne_top μ Set.univ)
    have hgm : Integrable gi (Measure.map (out i) M) := by
      rw [hglob.1]
      simpa only [gi] using (hg i).smul_measure hscale
    have hgiMap : AEStronglyMeasurable gi (Measure.map (out i) M) := by
      rw [hglob.1]
      exact ((hg i).smul_measure hscale).aestronglyMeasurable
    have hcomp :=
      (integrable_map_measure hgiMap (hout i).aemeasurable).mp hgm
    change Integrable (gi ∘ out i) M
    exact hcomp
  let H (i : Fin n) (z : PParabolic.Space n × PParabolic.Space n) : ℝ :=
    ∫ t : ℝ, |fderiv ℝ f (dr6_1_pair_slice i z.1 z.2 t) (PParabolic.FunctionSpaces.Internal.basisVec i)| ∂μ
  have hHi (i : Fin n) : Integrable (H i) (ν.prod ν) := by
    have h := (hGi i).integral_prod_left
    change Integrable (fun p : PParabolic.Space n × PParabolic.Space n =>
      ∫ t : ℝ, |fderiv ℝ f (fun j =>
        if j = i then t else if j < i then p.2 j else p.1 j) (PParabolic.FunctionSpaces.Internal.basisVec i)| ∂μ)
      (ν.prod ν)
    exact h
  let Hsum : PParabolic.Space n × PParabolic.Space n → ℝ := fun z => ∑ i : Fin n, H i z
  have hHsum : Integrable Hsum (ν.prod ν) :=
    integrable_finsetSum Finset.univ (fun i _ => hHi i)
  have hpoint (x y : PParabolic.Space n) (hx : x ∈ K) (hy : y ∈ K) :
      |f x-f y| ≤ Hsum (x,y) := by
    have hh := dr6_1_smooth_pair_full_coordinate_integrals ha f hf x y hx hy
    change |f x-f y| ≤ ∑ i : Fin n,
      ∫ t : ℝ, |fderiv ℝ f (dr6_1_pair_slice i x y t) (PParabolic.FunctionSpaces.Internal.basisVec i)| ∂μ
    exact hh
  have hKpair : ∀ᵐ z ∂(ν.prod ν), z.1 ∈ K ∧ z.2 ∈ K := by
    rw [show ν = volume.restrict K from
      (dr6_1_cube_restrict_measure (n := n) (a := a)).symm, Measure.prod_restrict]
    exact ae_restrict_mem (hKmeas.prod hKmeas)
  have hmono := integral_mono_ae hpair hHsum
    (hKpair.mono fun z hz => hpoint z.1 z.2 hz.1 hz.2)
  have hpairInt :
      (∫ z : PParabolic.Space n × PParabolic.Space n, |f z.1-f z.2| ∂(ν.prod ν)) =
        ∫ x : PParabolic.Space n, ∫ y : PParabolic.Space n, |f x-f y| ∂ν ∂ν :=
    integral_prod _ hpair
  have hsumInt :
      (∫ z : PParabolic.Space n × PParabolic.Space n, Hsum z ∂(ν.prod ν)) =
        ∑ i : Fin n, ∫ z : PParabolic.Space n × PParabolic.Space n, H i z ∂(ν.prod ν) := by
    rw [integral_finsetSum Finset.univ (fun i _ => hHi i)]
  have hsliceInt (i : Fin n) :
      (∫ z : PParabolic.Space n × PParabolic.Space n, H i z ∂(ν.prod ν)) =
        (μ Set.univ).toReal^(n+1) *
          ∫ x : PParabolic.Space n, |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| ∂ν := by
    have hglob := dr6_1_global_slice_integral (a := a) i
      (fun x : PParabolic.Space n => |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)|) (hg i)
    calc
      _ = ∫ p : PParabolic.Space n × PParabolic.Space n,
            (∫ t : ℝ, |fderiv ℝ f (out i (p,t)) (PParabolic.FunctionSpaces.Internal.basisVec i)| ∂μ) ∂(ν.prod ν) := rfl
      _ = ∫ z : ((PParabolic.Space n × PParabolic.Space n) × ℝ),
            |fderiv ℝ f (out i z) (PParabolic.FunctionSpaces.Internal.basisVec i)| ∂M := (integral_prod _ (hGi i)).symm
      _ = _ := hglob.2
  have hmass' : (μ Set.univ).toReal^(n+1) = (2*a)^(n+1) := by rw [hmass]
  have hnu (i : Fin n) :
      (∫ x : PParabolic.Space n, |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| ∂ν) =
        ∫ x in K, |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
    rw [show ν = volume.restrict K from
      (dr6_1_cube_restrict_measure (n := n) (a := a)).symm]
  have hfinal :
      (∫ x : PParabolic.Space n, ∫ y : PParabolic.Space n, |f x-f y| ∂ν ∂ν) ≤
        (2*a)^(n+1) * ∑ i : Fin n,
          ∫ x in K, |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
    rw [← hpairInt]
    calc
      _ ≤ ∫ z : PParabolic.Space n × PParabolic.Space n, Hsum z ∂(ν.prod ν) := hmono
      _ = ∑ i : Fin n, ∫ z : PParabolic.Space n × PParabolic.Space n, H i z ∂(ν.prod ν) := hsumInt
      _ = ∑ i : Fin n, (2*a)^(n+1) *
            (∫ x : PParabolic.Space n, |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| ∂ν) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hsliceInt i, hmass']
      _ = (2*a)^(n+1) * ∑ i : Fin n,
            ∫ x in K, |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hnu i]
  have hdouble := hfinal
  rw [show ν = volume.restrict K from
    (dr6_1_cube_restrict_measure (n := n) (a := a)).symm] at hdouble
  simpa only [K] using hdouble

end Wiener

namespace Wiener

/-- Jensen and the sharp coordinate Poincaré bound for a smooth function on
the literal cube. -/
private theorem dr6_1_smooth_cube_mean_control {n : ℕ} {a : ℝ} (ha : 0 < a)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
        |f x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
          ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, f y|) ≤
      (volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
        ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
          ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, |f x-f y| ∧
    (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
        |f x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
          ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, f y|) ≤
      2*a * ∑ i : Fin n,
        ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
          |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
  classical
  let K : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < a}
  let R : ℝ := (n : ℝ)*a+1
  have hsub : K ⊆ PParabolic.FunctionSpaces.Internal.poincareBall (0 : PParabolic.Space n) R := by
    intro x hx
    have hn := PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs x
    have hsum : (∑ i : Fin n, |x i|) ≤ (n : ℝ)*a := by
      calc
        _ ≤ ∑ _i : Fin n, a := Finset.sum_le_sum (fun i _ => (hx i).le)
        _ = (n : ℝ)*a := by simp
    change ‖PParabolic.HilbertVec.ofVec (x-0)‖ < R
    simp only [sub_zero]
    dsimp [R]
    linarith
  have hfi : Integrable f (volume.restrict K) := by
    have h := PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall (0 : PParabolic.Space n) R hf.continuous
    exact h.mono_set hsub
  have hgrad (i : Fin n) : Integrable (fun x : PParabolic.Space n =>
      fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) (volume.restrict K) := by
    have hc : Continuous (fun x : PParabolic.Space n => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have h := PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall (0 : PParabolic.Space n) R hc
    exact h.mono_set hsub
  let u : PParabolic.FunctionSpaces.Internal.W11Function K := {
    toFun := f
    grad := fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)
    memLp := memLp_one_iff_integrable.mpr hfi
    gradMemLp := fun i => memLp_one_iff_integrable.mpr (hgrad i)
    hasWeakGradient := PParabolic.FunctionSpaces.Internal.BoundaryTrace.hasWeakGradientOn_globalSmooth hf
  }
  have hfinite : volume K ≠ ⊤ := by
    apply ne_of_lt
    apply (measure_mono hsub).trans_lt
    exact PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top 0 R
  have hpos : volume K ≠ 0 := by
    intro hz
    have hv := PParabolic.Regularity.Internal.dr6_1_cube_volume (n := n) ha
    rw [hz] at hv
    have hp : 0 < (2*a)^n := pow_pos (by positivity) n
    simp only [ENNReal.toReal_zero] at hv
    linarith
  have hKmeas : MeasurableSet K := by
    have hopen : IsOpen K := by
      have heq : K = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < a} := by
        ext x
        simp [K]
      rw [heq]
      exact isOpen_iInter_of_finite (fun i =>
        isOpen_lt (continuous_apply i).abs continuous_const)
    exact hopen.measurableSet
  have hJ := PParabolic.Regularity.Internal.mean_oscillation_le_double_integral K hKmeas hfinite hpos u
  have hdouble := dr6_1_smooth_pair_double_integral_bound ha f hf
  have hbase : 0 < 2*a := by positivity
  have hcoeff : (volume K).toReal⁻¹ * (2*a)^(n+1) = 2*a := by
    rw [PParabolic.Regularity.Internal.dr6_1_cube_volume (n := n) ha]
    calc
      ((2*a)^n)⁻¹ * (2*a)^(n+1) =
          ((2*a)^n)⁻¹ * ((2*a)^n*(2*a)) := by rw [pow_succ]
      _ = 2*a := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hbase n).ne', one_mul]
  have hJ' :
      (∫ x in K, |f x-(volume K).toReal⁻¹ * ∫ y in K, f y|) ≤
        (volume K).toReal⁻¹ * ∫ x in K, ∫ y in K, |f x-f y| := by
    simpa [u] using hJ
  constructor
  · simpa only [K] using hJ'
  · calc
      _ ≤ (volume K).toReal⁻¹ *
          ∫ x in K, ∫ y in K, |f x-f y| := hJ'
      _ ≤ (volume K).toReal⁻¹ * ((2*a)^(n+1) *
          ∑ i : Fin n, ∫ x in K, |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)|) :=
        mul_le_mul_of_nonneg_left hdouble
          (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = 2*a * ∑ i : Fin n,
          ∫ x in K, |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
        calc
          _ = ((volume K).toReal⁻¹ * (2*a)^(n+1)) *
              (∑ i : Fin n, ∫ x in K,
                |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)|) := by ring
          _ = 2*a * _ := by rw [hcoeff]

end Wiener
namespace Wiener

/-- The sharp coordinate mean estimate passes from smooth functions to the
actual W¹,¹ representative by cube density. -/
private theorem dr6_1_cube_mean_poincare_w11 {n : ℕ} {a : ℝ} (ha : 0 < a)
    (u : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < a}) :
    (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
      |u x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
        ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y|) ≤
      2*a * ∑ i : Fin n,
        ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u.grad x i| := by
  classical
  let K : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < a}
  let μ : Measure (PParabolic.Space n) := volume.restrict K
  let V : ℝ := (volume K).toReal
  let cu : ℝ := V⁻¹ * ∫ x in K, u x
  let R : ℝ := (n : ℝ)*a+1
  have hsub : K ⊆ PParabolic.FunctionSpaces.Internal.poincareBall (0 : PParabolic.Space n) R := by
    intro x hx
    have hn := PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs x
    have hsum : (∑ i : Fin n, |x i|) ≤ (n : ℝ)*a := by
      calc
        _ ≤ ∑ _i : Fin n, a := Finset.sum_le_sum (fun i _ => (hx i).le)
        _ = (n : ℝ)*a := by simp
    change ‖PParabolic.HilbertVec.ofVec (x-0)‖ < R
    simp only [sub_zero]
    dsimp [R]
    linarith
  have hfinite : volume K ≠ ⊤ := by
    apply ne_of_lt
    apply (measure_mono hsub).trans_lt
    exact PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top 0 R
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite
  have hV : 0 < V := by
    dsimp [V]
    rw [PParabolic.Regularity.Internal.dr6_1_cube_volume (n := n) ha]
    exact pow_pos (by positivity) n
  have hu : Integrable u.toFun μ := memLp_one_iff_integrable.mp u.memLp
  have hUg (i : Fin n) : Integrable (fun x : PParabolic.Space n => u.grad x i) μ :=
    memLp_one_iff_integrable.mp (u.gradMemLp i)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε : ℝ := δ/(2+2*a)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨g,hg,happrox⟩ := PParabolic.Regularity.Internal.cube_w11_smooth_density ha u hε
  let e : ℝ := ∫ x in K, |g x-u x|
  let S : ℝ := ∑ i : Fin n,
    ∫ x in K, |fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i|
  have hfi : Integrable g μ := by
    have h := PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall (0 : PParabolic.Space n) R hg.continuous
    exact h.mono_set hsub
  have hgd (i : Fin n) : Integrable (fun x : PParabolic.Space n =>
      fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)) μ := by
    have hc : Continuous (fun x : PParabolic.Space n => fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (PParabolic.FunctionSpaces.Internal.integrableOn_continuous_poincareBall (0 : PParabolic.Space n) R hc).mono_set hsub
  have hdiff : Integrable (fun x : PParabolic.Space n => g x-u x) μ := hfi.sub hu
  have heq : (∫ x in K, ‖g x-u x‖) +
      (∑ i : Fin n, ∫ x in K,
        ‖fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) < ε := happrox
  have herror : e+S < ε := by
    simpa only [e, S, Real.norm_eq_abs] using heq
  have he0 : 0 ≤ e := by dsimp [e]; exact integral_nonneg (fun _ => abs_nonneg _)
  have hS0 : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun i _ => integral_nonneg (fun _ => abs_nonneg _))
  have hcu : |(V⁻¹ * ∫ x in K, g x)-cu| ≤ V⁻¹*e := by
    have hrepr : (V⁻¹ * ∫ x in K, g x)-cu =
        V⁻¹ * ∫ x in K, (g x-u x) := by
      dsimp [cu]
      change V⁻¹ * (∫ x, g x ∂μ) - V⁻¹ * (∫ x, u x ∂μ) =
        V⁻¹ * (∫ x, (g x-u x) ∂μ)
      rw [integral_sub hfi hu]
      ring
    rw [hrepr, abs_mul, abs_of_nonneg (inv_nonneg.mpr hV.le)]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
      (inv_nonneg.mpr hV.le)
  let cg : ℝ := V⁻¹ * ∫ x in K, g x
  have hconstInt : (∫ x in K, |cg-cu|) = V*|cg-cu| := by
    rw [integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, V]
  have hconstLe : (∫ x in K, |cg-cu|) ≤ e := by
    calc
      _ = V*|cg-cu| := hconstInt
      _ ≤ V*(V⁻¹*e) := mul_le_mul_of_nonneg_left hcu hV.le
      _ = e := by rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have hcgInt : Integrable (fun _ : PParabolic.Space n => cg) μ := integrable_const cg
  have hcuInt : Integrable (fun _ : PParabolic.Space n => cu) μ := integrable_const cu
  have htri₁ := PParabolic.FunctionSpaces.Internal.integral_norm_sub_triangle hu hfi hcuInt
  have htri₂ := PParabolic.FunctionSpaces.Internal.integral_norm_sub_triangle hfi hcgInt hcuInt
  have heUG : (∫ x in K, |u x-g x|) = e := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [abs_sub_comm]
  have hstab : (∫ x in K, |u x-cu|) ≤
      (∫ x in K, |g x-cg|)+2*e := by
    have ht₁ : (∫ x in K, |u x-cu|) ≤
        (∫ x in K, |u x-g x|)+(∫ x in K, |g x-cu|) := by
      simpa only [Real.norm_eq_abs] using htri₁
    have ht₂ : (∫ x in K, |g x-cu|) ≤
        (∫ x in K, |g x-cg|)+(∫ x in K, |cg-cu|) := by
      simpa only [Real.norm_eq_abs, abs_sub_comm] using htri₂
    rw [heUG] at ht₁
    linarith [ht₁, ht₂, hconstLe]
  have hderiv (i : Fin n) :
      (∫ x in K, |fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)|) ≤
        (∫ x in K, |u.grad x i|) +
          (∫ x in K, |fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i|) := by
    let d : PParabolic.Space n → ℝ := fun x => fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)
    have hzero : Integrable (fun _ : PParabolic.Space n => (0:ℝ)) μ := integrable_const 0
    have htri := PParabolic.FunctionSpaces.Internal.integral_norm_sub_triangle (hgd i) (hUg i) hzero
    have htri' : (∫ x in K, |d x|) ≤
        (∫ x in K, |u.grad x i-d x|)+(∫ x in K, |u.grad x i|) := by
      simpa only [d, Real.norm_eq_abs, sub_zero, abs_sub_comm] using htri
    have hswap : (∫ x in K, |u.grad x i-d x|) =
        (∫ x in K, |d x-u.grad x i|) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact abs_sub_comm _ _
    calc
      _ ≤ (∫ x in K, |u.grad x i-d x|)+(∫ x in K, |u.grad x i|) := htri'
      _ = (∫ x in K, |u.grad x i|)+(∫ x in K, |d x-u.grad x i|) := by
        rw [hswap]
        ring
  have hgradSum :
      (∑ i : Fin n, ∫ x in K, |fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)|) ≤
        (∑ i : Fin n, ∫ x in K, |u.grad x i|)+S := by
    calc
      _ ≤ ∑ i : Fin n, ((∫ x in K, |u.grad x i|)+
            ∫ x in K, |fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i|) :=
        Finset.sum_le_sum (fun i _ => hderiv i)
      _ = _ := by simp [S, Finset.sum_add_distrib]
  have hsmooth := (dr6_1_smooth_cube_mean_control ha g hg).2
  have happroxBound : (∫ x in K, |u x-cu|) ≤
      2*a * (∑ i : Fin n, ∫ x in K, |u.grad x i|) + δ := by
    have hsmall : 2*e+2*a*S ≤ (2+2*a)*(e+S) := by
      nlinarith [he0, hS0, le_of_lt ha]
    have herror' : (2+2*a)*(e+S) < δ := by
      dsimp [ε] at herror
      have hc : 0 < 2+2*a := by positivity
      calc
        _ < (2+2*a)*ε := mul_lt_mul_of_pos_left herror hc
        _ = δ := by dsimp [ε]; field_simp
    have hsmooth' : (∫ x in K, |g x-cg|) ≤
        2*a * ∑ i : Fin n, ∫ x in K, |fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)| := by
      simpa [K, cg, V, Real.norm_eq_abs] using hsmooth
    have hha : 0 ≤ 2*a := by positivity
    calc
      _ ≤ (∫ x in K, |g x-cg|)+2*e := hstab
      _ ≤ 2*a * (∑ i : Fin n, ∫ x in K, |u.grad x i|)+
            2*a*S+2*e := by nlinarith [hsmooth', mul_le_mul_of_nonneg_left hgradSum hha]
      _ = 2*a * (∑ i : Fin n, ∫ x in K, |u.grad x i|) +
            (2*e+2*a*S) := by ring
      _ ≤ 2*a * (∑ i : Fin n, ∫ x in K, |u.grad x i|)+
            (2+2*a)*(e+S) := add_le_add_right hsmall _
      _ ≤ 2*a * (∑ i : Fin n, ∫ x in K, |u.grad x i|)+δ := by linarith
  simpa [K, V, cu] using happroxBound

end Wiener

namespace Wiener

/-- Assuming `hsize` and that `u` vanishes almost everywhere on `E` (`hzero`),
the mean bounds and cube inequality hold for the original `W¹,¹` data. -/
private theorem dr6_1_zero_set_mean_and_poincare {n : ℕ} (_hn : 1 ≤ n) {a β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (u : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < a})
    (E : Set (PParabolic.Space n)) (hEmeas : MeasurableSet E)
    (hEsub : E ⊆ {x : PParabolic.Space n | ∀ i, |x i| < a})
    (hsize : β * (volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal ≤
      (volume E).toReal)
    (hzero : ∀ᵐ x ∂volume.restrict E, u x = 0) :
    (volume E).toReal *
        |(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
          ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, u x| ≤
      ∫ x in E, |u x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
        ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y| ∧
    (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u x|) ≤
      (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
        |u x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
          ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y|) +
        (volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal *
          |(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
            ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y| ∧
     (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u x|) ≤
       (1+β⁻¹) *
         (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
           |u x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
             ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y|) ∧
     (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u x|) ≤
       2*a*(1+β⁻¹) * ∑ i : Fin n,
         ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u.grad x i| := by
  classical
  let K : Set (PParabolic.Space n) := {x : PParabolic.Space n | ∀ i, |x i| < a}
  let μK : Measure (PParabolic.Space n) := volume.restrict K
  let μE : Measure (PParabolic.Space n) := volume.restrict E
  let V : ℝ := (volume K).toReal
  let m : ℝ := V⁻¹ * ∫ x in K, u x
  let R : ℝ := (n : ℝ)*a+1
  have hKsub : K ⊆ PParabolic.FunctionSpaces.Internal.poincareBall (0 : PParabolic.Space n) R := by
    intro x hx
    have hn := PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs x
    have hsum : (∑ i : Fin n, |x i|) ≤ (n : ℝ)*a := by
      calc
        _ ≤ ∑ _i : Fin n, a := Finset.sum_le_sum (fun i _ => (hx i).le)
        _ = (n : ℝ)*a := by simp
    change ‖PParabolic.HilbertVec.ofVec (x-0)‖ < R
    simp only [sub_zero]
    dsimp [R]
    linarith
  have hKfinite : volume K ≠ ⊤ := by
    apply ne_of_lt
    apply (measure_mono hKsub).trans_lt
    exact PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top 0 R
  let : IsFiniteMeasure μK := isFiniteMeasure_restrict.mpr hKfinite
  have huK : Integrable u.toFun μK := memLp_one_iff_integrable.mp u.memLp
  have hEfinite : volume E ≠ ⊤ := by
    apply ne_of_lt
    exact (measure_mono hEsub).trans_lt
      ((measure_mono hKsub).trans_lt (PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top 0 R))
  let : IsFiniteMeasure μE := isFiniteMeasure_restrict.mpr hEfinite
  have huE : Integrable u.toFun μE := by
    have huOn : IntegrableOn u.toFun K := huK
    have huOnE : IntegrableOn u.toFun E := huOn.mono_set hEsub
    exact huOnE
  have hconstE : Integrable (fun _ : PParabolic.Space n => |m|) μE := integrable_const |m|
  have hdiffE : Integrable (fun x : PParabolic.Space n => |u x-m|) μE :=
    (huE.sub (integrable_const m)).abs
  have hzeroPoint : ∀ᵐ x ∂μE, |m| ≤ |u x-m| := by
    exact hzero.mono (fun x hx => by rw [hx]; simp)
  have hmonoE := integral_mono_ae hconstE hdiffE hzeroPoint
  have hconstEInt : (∫ x : PParabolic.Space n, |m| ∂μE) =
      (volume E).toReal*|m| := by
    rw [integral_const]
    change ((volume.restrict E) Set.univ).toReal*|m| =
      (volume E).toReal*|m|
    rw [Measure.restrict_apply_univ]
  have hfirst : (volume E).toReal*|m| ≤ ∫ x in E, |u x-m| := by
    calc
      _ = ∫ x : PParabolic.Space n, |m| ∂μE := hconstEInt.symm
      _ ≤ ∫ x : PParabolic.Space n, |u x-m| ∂μE := hmonoE
  have hmInt : Integrable (fun _ : PParabolic.Space n => m) μK := integrable_const m
  have hzInt : Integrable (fun _ : PParabolic.Space n => (0:ℝ)) μK := integrable_const 0
  have htri := PParabolic.FunctionSpaces.Internal.integral_norm_sub_triangle huK hmInt hzInt
  have hconstKInt : (∫ x : PParabolic.Space n, |m| ∂μK) = V*|m| := by
    rw [integral_const]
    change ((volume.restrict K) Set.univ).toReal*|m| = V*|m|
    rw [Measure.restrict_apply_univ]
  have hsecond : (∫ x in K, |u x|) ≤
      (∫ x in K, |u x-m|)+V*|m| := by
    calc
      _ ≤ (∫ x in K, |u x-m|)+(∫ x in K, |m|) := by
        simpa only [Real.norm_eq_abs, sub_zero] using htri
      _ = (∫ x in K, |u x-m|)+V*|m| := by rw [hconstKInt]
  have hmeanFactor := dr6_1_zero_set_mean_control ha hβ hβ1 E hEmeas hEsub hsize u hzero
  have hmeanP := dr6_1_cube_mean_poincare_w11 ha u
  have hfinal : (∫ x in K, |u x|) ≤ 2*a*(1+β⁻¹) *
      ∑ i : Fin n, ∫ x in K, |u.grad x i| := by
    have hfac : 0 ≤ 1+β⁻¹ := by positivity
    calc
      _ ≤ (1+β⁻¹) * (∫ x in K, |u x-m|) := by
        simpa [K, V, m] using hmeanFactor
      _ ≤ (1+β⁻¹) *
          (2*a * ∑ i : Fin n, ∫ x in K, |u.grad x i|) :=
        mul_le_mul_of_nonneg_left hmeanP hfac
      _ = 2*a*(1+β⁻¹) *
          ∑ i : Fin n, ∫ x in K, |u.grad x i| := by ring
  refine ⟨?_, ?_, ?_, hfinal⟩
  · simpa [K, V, m] using hfirst
  · simpa [K, V, m, Real.norm_eq_abs] using hsecond
  · simpa [K, V, m] using hmeanFactor

end Wiener

namespace Wiener

/-- All displayed smooth mean and Fubini bounds, followed by W¹,¹ cube
density and passage of the sharp mean estimate to the actual representative. -/
private theorem dr6_1_step1_claim1_coordinate_mean_assertions {n : ℕ} (_hn : 1 ≤ n)
    {a : ℝ} (ha : 0 < a) :
    (∀ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ((∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
          |f x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
            ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, f y|) ≤
        (volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
          ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
            ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, |f x-f y|) ∧
       (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
          |f x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
            ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, f y|) ≤
         2*a * ∑ i : Fin n,
           ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
             |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)|) ∧
    (∀ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
        ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, |f x-f y|) ≤
        (2*a)^(n+1) * ∑ i : Fin n,
          ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
            |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)|) ∧
    (∀ u : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < a},
      ∀ ε : ℝ, 0 < ε →
        ∃ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
          (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, ‖f x-u x‖) +
            (∑ i : Fin n, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
              ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) < ε) ∧
    (∀ u : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < a},
      (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
        |u x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
          ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y|) ≤
        2*a * ∑ i : Fin n,
          ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u.grad x i|) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    exact dr6_1_smooth_cube_mean_control ha f hf
  · intro f hf
    exact dr6_1_smooth_pair_double_integral_bound ha f hf
  · intro u ε hε
    exact PParabolic.Regularity.Internal.cube_w11_smooth_density ha u hε
  · intro u
    exact dr6_1_cube_mean_poincare_w11 ha u

/-- Assuming `hsize` and that `u` vanishes almost everywhere on `E` (`hzero`),
the coordinate estimate and zero-set reduction give the displayed inequalities. -/
private theorem dr6_1_step1_composed_assertions {n : ℕ} (hn : 1 ≤ n) {a β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (u : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < a})
    (E : Set (PParabolic.Space n)) (hEmeas : MeasurableSet E)
    (hEsub : E ⊆ {x : PParabolic.Space n | ∀ i, |x i| < a})
    (hsize : β * (volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal ≤
      (volume E).toReal)
    (hzero : ∀ᵐ x ∂volume.restrict E, u x = 0) :
    (∀ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ((∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
          |f x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
            ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, f y|) ≤
        (volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
          ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
            ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, |f x-f y|) ∧
       (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
          |f x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
            ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, f y|) ≤
         2*a * ∑ i : Fin n,
           ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
             |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)|) ∧
    (∀ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
        ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, |f x-f y|) ≤
        (2*a)^(n+1) * ∑ i : Fin n,
          ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
            |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)|) ∧
    (∀ u : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < a},
      ∀ ε : ℝ, 0 < ε →
        ∃ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
          (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, ‖f x-u x‖) +
            (∑ i : Fin n, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
              ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) < ε) ∧
    (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
      |u x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
        ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y|) ≤
      2*a * ∑ i : Fin n,
        ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u.grad x i| ∧
    ((volume E).toReal *
        |(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
          ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, u x| ≤
      ∫ x in E, |u x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
        ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y|) ∧
    (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u x|) ≤
      (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
        |u x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
          ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y|) +
        (volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal *
          |(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
            ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y| ∧
    (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u x|) ≤
       (1+β⁻¹) *
         (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a},
           |u x-(volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal⁻¹ *
             ∫ y in {x : PParabolic.Space n | ∀ i, |x i| < a}, u y|) ∧
     (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u x|) ≤
       2*a*(1+β⁻¹) * ∑ i : Fin n,
         ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u.grad x i| := by
  have hclaim1 := dr6_1_step1_claim1_coordinate_mean_assertions hn ha
  have hclaim2 := dr6_1_zero_set_mean_and_poincare hn ha hβ hβ1
    u E hEmeas hEsub hsize hzero
  exact ⟨hclaim1.1, hclaim1.2.1, hclaim1.2.2.1, hclaim1.2.2.2 u,
    hclaim2.1, hclaim2.2.1, hclaim2.2.2.1, hclaim2.2.2.2⟩

/-- Assuming `hsize` and that `u` vanishes almost everywhere on `E` (`hzero`),
the fixed zero-set Poincaré inequality holds for the original `W¹,¹` data. -/
theorem _root_.PParabolic.Regularity.Internal.dr6_1_zero_set_poincare {n : ℕ} (hn : 1 ≤ n) {a β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (u : PParabolic.FunctionSpaces.Internal.W11Function {x : PParabolic.Space n | ∀ i, |x i| < a})
    (E : Set (PParabolic.Space n)) (hEmeas : MeasurableSet E)
    (hEsub : E ⊆ {x : PParabolic.Space n | ∀ i, |x i| < a})
    (hsize : β * (volume {x : PParabolic.Space n | ∀ i, |x i| < a}).toReal ≤
      (volume E).toReal)
    (hzero : ∀ᵐ x ∂volume.restrict E, u x = 0) :
    (∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u x|) ≤
      2*a*(1+β⁻¹) * ∑ i : Fin n,
        ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < a}, |u.grad x i| := by
  rcases Wiener.dr6_1_zero_set_mean_and_poincare hn ha hβ hβ1
      u E hEmeas hEsub hsize hzero with ⟨_, _, _, hfinal⟩
  exact hfinal

end Wiener

