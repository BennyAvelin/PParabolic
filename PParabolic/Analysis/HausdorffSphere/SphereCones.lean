/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.HausdorffSphere.SphereCharts
public import PParabolic.Analysis.HausdorffSphere.ChartCones
public import PParabolic.Analysis.HausdorffSphere.ImmersionArea
public import PParabolic.Analysis.HausdorffSphere.Normalization
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
namespace SpherePolar
end SpherePolar

/-! Sphere cone identities from disjoint stereographic patches and explicit Hausdorff normalization. -/

public section
noncomputable section
open Set Metric Module MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace ContDiff ENNReal Pointwise
namespace SpherePolar
 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.injective_fderiv_stereographic_inverse {d : ℕ}
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d+1))) = d+1)]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    Function.Injective (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) =>
      ((stereographic' d v).symm x : EuclideanSpace ℝ (Fin (d+1)))) u) := by
  let f := fun x : EuclideanSpace ℝ (Fin d) =>
    ((stereographic' d v).symm x : EuclideanSpace ℝ (Fin (d+1)))
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
    (ne_zero_of_mem_unit_sphere v)).repr
  let g := fun x : EuclideanSpace ℝ (Fin (d+1)) => U (stereoToFun (v : EuclideanSpace ℝ (Fin (d+1))) x)
  have hgf : g ∘ f = id := by
    funext x
    change stereographic' d v ((stereographic' d v).symm x) = x
    exact (stereographic' d v).right_inv (by simp)
  have hne : innerSL ℝ (v : EuclideanSpace ℝ (Fin (d+1))) (f u) ≠ 1 := by
    intro h
    have he : (v : EuclideanSpace ℝ (Fin (d+1))) = f u :=
      (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere v)
        (norm_eq_of_mem_sphere ((stereographic' d v).symm u))).mp h
    have hm := (stereographic' d v).map_target (by simp : u ∈ (stereographic' d v).target)
    rw [stereographic'_source] at hm
    exact hm (Subtype.ext he.symm)
  have hg : DifferentiableAt ℝ g (f u) := by
    apply U.differentiableAt.comp (f u)
    exact ((contDiffOn_stereoToFun (n := 1)).differentiableOn (by norm_num) _ hne).differentiableAt
      ((isOpen_ne.preimage (innerSL ℝ (v : EuclideanSpace ℝ (Fin (d+1)))).continuous).mem_nhds hne)
  have hf : DifferentiableAt ℝ f u := (PParabolic.Analysis.Internal.SpherePolar.contDiff_stereographic_inverse v).differentiable (by norm_num) u
  have hd := fderiv_comp u hg hf
  rw [hgf, fderiv_id] at hd
  intro x y hxy
  have hh := congrArg (fderiv ℝ g (f u)) hxy
  change ((fderiv ℝ g (f u)).comp (fderiv ℝ f u)) x =
    ((fderiv ℝ g (f u)).comp (fderiv ℝ f u)) y at hh
  rw [← hd] at hh
  exact hh

 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.polar_image_eq_smul {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    PParabolic.Analysis.Internal.SpherePolar.polar f '' (A ×ˢ Ioo (0:ℝ) 1) = Ioo (0:ℝ) 1 • (f '' A) := by
  ext y
  constructor
  · rintro ⟨⟨u,r⟩, hu, rfl⟩
    exact ⟨r, hu.2, f u, ⟨u, hu.1, rfl⟩, rfl⟩
  · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨(u,r), ⟨hu,hr⟩, rfl⟩

 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.euclideanHausdorffMeasure_chart_cone {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (hf : ContDiff ℝ 1 f) (hi : Function.Injective f)
    (hrank : ∀ u, Function.Injective (fderiv ℝ f u))
    (hs : ∀ u, ‖f u‖ = 1)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet A) :
    μHE[d] (f '' A) = (d+1 : ℝ≥0∞) * volume (Ioo (0:ℝ) 1 • (f '' A)) := by
  have ha := (PParabolic.Analysis.Internal.ContDiffOn.euclideanHausdorffMeasure_image_eq_lintegral_normDet_of_immersion (hf := hf.contDiffOn)
    isOpen_univ hi.injOn (fun u _ => hrank u) hA (subset_univ A))
  have hv := PParabolic.Analysis.Internal.SpherePolar.volume_polar_image f univ A isOpen_univ hf.contDiffOn
    (fun u _ => hs u) hi.injOn hA (subset_univ A)
  rw [PParabolic.Analysis.Internal.SpherePolar.polar_image_eq_smul] at hv
  rw [ha, hv, ← mul_assoc]
  have hc : (d+1 : ℝ≥0∞) * ENNReal.ofReal (1/(d+1:ℝ)) = 1 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < d+1)]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    simpa only [ENNReal.ofReal_one, one_div] using
      (ENNReal.mul_inv_cancel (a := (d : ℝ≥0∞)+1) (by simp) (by simp))
  rw [hc, one_mul]

 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.disjoint_unit_cones {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B C : Set E} (hd : Disjoint B C)
    (hB : ∀ x ∈ B, ‖x‖ = 1) (hC : ∀ x ∈ C, ‖x‖ = 1) :
    Disjoint (Ioo (0:ℝ) 1 • B) (Ioo (0:ℝ) 1 • C) := by
  apply disjoint_left.mpr
  rintro z ⟨r, hr, x, hx, rfl⟩ ⟨s, hs, y, hy, he⟩
  have hn := congrArg norm he
  have hsr : s = r := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, abs_of_pos hs.1,
      hB x hx, hC y hy, mul_one] using hn
  have hxy : y = x := by
    apply smul_right_injective E (ne_of_gt hr.1)
    simpa only [hsr] using he
  exact disjoint_left.mp hd hx (hxy ▸ hy)

 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.euclideanHausdorffMeasure_stereographic_patch {d : ℕ}
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d+1))) = d+1)]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)
    (P : Set (sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1))
    (hP : MeasurableSet P) (hsub : P ⊆ (stereographic' d v).source) :
    μHE[d] (Subtype.val '' P) = (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere P := by
  let f := fun u : EuclideanSpace ℝ (Fin d) =>
    ((stereographic' d v).symm u : EuclideanSpace ℝ (Fin (d+1)))
  let B := (stereographic' d v).symm ⁻¹' P
  have hc : Continuous (stereographic' d v).symm := by
    apply continuousOn_univ.mp
    simpa using (stereographic' d v).symm.continuousOn
  have hB : MeasurableSet B := hP.preimage hc.measurable
  have him : f '' B = Subtype.val '' P := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(stereographic' d v).symm u, hu, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨stereographic' d v z, ?_, ?_⟩
      · change (stereographic' d v).symm (stereographic' d v z) ∈ P
        rw [(stereographic' d v).left_inv (hsub hz)]
        exact hz
      · exact congrArg Subtype.val ((stereographic' d v).left_inv (hsub hz))
  have h := PParabolic.Analysis.Internal.SpherePolar.euclideanHausdorffMeasure_chart_cone f (PParabolic.Analysis.Internal.SpherePolar.contDiff_stereographic_inverse v)
    (PParabolic.Analysis.Internal.SpherePolar.injective_stereographic_inverse v) (PParabolic.Analysis.Internal.SpherePolar.injective_fderiv_stereographic_inverse v)
    (fun u => norm_eq_of_mem_sphere ((stereographic' d v).symm u)) B hB
  rw [him] at h
  rw [h, Measure.toSphere_apply' _ hP]
  simp

 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.euclideanHausdorffMeasure_sphere_eq_toSphere (d : ℕ)
    (A : Set (sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)) (hA : MeasurableSet A) :
    μHE[d] (Subtype.val '' A) = (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere A := by
  classical
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d+1))) = d+1) := ⟨by simp⟩
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (d+1))) (by norm_num : (0:ℝ) ≤ 1)
  let p : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 := ⟨v, by simpa using hv⟩
  let P := A ∩ (stereographic' d p).source
  let Q := A \ P
  have hP : MeasurableSet P := hA.inter (stereographic' d p).open_source.measurableSet
  have hQ : MeasurableSet Q := hA.diff hP
  have hPs : P ⊆ (stereographic' d p).source := inter_subset_right
  have hQs : Q ⊆ (stereographic' d (-p)).source := by
    intro x hx
    have hcov : x ∈ (stereographic' d p).source ∪ (stereographic' d (-p)).source := by
      rw [PParabolic.Analysis.Internal.SpherePolar.two_stereographic_sources_cover p]
      exact mem_univ x
    rcases hcov with hp | hp
    · exact False.elim (hx.2 ⟨hx.1, hp⟩)
    · exact hp
  have hd : Disjoint P Q := disjoint_sdiff_right
  have hu : P ∪ Q = A := by
    dsimp [Q]
    exact union_sdiff_cancel (inter_subset_left : P ⊆ A)
  have hm (T : Set (sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1))
      (hT : MeasurableSet T) : MeasurableSet (Subtype.val '' T) :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr hT
  have hdi : Disjoint (Subtype.val '' P) (Subtype.val '' Q) :=
    Set.disjoint_image_of_injective Subtype.val_injective hd
  rw [← hu, image_union, measure_union hdi (hm Q hQ), measure_union hd hQ,
    PParabolic.Analysis.Internal.SpherePolar.euclideanHausdorffMeasure_stereographic_patch p P hP hPs,
    PParabolic.Analysis.Internal.SpherePolar.euclideanHausdorffMeasure_stereographic_patch (-p) Q hQ hQs]

 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.euclideanHausdorffMeasure_sphere_cone (n : ℕ) (hn : 0 < n)
    (A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (hA : MeasurableSet A) :
    μHE[n-1] (Subtype.val '' A) =
      (n : ℝ≥0∞) * volume (Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Nat.succ_sub_one, PParabolic.Analysis.Internal.SpherePolar.euclideanHausdorffMeasure_sphere_eq_toSphere d A hA,
    Measure.toSphere_apply' _ hA]
  simp

/-- Assuming the Hausdorff-measure normalization `hNormalization`, the raw-
Hausdorff measure of a spherical cone has the stated value. -/
 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.normalizedHausdorffMeasure_sphere_cone_of_normalization
    (hNormalization : ∀ d : ℕ,
      ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ℝ≥0∞)^d) •
        (Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))) = volume)
    (n : ℕ) (hn : 0 < n)
    (A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (hA : MeasurableSet A) :
    ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n-1))) 1) / (2 : ℝ≥0∞)^(n-1)) •
      (Measure.hausdorffMeasure ((n-1 : ℕ) : ℝ) : Measure (EuclideanSpace ℝ (Fin n))))
      (Subtype.val '' A) =
      (n : ℝ≥0∞) * volume (Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
  let d := n-1
  let H : Measure (EuclideanSpace ℝ (Fin d)) := Measure.hausdorffMeasure (d : ℝ)
  let c := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ℝ≥0∞)^d
  have hnrm : c • H = volume := hNormalization d
  have he : (μHE[d] : Measure (EuclideanSpace ℝ (Fin d))) = volume :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume d
  have heval := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
    μ (Metric.ball 0 1)) (he.trans hnrm.symm)
  rw [Measure.euclideanHausdorffMeasure_def] at heval
  change (addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) H : ℝ≥0∞) *
      H (Metric.ball 0 1) = c * H (Metric.ball 0 1) at heval
  have hc : (addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) H : ℝ≥0∞) = c :=
    (ENNReal.mul_left_inj (ne_of_gt (measure_ball_pos H 0 (by norm_num)))
      measure_ball_lt_top.ne).mp heval
  have h := PParabolic.Analysis.Internal.SpherePolar.euclideanHausdorffMeasure_sphere_cone n hn A hA
  rw [Measure.euclideanHausdorffMeasure_def] at h
  change (addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) H : ℝ≥0∞) *
      (Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin n)))
        (Subtype.val '' A) = _ at h
  rw [hc] at h
  exact h

theorem _root_.PParabolic.Analysis.Internal.SpherePolar.normalizedHausdorffMeasure_sphere_cone (n : ℕ) (hn : 0 < n)
    (A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (hA : MeasurableSet A) :
    ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n-1))) 1) / (2 : ℝ≥0∞)^(n-1)) •
      (Measure.hausdorffMeasure ((n-1 : ℕ) : ℝ) : Measure (EuclideanSpace ℝ (Fin n))))
      (Subtype.val '' A) =
      (n : ℝ≥0∞) * volume (Ioo (0:ℝ) 1 • (Subtype.val '' A)) :=
  PParabolic.Analysis.Internal.SpherePolar.normalizedHausdorffMeasure_sphere_cone_of_normalization
    PParabolic.Analysis.Internal.Analysis.HausdorffSphere.normalizedHausdorffMeasure_eq_volume n hn A hA
end SpherePolar
