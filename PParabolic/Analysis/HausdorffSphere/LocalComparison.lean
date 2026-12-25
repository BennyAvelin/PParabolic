/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
namespace ContDiffOn
end ContDiffOn
namespace HasStrictFDerivAt
end HasStrictFDerivAt

public section

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The Lipschitz estimate survives Euclidean normalization, with no scalar computation. -/
private theorem LipschitzOnWith.euclideanHausdorffMeasure_image_le {K : ℝ≥0}
    {f : X → Y} {s : Set X} (h : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
  have hraw := h.hausdorffMeasure_image_le (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  simpa only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    nnreal_smul_coe_apply, ENNReal.rpow_natCast, mul_left_comm] using
    mul_le_mul_right hraw
      (addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞)

/-- The inverse Lipschitz estimate also survives Euclidean normalization. -/
private theorem AntilipschitzWith.le_euclideanHausdorffMeasure_image {K : ℝ≥0}
    {f : X → Y} (h : AntilipschitzWith K f) (d : ℕ) (s : Set X) :
    μHE[d] s ≤ (K : ℝ≥0∞) ^ d * μHE[d] (f '' s) := by
  have hraw := h.le_hausdorffMeasure_image (Nat.cast_nonneg d : (0 : ℝ) ≤ d) s
  simpa only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    nnreal_smul_coe_apply, ENNReal.rpow_natCast, mul_left_comm] using
    mul_le_mul_right hraw
      (addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞)

/-- A setwise inverse Lipschitz estimate, without extending an inverse off the image. -/
private theorem le_euclideanHausdorffMeasure_image_of_subtype_antilipschitz {K : ℝ≥0}
    {f : X → Y} (s : Set X) (h : AntilipschitzWith K (fun x : s => f x)) (d : ℕ) :
    μHE[d] s ≤ (K : ℝ≥0∞) ^ d * μHE[d] (f '' s) := by
  have hs : (Subtype.val : s → X) '' univ = s := by ext x; simp
  have hf : (fun x : s => f x) '' univ = f '' s := by ext y; simp
  have heq := isometry_subtype_coe.euclideanHausdorffMeasure_image (d := d) (univ : Set s)
  rw [hs] at heq
  rw [heq, ← hf]
  exact h.le_euclideanHausdorffMeasure_image d univ

/-- The linear area formula for maps between Euclidean spaces
`EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)`. -/
private theorem LinearMap.euclideanHausdorffMeasure_image_fin {d n : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    μHE[d] (L '' A) = ENNReal.ofReal L.normDet * volume A := by
  simpa using L.euclideanHausdorffMeasure_image_eq_normDet_mul_volume A

/-- Linear maps already satisfy the integral form, including rank-deficient maps. -/
private theorem LinearMap.euclideanHausdorffMeasure_image_eq_lintegral_normDet {d n : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    μHE[d] (L '' A) = ∫⁻ _x in A, ENNReal.ofReal L.normDet := by
  rw [L.euclideanHausdorffMeasure_image_fin]
  simp

/-- Rectangular derivative version of the usual inverse Lipschitz approximation lemma. -/
private theorem ApproximatesLinearOn.antilipschitz_of_antilipschitz
    {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {c K : ℝ≥0}
    (h : ApproximatesLinearOn f L A c) (hL : AntilipschitzWith K L)
    (hc : c < K⁻¹) : AntilipschitzWith (K⁻¹ - c)⁻¹ (A.domRestrict f) := by
  convert! (hL.domRestrict A).add_lipschitzWith h.lipschitz_sub hc using 1
  funext x
  simp only [domRestrict_apply, add_sub_cancel]

/-- A strict rectangular derivative gives two-sided local measure estimates on every subset.
These norm estimates are groundwork; they do not assert the sharp area formula. -/
theorem _root_.PParabolic.Analysis.Internal.HasStrictFDerivAt.exists_euclideanHausdorffMeasure_bounds
    {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} {K c : ℝ≥0}
    (h : HasStrictFDerivAt f L x) (hL : AntilipschitzWith K L)
    (hc : 0 < c) (hcK : c < K⁻¹) :
    ∃ V ∈ nhds x, ∀ A ⊆ V,
      μHE[d] (f '' A) ≤ ((‖L‖₊ + c : ℝ≥0) : ℝ≥0∞)^d * volume A ∧
      volume A ≤ (((K⁻¹ - c)⁻¹ : ℝ≥0) : ℝ≥0∞)^d * μHE[d] (f '' A) := by
  obtain ⟨V, hV, happrox⟩ := h.approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨V, hV, fun A hAV => ?_⟩
  have hA := happrox.mono_set hAV
  constructor
  · have hupper := (LipschitzOnWith.euclideanHausdorffMeasure_image_le (h := (lipschitzOnWith_iff_restrict.mpr hA.lipschitz)) d)
    simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using hupper
  · have hlower := le_euclideanHausdorffMeasure_image_of_subtype_antilipschitz A
      ((ApproximatesLinearOn.antilipschitz_of_antilipschitz (h := hA) hL hcK)) d
    simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using hlower

/-- C1 on an open domain supplies the strict derivative required by localization. -/
theorem _root_.PParabolic.Analysis.Internal.ContDiffOn.exists_euclideanHausdorffMeasure_bounds
    {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {K c : ℝ≥0}
    (h : ContDiffOn ℝ 1 f U) (hU : IsOpen U) (hx : x ∈ U)
    (hL : AntilipschitzWith K (fderiv ℝ f x)) (hc : 0 < c) (hcK : c < K⁻¹) :
    ∃ V ∈ nhds x, V ⊆ U ∧ ∀ A ⊆ V,
      μHE[d] (f '' A) ≤ ((‖fderiv ℝ f x‖₊ + c : ℝ≥0) : ℝ≥0∞)^d * volume A ∧
      volume A ≤ (((K⁻¹ - c)⁻¹ : ℝ≥0) : ℝ≥0∞)^d * μHE[d] (f '' A) := by
  have hs := (h.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨V, hV, hb⟩ := (PParabolic.Analysis.Internal.HasStrictFDerivAt.exists_euclideanHausdorffMeasure_bounds (h := hs) hL hc hcK)
  exact ⟨V ∩ U, Filter.inter_mem hV (hU.mem_nhds hx), inter_subset_right,
    fun A hA => hb A (hA.trans inter_subset_left)⟩

/-- At a zero strict derivative the local upper measure factor can be arbitrarily small. -/
private theorem HasStrictFDerivAt.exists_euclideanHausdorffMeasure_upper_of_zero
    {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} (h : HasStrictFDerivAt f (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)) x)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ V ∈ nhds x, ∀ A ⊆ V,
      μHE[d] (f '' A) ≤ (c : ℝ≥0∞)^d * volume A := by
  obtain ⟨V, hV, hlip⟩ := h.exists_lipschitzOnWith_of_nnnorm_lt c (by simpa using hc)
  refine ⟨V, hV, fun A hA => ?_⟩
  have hu := (hlip.mono hA).euclideanHausdorffMeasure_image_le d
  simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using hu

/-- Compare two parametrized images by comparing all pairwise distances.
The inverse used in the proof is uniquely determined by injectivity. -/
private theorem euclideanHausdorffMeasure_image_le_of_dist_le
    {E F G : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
    {p : E → F} {f : E → G} {s : Set E} {K : ℝ≥0}
    (hp : InjOn p s) (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist (p x) (p y))
    (d : ℕ) : μHE[d] (f '' s) ≤ (K : ℝ≥0∞)^d * μHE[d] (p '' s) := by
  let e := Equiv.Set.imageOfInjOn p s hp
  let q : p '' s → G := fun z => f (e.symm z)
  have he (z : p '' s) : p (e.symm z) = z := congrArg Subtype.val (e.apply_symm_apply z)
  have hq : LipschitzWith K q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [q, ← he x, ← he y, Subtype.dist_eq] using
      h (e.symm x) (e.symm x).property (e.symm y) (e.symm y).property
  have hi : q '' univ = f '' s := by
    ext z
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨e.symm x, (e.symm x).property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e ⟨x, hx⟩, mem_univ _, ?_⟩
      simp only [q, e.symm_apply_apply]
  have hs := isometry_subtype_coe.euclideanHausdorffMeasure_image
    (d := d) (univ : Set (p '' s))
  have hs' : (Subtype.val : p '' s → F) '' univ = p '' s := by ext x; simp
  rw [hs'] at hs
  rw [← hi, hs]
  exact hq.lipschitzOnWith.euclideanHausdorffMeasure_image_le d

/-- The sharp tangent metric comparison at a full-rank strict derivative. -/
private theorem HasStrictFDerivAt.exists_tangent_dist_comparison
    {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf : HasStrictFDerivAt f L x₀)
    (hL : Function.Injective L) {b : ℝ≥0} (hb : 1 < b) :
    ∃ V ∈ nhds x₀, ∀ x ∈ V, ∀ y ∈ V,
      dist (f x) (f y) ≤ b * dist (L x) (L y) ∧
      dist (L x) (L y) ≤ b * dist (f x) (f y) := by
  obtain ⟨K, hK, hanti⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hL
  have hb' : (1 : ℝ) < b := hb
  have hK' : (0 : ℝ) < K := hK
  let c : ℝ≥0 := ⟨((b : ℝ) - 1) / ((b : ℝ) * K), by positivity⟩
  have hc : 0 < c := by change 0 < ((b : ℝ) - 1) / ((b : ℝ) * K); positivity
  have hcb : (c : ℝ) * K * b = (b : ℝ) - 1 := by
    change (((b : ℝ) - 1) / ((b : ℝ) * K)) * K * b = (b : ℝ) - 1
    field_simp
  obtain ⟨V, hV, happrox⟩ := hf.approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨V, hV, fun x hx y hy => ?_⟩
  have ha := happrox x hx y hy
  have hi : ‖x - y‖ ≤ (K : ℝ) * ‖L (x - y)‖ := by
    convert! hanti.le_mul_dist x y using 1; simp only [dist_eq_norm, map_sub]
    rfl
  have he := ha.trans (mul_le_mul_of_nonneg_left hi c.property)
  have hn := abs_norm_sub_norm_le (f x - f y) (L (x - y))
  have hn₁ := (abs_le.mp hn).1
  have hn₂ := (abs_le.mp hn).2
  have he' : (b : ℝ) * ‖f x - f y - L (x - y)‖ ≤
      ((b : ℝ) - 1) * ‖L (x - y)‖ := by
    calc
      _ ≤ (b : ℝ) * ((c : ℝ) * (K * ‖L (x - y)‖)) :=
        mul_le_mul_of_nonneg_left he (le_of_lt (lt_trans zero_lt_one hb'))
      _ = _ := by rw [← hcb]; ring
  have hpos := norm_nonneg (f x - f y - L (x - y))
  have hposL := norm_nonneg (L (x - y))
  simp only [dist_eq_norm, ← map_sub]
  constructor
  · nlinarith only [he', hn₂, hb', hpos, hposL]
  · nlinarith only [he', hn₁, hb']

/-- Sharp local area comparison, retaining the exact linear Jacobian factor. -/
theorem _root_.PParabolic.Analysis.Internal.HasStrictFDerivAt.exists_tangent_measure_comparison
    {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf : HasStrictFDerivAt f L x₀)
    (hL : Function.Injective L) {b : ℝ≥0} (hb : 1 < b) :
    ∃ V ∈ nhds x₀, ∀ A ⊆ V,
      μHE[d] (f '' A) ≤ (b : ℝ≥0∞)^d * (ENNReal.ofReal L.toLinearMap.normDet * volume A) ∧
      ENNReal.ofReal L.toLinearMap.normDet * volume A ≤ (b : ℝ≥0∞)^d * μHE[d] (f '' A) := by
  obtain ⟨V, hV, hcomp⟩ := (HasStrictFDerivAt.exists_tangent_dist_comparison (hf := hf) hL hb)
  refine ⟨V, hV, fun A hAV => ?_⟩
  have hinj : InjOn f A := by
    intro x hx y hy hxy
    apply hL
    apply dist_eq_zero.mp
    have hh := (hcomp x (hAV hx) y (hAV hy)).2
    exact le_antisymm (by simpa only [hxy, dist_self, mul_zero] using hh) dist_nonneg
  have hu := euclideanHausdorffMeasure_image_le_of_dist_le hL.injOn
    (fun x hx y hy => (hcomp x (hAV hx) y (hAV hy)).1) d
  have hl := euclideanHausdorffMeasure_image_le_of_dist_le hinj
    (fun x hx y hy => (hcomp x (hAV hx) y (hAV hy)).2) d
  have hlin : μHE[d] (L '' A) = ENNReal.ofReal L.toLinearMap.normDet * volume A :=
    (LinearMap.euclideanHausdorffMeasure_image_fin (L := L.toLinearMap) A)
  rw [hlin] at hu hl
  exact ⟨hu, hl⟩

/-- C1 immersion patches have sharp local tangent area bounds on all subsets. -/
theorem _root_.PParabolic.Analysis.Internal.ContDiffOn.exists_tangent_measure_comparison
    {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hL : Function.Injective (fderiv ℝ f x₀)) {b : ℝ≥0} (hb : 1 < b) :
    ∃ V, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ∀ A ⊆ V,
      μHE[d] (f '' A) ≤ (b : ℝ≥0∞)^d *
        (ENNReal.ofReal (fderiv ℝ f x₀).toLinearMap.normDet * volume A) ∧
      ENNReal.ofReal (fderiv ℝ f x₀).toLinearMap.normDet * volume A ≤
        (b : ℝ≥0∞)^d * μHE[d] (f '' A) := by
  have hs := (hf.contDiffAt (hU.mem_nhds hx₀)).hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨V, hV, hcomp⟩ := (PParabolic.Analysis.Internal.HasStrictFDerivAt.exists_tangent_measure_comparison (hf := hs) hL hb)
  obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.mp (Filter.inter_mem hV (hU.mem_nhds hx₀))
  exact ⟨W, hWo, hxW, hWV.trans inter_subset_right,
    fun A hAW => hcomp A (hAW.trans (hWV.trans inter_subset_left))⟩

open Set MeasureTheory

/-- The rectangular Euclidean Jacobian is continuous as a function of the linear map. -/
private theorem ContinuousLinearMap.continuous_normDet_fin (d n : ℕ) :
    Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      L.toLinearMap.normDet) := by
  have hs : ∀ L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n),
      L.toLinearMap.normDet = Real.sqrt ((L.adjoint ∘L L).det) := by
    intro L
    rw [← L.normDet_sq]
    exact (Real.sqrt_sq L.toLinearMap.normDet_nonneg).symm
  simp_rw [hs]
  exact Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp
    ((ContinuousLinearMap.adjoint.continuous).clm_comp continuous_id))

/-- C1 on an open domain gives continuity of the area integrand, without a rank hypothesis. -/
private theorem ContDiffOn.continuousOn_normDet_fderiv {d n : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U) :
    ContinuousOn (fun x => (fderiv ℝ f x).toLinearMap.normDet) U := by
  exact (ContinuousLinearMap.continuous_normDet_fin d n).comp_continuousOn
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl)

/-- Local tangent comparison with the varying Jacobian integrated over the set. -/
theorem _root_.PParabolic.Analysis.Internal.ContDiffOn.exists_local_area_integral_comparison
    {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hL : Function.Injective (fderiv ℝ f x₀)) {b : ℝ≥0} (hb : 1 < b) :
    ∃ V, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ∀ A, MeasurableSet A → A ⊆ V →
      μHE[d] (f '' A) ≤ (b : ℝ≥0∞)^(d+1) *
        (∫⁻ x in A, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet) ∧
      (∫⁻ x in A, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet) ≤
        (b : ℝ≥0∞)^(d+1) * μHE[d] (f '' A) := by
  let J := fun x => (fderiv ℝ f x).toLinearMap.normDet
  have hker : (fderiv ℝ f x₀).toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hL
  have hne : J x₀ ≠ 0 := ((fderiv ℝ f x₀).toLinearMap.normDet_ne_zero_tfae.out 2 1).mp hker
  have hJp : 0 < J x₀ := lt_of_le_of_ne (fderiv ℝ f x₀).toLinearMap.normDet_nonneg (Ne.symm hne)
  have hb' : (1 : ℝ) < b := hb
  have hbp : J x₀ < (b : ℝ) * J x₀ := by nlinarith only [hJp, hb']
  have hcont : ContinuousAt J x₀ :=
    ((ContDiffOn.continuousOn_normDet_fderiv (hf := hf) hU x₀ hx₀)).continuousAt (hU.mem_nhds hx₀)
  have hlo := (hcont.const_mul (b : ℝ)).eventually_const_lt hbp
  have hhi := hcont.eventually_lt_const hbp
  obtain ⟨V, hVo, hxV, hVU, hcomp⟩ := (PParabolic.Analysis.Internal.ContDiffOn.exists_tangent_measure_comparison (hf := hf) hU hx₀ hL hb)
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hVo.mem_nhds hxV) (Filter.inter_mem hlo hhi))
  refine ⟨W, hWo, hxW, hWsub.trans (inter_subset_left.trans hVU), fun A hA hAW => ?_⟩
  have hAV : A ⊆ V := hAW.trans (hWsub.trans inter_subset_left)
  have hjlow : ENNReal.ofReal (J x₀) * volume A ≤
      (b : ℝ≥0∞) * ∫⁻ x in A, ENNReal.ofReal (J x) := by
    calc
      _ = ∫⁻ _x in A, ENNReal.ofReal (J x₀) := (setLIntegral_const A _).symm
      _ ≤ ∫⁻ x in A, (b : ℝ≥0∞) * ENNReal.ofReal (J x) := by
        apply setLIntegral_mono' hA
        intro x hx
        have hh : J x₀ ≤ (b : ℝ) * J x := le_of_lt (hWsub (hAW hx)).2.1
        have he := ENNReal.ofReal_le_ofReal hh
        rw [ENNReal.ofReal_mul (show 0 ≤ (b : ℝ) from b.property),
          ENNReal.ofReal_coe_nnreal] at he
        exact he
      _ = _ := lintegral_const_mul' _ _ (by simp)
  have hjhigh : (∫⁻ x in A, ENNReal.ofReal (J x)) ≤
      (b : ℝ≥0∞) * (ENNReal.ofReal (J x₀) * volume A) := by
    calc
      _ ≤ ∫⁻ _x in A, (b : ℝ≥0∞) * ENNReal.ofReal (J x₀) := by
        apply setLIntegral_mono' hA
        intro x hx
        have hh : J x ≤ (b : ℝ) * J x₀ := le_of_lt (hWsub (hAW hx)).2.2
        have he := ENNReal.ofReal_le_ofReal hh
        rw [ENNReal.ofReal_mul (show 0 ≤ (b : ℝ) from b.property),
          ENNReal.ofReal_coe_nnreal] at he
        exact he
      _ = _ := by rw [setLIntegral_const, mul_assoc]
  obtain ⟨hu, hl⟩ := hcomp A hAV
  constructor
  · calc
      _ ≤ (b : ℝ≥0∞)^d * (ENNReal.ofReal (J x₀) * volume A) := hu
      _ ≤ (b : ℝ≥0∞)^d * ((b : ℝ≥0∞) * ∫⁻ x in A, ENNReal.ofReal (J x)) := mul_le_mul' le_rfl hjlow
      _ = _ := by rw [pow_succ, mul_assoc]
  · calc
      _ ≤ (b : ℝ≥0∞) * (ENNReal.ofReal (J x₀) * volume A) := hjhigh
      _ ≤ (b : ℝ≥0∞) * ((b : ℝ≥0∞)^d * μHE[d] (f '' A)) := mul_le_mul' le_rfl hl
      _ = _ := by rw [pow_succ]; ring

/-- The tangent and curved patches are nearly isometric by their actual parametrizations. -/
private theorem HasStrictFDerivAt.exists_tangent_image_equiv
    {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf : HasStrictFDerivAt f L x₀)
    (hL : Function.Injective L) {b : ℝ≥0} (hb : 1 < b) :
    ∃ V ∈ nhds x₀, ∃ e : (L '' V) ≃ (f '' V),
      (∀ x (hx : x ∈ V), (e ⟨L x, mem_image_of_mem L hx⟩ : EuclideanSpace ℝ (Fin n)) = f x) ∧
      LipschitzWith b e ∧ LipschitzWith b e.symm := by
  classical
  obtain ⟨V, hV, hcomp⟩ := hf.exists_tangent_dist_comparison hL hb
  have hi : InjOn f V := by
    intro x hx y hy hxy
    apply hL
    apply dist_eq_zero.mp
    have hh := (hcomp x hx y hy).2
    exact le_antisymm (by simpa only [hxy, dist_self, mul_zero] using hh) dist_nonneg
  let p := Equiv.Set.imageOfInjOn L V hL.injOn
  let q := Equiv.Set.imageOfInjOn f V hi
  let e := p.symm.trans q
  refine ⟨V, hV, e, ?_, ?_, ?_⟩
  · intro x hx
    change (q (p.symm (p ⟨x, hx⟩)) : EuclideanSpace ℝ (Fin n)) = f x
    rw [p.symm_apply_apply]
    rfl
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    obtain ⟨a, rfl⟩ := p.surjective x
    obtain ⟨c, rfl⟩ := p.surjective y
    simp only [e, Equiv.trans_apply, p.symm_apply_apply, Subtype.dist_eq]
    change dist (f a) (f c) ≤ (b : ℝ) * dist (L a) (L c)
    exact (hcomp a a.property c c.property).1
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    obtain ⟨a, rfl⟩ := q.surjective x
    obtain ⟨c, rfl⟩ := q.surjective y
    simp only [e, Equiv.symm_trans_apply, q.symm_apply_apply, Equiv.symm_symm, Subtype.dist_eq]
    change dist (L a) (L c) ≤ (b : ℝ) * dist (f a) (f c)
    exact (hcomp a a.property c c.property).2

/-- The usual epsilon formulation, with the inverse power on the lower side. -/
private theorem ContDiffOn.exists_tangent_measure_comparison_eps
    {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hL : Function.Injective (fderiv ℝ f x₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ V, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ∀ A ⊆ V,
      (ENNReal.ofReal (1+ε)^d)⁻¹ *
        (ENNReal.ofReal (fderiv ℝ f x₀).toLinearMap.normDet * volume A) ≤ μHE[d] (f '' A) ∧
      μHE[d] (f '' A) ≤ ENNReal.ofReal (1+ε)^d *
        (ENNReal.ofReal (fderiv ℝ f x₀).toLinearMap.normDet * volume A) := by
  let b : ℝ≥0 := ⟨1+ε, by positivity⟩
  have hb : 1 < b := by change (1 : ℝ) < 1+ε; linarith only [hε]
  obtain ⟨V, hVo, hxV, hVU, hcomp⟩ := (PParabolic.Analysis.Internal.ContDiffOn.exists_tangent_measure_comparison (hf := hf) hU hx₀ hL hb)
  have he : ENNReal.ofReal (1+ε) = (b : ℝ≥0∞) := by
    change ENNReal.ofReal (b : ℝ) = (b : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  refine ⟨V, hVo, hxV, hVU, fun A hAV => ?_⟩
  rw [he]
  obtain ⟨hu, hl⟩ := hcomp A hAV
  exact ⟨(ENNReal.inv_mul_le_iff (by simp [ne_of_gt (lt_trans zero_lt_one hb)]) (by simp)).mpr hl, hu⟩
