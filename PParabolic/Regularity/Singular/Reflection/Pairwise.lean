/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.Basic
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.ValueLp
end Wiener.LocalEnergy.Singular.ValueLp


/-!
# From fixed-plane cap orders to Cartesian almost-everywhere order

Measure-theoretic argument from fixed-plane cap orders to Cartesian almost-everywhere order, using universal Lebesgue points and reflected ball averages.

`Space n` has the coordinate maximum norm. Differentiation and reflections
below instead use the Euclidean norm on `HilbertVec n`. The two canonical
volumes are transported exactly by `PiLp.volume_preserving_toLp/ofLp`.
No joint continuity or pointwise cap order is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology
noncomputable section
namespace Wiener.LocalEnergy.Singular

/-- Ball averages at two Lebesgue points preserve every local AE order under a
volume preserving Euclidean isometry. -/
private theorem le_of_tendsto_setAverage_of_ae_isometry_le {n : ℕ} {g : PParabolic.HilbertVec n → ℝ}
    (hg : Integrable g) {x y : PParabolic.HilbertVec n}
    (hx : Tendsto (fun r : ℝ => ⨍ z in closedBall x r, g z) (𝓝[>] 0) (𝓝 (g x)))
    (hy : Tendsto (fun r : ℝ => ⨍ z in closedBall y r, g z) (𝓝[>] 0) (𝓝 (g y)))
    (q : PParabolic.HilbertVec n ≃ᵢ PParabolic.HilbertVec n) (hq : MeasurePreserving q)
    (hxy : q x = y) {s : Set (PParabolic.HilbertVec n)} (hs : IsOpen s) (hxs : x ∈ s)
    (horder : ∀ᵐ z ∂volume.restrict s, g z ≤ g (q z)) : g x ≤ g y := by
  have hcomp : Integrable (fun z => g (q z)) :=
    (hq.integrable_comp_emb q.toHomeomorph.measurableEmbedding).2 hg
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs x hxs
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ε :=
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto hx hy
  filter_upwards [hev] with r hr
  have hsub : closedBall x r ⊆ s := fun z hz => hball (lt_of_le_of_lt hz hr)
  have ho : ∀ᵐ z ∂volume.restrict (closedBall x r), g z ≤ g (q z) :=
    horder.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hpre : q ⁻¹' closedBall y r = closedBall x r := by
    rw [← hxy, q.isometry.preimage_closedBall]
  have hi := hq.setIntegral_preimage_emb q.toHomeomorph.measurableEmbedding g (closedBall y r)
  rw [hpre] at hi
  have hm := hq.measure_preimage (measurableSet_closedBall (x := y) (ε := r)).nullMeasurableSet
  rw [hpre] at hm
  simp only [setAverage_eq, smul_eq_mul, Measure.real]
  rw [← hi, ← hm]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hg.integrableOn hcomp.integrableOn ho)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- Euclidean realization of the affine plane reflection. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionIsometry {n : ℕ} (e : PParabolic.HilbertVec n) (a : ℝ) :
    PParabolic.HilbertVec n ≃ᵢ PParabolic.HilbertVec n :=
  (((ℝ ∙ e).reflection).trans (LinearIsometryEquiv.neg ℝ)).toIsometryEquiv.trans
    (IsometryEquiv.addRight ((2 * a) • e))

/-- Unit-normal formula agreeing with the existing coordinate reflection. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionIsometry_apply {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    (a : ℝ) (z : PParabolic.HilbertVec n) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionIsometry e a z = z - (2*(inner ℝ z e-a)) • e := by
  change -((ℝ ∙ e).reflection z) + (2 * a) • e = _
  simp only [Submodule.reflection_singleton_apply, he, RCLike.ofReal_one, one_pow,
    div_one, real_inner_comm e z]
  module

/-- Affine Euclidean reflections preserve the canonical Euclidean volume. -/
private theorem planeReflectionIsometry_measurePreserving {n : ℕ} (e : PParabolic.HilbertVec n) (a : ℝ) :
    MeasurePreserving (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionIsometry e a) :=
  (measurePreserving_add_right volume ((2 * a) • e)).comp
    (((ℝ ∙ e).reflection).trans (LinearIsometryEquiv.neg ℝ)).measurePreserving

/-- Annulus and inner-ball points have a bisector of unit normal and offset
strictly larger than R, sending the former point to the latter. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_separating_reflection {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x y : PParabolic.HilbertVec n} (hx : 3 * R < ‖x‖) (hy : ‖y‖ < R) :
    ∃ (e : PParabolic.HilbertVec n) (a : ℝ), ‖e‖ = 1 ∧ R < a ∧
      a < inner ℝ x e ∧ PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionIsometry e a x = y := by
  have hne : x-y ≠ 0 := by
    intro h
    have hxy : x = y := sub_eq_zero.mp h
    rw [hxy] at hx
    linarith only [hx, hy, hR]
  let d : ℝ := ‖x-y‖
  have hd : 0 < d := norm_pos_iff.mpr hne
  let e : PParabolic.HilbertVec n := d⁻¹ • (x-y)
  have he : ‖e‖ = 1 := by
    dsimp [e, d]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (ne_of_gt hd)]
  let a : ℝ := inner ℝ x e - d/2
  have hid : 2 * d*a = ‖x‖^2-‖y‖^2 := by
    have hnorm := norm_sub_sq_real x y
    dsimp [a, e]
    rw [inner_smul_right]
    have hinner : inner ℝ x (x-y) = ‖x‖^2-inner ℝ x y := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hinner]
    dsimp [d] at *
    field_simp
    nlinarith only [hnorm]
  have hsum : 0 < ‖x‖+‖y‖ := by
    have hny := norm_nonneg y
    linarith only [hx, hR, hny]
  have hdist : d ≤ ‖x‖+‖y‖ := norm_sub_le x y
  have hdiff : 0 < ‖x‖-‖y‖-2 * R := by linarith only [hx, hy]
  have hprod := mul_pos hdiff hsum
  have ha : R < a := by
    nlinarith only [hid, hprod, hdist, hd, hR]
  refine ⟨e, a, he, ha, ?_, ?_⟩
  · dsimp [a]
    linarith only [hd]
  · rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionIsometry_apply e he]
    dsimp [a, e]
    have hcoef : 2*(inner ℝ x e-(inner ℝ x e-d/2)) = d := by ring
    change x - (2*(inner ℝ x e-(inner ℝ x e-d/2))) • (d⁻¹ • (x-y)) = y
    rw [hcoef, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    exact sub_sub_cancel x y

/-- All fixed-plane AE cap orders imply the Cartesian AE order on the Euclidean
annulus and inner ball. A single universal set of Lebesgue points is selected
before the bisector; the fixed-plane inequality is used only under an integral. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.ae_prod_le_of_cap_order {n : ℕ} {R : ℝ} (hR : 0 < R)
    (f : PParabolic.Space n → ℝ)
    (hf : IntegrableOn f (PParabolic.euclideanBall (6 * R)))
    (hcap : ∀ (e : PParabolic.HilbertVec n), ‖e‖ = 1 → ∀ a : ℝ, R ≤ a →
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a),
        f x ≤ f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) :
    ∀ᵐ z ∂(volume.restrict
      {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R}).prod
        (volume.restrict (PParabolic.euclideanBall R)), f z.1 ≤ f z.2 := by
  let F := (PParabolic.euclideanBall (n := n) (6 * R)).indicator f
  let g : PParabolic.HilbertVec n → ℝ := fun z => F z.toVec
  have hg : Integrable g :=
    ((PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb
      (PParabolic.HilbertVec.continuousLinearEquivVec n).toHomeomorph.measurableEmbedding).2
      (hf.integrable_indicator (PParabolic.Analysis.isOpen_euclideanBall (6 * R)).measurableSet)
  have hdif : ∀ᵐ z : PParabolic.HilbertVec n,
      Tendsto (fun r : ℝ => ⨍ w in closedBall z r, g w) (𝓝[>] 0) (𝓝 (g z)) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hg.locallyIntegrable 1]
      with z hz
    exact hz (fun _ : ℝ => z) (fun r : ℝ => r) tendsto_id
      (by filter_upwards [self_mem_nhdsWithin] with r hr; simp only [mem_Ioi] at hr;
          exact mem_closedBall_self (by linarith only [hr]))
  have hdifC := (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae hdif
  have hA : MeasurableSet
      {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R} := by
    simp only [PParabolic.Analysis.spatialLength_eq_norm]
    exact (measurableSet_lt measurable_const (PParabolic.HilbertVec.ofVecL n).continuous.norm.measurable).inter
      (measurableSet_lt (PParabolic.HilbertVec.ofVecL n).continuous.norm.measurable measurable_const)
  let μ : Measure (PParabolic.Space n) := volume.restrict
    {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R}
  let ν : Measure (PParabolic.Space n) := volume.restrict (PParabolic.euclideanBall R)
  have hfst := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)
  have hsnd := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)
  filter_upwards [hfst.ae (ae_restrict_of_ae hdifC), hsnd.ae (ae_restrict_of_ae hdifC),
    hfst.ae (ae_restrict_mem hA),
    hsnd.ae (ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet)] with z hdx hdy hx hy
  rcases z with ⟨x, y⟩
  have hx' : 3 * R < ‖PParabolic.HilbertVec.ofVec x‖ := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hx.1
  have hy' : ‖PParabolic.HilbertVec.ofVec y‖ < R := by
    simpa only [PParabolic.euclideanBall, mem_ofPred_eq, PParabolic.Analysis.spatialLength_eq_norm] using hy
  obtain ⟨e, a, he, ha, hxa, hxy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_separating_reflection hR hx' hy'
  let s : Set (PParabolic.HilbertVec n) := {z | ‖z‖ < 6 * R ∧ a < inner ℝ z e}
  have hs : IsOpen s :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const ((continuous_id : Continuous (fun z : PParabolic.HilbertVec n => z)).inner (𝕜 := ℝ)
        (continuous_const : Continuous (fun _ : PParabolic.HilbertVec n => e))))
  have hxs : PParabolic.HilbertVec.ofVec x ∈ s := ⟨by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hx.2, hxa⟩
  have hcapOpen : IsOpen (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a) :=
    (PParabolic.Analysis.isOpen_euclideanBall (6 * R)).inter
      (isOpen_lt continuous_const ((PParabolic.HilbertVec.ofVecL n).continuous.inner (𝕜 := ℝ)
        (continuous_const : Continuous (fun _ : PParabolic.Space n => e))))
  have horderC := (ae_restrict_iff' hcapOpen.measurableSet).1 (hcap e he a ha.le)
  have horderH := (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae horderC
  have horder : ∀ᵐ z ∂volume.restrict s, g z ≤ g (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionIsometry e a z) := by
    apply (ae_restrict_iff' hs.measurableSet).2
    filter_upwards [horderH] with z hz hzs
    have hzC : z.toVec ∈ PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a := by
      simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap, mem_inter_iff, PParabolic.euclideanBall, mem_ofPred_eq,
        PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec, s] using hzs
    have hzR := PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap_maps_ball hR e he ha.le hzC
    have hq : (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionIsometry e a z).toVec = PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a z.toVec := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionIsometry_apply e he]
      simp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection, PParabolic.HilbertVec.ofVec_toVec]
    dsimp [g, F]
    rw [hq, indicator_of_mem hzC.1, indicator_of_mem hzR]
    exact hz hzC
  have hle := Wiener.LocalEnergy.Singular.le_of_tendsto_setAverage_of_ae_isometry_le hg hdx hdy (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflectionIsometry e a)
    (Wiener.LocalEnergy.Singular.planeReflectionIsometry_measurePreserving e a) hxy hs hxs horder
  have hxB : x ∈ PParabolic.euclideanBall (6 * R) := hx.2
  have hyB : y ∈ PParabolic.euclideanBall (6 * R) := by
    rw [PParabolic.euclideanBall, mem_ofPred_eq, PParabolic.Analysis.spatialLength_eq_norm]
    exact hy'.trans (by linarith only [hR])
  simpa only [g, F, PParabolic.HilbertVec.toVec_ofVec, indicator_of_mem hxB,
    indicator_of_mem hyB] using hle

/-- Nested AE form of the Cartesian comparison, for the upstream energy API. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.ae_pairwise_le_of_cap_order {n : ℕ} {R : ℝ} (hR : 0 < R)
    (f : PParabolic.Space n → ℝ)
    (hf : IntegrableOn f (PParabolic.euclideanBall (6 * R)))
    (hcap : ∀ (e : PParabolic.HilbertVec n), ‖e‖ = 1 → ∀ a : ℝ, R ≤ a →
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a),
        f x ≤ f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) :
    ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R},
      ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R), f x ≤ f y :=
  Measure.ae_ae_of_ae_prod (PParabolic.Regularity.Internal.LocalEnergy.Singular.ae_prod_le_of_cap_order hR f hf hcap)

/-- Real essential extrema under AE pair order, with actual finite two-sided bounds
and nonzero measures preventing conditionally-complete empty defaults. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.essSup_le_essInf_of_ae_pairwise_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (hμ : μ ≠ 0) (hν : ν ≠ 0)
    {f : α → ℝ} {g : β → ℝ} {m M : ℝ}
    (hf : ∀ᵐ x ∂μ, m ≤ f x ∧ f x ≤ M)
    (hg : ∀ᵐ y ∂ν, m ≤ g y ∧ g y ≤ M)
    (hfg : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f x ≤ g y) :
    m ≤ essSup f μ ∧ essSup f μ ≤ essInf g ν ∧ essInf g ν ≤ M := by
  let : NeZero μ := ⟨hμ⟩
  let : NeZero ν := ⟨hν⟩
  have hflo : IsBoundedUnder (· ≥ ·) (ae μ) f :=
    isBoundedUnder_of_eventually_ge (hf.mono fun _ h => h.1)
  have hfhi : IsBoundedUnder (· ≤ ·) (ae μ) f :=
    isBoundedUnder_of_eventually_le (hf.mono fun _ h => h.2)
  have hglo : IsBoundedUnder (· ≥ ·) (ae ν) g :=
    isBoundedUnder_of_eventually_ge (hg.mono fun _ h => h.1)
  have hghi : IsBoundedUnder (· ≤ ·) (ae ν) g :=
    isBoundedUnder_of_eventually_le (hg.mono fun _ h => h.2)
  have hlow : m ≤ essSup f μ := by
    obtain ⟨x, hx, hxs⟩ := (hf.and (ae_le_essSup hfhi)).exists
    exact hx.1.trans hxs
  have hhigh : essInf g ν ≤ M := by
    obtain ⟨y, hy, hys⟩ := (hg.and (ae_essInf_le hglo)).exists
    exact hys.trans hy.2
  refine ⟨hlow, ?_, hhigh⟩
  apply essSup_le_of_ae_le _ _ hflo.isCoboundedUnder_le
  exact hfg.mono fun x hx => le_essInf_of_ae_le (f x) hx hghi.isCoboundedUnder_ge

/-- The annulus is open in coordinate space with its usual topology. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.pairwise_annulus_isOpen {n : ℕ} (R : ℝ) :
    IsOpen {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R} := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- In positive dimension the source annulus has positive coordinate volume. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.pairwise_annulus_measure_ne_zero {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    volume {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R} ≠ 0 := by
  apply (PParabolic.Regularity.Internal.LocalEnergy.Singular.pairwise_annulus_isOpen R).measure_ne_zero volume
  let z : PParabolic.HilbertVec n := PiLp.single 2 ⟨0, hn⟩ (4 * R)
  have hz : ‖z‖ = 4 * R := by
    dsimp [z]
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith only [hR])]
  refine ⟨z.toVec, ?_, ?_⟩ <;>
    rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec, hz] <;> linarith only [hR]

/-- Every positive-radius Euclidean ball has positive coordinate volume. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.pairwise_inner_ball_measure_ne_zero {n : ℕ} {R : ℝ} (hR : 0 < R) :
    volume (PParabolic.euclideanBall (n := n) R) ≠ 0 := by
  apply (PParabolic.Analysis.isOpen_euclideanBall R).measure_ne_zero volume
  refine ⟨0, ?_⟩
  simpa only [PParabolic.euclideanBall, mem_ofPred_eq, PParabolic.Analysis.spatialLength_eq_norm, map_zero,
    WithLp.toLp_zero, norm_zero] using hR

/-- The source essential-extrema conclusion for an actual bounded scalar slice. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.essSup_le_essInf_of_cap_order {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (f : PParabolic.Space n → ℝ) (hf : IntegrableOn f (PParabolic.euclideanBall (6 * R)))
    {m M : ℝ} (hbound : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (6 * R)),
      m ≤ f x ∧ f x ≤ M)
    (hcap : ∀ (e : PParabolic.HilbertVec n), ‖e‖ = 1 → ∀ a : ℝ, R ≤ a →
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a),
        f x ≤ f (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) :
    m ≤ essSup f (volume.restrict
      {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R}) ∧
    essSup f (volume.restrict
      {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R}) ≤
      essInf f (volume.restrict (PParabolic.euclideanBall R)) ∧
    essInf f (volume.restrict (PParabolic.euclideanBall R)) ≤ M := by
  have hA : {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R} ⊆
      PParabolic.euclideanBall (6 * R) := fun _ hx => hx.2
  have hB : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (6 * R) := by
    intro y hy
    change PParabolic.spatialLength y < 6 * R
    exact lt_trans hy (by linarith only [hR])
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.essSup_le_essInf_of_ae_pairwise_le
    (mt Measure.restrict_eq_zero.mp (PParabolic.Regularity.Internal.LocalEnergy.Singular.pairwise_annulus_measure_ne_zero hn hR))
    (mt Measure.restrict_eq_zero.mp (PParabolic.Regularity.Internal.LocalEnergy.Singular.pairwise_inner_ball_measure_ne_zero hR))
    (hbound.filter_mono (ae_mono (Measure.restrict_mono hA le_rfl)))
    (hbound.filter_mono (ae_mono (Measure.restrict_mono hB le_rfl)))
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.ae_pairwise_le_of_cap_order hR f hf hcap)

/-- Every actual L² slice on this bounded ball satisfies the scalar helper's
integrability input; this does not select a different representative. -/
private theorem pairwise_integrable_valueLp {n : ℕ} (R : ℝ)
    (v : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6 * R))) :
    IntegrableOn (fun x => v x) (PParabolic.euclideanBall (6 * R)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6 * R))) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (6 * R)).measure_lt_top.ne
  exact MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2) (Lp.memLp v)

/-- Direct application to the actual L² slice; only fixed-plane orders remain
for the upstream PDE comparison to establish. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.ValueLp.ae_pairwise_le_of_cap_order {n : ℕ} {R : ℝ} (hR : 0 < R)
    (v : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6 * R)))
    (hcap : ∀ (e : PParabolic.HilbertVec n), ‖e‖ = 1 → ∀ a : ℝ, R ≤ a →
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a),
        v x ≤ v (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) :
    ∀ᵐ x ∂volume.restrict
      {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R},
      ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), v x ≤ v y :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.ae_pairwise_le_of_cap_order hR (fun x => v x)
    (Wiener.LocalEnergy.Singular.pairwise_integrable_valueLp R v) hcap

/-- Essential-extrema comparison of the actual L² representative with genuine
finite bounds supplied by the original-data maximum principle. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.ValueLp.essSup_le_essInf_of_cap_order {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (v : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6 * R)))
    {m M : ℝ} (hbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R)),
      m ≤ v x ∧ v x ≤ M)
    (hcap : ∀ (e : PParabolic.HilbertVec n), ‖e‖ = 1 → ∀ a : ℝ, R ≤ a →
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a),
        v x ≤ v (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) :
    essSup (fun x : PParabolic.Space n => v x) (volume.restrict
      {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R}) ≤
      essInf (fun y : PParabolic.Space n => v y) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) :=
  (PParabolic.Regularity.Internal.LocalEnergy.Singular.essSup_le_essInf_of_cap_order hn hR (fun x => v x)
    (Wiener.LocalEnergy.Singular.pairwise_integrable_valueLp R v) hbound hcap).2.1

/-- Cartesian product-measure form for an actual L² slice. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.ValueLp.ae_prod_le_of_cap_order {n : ℕ} {R : ℝ} (hR : 0 < R)
    (v : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6 * R)))
    (hcap : ∀ (e : PParabolic.HilbertVec n), ‖e‖ = 1 → ∀ a : ℝ, R ≤ a →
      ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a),
        v x ≤ v (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x)) :
    ∀ᵐ z ∂(volume.restrict
      {x : PParabolic.Space n | 3 * R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 6 * R}).prod
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)), v z.1 ≤ v z.2 :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.ae_prod_le_of_cap_order hR (fun x => v x)
    (Wiener.LocalEnergy.Singular.pairwise_integrable_valueLp R v) hcap
end Wiener.LocalEnergy.Singular
