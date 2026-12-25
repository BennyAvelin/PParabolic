/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.GraphGeometry
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SurfaceMeasure
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.Flat
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Actual local Lipschitz graph-patch Sobolev trace estimates and measure transport. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
namespace Wiener.BoundaryTrace

/-- The actual normal-plane and normal-line decomposition. -/
private def graphPlaneLineEquiv {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) :
    ((ℝ ∙ e)ᗮ × ℝ) ≃L[ℝ] PParabolic.HilbertVec n :=
  ({ toFun := fun z => (z.1 : PParabolic.HilbertVec n) + z.2 • e
     invFun := fun z => (⟨PParabolic.Analysis.Internal.tangentialPart e z,
       Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
         (PParabolic.Analysis.Internal.inner_tangentialPart he z)⟩, inner ℝ e z)
     left_inv := by
       rintro ⟨u, t⟩
       have hu := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
       have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
       apply Prod.ext
       · apply Subtype.ext
         change PParabolic.Analysis.Internal.tangentialPart e ((u : PParabolic.HilbertVec n) + t • e) = u
         rw [PParabolic.Analysis.Internal.tangentialPart, inner_add_right, inner_smul_right, hu, hee,
           mul_one, zero_add, add_sub_cancel_right]
       · change inner ℝ e ((u : PParabolic.HilbertVec n) + t • e) = t
         rw [inner_add_right, inner_smul_right, hu, hee, mul_one, zero_add]
     right_inv := by intro z; exact sub_add_cancel z (inner ℝ e z • e)
     map_add' := by
       rintro ⟨u, t⟩ ⟨v, s⟩
       change (u : PParabolic.HilbertVec n) + v + (t + s) • e =
         ((u : PParabolic.HilbertVec n) + t • e) + ((v : PParabolic.HilbertVec n) + s • e)
       rw [add_smul]
       abel
     map_smul' := by
       intro c z
       change c • (z.1 : PParabolic.HilbertVec n) + (c * z.2) • e =
         c • ((z.1 : PParabolic.HilbertVec n) + z.2 • e)
       rw [smul_add, smul_smul] } : ((ℝ ∙ e)ᗮ × ℝ) ≃ₗ[ℝ] PParabolic.HilbertVec n).toContinuousLinearEquiv

/-- Normal coordinates in the source spatial carrier, with no quotient or fallback. -/
private def graphSpatialEquiv {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) :
    ((ℝ ∙ e)ᗮ × ℝ) ≃L[ℝ] PParabolic.Space n :=
  (graphPlaneLineEquiv e he).trans (PParabolic.HilbertVec.continuousLinearEquivVec n)

private theorem graphMap_measure_le {n : ℕ} (x : PParabolic.HilbertVec n) {e : PParabolic.HilbertVec n}
    (he : ‖e‖ = 1) {K : ℝ≥0} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g)
    {d : ℝ} (hd : 0 ≤ d) :
    (Measure.hausdorffMeasure d).restrict (Set.range (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g)) ≤
      (((1 + K : ℝ≥0) : ℝ≥0∞) ^ d) •
        (Measure.hausdorffMeasure d).map (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g) := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.restrict_apply hA, Measure.smul_apply, Measure.map_apply
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.lipschitzWith_graphMap x he hg).continuous.measurable hA]
  have himage : PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g '' ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g) ⁻¹' A) =
      A ∩ Set.range (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g) := Set.image_preimage_eq_inter_range
  rw [← himage]
  exact (PParabolic.FunctionSpaces.Internal.BoundaryTrace.lipschitzWith_graphMap x he hg).hausdorffMeasure_image_le hd _

private theorem graphSpatialEquiv_map_measure {n : ℕ} (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) :
    ∃ c : ℝ≥0, 0 < c ∧
      ((Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume).map
        (graphSpatialEquiv e he) = c • (volume : Measure (PParabolic.Space n)) := by
  let μ := ((Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume).map
    (graphSpatialEquiv e he)
  have : Measure.IsAddHaarMeasure μ := (graphSpatialEquiv e he).isAddHaarMeasure_map _
  exact ⟨Measure.addHaarScalarFactor μ volume,
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume,
    Measure.isAddLeftInvariant_eq_smul μ volume⟩

private theorem graphShear_measurePreserving {n : ℕ} (e : PParabolic.HilbertVec n)
    {K : ℝ≥0} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g) :
    MeasurePreserving
      (fun z : (ℝ ∙ e)ᗮ × ℝ => (z.1, g z.1 + z.2))
      ((Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume)
      ((Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume) := by
  exact (MeasurePreserving.id (Measure.hausdorffMeasure
    (Module.finrank ℝ (ℝ ∙ e)ᗮ))).skew_product
      (g := fun (u : (ℝ ∙ e)ᗮ) (t : ℝ) => g u + t)
      (((hg.continuous.comp continuous_subtype_val).comp continuous_fst |>.add
        continuous_snd).measurable)
      (ae_of_all _ (fun u => (measurePreserving_add_left volume (g u)).map_eq))

/-- The literal spatial ray above the graph, with the source orientation. -/
def _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap {n : ℕ} (x e : PParabolic.HilbertVec n) (g : PParabolic.HilbertVec n → ℝ)
    (z : (ℝ ∙ e)ᗮ × ℝ) : PParabolic.Space n :=
  (x + (z.1 : PParabolic.HilbertVec n) + (g z.1 + z.2) • e).toVec

theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.smoothSpatialGradient_pairing {n : ℕ} (phi : PParabolic.Space n → ℝ)
    (y : PParabolic.Space n) (v : PParabolic.HilbertVec n) :
    fderiv ℝ phi y v.toVec = inner ℝ (PParabolic.FunctionSpaces.smoothSpatialGradient phi y) v  := by
  have hv : v.toVec = ∑ i, v i • PParabolic.FunctionSpaces.Internal.basisVec i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, PParabolic.FunctionSpaces.Internal.basisVec_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ j (fun i => v i)]
    simp only [Finset.mem_univ, if_true]
  rw [hv, map_sum, PiLp.inner_apply]
  simp only [map_smul, smul_eq_mul, PParabolic.FunctionSpaces.smoothSpatialGradient, PParabolic.HilbertVec.ofVec,
    PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]


/-- Both full and positive-ray change of variables use the same positive finite scalar. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap_map_measure {n : ℕ} (x e : PParabolic.HilbertVec n) (he : ‖e‖ = 1)
    {K : ℝ≥0} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g) :
    ∃ c : ℝ≥0, 0 < c ∧
      (((Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume).map
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g) = c • (volume : Measure (PParabolic.Space n))) ∧
      (((Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod
          (volume.restrict (Ioi (0 : ℝ)))).map (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g) =
        c • (volume.restrict {y : PParabolic.Space n |
          g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec y - x)) <
            inner ℝ e (PParabolic.HilbertVec.ofVec y - x)}))  := by
  let μ : Measure ((ℝ ∙ e)ᗮ × ℝ) :=
    (Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume
  let S : (ℝ ∙ e)ᗮ × ℝ → (ℝ ∙ e)ᗮ × ℝ := fun z => (z.1, g z.1 + z.2)
  let E := Wiener.BoundaryTrace.graphSpatialEquiv e he
  let T : PParabolic.Space n → PParabolic.Space n := fun y => x.toVec + y
  have hS : MeasurePreserving S μ μ := Wiener.BoundaryTrace.graphShear_measurePreserving e hg
  have hT : MeasurePreserving T volume volume := measurePreserving_add_left volume x.toVec
  obtain ⟨c, hc, hE⟩ := Wiener.BoundaryTrace.graphSpatialEquiv_map_measure e he
  have heq : PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g = T ∘ E ∘ S := by
    funext z
    change (x + (z.1 : PParabolic.HilbertVec n) + (g z.1 + z.2) • e).toVec =
      (x + ((z.1 : PParabolic.HilbertVec n) + (g z.1 + z.2) • e)).toVec
    rw [add_assoc]
  have hmap : μ.map (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g) = c • volume := by
    calc
      _ = ((μ.map S).map E).map T := by
        rw [Measure.map_map hT.measurable E.continuous.measurable,
          Measure.map_map (hT.measurable.comp E.continuous.measurable) hS.measurable, heq]
        rfl
      _ = c • volume := by rw [hS.map_eq, hE, Measure.map_smul _ hT.measurable.aemeasurable, hT.map_eq]
  have hfm : Measurable (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g) := by
    rw [heq]
    exact hT.measurable.comp (E.continuous.measurable.comp hS.measurable)
  let B : Set (PParabolic.Space n) := {y |
    g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec y - x)) < inner ℝ e (PParabolic.HilbertVec.ofVec y - x)}
  have hcont : Continuous (fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec y - x) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.sub continuous_const
  have hinner : Continuous (fun y : PParabolic.Space n => inner ℝ e (PParabolic.HilbertVec.ofVec y - x)) :=
    continuous_const.inner hcont
  have hB : MeasurableSet B := (isOpen_lt
    (hg.continuous.comp (hcont.sub (hinner.smul continuous_const))) hinner).measurableSet
  have hpre : PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g ⁻¹' B = {z : (ℝ ∙ e)ᗮ × ℝ | 0 < z.2} := by
    ext z
    have hz : PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g z) - x =
        (z.1 : PParabolic.HilbertVec n) + (g z.1 + z.2) • e := by
      rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap, PParabolic.HilbertVec.ofVec_toVec]
      abel
    have hi := congrArg Prod.snd
      ((Wiener.BoundaryTrace.graphPlaneLineEquiv e he).symm_apply_apply (z.1, g z.1 + z.2))
    have hp := congrArg (fun w : (ℝ ∙ e)ᗮ × ℝ => (w.1 : PParabolic.HilbertVec n))
      ((Wiener.BoundaryTrace.graphPlaneLineEquiv e he).symm_apply_apply (z.1, g z.1 + z.2))
    change inner ℝ e ((z.1 : PParabolic.HilbertVec n) + (g z.1 + z.2) • e) = g z.1 + z.2 at hi
    change PParabolic.Analysis.Internal.tangentialPart e ((z.1 : PParabolic.HilbertVec n) + (g z.1 + z.2) • e) = z.1 at hp
    change g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g z) - x)) <
      inner ℝ e (PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g z) - x) ↔ 0 < z.2
    rw [hz, hp, hi]
    exact lt_add_iff_pos_right _
  refine ⟨c, hc, hmap, ?_⟩
  have hpos : (Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod
      (volume.restrict (Ioi (0 : ℝ))) = μ.restrict (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g ⁻¹' B) := by
    rw [hpre]
    have ht := Measure.prod_restrict (μ := (Measure.hausdorffMeasure
      (Module.finrank ℝ (ℝ ∙ e)ᗮ) : Measure (ℝ ∙ e)ᗮ)) (ν := (volume : Measure ℝ)) univ (Ioi 0)
    have hset : (univ : Set (ℝ ∙ e)ᗮ) ×ˢ Ioi (0 : ℝ) =
        {z : (ℝ ∙ e)ᗮ × ℝ | 0 < z.2} := by
      ext z
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi, Set.mem_ofPred_eq]
    rw [Measure.restrict_univ, hset] at ht
    exact ht
  rw [hpos, ← Measure.restrict_map (μ := μ) hfm hB, hmap, Measure.restrict_smul]


/-- A local chart yields a uniform pth-moment trace estimate from original data. -/
private theorem graphPatch_trace_moment {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {x : PParabolic.Space n} {r : ℝ} (_hr : 0 < r)
    {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    {K : ℝ≥0} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g) (_hg0 : g 0 = 0)
    (hchart : ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r →
      (y ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) <
        inner ℝ e (PParabolic.HilbertVec.ofVec (y - x)))) :
    ∃ A : ℝ, 0 < A ∧ ∀ (phi : PParabolic.Space n → ℝ)
      (_hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (_hc : HasCompactSupport phi),
      tsupport phi ⊆ {y | ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r} →
      (∫⁻ ξ : PParabolic.HilbertVec n, ‖phi ξ.toVec‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ≤
        ENNReal.ofReal A *
          ((∫⁻ y : PParabolic.Space n, ‖phi y‖ₑ ^ p.val ∂volume.restrict D) +
            ∫⁻ y : PParabolic.Space n, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val ∂volume.restrict D)  := by
  let d : ℝ := (n : ℝ) - 1
  have hd : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  let ν : Measure (ℝ ∙ e)ᗮ := Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)
  let η := ν.prod (volume.restrict (Ioi (0 : ℝ)))
  let L : ℝ≥0∞ := ((1 + K : ℝ≥0) : ℝ≥0∞) ^ d
  have hdim : (Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ) = d := by
    rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.finrank_normalPlane hn he, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  obtain ⟨c, hcpos, _hfull, hpositive⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap_map_measure (PParabolic.HilbertVec.ofVec x) e he hg
  let A : ℝ := (((1 + K : ℝ≥0) : ℝ) ^ d) * (c : ℝ) * p.val
  have hA : 0 < A := mul_pos
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by exact_mod_cast hcpos)) p.pos
  refine ⟨A, hA, ?_⟩
  intro phi hphi hc hs
  have rayMoment (u : (ℝ ∙ e)ᗮ) :
      ‖phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec‖ₑ ^ p.val ≤
        ENNReal.ofReal (p.val - 1) *
          (∫⁻ t in Ioi (0 : ℝ), ‖phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t))‖ₑ ^ p.val) +
        ∫⁻ t in Ioi (0 : ℝ), ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t))‖ₑ ^ p.val := by
    let a := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec
    let v := e.toVec
    let f : ℝ → ℝ := fun t => phi (a + t • v)
    have hv : v ≠ 0 := by
      intro hz
      have hzero : e = 0 := by
        apply (PParabolic.HilbertVec.continuousLinearEquivVec n).injective
        change v = (PParabolic.HilbertVec.continuousLinearEquivVec n) 0
        rwa [map_zero]
      rw [hzero, norm_zero] at he
      exact zero_ne_one he
    have hemb : Topology.IsClosedEmbedding (fun t : ℝ => a + t • v) :=
      (Homeomorph.addLeft a).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
    have hfc : HasCompactSupport f := hc.comp_isClosedEmbedding hemb
    have hfs : ContDiff ℝ 1 f := (hphi.of_le (by norm_num)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hd (t : ℝ) : deriv f t = fderiv ℝ phi (a + t • v) v := by
      simpa only [f, Function.comp_def, Pi.add_apply, id_eq, zero_add, one_smul] using
        (((hphi.differentiable (by simp)) (a + t • v)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const v))).deriv
    have hline (t : ℝ) : PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t) = a + t • v := by
      change (PParabolic.HilbertVec.ofVec x + (u : PParabolic.HilbertVec n) + (g u + t) • e).toVec =
        (PParabolic.HilbertVec.ofVec x + (u : PParabolic.HilbertVec n) + g u • e + t • e).toVec
      simp only [add_smul, add_assoc]
    have hpowers (b : ℝ) : ENNReal.ofReal (|b| ^ p.val) = ‖b‖ₑ ^ p.val := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg b) p.pos.le,
        ← Real.norm_eq_abs, ofReal_norm]
    have hfi : IntegrableOn (fun t => |f t| ^ p.val) (Ioi (0 : ℝ)) :=
      ((hfs.continuous.abs.rpow_const (fun _ => Or.inr p.pos.le)).integrable_of_hasCompactSupport
        (hfc.comp_left (g := fun b : ℝ => |b| ^ p.val)
          (by simp only [abs_zero, Real.zero_rpow p.pos.ne']))).integrableOn
    have hdi : IntegrableOn (fun t => |deriv f t| ^ p.val) (Ioi (0 : ℝ)) :=
      (((hfs.continuous_deriv le_rfl).abs.rpow_const (fun _ => Or.inr p.pos.le)).integrable_of_hasCompactSupport
        (hfc.deriv.comp_left (g := fun b : ℝ => |b| ^ p.val)
          (by simp only [abs_zero, Real.zero_rpow p.pos.ne']))).integrableOn
    have hflat := ENNReal.ofReal_le_ofReal (PParabolic.FunctionSpaces.Internal.flatTrace_ray p f hfs hfc)
    rw [ENNReal.ofReal_add (mul_nonneg (sub_pos.mpr p.one_lt).le
        (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)))
        (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)),
      ENNReal.ofReal_mul (sub_pos.mpr p.one_lt).le,
      ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ (fun _ => Real.rpow_nonneg (abs_nonneg _) _)),
      ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ (fun _ => Real.rpow_nonneg (abs_nonneg _) _))] at hflat
    simp only [hpowers] at hflat
    have h0 : f 0 = phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec := by simp only [f, zero_smul, add_zero, a]
    rw [h0] at hflat
    calc
      _ ≤ ENNReal.ofReal (p.val - 1) * (∫⁻ t in Ioi (0 : ℝ), ‖f t‖ₑ ^ p.val) +
          ∫⁻ t in Ioi (0 : ℝ), ‖deriv f t‖ₑ ^ p.val := hflat
      _ ≤ _ := by
        apply add_le_add
        · apply mul_le_mul' le_rfl
          apply lintegral_mono
          intro t
          change ‖f t‖ₑ ^ p.val ≤ ‖phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t))‖ₑ ^ p.val
          rw [hline]
        · apply lintegral_mono
          intro t
          apply ENNReal.rpow_le_rpow _ p.pos.le
          rw [hd, hline, PParabolic.FunctionSpaces.Internal.BoundaryTrace.smoothSpatialGradient_pairing]
          rw [← ofReal_norm, ← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          exact (show ‖inner ℝ (PParabolic.FunctionSpaces.smoothSpatialGradient phi (a + t • v)) e‖ ≤
            ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi (a + t • v)‖ from
              (norm_inner_le_norm _ e).trans_eq (by rw [he, mul_one]))
  let F : PParabolic.Space n → ℝ≥0∞ := fun y => ‖phi y‖ₑ ^ p.val
  let G : PParabolic.Space n → ℝ≥0∞ := fun y => ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val
  let V := ∫⁻ y in D, F y
  let W := ∫⁻ y in D, G y
  have hF : Measurable F := hphi.continuous.measurable.enorm.pow_const _
  have hgc : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient phi) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi (fun i => (hphi.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hG : Measurable G := hgc.measurable.enorm.pow_const _
  have hrayc : Continuous (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g) :=
    (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.comp
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).add
        ((((hg.continuous.comp continuous_subtype_val).comp continuous_fst).add
          continuous_snd).smul continuous_const))
  have hFm : Measurable (fun z : (ℝ ∙ e)ᗮ × ℝ => F (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g z)) :=
    hF.comp hrayc.measurable
  have hGm : Measurable (fun z : (ℝ ∙ e)ᗮ × ℝ => G (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g z)) :=
    hG.comp hrayc.measurable
  have hFsupport : Function.support F ⊆ tsupport phi := by
    intro y hy
    apply subset_tsupport phi
    intro hyzero
    exact hy (by simp only [F, hyzero, enorm_zero, ENNReal.zero_rpow_of_pos p.pos])
  have hGsupport : Function.support G ⊆ tsupport phi := by
    intro y hy
    apply support_fderiv_subset ℝ
    intro hdzero
    have hz : PParabolic.FunctionSpaces.smoothSpatialGradient phi y = 0 := by
      apply PiLp.ext
      intro i
      change (fderiv ℝ phi y) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
      rw [hdzero, zero_apply]
    exact hy (by simp only [G, hz, enorm_zero, ENNReal.zero_rpow_of_pos p.pos])
  let B : Set (PParabolic.Space n) := {y | g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec y - PParabolic.HilbertVec.ofVec x)) <
    inner ℝ e (PParabolic.HilbertVec.ofVec y - PParabolic.HilbertVec.ofVec x)}
  have hlocal : tsupport phi ∩ B ⊆ D := by
    intro y hy
    apply (hchart y (hs hy.1)).mpr
    have hyB : g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec y - PParabolic.HilbertVec.ofVec x)) <
        inner ℝ e (PParabolic.HilbertVec.ofVec y - PParabolic.HilbertVec.ofVec x) := hy.2
    have hz : PParabolic.HilbertVec.ofVec (y - x) = PParabolic.HilbertVec.ofVec y - PParabolic.HilbertVec.ofVec x :=
      (PParabolic.HilbertVec.ofVecL n).map_sub y x
    rwa [← hz] at hyB
  have hrestrict (J : PParabolic.Space n → ℝ≥0∞) (hJsupport : Function.support J ⊆ tsupport phi) :
      (∫⁻ y in B, J y) ≤ ∫⁻ y in D, J y := by
    calc
      _ = ∫⁻ y, J y ∂(volume.restrict B).restrict (tsupport phi) :=
        (setLIntegral_eq_of_support_subset hJsupport).symm
      _ ≤ _ := lintegral_mono' (by
        rw [Measure.restrict_restrict (isClosed_tsupport phi).measurableSet]
        exact Measure.restrict_mono hlocal le_rfl) le_rfl
  have hRv : (∫⁻ z, F (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g z) ∂η) ≤ (c : ℝ≥0∞) * V := by
    rw [← lintegral_map hF hrayc.measurable, hpositive, lintegral_smul_measure]
    change (c : ℝ≥0∞) * (∫⁻ y in B, F y) ≤ (c : ℝ≥0∞) * V
    exact mul_le_mul' le_rfl (hrestrict F hFsupport)
  have hRg : (∫⁻ z, G (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g z) ∂η) ≤ (c : ℝ≥0∞) * W := by
    rw [← lintegral_map hG hrayc.measurable, hpositive, lintegral_smul_measure]
    change (c : ℝ≥0∞) * (∫⁻ y in B, G y) ≤ (c : ℝ≥0∞) * W
    exact mul_le_mul' le_rfl (hrestrict G hGsupport)
  have hplane : (∫⁻ u : (ℝ ∙ e)ᗮ, F (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec ∂ν) ≤
      ENNReal.ofReal (p.val - 1) * (∫⁻ z, F (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g z) ∂η) +
        ∫⁻ z, G (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g z) ∂η := by
    calc
      _ ≤ (∫⁻ u : (ℝ ∙ e)ᗮ,
          (ENNReal.ofReal (p.val - 1) *
            (∫⁻ t in Ioi (0 : ℝ), F (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t))) +
            (∫⁻ t in Ioi (0 : ℝ), G (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t)))) ∂ν) :=
        lintegral_mono (fun u => rayMoment u)
      _ = _ := by
        rw [lintegral_add_right' _ hGm.aemeasurable.lintegral_prod_right',
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_prod _ hFm.aemeasurable, ← lintegral_prod _ hGm.aemeasurable]
  have hplaneBound : (∫⁻ u : (ℝ ∙ e)ᗮ, F (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec ∂ν) ≤
      ((c : ℝ≥0∞) * ENNReal.ofReal p.val) * (V + W) := by
    apply hplane.trans
    calc
      _ ≤ ENNReal.ofReal (p.val - 1) * ((c : ℝ≥0∞) * V) + (c : ℝ≥0∞) * W :=
        add_le_add (mul_le_mul' le_rfl hRv) hRg
      _ ≤ ENNReal.ofReal p.val * ((c : ℝ≥0∞) * V) +
          ENNReal.ofReal p.val * ((c : ℝ≥0∞) * W) := by
        apply add_le_add
        · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one)) le_rfl
        · exact le_mul_of_one_le_left' (by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal p.one_lt.le)
      _ = _ := by rw [mul_add]; ac_rfl
  let S : Set (PParabolic.HilbertVec n) := {ξ | ξ.toVec ∈ tsupport phi}
  have hS : MeasurableSet S :=
    ((isClosed_tsupport phi).preimage (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous).measurableSet
  have hsurface : (∫⁻ ξ : PParabolic.HilbertVec n, F ξ.toVec ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ≤
      L * ∫⁻ u : (ℝ ∙ e)ᗮ, F (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec ∂ν := by
    have hsupport : Function.support (fun ξ : PParabolic.HilbertVec n => F ξ.toVec) ⊆ S := by
      intro ξ hξ
      change ξ.toVec ∈ tsupport phi
      exact hFsupport hξ
    have hinc : S ∩ (PParabolic.HilbertVec.ofVec '' frontier D) ⊆ Set.range (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g) := by
      rintro _ ⟨hyS, y, hy, rfl⟩
      have hys : y ∈ tsupport phi := by
        change (PParabolic.HilbertVec.ofVec y).toVec ∈ tsupport phi at hyS
        rwa [PParabolic.HilbertVec.toVec_ofVec] at hyS
      exact Set.image_subset_range _ _
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.frontier_subset_graphMap_of_chart he hg hchart ⟨y, ⟨hy, hs hys⟩, rfl⟩)
    have hdom : (Measure.hausdorffMeasure d).restrict (Set.range (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g)) ≤
        L • ν.map (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g) := by
      dsimp only [L, ν]
      rw [hdim]
      exact graphMap_measure_le (PParabolic.HilbertVec.ofVec x) he hg hd
    have hboundaryDom : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D).restrict S ≤
        L • ν.map (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g) := by
      apply le_trans ?_ hdom
      rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure, Measure.restrict_restrict hS]
      exact Measure.restrict_mono hinc le_rfl
    have hFi : Measurable (fun ξ : PParabolic.HilbertVec n => F ξ.toVec) :=
      hF.comp (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.measurable
    calc
      _ = ∫⁻ ξ : PParabolic.HilbertVec n, F ξ.toVec ∂(PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D).restrict S :=
        (setLIntegral_eq_of_support_subset hsupport).symm
      _ ≤ ∫⁻ ξ : PParabolic.HilbertVec n, F ξ.toVec ∂(L • ν.map (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g)) :=
        lintegral_mono' hboundaryDom le_rfl
      _ = _ := by
        rw [lintegral_smul_measure]
        change L * (∫⁻ ξ : PParabolic.HilbertVec n, F ξ.toVec ∂ν.map (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g)) = _
        rw [lintegral_map hFi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.lipschitzWith_graphMap (PParabolic.HilbertVec.ofVec x) he hg).continuous.measurable]
  have hcoeff : L * ((c : ℝ≥0∞) * ENNReal.ofReal p.val) = ENNReal.ofReal A := by
    dsimp only [A, L]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hd,
      ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (NNReal.coe_nonneg _))]
  exact hsurface.trans ((mul_le_mul' le_rfl hplaneBound).trans_eq (by rw [← mul_assoc, hcoeff]))


/-- The true local boundary Lp bound, with its constant before every smooth test function. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphPatch_trace_estimate {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {x : PParabolic.Space n} {r : ℝ} (hr : 0 < r)
    {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    {K : ℝ≥0} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g) (hg0 : g 0 = 0)
    (hchart : ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r →
      (y ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) <
        inner ℝ e (PParabolic.HilbertVec.ofVec (y - x)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (phi : PParabolic.Space n → ℝ)
      (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hc : HasCompactSupport phi),
      tsupport phi ⊆ {y | ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r} →
      MemLp (fun ξ : PParabolic.HilbertVec n => phi ξ.toVec) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ∧
        (eLpNorm (fun ξ : PParabolic.HilbertVec n => phi ξ.toVec) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal ≤
          C * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hc‖  := by
  obtain ⟨A, hA, hmoment⟩ := Wiener.BoundaryTrace.graphPatch_trace_moment hn p hr he hg hg0 hchart
  refine ⟨A ^ (1 / p.val), Real.rpow_pos_of_pos hA _, ?_⟩
  intro phi hphi hc hs
  have hq0 : p.q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hqtop : p.q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hv : MemLp phi p.q (volume.restrict D) :=
    (hphi.continuous.memLp_of_hasCompactSupport (μ := (volume : Measure (PParabolic.Space n))) hc).restrict D
  have hgrad := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hphi hc
  let V := ∫⁻ y : PParabolic.Space n, ‖phi y‖ₑ ^ p.val ∂volume.restrict D
  let G := ∫⁻ y : PParabolic.Space n, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val ∂volume.restrict D
  let B := ∫⁻ ξ : PParabolic.HilbertVec n, ‖phi ξ.toVec‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D
  have hV : V < ⊤ := by
    simpa only [V, p.q_toReal] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq0 hqtop hv.eLpNorm_lt_top
  have hG : G < ⊤ := by
    simpa only [G, p.q_toReal] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq0 hqtop hgrad.eLpNorm_lt_top
  have hsum : V + G < ⊤ := ENNReal.add_lt_top.mpr ⟨hV, hG⟩
  have hbound : B ≤ ENNReal.ofReal A * (V + G) := hmoment phi hphi hc hs
  have hbudget : ENNReal.ofReal A * (V + G) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum
  have hb : MemLp (fun ξ : PParabolic.HilbertVec n => phi ξ.toVec) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) := by
    have hm : AEStronglyMeasurable (fun ξ : PParabolic.HilbertVec n => phi ξ.toVec)
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) :=
      (hphi.continuous.comp (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous).aestronglyMeasurable
    apply (memLp_iff_lintegral_rpow_eNorm_lt_top hq0 hqtop hm).2
    simpa only [p.q_toReal] using hbound.trans_lt hbudget
  refine ⟨hb, ?_⟩
  have hVeq : V = eLpNorm phi p.q (volume.restrict D) ^ p.val := by
    rw [eLpNorm_eq_eLpNorm' hq0 hqtop hv.aestronglyMeasurable, p.q_toReal]
    exact lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos
  have hGeq : G = eLpNorm (PParabolic.FunctionSpaces.smoothSpatialGradient phi) p.q (volume.restrict D) ^ p.val := by
    rw [eLpNorm_eq_eLpNorm' hq0 hqtop hgrad.aestronglyMeasurable, p.q_toReal]
    exact lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos
  have hnorm : (V + G).toReal ^ (1 / p.val) = ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hc‖ := by
    rw [PParabolic.FunctionSpaces.SobolevLpPair.Internal.norm_eq]
    change (V + G).toReal ^ (1 / p.val) =
      ((‖hv.toLp phi‖ ^ p.val + ‖hgrad.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient phi)‖ ^ p.val) ^ (1 / p.val))
    rw [ENNReal.toReal_add hV.ne hG.ne, hVeq, hGeq,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, Lp.norm_toLp, Lp.norm_toLp]
  have hreal : B.toReal ≤ A * (V + G).toReal := by
    have h := ENNReal.toReal_mono hbudget.ne hbound
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.le] using h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hb.aestronglyMeasurable, p.q_toReal,
    ← ENNReal.toReal_rpow]
  calc
    B.toReal ^ (1 / p.val) ≤ (A * (V + G).toReal) ^ (1 / p.val) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (one_div_nonneg.mpr p.pos.le)
    _ = A ^ (1 / p.val) * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hc‖ := by
      rw [Real.mul_rpow hA.le ENNReal.toReal_nonneg, hnorm]

end Wiener.BoundaryTrace
end
