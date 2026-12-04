/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.SourceStep
public import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
public import PParabolic.Regularity.Singular.Reception.BeforeSource
public import PParabolic.Obstacle.Penalty.RadialBoundaryCap
public import PParabolic.Obstacle.Penalty.RadialBoundaryCapAEComparison
public import PParabolic.Obstacle.Penalty.RadialBoundaryCapSpatialComparison
public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Obstacle.Penalty.RadialBoundaryCapOverlap
import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Regularity.Power.JointCutoff
import PParabolic.Regularity.Power.BallCaccioppoli
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
import PParabolic.Obstacle.Penalty.Existence
import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
import PParabolic.Equation.Weak.Testing.NonnegativeDensity
import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import PParabolic.Regularity.Singular.Mass.Cutoffs
import PParabolic.Analysis.Standard.Measure
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Evolution Filter Metric
open scoped ENNReal Topology NNReal
namespace Wiener.Evolution.Penalty
open Filter Wiener.Replacement
open Wiener.Replacement.Order

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.average_translate_le_of_ae {n : ℕ} (g : PParabolic.Space n → ℝ)
    (hg : Integrable g volume) (x q : PParabolic.Space n) (r c : ℝ) (hr : 0 < r)
    {s : Set (PParabolic.Space n)}
    (hsub : closedBall x r ⊆ s)
    (hbound : ∀ᵐ z ∂volume.restrict s, |g (z+q)-g z| ≤ c) :
    ⨍ z in closedBall (x+q) r, g z ≤ (⨍ z in closedBall x r, g z) + c := by
  let Q : PParabolic.Space n ≃ᵢ PParabolic.Space n := IsometryEquiv.addRight q
  have hQ : ∀ z, Q z = z+q := fun z => rfl
  have hpres : MeasurePreserving (fun z : PParabolic.Space n => z+q) volume volume :=
    measurePreserving_add_right volume q
  have hcomp : Integrable (fun z : PParabolic.Space n => g (z+q)) volume :=
    (hpres.integrable_comp_emb Q.toHomeomorph.measurableEmbedding).2 hg
  have horder : ∀ᵐ z ∂volume.restrict (closedBall x r), g (z+q) ≤ g z+c := by
    filter_upwards [hbound.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))] with z hz
    linarith [abs_le.mp hz]
  have hfinite : volume (closedBall x r) < ⊤ := (isCompact_closedBall x r).measure_lt_top
  have hci : IntegrableOn (fun _ : PParabolic.Space n => c) (closedBall x r) volume :=
    integrableOn_const hfinite.ne
  have hI : (∫ z in closedBall x r, g (z+q)) ≤
      (∫ z in closedBall x r, g z) + c*(volume (closedBall x r)).toReal := by
    calc
      _ ≤ ∫ z in closedBall x r, g z + c :=
        integral_mono_ae hcomp.integrableOn (hg.integrableOn.add hci) horder
      _ = (∫ z in closedBall x r, g z) + c*(volume (closedBall x r)).toReal := by
        rw [integral_add hg.integrableOn hci]
        simp only [Measure.real, smul_eq_mul, integral_const]
        rw [Measure.restrict_apply_univ]
        ring
  have hpre : Q ⁻¹' closedBall (x+q) r = closedBall x r := by
    rw [← hQ x, Q.isometry.preimage_closedBall]
  have hchange := hpres.setIntegral_preimage_emb Q.toHomeomorph.measurableEmbedding
    g (closedBall (x+q) r)
  have hpreFun : (fun z : PParabolic.Space n => z+q) ⁻¹' closedBall (x+q) r = closedBall x r := by
    ext z
    simp [mem_closedBall]
  rw [hpreFun] at hchange
  have hmeasure := hpres.measure_preimage
    (measurableSet_closedBall (x := x+q) (ε := r)).nullMeasurableSet
  rw [hpreFun] at hmeasure
  simp only [setAverage_eq, smul_eq_mul, Measure.real]
  rw [← hchange, ← hmeasure]
  have hinv : 0 ≤ ((volume (closedBall x r)).toReal)⁻¹ :=
    inv_nonneg.mpr ENNReal.toReal_nonneg
  calc
    ((volume (closedBall x r)).toReal)⁻¹ * (∫ z in closedBall x r, g (z+q))
        ≤ ((volume (closedBall x r)).toReal)⁻¹ *
          ((∫ z in closedBall x r, g z) + c*(volume (closedBall x r)).toReal) :=
      mul_le_mul_of_nonneg_left hI hinv
    _ = ((volume (closedBall x r)).toReal)⁻¹ * (∫ z in closedBall x r, g z) + c := by
      have hball : volume (ball x r) ≠ 0 :=
        (isOpen_ball.measure_pos volume ⟨x, mem_ball_self hr⟩).ne'
      have hvol0 : volume (closedBall x r) ≠ 0 := by
        intro hz
        exact hball (measure_mono_null ball_subset_closedBall hz)
      have hvol : (volume (closedBall x r)).toReal ≠ 0 :=
        (ENNReal.toReal_pos hvol0 hfinite.ne).ne'
      field_simp [hvol]

private theorem spatialLength_continuous {n : ℕ} :
    Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
  convert (PParabolic.HilbertVec.ofVecL n).continuous.norm using 1
  funext x
  exact PParabolic.Analysis.spatialLength_eq_norm x

private theorem continuous_representative_of_ae_translations {n : ℕ}
    (g : PParabolic.Space n → ℝ) (hg : Integrable g volume)
    (L : ℝ) (hL : 0 ≤ L) (B : PParabolic.Space n → ℝ) (hB : Continuous B)
    (hgb : ∀ x, 0 ≤ g x ∧ g x ≤ B x)
    (hshift : ∀ q : PParabolic.Space n, ∀ᵐ x ∂volume,
      |g (x+q)-g x| ≤ L * PParabolic.spatialLength q) :
    ∃ f : PParabolic.Space n → ℝ, Continuous f ∧ f =ᵐ[volume] g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ B x) ∧
      ∀ x y, |f x-f y| ≤ L * PParabolic.spatialLength (x-y) := by
  let S : Set (PParabolic.Space n) := {x | Tendsto
    (fun r : ℝ => ⨍ y in closedBall x r, g y) (𝓝[>] 0) (𝓝 (g x))}
  have hS : ∀ᵐ x ∂volume, x ∈ S := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hg.locallyIntegrable 0]
      with x hx
    exact hx (fun _ => x) (fun r : ℝ => r) tendsto_id
      (Eventually.of_forall fun _ => by simp only [zero_mul, mem_closedBall, dist_self, le_refl])
  have hd : DenseRange (fun x : S => (x : PParabolic.Space n)) := by
    have hden : Dense S := Measure.dense_of_ae hS
    change Dense (range (fun x : S => (x : PParabolic.Space n)))
    have he : range (fun x : S => (x : PParabolic.Space n)) = S := by
      ext x
      exact ⟨fun ⟨y,hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
    rw [he]
    exact hden
  have hone (x y : S) : g y ≤ g x + L * PParabolic.spatialLength (y.val-x.val) := by
    have havg : ∀ᶠ r : ℝ in 𝓝[>] 0,
        (⨍ z in closedBall y.val r, g z) ≤
          (⨍ z in closedBall x.val r, g z) + L * PParabolic.spatialLength (y.val-x.val) := by
      filter_upwards [eventually_mem_nhdsWithin] with r hr
      have h := PParabolic.Obstacle.Internal.Evolution.Penalty.average_translate_le_of_ae g hg x.val (y.val-x.val) r
        (L * PParabolic.spatialLength (y.val-x.val)) hr
        (s := univ) (subset_univ _) (by simpa only [Measure.restrict_univ] using hshift (y.val-x.val))
      simpa only [add_sub_cancel] using h
    exact le_of_tendsto_of_tendsto y.property (x.property.add_const _) havg
  have hpair (x y : S) : |g x-g y| ≤ L * PParabolic.spatialLength (x.val-y.val) := by
    have hs : PParabolic.spatialLength (y.val-x.val) = PParabolic.spatialLength (x.val-y.val) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
      change ‖PParabolic.HilbertVec.ofVecL n (y.val-x.val)‖ =
        ‖PParabolic.HilbertVec.ofVecL n (x.val-y.val)‖
      rw [map_sub,map_sub]
      exact norm_sub_rev _ _
    have hxy := hone x y
    have hyx := hone y x
    rw [hs] at hxy
    exact abs_le.mpr ⟨by linarith only [hxy], by linarith only [hyx]⟩
  let K : ℝ≥0 := ⟨L * ‖PParabolic.HilbertVec.ofVecL n‖,
    mul_nonneg hL (norm_nonneg _)⟩
  have hlip : LipschitzWith K (fun x : S => g x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hnorm : PParabolic.spatialLength (x.val-y.val) ≤
        ‖PParabolic.HilbertVec.ofVecL n‖ * dist x y := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact (PParabolic.HilbertVec.ofVecL n).le_opNorm (x.val-y.val)
    change |g x-g y| ≤ (L * ‖PParabolic.HilbertVec.ofVecL n‖) * dist x y
    exact (hpair x y).trans (by nlinarith only [mul_le_mul_of_nonneg_left hnorm hL])
  have hi : IsUniformInducing (fun x : S => (x : PParabolic.Space n)) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  let f := (hi.isDenseInducing hd).extend (fun x : S => g x)
  have hf : Continuous f :=
    (uniformContinuous_uniformly_extend hi hd hlip.uniformContinuous).continuous
  have heq (x : S) : f x.val = g x :=
    uniformly_extend_of_ind hi hd hlip.uniformContinuous x
  refine ⟨f,hf,hS.mono (fun x hx => heq ⟨x,hx⟩),?_,?_⟩
  · intro x
    exact hd.induction_on x ((isClosed_le continuous_const hf).inter (isClosed_le hf hB))
      (fun y => by rw [heq]; exact hgb y)
  · intro x y
    exact hd.induction_on₂
      (isClosed_le ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs
        (continuous_const.mul (spatialLength_continuous.comp (continuous_fst.sub continuous_snd))))
      (fun x y => by rw [heq,heq]; exact hpair x y) x y

private theorem spatialLength_triangle {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength y ≤ PParabolic.spatialLength x + PParabolic.spatialLength (x-y) := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm,
    PParabolic.Analysis.spatialLength_eq_norm]
  have hh := norm_sub_le (PParabolic.HilbertVec.ofVecL n x)
    (PParabolic.HilbertVec.ofVecL n (x-y))
  rw [← map_sub] at hh
  simpa only [sub_sub_cancel, PParabolic.HilbertVec.ofVecL_apply] using hh

private theorem global_ae_translations_of_cap {n : ℕ}
    (g : PParabolic.Space n → ℝ) (R L LF : ℝ) (hLF : 0 ≤ LF) (hFL : LF ≤ L)
    (hgb : ∀ x, 0 ≤ g x ∧ g x ≤ LF * max (R-PParabolic.spatialLength x) 0)
    (hshift : ∀ q : PParabolic.Space n, ∀ᵐ x ∂volume.restrict
      (PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)),
      |g (x+q)-g x| ≤ L * PParabolic.spatialLength q) :
    ∀ q : PParabolic.Space n, ∀ᵐ x ∂volume,
      |g (x+q)-g x| ≤ L * PParabolic.spatialLength q := by
  have hz (x : PParabolic.Space n) (hx : R ≤ PParabolic.spatialLength x) : g x = 0 := by
    have hb := (hgb x).2
    rw [max_eq_right (sub_nonpos.mpr hx), mul_zero] at hb
    exact le_antisymm hb (hgb x).1
  have hcross (x y : PParabolic.Space n) (hy : R ≤ PParabolic.spatialLength y) :
      |g x-g y| ≤ L * PParabolic.spatialLength (x-y) := by
    rw [hz y hy, sub_zero, abs_of_nonneg (hgb x).1]
    have hm : max (R-PParabolic.spatialLength x) 0 ≤ PParabolic.spatialLength (x-y) := by
      apply max_le
      · linarith only [spatialLength_triangle x y, hy]
      · exact Real.sqrt_nonneg _
    exact (hgb x).2.trans ((mul_le_mul_of_nonneg_left hm hLF).trans
      (mul_le_mul_of_nonneg_right hFL (Real.sqrt_nonneg _)))
  intro q
  have hU : MeasurableSet (PParabolic.euclideanBall R ∩
      ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)) :=
    ((PParabolic.Analysis.isOpen_euclideanBall R).inter
      ((PParabolic.Analysis.isOpen_euclideanBall R).preimage (continuous_id.add continuous_const))).measurableSet
  filter_upwards [(ae_restrict_iff' hU).mp (hshift q)] with x hx
  by_cases hxd : x ∈ PParabolic.euclideanBall R
  · by_cases hxqd : x+q ∈ PParabolic.euclideanBall R
    · exact hx ⟨hxd,hxqd⟩
    · have h := hcross x (x+q) (le_of_not_gt hxqd)
      have hl : PParabolic.spatialLength (x-(x+q)) = PParabolic.spatialLength q := by
        rw [show x-(x+q) = -q by abel, PParabolic.Analysis.spatialLength_eq_norm,
          PParabolic.Analysis.spatialLength_eq_norm]
        change ‖PParabolic.HilbertVec.ofVecL n (-q)‖ = ‖PParabolic.HilbertVec.ofVecL n q‖
        rw [map_neg,norm_neg]
      simpa only [abs_sub_comm,hl] using h
  · have h := hcross (x+q) x (le_of_not_gt hxd)
    simpa only [add_sub_cancel_left] using h

private theorem representative_of_overlap_ae {n : ℕ}
    (v : PParabolic.Space n → ℝ) (R a L LF : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hLF : 0 ≤ LF) (hFL : LF ≤ L)
    (hv : IntegrableOn v (PParabolic.euclideanBall R) volume)
    (hb : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ v x ∧ v x ≤ a ∧ v x ≤ LF * (R-PParabolic.spatialLength x))
    (hshift : ∀ q : PParabolic.Space n, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
      (PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)),
      |v (x+q)-v x| ≤ L * PParabolic.spatialLength q) :
    ∃ f : PParabolic.Space n → ℝ, Continuous f ∧
      (f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] v) ∧
      (∀ x, R ≤ PParabolic.spatialLength x → f x = 0) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ a) ∧
      ∀ x y, |f x-f y| ≤ L * PParabolic.spatialLength (x-y) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let H : PParabolic.Space n → ℝ := fun x => min a (LF * max (R-PParabolic.spatialLength x) 0)
  let h : PParabolic.Space n → ℝ := D.indicator v
  let g : PParabolic.Space n → ℝ := fun x => max 0 (min (h x) (H x))
  have ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  have hH : Continuous H :=
    continuous_const.min (continuous_const.mul
      ((continuous_const.sub spatialLength_continuous).max continuous_const))
  have hH0 (x) : 0 ≤ H x := le_min ha (mul_nonneg hLF (le_max_right _ _))
  have hgb (x) : 0 ≤ g x ∧ g x ≤ H x :=
    ⟨le_max_left _ _, max_le (hH0 x) (min_le_right _ _)⟩
  have hgh : g =ᵐ[volume] h := by
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hb] with x hx
    by_cases hxD : x ∈ D
    · have hxb := hx hxD
      have hxR : PParabolic.spatialLength x < R := hxD
      have hHH : v x ≤ H x := by
        dsimp only [H]
        rw [max_eq_left (by linarith only [hxR])]
        exact le_min hxb.2.1 hxb.2.2
      simp only [g,h,indicator_of_mem hxD,min_eq_left hHH,max_eq_right hxb.1]
    · simp only [g,h,indicator_of_notMem hxD,min_eq_left (hH0 x),max_self]
  have hg : Integrable g volume :=
    ((integrable_indicator_iff ho.measurableSet).mpr hv).congr hgh.symm
  have hgv : g =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v := by
    filter_upwards [ae_restrict_of_ae hgh, ae_restrict_mem ho.measurableSet] with x hx hxD
    rw [hx]
    exact indicator_of_mem hxD v
  have hgs (q : PParabolic.Space n) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
      (D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)),
      |g (x+q)-g x| ≤ L * PParabolic.spatialLength q := by
    have hq := (measurePreserving_add_right (volume : Measure (PParabolic.Space n)) q).quasiMeasurePreserving.ae_eq hgh
    have hU : MeasurableSet (D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)) :=
      (ho.inter (ho.preimage (continuous_id.add continuous_const))).measurableSet
    filter_upwards [ae_restrict_of_ae hgh, ae_restrict_of_ae hq, hshift q,
      ae_restrict_mem hU] with x hx hxq hxshift hxU
    change g (x+q) = h (x+q) at hxq
    rw [hxq,hx]
    change |D.indicator v (x+q)-D.indicator v x| ≤ _
    rw [indicator_of_mem (show x+q ∈ D from hxU.2) v, indicator_of_mem hxU.1 v]
    exact hxshift
  have hgcap (x) : 0 ≤ g x ∧ g x ≤ LF * max (R-PParabolic.spatialLength x) 0 :=
    ⟨(hgb x).1, (hgb x).2.trans (min_le_right _ _)⟩
  have hgshift := global_ae_translations_of_cap g R L LF hLF hFL hgcap hgs
  obtain ⟨f,hf,hfg,hfb,hflip⟩ :=
    continuous_representative_of_ae_translations g hg L hL H hH hgb hgshift
  have hfgr : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] g := ae_restrict_of_ae hfg
  refine ⟨f,hf,hfgr.trans hgv,?_,?_,hflip⟩
  · intro x hx
    have hHx : H x = 0 := by
      dsimp only [H]
      rw [max_eq_right (sub_nonpos.mpr hx),mul_zero,min_eq_right ha]
    exact le_antisymm ((hfb x).2.trans_eq hHx) (hfb x).1
  · intro x
    exact ⟨(hfb x).1,(hfb x).2.trans (min_le_left _ _)⟩

private theorem smoothObstacleCapSlope_nonneg {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) :
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R := by
  obtain ⟨_, _, _, _, _, hderivC, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  obtain ⟨C,_,hC⟩ := hderivC
  have hb : BddAbove ((fun s => |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s|) '' Icc r R) := by
    refine ⟨C,?_⟩
    rintro y ⟨s,hs,rfl⟩
    exact hC s hs
  change 0 ≤ sSup ((fun s => |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s|) '' Icc r R)
  exact (abs_nonneg _).trans (le_csSup hb ⟨r,⟨le_rfl,hrR.le⟩,rfl⟩)

/-- Spatial translation comparison and the global zero extension, on every slice.
The intersection comparison domain is B_R ∩ {x | x+q ∈ B_R}; no smaller ball is used. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_spatial_translations {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ ∧
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R ∧
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∃ f : PParabolic.Space n → ℝ,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), f x = u t x) ∧
      (∀ x, R ≤ PParabolic.spatialLength x → f x = 0) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ a) ∧
      (∀ x q : PParabolic.Space n, x ∈ PParabolic.euclideanBall R → x + q ∈ PParabolic.euclideanBall R →
        |f (x + q) - f x| ≤
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
            PParabolic.spatialLength q) ∧
      (∀ x y : PParabolic.Space n, |f x - f y| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength (x - y)) := by
  have _hN : 1 ≤ N := hN
  have hLψ : 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ :=
    (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope_nonneg_and_bound ψ hψ hcψ).1
  have hLF : 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R :=
    Wiener.Evolution.Penalty.smoothObstacleCapSlope_nonneg hn p a r R ha hr hrR
  refine ⟨hLψ,hLF,?_⟩
  intro t
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let L := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
  let LF := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  have hgb : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T ((N:ℝ)*a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction N a ha ψ hψ.continuous hψbounds
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    rw [hx]
    exact ⟨le_rfl,ha⟩
  have hg0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 0 := by
    filter_upwards with y
    unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
    exact mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _)
  have hga : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 a ≤ 0 := by
    filter_upwards with y
    unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
    rw [max_eq_left ha, max_eq_right (by linarith only [(hψbounds (y.1,y.2.val)).2])]
    simp only [mul_zero,le_rfl]
  have hinterval := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant
    (hp := hp) (hbt := hbt) (hg := hgb) hu hi hg0 hga
  have hcap := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_le_boundary_cap_ae hn p a r R b T ha hr hrR hbt hp
    ψ hsψ hψbounds N u hu
  have hb : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ u t x ∧ u t x ≤ a ∧ u t x ≤ LF * (R-PParabolic.spatialLength x) := by
    filter_upwards [hinterval t,hcap t,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet]
      with x hx hc hxD
    exact ⟨hx.1,hx.2,hc.trans (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap_linear_shell_bound hn p a r R ha hr hrR x hxD.le)⟩
  have hshift (q : PParabolic.Space n) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure
      (D ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' D)),
      |u t (x+q)-u t x| ≤ L * PParabolic.spatialLength q :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_spatial_overlap_abs_le hn p a r R b T ha hr hrR hbt hp
      ψ hψ hcψ hsψ hψbounds N u hu q t
  obtain ⟨f,_hf,hfv,hfz,hfb,hflip⟩ := Wiener.Evolution.Penalty.representative_of_overlap_ae
    (fun x => u t x) R a L LF ha (add_nonneg hLψ hLF) hLF
    (by dsimp [L,LF]; linarith only [hLψ])
    ((Lp.memLp (u t)).integrable (by norm_num)) hb hshift
  refine ⟨f,hfv,hfz,hfb,?_,hflip⟩
  intro x q _hx _hxq
  simpa only [add_sub_cancel_left] using hflip (x+q) x


private theorem continuous_of_physical_lipschitz {n : ℕ}
    (f : PParabolic.Space n → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ x y, |f x-f y| ≤ L * PParabolic.spatialLength (x-y)) : Continuous f := by
  let K : ℝ≥0 := ⟨L * ‖PParabolic.HilbertVec.ofVecL n‖, mul_nonneg hL (norm_nonneg _)⟩
  have hlip : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hn : PParabolic.spatialLength (x-y) ≤ ‖PParabolic.HilbertVec.ofVecL n‖ * dist x y := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact (PParabolic.HilbertVec.ofVecL n).le_opNorm (x-y)
    change |f x-f y| ≤ (L * ‖PParabolic.HilbertVec.ofVecL n‖) * dist x y
    exact (hf x y).trans (by nlinarith only [mul_le_mul_of_nonneg_left hn hL])
  exact hlip.continuous

private theorem continuous_abs_sub_le_of_ae_open {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (f g : PParabolic.Space n → ℝ)
    (hf : Continuous f) (hg : Continuous g) (c : ℝ)
    (h : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |f x-g x| ≤ c) :
    ∀ x ∈ D, |f x-g x| ≤ c := by
  have he : (fun x => max (|f x-g x|-c) 0) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => 0) := by
    filter_upwards [h] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)
  have hp := Measure.eqOn_open_of_ae_eq he ho
    ((((hf.sub hg).abs.sub continuous_const).max continuous_const).continuousOn)
    continuousOn_const
  intro x hx
  have hmax := le_max_left (|f x-g x|-c) 0
  have hp0 : max (|f x-g x|-c) 0 = 0 := hp hx
  rw [hp0] at hmax
  linarith only [hmax]

private theorem continuous_joint_of_physical_bound {n : ℕ} {b T : ℝ}
    (F : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hF : ∀ s t x y, |F t x-F s y| ≤
      L * PParabolic.spatialLength (x-y) + M * |t.val-s.val|) :
    Continuous (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b T => F z.2 z.1) := by
  let K : ℝ≥0 := ⟨L * ‖PParabolic.HilbertVec.ofVecL n‖ + M,
    add_nonneg (mul_nonneg hL (norm_nonneg _)) hM⟩
  have hlip : LipschitzWith K (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b T => F z.2 z.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    have hsp : PParabolic.spatialLength (z.1-w.1) ≤ ‖PParabolic.HilbertVec.ofVecL n‖ * dist z w := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      have hh := (PParabolic.HilbertVec.ofVecL n).le_opNorm (z.1-w.1)
      have hd : dist z.1 w.1 ≤ dist z w := by
        change dist z.1 w.1 ≤ max (dist z.1 w.1) (dist z.2 w.2)
        exact le_max_left _ _
      change ‖PParabolic.HilbertVec.ofVecL n (z.1-w.1)‖ ≤ _
      exact hh.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    have htime : |z.2.val-w.2.val| ≤ dist z w := by
      change dist z.2 w.2 ≤ max (dist z.1 w.1) (dist z.2 w.2)
      exact le_max_right _ _
    have hs := mul_le_mul_of_nonneg_left hsp hL
    have ht := mul_le_mul_of_nonneg_left htime hM
    change |F z.2 z.1-F w.2 w.1| ≤ (L * ‖PParabolic.HilbertVec.ofVecL n‖+M) * dist z w
    nlinarith only [hF w.2 z.2 z.1 w.1,hs,ht]
  exact hlip.continuous

/-- Actual penalty solution, joint representative, original full closed cylinder.
The same U represents EVERY closed H slice, not merely almost every time. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_joint_lipschitz_representative {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        U (x, t.val) = u t x) ∧
      (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → U (x, t) = 0) ∧
      (∀ x, U (x, b) = 0) ∧
      (∀ t ∈ Icc b T, ∀ x, 0 ≤ U (x, t) ∧ U (x, t) ≤ a) ∧
      (∀ t ∈ Icc b T, ∀ x q : PParabolic.Space n,
        x ∈ PParabolic.euclideanBall R → x + q ∈ PParabolic.euclideanBall R →
        |U (x + q, t) - U (x, t)| ≤
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
            PParabolic.spatialLength q) ∧
      (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x : PParabolic.Space n,
        |U (x, t) - U (x, s)| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t - s|) ∧
      (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
        |U (x, t) - U (y, s)| ≤
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
            PParabolic.spatialLength (x - y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t - s|) := by
  classical
  obtain ⟨hLψ,hLF,hsp⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_spatial_translations hn p a r R b T
    ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds N hN u hu
  choose F hAE hzero hbound hshift hLip using hsp
  obtain ⟨hLt,_hstrip,hTime⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_time_translations hn p a r R b T
    ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds N hN u hu
  let L := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
  let M := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ
  have hL : 0 ≤ L := add_nonneg hLψ hLF
  have hM : 0 ≤ M := hLt
  have hcont (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : Continuous (F t) :=
    Wiener.Evolution.Penalty.continuous_of_physical_lipschitz (F t) L hL (hLip t)
  have htime (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n) :
      |F t x-F s x| ≤ M * |t.val-s.val| := by
    by_cases hx : x ∈ PParabolic.euclideanBall R
    · apply Wiener.Evolution.Penalty.continuous_abs_sub_le_of_ae_open (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
        (F t) (F s) (hcont t) (hcont s) (M * |t.val-s.val|) _ x hx
      filter_upwards [hAE t,hAE s,hTime s t] with y hyt hys hy
      rw [hyt,hys]
      exact hy
    · rw [hzero t x (le_of_not_gt hx),hzero s x (le_of_not_gt hx),sub_self,abs_zero]
      exact mul_nonneg hM (abs_nonneg _)
  have hjoint (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x y : PParabolic.Space n) :
      |F t x-F s y| ≤ L * PParabolic.spatialLength (x-y) + M * |t.val-s.val| := by
    exact (abs_sub_le (F t x) (F t y) (F s y)).trans
      (add_le_add (hLip t x y) (htime s t y))
  have hFzero (x : PParabolic.Space n) : F (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x = 0 := by
    by_cases hx : x ∈ PParabolic.euclideanBall R
    · have hae : F (PParabolic.FunctionSpaces.Evolution.initialTime hbt) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (fun _ => 0) := by
        filter_upwards [hAE (PParabolic.FunctionSpaces.Evolution.initialTime hbt),Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))]
          with y hy h0
        rw [hy,hu.1]
        simpa only [Pi.zero_apply] using h0
      exact Measure.eqOn_open_of_ae_eq hae (PParabolic.Analysis.isOpen_euclideanBall R)
        (hcont _).continuousOn continuousOn_const hx
    · exact hzero _ x (le_of_not_gt hx)
  let U : PParabolic.Space n × ℝ → ℝ := fun z => F (projIcc b T hbt.le z.2) z.1
  have hU (x : PParabolic.Space n) (t : ℝ) (ht : t ∈ Icc b T) :
      U (x,t) = F ⟨t,ht⟩ x := by
    simp only [U,projIcc_of_mem hbt.le ht]
  have hUc : Continuous U :=
    (Wiener.Evolution.Penalty.continuous_joint_of_physical_bound F L M hL hM hjoint).comp
      (continuous_fst.prodMk ((continuous_projIcc (h := hbt.le)).comp continuous_snd))
  refine ⟨U,hUc.continuousOn,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    filter_upwards [hAE t] with x hx
    rw [hU x t.val t.property]
    exact hx
  · intro t ht x hx
    rw [hU x t ht]
    exact hzero ⟨t,ht⟩ x hx
  · intro x
    change F (projIcc b T hbt.le b) x = 0
    rw [projIcc_of_mem hbt.le (show b ∈ Icc b T from ⟨le_rfl,hbt.le⟩)]
    exact hFzero x
  · intro t ht x
    rw [hU x t ht]
    exact hbound ⟨t,ht⟩ x
  · intro t ht x q hx hxq
    rw [hU (x+q) t ht,hU x t ht]
    exact hshift ⟨t,ht⟩ x q hx hxq
  · intro s hs t ht x
    rw [hU x t ht,hU x s hs]
    exact htime ⟨s,hs⟩ ⟨t,ht⟩ x
  · intro s hs t ht x y
    rw [hU x t ht,hU y s hs]
    exact hjoint ⟨s,hs⟩ ⟨t,ht⟩ x y


end Wiener.Evolution.Penalty
end
