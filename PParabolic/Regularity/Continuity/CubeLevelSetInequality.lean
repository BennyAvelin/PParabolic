/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import PParabolic.Analysis.SmoothCompactCutoff
namespace Wiener
end Wiener


public section
noncomputable section
open MeasureTheory Set
namespace Wiener

/-- Segment change of variables on any measurable convex set. -/
private theorem convex_segment_second_half_le {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : MeasurableSet D) (hconv : Convex ℝ D) {G : PParabolic.Space n → ℝ}
    (hG : IntegrableOn G D) (hGn : ∀ z ∈ D, 0 ≤ G z)
    (x : PParabolic.Space n) (hx : x ∈ D) {t : ℝ} (ht : t ∈ Icc ((1:ℝ)/2) 1) :
    (∫ y in D, G (AffineMap.lineMap x y t)) ≤
      (2:ℝ)^n * ∫ z in D, G z := by
  have hext : Integrable (D.indicator G) volume := (integrable_indicator_iff hD).mpr hG
  have hn : ∀ z, 0 ≤ D.indicator G z := by
    intro z
    by_cases hz : z ∈ D
    · simpa only [Set.indicator_of_mem hz] using hGn z hz
    · simp only [Set.indicator_of_notMem hz, le_refl]
  have hh := PParabolic.FunctionSpaces.Internal.setIntegral_affine_smul_le_two_pow hext hn D ((1-t) • x) ht.1
  have heq : (∫ y in D, G (AffineMap.lineMap x y t)) =
      ∫ y in D, D.indicator G ((1-t) • x+t • y) := by
    apply setIntegral_congr_fun hD
    intro y hy
    have hmem : AffineMap.lineMap x y t ∈ D :=
      hconv.segment_subset hx hy (lineMap_mem_segment ℝ x y ⟨by linarith only [ht.1], ht.2⟩)
    change G (AffineMap.lineMap x y t) = D.indicator G ((1-t) • x+t • y)
    rw [← AffineMap.lineMap_apply_module]
    exact (Set.indicator_of_mem hmem G).symm
  rw [heq]
  rw [integral_indicator hD] at hh
  exact hh

/-- C¹ fundamental theorem on the second half of a segment, with the
Euclidean gradient norm retained. -/
private theorem c1_half_segment_abs_sub_le_gradient {n : ℕ} (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ 1 f) (x y : PParabolic.Space n) :
    |f y-f (AffineMap.lineMap x y ((1:ℝ)/2))| ≤
      (∫ t in Set.Icc ((1:ℝ)/2) 1,
        ‖PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) *
          ‖PParabolic.HilbertVec.ofVec (y-x)‖ := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (AffineMap.lineMap x y s))
      ((fderiv ℝ f (AffineMap.lineMap x y t)) (y-x)) t :=
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := x) (b := y))
  have hdc : Continuous (fun t : ℝ => fderiv ℝ f (AffineMap.lineMap x y t)) :=
    (hf.continuous_fderiv (by norm_num)).comp AffineMap.lineMap_continuous
  have hdir := hdc.clm_apply (show Continuous (fun _ : ℝ => y-x) from continuous_const)
  have hc : Continuous (fun t : ℝ =>
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi (fun i => hdc.clm_apply continuous_const))
  have hFTC : (∫ t : ℝ in (1:ℝ)/2..1,
      fderiv ℝ f (AffineMap.lineMap x y t) (y-x)) =
      f y-f (AffineMap.lineMap x y ((1:ℝ)/2)) := by
    simpa only [AffineMap.lineMap_apply_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hdir.intervalIntegrable ((1:ℝ)/2) 1)
  calc
    |f y-f (AffineMap.lineMap x y ((1:ℝ)/2))| ≤
        ∫ t : ℝ in (1:ℝ)/2..1,
          |fderiv ℝ f (AffineMap.lineMap x y t) (y-x)| := by
      rw [← hFTC]
      exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t : ℝ in (1:ℝ)/2..1,
        ‖PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖ *
          ‖PParabolic.HilbertVec.ofVec (y-x)‖ :=
      intervalIntegral.integral_mono (by norm_num) (hdir.abs.intervalIntegrable _ _)
        ((hc.norm.mul continuous_const).intervalIntegrable _ _)
        (fun t => PParabolic.FunctionSpaces.Internal.abs_clm_apply_le_euclidean_gradient _ _)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le (by norm_num),
        ← integral_Icc_eq_integral_Ioc]

/-- The midpoint argument with the physical Euclidean diameter bound. -/
private theorem smooth_pair_midpoint_bound {n : ℕ} (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ 1 f) (x y : PParabolic.Space n) {d : ℝ}
    (hd : ‖PParabolic.HilbertVec.ofVec (y-x)‖ ≤ d) :
    |f x-f y| ≤ d *
      ((∫ t in Icc ((1:ℝ)/2) 1,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) +
       (∫ t in Icc ((1:ℝ)/2) 1,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap y x t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖)) := by
  let H : PParabolic.Space n → PParabolic.Space n → ℝ := fun a b => ∫ t in Icc ((1:ℝ)/2) 1,
    ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap a b t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖
  have hmid : AffineMap.lineMap x y ((1:ℝ)/2) = AffineMap.lineMap y x ((1:ℝ)/2) := by
    simp only [AffineMap.lineMap_apply_module]
    ext i
    change (1-(1:ℝ)/2)*x i+((1:ℝ)/2)*y i = (1-(1:ℝ)/2)*y i+((1:ℝ)/2)*x i
    ring
  have h1 := c1_half_segment_abs_sub_le_gradient f hf x y
  have h2 := c1_half_segment_abs_sub_le_gradient f hf y x
  rw [← hmid] at h2
  have hnorm : ‖PParabolic.HilbertVec.ofVec (x-y)‖ = ‖PParabolic.HilbertVec.ofVec (y-x)‖ := by
    change ‖PParabolic.HilbertVec.ofVec x-PParabolic.HilbertVec.ofVec y‖ = ‖PParabolic.HilbertVec.ofVec y-PParabolic.HilbertVec.ofVec x‖
    exact norm_sub_rev _ _
  rw [hnorm] at h2
  have h2' : |f x-f (AffineMap.lineMap x y ((1:ℝ)/2))| ≤ H y x * d :=
    h2.trans (mul_le_mul_of_nonneg_left hd (integral_nonneg (fun _ => norm_nonneg _)))
  have h1' : |f y-f (AffineMap.lineMap x y ((1:ℝ)/2))| ≤ H x y * d :=
    h1.trans (mul_le_mul_of_nonneg_left hd (integral_nonneg (fun _ => norm_nonneg _)))
  have hp : |f x-f y| ≤ |f x-f (AffineMap.lineMap x y ((1:ℝ)/2))|+
      |f y-f (AffineMap.lineMap x y ((1:ℝ)/2))| := by
    have heq : f x-f y = (f x-f (AffineMap.lineMap x y ((1:ℝ)/2)))-
      (f y-f (AffineMap.lineMap x y ((1:ℝ)/2))) := by ring
    rw [heq]
    exact abs_sub _ _
  change |f x-f y| ≤ d*(H x y+H y x)
  linarith only [hp, h1', h2']


private theorem convex_integral_segment_half_average_le {n : ℕ} (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hbounded : Bornology.IsBounded D) (hconv : Convex ℝ D)
    {G : PParabolic.Space n → ℝ} (hG : Continuous G) (hGn : ∀ z, 0 ≤ G z)
    (x : PParabolic.Space n) (hx : x ∈ D) :
    (∫ y in D, ∫ t in Set.Icc ((1:ℝ)/2) 1,
      G (AffineMap.lineMap x y t)) ≤
      (1/2:ℝ) * ((2:ℝ)^n * ∫ z in D, G z) := by
  let B := D
  let I := Set.Icc ((1:ℝ)/2) 1
  have hBc : IsCompact (closure B) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  have hcont : Continuous (fun p : PParabolic.Space n × ℝ => G (AffineMap.lineMap x p.1 p.2)) := by
    simp_rw [AffineMap.lineMap_apply_module]
    fun_prop
  have hi : IntegrableOn (fun p : PParabolic.Space n × ℝ => G (AffineMap.lineMap x p.1 p.2))
      (B ×ˢ I) (volume.prod volume) :=
    IntegrableOn.mono_set (hcont.continuousOn.integrableOn_compact (hBc.prod isCompact_Icc))
      (Set.prod_mono subset_closure Set.Subset.rfl)
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  have hswap := integral_integral_swap (μ := volume.restrict B) (ν := volume.restrict I)
    (f := fun y t => G (AffineMap.lineMap x y t)) hi
  have hint : IntegrableOn (fun t => ∫ y in B, G (AffineMap.lineMap x y t)) I :=
    hi.integral_prod_right
  have hconst : IntegrableOn (fun _ : ℝ => (2:ℝ)^n * ∫ z in B, G z) I :=
    integrableOn_const (isCompact_Icc.measure_ne_top)
  have hb : (∫ t in I, ∫ y in B, G (AffineMap.lineMap x y t)) ≤
      ∫ _t in I, (2:ℝ)^n * ∫ z in B, G z := by
    apply setIntegral_mono_on hint hconst measurableSet_Icc
    intro t ht
    exact convex_segment_second_half_le hD.measurableSet hconv
      (hG.continuousOn.integrableOn_compact hBc |>.mono_set subset_closure)
      (fun z _ => hGn z) x hx ht
  change (∫ y in B, ∫ t in I, G (AffineMap.lineMap x y t)) ≤ _
  rw [hswap]
  have hvol : (volume I).toReal = (1/2:ℝ) := by
    simp only [I, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1:ℝ)-1/2)]
    norm_num
  simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, hvol] using hb

/-- Continuous functions are integrable over a bounded set. -/
private theorem integrableOn_continuous_convex_domain {n : ℕ} {D : Set (PParabolic.Space n)}
    (hbounded : Bornology.IsBounded D) {f : PParabolic.Space n → ℝ} (hf : Continuous f) :
    IntegrableOn f D := by
  have hc : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  exact (hf.continuousOn.integrableOn_compact hc).mono_set subset_closure

/-- Continuous kernels are integrable over a bounded product. -/
private theorem integrableOn_continuous_pair_convex_domain {n : ℕ} {D : Set (PParabolic.Space n)}
    (hbounded : Bornology.IsBounded D) {H : PParabolic.Space n × PParabolic.Space n → ℝ}
    (hH : Continuous H) : IntegrableOn H (D ×ˢ D) (volume.prod volume) := by
  have hc : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  exact IntegrableOn.mono_set (hH.continuousOn.integrableOn_compact (hc.prod hc))
    (Set.prod_mono subset_closure subset_closure)

private theorem smooth_convex_double_oscillation_le {n : ℕ} (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hbounded : Bornology.IsBounded D) (hconv : Convex ℝ D)
    {d : ℝ} (hd : 0 ≤ d)
    (hdiam : ∀ x ∈ D, ∀ y ∈ D, ‖PParabolic.HilbertVec.ofVec (y-x)‖ ≤ d)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ x in D, ∫ y in D, |f x-f y|) ≤
      (2:ℝ)^n*d*((volume (D)).toReal *
        ∫ z in D,
          ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖) := by
  let B := D
  let G : PParabolic.Space n → ℝ := fun z => ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖
  let H : PParabolic.Space n → PParabolic.Space n → ℝ := fun x y => ∫ t in Set.Icc ((1:ℝ)/2) 1,
    G (AffineMap.lineMap x y t)
  have hBm : MeasurableSet B := hD.measurableSet
  have hG : Continuous G :=
    ((PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi (fun i => (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const))).norm
  have hH : Continuous (Function.uncurry H) := PParabolic.FunctionSpaces.Internal.continuous_segment_half_average hG
  have hprod : Integrable (fun p : PParabolic.Space n × PParabolic.Space n => H p.1 p.2)
      ((volume.restrict B).prod (volume.restrict B)) := by
    have hh := integrableOn_continuous_pair_convex_domain hbounded hH
    simpa only [IntegrableOn, ← Measure.prod_restrict] using! hh
  have hrow : IntegrableOn (fun x => ∫ y in B, H x y) B := hprod.integral_prod_left
  have hcol : IntegrableOn (fun x => ∫ y in B, H y x) B := hprod.integral_prod_right
  have hswap : (∫ x in B, ∫ y in B, H y x) = ∫ x in B, ∫ y in B, H x y :=
    (integral_integral_swap (f := H) hprod).symm
  have hpoint (x : PParabolic.Space n) (hx : x ∈ B) :
      (∫ y in B, |f x-f y|) ≤ d*((∫ y in B, H x y)+(∫ y in B, H y x)) := by
    have hi1 : IntegrableOn (fun y => H x y) B :=
      integrableOn_continuous_convex_domain hbounded (f := fun y => H x y)
        (PParabolic.FunctionSpaces.Internal.continuous_kernel_row H hH x)
    have hi2 : IntegrableOn (fun y => H y x) B :=
      integrableOn_continuous_convex_domain hbounded (f := fun y => H y x)
        (PParabolic.FunctionSpaces.Internal.continuous_kernel_col H hH x)
    have hfi : IntegrableOn (fun y => |f x-f y|) B :=
      integrableOn_continuous_convex_domain hbounded (f := fun y => |f x-f y|)
        (by fun_prop)
    have hh := setIntegral_mono_on hfi ((hi1.add hi2).const_mul (d)) hBm
      (fun y hy => smooth_pair_midpoint_bound f hf x y (hdiam x hx y hy))
    change (∫ y in B, |f x-f y|) ≤ ∫ y in B, d*(H x y+H y x) at hh
    rwa [integral_const_mul, integral_add (f := fun y => H x y) (g := fun y => H y x) hi1 hi2] at hh
  have hfp : Integrable (fun p : PParabolic.Space n × PParabolic.Space n => |f p.1-f p.2|)
      ((volume.restrict B).prod (volume.restrict B)) := by
    have hc : Continuous (fun p : PParabolic.Space n × PParabolic.Space n => |f p.1-f p.2|) := by fun_prop
    have hh := integrableOn_continuous_pair_convex_domain hbounded hc
    simpa only [IntegrableOn, ← Measure.prod_restrict] using! hh
  have hi := setIntegral_mono_on hfp.integral_prod_left
    ((hrow.add hcol).const_mul (d)) hBm hpoint
  change (∫ x in B, ∫ y in B, |f x-f y|) ≤
    ∫ x in B, d*((∫ y in B, H x y)+(∫ y in B, H y x)) at hi
  rw [integral_const_mul, integral_add (f := fun x => ∫ y in B, H x y)
    (g := fun x => ∫ y in B, H y x) hrow hcol, hswap] at hi
  let K : ℝ := (1/2:ℝ)*((2:ℝ)^n * ∫ z in B, G z)
  have hK : IntegrableOn (fun _ : PParabolic.Space n => K) B :=
    integrableOn_const hbounded.measure_lt_top.ne
  have hb := setIntegral_mono_on hrow hK hBm
    (fun x hx => convex_integral_segment_half_average_le D hD hbounded hconv hG (fun z => norm_nonneg _) x hx)
  have hb' : (∫ x in B, ∫ y in B, H x y) ≤ (volume B).toReal*K := by
    simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] using hb
  have hm := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2*d from by linarith only [hd])
  change (∫ x in B, ∫ y in B, |f x-f y|) ≤ (2:ℝ)^n*d*((volume B).toReal*∫ z in B, G z)
  dsimp only [K] at hm
  linarith only [hi, hm]

/-- The pairwise estimate on the source cube, for globally smooth functions. -/
private theorem smooth_cube_double_oscillation_le {n : ℕ} (y : PParabolic.Space n) (R : ℝ)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ x in Metric.ball y R, ∫ z in Metric.ball y R, |f x-f z|) ≤
      (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) *
        (volume (Metric.ball y R)).toReal *
          ∫ z in Metric.ball y R,
            ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖ := by
  have hb : Bornology.IsBounded (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) :=
    (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball y R)).image (PParabolic.HilbertVec.ofVecL n)
  have hd (x : PParabolic.Space n) (hx : x ∈ Metric.ball y R)
      (z : PParabolic.Space n) (hz : z ∈ Metric.ball y R) :
      ‖PParabolic.HilbertVec.ofVec (z-x)‖ ≤ Metric.diam (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) := by
    have h := Metric.dist_le_diam_of_mem hb (show PParabolic.HilbertVec.ofVec z ∈ _ from ⟨z,hz,rfl⟩)
      (show PParabolic.HilbertVec.ofVec x ∈ _ from ⟨x,hx,rfl⟩)
    change ‖PParabolic.HilbertVec.ofVec z - PParabolic.HilbertVec.ofVec x‖ ≤ _
    simpa only [dist_eq_norm] using h
  have h := smooth_convex_double_oscillation_le (Metric.ball y R) Metric.isOpen_ball
    Metric.isBounded_ball (convex_ball y R) Metric.diam_nonneg hd f hf
  nlinarith only [h]

/-- The capped deficit has the source values on the two level sets. -/
private theorem capped_deficit_level_values {k l a b : ℝ} (hkl : k < l)
    (ha : a ≤ k) (hb : l ≤ b) :
    min (l-k) (max (l-a) 0) = l-k ∧
    min (l-k) (max (l-b) 0) = 0 ∧
    |min (l-k) (max (l-a) 0) - min (l-k) (max (l-b) 0)| = l-k := by
  have h1 : min (l-k) (max (l-a) 0) = l-k := by
    apply min_eq_left
    exact (by linarith only [ha] : l-k ≤ l-a).trans (le_max_left _ _)
  have h2 : min (l-k) (max (l-b) 0) = 0 := by
    rw [max_eq_right (by linarith only [hb])]
    exact min_eq_right (by linarith only [hkl])
  exact ⟨h1, h2, by rw [h1, h2, sub_zero, abs_of_pos (sub_pos.mpr hkl)]⟩

end Wiener

namespace Wiener

open Filter
open scoped Topology

/-- The coordinate cube is contained in a sufficiently large Euclidean ball. -/
private theorem cube_subset_euclidean_ball {n : ℕ} (y : PParabolic.Space n) (R : ℝ) :
    ∃ S : ℝ, 0 < S ∧ Metric.ball y R ⊆ PParabolic.FunctionSpaces.Internal.poincareBall y S := by
  have hb : Bornology.IsBounded (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) :=
    (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball y R)).image (PParabolic.HilbertVec.ofVecL n)
  obtain ⟨S,hS⟩ := hb.subset_ball (PParabolic.HilbertVec.ofVec y)
  refine ⟨max S 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro x hx
  have hh := hS (show PParabolic.HilbertVec.ofVec x ∈ PParabolic.HilbertVec.ofVecL n '' Metric.ball y R from ⟨x,hx,rfl⟩)
  change dist (PParabolic.HilbertVec.ofVec x) (PParabolic.HilbertVec.ofVec y) < S at hh
  change ‖PParabolic.HilbertVec.ofVec (x-y)‖ < max S 1
  change ‖PParabolic.HilbertVec.ofVec x - PParabolic.HilbertVec.ofVec y‖ < max S 1
  have hval : ‖PParabolic.HilbertVec.ofVec x - PParabolic.HilbertVec.ofVec y‖ < S := by
    simpa only [dist_eq_norm] using hh
  exact hval.trans_le (le_max_left _ _)

/-- An inward dilation about the cube center preserves the coordinate cube. -/
private theorem cube_contraction_mem {n : ℕ} (y x : PParabolic.Space n) {R a : ℝ}
    (hx : x ∈ Metric.ball y R) (ha : a ∈ Icc (0:ℝ) 1) :
    y + a • (x-y) ∈ Metric.ball y R := by
  have hh := (convex_ball y R).segment_subset (Metric.mem_ball_self (by
    have h0 : 0 ≤ dist x y := dist_nonneg
    linarith [Metric.mem_ball.mp hx])) hx
  have hm := hh (lineMap_mem_segment ℝ y x ha)
  have heq : AffineMap.lineMap y x a = y + a • (x-y) := by
    simp only [AffineMap.lineMap_apply_module]
    ext i
    change (1-a)*y i+a*x i = y i+a*(x i-y i)
    ring
  rwa [heq] at hm

/-- L1 continuity of inward dilation on the original coordinate cube. -/
private theorem cube_contraction_l1 {n : ℕ} (y : PParabolic.Space n) (R : ℝ)
    {f : PParabolic.Space n → ℝ} (hf : IntegrableOn f (Metric.ball y R)) {a : ℕ → ℝ}
    (ha : ∀ k, a k ∈ Icc ((1:ℝ)/2) 1) (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k => ∫ x in Metric.ball y R,
      ‖f (y+a k • (x-y))-f x‖) atTop (𝓝 0) := by
  let D := Metric.ball y R
  have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
  let F := D.indicator f
  have hF : Integrable F volume := (integrable_indicator_iff hDm).mpr hf
  obtain ⟨S,hS,hsub⟩ := cube_subset_euclidean_ball y R
  have hlim := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_ball_contraction_of_integrable y hS hF ha halim
  have hb (k : ℕ) : (∫ x in D, ‖F (y+a k • (x-y))-F x‖) ≤
      ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall y S, ‖F (y+a k • (x-y))-F x‖ := by
    let b : PParabolic.Space n := (1-a k) • y
    have ha0 : 0 < a k := lt_of_lt_of_le (by norm_num) (ha k).1
    have heq (x : PParabolic.Space n) : b+a k • x = y+a k • (x-y) := by
      ext i
      change (1-a k)*y i+a k*x i = y i+a k*(x i-y i)
      ring
    have hFa : Integrable (fun x => F (y+a k • (x-y))) volume := by
      simpa only [heq] using PParabolic.FunctionSpaces.Internal.integrable_affine_comp hF b ha0
    exact setIntegral_mono_set ((hFa.sub hF).norm.restrict)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hsub)
  have ht : Tendsto (fun k => ∫ x in D, ‖F (y+a k • (x-y))-F x‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hb
  apply ht.congr
  intro k
  apply setIntegral_congr_fun hDm
  intro x hx
  have hmem := cube_contraction_mem y x hx ⟨le_trans (by norm_num) (ha k).1,(ha k).2⟩
  change ‖D.indicator f (y+a k • (x-y))-D.indicator f x‖ = _
  rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]


private theorem cube_scaled_contraction_l1 {n : ℕ} (y : PParabolic.Space n) (R : ℝ)
    {f : PParabolic.Space n → ℝ} (hf : IntegrableOn f (Metric.ball y R)) {a : ℕ → ℝ}
    (ha : ∀ k, a k ∈ Icc ((1:ℝ)/2) 1) (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k => ∫ x in Metric.ball y R,
      ‖a k • f (y+a k • (x-y))-f x‖) atTop (𝓝 0) := by
  let D := Metric.ball y R
  have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
  let F := D.indicator f
  have hF : Integrable F volume := (integrable_indicator_iff hDm).mpr hf
  obtain ⟨S,hS,hsub⟩ := cube_subset_euclidean_ball y R
  have hlim := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_scaled_ball_contraction_of_integrable y hS hF ha halim
  have hb (k : ℕ) : (∫ x in D, ‖a k • F (y+a k • (x-y))-F x‖) ≤
      ∫ x in PParabolic.FunctionSpaces.Internal.poincareBall y S, ‖a k • F (y+a k • (x-y))-F x‖ := by
    let b : PParabolic.Space n := (1-a k) • y
    have ha0 : 0 < a k := lt_of_lt_of_le (by norm_num) (ha k).1
    have heq (x : PParabolic.Space n) : b+a k • x = y+a k • (x-y) := by
      ext i
      change (1-a k)*y i+a k*x i = y i+a k*(x i-y i)
      ring
    have hFa : Integrable (fun x => F (y+a k • (x-y))) volume := by
      simpa only [heq] using PParabolic.FunctionSpaces.Internal.integrable_affine_comp hF b ha0
    exact setIntegral_mono_set (((hFa.smul (a k)).sub hF).norm.restrict)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hsub)
  have ht : Tendsto (fun k => ∫ x in D, ‖a k • F (y+a k • (x-y))-F x‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hb
  apply ht.congr
  intro k
  apply setIntegral_congr_fun hDm
  intro x hx
  have hmem := cube_contraction_mem y x hx ⟨le_trans (by norm_num) (ha k).1,(ha k).2⟩
  change ‖a k • D.indicator f (y+a k • (x-y))-D.indicator f x‖ = _
  rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]

/-- Mollification stays inside a larger concentric cube for sufficiently small radii. -/
private theorem eventually_mollifier_collar_in_larger_cube {n : ℕ} (x₀ : PParabolic.Space n)
    {R S : ℝ} (hRS : R < S) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ closure (Metric.ball x₀ R), ∀ y : PParabolic.Space n,
      ‖x-y‖ ≤ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val → y ∈ Metric.ball x₀ S := by
  have hh := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.eventually
    (gt_mem_nhds (sub_pos.mpr hRS))
  filter_upwards [hh] with k hk
  intro x hx y hy
  have hx' : dist x x₀ ≤ R := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
  have hy' : dist y x ≤ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val := by
    simpa only [dist_eq_norm, norm_sub_rev] using hy
  apply Metric.mem_ball.mpr
  linarith only [dist_triangle y x x₀, hx', hy', hk]



private theorem exists_smooth_approximation_on_smaller_cube {n : ℕ} (x₀ : PParabolic.Space n)
    {R S : ℝ} (hRS : R < S) (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball x₀ S)) :
    ∃ F : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (F k)) ∧
      Tendsto (fun k => ∫ x in Metric.ball x₀ R, ‖F k x-u x‖) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun k => ∫ x in Metric.ball x₀ R,
        ‖fderiv ℝ (F k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) atTop (𝓝 0) := by
  let B := Metric.ball x₀ R
  let D := Metric.ball x₀ S
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hsub : B ⊆ D := Metric.ball_subset_ball hRS.le
  let f := D.indicator u.toFun
  have hf : MemLp f 1 volume := memLp_one_iff_integrable.mpr
    ((integrable_indicator_iff hDm).mpr (memLp_one_iff_integrable.mp u.memLp))
  let F : ℕ → PParabolic.Space n → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f
  refine ⟨F, ?_, ?_, ?_⟩
  · intro k
    exact PParabolic.FunctionSpaces.Internal.contDiff_smooth_of_integrable (memLp_one_iff_integrable.mp hf)
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
  · have ht := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_smooth_sub_restrict_l1 hf B
    apply ht.congr
    intro k
    apply setIntegral_congr_fun hBm
    intro x hx
    change ‖F k x-D.indicator u.toFun x‖ = ‖F k x-u x‖
    rw [Set.indicator_of_mem (hsub hx)]
  · intro i
    let g := D.indicator (fun x => u.grad x i)
    have hg : MemLp g 1 volume := memLp_one_iff_integrable.mpr
      ((integrable_indicator_iff hDm).mpr (memLp_one_iff_integrable.mp (u.gradMemLp i)))
    have ht := PParabolic.FunctionSpaces.Internal.tendsto_integral_norm_smooth_sub_restrict_l1 hg B
    apply ht.congr'
    have hc := eventually_mollifier_collar_in_larger_cube x₀ hRS
    filter_upwards [hc] with k hk
    apply setIntegral_congr_fun hBm
    intro x hx
    have hd := PParabolic.FunctionSpaces.Internal.fderiv_smooth_indicator_w11 hDm u
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) x
      (fun y hy => hk x (subset_closure hx) y hy) i
    change ‖PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) g x-
      D.indicator (fun y => u.grad y i) x‖ = ‖fderiv ℝ (F k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖
    rw [Set.indicator_of_mem (hsub hx)]
    rw [← hd]


private theorem exists_smooth_approximation_on_smaller_cube_error_lt {n : ℕ} (x₀ : PParabolic.Space n)
    {R S : ℝ} (hRS : R < S) (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball x₀ S))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∫ x in Metric.ball x₀ R, ‖f x-u x‖) +
        (∑ i : Fin n, ∫ x in Metric.ball x₀ R,
          ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) < ε := by
  obtain ⟨F, hF, hv, hg⟩ := exists_smooth_approximation_on_smaller_cube x₀ hRS u
  have hs : Tendsto (fun k => ∑ i : Fin n, ∫ x in Metric.ball x₀ R,
      ‖fderiv ℝ (F k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hg i)
  have hh : Tendsto (fun k => (∫ x in Metric.ball x₀ R, ‖F k x-u x‖)+
      (∑ i : Fin n, ∫ x in Metric.ball x₀ R,
        ‖fderiv ℝ (F k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖)) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_add] using hv.add hs
  obtain ⟨k, hk⟩ := (hh.eventually (gt_mem_nhds hε)).exists
  exact ⟨F k, hF k, hk⟩

end Wiener

namespace Wiener
open Filter
open scoped Topology

/-- Inward dilations converge in both components of the cube's W¹,¹ norm. -/
private theorem cube_w11_contraction_error {n : ℕ} (y : PParabolic.Space n) (R : ℝ)
    (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) {a : ℕ → ℝ}
    (ha : ∀ k, a k ∈ Icc ((1:ℝ)/2) 1) (halim : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun k => (∫ x in Metric.ball y R,
      ‖u (y+a k • (x-y))-u x‖) +
      (∑ i : Fin n, ∫ x in Metric.ball y R,
        ‖a k*u.grad (y+a k • (x-y)) i-u.grad x i‖)) atTop (𝓝 (0:ℝ)) := by
  have hv := cube_contraction_l1 y R (memLp_one_iff_integrable.mp u.memLp) ha halim
  have hg (i : Fin n) := cube_scaled_contraction_l1 y R
    (memLp_one_iff_integrable.mp (u.gradMemLp i)) ha halim
  have hs : Tendsto (fun k => ∑ i : Fin n, ∫ x in Metric.ball y R,
      ‖a k*u.grad (y+a k • (x-y)) i-u.grad x i‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [smul_eq_mul, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hg i)
  simpa only [zero_add] using hv.add hs

/-- Dilation transports a W¹,¹ function to the correspondingly expanded cube. -/
private theorem exists_w11_cube_contraction {n : ℕ} (y : PParabolic.Space n) (R : ℝ)
    (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) {a : ℝ} (ha : 0 < a) :
    ∃ v : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y (R/a)),
      v.toFun = (fun x => u (y+a • (x-y))) ∧
      v.grad = (fun x => a • u.grad (y+a • (x-y))) := by
  let b : PParabolic.Space n := (1-a) • y
  have heq (x : PParabolic.Space n) : b+a • x = y+a • (x-y) := by
    ext i
    change (1-a)*y i+a*x i = y i+a*(x i-y i)
    ring
  have hpre : ((fun x : PParabolic.Space n => b+a • x) ⁻¹' Metric.ball y R) =
      Metric.ball y (R/a) := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm]
    have hvec : b+a • x-y = a • (x-y) := by rw [heq]; abel
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos ha, lt_div_iff₀ ha, mul_comm]
  have hh := PParabolic.FunctionSpaces.Internal.exists_w11_affine_smul Metric.isOpen_ball.measurableSet u b ha
  rw [hpre] at hh
  simpa only [heq] using hh


private theorem exists_smooth_w11_cube_approximation_error_lt {n : ℕ} (x₀ : PParabolic.Space n)
    {R : ℝ} (hR : 0 < R) (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball x₀ R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∫ x in Metric.ball x₀ R, ‖f x-u x‖) +
        (∑ i : Fin n, ∫ x in Metric.ball x₀ R,
          ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) < ε := by
  let a : ℕ → ℝ := fun k => 1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val
  have ha (k : ℕ) : a k ∈ Set.Icc ((1:ℝ)/2) 1 := by
    have hk : (2:ℝ) ≤ ((k+1:ℕ):ℝ)+1 := by
      exact_mod_cast (show (2:ℕ) ≤ k+1+1 from by omega)
    have hrad : (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val ≤ (1:ℝ)/2 := by
      change 1/(((k+1:ℕ):ℝ)+1) ≤ 1/2
      exact one_div_le_one_div_of_le (by norm_num) hk
    have hpos := (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).property
    change (1:ℝ)/2 ≤ 1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val ∧
      1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val ≤ 1
    constructor <;> linarith only [hrad, hpos]
  have ha1 (k : ℕ) : a k < 1 := by
    have hh := (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).property
    change 1-(PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (k+1)).val < 1
    linarith only [hh]
  have halim : Tendsto a atTop (𝓝 1) := by
    have ht := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.comp (tendsto_add_atTop_nat 1)
    have hh := (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub ht
    simpa only [sub_zero, Function.comp_def, a] using! hh
  have hd := cube_w11_contraction_error x₀ R u ha halim
  obtain ⟨k, hk⟩ := (hd.eventually (gt_mem_nhds (half_pos hε))).exists
  have ha0 : 0 < a k := lt_of_lt_of_le (by norm_num) (ha k).1
  obtain ⟨v, hv, hgv⟩ := exists_w11_cube_contraction x₀ R u ha0
  have hRS : R < R/(a k) := sub_pos.mp (PParabolic.FunctionSpaces.Internal.dilation_buffer_pos hR ha0 (ha1 k))
  have hsub : Metric.ball x₀ R ⊆ Metric.ball x₀ (R/(a k)) := Metric.ball_subset_ball hRS.le
  have hvx (x : PParabolic.Space n) : v x = u (x₀+a k • (x-x₀)) := congrFun hv x
  have hgx (x : PParabolic.Space n) (i : Fin n) : v.grad x i = a k*u.grad (x₀+a k • (x-x₀)) i := by
    exact congrFun (congrFun hgv x) i
  have hdu : (∫ x in Metric.ball x₀ R, ‖v x-u x‖)+
      (∑ i : Fin n, ∫ x in Metric.ball x₀ R, ‖v.grad x i-u.grad x i‖) < ε/2 := by
    simpa only [hvx, hgx] using hk
  obtain ⟨f, hfs, hfv⟩ := exists_smooth_approximation_on_smaller_cube_error_lt x₀ hRS v
    (half_pos hε)
  have hfi : IntegrableOn f (Metric.ball x₀ R) :=
    integrableOn_continuous_convex_domain Metric.isBounded_ball hfs.continuous
  have hvi : IntegrableOn v.toFun (Metric.ball x₀ R) :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.mp v.memLp) hsub
  have hui := memLp_one_iff_integrable.mp u.memLp
  have hval := PParabolic.FunctionSpaces.Internal.integral_norm_sub_triangle hfi hvi hui
  have hgrad (i : Fin n) : (∫ x in Metric.ball x₀ R,
      ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) ≤
      (∫ x in Metric.ball x₀ R, ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-v.grad x i‖)+
        (∫ x in Metric.ball x₀ R, ‖v.grad x i-u.grad x i‖) := by
    have hdf : Continuous (fun x => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      (hfs.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact PParabolic.FunctionSpaces.Internal.integral_norm_sub_triangle (integrableOn_continuous_convex_domain Metric.isBounded_ball hdf)
      (IntegrableOn.mono_set (memLp_one_iff_integrable.mp (v.gradMemLp i)) hsub)
      (memLp_one_iff_integrable.mp (u.gradMemLp i))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hgrad i)
  rw [Finset.sum_add_distrib] at hs
  refine ⟨f, hfs, ?_⟩
  linarith only [hval, hs, hdu, hfv]

end Wiener

namespace Wiener
open Filter
open scoped Topology

/-- Pairwise oscillation changes continuously under spatial L¹ perturbations. -/
private theorem pair_oscillation_l1_stability {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : Bornology.IsBounded D) {f g : PParabolic.Space n → ℝ}
    (hf : IntegrableOn f D) (hg : IntegrableOn g D) :
    |(∫ x in D, ∫ y in D, |f x-f y|) -
      (∫ x in D, ∫ y in D, |g x-g y|)| ≤
        2*(volume D).toReal * ∫ x in D, |f x-g x| := by
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let F : PParabolic.Space n × PParabolic.Space n → ℝ := fun z => f z.1-f z.2
  let G : PParabolic.Space n × PParabolic.Space n → ℝ := fun z => g z.1-g z.2
  let H : PParabolic.Space n → ℝ := fun x => |f x-g x|
  have hF : Integrable F (μ.prod μ) := (hf.comp_fst μ).sub (hf.comp_snd μ)
  have hG : Integrable G (μ.prod μ) := (hg.comp_fst μ).sub (hg.comp_snd μ)
  have hH : Integrable H μ := (hf.sub hg).abs
  have hbound : (∫ z, ‖F z-G z‖ ∂μ.prod μ) ≤
      ∫ z, H z.1 + H z.2 ∂μ.prod μ := by
    apply integral_mono (hF.sub hG).norm ((hH.comp_fst μ).add (hH.comp_snd μ))
    intro z
    change |(f z.1-f z.2)-(g z.1-g z.2)| ≤ |f z.1-g z.1|+|f z.2-g z.2|
    have heq : (f z.1-f z.2)-(g z.1-g z.2) =
        (f z.1-g z.1)-(f z.2-g z.2) := by ring
    rw [heq]
    exact abs_sub _ _
  have hi : (∫ z, H z.1+H z.2 ∂μ.prod μ) =
      2*(volume D).toReal * ∫ x in D, |f x-g x| := by
    rw [integral_add (hH.comp_fst μ) (hH.comp_snd μ)]
    have h1 : (∫ z, H z.1 ∂μ.prod μ) = (∫ x, H x ∂μ) * (volume D).toReal := by
      simpa only [mul_one, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, μ, mul_one] using
        (integral_prod_mul (μ := μ) (ν := μ) H (fun _ : PParabolic.Space n => (1:ℝ)))
    have h2 : (∫ z, H z.2 ∂μ.prod μ) = (volume D).toReal * (∫ x, H x ∂μ) := by
      simpa only [one_mul, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, μ, mul_one] using
        (integral_prod_mul (μ := μ) (ν := μ) (fun _ : PParabolic.Space n => (1:ℝ)) H)
    rw [h1,h2]
    change _ = 2*(volume D).toReal * (∫ x, H x ∂μ)
    ring
  have hh := (PParabolic.FunctionSpaces.Internal.abs_integral_norm_sub_le_l1 hF hG).trans (hbound.trans_eq hi)
  rw [integral_prod _ hF.norm, integral_prod _ hG.norm] at hh
  simpa only [F, G, Real.norm_eq_abs] using hh

end Wiener

namespace Wiener
open Filter
open scoped Topology

/-- The exact pairwise cube oscillation estimate for the source W¹,¹ carrier. -/
private theorem w11_cube_double_oscillation_le {n : ℕ} (y : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) :
    (∫ x in Metric.ball y R, ∫ z in Metric.ball y R, |u x-u z|) ≤
      (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) *
        (volume (Metric.ball y R)).toReal *
          ∫ z in Metric.ball y R, ‖PParabolic.HilbertVec.ofVec (u.grad z)‖ := by
  let D := Metric.ball y R
  let C : ℝ := (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' D) * (volume D).toReal
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let U : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (u.grad x)
  have hui : IntegrableOn u.toFun D := memLp_one_iff_integrable.mp u.memLp
  have hug (i : Fin n) : IntegrableOn (fun x => u.grad x i) D :=
    memLp_one_iff_integrable.mp (u.gradMemLp i)
  have huvec : Integrable u.grad (volume.restrict D) := integrable_pi_iff.mpr hug
  have hUi : Integrable U (volume.restrict D) := (PParabolic.HilbertVec.ofVecL n).integrable_comp huvec
  apply le_of_forall_pos_le_add
  intro δ hδ
  let K : ℝ := C + 2*(volume D).toReal + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨f,hfs,happ⟩ := exists_smooth_w11_cube_approximation_error_lt y hR u
    (div_pos hδ hK)
  let Df : PParabolic.Space n → PParabolic.Space n := fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let F : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (Df x)
  let E := ∫ x in D, ‖f x-u x‖
  let S := ∑ i : Fin n, ∫ x in D, ‖Df x i-u.grad x i‖
  have hfi : IntegrableOn f D := integrableOn_continuous_convex_domain Metric.isBounded_ball hfs.continuous
  have hdf (i : Fin n) : IntegrableOn (fun x => Df x i) D :=
    integrableOn_continuous_convex_domain Metric.isBounded_ball
      ((hfs.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hFvec : Integrable Df (volume.restrict D) := integrable_pi_iff.mpr hdf
  have hFi : Integrable F (volume.restrict D) := (PParabolic.HilbertVec.ofVecL n).integrable_comp hFvec
  have hdiff := PParabolic.FunctionSpaces.Internal.integral_norm_ofVec_le_sum (g := fun x i => Df x i-u.grad x i)
    (fun i => (hdf i).sub (hug i))
  have hnorm := PParabolic.FunctionSpaces.Internal.abs_integral_norm_sub_le_l1 hFi hUi
  have hgrad : (∫ x in D, ‖F x‖) ≤ (∫ x in D, ‖U x‖)+S := by
    have hupper := le_abs_self ((∫ x in D, ‖F x‖)-(∫ x in D, ‖U x‖))
    change (∫ x in D, ‖PParabolic.HilbertVec.ofVec (Df x-u.grad x)‖) ≤ S at hdiff
    have heq : (∫ x in D, ‖F x-U x‖) =
        ∫ x in D, ‖PParabolic.HilbertVec.ofVec (Df x-u.grad x)‖ := by rfl
    rw [heq] at hnorm
    linarith only [hupper, hnorm, hdiff]
  have hosc := pair_oscillation_l1_stability (D := D) Metric.isBounded_ball hui hfi
  have hsmooth := smooth_cube_double_oscillation_le y R f (hfs.of_le (by norm_num))
  change (∫ x in D, ∫ z in D, |f x-f z|) ≤ C * ∫ z in D, ‖F z‖ at hsmooth
  have herr : E + S < δ/K := by simpa only [E,S,Df,D] using happ
  have hE : 0 ≤ E := integral_nonneg (fun _ => norm_nonneg _)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => integral_nonneg (fun _ => norm_nonneg _))
  have hbudget : K*(E+S) < δ := by
    have hh := mul_lt_mul_of_pos_left herr hK
    have heq : K*(δ/K)=δ := by field_simp
    rwa [heq] at hh
  have hCgrad := mul_le_mul_of_nonneg_left hgrad hC
  have hosc' := le_abs_self ((∫ x in D, ∫ z in D, |u x-u z|) -
    (∫ x in D, ∫ z in D, |f x-f z|))
  simp_rw [abs_sub_comm (u _) (f _)] at hosc
  change |(∫ x in D, ∫ z in D, |u x-u z|) -
    (∫ x in D, ∫ z in D, |f x-f z|)| ≤ 2*(volume D).toReal*E at hosc
  change (∫ x in D, ∫ z in D, |u x-u z|) ≤ C * (∫ z in D, ‖U z‖) + δ
  dsimp only [K] at hbudget
  have hvol : 0 ≤ (volume D).toReal := ENNReal.toReal_nonneg
  nlinarith only [hsmooth,hCgrad,hosc,hosc',hbudget,hE,hS,hC,hvol]


private theorem c1_segment_integral_fderiv {n : ℕ} (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ 1 f) (x y : PParabolic.Space n) :
    (∫ t : ℝ in 0..1,
      (fderiv ℝ f (AffineMap.lineMap x y t)) (y - x)) = f y - f x := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (AffineMap.lineMap x y s))
      ((fderiv ℝ f (AffineMap.lineMap x y t)) (y - x)) t := by
    exact ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := x) (b := y))
  have hc : Continuous (fun t : ℝ =>
      (fderiv ℝ f (AffineMap.lineMap x y t)) (y - x)) :=
    ((hf.continuous_fderiv (by norm_num)).comp AffineMap.lineMap_continuous).clm_apply
      continuous_const
  simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 1)

/-- Absolute segment variation is bounded by the integral of directional variation. -/
private theorem c1_segment_abs_sub_le {n : ℕ} (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ 1 f) (x y : PParabolic.Space n) :
    |f y - f x| ≤ ∫ t : ℝ in 0..1,
      |(fderiv ℝ f (AffineMap.lineMap x y t)) (y - x)| := by
  rw [← c1_segment_integral_fderiv f hf x y]
  exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)


private theorem c1_segment_abs_sub_le_gradient {n : ℕ} (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ 1 f) (x y : PParabolic.Space n) :
    |f y-f x| ≤ (∫ t : ℝ in 0..1,
      ‖PParabolic.HilbertVec.ofVec (fun i =>
        fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) *
          ‖PParabolic.HilbertVec.ofVec (y-x)‖ := by
  have hd : Continuous (fun t : ℝ => fderiv ℝ f (AffineMap.lineMap x y t)) :=
    (hf.continuous_fderiv (by norm_num)).comp AffineMap.lineMap_continuous
  have hc : Continuous (fun t : ℝ =>
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi (fun i => hd.clm_apply continuous_const))
  have hdir := (hd.clm_apply (show Continuous (fun _ : ℝ => y-x) from continuous_const)).abs
  calc
    |f y-f x| ≤ ∫ t : ℝ in 0..1,
        |fderiv ℝ f (AffineMap.lineMap x y t) (y-x)| :=
      c1_segment_abs_sub_le f hf x y
    _ ≤ ∫ t : ℝ in 0..1,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap x y t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖ *
          ‖PParabolic.HilbertVec.ofVec (y-x)‖ :=
      intervalIntegral.integral_mono (by norm_num) (hdir.intervalIntegrable 0 1)
        ((hc.norm.mul continuous_const).intervalIntegrable 0 1)
        (fun t => PParabolic.FunctionSpaces.Internal.abs_clm_apply_le_euclidean_gradient _ _)
    _ = _ := intervalIntegral.integral_mul_const _ _

end Wiener

namespace Wiener
open Filter
open scoped Topology
/-- Cube pairwise estimate together with the smooth W¹,¹ approximation used to obtain it. -/
private theorem w11_cube_pairwise_source_step {n : ℕ} (y : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) :
    ((∫ x in Metric.ball y R, ∫ z in Metric.ball y R, |u x-u z|) ≤
      (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) *
        (volume (Metric.ball y R)).toReal *
          ∫ z in Metric.ball y R, ‖PParabolic.HilbertVec.ofVec (u.grad z)‖) ∧
    (∀ ε : ℝ, 0 < ε → ∃ f : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∫ x in Metric.ball y R, ‖f x-u x‖) +
        (∑ i : Fin n, ∫ x in Metric.ball y R,
          ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) < ε) := by
  exact ⟨w11_cube_double_oscillation_le y hR u,
    fun _ hε => exists_smooth_w11_cube_approximation_error_lt y hR u hε⟩

private theorem exists_global_c1_equal_on_ball {n : ℕ} (y : PParabolic.Space n) {R : ℝ}
    (_hR : 0 < R) (f : PParabolic.Space n → ℝ) (U : Set (PParabolic.Space n)) (hU : IsOpen U)
    (hKU : closure (Metric.ball y R) ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    ∃ F : PParabolic.Space n → ℝ, ContDiff ℝ 1 F ∧
      (∀ x ∈ Metric.ball y R, F x = f x) ∧
      (∀ x ∈ Metric.ball y R, fderiv ℝ F x = fderiv ℝ f x) := by
  classical
  let D := Metric.ball y R
  let K := closure D
  have hKcompact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure Metric.isBounded_ball.closure
  obtain ⟨χ, hχ, _hχcompact, hχsupport, _hχ01, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKcompact hU hKU
  let F : PParabolic.Space n → ℝ := fun x => χ x*f x
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hxU : x ∈ U
    · have hχc : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
      have hfc : ContDiffAt ℝ 1 f x :=
        (hf x hxU).contDiffAt (hU.mem_nhds hxU)
      simpa only [F] using hχc.contDiffAt.mul hfc
    · have hxSupport : x ∉ tsupport χ := fun hx => hxU (hχsupport hx)
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxSupport] with z hz
      change χ z*f z = 0
      rw [image_eq_zero_of_notMem_tsupport hz]
      simp
  have hχval (x : PParabolic.Space n) (hx : x ∈ D) : χ x = 1 := by
    exact subset_of_mem_nhdsSet hχone (subset_closure hx)
  have hvalue (x : PParabolic.Space n) (hx : x ∈ D) : F x = f x := by
    simp [F, hχval x hx]
  have hderiv (x : PParabolic.Space n) (hx : x ∈ D) : fderiv ℝ F x = fderiv ℝ f x := by
    have hxK : x ∈ K := subset_closure hx
    have hDopen : IsOpen D := Metric.isOpen_ball
    have hKnhds : K ∈ 𝓝 x := Filter.mem_of_superset (hDopen.mem_nhds hx) subset_closure
    have hxInt : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hKnhds
    have hχeventuallySet : χ =ᶠ[𝓝ˢ (interior K)] (fun _ => (1:ℝ)) :=
      hχone.filter_mono (nhdsSet_mono interior_subset)
    have hχeventually : χ =ᶠ[𝓝 x] (fun _ => (1:ℝ)) :=
      hχeventuallySet.filter_mono (nhds_le_nhdsSet hxInt)
    have hχderiv : HasFDerivAt χ 0 x :=
      (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).congr_of_eventuallyEq hχeventually
    have hχdiff : DifferentiableAt ℝ χ x :=
      hχ.differentiable (by norm_num) x
    have hfdiff : DifferentiableAt ℝ f x :=
      ((hf x (hKU hxK)).contDiffAt (hU.mem_nhds (hKU hxK))).differentiableAt (by norm_num)
    change fderiv ℝ (χ * f) x = fderiv ℝ f x
    rw [fderiv_mul hχdiff hfdiff, hχderiv.fderiv]
    simp [hχval x hx]
  exact ⟨F, hF, hvalue, hderiv⟩

/-- The `C¹` segment estimate, its integrated cube bound, and the `W¹,¹`
smooth-approximation estimate. -/
private theorem smooth_convex_fixed_time_gradient_integral_bound_at {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hbounded : Bornology.IsBounded D)
    (hconv : Convex ℝ D) (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in D, ∫ z in D,
      ‖PParabolic.HilbertVec.ofVec (fun i =>
        fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ≤
      (2:ℝ)^n * (volume D).toReal *
        ∫ z in D, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖ := by
  let G : PParabolic.Space n → ℝ := fun z =>
    ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖
  let H : PParabolic.Space n → PParabolic.Space n → ℝ := fun x z => G (AffineMap.lineMap x z t)
  have hDmeas : MeasurableSet D := hD.measurableSet
  have hDcompact : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  have hGcont : Continuous G :=
    ((PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi (fun i =>
        (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const))).norm
  have hGint : IntegrableOn G D :=
    (hGcont.continuousOn.integrableOn_compact hDcompact).mono_set subset_closure
  have hHcont : Continuous (Function.uncurry H) := by
    change Continuous (fun p : PParabolic.Space n × PParabolic.Space n => G (AffineMap.lineMap p.1 p.2 t))
    simp_rw [AffineMap.lineMap_apply_module]
    fun_prop
  have hprod : Integrable (fun p : PParabolic.Space n × PParabolic.Space n => H p.1 p.2)
      ((volume.restrict D).prod (volume.restrict D)) := by
    have hh := integrableOn_continuous_pair_convex_domain hbounded hHcont
    simpa only [IntegrableOn, ← Measure.prod_restrict] using! hh
  have hrow : IntegrableOn (fun x => ∫ z in D, H x z) D := hprod.integral_prod_left
  have hcol : IntegrableOn (fun z => ∫ x in D, H x z) D := hprod.integral_prod_right
  let K : ℝ := (2:ℝ)^n * ∫ z in D, G z
  have hKint : IntegrableOn (fun _ : PParabolic.Space n => K) D :=
    integrableOn_const hbounded.measure_lt_top.ne
  have hline (x z : PParabolic.Space n) :
      AffineMap.lineMap x z t = AffineMap.lineMap z x (1-t) := by
    simp only [AffineMap.lineMap_apply_module]
    ext i
    change (1-t)*x i+t*z i = (1-(1-t))*z i+(1-t)*x i
    ring
  have hfirst (z : PParabolic.Space n) (hz : z ∈ D) (ht' : t ∈ Icc (0:ℝ) (1/2:ℝ)) :
      (∫ x in D, H x z) ≤ K := by
    have hreverse :
        (∫ x in D, H x z) = ∫ x in D, G (AffineMap.lineMap z x (1-t)) := by
      apply setIntegral_congr_fun hDmeas
      intro x hx
      change G (AffineMap.lineMap x z t) = G (AffineMap.lineMap z x (1-t))
      rw [hline x z]
    have htsecond : (1/2:ℝ) ≤ 1-t ∧ 1-t ≤ 1 := by
      constructor <;> linarith only [ht'.1, ht'.2]
    rw [hreverse]
    exact convex_segment_second_half_le hDmeas hconv hGint
      (fun w _ => norm_nonneg _) z hz htsecond
  have hsecond (x : PParabolic.Space n) (hx : x ∈ D) (ht' : t ∈ Icc (1/2:ℝ) 1) :
      (∫ z in D, H x z) ≤ K :=
    convex_segment_second_half_le hDmeas hconv hGint
      (fun w _ => norm_nonneg _) x hx ht'
  have hconstant_integral : (∫ x in D, K) =
      (2:ℝ)^n * (volume D).toReal * ∫ z in D, G z := by
    dsimp only [K]
    simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    ring
  by_cases hhalf : t ≤ (1/2:ℝ)
  · have ht' : t ∈ Icc (0:ℝ) (1/2:ℝ) := ⟨ht.1, hhalf⟩
    have houter : (∫ z in D, ∫ x in D, H x z) ≤ ∫ z in D, K := by
      apply setIntegral_mono_on hcol hKint hDmeas
      intro z hz
      exact hfirst z hz ht'
    have hswap : (∫ x in D, ∫ z in D, H x z) =
        ∫ z in D, ∫ x in D, H x z := by
      calc
        (∫ x in D, ∫ z in D, H x z) =
            ∫ x in D, ∫ z in D, H z x :=
          integral_integral_swap (f := H) hprod
        _ = ∫ z in D, ∫ x in D, H x z := rfl
    rw [hswap]
    exact houter.trans_eq hconstant_integral
  · have ht' : t ∈ Icc (1/2:ℝ) 1 := ⟨by linarith, ht.2⟩
    have houter : (∫ x in D, ∫ z in D, H x z) ≤ ∫ x in D, K := by
      apply setIntegral_mono_on hrow hKint hDmeas
      intro x hx
      exact hsecond x hx ht'
    exact houter.trans_eq hconstant_integral

private theorem smooth_convex_fixed_time_gradient_integral_bounds {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hbounded : Bornology.IsBounded D)
    (hconv : Convex ℝ D) (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f) :
    (∀ t ∈ Icc (0:ℝ) (1/2:ℝ),
      (∫ x in D, ∫ z in D,
        ‖PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ≤
        (2:ℝ)^n * (volume D).toReal *
          ∫ z in D, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ∧
    (∀ t ∈ Icc (1/2:ℝ) 1,
      (∫ x in D, ∫ z in D,
        ‖PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ≤
        (2:ℝ)^n * (volume D).toReal *
          ∫ z in D, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖) := by
  constructor
  · intro t ht
    exact smooth_convex_fixed_time_gradient_integral_bound_at D hD hbounded hconv f hf
      (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1, le_trans ht.2 (by norm_num)⟩)
  · intro t ht
    exact smooth_convex_fixed_time_gradient_integral_bound_at D hD hbounded hconv f hf
      (show t ∈ Icc (0:ℝ) 1 from
        ⟨le_trans (by norm_num : (0:ℝ) ≤ 1/2) ht.1, ht.2⟩)

/-! The first estimate includes two fixed-time `E²` gradient bounds from the
changes of variables. -/
private theorem dr88_smooth_source_exports {n : ℕ} (_hn : 1 ≤ n) (y : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (f : PParabolic.Space n → ℝ) (U : Set (PParabolic.Space n)) (hU : IsOpen U)
    (hKU : closure (Metric.ball y R) ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    (∀ x ∈ Metric.ball y R, ∀ z ∈ Metric.ball y R, |f x-f z| ≤
      (∫ t in (0:ℝ)..1,
        ‖PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) *
          ‖PParabolic.HilbertVec.ofVec (z-x)‖) ∧
    (∀ t ∈ Icc (0:ℝ) (1/2:ℝ),
      (∫ x in Metric.ball y R, ∫ z in Metric.ball y R,
        ‖PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ≤
        (2:ℝ)^n * (volume (Metric.ball y R)).toReal *
          ∫ z in Metric.ball y R,
            ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ∧
    (∀ t ∈ Icc (1/2:ℝ) 1,
      (∫ x in Metric.ball y R, ∫ z in Metric.ball y R,
        ‖PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ≤
        (2:ℝ)^n * (volume (Metric.ball y R)).toReal *
          ∫ z in Metric.ball y R,
            ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ∧
    (∫ x in Metric.ball y R, ∫ z in Metric.ball y R, |f x-f z|) ≤
      (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) *
        (volume (Metric.ball y R)).toReal *
          ∫ z in Metric.ball y R,
            ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖ := by
  obtain ⟨F, hF, hvalue, hderiv⟩ :=
    exists_global_c1_equal_on_ball y hR f U hU hKU hf
  have hD : MeasurableSet (Metric.ball y R) := Metric.isOpen_ball.measurableSet
  have hpair : (∫ x in Metric.ball y R, ∫ z in Metric.ball y R, |f x-f z|) =
      ∫ x in Metric.ball y R, ∫ z in Metric.ball y R, |F x-F z| := by
    apply setIntegral_congr_fun hD
    intro x hx
    apply setIntegral_congr_fun hD
    intro z hz
    simp only [hvalue x hx, hvalue z hz]
  have hgrad : (∫ z in Metric.ball y R,
      ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖) =
      ∫ z in Metric.ball y R,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ F z (PParabolic.FunctionSpaces.Internal.basisVec i))‖ := by
    apply setIntegral_congr_fun hD
    intro z hz
    simp only [hderiv z hz]
  have hgradpair {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      (∫ x in Metric.ball y R, ∫ z in Metric.ball y R,
        ‖PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) =
      (∫ x in Metric.ball y R, ∫ z in Metric.ball y R,
        ‖PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ F (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) := by
    apply setIntegral_congr_fun hD
    intro x hx
    apply setIntegral_congr_fun hD
    intro z hz
    have hmem : AffineMap.lineMap x z t ∈ Metric.ball y R :=
      (convex_ball y R).segment_subset hx hz (lineMap_mem_segment ℝ x z ⟨ht.1, ht.2⟩)
    change ‖PParabolic.HilbertVec.ofVec (fun i =>
      fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖ =
      ‖PParabolic.HilbertVec.ofVec (fun i =>
        fderiv ℝ F (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖
    rw [hderiv (AffineMap.lineMap x z t) hmem]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx z hz
    have hseg := c1_segment_abs_sub_le_gradient F hF x z
    have hvalx := hvalue x hx
    have hvalz := hvalue z hz
    have hsegEq : (∫ t in (0:ℝ)..1,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ F (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) =
        (∫ t in (0:ℝ)..1,
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0:ℝ) 1 := by
        simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
      have hpoint := (convex_ball y R).segment_subset hx hz
        (lineMap_mem_segment ℝ x z ⟨ht'.1, ht'.2⟩)
      have hfd := hderiv (AffineMap.lineMap x z t) hpoint
      change ‖PParabolic.HilbertVec.ofVec (fun i =>
        fderiv ℝ F (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖ =
        ‖PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖
      rw [hfd]
    rw [← hvalx, ← hvalz, abs_sub_comm]
    calc
      |F z-F x| ≤
          (∫ t in (0:ℝ)..1,
            ‖PParabolic.HilbertVec.ofVec (fun i =>
              fderiv ℝ F (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) *
              ‖PParabolic.HilbertVec.ofVec (z-x)‖ := hseg
      _ = _ := by rw [hsegEq]
  · intro t ht
    have ht01 : t ∈ Icc (0:ℝ) 1 :=
      ⟨ht.1, le_trans ht.2 (by norm_num : (1/2:ℝ) ≤ 1)⟩
    have hfixed :=
      (smooth_convex_fixed_time_gradient_integral_bounds (Metric.ball y R)
        Metric.isOpen_ball Metric.isBounded_ball (convex_ball y R) F hF).1 t ht
    rw [← hgradpair ht01, ← hgrad] at hfixed
    exact hfixed
  · intro t ht
    have hfixed :=
      (smooth_convex_fixed_time_gradient_integral_bounds (Metric.ball y R)
        Metric.isOpen_ball Metric.isBounded_ball (convex_ball y R) F hF).2 t ht
    rw [← hgradpair ⟨le_trans (by norm_num : (0:ℝ) ≤ 1/2) ht.1, ht.2⟩,
      ← hgrad] at hfixed
    exact hfixed
  · have hsmooth := smooth_cube_double_oscillation_le y R F hF
    rw [← hpair, ← hgrad] at hsmooth
    exact hsmooth

/-- The smooth calculation and the `W¹,¹` conclusions are stated separately,
each quantified over its own datum. -/
private theorem dr88_step1_source_exports {n : ℕ} (_hn : 1 ≤ n) (y : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) :
    (∀ (f : PParabolic.Space n → ℝ) (U : Set (PParabolic.Space n)) (_hU : IsOpen U)
        (_hKU : closure (Metric.ball y R) ⊆ U)
        (_hf : ContDiffOn ℝ 1 f U),
      (∀ x ∈ Metric.ball y R, ∀ z ∈ Metric.ball y R, |f x-f z| ≤
        (∫ t in (0:ℝ)..1,
          ‖PParabolic.HilbertVec.ofVec (fun i =>
            fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) *
            ‖PParabolic.HilbertVec.ofVec (z-x)‖) ∧
      (∀ t ∈ Icc (0:ℝ) (1/2:ℝ),
        ((1-t)^n)⁻¹ ≤ (2:ℝ)^n ∧
        (∀ x ∈ Metric.ball y R, ∀ z ∈ Metric.ball y R,
          AffineMap.lineMap x z t ∈ Metric.ball y R)) ∧
      (∀ t ∈ Icc (0:ℝ) (1/2:ℝ),
        (∫ x in Metric.ball y R, ∫ z in Metric.ball y R,
          ‖PParabolic.HilbertVec.ofVec (fun i =>
            fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ≤
          (2:ℝ)^n * (volume (Metric.ball y R)).toReal *
            ∫ z in Metric.ball y R,
              ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ∧
      (∀ t ∈ Icc (1/2:ℝ) 1,
        (∫ x in Metric.ball y R, ∫ z in Metric.ball y R,
          ‖PParabolic.HilbertVec.ofVec (fun i =>
            fderiv ℝ f (AffineMap.lineMap x z t) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ≤
          (2:ℝ)^n * (volume (Metric.ball y R)).toReal *
            ∫ z in Metric.ball y R,
              ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ∧
      (∫ x in Metric.ball y R, ∫ z in Metric.ball y R, |f x-f z|) ≤
        (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) *
          (volume (Metric.ball y R)).toReal *
            ∫ z in Metric.ball y R,
              ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ∧
    (∀ (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) (ε : ℝ), 0 < ε →
      ∃ g : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
        (∫ x in Metric.ball y R, ‖g x-u x‖) +
          (∑ i : Fin n, ∫ x in Metric.ball y R,
            ‖fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) < ε) ∧
    (∀ (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)),
      (∫ x in Metric.ball y R, ∫ z in Metric.ball y R, |u x-u z|) ≤
        (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) *
          (volume (Metric.ball y R)).toReal *
            ∫ z in Metric.ball y R,
              ‖PParabolic.HilbertVec.ofVec (u.grad z)‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f U hU hKU hf
    obtain ⟨hseg, hfirst, hsecond, hdouble⟩ :=
      dr88_smooth_source_exports _hn y hR f U hU hKU hf
    have hgeom : ∀ t ∈ Icc (0:ℝ) (1/2:ℝ),
        ((1-t)^n)⁻¹ ≤ (2:ℝ)^n ∧
        (∀ x ∈ Metric.ball y R, ∀ z ∈ Metric.ball y R,
          AffineMap.lineMap x z t ∈ Metric.ball y R) := by
      intro t ht
      have htpos : 0 < 1-t := by linarith [ht.2]
      have hinv : (1-t)⁻¹ ≤ 2 :=
        (inv_le_iff_one_le_mul₀ htpos).2 (by nlinarith [ht.2])
      have hpow : ((1-t)^n)⁻¹ ≤ (2:ℝ)^n := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr htpos.le) hinv n
      refine ⟨hpow, ?_⟩
      intro x hx z hz
      exact (convex_ball y R).segment_subset hx hz
        (lineMap_mem_segment ℝ x z ⟨ht.1, by linarith [ht.2]⟩)
    exact ⟨hseg, hgeom, hfirst, hsecond, hdouble⟩
  · intro u ε hε
    exact (w11_cube_pairwise_source_step y hR u).2 ε hε
  · intro u
    exact (w11_cube_pairwise_source_step y hR u).1

end Wiener

namespace Wiener
open MeasureTheory Set

/-- Restrict a pairwise oscillation integral to two level sets. -/
private theorem pair_oscillation_ge_level_product {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A B : Set α)
    (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (f : α → ℝ) (hf : Integrable f μ) {c : ℝ}
    (hvalue : ∀ x ∈ A, ∀ y ∈ B, |f x-f y| = c) :
    c * (μ A).toReal * (μ B).toReal ≤ ∫ x, ∫ y, |f x-f y| ∂μ ∂μ := by
  let P : α × α → ℝ := fun z => |f z.1-f z.2|
  have hp : Integrable P (μ.prod μ) := ((hf.comp_fst μ).sub (hf.comp_snd μ)).abs
  have hb : (∫ z in A ×ˢ B, P z ∂μ.prod μ) ≤ ∫ z, P z ∂μ.prod μ :=
    setIntegral_le_integral hp (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  have heq : (∫ z in A ×ˢ B, P z ∂μ.prod μ) = c * (μ A).toReal * (μ B).toReal := by
    have hconst : (∫ z in A ×ˢ B, P z ∂μ.prod μ) =
        ∫ _z in A ×ˢ B, c ∂μ.prod μ := by
      apply setIntegral_congr_fun₀ (hA.prod hB)
      intro z hz
      exact hvalue z.1 hz.1 z.2 hz.2
    rw [hconst, integral_const, Measure.real, Measure.restrict_apply_univ,
      Measure.prod_prod, ENNReal.toReal_mul, smul_eq_mul]
    ring
  rw [heq, integral_prod _ hp] at hb
  simpa only [P] using hb

end Wiener

namespace Wiener
open MeasureTheory Set

/-- The source capped deficit yields the lower bound on the pair integral. -/
private theorem capped_deficit_pair_lower_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (u : α → ℝ) (hu : AEStronglyMeasurable u μ)
    {k l : ℝ} (hkl : k < l) :
    (l-k) * (μ {x | u x ≤ k}).toReal * (μ {x | l ≤ u x}).toReal ≤
      ∫ x, ∫ y, |min (l-k) (max (l-u x) 0)-min (l-k) (max (l-u y) 0)| ∂μ ∂μ := by
  let v : α → ℝ := fun x => min (l-k) (max (l-u x) 0)
  have hm : AEStronglyMeasurable v μ :=
    (continuous_const.min ((continuous_const.sub continuous_id).max continuous_const)).comp_aestronglyMeasurable hu
  have hv : Integrable v μ := by
    apply (integrable_const (l-k)).mono' hm
    filter_upwards with x
    change ‖min (l-k) (max (l-u x) 0)‖ ≤ l-k
    rw [Real.norm_of_nonneg (le_min (sub_nonneg.mpr hkl.le) (le_max_right _ _))]
    exact min_le_left _ _
  have hA : NullMeasurableSet {x | u x ≤ k} μ :=
    hu.nullMeasurableSet_le aestronglyMeasurable_const
  have hB : NullMeasurableSet {x | l ≤ u x} μ :=
    aestronglyMeasurable_const.nullMeasurableSet_le hu
  apply pair_oscillation_ge_level_product μ _ _ hA hB v hv
  intro x hx y hy
  exact (capped_deficit_level_values hkl hx hy).2.2

end Wiener

namespace Wiener

open MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.SobolevTruncation
open Wiener.SobolevTruncation

/-- Multiplication by a bounded test function is continuous in the L1 pairing. -/
private theorem norm_integral_mul_le_l1
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : AEStronglyMeasurable h μ) {C : ℝ}
    (hbound : ∀ x, ‖h x‖ ≤ C) :
    ‖∫ x, (f x - g x) * h x ∂μ‖ ≤ C * ∫ x, ‖f x - g x‖ ∂μ := by
  have hd : Integrable (fun x => f x - g x) μ := hf.sub hg
  have hp0 := hd.bdd_mul hh (Eventually.of_forall hbound)
  have hp : Integrable (fun x => (f x - g x) * h x) μ :=
    hp0.congr (Eventually.of_forall fun x => by ring)
  calc
    ‖∫ x, (f x - g x) * h x ∂μ‖ ≤ ∫ x, ‖(f x - g x) * h x‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * ‖f x - g x‖ ∂μ := by
      apply integral_mono hp.norm (hd.norm.const_mul C)
      intro x
      change ‖(f x - g x) * h x‖ ≤ C * ‖f x - g x‖
      rw [norm_mul]
      calc
        ‖f x - g x‖ * ‖h x‖ ≤ ‖f x - g x‖ * C :=
          mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)
        _ = C * ‖f x - g x‖ := by ring
    _ = C * ∫ x, ‖f x - g x‖ ∂μ := by rw [integral_const_mul]

/-- Multiplication by a bounded test function is continuous under strong L1 convergence. -/
private theorem tendsto_integral_mul_of_l1
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fseq : ℕ → α → ℝ} {f h : α → ℝ}
    (hfseq : ∀ j, Integrable (fseq j) μ) (hf : Integrable f μ)
    (hh : AEStronglyMeasurable h μ) {C : ℝ}
    (hbound : ∀ x, ‖h x‖ ≤ C)
    (hlim : Tendsto (fun j => ∫ x, ‖fseq j x - f x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, fseq j x * h x ∂μ) atTop
      (𝓝 (∫ x, f x * h x ∂μ)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hprod (j : ℕ) : Integrable (fun x => fseq j x * h x) μ := by
    have h := (hfseq j).bdd_mul hh (Eventually.of_forall hbound)
    exact h.congr (Eventually.of_forall fun x => by ring)
  have hprodF : Integrable (fun x => f x * h x) μ := by
    have h := hf.bdd_mul hh (Eventually.of_forall hbound)
    exact h.congr (Eventually.of_forall fun x => by ring)
  have hdiff (j : ℕ) : Integrable (fun x => fseq j x - f x) μ :=
    (hfseq j).sub hf
  have heq (j : ℕ) :
      (∫ x, fseq j x * h x ∂μ) - (∫ x, f x * h x ∂μ) =
        ∫ x, (fseq j x - f x) * h x ∂μ := by
    rw [← integral_sub (hprod j) hprodF]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  have hR : Tendsto (fun j => C * ∫ x, ‖fseq j x - f x‖ ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  refine squeeze_zero_norm ?_ hR
  intro j
  rw [heq]
  exact norm_integral_mul_le_l1 (hfseq j) hf hh (hbound)

/-- A C1 function has its classical coordinate derivatives as weak derivatives. -/
private theorem hasWeakGradientOn_of_contDiff_one {n : ℕ} {D : Set (PParabolic.Space n)}
    {f : PParabolic.Space n → ℝ} (hf : ContDiff ℝ 1 f) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D f (fun x i => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  intro i ψ hψ hψc hψs
  have hdψ := hψ.differentiable (by simp)
  have hdf : Continuous (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdψc : Continuous (fun x => (fderiv ℝ ψ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := (hdf.mul hψ.continuous).integrable_of_hasCompactSupport
    hψc.mul_left (μ := volume)
  have h2 := (hf.continuous.mul hdψc).integrable_of_hasCompactSupport
    (hψc.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).mul_left (μ := volume)
  have h3 := (hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport
    hψc.mul_left (μ := volume)
  have hg := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hdψ x)
  have hz1 : ∀ x, x ∉ D → f x * (fderiv ℝ ψ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hψs h)), zero_apply, mul_zero]
  have hz2 : ∀ x, x ∉ D → (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i) * ψ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψs h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  exact hg

end Wiener

namespace Wiener

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Smooth cube approximants with simultaneous L1 convergence of values and gradients. -/
private theorem exists_w11_cube_smooth_sequence {n : ℕ} (y : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) :
    ∃ f : ℕ → PParabolic.Space n → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) ∧
      Tendsto (fun j => ∫ x in Metric.ball y R, ‖f j x-u x‖) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun j => ∫ x in Metric.ball y R,
        ‖fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) atTop (𝓝 0) := by
  classical
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hεpos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  let f : ℕ → PParabolic.Space n → ℝ := fun j =>
    Classical.choose (exists_smooth_w11_cube_approximation_error_lt y hR u (hεpos j))
  have hf (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f j) :=
    (Classical.choose_spec (exists_smooth_w11_cube_approximation_error_lt y hR u (hεpos j))).1
  have herr (j : ℕ) :
      (∫ x in Metric.ball y R, ‖f j x-u x‖) +
        ∑ i : Fin n, ∫ x in Metric.ball y R,
          ‖fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖ < ε j :=
    (Classical.choose_spec (exists_smooth_w11_cube_approximation_error_lt y hR u (hεpos j))).2
  have hvalNonneg (j : ℕ) : 0 ≤ ∫ x in Metric.ball y R, ‖f j x-u x‖ :=
    integral_nonneg fun _ => norm_nonneg _
  have hgradNonneg (j : ℕ) (i : Fin n) :
      0 ≤ ∫ x in Metric.ball y R,
        ‖fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖ := integral_nonneg fun _ => norm_nonneg _
  have hvalBound (j : ℕ) : ∫ x in Metric.ball y R, ‖f j x-u x‖ < ε j := by
    have hs : 0 ≤ ∑ i : Fin n, ∫ x in Metric.ball y R,
        ‖fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖ :=
      Finset.sum_nonneg fun i _ => hgradNonneg j i
    linarith only [herr j, hs]
  have hgradBound (j : ℕ) (i : Fin n) :
      ∫ x in Metric.ball y R,
        ‖fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖ < ε j := by
    have hs : ∫ x in Metric.ball y R,
        ‖fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖ ≤
        ∑ i : Fin n, ∫ x in Metric.ball y R,
          ‖fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖ :=
      Finset.single_le_sum (fun i _ => hgradNonneg j i) (Finset.mem_univ i)
    linarith only [herr j, hvalNonneg j, hs]
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨f,hf,?_,?_
⟩
  · apply squeeze_zero (fun j => hvalNonneg j) (fun j => (hvalBound j).le) hεlim
  · intro i
    apply squeeze_zero (fun j => hgradNonneg j i) (fun j => (hgradBound j i).le) hεlim

end Wiener

namespace Wiener

open MeasureTheory Filter
open scoped ENNReal Topology

/-- The weak-gradient graph is closed under L1 convergence on each bounded test pairing. -/
private theorem hasWeakGradientOn_of_tendsto_integral_norm
    {n : ℕ} {D : Set (PParabolic.Space n)} {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    {uSeq : ℕ → PParabolic.Space n → ℝ} {gSeq : ℕ → PParabolic.Space n → PParabolic.Space n}
    (huSeq : ∀ j, IntegrableOn (uSeq j) D) (hu : IntegrableOn u D)
    (hgSeq : ∀ j i, IntegrableOn (fun x => gSeq j x i) D)
    (hg : ∀ i, IntegrableOn (fun x => g x i) D)
    (hweak : ∀ j, PParabolic.FunctionSpaces.HasWeakGradientOn D (uSeq j) (gSeq j))
    (hvalue : Tendsto (fun j => ∫ x in D, ‖uSeq j x-u x‖) atTop (𝓝 0))
    (hgrad : ∀ i, Tendsto (fun j => ∫ x in D, ‖gSeq j x i-g x i‖) atTop (𝓝 0)) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D u g := by
  intro i φ hφ hφc hφs
  let q : PParabolic.Space n → ℝ := fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hqcont : Continuous q :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hqcs : HasCompactSupport q := hφc.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)
  obtain ⟨Kq,hKq⟩ := hqcont.norm.bddAbove_range_of_hasCompactSupport hqcs.norm
  have hleft := tendsto_integral_mul_of_l1
    (μ := volume.restrict D) (fseq := uSeq) (f := u) (h := q)
    (fun j => huSeq j) hu hqcont.aestronglyMeasurable (fun x => hKq (Set.mem_range_self x)) hvalue
  have hφcont : Continuous φ := hφ.continuous
  obtain ⟨Kφ,hKφ⟩ := hφcont.norm.bddAbove_range_of_hasCompactSupport hφc.norm
  have hright : Tendsto (fun j => ∫ x in D, gSeq j x i * φ x) atTop
      (𝓝 (∫ x in D, g x i * φ x)) :=
    tendsto_integral_mul_of_l1 (μ := volume.restrict D)
      (fseq := fun j x => gSeq j x i) (f := fun x => g x i) (h := φ)
      (fun j => hgSeq j i) (hg i) hφcont.aestronglyMeasurable (fun x => hKφ (Set.mem_range_self x)) (hgrad i)
  have heq (j : ℕ) :
      (∫ x in D, uSeq j x * q x) = -(∫ x in D, gSeq j x i * φ x) := by
    exact hweak j i φ hφ hφc hφs
  have hlhs : Tendsto (fun j => -(∫ x in D, gSeq j x i * φ x)) atTop
      (𝓝 (∫ x in D, u x * q x)) := by
    refine hleft.congr ?_
    intro j
    rw [heq j]
  have hEqLimits := tendsto_nhds_unique hlhs hright.neg
  simpa only [q] using hEqLimits

end Wiener

namespace Wiener

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Choose the smooth cube approximants also along a subsequence converging almost everywhere. -/
private theorem exists_w11_cube_smooth_sequence_ae {n : ℕ} (y : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) :
    ∃ f : ℕ → PParabolic.Space n → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) ∧
      Tendsto (fun j => ∫ x in Metric.ball y R, ‖f j x-u x‖) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun j => ∫ x in Metric.ball y R,
        ‖fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖) atTop (𝓝 0)) ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball y R)), Tendsto (fun j => f j x) atTop (𝓝 (u x)) := by
  classical
  obtain ⟨f,hf,hvalue,hgrad⟩ := exists_w11_cube_smooth_sequence y hR u
  let D := Metric.ball y R
  let μ := volume.restrict D
  have hui : Integrable u.toFun μ := memLp_one_iff_integrable.mp u.memLp
  have hfi (j : ℕ) : Integrable (f j) μ :=
    integrableOn_continuous_convex_domain Metric.isBounded_ball (hf j).continuous
  have hdiff (j : ℕ) : Integrable (fun x => f j x-u x) μ := (hfi j).sub hui
  have hmem (j : ℕ) : MemLp (fun x => f j x-u x) 1 μ :=
    memLp_one_iff_integrable.mpr (hdiff j)
  have heq (j : ℕ) : eLpNorm (fun x => f j x-u x) 1 μ =
      ENNReal.ofReal (∫ x in Metric.ball y R, ‖f j x-u x‖) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hdiff j).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hdiff j)]
  have hLp : Tendsto (fun j => eLpNorm (fun x => f j x-u x) 1 μ) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hvalue
    have h' : Tendsto (fun j => ENNReal.ofReal
        (∫ x in Metric.ball y R, ‖f j x-u x‖)) atTop (𝓝 0) := by
      convert h using 1
      · funext j
        rfl
      · rw [ENNReal.ofReal_zero]
    simpa only [heq, ENNReal.ofReal_zero] using h'
  have hmeasure := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1:ℝ≥0∞) ≠ 0)
    hLp).exists_seq_tendsto_ae
  obtain ⟨ms,hms,hae⟩ := hmeasure
  refine ⟨fun j => f (ms j), fun j => hf (ms j), ?_, ?_, hae⟩
  · exact hvalue.comp hms.tendsto_atTop
  · intro i
    exact (hgrad i).comp hms.tendsto_atTop

end Wiener

namespace Wiener

open MeasureTheory Filter
open scoped ENNReal Topology

open Wiener.SobolevTruncation

/-- The fixed smooth cap chain rule in W¹,¹, proved from smooth approximation. -/
private theorem w11_cube_centeredApprox_weak {n : ℕ} (y : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) (c δ : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn (Metric.ball y R)
      (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ (u x))
      (fun x i => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x) * u.grad x i) := by
  classical
  let D := Metric.ball y R
  let μ := volume.restrict D
  obtain ⟨f, hf, hvalue, hgrad, hae⟩ := exists_w11_cube_smooth_sequence_ae y hR u
  let v : ℕ → PParabolic.Space n → ℝ := fun j x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ (f j x)
  let q : PParabolic.Space n → ℝ := fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ (u x)
  let w : ℕ → PParabolic.Space n → PParabolic.Space n := fun j x i =>
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x) * fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)
  let g : PParabolic.Space n → PParabolic.Space n := fun x i => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x) * u.grad x i
  have hui : Integrable u.toFun μ := memLp_one_iff_integrable.mp u.memLp
  have hfi (j : ℕ) : Integrable (f j) μ :=
    integrableOn_continuous_convex_domain Metric.isBounded_ball (hf j).continuous
  have hqmem : MemLp q 1 μ := by
    apply MemLp.of_le u.memLp
    · exact (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff c δ).continuous.comp_aestronglyMeasurable u.memLp.aestronglyMeasurable
    · filter_upwards with x
      change |PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ (u x)| ≤ ‖u x‖
      rw [Real.norm_eq_abs]
      exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredApprox_le c δ (u x)
  have hqint : Integrable q μ := memLp_one_iff_integrable.mp hqmem
  have hvmem (j : ℕ) : MemLp (v j) 1 μ := by
    apply MemLp.of_le (memLp_one_iff_integrable.mpr (hfi j))
    · exact (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff c δ).continuous.comp_aestronglyMeasurable (hfi j).1
    · filter_upwards with x
      change |PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ (f j x)| ≤ ‖f j x‖
      rw [Real.norm_eq_abs]
      exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredApprox_le c δ (f j x)
  have hvint (j : ℕ) : Integrable (v j) μ := memLp_one_iff_integrable.mp (hvmem j)
  have hvalue' : Tendsto (fun j => ∫ x in D, ‖v j x-q x‖) atTop (𝓝 0) := by
    have hbound (j : ℕ) : (∫ x in D, ‖v j x-q x‖) ≤
        ∫ x in D, ‖f j x-u x‖ := by
      apply integral_mono ((hvint j).sub hqint).norm ((hfi j).sub hui).norm
      intro x
      change |PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ (f j x)-PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ (u x)| ≤ |f j x-u x|
      have hLip := PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff c δ) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_deriv_centeredApprox_le c δ)
      simpa only [Real.coe_toNNReal _ zero_le_one, one_mul, Real.norm_eq_abs, dist_eq_norm] using
        hLip.dist_le_mul (f j x) (u x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalue
      (fun j => integral_nonneg fun _ => norm_nonneg _) hbound
  have hdfcont (j : ℕ) (i : Fin n) : Continuous (fun x => fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    ((hf j).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hwcont (j : ℕ) (i : Fin n) : Continuous (fun x => w j x i) := by
    exact ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c δ).comp (hf j).continuous).mul (hdfcont j i)
  have hwint (j : ℕ) (i : Fin n) : Integrable (fun x => w j x i) μ :=
    integrableOn_continuous_convex_domain Metric.isBounded_ball (hwcont j i)
  have hgmeas (i : Fin n) : AEStronglyMeasurable (fun x => g x i) μ := by
    exact ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c δ).comp_aestronglyMeasurable u.memLp.aestronglyMeasurable).mul
      (u.gradMemLp i).aestronglyMeasurable
  have hgmem (i : Fin n) : MemLp (fun x => g x i) 1 μ := by
    apply MemLp.of_le (u.gradMemLp i)
    · exact hgmeas i
    · filter_upwards with x
      dsimp only [g]
      rw [norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c δ (u x))]
      exact mul_le_of_le_one_left (norm_nonneg _) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c δ (u x))
  have hgint (i : Fin n) : Integrable (fun x => g x i) μ := memLp_one_iff_integrable.mp (hgmem i)
  have hweak (j : ℕ) : PParabolic.FunctionSpaces.HasWeakGradientOn D (v j) (w j) := by
    intro i
    have hcomp : ContDiff ℝ 1 (v j) :=
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff c δ).comp ((hf j).of_le (by norm_num))
    have heq (x : PParabolic.Space n) :
        (fderiv ℝ (v j) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = w j x i := by
      have hinner : HasFDerivAt (f j) (fderiv ℝ (f j) x) x :=
        ((hf j).differentiable (by norm_num) x).hasFDerivAt
      have houter : HasDerivAt (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ)
          (deriv (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ) (f j x)) (f j x) :=
        (((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff c δ).differentiable (by norm_num)) (f j x)).hasDerivAt
      have hd := houter.comp_hasFDerivAt x hinner
      change fderiv ℝ (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ ∘ f j) x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rw [hd.fderiv]
      simp only [smul_apply, smul_eq_mul, PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox, w]
    simpa only [heq] using
      (hasWeakGradientOn_of_contDiff_one (D := D) hcomp) i
  have hgrad' : ∀ i : Fin n, Tendsto
      (fun j => ∫ x in D, ‖w j x i-g x i‖) atTop (𝓝 0) := by
    intro i
    let A : ℕ → PParabolic.Space n → ℝ := fun j x =>
      ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x) * (fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i)‖
    let B : ℕ → PParabolic.Space n → ℝ := fun j x =>
      ‖(PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x)-PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x))*u.grad x i‖
    have hdfint (j : ℕ) : Integrable (fun x => fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)) μ :=
      integrableOn_continuous_convex_domain Metric.isBounded_ball (hdfcont j i)
    have hAint (j : ℕ) : Integrable (A j) μ := by
      let a : PParabolic.Space n → ℝ := fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x)
      let d : PParabolic.Space n → ℝ := fun x => fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i
      have hd : Integrable d μ := (hdfint j).sub (memLp_one_iff_integrable.mp (u.gradMemLp i))
      have hameas : AEStronglyMeasurable a μ :=
        ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c δ).comp (hf j).continuous).aestronglyMeasurable
      have hdmeas : AEStronglyMeasurable d μ := hd.1
      have hprod : AEStronglyMeasurable (fun x => a x*d x) μ := hameas.mul hdmeas
      have hbound : ∀ᵐ x ∂μ, ‖a x*d x‖ ≤ ‖d x‖ := by
        filter_upwards with x
        have ha : ‖a x‖ ≤ 1 := by
          dsimp only [a]
          rw [Real.norm_eq_abs, abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c δ (f j x))]
          exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c δ (f j x)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ha
      have hint : Integrable (fun x => a x*d x) μ := hd.norm.mono' hprod hbound
      exact hint.norm.congr (Eventually.of_forall fun x => by
        dsimp only [A, a, d])
    have hBmeas (j : ℕ) : AEStronglyMeasurable (B j) μ := by
      exact (((((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c δ).comp (hf j).continuous).aestronglyMeasurable).sub
        ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c δ).comp_aestronglyMeasurable u.memLp.aestronglyMeasurable)).mul
          (u.gradMemLp i).aestronglyMeasurable).norm
    have hBdom : Integrable (fun x => ‖u.grad x i‖) μ :=
      memLp_one_iff_integrable.mp ((u.gradMemLp i).norm)
    have hBbound (j : ℕ) : ∀ᵐ x ∂μ, ‖B j x‖ ≤ ‖u.grad x i‖ := by
      filter_upwards with x
      dsimp only [B]
      have hfactor : ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x)-PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c δ (f j x), PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c δ (f j x),
          PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c δ (u x), PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c δ (u x)]
      calc
        ‖‖(PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x)-PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x))*u.grad x i‖‖ =
            ‖(PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x)-PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x))*u.grad x i‖ := norm_norm _
        _ = ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x)-PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x)‖ * ‖u.grad x i‖ := norm_mul _ _
        _ ≤ 1 * ‖u.grad x i‖ := mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
        _ = ‖u.grad x i‖ := one_mul _
    have hBlim : ∀ᵐ x ∂μ, Tendsto (fun j => B j x) atTop (𝓝 0) := by
      filter_upwards [hae] with x hx
      have hgs : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x)) atTop (𝓝 (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x))) :=
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c δ).continuousAt.tendsto.comp (hx)
      have hconst : Tendsto (fun _ : ℕ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x)) atTop
          (𝓝 (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x))) := tendsto_const_nhds
      have hmul := (hgs.sub hconst).mul_const (u.grad x i)
      simpa only [B, sub_self, zero_mul, norm_zero] using hmul.norm
    have hBconv' := tendsto_integral_of_dominated_convergence
      (fun x => ‖u.grad x i‖) hBmeas hBdom hBbound hBlim
    have hBconv : Tendsto (fun j => ∫ x in D, B j x) atTop (𝓝 0) := by
      simpa only [μ, integral_zero] using hBconv'
    have hAconv : Tendsto (fun j => ∫ x in D, A j x) atTop (𝓝 0) := by
      have hle (j : ℕ) : (∫ x in D, A j x) ≤
          ∫ x in D, ‖fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖ := by
        apply integral_mono (hAint j) ((hdfint j).sub (memLp_one_iff_integrable.mp (u.gradMemLp i))).norm
        intro x
        dsimp only [A]
        calc
          ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x) * ((fderiv ℝ (f j) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i)‖ =
              ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x)‖ * ‖(fderiv ℝ (f j) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖ := norm_mul _ _
          _ ≤ 1 * ‖(fderiv ℝ (f j) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖ :=
            mul_le_mul_of_nonneg_right (by
              rw [Real.norm_eq_abs, abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c δ (f j x))]
              exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c δ (f j x)) (norm_nonneg _)
          _ = ‖(fderiv ℝ (f j) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i‖ := one_mul _
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgrad i)
        (fun j => integral_nonneg (fun _ => norm_nonneg _)) hle
    have hsum : Tendsto (fun j => (∫ x in D, A j x)+(∫ x in D, B j x)) atTop (𝓝 0) := by
      simpa only [zero_add] using hAconv.add hBconv
    have hfullint (j : ℕ) : Integrable (fun x => ‖w j x i-g x i‖) μ :=
      ((hwint j i).sub (hgint i)).norm
    apply squeeze_zero (fun j => integral_nonneg (fun _ => norm_nonneg _))
      (fun j => ?_ ) hsum
    · have hBint (j : ℕ) : Integrable (B j) μ := hBdom.mono' (hBmeas j) (hBbound j)
      have hpoint (x : PParabolic.Space n) : ‖w j x i-g x i‖ ≤ A j x+B j x := by
        dsimp only [A, B, w, g]
        have heq : PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x) * fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
            PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x) * u.grad x i =
            PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x) * (fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i) +
            (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x)-PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x))*u.grad x i := by ring
        rw [heq]
        calc
          ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x) * (fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i) +
            (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x)-PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x))*u.grad x i‖ ≤
              ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x) * (fderiv ℝ (f j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-u.grad x i)‖+
                ‖(PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (f j x)-PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (u x))*u.grad x i‖ := norm_add_le _ _
          _ = A j x+B j x := rfl
      have hmono := integral_mono (hfullint j) ((hAint j).add (hBint j))
        hpoint
      calc
        (∫ x in D, ‖w j x i-g x i‖) = ∫ x, ‖w j x i-g x i‖ ∂μ := rfl
        _ ≤ ∫ x, (A j x+B j x) ∂μ := hmono
        _ = (∫ x in D, A j x)+(∫ x in D, B j x) := by
          rw [integral_add (hAint j) (hBint j)]
  exact hasWeakGradientOn_of_tendsto_integral_norm
    (fun j => by simpa only [IntegrableOn, μ, D] using memLp_one_iff_integrable.mp (hvmem j))
    (by simpa only [IntegrableOn, μ, D] using hqint)
    (fun j i => by simpa only [IntegrableOn, μ, D] using hwint j i)
    (fun i => by simpa only [IntegrableOn, μ, D] using hgint i)
    hweak hvalue' hgrad'

/-- The centered positive-part chain rule in W¹,¹ on a cube. -/
private theorem w11_cube_centeredPositivePart {n : ℕ} (y : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) (c : ℝ) :
    ∃ v : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R),
      v.toFun = (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x)) ∧
      v.grad = (fun x i => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (u : PParabolic.Space n → ℝ) (u.grad) x i) := by
  classical
  let D := Metric.ball y R
  let μ := volume.restrict D
  let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hδpos (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ] using tendsto_one_div_add_atTop_nhds_zero_nat
  let vseq : ℕ → PParabolic.Space n → ℝ := fun j x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c (δ j) (u x)
  let gseq : ℕ → PParabolic.Space n → PParabolic.Space n := fun j x i =>
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (δ j) (u x) * u.grad x i
  let vlim : PParabolic.Space n → ℝ := fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x)
  let glim : PParabolic.Space n → PParabolic.Space n := fun x i =>
    PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (u : PParabolic.Space n → ℝ) (fun z => u.grad z i) x
  have hvlimMem : MemLp vlim 1 μ :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart u.memLp c
  have hglimMem (i : Fin n) : MemLp (fun x => glim x i) 1 μ := by
    simpa only [glim] using PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient u.memLp.aestronglyMeasurable (u.gradMemLp i) c
  have hvseqMem (j : ℕ) : MemLp (vseq j) 1 μ := by
    apply MemLp.of_le u.memLp
    · exact (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff c (δ j)).continuous.comp_aestronglyMeasurable u.memLp.aestronglyMeasurable
    · filter_upwards with x
      dsimp only [vseq]
      change |PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c (δ j) (u x)| ≤ ‖u x‖
      rw [Real.norm_eq_abs]
      exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredApprox_le c (δ j) (u x)
  have hgseqMem (j : ℕ) (i : Fin n) : MemLp (fun x => gseq j x i) 1 μ := by
    apply MemLp.of_le (u.gradMemLp i)
    · exact ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_continuous c (δ j)).comp_aestronglyMeasurable u.memLp.aestronglyMeasurable).mul
        (u.gradMemLp i).aestronglyMeasurable
    · filter_upwards with x
      dsimp only [gseq]
      rw [norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c (δ j) (u x))]
      exact mul_le_of_le_one_left (norm_nonneg _) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c (δ j) (u x))
  have hvalueMeas (j : ℕ) : AEStronglyMeasurable
      (fun x => ‖vseq j x-vlim x‖) μ := by
    exact (((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff c (δ j)).continuous.comp_aestronglyMeasurable u.memLp.aestronglyMeasurable).sub
      ((by
        have hc : Continuous (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c) := by
          fun_prop [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart]
        exact hc.comp_aestronglyMeasurable u.memLp.aestronglyMeasurable))).norm
  have hvlimMeas : AEStronglyMeasurable vlim μ := hvlimMem.aestronglyMeasurable
  have hvalueBound (j : ℕ) : ∀ᵐ x ∂μ, ‖vseq j x-vlim x‖ ≤ 2*‖u x‖ := by
    filter_upwards with x
    dsimp only [vseq, vlim]
    rw [Real.norm_eq_abs]
    calc
      |PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c (δ j) (u x)-PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x)| ≤
          |PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c (δ j) (u x)|+|PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x)| := abs_sub _ _
      _ ≤ |u x|+|u x| := add_le_add (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredApprox_le c (δ j) (u x))
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_centeredPositivePart_le c (u x))
      _ = 2*‖u x‖ := by rw [Real.norm_eq_abs]; ring
  have huNormInt : Integrable (fun x => 2*‖u x‖) μ :=
    memLp_one_iff_integrable.mp ((u.memLp.norm).const_mul 2)
  have hvalueAE : ∀ᵐ x ∂μ, Tendsto (fun j => ‖vseq j x-vlim x‖) atTop (𝓝 0) := by
    filter_upwards with x
    have ht := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_centeredApprox c (u x)
    have hsub := ht.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => vlim x) atTop (𝓝 (vlim x)))
    simpa only [vseq, vlim, sub_self, norm_zero] using hsub.norm
  have hvalueDCT := tendsto_integral_of_dominated_convergence
    (fun x => 2*‖u x‖) hvalueMeas huNormInt
    (fun j => (hvalueBound j).mono fun x hx => by simpa only [norm_norm] using hx) hvalueAE
  have hvalue : Tendsto (fun j => ∫ x in D, ‖vseq j x-vlim x‖) atTop (𝓝 0) := by
    simpa only [μ, integral_zero] using hvalueDCT
  have hgradMeas (j : ℕ) (i : Fin n) : AEStronglyMeasurable
      (fun x => ‖gseq j x i-glim x i‖) μ := by
    exact ((hgseqMem j i).aestronglyMeasurable.sub (hglimMem i).aestronglyMeasurable).norm
  have hgradBound (j : ℕ) (i : Fin n) : ∀ᵐ x ∂μ,
      ‖gseq j x i-glim x i‖ ≤ 2*‖u.grad x i‖ := by
    filter_upwards with x
    dsimp only [gseq, glim]
    calc
      ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (δ j) (u x) * u.grad x i -
          PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u.toFun (fun z => u.grad z i) x‖ ≤
          ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (δ j) (u x) * u.grad x i‖ +
            ‖PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u.toFun (fun z => u.grad z i) x‖ := norm_sub_le _ _
      _ ≤ ‖u.grad x i‖+‖u.grad x i‖ := by
        have hleft : ‖PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (δ j) (u x) * u.grad x i‖ ≤ ‖u.grad x i‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg c (δ j) (u x))]
          exact mul_le_of_le_one_left (norm_nonneg _) (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one c (δ j) (u x))
        have hright : ‖PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u.toFun (fun z => u.grad z i) x‖ ≤ ‖u.grad x i‖ := by
          dsimp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient]
          by_cases hx : c < u x <;> simp [hx]
        exact add_le_add hleft hright
      _ = 2*‖u.grad x i‖ := by ring
  have hgradNormInt (i : Fin n) : Integrable (fun x => 2*‖u.grad x i‖) μ :=
    memLp_one_iff_integrable.mp (((u.gradMemLp i).norm).const_mul 2)
  have hgradAE (i : Fin n) : ∀ᵐ x ∂μ,
      Tendsto (fun j => ‖gseq j x i-glim x i‖) atTop (𝓝 0) := by
    filter_upwards with x
    have hstep := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_gStep (c := c) hδpos hδlim (u x)
    have hmul := hstep.mul_const (u.grad x i)
    have htarget : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c (δ j) (u x)*u.grad x i) atTop
        (𝓝 (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u.toFun (fun z => u.grad z i) x)) := by
      by_cases hx : c < u x
      · have htargetval : PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u.toFun (fun z => u.grad z i) x = u.grad x i := by
          simp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, hx]
        simpa [htargetval, hx] using hmul
      · have htargetval : PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u.toFun (fun z => u.grad z i) x = 0 := by
          simp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, hx]
        simpa [htargetval, hx] using hmul
    have hsub := htarget.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u.toFun (fun z => u.grad z i) x) atTop
        (𝓝 (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u.toFun (fun z => u.grad z i) x)))
    simpa only [gseq, glim, sub_self, norm_zero] using hsub.norm
  have hgrad (i : Fin n) : Tendsto
      (fun j => ∫ x in D, ‖gseq j x i-glim x i‖) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence
      (fun x => 2*‖u.grad x i‖) (fun j => hgradMeas j i) (hgradNormInt i)
      (fun j => (hgradBound j i).mono fun x hx => by simpa only [norm_norm] using hx) (hgradAE i)
    simpa only [μ, integral_zero] using ht
  have hweak (j : ℕ) : PParabolic.FunctionSpaces.HasWeakGradientOn D (vseq j) (gseq j) := by
    exact w11_cube_centeredApprox_weak y hR u c (δ j)
  have htargetWeak := hasWeakGradientOn_of_tendsto_integral_norm
    (fun j => by simpa only [IntegrableOn, μ, D] using memLp_one_iff_integrable.mp (hvseqMem j))
    (by simpa only [IntegrableOn, μ, D] using memLp_one_iff_integrable.mp hvlimMem)
    (fun j i => by simpa only [IntegrableOn, μ, D] using memLp_one_iff_integrable.mp (hgseqMem j i))
    (fun i => by simpa only [IntegrableOn, μ, D] using memLp_one_iff_integrable.mp (hglimMem i))
    hweak hvalue hgrad
  refine ⟨⟨vlim, glim, hvlimMem, hglimMem, htargetWeak⟩, rfl, ?_⟩
  funext x i
  by_cases hx : c < u x <;> simp [glim, PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, hx]

/-- An L¹ function times a bounded continuous multiplier remains integrable. -/
private theorem integrable_mul_test_l1 {n : ℕ} {D : Set (PParabolic.Space n)} {f h : PParabolic.Space n → ℝ}
    (hf : Integrable f (volume.restrict D)) (hh : Continuous h) (hc : HasCompactSupport h) :
    Integrable (fun x => f x*h x) (volume.restrict D) := by
  obtain ⟨C,hC⟩ := hh.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hbound : ∀ x, ‖h x‖ ≤ C := fun x => hC (Set.mem_range_self x)
  have hi := hf.bdd_mul hh.aestronglyMeasurable (Eventually.of_forall hbound)
  exact hi.congr (Eventually.of_forall fun x => mul_comm _ _)

/-- Linear addition of W¹,¹ weak gradients, using only L¹ product integrability. -/
private theorem weakGradient_add_l1 {n : ℕ} {D : Set (PParabolic.Space n)}
    {u v : PParabolic.Space n → ℝ} {g h : PParabolic.Space n → PParabolic.Space n}
    (hu : MemLp u 1 (volume.restrict D)) (hv : MemLp v 1 (volume.restrict D))
    (hg : ∀ i, MemLp (fun x => g x i) 1 (volume.restrict D))
    (hh : ∀ i, MemLp (fun x => h x i) 1 (volume.restrict D))
    (hgu : PParabolic.FunctionSpaces.HasWeakGradientOn D u g) (hhv : PParabolic.FunctionSpaces.HasWeakGradientOn D v h) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u x+v x) (fun x i => g x i+h x i) := by
  intro i φ hφ hφc hφs
  let μ := volume.restrict D
  let dφ : PParabolic.Space n → ℝ := fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hdφc : Continuous dφ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφs : HasCompactSupport dφ := hφc.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hφcont : Continuous φ := hφ.continuous
  have hprodU : Integrable (fun x => u x*dφ x) μ :=
    integrable_mul_test_l1 (memLp_one_iff_integrable.mp hu) hdφc hdφs
  have hprodV : Integrable (fun x => v x*dφ x) μ :=
    integrable_mul_test_l1 (memLp_one_iff_integrable.mp hv) hdφc hdφs
  have hprodG : Integrable (fun x => g x i*φ x) μ :=
    integrable_mul_test_l1 (memLp_one_iff_integrable.mp (hg i)) hφcont hφc
  have hprodH : Integrable (fun x => h x i*φ x) μ :=
    integrable_mul_test_l1 (memLp_one_iff_integrable.mp (hh i)) hφcont hφc
  have hsumL : Integrable (fun x => (u x+v x)*dφ x) μ := by
    have h := hprodU.add hprodV
    exact h.congr (Eventually.of_forall fun x => by
      change u x*dφ x+v x*dφ x = (u x+v x)*dφ x
      ring)
  have hsumR : Integrable (fun x => (g x i+h x i)*φ x) μ := by
    have hsumInt := hprodG.add hprodH
    exact hsumInt.congr (Eventually.of_forall fun x => by
      change g x i*φ x+h x i*φ x = (g x i+h x i)*φ x
      ring)
  calc
    ∫ x in D, (u x+v x)*(fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
        (∫ x in D, u x*(fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i))+
          ∫ x in D, v x*(fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      change (∫ x, (u x+v x)*dφ x ∂μ) =
        (∫ x, u x*dφ x ∂μ)+(∫ x, v x*dφ x ∂μ)
      calc
        (∫ x, (u x+v x)*dφ x ∂μ) = ∫ x, u x*dφ x+v x*dφ x ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            change (u x+v x)*dφ x = u x*dφ x+v x*dφ x
            ring
        _ = (∫ x, u x*dφ x ∂μ)+(∫ x, v x*dφ x ∂μ) := integral_add hprodU hprodV
    _ = (-(∫ x in D, g x i*φ x))-(∫ x in D, h x i*φ x) := by
      have he1 := hgu i φ hφ hφc hφs
      have he2 := hhv i φ hφ hφc hφs
      calc
        (∫ x in D, u x*(fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i))+
            ∫ x in D, v x*(fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
            (-(∫ x in D, g x i*φ x))+(-(∫ x in D, h x i*φ x)) := by
          rw [he1, he2]
        _ = (-(∫ x in D, g x i*φ x))-(∫ x in D, h x i*φ x) := by ring
    _ = -(∫ x in D, (g x i+h x i)*φ x) := by
      have hpoint : (fun x => (g x i+h x i)*φ x) =
          (fun x => g x i*φ x)+(fun x => h x i*φ x) := by
        funext x
        change (g x i+h x i)*φ x = g x i*φ x+h x i*φ x
        ring
      have heq : (∫ x in D, (g x i+h x i)*φ x) =
          (∫ x in D, g x i*φ x)+(∫ x in D, h x i*φ x) := by
        change (∫ x, (g x i+h x i)*φ x ∂μ) =
          (∫ x, g x i*φ x ∂μ)+(∫ x, h x i*φ x ∂μ)
        rw [hpoint]
        exact integral_add hprodG hprodH
      calc
        (-(∫ x in D, g x i*φ x))-(∫ x in D, h x i*φ x) =
            -((∫ x in D, g x i*φ x)+(∫ x in D, h x i*φ x)) := by ring
        _ = -(∫ x in D, (g x i+h x i)*φ x) := congrArg Neg.neg heq.symm

/-- L¹ weak derivatives are locally integrable on their open domain. -/
private theorem locallyIntegrableOn_of_memLp_one {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {f : PParabolic.Space n → ℝ} (hf : MemLp f 1 (volume.restrict D)) :
    LocallyIntegrableOn f D volume := by
  have hlocal := (hf.locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 1)).locallyIntegrableOn D
  have hmeasure : volume.restrict D ≤ (volume.restrict D).restrict D := by
    rw [Measure.restrict_restrict hD.measurableSet]
    simp
  exact hlocal.mono_measure' hmeasure

private def w11Neg {n : ℕ} {D : Set (PParabolic.Space n)} (u : PParabolic.FunctionSpaces.Internal.W11Function D) : PParabolic.FunctionSpaces.Internal.W11Function D :=
  { toFun := fun x => -u x
    grad := fun x i => -u.grad x i
    memLp := by
      exact (memLp_congr_ae (f := fun x => -u x) (g := -u.toFun)
        (Eventually.of_forall fun _ => rfl)).2 u.memLp.neg
    gradMemLp := fun i => by
      exact (memLp_congr_ae (f := fun x => -u.grad x i)
        (g := -fun x => u.grad x i) (Eventually.of_forall fun _ => rfl)).2
          (u.gradMemLp i).neg
    hasWeakGradient := by
      simpa [Pi.smul_apply, smul_eq_mul, neg_one_mul] using
        PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) u.hasWeakGradient }

private theorem centeredPositivePart_sub_neg_identity (c t : ℝ) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c t - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-c) (-t) = t := by
  unfold PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart
  simp only [neg_neg]
  have h1 : max (t-c) 0 - max (c-t) 0 = t-c := by
    rcases le_total c t with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub]
      ring
  have h2 : max c 0 - max (-c) 0 = c := by
    rcases le_total 0 c with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  rw [show -t - -c = c-t by ring]
  calc
    max (t-c) 0 - max (-c) 0 - (max (c-t) 0 - max c 0) =
        (max (t-c) 0 - max (c-t) 0) + (max c 0 - max (-c) 0) := by ring
    _ = (t-c)+c := by rw [h1, h2]
    _ = t := by ring

/-- In W¹,¹ the weak gradient vanishes on a level set. This is proved by
adding the positive part of `u-c` to the negative of the positive part of
`c-u`, then using uniqueness of distributional derivatives. -/
private theorem w11_gradient_zero_on_level {n : ℕ} (y : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) (c : ℝ) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball y R)),
      u x = c → ∀ i : Fin n, u.grad x i = 0 := by
  let D := Metric.ball y R
  let un := w11Neg u
  obtain ⟨vp, hvp, hgp⟩ := w11_cube_centeredPositivePart y hR u c
  obtain ⟨vm, hvm, hgm⟩ := w11_cube_centeredPositivePart y hR un (-c)
  let vmn := w11Neg vm
  let g : PParabolic.Space n → PParabolic.Space n := fun x i => vp.grad x i + vmn.grad x i
  have hsum : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => vp x + vmn x) g :=
    weakGradient_add_l1 vp.memLp vmn.memLp vp.gradMemLp vmn.gradMemLp
      vp.hasWeakGradient vmn.hasWeakGradient
  have hvalue : (fun x => vp x + vmn x) =ᵐ[volume.restrict D] u.toFun := by
    filter_upwards with x
    change vp.toFun x - vm.toFun x = u.toFun x
    rw [hvp, hvm]
    change PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x) - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-c) (un x) = u x
    change PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (u x) - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-c) (-u x) = u x
    exact centeredPositivePart_sub_neg_identity c (u x)
  have hsumU : PParabolic.FunctionSpaces.HasWeakGradientOn D u.toFun g :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hsum) hvalue (fun _ => EventuallyEq.rfl))
  have hlocU (i : Fin n) : LocallyIntegrableOn (fun x => u.grad x i) D volume :=
    locallyIntegrableOn_of_memLp_one (Metric.isOpen_ball) (u.gradMemLp i)
  have hlocG (i : Fin n) : LocallyIntegrableOn (fun x => g x i) D volume :=
    locallyIntegrableOn_of_memLp_one (Metric.isOpen_ball)
      ((vp.gradMemLp i).add (vmn.gradMemLp i))
  have heq (i : Fin n) :
      (fun x => u.grad x i) =ᵐ[volume.restrict D] fun x => g x i :=
    PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.ae_eq Metric.isOpen_ball (hlocU i) (hlocG i)
      (u.hasWeakGradient i) (hsumU i)
  have hall : ∀ᵐ x ∂(volume.restrict D), ∀ i : Fin n, u.grad x i = g x i :=
    Filter.eventually_all.mpr heq
  filter_upwards [hall] with x hx hxc
  intro i
  have h1 : ¬ c < u x := by rw [hxc]; exact lt_irrefl _
  have h2 : ¬ -c < -u x := by rw [hxc]; exact lt_irrefl _
  have hgzero : g x i = 0 := by
    change vp.grad x i - vm.grad x i = 0
    rw [hgp, hgm]
    have hz1 : PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u.toFun u.grad x i = 0 := by
      change (if x ∈ {z | c < u.toFun z} then u.grad x else 0) i = 0
      simp only [Set.mem_ofPred_eq, if_neg h1, Pi.zero_apply]
    have hz2 : PParabolic.FunctionSpaces.SobolevTruncation.levelGradient (-c) un.toFun un.grad x i = 0 := by
      change (if x ∈ {z | -c < -u.toFun z} then (fun j => -u.grad x j) else 0) i = 0
      simp only [Set.mem_ofPred_eq, if_neg h2, Pi.zero_apply]
    change PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c u.toFun u.grad x i -
      PParabolic.FunctionSpaces.SobolevTruncation.levelGradient (-c) un.toFun un.grad x i = 0
    rw [hz1, hz2]
    simp
  exact (hx i).trans hgzero

private theorem capped_deficit_scalar_identity {k l t : ℝ} (hkl : k < l) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-l) (-t) - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-k) (-t) +
      (max l 0 - max k 0) = min (l-k) (max (l-t) 0) := by
  have h1 : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-l) (-t) = max (l-t) 0 - max l 0 := by
    unfold PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart
    congr 1 <;> ring
  have h2 : PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-k) (-t) = max (k-t) 0 - max k 0 := by
    unfold PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart
    congr 1 <;> ring
  rw [h1, h2]
  by_cases htk : t ≤ k
  · have htl : t ≤ l := htk.trans hkl.le
    rw [max_eq_left (show 0 ≤ l-t by linarith),
      max_eq_left (show 0 ≤ k-t by linarith),
      min_eq_left (show l-k ≤ l-t by linarith)]
    ring
  · by_cases htl : t ≤ l
    · have hkt : k < t := lt_of_not_ge htk
      rw [max_eq_left (show 0 ≤ l-t by linarith),
        max_eq_right (show k-t ≤ 0 by linarith),
        min_eq_right (show l-t ≤ l-k by linarith)]
      ring
    · have hlt : l < t := lt_of_not_ge htl
      rw [max_eq_right (show l-t ≤ 0 by linarith),
        max_eq_right (show k-t ≤ 0 by linarith),
        min_eq_right (show 0 ≤ l-k by linarith)]
      ring

/-- The literal capped deficit belongs to W¹,¹ and has the source strict-band
gradient. The p=1 chain rule is derived by smooth approximation above. -/
private theorem w11_cube_cappedDeficit {n : ℕ} (y : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) {k l : ℝ} (hkl : k < l) :
    ∃ v : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R),
      v.toFun = (fun x => min (l-k) (max (l-u x) 0)) ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball y R)), ∀ i : Fin n,
        v.grad x i = if k < u x ∧ u x < l then -u.grad x i else 0 := by
  classical
  let D := Metric.ball y R
  let un := w11Neg u
  obtain ⟨v1, hv1, hg1⟩ := w11_cube_centeredPositivePart y hR un (-l)
  obtain ⟨v2, hv2, hg2⟩ := w11_cube_centeredPositivePart y hR un (-k)
  let v2n := w11Neg v2
  let c : ℝ := max l 0 - max k 0
  let g0 : PParabolic.Space n → PParabolic.Space n := fun x i => v1.grad x i + v2n.grad x i
  have hsumWeak : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => v1 x + v2n x) g0 :=
    weakGradient_add_l1 v1.memLp v2n.memLp v1.gradMemLp v2n.gradMemLp
      v1.hasWeakGradient v2n.hasWeakGradient
  have hconstMem : MemLp (fun _ : PParabolic.Space n => c) 1 (volume.restrict D) := by
    apply memLp_one_iff_integrable.mpr
    exact integrableOn_const (Metric.isBounded_ball.measure_lt_top.ne)
  have hconstGradMem (i : Fin n) :
      MemLp (fun _ : PParabolic.Space n => (0 : ℝ)) 1 (volume.restrict D) := by
    exact memLp_one_iff_integrable.mpr (by simp)
  have hconstWeak : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun _ : PParabolic.Space n => c)
      (fun _ _ => (0 : ℝ)) := by
    have h := hasWeakGradientOn_of_contDiff_one (D := D)
      (f := fun _ : PParabolic.Space n => c) contDiff_const
    exact (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := h) EventuallyEq.rfl (fun _ => Eventually.of_forall fun _ => by simp))
  have hcapWeak : PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => v1 x + v2n x + c) g0 := by
    have h := weakGradient_add_l1 (v1.memLp.add v2n.memLp) hconstMem
      (fun i => (v1.gradMemLp i).add (v2n.gradMemLp i)) hconstGradMem
      hsumWeak hconstWeak
    simpa [g0, Pi.add_apply] using h
  have hcapMem : MemLp (fun x => v1 x + v2n x + c) 1 (volume.restrict D) :=
    (v1.memLp.add v2n.memLp).add hconstMem
  have hcapGradMem (i : Fin n) : MemLp (fun x => g0 x i) 1 (volume.restrict D) := by
    exact (memLp_congr_ae (f := fun x => g0 x i)
      (g := (fun x => v1.grad x i) + (fun x => v2n.grad x i))
      (Eventually.of_forall fun _ => rfl)).2 ((v1.gradMemLp i).add (v2n.gradMemLp i))
  have hgradAE (i : Fin n) :
      (fun x => g0 x i) =ᵐ[volume.restrict D]
        fun x => if k < u x ∧ u x < l then -u.grad x i else 0 := by
    have hzK := w11_gradient_zero_on_level y hR u k
    have hzL := w11_gradient_zero_on_level y hR u l
    have hformula1 (x : PParabolic.Space n) (i : Fin n) :
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient (-l) un.toFun un.grad x i =
          if u x < l then -u.grad x i else 0 := by
      by_cases hx : u x < l <;> simp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, un, w11Neg, hx]
    have hformula2 (x : PParabolic.Space n) (i : Fin n) :
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient (-k) un.toFun un.grad x i =
          if u x < k then -u.grad x i else 0 := by
      by_cases hx : u x < k <;> simp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, un, w11Neg, hx]
    have hraw (x : PParabolic.Space n) (i : Fin n) :
        g0 x i = (if u x < l then -u.grad x i else 0) -
          (if u x < k then -u.grad x i else 0) := by
      change v1.grad x i - v2.grad x i = _
      rw [hg1, hg2]
      change PParabolic.FunctionSpaces.SobolevTruncation.levelGradient (-l) un.toFun un.grad x i -
        PParabolic.FunctionSpaces.SobolevTruncation.levelGradient (-k) un.toFun un.grad x i = _
      exact congrArg₂ (fun a b : ℝ => a-b) (hformula1 x i) (hformula2 x i)
    filter_upwards [hzK, hzL] with x hk0 hl0
    have heqRaw := hraw x i
    by_cases hKU : k < u x
    · by_cases hUL : u x < l
      · have hnotUK : ¬u x < k := not_lt_of_ge (le_of_lt hKU)
        rw [heqRaw]
        simp [hKU, hUL, hnotUK]
      · by_cases heq : u x = l
        · have hz := hl0 heq i
          have hnotUL : ¬u x < l := by simp [heq]
          have hnotUK : ¬u x < k := by rw [heq]; exact not_lt_of_ge hkl.le
          rw [heqRaw]
          simp [hnotUL, hnotUK]
        · have hgt : l < u x := lt_of_le_of_ne (le_of_not_gt hUL) (fun h => heq h.symm)
          have hnotUL : ¬u x < l := not_lt_of_ge hgt.le
          have hnotUK : ¬u x < k := not_lt_of_ge (le_trans hkl.le hgt.le)
          rw [heqRaw]
          simp [hnotUL, hnotUK]
    · by_cases heq : u x = k
      · have hz := hk0 heq i
        have hnotKU : ¬k < u x := by simp [heq]
        have hnotUK : ¬u x < k := by simp [heq]
        rw [heqRaw]
        simp [heq, hz, hkl]
      · have hlt : u x < k := lt_of_le_of_ne (le_of_not_gt hKU) heq
        rw [heqRaw]
        have hltL : u x < l := lt_trans hlt hkl
        simp [hKU, hlt, hltL]
  let gcap : PParabolic.Space n → PParabolic.Space n := fun x i =>
    if k < u x ∧ u x < l then -u.grad x i else 0
  have hgcapMem (i : Fin n) : MemLp (fun x => gcap x i) 1 (volume.restrict D) :=
    (memLp_congr_ae (hgradAE i)).mp (hcapGradMem i)
  have hcapWeak' : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => v1 x + v2n x + c) gcap :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hcapWeak) EventuallyEq.rfl hgradAE)
  have hvalue (x : PParabolic.Space n) : v1 x + v2n x + c =
      min (l-k) (max (l-u x) 0) := by
    change v1.toFun x - v2.toFun x + c = _
    rw [hv1, hv2]
    change PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-l) (un x) - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-k) (un x) + c = _
    change PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-l) (-u x) - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart (-k) (-u x) + c = _
    exact capped_deficit_scalar_identity (t := u x) hkl
  have hvalueAE : (fun x => v1 x + v2n x + c) =ᵐ[volume.restrict D]
      fun x => min (l-k) (max (l-u x) 0) := Filter.Eventually.of_forall hvalue
  refine ⟨⟨fun x => min (l-k) (max (l-u x) 0), gcap,
    (memLp_congr_ae hvalueAE).mp hcapMem,
    hgcapMem, ?_⟩, rfl, ?_⟩
  · exact (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hcapWeak') hvalueAE (fun _ => EventuallyEq.rfl))
  · exact Filter.Eventually.of_forall fun x i => rfl

local instance _root_.PParabolic.Regularity.Internal.instDecidable_wiener (p : Prop) : Decidable p := Classical.propDecidable p

/-- The cap's L¹ gradient integral is exactly the source strict-band integral. -/
private theorem w11_cube_cappedDeficit_gradient_integral {n : ℕ} (y : PParabolic.Space n)
    {R : ℝ} (hR : 0 < R) (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R))
    {k l : ℝ} (hkl : k < l) :
    ∃ cap : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R),
      cap.toFun = (fun x => min (l-k) (max (l-u x) 0)) ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball y R)), ∀ i : Fin n,
        cap.grad x i = if k < u x ∧ u x < l then -u.grad x i else 0) ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball y R)),
        ‖PParabolic.HilbertVec.ofVec (cap.grad x)‖ =
          if x ∈ {x | x ∈ Metric.ball y R ∧ k < u x ∧ u x < l}
          then ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ else 0) ∧
      (∫ x in Metric.ball y R,
        ‖PParabolic.HilbertVec.ofVec (cap.grad x)‖) =
        ∫ x in {x | x ∈ Metric.ball y R ∧ k < u x ∧ u x < l},
          ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ := by
  classical
  let D := Metric.ball y R
  let μ := volume.restrict D
  let S : Set (PParabolic.Space n) := {x | x ∈ D ∧ k < u x ∧ u x < l}
  obtain ⟨cap, hcap, hgrad⟩ := w11_cube_cappedDeficit y hR u hkl
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have huMeas : AEStronglyMeasurable u.toFun μ := u.memLp.aestronglyMeasurable
  have hband : NullMeasurableSet {x | k < u x ∧ u x < l} μ :=
    (nullMeasurableSet_lt
      (aemeasurable_const : AEMeasurable (fun _ : PParabolic.Space n => k) μ)
      huMeas.aemeasurable).inter
      (nullMeasurableSet_lt huMeas.aemeasurable
        (aemeasurable_const : AEMeasurable (fun _ : PParabolic.Space n => l) μ))
  have hS : NullMeasurableSet S μ := by
    dsimp [S]
    exact hD.nullMeasurableSet.inter hband
  have hucoord (i : Fin n) : Integrable (fun x => u.grad x i) μ :=
    memLp_one_iff_integrable.mp (u.gradMemLp i)
  have huc : Integrable u.grad μ := integrable_pi_iff.mpr hucoord
  have huV : Integrable (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) μ :=
    (PParabolic.HilbertVec.ofVecL n).integrable_comp huc
  have huN : Integrable (fun x => ‖PParabolic.HilbertVec.ofVec (u.grad x)‖) μ := huV.norm
  have hcapcoord (i : Fin n) : Integrable (fun x => cap.grad x i) μ :=
    memLp_one_iff_integrable.mp (cap.gradMemLp i)
  have hcapc : Integrable cap.grad μ := integrable_pi_iff.mpr hcapcoord
  have hcapV : Integrable (fun x => PParabolic.HilbertVec.ofVec (cap.grad x)) μ :=
    (PParabolic.HilbertVec.ofVecL n).integrable_comp hcapc
  have hcapN : Integrable (fun x => ‖PParabolic.HilbertVec.ofVec (cap.grad x)‖) μ := hcapV.norm
  have hmasked : (fun x => ‖PParabolic.HilbertVec.ofVec (cap.grad x)‖) =ᵐ[μ]
      S.indicator (fun x => ‖PParabolic.HilbertVec.ofVec (u.grad x)‖) := by
    filter_upwards [hgrad, ae_restrict_mem hD] with x hxgrad hxD
    by_cases hbandx : k < u x ∧ u x < l
    · have hmem : x ∈ S := ⟨hxD, hbandx.1, hbandx.2⟩
      have hvec : cap.grad x = -u.grad x := by
        funext i
        rw [hxgrad i]
        simp [hbandx]
      simp only [Set.indicator_of_mem hmem]
      rw [hvec]
      change ‖-PParabolic.HilbertVec.ofVec (u.grad x)‖ = _
      rw [norm_neg]
    · have hmem : x ∉ S := fun hs => hbandx ⟨hs.2.1, hs.2.2⟩
      have hvec : cap.grad x = 0 := by
        funext i
        rw [hxgrad i]
        simp [hbandx]
      simp only [Set.indicator_of_notMem hmem]
      rw [hvec]
      simp
  have hnorm : ∀ᵐ x ∂μ,
      ‖PParabolic.HilbertVec.ofVec (cap.grad x)‖ =
        if x ∈ S then ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ else 0 := by
    filter_upwards [hmasked] with x hx
    by_cases hs : x ∈ S
    · simpa [hs] using hx
    · simpa [hs] using hx
  have hint : (∫ x in D, ‖PParabolic.HilbertVec.ofVec (cap.grad x)‖) =
      ∫ x in D, S.indicator (fun x => ‖PParabolic.HilbertVec.ofVec (u.grad x)‖) x := by
    rw [integral_congr_ae hmasked]
  refine ⟨cap, hcap, hgrad, hnorm, ?_⟩
  calc
    (∫ x in D, ‖PParabolic.HilbertVec.ofVec (cap.grad x)‖) =
        ∫ x in D, S.indicator (fun x => ‖PParabolic.HilbertVec.ofVec (u.grad x)‖) x := hint
    _ = ∫ x in S, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ ∂μ := by
      exact integral_indicator₀ hS
    _ = ∫ x in S, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ ∂volume := by
      rw [show μ.restrict S = volume.restrict S from
        Measure.restrict_restrict_of_subset (fun _ hx => hx.1)]

/-- The cap construction, level values, restricted pair integral, and source
level-set estimate. -/
private theorem dr88_step2_source_exports {n : ℕ} (_hn : 1 ≤ n) (y : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R))
    {k l : ℝ} (hkl : k < l) :
    ∃ cap : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R),
      cap.toFun = (fun x => min (l-k) (max (l-u x) 0)) ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball y R)), ∀ i : Fin n,
        cap.grad x i = if k < u x ∧ u x < l then -u.grad x i else 0) ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball y R)),
        ‖PParabolic.HilbertVec.ofVec (cap.grad x)‖ =
          if x ∈ {x | x ∈ Metric.ball y R ∧ k < u x ∧ u x < l}
          then ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ else 0) ∧
      (∫ x in Metric.ball y R, ‖PParabolic.HilbertVec.ofVec (cap.grad x)‖) =
        ∫ x in {x | x ∈ Metric.ball y R ∧ k < u x ∧ u x < l},
          ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ ∧
      (∀ x ∈ {x | x ∈ Metric.ball y R ∧ u x ≤ k},
        ∀ z ∈ {z | z ∈ Metric.ball y R ∧ l ≤ u z},
          |cap x-cap z| = l-k) ∧
      ((l-k) * (volume {x | x ∈ Metric.ball y R ∧ u x ≤ k}).toReal *
        (volume {x | x ∈ Metric.ball y R ∧ l ≤ u x}).toReal ≤
        ∫ x in Metric.ball y R, ∫ z in Metric.ball y R, |cap x-cap z|) ∧
      ((∫ x in Metric.ball y R, ∫ z in Metric.ball y R, |cap x-cap z|) ≤
        (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) *
          (volume (Metric.ball y R)).toReal *
            ∫ x in {x | x ∈ Metric.ball y R ∧ k < u x ∧ u x < l},
              ‖PParabolic.HilbertVec.ofVec (u.grad x)‖) ∧
      ((l-k) * (volume {x | x ∈ Metric.ball y R ∧ u x ≤ k}).toReal *
        (volume {x | x ∈ Metric.ball y R ∧ l ≤ u x}).toReal ≤
        (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) *
          (volume (Metric.ball y R)).toReal *
            ∫ x in {x | x ∈ Metric.ball y R ∧ k < u x ∧ u x < l},
              ‖PParabolic.HilbertVec.ofVec (u.grad x)‖) := by
  classical
  let D := Metric.ball y R
  let μ := volume.restrict D
  let A : Set (PParabolic.Space n) := {x | x ∈ D ∧ u x ≤ k}
  let B : Set (PParabolic.Space n) := {x | x ∈ D ∧ l ≤ u x}
  let S : Set (PParabolic.Space n) := {x | x ∈ D ∧ k < u x ∧ u x < l}
  obtain ⟨cap, hcap, hgrad, hnorm, hgradInt⟩ :=
    w11_cube_cappedDeficit_gradient_integral y hR u hkl
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hμA : μ {x | u x ≤ k} = volume A := by
    dsimp [μ, A]
    rw [Measure.restrict_apply' hD]
    congr 1
    ext x
    simp [and_comm]
  have hμB : μ {x | l ≤ u x} = volume B := by
    dsimp [μ, B]
    rw [Measure.restrict_apply' hD]
    congr 1
    ext x
    simp [and_comm]
  have hvalues : ∀ x ∈ A, ∀ z ∈ B, |cap x-cap z| = l-k := by
    intro x hx z hz
    have hv := capped_deficit_level_values hkl hx.2 hz.2
    rw [hcap]
    exact hv.2.2
  have hμfinite : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hlow := capped_deficit_pair_lower_bound μ u.toFun u.memLp.aestronglyMeasurable hkl
  have hlow' : (l-k) * (volume A).toReal * (volume B).toReal ≤
      ∫ x in D, ∫ z in D, |cap x-cap z| := by
    rw [hμA, hμB] at hlow
    simpa only [μ, hcap] using hlow
  have hhigh := w11_cube_double_oscillation_le y hR cap
  have hhigh' : (∫ x in D, ∫ z in D, |cap x-cap z|) ≤
      (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' D) *
        (volume D).toReal *
          ∫ x in S, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ := by
    rw [hgradInt] at hhigh
    exact hhigh
  refine ⟨cap, hcap, hgrad, hnorm, hgradInt, ?_, ?_, hhigh', ?_⟩
  · simpa only [A, B, D] using hvalues
  · simpa only [μ, hcap, D, A, B] using hlow'
  · exact hlow'.trans hhigh'

/-- The source level sets satisfy the cube level-set bound. -/
theorem _root_.PParabolic.Regularity.Internal.w11_cube_level_set_inequality {n : ℕ} (_hn : 1 ≤ n)
    (y : PParabolic.Space n) {R : ℝ} (hR : 0 < R)
    (u : PParabolic.FunctionSpaces.Internal.W11Function (Metric.ball y R)) {k l : ℝ} (hkl : k < l) :
    (l-k) * (volume {x | x ∈ Metric.ball y R ∧ u x ≤ k}).toReal *
      (volume {x | x ∈ Metric.ball y R ∧ l ≤ u x}).toReal ≤
      (2:ℝ)^n * Metric.diam (PParabolic.HilbertVec.ofVecL n '' Metric.ball y R) *
        (volume (Metric.ball y R)).toReal *
          ∫ x in {x | x ∈ Metric.ball y R ∧ k < u x ∧ u x < l},
            ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ := by
  obtain ⟨cap, _, _, _, _, _, _, _, hfinal⟩ := Wiener.dr88_step2_source_exports _hn y hR u hkl
  exact hfinal

end Wiener
