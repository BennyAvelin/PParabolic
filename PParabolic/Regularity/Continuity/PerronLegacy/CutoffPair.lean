/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.Analysis.SpatialLpMollification
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology Convolution ContDiff
namespace Wiener.LocalEnergy.Degenerate

/-- The clamp in the source's spatial and time ramps. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp (s : ℝ) : ℝ := max 0 (min s 1)

/-- The max-norm spatial ramp between the radii `R'` and `R''`. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp {n : ℕ} (x₀ : PParabolic.Space n) (R' R'' : ℝ)
    (x : PParabolic.Space n) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((R'' - dist x x₀) / (R'' - R'))

/-- The bottom time ramp between the scales `R'^p` and `R''^p`. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp (p : PParabolic.Exponent) (t₀ R' R'' : ℝ)
    (t : ℝ) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t - (t₀ - R'' ^ p.val)) / (R'' ^ p.val - R' ^ p.val))

/-- A literal linear top ramp, with plateau ending at `t₀ + c` and support
ending at `t₀ + d`. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp (t₀ c d : ℝ) (t : ℝ) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t₀ + d - t) / (d - c))

/-- The full source ramp product, before the separated spatial and time
mollifications. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRampProduct {n : ℕ} (p : PParabolic.Exponent) (x₀ : PParabolic.Space n)
    (t₀ R' R'' c d : ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' z.1 *
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' z.2 * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d z.2)

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp (p : PParabolic.Exponent) (t₀ R' R'' c d t : ℝ) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' t * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d t

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp (p : PParabolic.Exponent) : ℝ :=
  p.val * min 1 ((3/4:ℝ)^(p.val-1))

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius (r : ℝ) (j : ℕ) : ℝ :=
  r * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta (r : ℝ) (j : ℕ) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j - PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius (r : ℝ) (j : ℕ) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j - 7*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/8

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius (r : ℝ) (j : ℕ) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j - 3*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/4

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius (r : ℝ) (j : ℕ) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j - PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/4

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius (r : ℝ) (j : ℕ) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j - PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/8

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers (r : ℝ) (hr : 0 < r) (j : ℕ) :
    let rj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
    let rn := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)
    let Δ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j
    Δ = r*(1/8:ℝ)*(1/2:ℝ)^j ∧ 0 < Δ ∧
      rn < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j < rj ∧
      (3/4:ℝ)*r ≤ rn ∧ rj ≤ r := by
  have hgap : r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius j-
      r*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius (j+1)=r*(1/8:ℝ)*(1/2:ℝ)^j := by
    rw [← mul_sub, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_gap]
    ring
  have hΔ : 0 < r*(1/8:ℝ)*(1/2:ℝ)^j := by positivity
  have hlow := mul_le_mul_of_nonneg_left
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds (j+1)).1 hr.le
  have hhigh := mul_le_mul_of_nonneg_left
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardRadius_bounds j).2 hr.le
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius,
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius]
  refine ⟨hgap,by linarith only [hgap,hΔ],?_,?_,?_,?_,?_,?_,?_⟩ <;>
    nlinarith only [hgap,hΔ,hlow,hhigh]

private theorem perron_cutoff_time_gap (p : PParabolic.Exponent) (r x y : ℝ)
    (hr : 0 < r) (hx : (3/4:ℝ)*r ≤ x) (hxy : x ≤ y) :
    0 < p.val * min 1 ((3/4:ℝ)^(p.val-1)) ∧
    (p.val * min 1 ((3/4:ℝ)^(p.val-1))) * r^(p.val-1) * (y-x) ≤
      y^p.val-x^p.val := by
  let c : ℝ := p.val * min 1 ((3/4:ℝ)^(p.val-1)) * r^(p.val-1)
  have hbase : 0 < (3/4:ℝ)*r := mul_pos (by norm_num) hr
  have hpow : 0 < (3/4:ℝ)^(p.val-1) := Real.rpow_pos_of_pos (by norm_num) _
  have hc0 : 0 < p.val * min 1 ((3/4:ℝ)^(p.val-1)) :=
    mul_pos p.pos (lt_min zero_lt_one hpow)
  refine ⟨hc0,?_⟩
  have hxp : 0 < x := hbase.trans_le hx
  have hdiff : DifferentiableOn ℝ (fun z : ℝ => z^p.val) (interior (Set.Icc x y)) := by
    intro z hz
    have hzpos : 0 < z := hxp.trans_le (interior_subset hz).1
    exact (Real.hasDerivAt_rpow_const (p := p.val) (Or.inl hzpos.ne')).differentiableAt.differentiableWithinAt
  have hder : ∀ z ∈ interior (Set.Icc x y), c ≤ deriv (fun z : ℝ => z^p.val) z := by
    intro z hz
    have hz : (3/4:ℝ)*r ≤ z := hx.trans (interior_subset hz).1
    have hmon := Real.rpow_le_rpow hbase.le hz (sub_nonneg.mpr p.one_lt.le)
    have hmin := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) ((3/4:ℝ)^(p.val-1)))
      (Real.rpow_nonneg hr.le (p.val-1))
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/4) hr.le] at hmon
    rw [Real.deriv_rpow_const]
    dsimp only [c]
    nlinarith only [hmin,hmon,p.pos]
  exact (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv
    (Real.continuous_rpow_const p.pos.le).continuousOn hdiff hder x ⟨le_rfl,hxy⟩
      y ⟨hxy,le_rfl⟩ hxy

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_cutoff_power_gap (p : PParabolic.Exponent) (r x y : ℝ)
    (hr : 0 < r) (hx : (3/4:ℝ)*r ≤ x) (hxy : x ≤ y) :
    0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^(p.val-1)*(y-x) ≤ y^p.val-x^p.val := by
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp]
  exact Wiener.LocalEnergy.Degenerate.perron_cutoff_time_gap p r x y hr hx hxy

private theorem perron_spatial_smoothing_preserves_lipschitz {n : ℕ}
    {f : PParabolic.Space n → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hc : HasCompactSupport f) (p : PParabolic.Exponent) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    LipschitzWith L (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hmem : MemLp f p.q volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hκc : Continuous κ := (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
  have hκs : HasCompactSupport κ := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hκ0 : ∀ z, 0 ≤ κ z := PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r
  have hκi : ∫ z, κ z = 1 := PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r
  have hI (x : PParabolic.Space n) : Integrable (fun z => κ z*f (x-z)) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hmem hκc hκs x
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let H : PParabolic.Space n → ℝ := fun z => f (z+x-y)-f z
  have hshift : Continuous (fun z : PParabolic.Space n => z+x-y) :=
    (continuous_id.add continuous_const).sub continuous_const
  have hHcont : Continuous H := (hf.continuous.comp hshift).sub hf.continuous
  have hHmeas : AEStronglyMeasurable H volume := hHcont.aestronglyMeasurable
  have hHbound (z : PParabolic.Space n) : dist (H z) 0 ≤ (L:ℝ)*dist x y := by
    have hz : dist (z+x-y) z = dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    calc
      dist (H z) 0 = dist (f (z+x-y)) (f z) := by simp [H, dist_eq_norm]
      _ ≤ (L:ℝ)*dist (z+x-y) z := hf.dist_le_mul (z+x-y) z
      _ = (L:ℝ)*dist x y := by rw [hz]
  have hIxy :
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x-PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f y =
        (κ ⋆[lsmul ℝ ℝ, volume] H) y := by
    change (∫ z, κ z*f (x-z))-(∫ z, κ z*f (y-z)) =
      ∫ z, κ z*H (y-z)
    rw [← integral_sub (hI x) (hI y)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [H]
    ring_nf
  have hsupport : Function.support κ ⊆ Metric.ball (0 : PParabolic.Space n) (2*r.val) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    exact (PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hz).trans_lt
      (by linarith [r.property])
  have hb := dist_convolution_le (g := H) (x₀ := y) (R := 2*r.val)
      (ε := (L:ℝ)*dist x y) (z₀ := 0)
      (mul_nonneg (NNReal.coe_nonneg L) (dist_nonneg)) hsupport hκ0 hκi hHmeas
      (fun z _hz => hHbound z)
  have hdist : dist (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x)
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f y) =
        dist (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x-
          PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f y) 0 := by
    rw [dist_eq_norm, dist_eq_norm]
    simp
  rw [← hIxy] at hb
  rw [hdist]
  exact hb

private theorem perronRampClamp_lipschitz :
    LipschitzWith 1 PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp := by
  change LipschitzWith 1 (fun s => max 0 (min s 1))
  simpa only [id_eq] using (LipschitzWith.id.min_const (1:ℝ)).const_max (0:ℝ)

private theorem perronRampClamp_range (s : ℝ) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp s ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp s ≤ 1 := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

private theorem perronRampClamp_eq_one {s : ℝ} (hs : 1 ≤ s) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp s = 1 := by
  simp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp, hs]

private theorem perronRampClamp_eq_zero {s : ℝ} (hs : s ≤ 0) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp s = 0 := by
  simp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp, hs]

private theorem perron_affineRamp_lipschitz {a b : ℝ} (hab : a < b) :
    LipschitzWith (Real.toNNReal (1/(b-a)))
      (fun t : ℝ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-a)/(b-a))) := by
  have hlin : LipschitzWith (Real.toNNReal (1/(b-a)))
      (fun t : ℝ => (t-a)/(b-a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hg : 0 < b-a := sub_pos.mpr hab
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : (x-a)/(b-a) - (y-a)/(b-a) = (x-y)/(b-a) := by ring
    rw [hdiff, abs_div, abs_of_pos hg,
      Real.coe_toNNReal (1/(b-a)) (by positivity)]
    have heq : |x-y|/(b-a) = (1/(b-a))*|x-y| := by ring
    rw [heq]
  simpa only [one_mul, Function.comp_def] using perronRampClamp_lipschitz.comp hlin

private theorem perronSpatialRamp_range {n : ℕ} (x₀ : PParabolic.Space n)
    (R' R'' : ℝ) (x : PParabolic.Space n) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x ≤ 1 :=
  perronRampClamp_range _

private theorem perronSpatialRamp_lipschitz {n : ℕ} (x₀ : PParabolic.Space n)
    {R' R'' : ℝ} (hRR : R' < R'') :
    LipschitzWith (Real.toNNReal (1/(R''-R')))
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') := by
  have hneg : LipschitzWith 1 (fun s : ℝ => -s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [id_eq, dist_neg_neg] using (LipschitzWith.id.dist_le_mul x y)
  have hlin := perron_affineRamp_lipschitz (a := -R'') (b := -R') (by linarith)
  have hdist : LipschitzWith 1 (fun x : PParabolic.Space n => dist x x₀) :=
    LipschitzWith.dist_left x₀
  have hcomp := hlin.comp (hneg.comp hdist)
  have hgap : -R' - -R'' = R'' - R' := by ring
  have hcoef : Real.toNNReal (1/(-R'-(-R''))) = Real.toNNReal (1/(R''-R')) := by
    rw [hgap]
  have hfun : (fun x : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
      ((-dist x x₀ - -R'')/(-R'-(-R'')))) = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' := by
    funext x
    simp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp, hgap]
    ring_nf
  have hcomp' : LipschitzWith (Real.toNNReal (1/(R''-R')))
      (fun x : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
        ((-dist x x₀ - -R'')/(-R'-(-R'')))) := by
    simpa only [Function.comp_def, one_mul, mul_one, hcoef] using hcomp
  rw [hfun] at hcomp'
  exact hcomp'

private theorem perronBottomTimeRamp_range (p : PParabolic.Exponent) (t₀ R' R'' t : ℝ)
    :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' t ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' t ≤ 1 := perronRampClamp_range _

private theorem perronBottomTimeRamp_lipschitz (p : PParabolic.Exponent) (t₀ R' R'' : ℝ)
    (hR' : 0 ≤ R') (hRR : R' < R'') :
    LipschitzWith (Real.toNNReal (1/(t₀-R'^p.val-(t₀-R''^p.val))))
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'') := by
  have hpow : R'^p.val < R''^p.val := Real.rpow_lt_rpow hR' hRR p.pos
  have hbase : t₀-R''^p.val < t₀-R'^p.val := by linarith
  have h := perron_affineRamp_lipschitz hbase
  have hwidth : t₀-R'^p.val-(t₀-R''^p.val)=R''^p.val-R'^p.val := by ring
  have hcoef : Real.toNNReal (1/(t₀-R'^p.val-(t₀-R''^p.val))) =
      Real.toNNReal (1/(t₀-R'^p.val-(t₀-R''^p.val))) := rfl
  have hfun : (fun t : ℝ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
      ((t-(t₀-R''^p.val))/(t₀-R'^p.val-(t₀-R''^p.val)))) =
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' := by
    funext t
    simp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp, hwidth]
  simpa only [hfun] using h

private theorem perronTopTimeRamp_range (t₀ c d t : ℝ) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d t ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d t ≤ 1 :=
  perronRampClamp_range _

private theorem perronTopTimeRamp_lipschitz (t₀ c d : ℝ) (hcd : c < d) :
    LipschitzWith (Real.toNNReal (1/(d-c))) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d) := by
  have hneg : LipschitzWith 1 (fun s : ℝ => -s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [id_eq, dist_neg_neg] using (LipschitzWith.id.dist_le_mul x y)
  have h := perron_affineRamp_lipschitz (a := -t₀-d) (b := -t₀-c) (by linarith)
  have hcomp := h.comp hneg
  have hwidth : -t₀-c-(-t₀-d)=d-c := by ring
  have hcoef : Real.toNNReal (1/(-t₀-c-(-t₀-d))) = Real.toNNReal (1/(d-c)) := by
    rw [hwidth]
  have hfun : (fun t : ℝ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
      ((-t-(-t₀-d))/(-t₀-c-(-t₀-d)))) = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d := by
    funext t
    simp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp, hwidth]
    ring_nf
  have hcomp' : LipschitzWith (Real.toNNReal (1/(d-c)))
      (fun t : ℝ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
        ((-t-(-t₀-d))/(-t₀-c-(-t₀-d)))) := by
    simpa only [Function.comp_def, one_mul, mul_one, hcoef] using hcomp
  rw [hfun] at hcomp'
  exact hcomp'

private theorem perronSpatialRamp_eq_one {n : ℕ} (x₀ : PParabolic.Space n)
    {R' R'' : ℝ} (hRR : R' < R'') {x : PParabolic.Space n} (hx : dist x x₀ ≤ R') :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x = 1 := by
  apply perronRampClamp_eq_one
  rw [le_div_iff₀ (sub_pos.mpr hRR)]
  linarith

private theorem perronSpatialRamp_support {n : ℕ} (x₀ : PParabolic.Space n)
    {R' R'' : ℝ} (hRR : R' < R'') :
    Function.support (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') ⊆ Metric.ball x₀ R'' := by
  intro x hx
  rw [Metric.mem_ball]
  by_contra hnot
  have hnum : R''-dist x x₀ ≤ 0 := by linarith
  have harg : (R''-dist x x₀)/(R''-R') ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum (sub_nonneg.mpr hRR.le)
  have hzero := perronRampClamp_eq_zero harg
  exact hx (by simpa [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp] using hzero)

private theorem perronSpatialRamp_hasCompactSupport {n : ℕ} (x₀ : PParabolic.Space n)
    {R' R'' : ℝ} (hRR : R' < R'') :
    HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R'')
  intro x hx
  exact Metric.ball_subset_closedBall (perronSpatialRamp_support x₀ hRR hx)

private theorem perronBottomTimeRamp_eq_zero (p : PParabolic.Exponent) (t₀ R' R'' t : ℝ)
    (hR' : 0 ≤ R') (hRR : R' < R'') (ht : t ≤ t₀-R''^p.val) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' t = 0 := by
  apply perronRampClamp_eq_zero
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith
  · exact sub_nonneg.mpr (Real.rpow_le_rpow hR' hRR.le p.pos.le)

private theorem perronBottomTimeRamp_eq_one (p : PParabolic.Exponent) (t₀ R' R'' t : ℝ)
    (hR' : 0 ≤ R') (hRR : R' < R'') (ht : t₀-R'^p.val ≤ t) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' t = 1 := by
  apply perronRampClamp_eq_one
  have hpow : R'^p.val ≤ R''^p.val := Real.rpow_le_rpow hR' hRR.le p.pos.le
  have hden : 0 < R''^p.val - R'^p.val :=
    sub_pos.mpr (Real.rpow_lt_rpow hR' hRR p.pos)
  rw [le_div_iff₀ hden]
  -- The denominator is positive by strict monotonicity of the positive power.
  nlinarith [ht, hpow]

private theorem perronTopTimeRamp_eq_one {t₀ c d t : ℝ}
    (hcd : c < d) (ht : t ≤ t₀+c) : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d t = 1 := by
  apply perronRampClamp_eq_one
  have hden : 0 < d-c := sub_pos.mpr hcd
  rw [le_div_iff₀ hden]
  linarith

private theorem perronTopTimeRamp_eq_zero {t₀ c d t : ℝ}
    (hcd : c < d) (ht : t₀+d ≤ t) : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d t = 0 := by
  apply perronRampClamp_eq_zero
  have hden : 0 < d-c := sub_pos.mpr hcd
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith
  · exact hden.le

private theorem perron_spatialSmoothing_range {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (x : PParabolic.Space n) :
    0 ≤ PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x ∧
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x ≤ 1 := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hmem : MemLp f p.q volume := hf.memLp_of_hasCompactSupport hc
  have hκc : Continuous κ := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r |>.continuous
  have hκs : HasCompactSupport κ := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hκi : Integrable κ := hκc.integrable_of_hasCompactSupport hκs
  have hi : Integrable (fun z => κ z * f (x-z)) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hmem hκc hκs x
  constructor
  · change 0 ≤ ∫ z, κ z * f (x-z)
    exact integral_nonneg (fun z => mul_nonneg
      (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r z) (hf01 (x-z)).1)
  · change (∫ z, κ z * f (x-z)) ≤ 1
    calc
      (∫ z, κ z * f (x-z)) ≤ ∫ z, κ z := by
        apply integral_mono hi hκi
        intro z
        exact mul_le_of_le_one_right
          (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r z) (hf01 (x-z)).2
      _ = 1 := PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r

private theorem perron_timeSmoothing_range (ε : {r : ℝ // 0 < r})
    {f : ℝ → ℝ} (hf : Continuous f)
    (hf01 : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (t : ℝ) :
    0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t ∧ PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t ≤ 1 := by
  have hks : HasCompactSupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) :=
    PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε
  have hsupport : Function.support
      (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s * f (t-s)) ⊆ tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) := by
    intro s hs
    exact subset_tsupport _ (fun hk => hs (by simp [hk]))
  have hc : HasCompactSupport (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s * f (t-s)) :=
    HasCompactSupport.of_support_subset_isCompact hks.isCompact hsupport
  have hi : Integrable (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s * f (t-s)) :=
    ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous.mul
      (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hc
  have hk : Integrable (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) := PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeKernel ε
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral]
  constructor
  · exact integral_nonneg (fun s => mul_nonneg
      (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε s) (hf01 (t-s)).1)
  · calc
      (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s * f (t-s)) ≤ ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s := by
        apply integral_mono hi hk
        intro s
        exact mul_le_of_le_one_right (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε s) (hf01 (t-s)).2
      _ = 1 := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel ε

private theorem perron_spatialSmoothing_compact {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hc : HasCompactSupport f) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) := by
  exact (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r).convolution
    (L := lsmul ℝ ℝ) hc

private theorem perron_timeSmoothing_compact {f : ℝ → ℝ}
    (hc : HasCompactSupport f) (ε : {r : ℝ // 0 < r}) :
    HasCompactSupport (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f) := by
  exact (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε).convolution
    (L := lsmul ℝ ℝ) hc

private theorem perron_timeSmoothing_lipschitz (p : PParabolic.Exponent)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (hc : HasCompactSupport f)
    (ε : {r : ℝ // 0 < r}) :
    LipschitzWith L (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f) := by
  have hmem : MemLp f p.q volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hκc : Continuous (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous
  have hκs : HasCompactSupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) :=
    PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε
  have hκ0 : ∀ z, 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε z := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel_nonneg ε
  have hκi : ∫ z, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε z = 1 := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel ε
  have hI (x : ℝ) : Integrable (fun z => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε z*f (x-z)) :=
    hκs.convolutionExists_left (lsmul ℝ ℝ) hκc (hmem.locallyIntegrable Fact.out) x
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let H : ℝ → ℝ := fun z => f (z+x-y)-f z
  have hshift : Continuous (fun z : ℝ => z+x-y) :=
    (continuous_id.add continuous_const).sub continuous_const
  have hHcont : Continuous H := (hf.continuous.comp hshift).sub hf.continuous
  have hHmeas : AEStronglyMeasurable H volume := hHcont.aestronglyMeasurable
  have hHbound (z : ℝ) : dist (H z) 0 ≤ (L:ℝ)*dist x y := by
    have hz : dist (z+x-y) z = dist x y := by
      rw [Real.dist_eq, Real.dist_eq]
      congr 1
      ring_nf
    calc
      dist (H z) 0 = dist (f (z+x-y)) (f z) := by simp [H, Real.dist_eq]
      _ ≤ (L:ℝ)*dist (z+x-y) z := hf.dist_le_mul (z+x-y) z
      _ = (L:ℝ)*dist x y := by rw [hz]
  have hIxy :
      PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f x-PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f y =
        (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε ⋆[lsmul ℝ ℝ, volume] H) y := by
    change (∫ z, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε z*f (x-z))-
      (∫ z, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε z*f (y-z)) =
      ∫ z, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε z*H (y-z)
    rw [← integral_sub (hI x) (hI y)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [H]
    ring_nf
  have hsupp : Function.support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) ⊆ Metric.ball (0:ℝ) ε.val := by
    intro z hz
    have hz' : z ∈ Set.Ioo (-ε.val) ε.val := by
      simpa only [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel] using hz
    rw [Metric.mem_ball, dist_zero_right]
    simpa only [Real.norm_eq_abs] using (abs_lt.mpr hz')
  have hb := dist_convolution_le (g := H) (x₀ := y) (R := ε.val)
      (ε := (L:ℝ)*dist x y) (z₀ := 0)
      (mul_nonneg (NNReal.coe_nonneg L) (dist_nonneg)) hsupp hκ0 hκi hHmeas
      (fun z _hz => hHbound z)
  have hdist : dist (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f x)
      (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f y) =
        dist (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f x-PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f y) 0 := by
    rw [Real.dist_eq, Real.dist_eq]
    simp
  rw [← hIxy] at hb
  rw [hdist]
  exact hb

private theorem perronCutoffTimeRamp_range (p : PParabolic.Exponent) (t₀ R' R'' c d t : ℝ)
    :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t ≤ 1 := by
  rcases perronBottomTimeRamp_range p t₀ R' R'' t with ⟨hbl,hbu⟩
  rcases perronTopTimeRamp_range t₀ c d t with ⟨htl,htu⟩
  constructor
  · exact mul_nonneg hbl htl
  · dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp]
    nlinarith [mul_le_of_le_one_right hbl htu]

private theorem perronCutoffTimeRamp_lipschitz (p : PParabolic.Exponent) (t₀ R' R'' c d : ℝ)
    (hR' : 0 ≤ R') (hRR : R' < R'') (hcd : c < d) :
    LipschitzWith
      (Real.toNNReal (1/(R''^p.val-R'^p.val)) + Real.toNNReal (1/(d-c)))
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d) := by
  have hbottom := perronBottomTimeRamp_lipschitz p t₀ R' R'' hR' hRR
  have htop := perronTopTimeRamp_lipschitz t₀ c d hcd
  have hrangeB : ∀ t, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' t ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' t ≤ 1 :=
    fun t => perronBottomTimeRamp_range p t₀ R' R'' t
  have hrangeT : ∀ t, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d t ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d t ≤ 1 := fun t => perronTopTimeRamp_range t₀ c d t
  have hprod := PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_mul_unit_cutoffs hbottom htop hrangeB hrangeT
  have hwidth : t₀-R'^p.val-(t₀-R''^p.val) = R''^p.val-R'^p.val := by ring
  change LipschitzWith _ (fun t =>
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' t * PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d t)
  rw [← hwidth]
  exact hprod

private theorem perronCutoffTimeRamp_hasCompactSupport (p : PParabolic.Exponent)
    (t₀ R' R'' c d : ℝ) (hR' : 0 ≤ R') (hRR : R' < R'') (hcd : c < d) :
    HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d) := by
  have hsupport : Function.support (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d) ⊆
      Set.Ioo (t₀-R''^p.val) (t₀+d) := by
    intro t ht
    change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t ≠ 0 at ht
    have hbt : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' t ≠ 0 :=
      (mul_ne_zero_iff.mp (by simpa only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp] using ht)).1
    have htt : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d t ≠ 0 :=
      (mul_ne_zero_iff.mp (by simpa only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp] using ht)).2
    constructor
    · by_contra hn
      have hz := perronBottomTimeRamp_eq_zero p t₀ R' R'' t hR' hRR (le_of_not_gt hn)
      exact hbt hz
    · by_contra hn
      have hz := perronTopTimeRamp_eq_zero hcd (le_of_not_gt hn)
      exact htt hz
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  exact hsupport.trans Ioo_subset_Icc_self

private theorem perronCutoffTimeRamp_support_subset (p : PParabolic.Exponent)
    (t₀ R' R'' c d : ℝ) (hR' : 0 ≤ R') (hRR : R' < R'') (hcd : c < d) :
    Function.support (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d) ⊆
      Set.Ioo (t₀-R''^p.val) (t₀+d) := by
  intro t ht
  change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t ≠ 0 at ht
  have hbt : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ R' R'' t ≠ 0 :=
    (mul_ne_zero_iff.mp (by simpa only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp] using ht)).1
  have htt : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ c d t ≠ 0 :=
    (mul_ne_zero_iff.mp (by simpa only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp] using ht)).2
  constructor
  · by_contra hn
    have hz := perronBottomTimeRamp_eq_zero p t₀ R' R'' t hR' hRR (le_of_not_gt hn)
    exact hbt hz
  · by_contra hn
    have hz := perronTopTimeRamp_eq_zero hcd (le_of_not_gt hn)
    exact htt hz

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial {n : ℕ}
    (x₀ : PParabolic.Space n) (R' R'' : ℝ) (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) : PParabolic.Space n → ℝ :=
  PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'')

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime (p : PParabolic.Exponent) (t₀ R' R'' c d : ℝ)
    (δ : {r : ℝ // 0 < r}) : ℝ → ℝ :=
  PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d)

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair {n : ℕ} (p : PParabolic.Exponent) (x₀ : PParabolic.Space n)
    (t₀ R' R'' c d : ℝ) (δx : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (δt : {r : ℝ // 0 < r}) (z : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δx)
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ R' R'' c d δt) z

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff {n : ℕ} (p : PParabolic.Exponent) (r : ℝ)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ)
    (δx : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (δt : {r : ℝ // 0 < r}) : PParabolic.Space n × ℝ → ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair p x₀ t₀
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j)
    (r^p.val/8) (r^p.val/4) δx δt

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff {n : ℕ} (p : PParabolic.Exponent) (r : ℝ)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ)
    (δx : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (δt : {r : ℝ // 0 < r}) : PParabolic.Space n × ℝ → ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair p x₀ t₀
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j)
    (r^p.val/2) (r^p.val) δx δt

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer (p : PParabolic.Exponent) (r : ℝ) (j : ℕ) : ℝ :=
  min (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val)
   (min (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val)
   (min (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val)
   (min (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)^p.val)
   (min (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val)
        (r^p.val/8)))))

private theorem perron_source_cutoff_time_buffers (p : PParabolic.Exponent) (r : ℝ)
    (hr : 0 < r) (j : ℕ) : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer p r j := by
  have hg := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hg with ⟨hΔ,hΔ0,hnη,hη,hecross,hζ,hζr,hrn,hrj⟩
  have hrn0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by nlinarith
  have hrj0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j := by nlinarith
  have hηi0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j := lt_trans hrn0 hnη
  have hηo0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j := lt_trans hηi0 hη
  have hζi0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j := lt_trans hηo0 hecross
  have hζo0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j := lt_trans hζi0 hζ
  have hηgap : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j ^ p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j ^ p.val :=
    sub_pos.mpr (Real.rpow_lt_rpow hηi0.le hη p.pos)
  have hζgap : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j ^ p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j ^ p.val :=
    sub_pos.mpr (Real.rpow_lt_rpow hζi0.le hζ p.pos)
  have hcross : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j ^ p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j ^ p.val :=
    sub_pos.mpr (Real.rpow_lt_rpow hηo0.le hecross p.pos)
  have hbottom : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j ^ p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) ^ p.val :=
    sub_pos.mpr (Real.rpow_lt_rpow hrn0.le hnη p.pos)
  have hlateral : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j ^ p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j ^ p.val :=
    sub_pos.mpr (Real.rpow_lt_rpow hζo0.le hζr p.pos)
  have htop : 0 < r^p.val/8 := by positivity
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer]
  exact lt_min hηgap (lt_min hζgap (lt_min hcross (lt_min hbottom (lt_min hlateral htop))))


@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius (r : ℝ) (hr : 0 < r) (j : ℕ) :
    PParabolic.Analysis.Internal.SpatialLpMollification.Radius :=
  ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/128, by
    obtain ⟨_,hΔ,_,_,_,_,_,_,_⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
    exact div_pos hΔ (by norm_num)⟩

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius (p : PParabolic.Exponent) (r : ℝ) (hr : 0 < r) (j : ℕ) :
    {r : ℝ // 0 < r} :=
  ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer p r j/16, by
    exact div_pos (Wiener.LocalEnergy.Degenerate.perron_source_cutoff_time_buffers p r hr j) (by norm_num)⟩

private theorem perron_source_cutoff_time_radius_bounds (p : PParabolic.Exponent) (r : ℝ)
    (hr : 0<r) (j : ℕ) :
    let ε := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j
    0<ε.val ∧
    ε.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val)/8 ∧
    ε.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val)/8 ∧
    ε.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val)/8 ∧
    ε.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)^p.val)/8 ∧
    ε.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val)/8 ∧
    ε.val < (r^p.val/8)/8 := by
  dsimp only
  have hbuf := perron_source_cutoff_time_buffers p r hr j
  have h1 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer p r j ≤
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer]
    exact min_le_left _ _
  have h2 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer p r j ≤
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer p r j ≤
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have h4 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer p r j ≤
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)^p.val := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have h5 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer p r j ≤
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have h6 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer p r j ≤ r^p.val/8 := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeBuffer]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).property
  · rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius]
    nlinarith [hbuf,h1]
  · rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius]
    nlinarith [hbuf,h2]
  · rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius]
    nlinarith [hbuf,h3]
  · rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius]
    nlinarith [hbuf,h4]
  · rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius]
    nlinarith [hbuf,h5]
  · rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius]
    nlinarith [hbuf,h6]


private theorem perronSmoothCutoffSpatial_properties {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) {R' R'' : ℝ} (hRR : R' < R'')
    (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ) ∧
    HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ) ∧
    (∀ x, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ x ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ x ≤ 1) ∧
    LipschitzWith (Real.toNNReal (1/(R''-R')))
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ) := by
  let f := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R''
  have hf : LipschitzWith (Real.toNNReal (1/(R''-R'))) f :=
    perronSpatialRamp_lipschitz x₀ hRR
  have hc : HasCompactSupport f := perronSpatialRamp_hasCompactSupport x₀ hRR
  have hmem : MemLp f p.q volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ f) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hmem δ
  have hcs : HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ f) :=
    perron_spatialSmoothing_compact hc δ
  have h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := perronSpatialRamp_range x₀ R' R''
  have hrange := perron_spatialSmoothing_range p hf.continuous hc h01 δ
  have hlip := perron_spatial_smoothing_preserves_lipschitz hf hc p δ
  exact ⟨hsm,hcs,hrange,hlip⟩

private theorem perronSmoothCutoffTime_properties (p : PParabolic.Exponent) (t₀ R' R'' c d : ℝ)
    (hR' : 0 ≤ R') (hRR : R' < R'') (hcd : c < d)
    (δ : {r : ℝ // 0 < r}) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ R' R'' c d δ) ∧
    HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ R' R'' c d δ) ∧
    (∀ t, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ R' R'' c d δ t ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ R' R'' c d δ t ≤ 1) ∧
    LipschitzWith
      (Real.toNNReal (1/(R''^p.val-R'^p.val)) + Real.toNNReal (1/(d-c)))
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ R' R'' c d δ) := by
  let f := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d
  have hf : LipschitzWith
      (Real.toNNReal (1/(R''^p.val-R'^p.val)) + Real.toNNReal (1/(d-c))) f :=
    perronCutoffTimeRamp_lipschitz p t₀ R' R'' c d hR' hRR hcd
  have hc : HasCompactSupport f :=
    perronCutoffTimeRamp_hasCompactSupport p t₀ R' R'' c d hR' hRR hcd
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δ f) :=
    PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeSmoothing δ hf.continuous.locallyIntegrable
  have hcs : HasCompactSupport (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δ f) :=
    perron_timeSmoothing_compact hc δ
  have h01 : ∀ t, 0 ≤ f t ∧ f t ≤ 1 :=
    fun t => perronCutoffTimeRamp_range p t₀ R' R'' c d t
  have hrange := perron_timeSmoothing_range δ hf.continuous h01
  have hlip := perron_timeSmoothing_lipschitz p hf hc δ
  exact ⟨hsm,hcs,hrange,hlip⟩

private theorem perron_smoothSpatialGradient_norm_le {n : ℕ} {f : PParabolic.Space n → ℝ}
    {L : ℝ≥0} (hLip : LipschitzWith L f) (x : PParabolic.Space n) :
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ (n:ℝ)*(L:ℝ) := by
  have hDf : ‖fderiv ℝ f x‖ ≤ (L:ℝ) := norm_fderiv_le_of_lipschitz ℝ hLip
  have hcoord (i : Fin n) : |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (L:ℝ) := by
    have hdir : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
    calc
      |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| = ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ f x‖ * ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ := (fderiv ℝ f x).le_opNorm _
      _ ≤ (L:ℝ) * 1 := mul_le_mul hDf hdir (norm_nonneg _) (by positivity)
      _ = (L:ℝ) := by ring
  calc
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ =
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))‖ := rfl
    _ ≤ ∑ i : Fin n, |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| := PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs _
    _ ≤ ∑ _i : Fin n, (L:ℝ) := Finset.sum_le_sum fun i _ => hcoord i
    _ = (n:ℝ)*(L:ℝ) := by simp

private theorem perron_smoothSpatialGradient_sqrt_bound {n : ℕ} {f : PParabolic.Space n → ℝ}
    {L : ℝ≥0} (hLip : LipschitzWith L f) (x : PParabolic.Space n) :
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ Real.sqrt (n:ℝ)*(L:ℝ) := by
  have hDf : ‖fderiv ℝ f x‖ ≤ (L:ℝ) := norm_fderiv_le_of_lipschitz ℝ hLip
  have hcoord (i : Fin n) : |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (L:ℝ) := by
    have hdir : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
    calc
      |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| = ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ f x‖ * ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ := (fderiv ℝ f x).le_opNorm _
      _ ≤ (L:ℝ) * 1 := mul_le_mul hDf hdir (norm_nonneg _) (by positivity)
      _ = (L:ℝ) := by ring
  have hsq : ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^2 ≤ (n:ℝ)*(L:ℝ)^2 := by
    rw [show PParabolic.FunctionSpaces.smoothSpatialGradient f x =
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) from rfl,
      PParabolic.HilbertVec.norm_sq_eq_sum_sq]
    calc
      (∑ i, fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)^2) ≤ ∑ _i : Fin n, (L:ℝ)^2 :=
        Finset.sum_le_sum fun i _ => by
          simpa only [sq_abs] using
            (sq_le_sq₀ (abs_nonneg _) (NNReal.coe_nonneg L)).2 (hcoord i)
      _ = (n:ℝ)*(L:ℝ)^2 := by simp
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hleft : Real.sqrt (‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^2) =
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ := Real.sqrt_sq (norm_nonneg _)
  have hright : Real.sqrt ((n:ℝ)*(L:ℝ)^2) = Real.sqrt (n:ℝ)*(L:ℝ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg L)]
  simpa only [hleft,hright] using hsqrt

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_smooth_cutoff_pair_core {n : ℕ} (p : PParabolic.Exponent) (x₀ : PParabolic.Space n)
    (t₀ R' R'' c d : ℝ) (hR' : 0≤R') (hRR : R'<R'') (hcd : c<d)
    (δx : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (δt : {r : ℝ // 0<r}) :
    let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair p x₀ t₀ R' R'' c d δx δt
    let Lx : ℝ≥0 := Real.toNNReal (1/(R''-R'))
    let Lt : ℝ≥0 := Real.toNNReal (1/(R''^p.val-R'^p.val)) + Real.toNNReal (1/(d-c))
    ContDiff ℝ (⊤:ℕ∞) η ∧ HasCompactSupport η ∧
    LipschitzWith (Lx+Lt) η ∧
    (∀ z, 0≤η z ∧ η z≤1) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤ (n:ℝ)*(Lx:ℝ)) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤ (Lt:ℝ)) := by
  dsimp only
  let ψ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δx
  let φ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ R' R'' c d δt
  have hψ := Wiener.LocalEnergy.Degenerate.perronSmoothCutoffSpatial_properties p x₀ hRR δx
  have hφ := Wiener.LocalEnergy.Degenerate.perronSmoothCutoffTime_properties p t₀ R' R'' c d hR' hRR hcd δt
  have hψlift : LipschitzWith (Real.toNNReal (1/(R''-R'))) (fun z:PParabolic.Space n×ℝ => ψ z.1) := by
    simpa only [ψ, Function.comp_def, mul_one] using hψ.2.2.2.comp
      (LipschitzWith.prod_fst : LipschitzWith 1 (Prod.fst : PParabolic.Space n×ℝ → PParabolic.Space n))
  have hφlift : LipschitzWith
      (Real.toNNReal (1/(R''^p.val-R'^p.val))+Real.toNNReal (1/(d-c)))
      (fun z:PParabolic.Space n×ℝ => φ z.2) := by
    simpa only [φ, Function.comp_def, mul_one] using hφ.2.2.2.comp
      (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : PParabolic.Space n×ℝ → ℝ))
  have hηlip := PParabolic.Equation.Internal.LocalEnergy.Weak.lipschitz_mul_unit_cutoffs
    hψlift hφlift (fun z : PParabolic.Space n×ℝ => hψ.2.2.1 z.1)
      (fun z : PParabolic.Space n×ℝ => hφ.2.2.1 z.2)
  have hηcont : ContDiff ℝ (⊤:ℕ∞) (fun z : PParabolic.Space n×ℝ => ψ z.1*φ z.2) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hψ.1 hφ.1
  have hηcompact : HasCompactSupport (fun z : PParabolic.Space n×ℝ => ψ z.1*φ z.2) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hψ.2.1 hφ.2.1
  have hder : ∀ t, ‖deriv φ t‖ ≤
      ((Real.toNNReal (1/(R''^p.val-R'^p.val))+Real.toNNReal (1/(d-c))):ℝ) :=
    fun t => norm_deriv_le_of_lipschitz hφ.2.2.2
  refine ⟨hηcont,hηcompact,hηlip,?_,?_,?_⟩
  · intro z
    change 0≤ψ z.1*φ z.2 ∧ ψ z.1*φ z.2≤1
    have hψ01 := hψ.2.2.1 z.1
    have hφ01 := hφ.2.2.1 z.2
    refine ⟨mul_nonneg hψ01.1 hφ01.1,?_⟩
    calc
      ψ z.1*φ z.2 ≤ ψ z.1*1 := mul_le_mul_of_nonneg_left hφ01.2 hψ01.1
      _ = ψ z.1 := by ring
      _ ≤ 1 := hψ01.2
  · intro z
    change ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ) z‖ ≤ _
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hψ.1 hφ.1]
    rw [norm_smul, Real.norm_of_nonneg (hφ.2.2.1 z.2).1]
    calc
      φ z.2*‖PParabolic.FunctionSpaces.smoothSpatialGradient ψ z.1‖ ≤ 1*‖PParabolic.FunctionSpaces.smoothSpatialGradient ψ z.1‖ :=
        mul_le_mul_of_nonneg_right (hφ.2.2.1 z.2).2 (norm_nonneg _)
      _ ≤ 1*((n:ℝ)*(Real.toNNReal (1/(R''-R')):ℝ)) :=
        mul_le_mul_of_nonneg_left (Wiener.LocalEnergy.Degenerate.perron_smoothSpatialGradient_norm_le hψ.2.2.2 z.1)
          (by norm_num)
      _ = (n:ℝ)*(Real.toNNReal (1/(R''-R')):ℝ) := by ring
  · intro z
    change |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ) z| ≤ _
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hψ.1 hφ.1]
    rw [abs_mul, abs_of_nonneg (hψ.2.2.1 z.1).1]
    have hder' : |deriv φ z.2| ≤
        (Real.toNNReal (1/(R''^p.val-R'^p.val)):ℝ) +
          (Real.toNNReal (1/(d-c)):ℝ) := by simpa only [Real.norm_eq_abs] using hder z.2
    calc
      ψ z.1*|deriv φ z.2| ≤ 1*|deriv φ z.2| :=
        mul_le_mul_of_nonneg_right (hψ.2.2.1 z.1).2 (abs_nonneg _)
      _ ≤ (Real.toNNReal (1/(R''^p.val-R'^p.val)):ℝ) +
          (Real.toNNReal (1/(d-c)):ℝ) := by simpa only [one_mul] using hder'
      _ = _ := by simp only [NNReal.coe_add]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_ramp_facts {n : ℕ} (p : PParabolic.Exponent) (x₀ : PParabolic.Space n)
    (t₀ R' R'' c d : ℝ) (hR' : 0 ≤ R') (hRR : R' < R'') (hcd : c < d) :
    (∀ x, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x ≤ 1) ∧
    (∀ x, dist x x₀ ≤ R' → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x = 1) ∧
    (∀ x, R'' ≤ dist x x₀ → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x = 0) ∧
    LipschitzWith (Real.toNNReal (1/(R''-R'))) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') ∧
    (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') x‖ ≤
      Real.sqrt (n:ℝ)/(R''-R')) ∧
    HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') ∧
    (∀ t, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t ≤ 1) ∧
    (∀ t, t₀-R'^p.val ≤ t → t ≤ t₀+c →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t = 1) ∧
    (∀ t, t ≤ t₀-R''^p.val ∨ t₀+d ≤ t →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t = 0) ∧
    HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d) ∧
    LipschitzWith
      (Real.toNNReal (1/(R''^p.val-R'^p.val)) + Real.toNNReal (1/(d-c)))
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d) ∧
    (∀ t, |deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d) t| ≤
      1/(R''^p.val-R'^p.val)+1/(d-c)) := by
  have hLipX := Wiener.LocalEnergy.Degenerate.perronSpatialRamp_lipschitz x₀ hRR
  have hdenX : 0 < R''-R' := sub_pos.mpr hRR
  have hcoeX : (Real.toNNReal (1/(R''-R')):ℝ) = 1/(R''-R') :=
    Real.coe_toNNReal _ (by positivity)
  have hGrad := Wiener.LocalEnergy.Degenerate.perron_smoothSpatialGradient_sqrt_bound hLipX
  have hLipT := Wiener.LocalEnergy.Degenerate.perronCutoffTimeRamp_lipschitz p t₀ R' R'' c d hR' hRR hcd
  have hdenB : 0 < R''^p.val-R'^p.val :=
    sub_pos.mpr (Real.rpow_lt_rpow hR' hRR p.pos)
  have hdenT : 0 < d-c := sub_pos.mpr hcd
  have hcoeB : (Real.toNNReal (1/(R''^p.val-R'^p.val)):ℝ) =
      1/(R''^p.val-R'^p.val) := Real.coe_toNNReal _ (by positivity)
  have hcoeT : (Real.toNNReal (1/(d-c)):ℝ) = 1/(d-c) :=
    Real.coe_toNNReal _ (by positivity)
  have hder : ∀ t, ‖deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d) t‖ ≤
      ((Real.toNNReal (1/(R''^p.val-R'^p.val)) + Real.toNNReal (1/(d-c))):ℝ) :=
    fun t => norm_deriv_le_of_lipschitz hLipT
  refine ⟨Wiener.LocalEnergy.Degenerate.perronSpatialRamp_range x₀ R' R'',?_,?_,hLipX,?_,
    Wiener.LocalEnergy.Degenerate.perronSpatialRamp_hasCompactSupport x₀ hRR,?_,?_,?_,
    Wiener.LocalEnergy.Degenerate.perronCutoffTimeRamp_hasCompactSupport p t₀ R' R'' c d hR' hRR hcd,
    hLipT,?_⟩
  · intro x hx
    exact Wiener.LocalEnergy.Degenerate.perronSpatialRamp_eq_one x₀ hRR hx
  · intro x hx
    apply Wiener.LocalEnergy.Degenerate.perronRampClamp_eq_zero
    apply div_nonpos_of_nonpos_of_nonneg
    · have hnum : R''-dist x x₀ ≤ 0 := by linarith
      exact hnum
    · exact sub_nonneg.mpr hRR.le
  · intro x
    have h := hGrad x
    rw [hcoeX] at h
    calc
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') x‖ ≤
          Real.sqrt (n:ℝ)*(1/(R''-R')) := h
      _ = Real.sqrt (n:ℝ)/(R''-R') := by ring
  · intro t
    exact Wiener.LocalEnergy.Degenerate.perronCutoffTimeRamp_range p t₀ R' R'' c d t
  · intro t ht htTop
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp]
    rw [Wiener.LocalEnergy.Degenerate.perronBottomTimeRamp_eq_one p t₀ R' R'' t hR' hRR ht,
      Wiener.LocalEnergy.Degenerate.perronTopTimeRamp_eq_one hcd htTop, one_mul]
  · intro t ht
    rcases ht with ht|ht
    · dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp]
      rw [Wiener.LocalEnergy.Degenerate.perronBottomTimeRamp_eq_zero p t₀ R' R'' t hR' hRR ht, zero_mul]
    · dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp]
      rw [Wiener.LocalEnergy.Degenerate.perronTopTimeRamp_eq_zero hcd ht, mul_zero]
  · intro t
    have hd := hder t
    simpa only [Real.norm_eq_abs, hcoeB, hcoeT] using hd

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_factor_facts {n : ℕ} (p : PParabolic.Exponent) (r : ℝ)
    (hr : 0<r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ) :
    let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j
    let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j
    let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j δx δt
    let ζ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j δx δt
    (ContDiff ℝ (⊤:ℕ∞) η ∧ HasCompactSupport η ∧
      LipschitzWith
        (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)) +
         (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val)) +
          Real.toNNReal (1/(r^p.val/4-r^p.val/8)))) η ∧
      (∀ z, 0≤η z ∧ η z≤1) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤
        (n:ℝ)*Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j))) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤
        (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val)):ℝ) +
        (Real.toNNReal (1/(r^p.val/4-r^p.val/8)):ℝ))) ∧
    (ContDiff ℝ (⊤:ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      LipschitzWith
        (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)) +
         (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val)) +
          Real.toNNReal (1/(r^p.val-r^p.val/2)))) ζ ∧
      (∀ z, 0≤ζ z ∧ ζ z≤1) ∧
      (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤
        (n:ℝ)*Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j))) ∧
      (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
        (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val)):ℝ) +
        (Real.toNNReal (1/(r^p.val-r^p.val/2)):ℝ))) := by
  dsimp only
  have hg := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hg with ⟨_,_,hrnη,hη,hetaζ,hζ,_,hlo,_⟩
  have hrn0 : 0<PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by nlinarith [hlo,hr]
  have hηi0 : 0<PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j := lt_trans hrn0 hrnη
  have hηo0 : 0<PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j := lt_trans hηi0 hη
  have hζi0 : 0<PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j := lt_trans hηo0 hetaζ
  have hζo0 : 0<PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j := lt_trans hζi0 hζ
  have hrp : 0<(r^p.val) := Real.rpow_pos_of_pos hr _
  have hce : (r^p.val)/8 < (r^p.val)/4 := by nlinarith
  have hcz : (r^p.val)/2 < (r^p.val) := by nlinarith
  have hηcore := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_smooth_cutoff_pair_core p x₀ t₀
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j) ((r^p.val)/8) ((r^p.val)/4)
    hηi0.le hη hce (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
  have hζcore := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_smooth_cutoff_pair_core p x₀ t₀
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) ((r^p.val)/2) (r^p.val)
    hζi0.le hζ hcz (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
  exact ⟨by simpa only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff, NNReal.coe_add] using hηcore,
    by simpa only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff, NNReal.coe_add] using hζcore⟩

private theorem perron_spatialSmoothing_support_bound {n : ℕ}
    (p : PParabolic.Exponent) {f : PParabolic.Space n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x₀ : PParabolic.Space n) {R : ℝ}
    (hfs : Function.support f ⊆ Metric.ball x₀ R) :
    Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) ⊆
      Metric.ball x₀ (R+r.val) := by
  have hmem : MemLp f p.q volume := hf.memLp_of_hasCompactSupport hc
  intro x hx
  obtain ⟨v,hv,z,hz,hsum⟩ := support_convolution_subset
    (L := lsmul ℝ ℝ) hx
  change PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r v ≠ 0 at hv
  rw [Metric.mem_ball]
  rw [← hsum]
  calc
    dist (v+z) x₀ ≤ dist (v+z) z + dist z x₀ := dist_triangle _ _ _
    _ = dist v 0 + dist z x₀ := by
      have heq : dist (v+z) z = dist v 0 := by
        simpa only [zero_add] using (dist_add_right v 0 z)
      rw [heq]
    _ < r.val + R := by
      have hvnorm : dist v 0 ≤ r.val := by
        simpa only [dist_zero_right] using
          (PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hv)
      exact add_lt_add_of_le_of_lt hvnorm (Metric.mem_ball.mp (hfs hz))
    _ = R+r.val := by ring

private theorem perron_spatialSmoothing_eq_one_of_plateau {n : ℕ}
    (p : PParabolic.Exponent) {f : PParabolic.Space n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {x₀ : PParabolic.Space n} {R : ℝ} (hone : ∀ y, dist y x₀ ≤ R → f y = 1)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n)
    (hx : dist x x₀ + r.val ≤ R) :
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x = 1 := by
  have hmem : MemLp f p.q volume := hf.memLp_of_hasCompactSupport hc
  have hκc : Continuous (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
  have hκs : HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hi : Integrable (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hmem hκc hκs x
  have hcongr : (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)) =ᵐ[volume]
      (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z) := by
    filter_upwards with z
    by_cases hk : PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z = 0
    · simp [hk]
    · have hz := PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hk
      have hdist : dist (x-z) x₀ ≤ R := by
        calc
          dist (x-z) x₀ ≤ dist (x-z) x + dist x x₀ := dist_triangle _ _ _
          _ = dist z 0 + dist x x₀ := by
            have hsub : dist (x-z) x = dist z 0 := by
              rw [dist_eq_norm, dist_eq_norm]
              have heq : x-z-x = -z := by abel
              rw [heq, norm_neg]
              simp
            rw [hsub]
          _ ≤ r.val + dist x x₀ := by
            have hznorm : dist z 0 ≤ r.val := by
              simpa only [dist_zero_right] using hz
            exact add_le_add hznorm (le_rfl)
          _ ≤ R := by linarith only [hx]
      rw [hone (x-z) hdist]
      simp only [mul_one]
  change (∫ z, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)) = 1
  rw [integral_congr_ae hcongr, PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel]

private theorem perron_timeSmoothing_support_bound {f : ℝ → ℝ}
    (ε : {r : ℝ // 0 < r}) {a b : ℝ}
    (hfs : Function.support f ⊆ Set.Ioo a b) :
    Function.support (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f) ⊆
      Set.Ioo (a-ε.val) (b+ε.val) := by
  intro t ht
  obtain ⟨v,hv,z,hz,hsum⟩ := support_convolution_subset
    (L := lsmul ℝ ℝ) ht
  have hv' : -ε.val < v ∧ v < ε.val := by
    have : v ∈ Function.support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) := hv
    exact Set.mem_Ioo.mp (by simpa only [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel] using this)
  have hz' : a < z ∧ z < b := hfs hz
  constructor
  · rw [← hsum]
    dsimp
    linarith
  · rw [← hsum]
    dsimp
    linarith

private theorem perron_timeSmoothing_eq_one_of_plateau {f : ℝ → ℝ}
    (hf : Continuous f) (ε : {r : ℝ // 0 < r}) {a b : ℝ}
    (hone : ∀ s, s ∈ Set.Icc a b → f s = 1) (t : ℝ)
    (ht : a+ε.val ≤ t ∧ t ≤ b-ε.val) :
    PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing ε f t = 1 := by
  have hk : HasCompactSupport (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) :=
    PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ε
  have hc : HasCompactSupport (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*f (t-s)) := by
    apply HasCompactSupport.of_support_subset_isCompact hk.isCompact
    intro s hs
    exact subset_tsupport _ (fun hzero => hs (by simp [hzero]))
  have hi : Integrable (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*f (t-s)) :=
    ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ε).continuous.mul
      (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hc
  have hcongr : (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*f (t-s)) =ᵐ[volume]
      (fun s => PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s) := by
    filter_upwards with s
    by_cases hk0 : PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s = 0
    · simp [hk0]
    · have hs : s ∈ Function.support (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε) := hk0
      have hs' : -ε.val < s ∧ s < ε.val := by
        exact Set.mem_Ioo.mp (by simpa only [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel] using hs)
      have ht' : t-s ∈ Set.Icc a b := by constructor <;> linarith [ht.1,ht.2]
      rw [hone (t-s) ht']
      simp only [mul_one]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing_eq_integral]
  calc
    (∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s • f (t-s)) =
        ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s*f (t-s) := by simp only [smul_eq_mul]
    _ = ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ε s := integral_congr_ae hcongr
    _ = 1 := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeKernel ε

private theorem perron_smoothSpatialCutoff_tsupport {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (R' R'' : ℝ) (hRR : R'<R'')
    (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    tsupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ) ⊆
      Metric.closedBall x₀ (R''+δ.val) := by
  have hLip := perronSpatialRamp_lipschitz x₀ hRR
  have hc := perronSpatialRamp_hasCompactSupport x₀ hRR
  have hsup := perron_spatialSmoothing_support_bound p hLip.continuous hc δ x₀
    (perronSpatialRamp_support x₀ hRR)
  change tsupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'')) ⊆ _
  exact closure_minimal (hsup.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall

private theorem perron_smoothTimeCutoff_tsupport (p : PParabolic.Exponent)
    (t₀ R' R'' c d : ℝ) (hR' : 0≤R') (hRR : R'<R'') (hcd : c<d)
    (δ : {r : ℝ // 0<r}) :
    tsupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ R' R'' c d δ) ⊆
      Set.Icc (t₀-R''^p.val-δ.val) (t₀+d+δ.val) := by
  have hsup := perron_timeSmoothing_support_bound δ
    (perronCutoffTimeRamp_support_subset p t₀ R' R'' c d hR' hRR hcd)
  change tsupport (PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing δ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d)) ⊆ _
  exact closure_minimal (hsup.trans Ioo_subset_Icc_self) isClosed_Icc

private theorem perron_source_cutoff_spatial_radius_bounds (r : ℝ)
    (hr : 0 < r) (j : ℕ) :
    let δ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j
    0 < δ.val ∧
      δ.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1))/8 ∧
      δ.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)/8 ∧
      δ.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j)/8 ∧
      δ.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)/8 ∧
      δ.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j)/8 := by
  dsimp only
  have hpos : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j).2.1
  have h1 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) =
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/8 := by
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta]
    ring
  have h2 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j =
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/8 := by
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta]
    ring
  have h3 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j =
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/2 := by
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta]
    ring
  have h4 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j =
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/8 := by
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta]
    ring
  have h5 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j =
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/8 := by
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta]
    ring
  refine ⟨(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).property, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius, Subtype.coe_mk]
    nlinarith
  · rw [h2]
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius, Subtype.coe_mk]
    nlinarith
  · rw [h3]
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius, Subtype.coe_mk]
    nlinarith
  · rw [h4]
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius, Subtype.coe_mk]
    nlinarith
  · rw [h5]
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius, Subtype.coe_mk]
    nlinarith

private theorem perron_eta_source_tsupport_bound {n : ℕ} (p : PParabolic.Exponent)
    (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ) :
    tsupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) ⊆
      Metric.closedBall x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j+
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val) ×ˢ
        Set.Icc (t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val)
          (t₀+r^p.val/4+(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val) := by
  have hg := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hg with ⟨_,_,h1,h2,h3,h4,h5,h6,h7⟩
  have hrn : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by nlinarith [hr,h6]
  have hηi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j := hrn.trans h1
  have hηo : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j := hηi.trans h2
  change tsupport (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j))
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j) (r^p.val/8) (r^p.val/4)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j))) ⊆ _
  intro z hz
  have hz' := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hz
  constructor
  · exact perron_smoothSpatialCutoff_tsupport p x₀ _ _ h2
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) hz'.1
  · exact perron_smoothTimeCutoff_tsupport p t₀ _ _ _ _ hηi.le h2
      (by nlinarith [Real.rpow_pos_of_pos hr p.val]) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) hz'.2

private theorem perron_zeta_source_tsupport_bound {n : ℕ} (p : PParabolic.Exponent)
    (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ) :
    tsupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) ⊆
      Metric.closedBall x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j+
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val) ×ˢ
        Set.Icc (t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val)
          (t₀+r^p.val+(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val) := by
  have hg := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hg with ⟨_,_,h1,h2,h3,h4,h5,h6,h7⟩
  have hrn : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by nlinarith [hr,h6]
  have hηi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j := hrn.trans h1
  have hηo : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j := hηi.trans h2
  have hζi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j := hηo.trans h3
  have hζo : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j := hζi.trans h4
  change tsupport (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j))
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) (r^p.val/2) (r^p.val)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j))) ⊆ _
  intro z hz
  have hz' := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hz
  constructor
  · exact perron_smoothSpatialCutoff_tsupport p x₀ _ _ h4
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) hz'.1
  · exact perron_smoothTimeCutoff_tsupport p t₀ _ _ _ _ hζi.le h4
      (by nlinarith [Real.rpow_pos_of_pos hr p.val]) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) hz'.2

private theorem perron_eta_eq_one_on_next_cylinder {n : ℕ} (p : PParabolic.Exponent)
    (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ)
    {x : PParabolic.Space n} {t : ℝ}
    (hx : dist x x₀ < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1))
    (ht : t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)^p.val < t) (ht0 : t < t₀) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) (x,t) = 1 := by
  have hg := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hg with ⟨_,_,hri,hio,_,_,_,hlo,_⟩
  have hnext : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by nlinarith [hr,hlo]
  have hi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j := hnext.trans hri
  have ho : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j := hio
  obtain ⟨_,hxbuf,_,_,_,_⟩ := perron_source_cutoff_spatial_radius_bounds r hr j
  obtain ⟨_,_,_,_,htbuf,_,httop⟩ := perron_source_cutoff_time_radius_bounds p r hr j
  have hxplateau : dist x x₀ + (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val ≤
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j := by
    have hx' : dist x x₀ ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := le_of_lt hx
    have hb := le_of_lt hxbuf
    nlinarith
  have hrpow : 0 < r^p.val := Real.rpow_pos_of_pos hr _
  have htplateau : t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val+
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val ≤ t ∧
      t ≤ t₀+r^p.val/8-(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val := by
    have hgap : (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val <
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)^p.val)/8 := by
      exact (perron_source_cutoff_time_radius_bounds p r hr j).2.2.2.2.1
    have hd : (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val < r^p.val/64 := by
      nlinarith
    constructor <;> nlinarith [ht, ht0, hgap, hd, hrpow]
  have htimeOne : PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j) (r^p.val/8) (r^p.val/4)) t = 1 := by
    apply perron_timeSmoothing_eq_one_of_plateau
    · exact (perronCutoffTimeRamp_lipschitz p t₀ _ _ _ _ hi.le ho
        (by nlinarith [hrpow])).continuous
    · intro s hs
      change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j) s *
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ (r^p.val/8) (r^p.val/4) s = 1
      rw [perronBottomTimeRamp_eq_one p t₀ _ _ s hi.le ho hs.1,
        perronTopTimeRamp_eq_one (by nlinarith [hrpow]) hs.2, one_mul]
    · exact htplateau
  have hspaceOne : PParabolic.Analysis.Internal.SpatialLpMollification.smooth
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j)) x = 1 := by
    apply perron_spatialSmoothing_eq_one_of_plateau p
      (perronSpatialRamp_lipschitz x₀ ho).continuous
      (perronSpatialRamp_hasCompactSupport x₀ ho)
    · intro y hy
      exact perronSpatialRamp_eq_one x₀ ho hy
    · exact hxplateau
  change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) x *
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j) (r^p.val/8) (r^p.val/4)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) t = 1
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime, hspaceOne, htimeOne, one_mul]

private theorem perron_zeta_eq_one_on_eta_support_past_top {n : ℕ}
    (p : PParabolic.Exponent) (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ)
    {z : PParabolic.Space n × ℝ} (hz : z ∈ tsupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)))
    (ht : z.2 ≤ t₀) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) z = 1 := by
  have hg := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hg with ⟨_,_,hri,hio,hcross,hzo,_,hlo,_⟩
  have hrn : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by nlinarith [hr,hlo]
  have hηi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j := hrn.trans hri
  have hηo : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j := hηi.trans hio
  have hζi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j := hηo.trans hcross
  have hζo : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j := hζi.trans hzo
  obtain ⟨_,_,_,hxcross,_,_⟩ := perron_source_cutoff_spatial_radius_bounds r hr j
  obtain ⟨_,_,_,htcross,_,_,htop⟩ := perron_source_cutoff_time_radius_bounds p r hr j
  have hηsup := perron_eta_source_tsupport_bound p r hr x₀ t₀ j hz
  have hxmem := Metric.mem_closedBall.mp hηsup.1
  have hspace : dist z.1 x₀ + (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val ≤
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j := by
    have hsmall := le_of_lt hxcross
    nlinarith
  have hrpow : 0 < r^p.val := Real.rpow_pos_of_pos hr _
  have htimeLo : t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val+
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val ≤ z.2 := by
    have hsmall := le_of_lt htcross
    nlinarith [hηsup.2.1]
  have htimeHi : z.2 ≤ t₀+r^p.val/2-
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val := by
    have hsmall := le_of_lt htop
    nlinarith [hηsup.2.2]
  have htimeOne : PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) (r^p.val/2) (r^p.val)) z.2 = 1 := by
    apply perron_timeSmoothing_eq_one_of_plateau
    · exact (perronCutoffTimeRamp_lipschitz p t₀ _ _ _ _
        hζi.le hzo (by nlinarith [hrpow])).continuous
    · intro s hs
      change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) s *
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ (r^p.val/2) (r^p.val) s = 1
      rw [perronBottomTimeRamp_eq_one p t₀ _ _ s hζi.le hzo hs.1,
        perronTopTimeRamp_eq_one (by nlinarith [hrpow]) hs.2, one_mul]
    · exact ⟨htimeLo,htimeHi⟩
  have hspaceOne : PParabolic.Analysis.Internal.SpatialLpMollification.smooth
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j)) z.1 = 1 := by
    apply perron_spatialSmoothing_eq_one_of_plateau p
      (perronSpatialRamp_lipschitz x₀ hzo).continuous
      (perronSpatialRamp_hasCompactSupport x₀ hzo)
    · intro y hy
      exact perronSpatialRamp_eq_one x₀ hzo hy
    · exact hspace
  change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) z.1 *
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) (r^p.val/2) (r^p.val)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) z.2 = 1
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime, hspaceOne, htimeOne, one_mul]

private def perronZetaPlateauNeighborhood {n : ℕ} (p : PParabolic.Exponent) (r : ℝ)
    (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ) : Set (PParabolic.Space n × ℝ) :=
  Metric.ball x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j-
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val) ×ˢ
    Set.Ioo (t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val+
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val)
      (t₀+r^p.val/2-(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val)

private theorem perron_zeta_eq_one_on_plateau_neighborhood {n : ℕ}
    (p : PParabolic.Exponent) (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ)
    {z : PParabolic.Space n × ℝ} (hz : z ∈ perronZetaPlateauNeighborhood p r hr x₀ t₀ j) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) z = 1 := by
  have hrad := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hrad with ⟨_,_,hri,hio,hcross,hzo,_,hlo,_⟩
  have hrn : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by nlinarith [hr,hlo]
  have hηi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j := hrn.trans hri
  have hηo : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j := hηi.trans hio
  have hζi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j := hηo.trans hcross
  have hζo : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j := hζi.trans hzo
  obtain ⟨hδx,_,_,_,_,_⟩ := perron_source_cutoff_spatial_radius_bounds r hr j
  obtain ⟨hδt,_,_,_,_,_,_⟩ := perron_source_cutoff_time_radius_bounds p r hr j
  rcases hz with ⟨hx,ht⟩
  have hx' : dist z.1 x₀ + (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val ≤
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j := by
    have hx := Metric.mem_ball.mp hx
    nlinarith
  have htime : t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val+
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val ≤ z.2 ∧
      z.2 ≤ t₀+r^p.val/2-(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val := by
    exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hone : ∀ s ∈ Set.Icc (t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val)
      (t₀+r^p.val/2),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) (r^p.val/2) (r^p.val) s = 1 := by
    intro s hs
    change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronBottomTimeRamp p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) s *
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronTopTimeRamp t₀ (r^p.val/2) (r^p.val) s = 1
    rw [perronBottomTimeRamp_eq_one p t₀ _ _ s hζi.le hzo hs.1,
      perronTopTimeRamp_eq_one (by nlinarith [Real.rpow_pos_of_pos hr p.val]) hs.2,
      one_mul]
  have htimeOne : PParabolic.FunctionSpaces.Internal.Evolution.timeSmoothing (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) (r^p.val/2) (r^p.val)) z.2 = 1 := by
    apply perron_timeSmoothing_eq_one_of_plateau
      ((perronCutoffTimeRamp_lipschitz p t₀ _ _ _ _ hζi.le hzo
        (by nlinarith [Real.rpow_pos_of_pos hr p.val])).continuous)
    · exact hone
    · exact htime
  have hspaceOne : PParabolic.Analysis.Internal.SpatialLpMollification.smooth
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j)) z.1 = 1 := by
    apply perron_spatialSmoothing_eq_one_of_plateau p
      (perronSpatialRamp_lipschitz x₀ hzo).continuous
      (perronSpatialRamp_hasCompactSupport x₀ hzo)
    · intro y hy
      exact perronSpatialRamp_eq_one x₀ hzo hy
    · exact hx'
  change PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) z.1 *
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) (r^p.val/2) (r^p.val)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) z.2 = 1
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime, hspaceOne, htimeOne, one_mul]

private theorem perron_eta_support_before_top_in_zeta_plateau {n : ℕ}
    (p : PParabolic.Exponent) (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ)
    {z : PParabolic.Space n × ℝ}
    (hz : z ∈ tsupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)))
    (ht : z.2 ≤ t₀) :
    z ∈ perronZetaPlateauNeighborhood p r hr x₀ t₀ j := by
  have hrad := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hrad with ⟨_,_,hri,hio,hcross,hzo,_,hlo,_⟩
  have hrn : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by nlinarith [hr,hlo]
  have hηi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j := hrn.trans hri
  have hηo : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j := hηi.trans hio
  have hζi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j := hηo.trans hcross
  obtain ⟨_,_,_,hxcross,_,_⟩ := perron_source_cutoff_spatial_radius_bounds r hr j
  obtain ⟨_,_,_,htcross,_,_,htop⟩ := perron_source_cutoff_time_radius_bounds p r hr j
  have hsup := perron_eta_source_tsupport_bound p r hr x₀ t₀ j hz
  have hxmem := Metric.mem_closedBall.mp hsup.1
  have hxout : dist z.1 x₀ <
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j-(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val := by
    have hsmall := le_of_lt hxcross
    have hnested := hcross
    nlinarith
  have htlo : t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val+
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val < z.2 := by
    have hsmall := le_of_lt htcross
    nlinarith [hsup.2.1]
  have hthi : z.2 <
      t₀+r^p.val/2-(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val := by
    have hsmall := le_of_lt htop
    nlinarith [hsup.2.2]
  exact ⟨Metric.mem_ball.mpr hxout, ⟨htlo,hthi⟩⟩

private theorem perron_source_cutoff_uniform_derivatives {n : ℕ}
    (p : PParabolic.Exponent) (r : ℝ) (hr : 0 < r) (hn : 1 ≤ n)
    (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ) :
    ∃ Cn Cp : ℝ, Cn = 64*(n:ℝ) ∧ Cp = 64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8 ∧
    0 < Cn ∧ 0 < Cp ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z‖ ≤ Cn*(2:ℝ)^j/r) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z‖ ≤ Cn*(2:ℝ)^j/r) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z| ≤ Cp*(2:ℝ)^j/r^p.val) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z| ≤ Cp*(2:ℝ)^j/r^p.val) := by
  let Cn : ℝ := 64*n
  let Cp : ℝ := 64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8
  have hrpow : 0 < r^p.val := Real.rpow_pos_of_pos hr _
  have hrad := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hrad with ⟨hΔ,hΔpos,hri,hio,hiζ,hiout,houtj,hlo,_⟩
  have hwη : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j =
      r*(1/64:ℝ)*(1/2:ℝ)^j := by
    have heq : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j =
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/8 := by
      simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius,
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta]
      ring
    rw [heq,hΔ]
    ring
  have hwζ : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j =
      r*(1/64:ℝ)*(1/2:ℝ)^j := by
    have heq : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j =
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j/8 := by
      simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius,
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta]
      ring
    rw [heq,hΔ]
    ring
  have hpow : (1/2:ℝ)^j*(2:ℝ)^j=1 := by
    rw [← mul_pow]
    norm_num
  have hrecη : 1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j) =
      64*(2:ℝ)^j/r := by
    rw [hwη]
    have hpow0 : (1/2:ℝ)^j ≠ 0 := by positivity
    field_simp
    nlinarith [hpow]
  have hrecζ : 1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j) =
      64*(2:ℝ)^j/r := by
    rw [hwζ]
    have hpow0 : (1/2:ℝ)^j ≠ 0 := by positivity
    field_simp
    nlinarith [hpow]
  have hηi0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j := by
    have hn : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by nlinarith [hr,hlo]
    exact hn.trans hri
  have hηo0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j := hηi0.trans hio
  have hζi0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j := hηo0.trans hiζ
  have hζo0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j := hζi0.trans hiout
  have hηpowGapPos : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val :=
    sub_pos.mpr (Real.rpow_lt_rpow hηi0.le hio p.pos)
  have hζpowGapPos : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val :=
    sub_pos.mpr (Real.rpow_lt_rpow hζi0.le hiout p.pos)
  have hηtime := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_cutoff_power_gap p r (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j) hr
    (le_trans (by nlinarith [hr,hlo]) hri.le) hio.le
  have hζtime := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_cutoff_power_gap p r (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j) hr
    (le_trans (le_trans (by nlinarith [hr,hlo]) hri.le) (le_trans hio.le hiζ.le))
    hiout.le
  have hcp : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p := hηtime.1
  have hrpowid : r^p.val = r^(p.val-1)*r := by
    calc
      r^p.val = r^((p.val-1)+1) := by congr 1; ring
      _ = r^(p.val-1)*r := by rw [Real.rpow_add hr, Real.rpow_one]
  have hAη : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^(p.val-1)*
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j) := by positivity
  have hAζ : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^(p.val-1)*
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j) := by positivity
  have hAηeq : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^(p.val-1)*
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j) =
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^p.val*(1/64:ℝ)*(1/2:ℝ)^j := by
    rw [hwη]
    calc
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^(p.val-1)*(r*(1/64:ℝ)*(1/2:ℝ)^j) =
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*(r^(p.val-1)*r)*(1/64:ℝ)*(1/2:ℝ)^j := by ring
      _ = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^p.val*(1/64:ℝ)*(1/2:ℝ)^j := by rw [← hrpowid]
  have hAζeq : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^(p.val-1)*
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j) =
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^p.val*(1/64:ℝ)*(1/2:ℝ)^j := by
    rw [hwζ]
    calc
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^(p.val-1)*(r*(1/64:ℝ)*(1/2:ℝ)^j) =
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*(r^(p.val-1)*r)*(1/64:ℝ)*(1/2:ℝ)^j := by ring
      _ = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^p.val*(1/64:ℝ)*(1/2:ℝ)^j := by rw [← hrpowid]
  have hAηinv : 1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^(p.val-1)*
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)) =
      (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p)*(2:ℝ)^j/r^p.val := by
    rw [hAηeq]
    have hnonzero : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p ≠ 0 := hcp.ne'
    have hrpow0 : r^p.val ≠ 0 := hrpow.ne'
    have hpow0 : (1/2:ℝ)^j ≠ 0 := by positivity
    have hpowinv : (1/2:ℝ)^j = 1/(2:ℝ)^j := by
      apply (eq_div_iff (pow_ne_zero j (by norm_num : (2:ℝ) ≠ 0))).2
      simpa only [one_mul] using hpow
    rw [hpowinv]
    field_simp [hcp.ne', hrpow.ne', pow_ne_zero j (by norm_num : (2:ℝ) ≠ 0)]
  have hAζinv : 1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^(p.val-1)*
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)) =
      (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p)*(2:ℝ)^j/r^p.val := by
    rw [hAζeq]
    have hnonzero : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p ≠ 0 := hcp.ne'
    have hrpow0 : r^p.val ≠ 0 := hrpow.ne'
    have hpow0 : (1/2:ℝ)^j ≠ 0 := by positivity
    have hpowinv : (1/2:ℝ)^j = 1/(2:ℝ)^j := by
      apply (eq_div_iff (pow_ne_zero j (by norm_num : (2:ℝ) ≠ 0))).2
      simpa only [one_mul] using hpow
    rw [hpowinv]
    field_simp [hcp.ne', hrpow.ne', pow_ne_zero j (by norm_num : (2:ℝ) ≠ 0)]
  have htimeη : 1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val) ≤
      (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p)*(2:ℝ)^j/r^p.val := by
    have hgap := hηtime.2
    have hrec := one_div_le_one_div_of_le hAη hgap
    rw [hAηinv] at hrec
    exact hrec
  have htimeζ : 1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val) ≤
      (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p)*(2:ℝ)^j/r^p.val := by
    have hgap := hζtime.2
    have hrec := one_div_le_one_div_of_le hAζ hgap
    rw [hAζinv] at hrec
    exact hrec
  have hfac := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_factor_facts p r hr x₀ t₀ j
  rcases hfac with ⟨hηfacts,hζfacts⟩
  have hηder := hηfacts.2.2.2.2.1
  have hηtime' := hηfacts.2.2.2.2.2
  have hζder := hζfacts.2.2.2.2.1
  have hζtime' := hζfacts.2.2.2.2.2
  have htopη : 1/(r^p.val/4-r^p.val/8)=8/r^p.val := by
    field_simp
    ; ring
  have htopζ : 1/(r^p.val-r^p.val/2)=2/r^p.val := by
    field_simp
    ; ring
  have hpowge : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  refine ⟨Cn,Cp,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · dsimp [Cn]
    exact mul_pos (by norm_num) (by exact_mod_cast hn)
  · dsimp [Cp]
    positivity
  · intro z
    have hcoe : (Real.toNNReal
        (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)):ℝ) =
        1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j) :=
      Real.coe_toNNReal _ (by positivity)
    have h := hηder z
    rw [hcoe,hrecη] at h
    calc
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z‖ ≤
          (n:ℝ)*(64*(2:ℝ)^j/r) := h
      _ = Cn*(2:ℝ)^j/r := by dsimp [Cn]; ring
  · intro z
    have hcoe : (Real.toNNReal
        (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)):ℝ) =
        1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j) :=
      Real.coe_toNNReal _ (by positivity)
    have h := hζder z
    rw [hcoe,hrecζ] at h
    calc
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z‖ ≤
          (n:ℝ)*(64*(2:ℝ)^j/r) := h
      _ = Cn*(2:ℝ)^j/r := by dsimp [Cn]; ring
  · intro z
    have hcoe : (Real.toNNReal
        (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val)):ℝ) =
        1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val) :=
      Real.coe_toNNReal _ (one_div_nonneg.mpr hηpowGapPos.le)
    have hcoeTop : (Real.toNNReal
        (1/(r^p.val/4-r^p.val/8)):ℝ) = 1/(r^p.val/4-r^p.val/8) :=
      Real.coe_toNNReal _ (by
        rw [show r^p.val/4-r^p.val/8 = r^p.val/8 by ring]
        positivity)
    have h := hηtime' z
    rw [hcoe,hcoeTop] at h
    have htopbound : 8 ≤ 8*(2:ℝ)^j := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hpowge (by norm_num : (0:ℝ) ≤ 8)
    have htopp : 8/r^p.val ≤ 8*(2:ℝ)^j/r^p.val :=
      div_le_div_of_nonneg_right htopbound hrpow.le
    calc
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z| ≤
          1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val) +
            1/(r^p.val/4-r^p.val/8) := by simpa only [htopη] using h
      _ ≤ (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p)*(2:ℝ)^j/r^p.val + 8/r^p.val := by
        exact add_le_add htimeη (le_of_eq htopη)
      _ ≤ (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p)*(2:ℝ)^j/r^p.val + 8*(2:ℝ)^j/r^p.val :=
        add_le_add le_rfl htopp
      _ = Cp*(2:ℝ)^j/r^p.val := by dsimp [Cp]; ring

  · intro z
    have hcoe : (Real.toNNReal
        (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val)):ℝ) =
        1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val) :=
      Real.coe_toNNReal _ (one_div_nonneg.mpr hζpowGapPos.le)
    have hcoeTop : (Real.toNNReal
        (1/(r^p.val-r^p.val/2)):ℝ) = 1/(r^p.val-r^p.val/2) :=
      Real.coe_toNNReal _ (by
        rw [show r^p.val-r^p.val/2 = r^p.val/2 by ring]
        positivity)
    have h := hζtime' z
    rw [hcoe,hcoeTop] at h
    have htopbound : 8 ≤ 8*(2:ℝ)^j := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hpowge (by norm_num : (0:ℝ) ≤ 8)
    have htopp : 8/r^p.val ≤ 8*(2:ℝ)^j/r^p.val :=
      div_le_div_of_nonneg_right htopbound hrpow.le
    have htopζ' : 2/r^p.val ≤ 8/r^p.val := by
      exact div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) hrpow.le
    calc
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
            (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z| ≤
          1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val) +
            1/(r^p.val-r^p.val/2) := by simpa only [htopζ] using h
      _ ≤ (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p)*(2:ℝ)^j/r^p.val + 2/r^p.val :=
        add_le_add htimeζ (le_of_eq htopζ)
      _ ≤ (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p)*(2:ℝ)^j/r^p.val + 8/r^p.val :=
        add_le_add le_rfl htopζ'
      _ ≤ (64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p)*(2:ℝ)^j/r^p.val + 8*(2:ℝ)^j/r^p.val :=
        add_le_add le_rfl htopp
      _ = Cp*(2:ℝ)^j/r^p.val := by dsimp [Cp]; ring


private theorem perron_zeta_zero_below_source_bottom {n : ℕ}
    (p : PParabolic.Exponent) (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ)
    {x : PParabolic.Space n} {t : ℝ} (ht : t ≤ t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j^p.val) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) (x,t) = 0 := by
  have hrad := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hrad with ⟨_,_,hrnη,hηηo,hηζi,hζiζo,hζorj,hlo,_⟩
  have hsup := perron_zeta_source_tsupport_bound p r hr x₀ t₀ j
  have hbuf := (perron_source_cutoff_time_radius_bounds p r hr j).2.2.2.2.2.1
  have hnot : (x,t) ∉ tsupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) := by
    intro hs
    have htime := (hsup hs).2.1
    have hb : (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j).val ≤
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val)/8 :=
      le_of_lt hbuf
    have hout : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j := by
      have hrn : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by nlinarith [hr,hlo]
      exact (((hrn.trans hrnη).trans hηηo).trans hηζi).trans hζiζo
    have hrj : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j := by
      exact hout.trans hζorj
    have hpow := Real.rpow_lt_rpow hout.le hζorj p.pos
    have hgap : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val :=
      sub_pos.mpr hpow
    dsimp only at htime hb
    nlinarith [ht, hgap]
  by_contra hne
  exact hnot (subset_tsupport _ hne)

private theorem perron_zeta_zero_outside_source_lateral {n : ℕ}
    (p : PParabolic.Exponent) (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ)
    {x : PParabolic.Space n} {t : ℝ} (hx : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j ≤ dist x x₀) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) (x,t) = 0 := by
  have hrad := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hrad with ⟨_,_,hrnη,hηηo,hηζi,hζiζo,hζorj,hlo,hrj⟩
  have hsup := perron_zeta_source_tsupport_bound p r hr x₀ t₀ j
  obtain ⟨_,_,_,_,_,hbuf⟩ := perron_source_cutoff_spatial_radius_bounds r hr j
  have hnot : (x,t) ∉ tsupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) := by
    intro hs
    have hxmem := Metric.mem_closedBall.mp (hsup hs).1
    have hgap : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j+
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j := by
      have hb := le_of_lt hbuf
      nlinarith [hζorj]
    dsimp only at hxmem
    nlinarith [hx, hxmem, hgap]
  by_contra hne
  exact hnot (subset_tsupport _ hne)


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_pair {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n) :
    ∃ Cn Cp : ℝ, Cn = 64*(n:ℝ) ∧ Cp = 64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8 ∧
      0 < Cn ∧ 0 < Cp ∧
      ∀ (r : ℝ) (hr : 0 < r) (x₀ : PParabolic.Space n) (t₀ : ℝ) (j : ℕ),
    (let rj := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j
     let rn := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)
     let Δ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j
     Δ = r*(1/8:ℝ)*(1/2:ℝ)^j ∧ 0 < Δ ∧
       rn < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j ∧
       PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j ∧
       PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j ∧
       PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j ∧
       PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j < rj ∧
       (3/4:ℝ)*r ≤ rn ∧ rj ≤ r) ∧
    ((0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p) ∧
      (∀ x y, (3/4:ℝ)*r ≤ x → x ≤ y →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p*r^(p.val-1)*(y-x) ≤ y^p.val-x^p.val)) ∧
    (let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j
     let Δ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffDelta r j
     δx.val = Δ/128 ∧ 0 < δx.val ∧ 2*δx.val = Δ/64) ∧
    (let ε := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j
     0 < ε.val ∧
     ε.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val)/8 ∧
     ε.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val)/8 ∧
     ε.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val)/8 ∧
     ε.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)^p.val)/8 ∧
     ε.val < (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val)/8 ∧
     ε.val < (r^p.val/8)/8) ∧
    (∀ (R' R'' c d : ℝ), 0 ≤ R' → R' < R'' → c < d →
      (∀ x, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x ≤ 1) ∧
      (∀ x, dist x x₀ ≤ R' → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x = 1) ∧
      (∀ x, R'' ≤ dist x x₀ → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x = 0) ∧
      LipschitzWith (Real.toNNReal (1/(R''-R'))) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') x‖ ≤
        Real.sqrt (n:ℝ)/(R''-R')) ∧
      HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') ∧
      (∀ t, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t ≤ 1) ∧
      (∀ t, t₀-R'^p.val ≤ t → t ≤ t₀+c →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t = 1) ∧
      (∀ t, t ≤ t₀-R''^p.val ∨ t₀+d ≤ t →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d t = 0) ∧
      HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d) ∧
      LipschitzWith
        (Real.toNNReal (1/(R''^p.val-R'^p.val)) + Real.toNNReal (1/(d-c)))
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d) ∧
      (∀ t, |deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRamp p t₀ R' R'' c d) t| ≤
        1/(R''^p.val-R'^p.val)+1/(d-c))) ∧
    (let δx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j
     let δt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j
     let η := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j δx δt
     let ζ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j δx δt
     (ContDiff ℝ (⊤:ℕ∞) η ∧ HasCompactSupport η ∧
       LipschitzWith
         (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)) +
          (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val)) +
           Real.toNNReal (1/(r^p.val/4-r^p.val/8)))) η ∧
       (∀ z, 0≤η z ∧ η z≤1) ∧
       (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z‖ ≤
         (n:ℝ)*Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j))) ∧
       (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η z| ≤
         (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j^p.val)):ℝ) +
         (Real.toNNReal (1/(r^p.val/4-r^p.val/8)):ℝ))) ∧
     (ContDiff ℝ (⊤:ℕ∞) ζ ∧ HasCompactSupport ζ ∧
       LipschitzWith
         (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j)) +
          (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val)) +
           Real.toNNReal (1/(r^p.val-r^p.val/2)))) ζ ∧
       (∀ z, 0≤ζ z ∧ ζ z≤1) ∧
       (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖ ≤
         (n:ℝ)*Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j))) ∧
       (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| ≤
         (Real.toNNReal (1/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j^p.val-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j^p.val)):ℝ) +
         (Real.toNNReal (1/(r^p.val-r^p.val/2)):ℝ)))) ∧
    (∀ x t, dist x x₀ < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) →
      t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1)^p.val < t → t < t₀ →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) (x,t) = 1) ∧
    (∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
      (∀ z, z ∈ tsupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) →
        z.2 ≤ t₀ → z ∈ V) ∧
      (∀ z ∈ V, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) z = 1)) ∧
    (∀ x t, t ≤ t₀-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j^p.val →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) (x,t) = 0) ∧
    (∀ x t, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j ≤ dist x x₀ →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) (x,t) = 0) ∧
    (∀ t, HasCompactSupport (fun x => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) (x,t)) ∧
      IsCompact (tsupport (fun x => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) (x,t))) ∧
      tsupport (fun x => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) (x,t)) ⊆
        Metric.ball x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j)) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z‖ ≤ Cn*(2:ℝ)^j/r) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z‖ ≤ Cn*(2:ℝ)^j/r) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z| ≤ Cp*(2:ℝ)^j/r^p.val) ∧
    (∀ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)) z| ≤ Cp*(2:ℝ)^j/r^p.val) := by
  let Cn : ℝ := 64*(n:ℝ)
  let Cp : ℝ := 64/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p+8
  have hCn : 0 < Cn := by dsimp only [Cn]; exact mul_pos (by norm_num) (by exact_mod_cast hn)
  have hCpbase : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffCp p :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_cutoff_power_gap p 1 1 1 (by norm_num) (by norm_num) le_rfl).1
  have hCp : 0 < Cp := by dsimp only [Cp]; positivity
  refine ⟨Cn,Cp,rfl,rfl,hCn,hCp,?_⟩
  intro r hr x₀ t₀ j
  have hrad := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_radius_buffers r hr j
  rcases hrad with ⟨hΔ,hΔpos,hri,hio,hiζ,hiout,houtj,hlo,hhigh⟩
  have hrn : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r (j+1) := by nlinarith [hr,hlo]
  have hηi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j := hrn.trans hri
  have hηo : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j := hηi.trans hio
  have hζi : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j := hηo.trans hiζ
  have hζwidth : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaInnerRadius r j < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j := hiout
  have hζouter : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronZetaOuterRadius r j := hζi.trans hζwidth
  have hrpow : 0 < r^p.val := Real.rpow_pos_of_pos hr _
  have hηtop : r^p.val/8 < r^p.val/4 := by nlinarith
  have hζtop : r^p.val/2 < r^p.val := by nlinarith
  refine ⟨⟨hΔ,hΔpos,hri,hio,hiζ,hiout,houtj,hlo,hhigh⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_cutoff_power_gap p r r r hr (by nlinarith [hr]) le_rfl).1,
      fun x y hx hxy => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_cutoff_power_gap p r x y hr hx hxy).2⟩
  · dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius]
    refine ⟨rfl, (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).property, ?_⟩
    ring
  · exact Wiener.LocalEnergy.Degenerate.perron_source_cutoff_time_radius_bounds p r hr j
  · intro R' R'' c d hR' hRR hcd
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_ramp_facts p x₀ t₀ R' R'' c d hR' hRR hcd
  · exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perron_source_cutoff_factor_facts p r hr x₀ t₀ j
  · intro x t hx ht ht0
    exact Wiener.LocalEnergy.Degenerate.perron_eta_eq_one_on_next_cylinder p r hr x₀ t₀ j hx ht ht0
  · refine ⟨Wiener.LocalEnergy.Degenerate.perronZetaPlateauNeighborhood p r hr x₀ t₀ j, ?_, ?_, ?_⟩
    · exact IsOpen.prod Metric.isOpen_ball isOpen_Ioo
    · intro z hz ht
      exact Wiener.LocalEnergy.Degenerate.perron_eta_support_before_top_in_zeta_plateau p r hr x₀ t₀ j hz ht
    · intro z hz
      exact Wiener.LocalEnergy.Degenerate.perron_zeta_eq_one_on_plateau_neighborhood p r hr x₀ t₀ j hz
  · intro x t ht
    exact Wiener.LocalEnergy.Degenerate.perron_zeta_zero_below_source_bottom p r hr x₀ t₀ j ht
  · intro x t hx
    exact Wiener.LocalEnergy.Degenerate.perron_zeta_zero_outside_source_lateral p r hr x₀ t₀ j hx
  · intro t
    let ψ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
    let φ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffTime p t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaInnerRadius r j)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j) (r^p.val/8) (r^p.val/4)
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j)
    let f : PParabolic.Space n → ℝ := fun x =>
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff p r x₀ t₀ j (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffTimeRadius p r hr j) (x,t)
    have hψc : HasCompactSupport ψ := (Wiener.LocalEnergy.Degenerate.perronSmoothCutoffSpatial_properties
      p x₀ hio (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)).2.1
    have hψts : tsupport ψ ⊆ Metric.closedBall x₀
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j+(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val) :=
      Wiener.LocalEnergy.Degenerate.perron_smoothSpatialCutoff_tsupport p x₀ _ _ hio (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j)
    have hR : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j+
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j := by
      obtain ⟨_,_,_,_,_,hbuf⟩ := Wiener.LocalEnergy.Degenerate.perron_source_cutoff_spatial_radius_bounds r hr j
      have hb := le_of_lt hbuf
      nlinarith [hiζ,hiout,houtj]
    have hsub : Function.support f ⊆
        Metric.closedBall x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j+
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val) := by
      intro x hx
      have hprod : ψ x*φ t ≠ 0 := by
        change f x ≠ 0 at hx
        simpa [f, ψ, φ, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaCutoff, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffPair,
          PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest] using hx
      exact hψts (subset_tsupport ψ (mul_ne_zero_iff.mp hprod).1)
    have hc : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall x₀ _) hsub
    have hts : tsupport f ⊆ Metric.closedBall x₀
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j+(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val) :=
      closure_minimal hsub Metric.isClosed_closedBall
    have hball : Metric.closedBall x₀
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronEtaOuterRadius r j+(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffSpatialRadius r hr j).val) ⊆
        Metric.ball x₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronCutoffRadius r j) := by
      intro x hx
      exact Metric.mem_ball.mpr
        (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hR)
    exact ⟨hc,hc.isCompact,hts.trans hball⟩
  · rcases Wiener.LocalEnergy.Degenerate.perron_source_cutoff_uniform_derivatives p r hr hn x₀ t₀ j with
      ⟨Cn',Cp',hCne,hCpe,_,_,hηx,hζx,hηt,hζt⟩
    have hCn' : Cn' = Cn := by dsimp only [Cn] at hCne ⊢; exact hCne
    have hCp' : Cp' = Cp := by dsimp only [Cp] at hCpe ⊢; exact hCpe
    rw [hCn'] at hηx hζx
    rw [hCp'] at hηt hζt
    exact ⟨hηx,hζx,hηt,hζt⟩
