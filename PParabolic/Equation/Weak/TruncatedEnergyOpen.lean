/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.TruncatedEnergy
import Mathlib.Analysis.Calculus.LocalExtr.Basic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw
namespace Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn
end Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff
namespace Wiener.LocalEnergy.Weak

/-- Positive-level clipping of a cutoff. -/
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff {n : ℕ} (zeta : PParabolic.Space n × ℝ → ℝ) (δ : ℝ) :
    PParabolic.Space n × ℝ → ℝ := fun y => max (zeta y - δ) 0

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff_bounds {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    (hζ : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (y : PParabolic.Space n × ℝ) : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ y ≤ zeta y := by
  exact ⟨le_max_right _ _, max_le (sub_le_self _ hδ) (hζ y).1⟩

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff_lipschitz {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta) (δ : ℝ) :
    LipschitzWith L (PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ) := by
  have hs : LipschitzWith L (fun y => zeta y - δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hζ.dist_le_mul x y
  exact hs.max_const 0

/-- The total Fréchet derivative of a clipped cutoff vanishes at its zero level,
including nondifferentiability points, by Fermat's theorem. -/
private theorem clippedCutoff_fderiv {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    (hζ : Continuous zeta) (δ : ℝ) (y : PParabolic.Space n × ℝ) :
    fderiv ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ) y =
      if δ < zeta y then fderiv ℝ zeta y else 0 := by
  split_ifs with hy
  · have he : PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ =ᶠ[𝓝 y] (fun z => zeta z - δ) := by
      filter_upwards [hζ.continuousAt.eventually (lt_mem_nhds hy)] with z hz
      exact max_eq_left (sub_nonneg.mpr hz.le)
    rw [he.fderiv_eq, fderiv_sub_const]
  · have hz : PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ y = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))
    apply IsLocalMin.fderiv_eq_zero
    exact Filter.Eventually.of_forall (fun z => by
      rw [hz]
      exact le_max_right _ _)

private theorem clippedCutoff_mono {n : ℕ} (zeta : PParabolic.Space n × ℝ → ℝ)
    {δ ε : ℝ} (h : δ ≤ ε) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta ε y ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ y :=
  max_le_max (sub_le_sub_left h _) le_rfl

private theorem lipschitzWith_zero_cutoff {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    (hζ : LipschitzWith 0 zeta) (a : ℝ) (hb : ∀ x, zeta (x,a) = 0) :
    zeta = 0 := by
  funext y
  have hd := hζ.dist_le_mul y (y.1,a)
  simp only [NNReal.coe_zero, zero_mul, hb] at hd
  exact dist_le_zero.mp hd

private theorem clippedCutoff_timeDerivative {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    (hζ : Continuous zeta) (δ : ℝ) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ) y =
      if δ < zeta y then PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y else 0 := by
  unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
  rw [clippedCutoff_fderiv hζ]
  split_ifs <;> rfl

private theorem clippedCutoff_spatialGradient {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    (hζ : Continuous zeta) (δ : ℝ) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ) y =
      if δ < zeta y then PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y else 0 := by
  unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
  rw [clippedCutoff_fderiv hζ]
  split_ifs
  · rfl
  · ext i
    rfl

private theorem clippedCutoff_timeDerivative_le {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    (hζ : Continuous zeta) (δ : ℝ) (y : PParabolic.Space n × ℝ) :
    |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ) y| ≤ |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y| := by
  rw [clippedCutoff_timeDerivative hζ]
  split_ifs
  · exact le_rfl
  · exact (abs_zero.trans_le (abs_nonneg _))

private theorem clippedCutoff_spatialGradient_le {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    (hζ : Continuous zeta) (δ : ℝ) (y : PParabolic.Space n × ℝ) :
    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ) y‖ ≤ ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖ := by
  rw [clippedCutoff_spatialGradient hζ]
  split_ifs
  · exact le_rfl
  · exact (norm_zero.trans_le (norm_nonneg _))

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff_bottom {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta) {a c δ : ℝ}
    (hb : ∀ x, zeta (x,a) = 0) (hc : (L : ℝ) * |c-a| ≤ δ)
    (x : PParabolic.Space n) : PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ (x,c) = 0 := by
  have hd := hζ.dist_le_mul (x,c) (x,a)
  have hdist : dist (x,c) (x,a) = |c-a| := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_eq_right (abs_nonneg (c-a))
  rw [hb, hdist, Real.dist_eq, sub_zero] at hd
  exact max_eq_right (sub_nonpos.mpr ((le_abs_self _).trans (hd.trans hc)))

/-- Pointwise domination of the two source cutoff densities under clipping. -/
private theorem clippedCutoff_rhs_le {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    (hζ : Continuous zeta) (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1)
    (p q δ : ℝ) (hp : 0 ≤ p) (hqp : p ≤ q) (hq1 : 1 ≤ q) (hδ : 0 ≤ δ)
    (w : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) :
    (max (w y) 0)^p * PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ y^(q-p) *
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ) y‖^p +
      (max (w y) 0)^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ y^(q-1) *
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ) y| ≤
    (max (w y) 0)^p * zeta y^(q-p) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p +
      (max (w y) 0)^2 * zeta y^(q-1) * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y| := by
  have hz := PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff_bounds hζ01 hδ y
  have hs := Real.rpow_le_rpow (norm_nonneg _) (clippedCutoff_spatialGradient_le hζ δ y) hp
  have ht := clippedCutoff_timeDerivative_le hζ δ y
  have hsp := Real.rpow_le_rpow hz.1 hz.2 (sub_nonneg.mpr hqp)
  have htp := Real.rpow_le_rpow hz.1 hz.2 (sub_nonneg.mpr hq1)
  apply add_le_add
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_left hsp (Real.rpow_nonneg (le_max_right _ _) _)) hs
      (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
        (Real.rpow_nonneg (hζ01 y).1 _))
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_left htp (sq_nonneg _)) ht (abs_nonneg _)
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hζ01 y).1 _))

/-- Countable supremum commutes with the extended essential supremum. -/
private theorem essSup_iSup_nat_ennreal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℕ → α → ℝ≥0∞) :
    essSup (fun x => ⨆ j, f j x) μ = ⨆ j, essSup (f j) μ := by
  apply le_antisymm
  · refine essSup_le_of_ae_le _ ?_
    have ha : ∀ᵐ x ∂μ, ∀ j, f j x ≤ essSup (f j) μ :=
      ae_all_iff.mpr (fun j => ENNReal.ae_le_essSup (f j))
    filter_upwards [ha] with x hx
    exact iSup_le (fun j => (hx j).trans (le_iSup (fun k => essSup (f k) μ) j))
  · apply iSup_le
    intro j
    exact essSup_mono_ae (Filter.Eventually.of_forall (fun x => le_iSup (fun k => f k x) j))

/-- A common bound on simultaneous increasing energy sums survives exhaustion. -/
private theorem iSup_add_iSup_le_of_monotone {A B : ℕ → ℝ≥0∞} {K : ℝ≥0∞}
    (hA : Monotone A) (hB : Monotone B) (h : ∀ j, A j + B j ≤ K) :
    (⨆ j, A j) + (⨆ j, B j) ≤ K := by
  rw [ENNReal.iSup_add]
  apply iSup_le
  intro i
  rw [ENNReal.add_iSup]
  apply iSup_le
  intro j
  exact (add_le_add (hA (Nat.le_max_left i j)) (hB (Nat.le_max_right i j))).trans
    (h (max i j))

/-- Closure of a positive-radius source cube, including dimension zero. -/
private theorem source_cube_closure_eq {n : ℕ} {R : ℝ} (hR : 0 < R) :
    closure {x : PParabolic.Space n | ∀ i, |x i| < R} = {x | ∀ i, |x i| ≤ R} := by
  have hbox : {x : PParabolic.Space n | ∀ i, |x i| < R} =
      Set.pi univ (fun _ : Fin n => Ioo (-R) R) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo, abs_lt]
  rw [hbox, closure_pi_set]
  simp only [closure_Ioo (by linarith : -R ≠ R)]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc, Set.mem_ofPred_eq, abs_le]

private theorem source_cube_closure_subset {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    closure {x : PParabolic.Space n | ∀ i, |x i| < r} ⊆ {x | ∀ i, |x i| < R} := by
  rw [source_cube_closure_eq hr]
  exact fun x hx i => (hx i).trans_lt hrR

/-- Lipschitz positivity propagates across a distance whose cost is below the level. -/
private theorem cutoff_pos_of_dist_le {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta) {δ d : ℝ} {y z : PParabolic.Space n × ℝ}
    (hy : δ < zeta y) (hcost : (L : ℝ) * d ≤ δ) (hd : dist y z ≤ d) :
    0 < zeta z := by
  have h := hζ.dist_le_mul y z
  have habs : |zeta y - zeta z| ≤ (L : ℝ) * dist y z := by
    simpa only [Real.dist_eq] using h
  have h' : zeta y - zeta z ≤ (L : ℝ) * d :=
    (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg))
  linarith only [hy, hcost, h']

private theorem source_space_dist_update_le {n : ℕ} (x : PParabolic.Space n) (i : Fin n) (v : ℝ) :
    dist x (Function.update x i v) ≤ |x i-v| := by
  apply (dist_pi_le_iff (abs_nonneg (x i-v))).mpr
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, Real.dist_eq, le_refl]
  · simp only [Function.update_of_ne hj, dist_self]
    exact abs_nonneg _

/-- A positive level of the source cutoff stays quantitatively away from each side. -/
private theorem cutoff_level_coordinate_bound {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta) {R δ d t : ℝ}
    (hs : tsupport (fun x => zeta (x,t)) ⊆ closure {x : PParabolic.Space n | ∀ i, |x i| < R})
    (hR : 0 < R) (hd : 0 ≤ d) (hcost : (L : ℝ) * d ≤ δ)
    {x : PParabolic.Space n} (hx : δ < zeta (x,t)) (i : Fin n) : |x i| ≤ R-d := by
  have hpos (v : ℝ) (hv : |x i-v| ≤ d) :
      0 < zeta (Function.update x i v,t) := by
    apply cutoff_pos_of_dist_le hζ hx hcost
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact (source_space_dist_update_le x i v).trans hv
  have hbound (v : ℝ) (hv : |x i-v| ≤ d) : |v| ≤ R := by
    have hp := hpos v hv
    have hm := hs (subset_tsupport _ (ne_of_gt hp))
    rw [source_cube_closure_eq hR] at hm
    simpa only [Function.update_self] using hm i
  have hup := hbound (x i+d) (by simpa only [sub_add_cancel_left, abs_neg, abs_of_nonneg hd] using (le_rfl : d ≤ d))
  have hlo := hbound (x i-d) (by simpa only [sub_sub_cancel, abs_of_nonneg hd] using (le_rfl : d ≤ d))
  rw [abs_le] at hup hlo ⊢
  constructor <;> linarith only [hup.2, hlo.1]

/-- Positive clipping has section support inside the shrunken closed source cube. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff_section_support {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    {L : ℝ≥0} (hζ : LipschitzWith L zeta) {R δ d t : ℝ}
    (hs : tsupport (fun x => zeta (x,t)) ⊆ closure {x : PParabolic.Space n | ∀ i, |x i| < R})
    (hR : 0 < R) (hd : 0 ≤ d) (hRd : 0 < R-d) (hcost : (L : ℝ) * d ≤ δ) :
    tsupport (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ (x,t)) ⊆
      closure {x : PParabolic.Space n | ∀ i, |x i| < R-d} := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  rw [Wiener.LocalEnergy.Weak.source_cube_closure_eq hRd]
  have hp : δ < zeta (x,t) := by
    have hn : max (zeta (x,t)-δ) 0 ≠ 0 := hx
    have hp : 0 < max (zeta (x,t)-δ) 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hn)
    simpa only [lt_max_iff, lt_self_iff_false, or_false, sub_pos] using hp
  exact fun i => Wiener.LocalEnergy.Weak.cutoff_level_coordinate_bound hζ hs hR hd hcost hp i

/-- Shrinking positive buffers exist within both spatial and time margins. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_exhaustion_buffers {R a b : ℝ} (hR : 0 < R) (hab : a < b) :
    ∃ d : ℕ → ℝ, StrictAnti d ∧ (∀ j, 0 < d j ∧ d j < R ∧ 2*d j < b-a) ∧
      Tendsto d atTop (𝓝 0) := by
  obtain ⟨d, hanti, hd, ht⟩ := exists_seq_strictAnti_tendsto'
    (lt_min hR (half_pos (sub_pos.mpr hab)))
  refine ⟨d, hanti, fun j => ⟨(hd j).1, (lt_min_iff.mp (hd j).2).1, ?_⟩, ht⟩
  have hj := (lt_min_iff.mp (hd j).2).2
  linarith only [hj]

/-- The buffered closed cylinder lies in the original open cylinder. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.source_buffered_closed_subset {n : ℕ} {R a b d : ℝ}
    (hd : 0 < d) (hdR : d < R) :
    closure {x : PParabolic.Space n | ∀ i, |x i| < R-d} ×ˢ Icc (a+d) (b-d) ⊆
      {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b := by
  intro y hy
  refine ⟨Wiener.LocalEnergy.Weak.source_cube_closure_subset (sub_pos.mpr hdR) (sub_lt_self R hd) hy.1, ?_⟩
  exact ⟨by linarith only [hy.2.1, hd], by linarith only [hy.2.2, hd]⟩

/-- Smaller positive buffers give larger open cylinders. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.source_buffered_cylinder_mono {n : ℕ} {R a b d e : ℝ} (hed : e ≤ d) :
    {x : PParabolic.Space n | ∀ i, |x i| < R-d} ×ˢ Ioo (a+d) (b-d) ⊆
      {x : PParabolic.Space n | ∀ i, |x i| < R-e} ×ˢ Ioo (a+e) (b-e) := by
  intro y hy
  refine ⟨fun i => (hy.1 i).trans_le (sub_le_sub_left hed R), ?_⟩
  exact ⟨lt_of_le_of_lt (add_le_add_right hed a) hy.2.1,
    lt_of_lt_of_le hy.2.2 (sub_le_sub_left hed b)⟩

/-- Every point of the original open cylinder eventually lies in the buffered cylinders. -/
private theorem source_buffered_cylinder_eventually {n : ℕ} {R a b : ℝ} {d : ℕ → ℝ}
    (ht : Tendsto d atTop (𝓝 0)) {y : PParabolic.Space n × ℝ}
    (hy : y ∈ {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b) :
    ∀ᶠ j in atTop, y ∈ {x : PParabolic.Space n | ∀ i, |x i| < R-d j} ×ˢ
      Ioo (a+d j) (b-d j) := by
  have hx : ∀ᶠ j in atTop, ∀ i, d j < R-|y.1 i| := by
    apply Filter.eventually_all.mpr
    intro i
    exact ht.eventually (gt_mem_nhds (sub_pos.mpr (hy.1 i)))
  have ha := ht.eventually (gt_mem_nhds (sub_pos.mpr hy.2.1))
  have hb := ht.eventually (gt_mem_nhds (sub_pos.mpr hy.2.2))
  filter_upwards [hx, ha, hb] with j hj hja hjb
  refine ⟨fun i => ?_, ?_, ?_⟩
  · linarith only [hj i]
  · linarith only [hja]
  · linarith only [hjb]

/-- The clipped cutoff tends pointwise to the original nonnegative cutoff. -/
private theorem clippedCutoff_tendsto {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ} {δ : ℕ → ℝ}
    (ht : Tendsto δ atTop (𝓝 0)) (hζ : ∀ y, 0 ≤ zeta y) (y : PParabolic.Space n × ℝ) :
    Tendsto (fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta (δ j) y) atTop (𝓝 (zeta y)) := by
  have h : Tendsto (fun j => max (zeta y - δ j) 0) atTop
      (𝓝 (max (zeta y - 0) 0)) :=
    (tendsto_const_nhds.sub ht).max tendsto_const_nhds
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff, sub_zero, max_eq_left (hζ y)] using h

/-- The closed-cylinder estimate applies to every positive clipped buffer. -/
private theorem exists_lower_truncated_energy_clipped_constant (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u g →
      ∀ (R a b k : ℝ), 0 < R → a < b →
      {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b ⊆ U →
      ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
      (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
      (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < R}) →
      (∀ x, zeta (x,a) = 0) → ∀ (d δ : ℝ),
      0 < d → d < R → 2*d < b-a → (L : ℝ)*d ≤ δ →
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R-d}
      let z := PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ
      let rhs : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal
        ((max (k-u y) 0)^p.val*z y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient z y‖^p.val +
         (max (k-u y) 0)^2*z y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative z y|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (a+d) (b-d)
      (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
        (z (x,t)^q*(max (k-u (x,t)) 0)^2)) (volume.restrict (Ioo (a+d) (b-d)))) +
        (∫⁻ y, ENNReal.ofReal (z y^q*‖if u y < k then -g y else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (a+d) (b-d)) ≤ ENNReal.ofReal C*rhs := by
  obtain ⟨C, hC, hsource⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_truncated_energy_constant_extended p q hq
  refine ⟨C, hC, ?_⟩
  intro n U hU u g hu R a b k hR _hab hQ zeta L hζ hζ01 hs hb d δ hd hdR hdab hcost
  have hδ : 0 ≤ δ := (mul_nonneg L.coe_nonneg hd.le).trans hcost
  have hsmall : a+d < b-d := by linarith only [hdab]
  apply hsource n U hU u g hu (R-d) (a+d) (b-d) k (sub_pos.mpr hdR) hsmall
  · exact (PParabolic.Equation.Internal.LocalEnergy.Weak.source_buffered_closed_subset hd hdR).trans hQ
  · exact PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff_lipschitz hζ δ
  · intro y
    have hz := PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff_bounds hζ01 hδ y
    exact ⟨hz.1, hz.2.trans (hζ01 y).2⟩
  · intro t ht
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff_section_support hζ (hs t ?_) hR hd.le (sub_pos.mpr hdR) hcost
    exact ⟨by linarith only [ht.1, hd], by linarith only [ht.2, hd]⟩
  · intro x
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff_bottom hζ hb
    simpa only [add_sub_cancel_left, abs_of_nonneg hd.le] using hcost

private theorem source_buffered_measure_le {n : ℕ} {R a b d : ℝ} (hd : 0 ≤ d) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R-d} (a+d) (b-d) ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b := by
  apply Measure.prod_mono
  · apply Measure.restrict_mono_set
    exact fun x hx i => (hx i).trans_le (sub_le_self R hd)
  · apply Measure.restrict_mono_set
    exact fun t ht => ⟨by linarith only [ht.1, hd], by linarith only [ht.2, hd]⟩

/-- The buffered clipped right-hand side is bounded by the original extended density. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff_buffered_rhs_le {n : ℕ} {zeta : PParabolic.Space n × ℝ → ℝ}
    (hζ : Continuous zeta) (hζ01 : ∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1)
    (p q δ R a b d : ℝ) (hp : 0 ≤ p) (hqp : p ≤ q) (hq1 : 1 ≤ q)
    (hδ : 0 ≤ δ) (hd : 0 ≤ d) (w : PParabolic.Space n × ℝ → ℝ) :
    (∫⁻ y, ENNReal.ofReal
      ((max (w y) 0)^p * PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ y^(q-p) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ) y‖^p +
       (max (w y) 0)^2 * PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ y^(q-1) *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ) y|)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R-d} (a+d) (b-d)) ≤
    ∫⁻ y, ENNReal.ofReal
      ((max (w y) 0)^p*zeta y^(q-p)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p +
       (max (w y) 0)^2*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b := by
  apply le_trans (lintegral_mono (fun y => ENNReal.ofReal_le_ofReal
    (Wiener.LocalEnergy.Weak.clippedCutoff_rhs_le hζ hζ01 p q δ hp hqp hq1 hδ w y)))
  exact lintegral_mono' (Wiener.LocalEnergy.Weak.source_buffered_measure_le hd) le_rfl

/-- The two source energies vanish for the identically zero cutoff. -/
private theorem lower_truncated_energy_zero_cutoff {n : ℕ} (p : PParabolic.Exponent) {q : ℝ} (hq : 0 < q)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (D : Set (PParabolic.Space n)) (a b k : ℝ) :
    (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
      ((0:ℝ)^q*(max (k-u (x,t)) 0)^2)) (volume.restrict (Ioo a b))) +
      (∫⁻ y, ENNReal.ofReal ((0:ℝ)^q*‖if u y < k then -g y else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
  simp only [Real.zero_rpow hq.ne', zero_mul, ENNReal.ofReal_zero, lintegral_zero,
    add_zero]
  exact essSup_const_bot

/-- Monotone convergence for the clipped nonnegative energy densities on increasing sets. -/
private theorem clipped_energy_lintegral_exhaustion {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s v : α → ℝ) (hs : AEMeasurable s μ) (hv : AEMeasurable v μ)
    (hs0 : ∀ x, 0 ≤ s x) (hv0 : ∀ x, 0 ≤ v x) {q : ℝ} (hq : 0 ≤ q)
    (E : ℕ → Set α) (hE : ∀ j, MeasurableSet (E j)) (hmono : Monotone E)
    (hex : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ E j)
    (δ : ℕ → ℝ) (hδ : Antitone δ) (ht : Tendsto δ atTop (𝓝 0)) :
    (∫⁻ x, ENNReal.ofReal (s x^q*v x) ∂μ) =
      ⨆ j, ∫⁻ x in E j, ENNReal.ofReal ((max (s x-δ j) 0)^q*v x) ∂μ := by
  let f : ℕ → α → ℝ≥0∞ := fun j => (E j).indicator
    (fun x => ENNReal.ofReal ((max (s x-δ j) 0)^q*v x))
  have hfm : ∀ j, AEMeasurable (f j) μ := by
    intro j
    exact (((hs.sub_const (δ j)).max aemeasurable_const).pow_const q |>.mul hv |>.ennreal_ofReal).indicator (hE j)
  have hfmono : Monotone f := by
    intro i j hij x
    by_cases hx : x ∈ E i
    · have hxj := hmono hij hx
      simp only [f, Set.indicator_of_mem hx, Set.indicator_of_mem hxj]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (hv0 x)
      exact Real.rpow_le_rpow (le_max_right _ _)
        (max_le_max (sub_le_sub_left (hδ hij) _) le_rfl) hq
    · simp only [f, Set.indicator_of_notMem hx]
      exact bot_le
  have hlim : ∀ᵐ x ∂μ, (⨆ j, f j x) = ENNReal.ofReal (s x^q*v x) := by
    filter_upwards [hex] with x hx
    apply iSup_eq_of_tendsto (fun i j hij => hfmono hij x)
    have hc : Tendsto (fun j => max (s x-δ j) 0) atTop (𝓝 (s x)) := by
      have h : Tendsto (fun j => max (s x-δ j) 0) atTop (𝓝 (max (s x-0) 0)) :=
        (tendsto_const_nhds.sub ht).max tendsto_const_nhds
      simpa only [sub_zero, max_eq_left (hs0 x)] using h
    have ht' : Tendsto (fun j => ENNReal.ofReal ((max (s x-δ j) 0)^q*v x)) atTop
        (𝓝 (ENNReal.ofReal (s x^q*v x))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((Real.continuous_rpow_const hq).tendsto (s x)).comp hc |>.mul_const (v x))
    apply ht'.congr'
    filter_upwards [hx] with j hj
    exact (Set.indicator_of_mem hj (fun z => ENNReal.ofReal ((max (s z-δ j) 0)^q*v z))).symm
  have heq : (fun x => ⨆ j, f j x) =ᵐ[μ] (fun x => ENNReal.ofReal (s x^q*v x)) := hlim
  calc
    _ = ∫⁻ x, ⨆ j, f j x ∂μ := lintegral_congr_ae heq.symm
    _ = ⨆ j, ∫⁻ x, f j x ∂μ := lintegral_iSup' hfm (Filter.Eventually.of_forall
      (fun x i j hij => hfmono hij x))
    _ = _ := by
      congr 1
      funext j
      exact lintegral_indicator (hE j) _

/-- The buffered cylinders exhaust the original open cylinder as actual sets. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.source_buffered_cylinder_iUnion {n : ℕ} {R a b : ℝ} {d : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (ht : Tendsto d atTop (𝓝 0)) :
    (⋃ j, {x : PParabolic.Space n | ∀ i, |x i| < R-d j} ×ˢ Ioo (a+d j) (b-d j)) =
      {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro j y hy
    refine ⟨fun i => (hy.1 i).trans_le (sub_le_self R (hd j)), ?_⟩
    exact ⟨by linarith only [hy.2.1, hd j], by linarith only [hy.2.2, hd j]⟩
  · intro y hy
    obtain ⟨j, hj⟩ := (Wiener.LocalEnergy.Weak.source_buffered_cylinder_eventually ht hy).exists
    exact Set.mem_iUnion.mpr ⟨j, hj⟩

/-- No global energy integrability is needed for source-cylinder measurability. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.source_cylinder_measurable {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u g) {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hQ : D ×ˢ Ioo a b ⊆ U) :
    AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      AEStronglyMeasurable g (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono_set volume hQ
  exact ⟨hu.1.1.mono_measure hm, hu.1.2.1.mono_measure hm⟩

/-- Zero extension of the buffered time profile preserves its essential supremum. -/
private theorem source_buffered_essSup_transport (a b d : ℝ) (hd : 0 ≤ d) (f : ℝ → ℝ≥0∞) :
    essSup ((Ioo (a+d) (b-d)).indicator f) (volume.restrict (Ioo a b)) =
      essSup f (volume.restrict (Ioo (a+d) (b-d))) := by
  rw [ENNReal.essSup_indicator_eq_essSup_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ioo]
  have hs : Ioo (a+d) (b-d) ⊆ Ioo a b := fun t ht =>
    ⟨by linarith only [ht.1, hd], by linarith only [ht.2, hd]⟩
  rw [Set.inter_eq_left.mpr hs]

/-- Every clipped buffered energy sum has the same bound by the original source RHS. -/
private theorem exists_lower_truncated_energy_buffered_constant (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u g →
      ∀ (R a b k : ℝ), 0 < R → a < b →
      {x : PParabolic.Space n | ∀ i, |x i| < R} ×ˢ Ioo a b ⊆ U →
      ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
      (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
      (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i| < R}) →
      (∀ x, zeta (x,a) = 0) → ∀ (d δ : ℝ),
      0 < d → d < R → 2*d < b-a → (L : ℝ)*d ≤ δ →
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R-d}
      let z := PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta δ
      let rhs : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal
        ((max (k-u y) 0)^p.val*zeta y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val +
         (max (k-u y) 0)^2*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b
      (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
        (z (x,t)^q*(max (k-u (x,t)) 0)^2)) (volume.restrict (Ioo (a+d) (b-d)))) +
        (∫⁻ y, ENNReal.ofReal (z y^q*‖if u y < k then -g y else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (a+d) (b-d)) ≤ ENNReal.ofReal C*rhs := by
  obtain ⟨C, hC, hlocal⟩ := exists_lower_truncated_energy_clipped_constant p q hq
  refine ⟨C, hC, ?_⟩
  intro n U hU u g hu R a b k hR hab hQ zeta L hζ hζ01 hs hb d δ hd hdR hdab hcost
  have hδ : 0 ≤ δ := (mul_nonneg L.coe_nonneg hd.le).trans hcost
  have hqp : p.val ≤ q := (le_max_left _ _).trans hq
  have hq1 : 1 ≤ q := p.one_lt.le.trans hqp
  exact (hlocal n U hU u g hu R a b k hR hab hQ zeta L hζ hζ01 hs hb
    d δ hd hdR hdab hcost).trans
    (mul_le_mul le_rfl (PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff_buffered_rhs_le hζ.continuous hζ01 p.val q δ R a b d
      p.pos.le hqp hq1 hδ hd.le (fun y => k-u y)) bot_le bot_le)

/-- Clipped nonnegative energy integrals increase under domain enlargement and level decrease. -/
private theorem clipped_energy_lintegral_mono {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (hμ : μ ≤ ν) (s v : α → ℝ) (hv : ∀ x, 0 ≤ v x)
    {q δ ε : ℝ} (hq : 0 ≤ q) (hεδ : ε ≤ δ) :
    (∫⁻ x, ENNReal.ofReal ((max (s x-δ) 0)^q*v x) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal ((max (s x-ε) 0)^q*v x) ∂ν := by
  apply lintegral_mono' hμ
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (hv x)
  exact Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max (sub_le_sub_left hεδ _) le_rfl) hq

private theorem source_cube_subset_of_buffer {n : ℕ} {R d : ℝ} (hd : 0 ≤ d) :
    {x : PParabolic.Space n | ∀ i, |x i| < R-d} ⊆ {x | ∀ i, |x i| < R} :=
  fun _x hx i => (hx i).trans_le (sub_le_self R hd)

/-- Spatial clipped energy exhaustion on the full original cube. -/
private theorem clipped_energy_spatial_exhaustion {n : ℕ} {R : ℝ} {d δ : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hdR : ∀ j, d j < R) (hda : Antitone d)
    (hdt : Tendsto d atTop (𝓝 0)) (hδa : Antitone δ) (hδt : Tendsto δ atTop (𝓝 0))
    (s v : PParabolic.Space n → ℝ)
    (hs : AEMeasurable s (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < R}))
    (hv : AEMeasurable v (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < R}))
    (hs0 : ∀ x, 0 ≤ s x) (hv0 : ∀ x, 0 ≤ v x) {q : ℝ} (hq : 0 ≤ q) :
    (∫⁻ x in {x : PParabolic.Space n | ∀ i, |x i| < R}, ENNReal.ofReal (s x^q*v x)) =
      ⨆ j, ∫⁻ x in {x : PParabolic.Space n | ∀ i, |x i| < R-d j},
        ENNReal.ofReal ((max (s x-δ j) 0)^q*v x) := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let E : ℕ → Set (PParabolic.Space n) := fun j => {x | ∀ i, |x i| < R-d j}
  have hE : ∀ j, MeasurableSet (E j) := fun j =>
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (sub_pos.mpr (hdR j))).1.measurableSet
  have hmono : Monotone E := fun i j hij x hx k =>
    (hx k).trans_le (sub_le_sub_left (hda hij) R)
  have hex : ∀ᵐ x ∂volume.restrict D, ∀ᶠ j in atTop, x ∈ E j := by
    filter_upwards [ae_restrict_mem ((PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (lt_of_le_of_lt (hd 0) (hdR 0))).1.measurableSet)] with x hx
    have he : ∀ᶠ j in atTop, ∀ i, d j < R-|x i| :=
      Filter.eventually_all.mpr (fun i => hdt.eventually (gt_mem_nhds (sub_pos.mpr (hx i))))
    filter_upwards [he] with j hj
    exact fun i => by linarith only [hj i]
  calc
    _ = ⨆ j, ∫⁻ x in E j, ENNReal.ofReal ((max (s x-δ j) 0)^q*v x)
        ∂volume.restrict D := clipped_energy_lintegral_exhaustion
          (volume.restrict D) s v hs hv hs0 hv0 hq E hE hmono hex δ hδa hδt
    _ = _ := by
      congr 1
      funext j
      rw [Measure.restrict_restrict_of_subset (source_cube_subset_of_buffer (hd j))]

/-- Restricting the original cylinder to an inner cylinder gives its actual product measure. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_restrict_inner {n : ℕ} {D E : Set (PParabolic.Space n)} {a b c e : ℝ}
    (hE : E ×ˢ Ioo c e ⊆ D ×ˢ Ioo a b) :
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b).restrict (E ×ˢ Ioo c e) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E c e := by
  simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  exact Measure.restrict_restrict_of_subset hE

/-- Spacetime clipped energy exhaustion on the original cylinder. -/
private theorem clipped_energy_spacetime_exhaustion {n : ℕ} {R a b : ℝ} {d δ : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hdR : ∀ j, d j < R) (hda : Antitone d)
    (hdt : Tendsto d atTop (𝓝 0)) (hδa : Antitone δ) (hδt : Tendsto δ atTop (𝓝 0))
    (s v : PParabolic.Space n × ℝ → ℝ)
    (hs : AEMeasurable s (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b))
    (hv : AEMeasurable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b))
    (hs0 : ∀ y, 0 ≤ s y) (hv0 : ∀ y, 0 ≤ v y) {q : ℝ} (hq : 0 ≤ q) :
    (∫⁻ y, ENNReal.ofReal (s y^q*v y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) =
      ⨆ j, ∫⁻ y, ENNReal.ofReal ((max (s y-δ j) 0)^q*v y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R-d j} (a+d j) (b-d j) := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let E : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    {x | ∀ i, |x i| < R-d j} ×ˢ Ioo (a+d j) (b-d j)
  have hE : ∀ j, MeasurableSet (E j) := fun j =>
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (sub_pos.mpr (hdR j))).1.measurableSet.prod measurableSet_Ioo
  have hmono : Monotone E := fun i j hij => PParabolic.Equation.Internal.LocalEnergy.Weak.source_buffered_cylinder_mono (hda hij)
  have hex : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, ∀ᶠ j in atTop, y ∈ E j := by
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (D ×ˢ Ioo a b) :=
      Measure.prod_restrict D (Ioo a b)
    rw [hm]
    filter_upwards [ae_restrict_mem ((PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (lt_of_le_of_lt (hd 0) (hdR 0))).1.measurableSet.prod measurableSet_Ioo)] with y hy
    exact source_buffered_cylinder_eventually hdt hy
  calc
    _ = ⨆ j, ∫⁻ y in E j, ENNReal.ofReal ((max (s y-δ j) 0)^q*v y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := clipped_energy_lintegral_exhaustion
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) s v hs hv hs0 hv0 hq E hE hmono hex δ hδa hδt
    _ = _ := by
      congr 1
      funext j
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_restrict_inner]
      simpa only [sub_zero, add_zero] using
        (PParabolic.Equation.Internal.LocalEnergy.Weak.source_buffered_cylinder_mono (n := n) (R := R) (a := a) (b := b) (hd j))

/-- An increasing nonnegative sequence has the same supremum after eventual zero extension. -/
private theorem iSup_indicator_eq_of_eventually {α : Type*} (E : ℕ → Set α)
    (f : ℕ → α → ℝ≥0∞) (hmono : ∀ x, Monotone (fun j => f j x))
    (x : α) (hx : ∀ᶠ j in atTop, x ∈ E j) :
    (⨆ j, (E j).indicator (f j) x) = ⨆ j, f j x := by
  classical
  apply le_antisymm
  · apply iSup_le
    intro j
    exact ((Set.indicator_le_self (E j) (f j)) x).trans (le_iSup (fun k => f k x) j)
  · apply iSup_le
    intro i
    obtain ⟨j, hj, hij⟩ := (hx.and (eventually_ge_atTop i)).exists
    exact (hmono x hij).trans (le_iSup_of_le j (by rw [Set.indicator_of_mem hj]))

/-- Terminal spatial energies and their essential suprema exhaust the source profile. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.source_terminal_energy_exhaustion {n : ℕ} {R a b k q : ℝ} {d δ : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hdR : ∀ j, d j < R) (hda : Antitone d)
    (hdt : Tendsto d atTop (𝓝 0)) (hδa : Antitone δ) (hδt : Tendsto δ atTop (𝓝 0))
    (zeta u : PParabolic.Space n × ℝ → ℝ) (hζ : Continuous zeta) (hζ0 : ∀ y, 0 ≤ zeta y)
    (hu : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b))
    (hq : 0 ≤ q) :
    let F := fun j t => ∫⁻ x in {x : PParabolic.Space n | ∀ i, |x i| < R-d j},
      ENNReal.ofReal ((PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta (δ j) (x,t))^q*(max (k-u (x,t)) 0)^2)
    (essSup (fun t => ∫⁻ x in {x : PParabolic.Space n | ∀ i, |x i| < R},
      ENNReal.ofReal (zeta (x,t)^q*(max (k-u (x,t)) 0)^2)) (volume.restrict (Ioo a b))) =
      (⨆ j, essSup (F j) (volume.restrict (Ioo (a+d j) (b-d j)))) ∧
    Monotone (fun j => essSup (F j) (volume.restrict (Ioo (a+d j) (b-d j)))) := by
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let Dj : ℕ → Set (PParabolic.Space n) := fun j => {x | ∀ i, |x i| < R-d j}
  let Ij : ℕ → Set ℝ := fun j => Ioo (a+d j) (b-d j)
  let F : ℕ → ℝ → ℝ≥0∞ := fun j t => ∫⁻ x in Dj j,
    ENNReal.ofReal ((PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta (δ j) (x,t))^q*(max (k-u (x,t)) 0)^2)
  let A : ℕ → ℝ → ℝ≥0∞ := fun j => (Ij j).indicator (F j)
  have hFmono : ∀ t, Monotone (fun j => F j t) := by
    intro t i j hij
    apply Wiener.LocalEnergy.Weak.clipped_energy_lintegral_mono _ (fun x => zeta (x,t))
      (fun x => (max (k-u (x,t)) 0)^2) (fun x => sq_nonneg _) hq (hδa hij)
    exact Measure.restrict_mono_set volume (fun x hx l =>
      (hx l).trans_le (sub_le_sub_left (hda hij) R))
  have hAmono : Monotone A := by
    intro i j hij t
    by_cases ht : t ∈ Ij i
    · have htj : t ∈ Ij j := ⟨lt_of_le_of_lt (add_le_add_right (hda hij) a) ht.1,
        lt_of_lt_of_le ht.2 (sub_le_sub_left (hda hij) b)⟩
      simpa only [A, Set.indicator_of_mem ht, Set.indicator_of_mem htj] using hFmono t hij
    · simp only [A, Set.indicator_of_notMem ht]
      exact bot_le
  have htransport (j : ℕ) : essSup (A j) (volume.restrict (Ioo a b)) =
      essSup (F j) (volume.restrict (Ij j)) := Wiener.LocalEnergy.Weak.source_buffered_essSup_transport a b (d j) (hd j) (F j)
  have hEmono : Monotone (fun j => essSup (F j) (volume.restrict (Ij j))) := by
    intro i j hij
    change essSup (F i) (volume.restrict (Ij i)) ≤ essSup (F j) (volume.restrict (Ij j))
    rw [← htransport i, ← htransport j]
    exact essSup_mono_ae (Filter.Eventually.of_forall (fun t => hAmono hij t))
  have hus : ∀ᵐ t ∂volume.restrict (Ioo a b),
      AEStronglyMeasurable (fun x => u (x,t)) (volume.restrict D) := hu.prodMk_right
  have hlim : (fun t => ∫⁻ x in D, ENNReal.ofReal (zeta (x,t)^q*(max (k-u (x,t)) 0)^2))
      =ᵐ[volume.restrict (Ioo a b)] (fun t => ⨆ j, A j t) := by
    filter_upwards [hus, ae_restrict_mem measurableSet_Ioo] with t hut ht
    have hv : AEMeasurable (fun x => (max (k-u (x,t)) 0)^2) (volume.restrict D) :=
      ((aemeasurable_const.sub hut.aemeasurable).max aemeasurable_const).pow_const 2
    have hs : AEMeasurable (fun x => zeta (x,t)) (volume.restrict D) :=
      (hζ.comp (continuous_id.prodMk continuous_const)).aemeasurable
    have hsp := Wiener.LocalEnergy.Weak.clipped_energy_spatial_exhaustion hd hdR hda hdt hδa hδt
      (fun x => zeta (x,t)) (fun x => (max (k-u (x,t)) 0)^2)
      hs hv (fun x => hζ0 (x,t)) (fun x => sq_nonneg _) hq
    have htime : ∀ᶠ j in atTop, t ∈ Ij j := by
      have ha := hdt.eventually (gt_mem_nhds (sub_pos.mpr ht.1))
      have hb := hdt.eventually (gt_mem_nhds (sub_pos.mpr ht.2))
      filter_upwards [ha, hb] with j hja hjb
      exact ⟨by linarith only [hja], by linarith only [hjb]⟩
    have hind := Wiener.LocalEnergy.Weak.iSup_indicator_eq_of_eventually Ij F hFmono t htime
    exact hsp.trans hind.symm
  refine ⟨?_, hEmono⟩
  calc
    _ = essSup (fun t => ⨆ j, A j t) (volume.restrict (Ioo a b)) := essSup_congr_ae hlim
    _ = ⨆ j, essSup (A j) (volume.restrict (Ioo a b)) := Wiener.LocalEnergy.Weak.essSup_iSup_nat_ennreal _ A
    _ = _ := congrArg iSup (funext htransport)

/-- The actual truncated-gradient spacetime energy is the increasing supremum of buffered energies. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.source_spacetime_energy_exhaustion {n : ℕ} {p : PParabolic.Exponent} {R a b k q : ℝ}
    {d δ : ℕ → ℝ} (hd : ∀ j, 0 ≤ d j) (hdR : ∀ j, d j < R) (hda : Antitone d)
    (hdt : Tendsto d atTop (𝓝 0)) (hδa : Antitone δ) (hδt : Tendsto δ atTop (𝓝 0))
    (zeta u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hζ : Continuous zeta) (hζ0 : ∀ y, 0 ≤ zeta y)
    (hu : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b))
    (hg : AEStronglyMeasurable g (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b))
    (hq : 0 ≤ q) :
    let B := fun j => ∫⁻ y, ENNReal.ofReal
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.clippedCutoff zeta (δ j) y)^q*‖if u y < k then -g y else 0‖^p.val)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R-d j} (a+d j) (b-d j)
    (∫⁻ y, ENNReal.ofReal (zeta y^q*‖if u y < k then -g y else 0‖^p.val)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) = (⨆ j, B j) ∧ Monotone B := by
  let v := fun y => ‖if u y < k then -g y else 0‖^p.val
  have hv : AEMeasurable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) := by
    have hset : NullMeasurableSet {y | u y < k}
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) :=
      nullMeasurableSet_lt hu.aemeasurable aemeasurable_const
    have hH : AEStronglyMeasurable (fun y => if u y < k then -g y else 0)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) :=
      (hg.neg.indicator₀ hset).congr (by
        filter_upwards with y
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.neg_apply])
    exact hH.norm.aemeasurable.pow_const p.val
  have hv0 : ∀ y, 0 ≤ v y := fun y => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨Wiener.LocalEnergy.Weak.clipped_energy_spacetime_exhaustion hd hdR hda hdt hδa hδt
    zeta v hζ.aemeasurable hv hζ0 hv0 hq, ?_⟩
  intro i j hij
  apply Wiener.LocalEnergy.Weak.clipped_energy_lintegral_mono _ zeta v hv0 hq (hδa hij)
  apply Measure.prod_mono
  · exact Measure.restrict_mono_set volume (fun x hx l =>
      (hx l).trans_le (sub_le_sub_left (hda hij) R))
  · exact Measure.restrict_mono_set volume (fun t ht =>
      ⟨lt_of_le_of_lt (add_le_add_right (hda hij) a) ht.1,
        lt_of_lt_of_le ht.2 (sub_le_sub_left (hda hij) b)⟩)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_truncated_energy_constant_extended_open_source (p : PParabolic.Exponent) (q : ℝ)
    (_hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u g →
      ∀ (R a b k : ℝ), 0 < R → a < b →
      (let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
       D ×ˢ Ioo a b ⊆ U →
       ∀ (zeta : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L zeta →
       (∀ y, 0 ≤ zeta y ∧ zeta y ≤ 1) →
       (∀ t ∈ Icc a b, tsupport (fun x => zeta (x,t)) ⊆ closure D) →
       (∀ x, zeta (x,a) = 0) →
       let rhs : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal
         ((max (k-u y) 0)^p.val*zeta y^(q-p.val)*
           ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val +
          (max (k-u y) 0)^2*zeta y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta y|)
             ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
       (essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
          (zeta (x,t)^q*(max (k-u (x,t)) 0)^2))
         (volume.restrict (Ioo a b))) +
         (∫⁻ y, ENNReal.ofReal
           (zeta y^q*‖if u y < k then -g y else 0‖^p.val)
             ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ ENNReal.ofReal C*rhs) := by
  obtain ⟨C, hC, hsource⟩ := Wiener.LocalEnergy.Weak.exists_lower_truncated_energy_buffered_constant p q _hq
  refine ⟨C, hC, ?_⟩
  intro n U hU u g hu R a b k hR hab
  dsimp only
  intro hQ zeta L hζ hζ01 hs hb
  have hqp : p.val ≤ q := (le_max_left _ _).trans _hq
  have hq0 : 0 < q := p.pos.trans_le hqp
  by_cases hL : L = 0
  · have hz : zeta = 0 := Wiener.LocalEnergy.Weak.lipschitzWith_zero_cutoff (hL ▸ hζ) a hb
    subst zeta
    have hzenergy := Wiener.LocalEnergy.Weak.lower_truncated_energy_zero_cutoff p hq0 u g
      {x : PParabolic.Space n | ∀ i, |x i| < R} a b k
    change (essSup (fun t => ∫⁻ x in {x : PParabolic.Space n | ∀ i, |x i| < R},
      ENNReal.ofReal ((0:ℝ)^q*(max (k-u (x,t)) 0)^2)) (volume.restrict (Ioo a b))) +
      (∫⁻ y, ENNReal.ofReal ((0:ℝ)^q*‖if u y < k then -g y else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure {x : PParabolic.Space n | ∀ i, |x i| < R} a b) ≤ _
    rw [hzenergy]
    exact bot_le
  · obtain ⟨d, hda, hdbounds, hdt⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_source_exhaustion_buffers hR hab
    let δ : ℕ → ℝ := fun j => 2*(L:ℝ)*d j
    have hd : ∀ j, 0 ≤ d j := fun j => (hdbounds j).1.le
    have hdR : ∀ j, d j < R := fun j => (hdbounds j).2.1
    have hδa : Antitone δ := fun i j hij =>
      mul_le_mul_of_nonneg_left (hda.antitone hij) (mul_nonneg (by norm_num) L.coe_nonneg)
    have hδt : Tendsto δ atTop (𝓝 0) := by
      simpa only [mul_zero] using hdt.const_mul (2*(L:ℝ))
    have hmeas := (PParabolic.IsWeakSupersolutionWith.Internal.source_cylinder_measurable (hu := hu) hQ)
    obtain ⟨hA, hAmono⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.source_terminal_energy_exhaustion hd hdR hda.antitone hdt hδa hδt
      zeta u hζ.continuous (fun y => (hζ01 y).1) hmeas.1 hq0.le (k := k)
    obtain ⟨hB, hBmono⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.source_spacetime_energy_exhaustion (p := p) hd hdR hda.antitone hdt hδa hδt
      zeta u g hζ.continuous (fun y => (hζ01 y).1) hmeas.1 hmeas.2 hq0.le (k := k)
    rw [hA, hB]
    apply Wiener.LocalEnergy.Weak.iSup_add_iSup_le_of_monotone hAmono hBmono
    intro j
    apply hsource n U hU u g hu R a b k hR hab hQ zeta L hζ hζ01 hs hb
      (d j) (δ j) (hdbounds j).1 (hdbounds j).2.1 (hdbounds j).2.2
    dsimp only [δ]
    have hp : 0 ≤ (L:ℝ)*d j := mul_nonneg L.coe_nonneg (hd j)
    linarith only [hp]

end Wiener.LocalEnergy.Weak
