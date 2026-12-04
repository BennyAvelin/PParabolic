/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
namespace Wiener
end Wiener
namespace Wiener.Analysis
end Wiener.Analysis
namespace Wiener.Analysis.Brouwer
end Wiener.Analysis.Brouwer


public section

open scoped ContDiff

open Set Metric MeasureTheory

namespace Wiener.Analysis.Brouwer

private theorem exists_small_homotopy_injOn (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (hBU : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U)
    (hr : ContDiffOn ℝ 1 r U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      Set.InjOn (fun x => (1 - t) • x + t • r x) (closedBall 0 1) := by
  have hg : ContDiffOn ℝ 1 (fun x => r x - x) (closedBall 0 1) :=
    (hr.sub contDiffOn_id).mono hBU
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  obtain ⟨δ, hδ, hδK⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 by norm_num) (K : ℝ)
  refine ⟨δ, hδ, ?_⟩
  intro t ht x hx y hy hxy
  have hsmall : |t| * (K : ℝ) < 1 := by
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_left ht.le K.coe_nonneg).trans_lt hδK
  have heq : x - y = t • ((r y - y) - (r x - x)) := by
    have heq' : x + t • (r x - x) = y + t • (r y - y) := by
      convert hxy using 1 <;> simp only [smul_sub, sub_smul, one_smul] <;> abel
    rw [smul_sub]
    exact (sub_eq_sub_iff_add_eq_add).2 (by simpa only [add_comm] using heq')
  have hbound := hK.dist_le_mul y hy x hx
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y x] at hbound
  have hnorm : ‖x - y‖ ≤ |t| * (K : ℝ) * ‖x - y‖ := by
    calc
      ‖x - y‖ = |t| * ‖(r y - y) - (r x - x)‖ := by rw [heq, norm_smul, Real.norm_eq_abs]
      _ ≤ |t| * ((K : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left hbound (abs_nonneg t)
      _ = _ := (mul_assoc _ _ _).symm
  have hz : ‖x - y‖ = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne (norm_nonneg (x - y)) (Ne.symm hn)
    have := mul_lt_mul_of_pos_right hsmall hpos
    linarith only [hnorm, this]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

private theorem exists_small_homotopy_det_pos (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (hBU : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U)
    (hr : ContDiffOn ℝ 1 r U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        0 < (fderiv ℝ (fun y => (1 - t) • y + t • r y) x).det := by
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p =>
    ((1 - p.1) • ContinuousLinearMap.id ℝ _ + p.1 • fderiv ℝ r p.2).det
  have hF : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ContinuousAt F (0, x) := by
    intro x hx
    have hc := (hr.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
      (hU.mem_nhds (hBU hx))
    exact ContinuousLinearMap.continuous_det.continuousAt.comp
      ((continuousAt_const.sub continuousAt_fst).smul continuousAt_const |>.add
        (continuousAt_fst.smul (hc.comp continuousAt_snd)))
  have hpos : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < F (0, x) := by
    intro x _
    norm_num [F, ContinuousLinearMap.det]
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < F (t, x) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).eventually_forall_of_forall_eventually
      (fun x hx => (hF x hx).eventually (isOpen_Ioi.mem_nhds (hpos x hx)))
  obtain ⟨δ, hδ, hδF⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ, hδ, ?_⟩
  intro t ht x hx
  have hd := (hr.differentiableOn one_ne_zero x (hBU (ball_subset_closedBall hx))).differentiableAt
    (hU.mem_nhds (hBU (ball_subset_closedBall hx)))
  have hD : fderiv ℝ (fun y => (1 - t) • y + t • r y) x =
      (1 - t) • ContinuousLinearMap.id ℝ _ + t • fderiv ℝ r x :=
    (((hasFDerivAt_id x).const_smul (1 - t)).add (hd.hasFDerivAt.const_smul t)).fderiv
  rw [hD]
  exact hδF (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)
    x (ball_subset_closedBall hx)

private theorem image_unit_ball_eq_of_injOn_det_pos (n : ℕ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (hBU : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U)
    (hF : ContDiffOn ℝ 1 F U)
    (hi : InjOn F (closedBall 0 1))
    (hfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, F x = x)
    (h0 : ‖F 0‖ < 1)
    (hdet : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < (fderiv ℝ F x).det) :
    F '' ball 0 1 = ball 0 1 := by
  have hcont := hF.continuousOn.mono hBU
  have hx0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 := by
    simp only [mem_ball, dist_self, zero_lt_one]
  have havoid : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖F x‖ ≠ 1 := by
    intro x hx heq
    have hs : F x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simpa only [mem_sphere, dist_zero_right] using heq
    have he : x = F x := hi (ball_subset_closedBall hx) (sphere_subset_closedBall hs)
      (hfix (F x) hs).symm
    have hnorm : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    rw [he, heq] at hnorm
    exact (lt_irrefl 1 hnorm)
  have hmaps : MapsTo F (ball (0 : EuclideanSpace ℝ (Fin n)) 1) (ball 0 1) := by
    intro x hx
    have hh := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected.gt_of_ne
      (hcont.mono ball_subset_closedBall).norm havoid ⟨0, hx0, h0⟩ hx
    simpa only [mem_ball, dist_zero_right] using hh
  have hopen : IsOpen (F '' ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    have hc := (hF x (hBU (ball_subset_closedBall hx))).contDiffAt
      (hU.mem_nhds (hBU (ball_subset_closedBall hx)))
    have hd := hc.differentiableAt one_ne_zero
    have hu : IsUnit (fderiv ℝ F x).toLinearMap.det :=
      isUnit_iff_ne_zero.mpr (ne_of_gt (hdet x hx))
    let L := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
    have hL : (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        fderiv ℝ F x := by
      apply ContinuousLinearMap.ext
      intro v
      exact LinearMap.equivOfIsUnitDet_apply hu v
    have hdL : HasFDerivAt F (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := by
      rw [hL]
      exact hd.hasFDerivAt
    let e := hc.toOpenPartialHomeomorph F hdL one_ne_zero
    have hex : x ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hdL one_ne_zero
    have hy : F x ∈ e '' (e.source ∩ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ⟨x, ⟨hex, hx⟩, rfl⟩
    apply Filter.mem_of_superset ((e.isOpen_image_source_inter isOpen_ball).mem_nhds hy)
    rintro z ⟨w, hw, rfl⟩
    exact ⟨w, hw.2, rfl⟩
  have hclosed : IsClosed (F '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image_of_continuousOn hcont).isClosed
  have hcl : closure (F '' ball (0 : EuclideanSpace ℝ (Fin n)) 1) ⊆ F '' closedBall 0 1 :=
    closure_minimal (image_mono ball_subset_closedBall) hclosed
  have hsurj : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ F '' ball 0 1 := by
    apply (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected.subset_of_closure_inter_subset
      hopen ⟨F 0, hmaps hx0, ⟨0, hx0, rfl⟩⟩
    rintro y ⟨hy, hyball⟩
    obtain ⟨x, hx, hxy⟩ := hcl hy
    have hxball : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      have hle : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
      have hne : ‖x‖ ≠ 1 := by
        intro heq
        have hs : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          simpa only [mem_sphere, dist_zero_right] using heq
        have he : x = y := (hfix x hs).symm.trans hxy
        have hlt : ‖y‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hyball
        rw [← he, heq] at hlt
        exact lt_irrefl 1 hlt
      simpa only [mem_ball, dist_zero_right] using lt_of_le_of_ne hle hne
    exact ⟨x, hxball, hxy⟩
  exact Subset.antisymm hmaps.image_subset hsurj

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.exists_small_homotopy (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (hBU : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U)
    (hr : ContDiffOn ℝ 1 r U)
    (hfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      Set.InjOn (fun x => (1 - t) • x + t • r x) (closedBall 0 1) ∧
      (fun x => (1 - t) • x + t • r x) '' ball 0 1 = ball 0 1 ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        0 < (fderiv ℝ (fun y => (1 - t) • y + t • r y) x).det) := by
  obtain ⟨δi, hδi, hi⟩ := Wiener.Analysis.Brouwer.exists_small_homotopy_injOn n r U hBU hr
  obtain ⟨δd, hδd, hd⟩ := Wiener.Analysis.Brouwer.exists_small_homotopy_det_pos n r U hU hBU hr
  obtain ⟨δ0, hδ0, hzero⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 by norm_num) ‖r 0‖
  refine ⟨min δi (min δd δ0), lt_min hδi (lt_min hδd hδ0), ?_⟩
  intro t ht
  have hti := lt_of_lt_of_le ht (min_le_left _ _)
  have htd := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
  have ht0 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hi t hti, ?_, hd t htd⟩
  apply Wiener.Analysis.Brouwer.image_unit_ball_eq_of_injOn_det_pos n _ U hU hBU
    ((contDiffOn_id.const_smul (1 - t)).add (hr.const_smul t)) (hi t hti) ?_ ?_ (hd t htd)
  · intro x hx
    rw [hfix x hx, id_eq, ← add_smul, sub_add_cancel, one_smul]
  · change ‖(1 - t) • (0 : EuclideanSpace ℝ (Fin n)) + t • r 0‖ < 1
    simp only [smul_zero, zero_add, norm_smul, Real.norm_eq_abs]
    simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_left ht0.le (norm_nonneg (r 0))).trans_lt hzero

end Wiener.Analysis.Brouwer
