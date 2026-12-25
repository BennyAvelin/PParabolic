/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.InwardBuffer
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Partition
public import PParabolic.Analysis.SpatialLpMollification
import Mathlib.Topology.MetricSpace.Bounded
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

/-! Finite local inward mollification geometry from the original Lipschitz domain. -/
public section
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace Wiener.BoundaryTrace

private theorem exists_local_mollification_geometry {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {a : PParabolic.Space n} (ha : a ∈ closure D) :
    ∃ U : Set (PParabolic.Space n), IsOpen U ∧ Bornology.IsBounded U ∧ a ∈ U ∧
      ∃ s : ℕ → PParabolic.Space n, Tendsto s atTop (𝓝 0) ∧
        ∃ r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius,
          Tendsto (fun k => (r k).val) atTop (𝓝 0) ∧
          ∀ k, ∀ x ∈ D, ∀ y ∈ U, ‖x + s k - y‖ ≤ (r k).val → y ∈ D := by
  by_cases haD : a ∈ D
  · refine ⟨D, hD, hb, haD, fun _ => 0, tendsto_const_nhds,
      PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius, PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius, ?_⟩
    intro k x hx y hy _
    exact hy
  have haf : a ∈ frontier D := by
    rw [frontier, hD.interior_eq]
    exact ⟨ha, haD⟩
  obtain ⟨R, hR, e, he, C, hC, hbuffer⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_local_inward_buffer hl haf
  let U : Set (PParabolic.Space n) := {y | ‖PParabolic.HilbertVec.ofVec (y-a)‖ < R}
  have hU : IsOpen U := isOpen_lt
    (((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm)
    continuous_const
  have hUb : Bornology.IsBounded U := by
    apply ((PParabolic.HilbertVec.continuousLinearEquivVec n).lipschitzWith.isBounded_image
      (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball (PParabolic.HilbertVec.ofVec a) R))).subset
    intro y hy
    refine ⟨PParabolic.HilbertVec.ofVec y, ?_, PParabolic.HilbertVec.toVec_ofVec y⟩
    change ‖PParabolic.HilbertVec.ofVec y - PParabolic.HilbertVec.ofVec a‖ < R
    exact hy
  have haU : a ∈ U := by
    change ‖PParabolic.HilbertVec.ofVec (a-a)‖ < R
    simp only [sub_self]
    change ‖(0 : PParabolic.HilbertVec n)‖ < R
    simpa only [norm_zero] using hR
  let t : ℕ → ℝ := fun k => R / 2 * (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val
  have ht (k : ℕ) : 0 < t k := mul_pos (by positivity) (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).property
  have htle (k : ℕ) : t k < R := by
    have hseq : (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val ≤ 1 := by
      dsimp only [PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius]
      apply (div_le_one (by positivity)).2
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [hk]
    have hh := mul_le_mul_of_nonneg_left hseq (show 0 ≤ R / 2 by positivity)
    dsimp only [t]
    linarith only [hh, hR]
  have htlim : Tendsto t atTop (𝓝 0) := by
    simpa only [mul_zero] using PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.const_mul (R/2)
  let L : ℝ := ‖PParabolic.HilbertVec.ofVecL n‖
  have hL : 0 ≤ L := norm_nonneg _
  let r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius := fun k =>
    ⟨t k / (2*C*(L+1)), div_pos (ht k) (by positivity)⟩
  have hrlim : Tendsto (fun k => (r k).val) atTop (𝓝 0) := by
    simpa only [zero_div] using htlim.div_const (2*C*(L+1))
  refine ⟨U, hU, hUb, haU, fun k => t k • e.toVec, ?_, r, hrlim, ?_⟩
  · simpa only [zero_smul] using htlim.smul_const e.toVec
  · intro k x hx y hy hdist
    apply hbuffer (t k) (ht k) (htle k) x hx y hy
    have heq : PParabolic.HilbertVec.ofVec (y-x) - t k • e =
        PParabolic.HilbertVec.ofVecL n (y - (x + t k • e.toVec)) := by
      apply PiLp.ext
      intro i
      change (y i-x i)-t k*e i = y i-(x i+t k*e i)
      ring
    rw [heq]
    calc
      ‖PParabolic.HilbertVec.ofVecL n (y-(x+t k • e.toVec))‖ ≤ L*‖y-(x+t k • e.toVec)‖ :=
        (PParabolic.HilbertVec.ofVecL n).le_opNorm _
      _ ≤ L*(r k).val := mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using hdist) hL
      _ < (L+1)*(r k).val := mul_lt_mul_of_pos_right (lt_add_one L) (r k).property
      _ = t k / (2*C) := by dsimp only [r]; field_simp
      _ < t k / C := div_lt_div_of_pos_left (ht k) hC (by linarith only [hC])

/-- The cover and all inward shifts/radii are produced from original geometry. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_finite_mollification_partition {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D) :
    ∃ J : Finset (closure D), ∃ χ : J → PParabolic.Space n → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j)) ∧ (∀ j, HasCompactSupport (χ j)) ∧
      (∀ x ∈ D, ∑ j, χ j x = 1) ∧
      ∃ s : J → ℕ → PParabolic.Space n, (∀ j, Tendsto (s j) atTop (𝓝 0)) ∧
        ∃ r : J → ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius,
          (∀ j, Tendsto (fun k => (r j k).val) atTop (𝓝 0)) ∧
          ∀ j k, ∀ x ∈ D, ∀ y ∈ tsupport (χ j),
            ‖x+s j k-y‖ ≤ (r j k).val → y ∈ D := by
  classical
  choose U ho hbd ha s hs r hr hguard using
    (fun a : closure D => Wiener.BoundaryTrace.exists_local_mollification_geometry hD hb hl a.property)
  have hcover : closure D ⊆ ⋃ a, U a := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, ha ⟨x,hx⟩⟩
  obtain ⟨J, hJ⟩ := hb.isCompact_closure.elim_finite_subcover U ho hcover
  have hcoverJ : closure D ⊆ ⋃ j : J, U j.val := by
    intro x hx
    obtain ⟨a, haJ, hax⟩ := mem_iUnion₂.mp (hJ hx)
    exact mem_iUnion.mpr ⟨⟨a,haJ⟩, hax⟩
  obtain ⟨χ, hχ, hc, hsupport, _, hsum⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_finite_smooth_partition
    hb.isCompact_closure (fun j : J => U j.val) (fun j => ho j.val) (fun j => hbd j.val) hcoverJ
  refine ⟨J, χ, hχ, hc, (fun x hx => hsum x (subset_closure hx)),
    (fun j => s j.val), (fun j => hs j.val), (fun j => r j.val), (fun j => hr j.val), ?_⟩
  intro j k x hx y hy hdist
  exact hguard j.val k x hx y (hsupport j hy) hdist

end Wiener.BoundaryTrace
end
