/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Analysis.SmoothApproximation.BoundedSpatial
public import PParabolic.FunctionSpaces.Sobolev.Energy.SourceSpaces
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
import PParabolic.Analysis.SmoothApproximation.MixedSupport
import PParabolic.Equation.Weak.DifferenceTruncation
import PParabolic.Equation.Weak.Density.Nonnegative
import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
import PParabolic.Equation.Weak.AveragedResidual.Pairing
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- A bounded nonnegative zero-trace function has one nonnegative smooth
sequence converging simultaneously in the source Sobolev and L² norms. -/
private theorem source_bounded_nonnegative_spatial_density {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |u x| ≤ M)
    (hpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u x) :
    ∃ v : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (v k) ∧ HasCompactSupport (v k) ∧
        tsupport (v k) ⊆ D ∧ (∀ x, |v k x| ≤ M) ∧ ∀ x, 0 ≤ v k x) ∧
      Tendsto (fun k => eLpNorm (fun x => v k x-u x) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (v k) x -
        PParabolic.HilbertVec.ofVec (u.grad x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => v k x-u x) 2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨a,ha,hap,hag,han⟩ := PParabolic.FunctionSpaces.Internal.exists_bounded_zeroTrace_smooth_approximation p hD u M hM hbound
  have ham (k : ℕ) : MemLp (a k) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (((ha k).1.continuous.memLp_of_hasCompactSupport (ha k).2.1).restrict D)
  obtain ⟨σ,hσ,hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    p.q_ne_zero hap).exists_seq_tendsto_ae
  have hconst : MemLp (fun _ : PParabolic.Space n => M) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const M
  have hu2 : MemLp u 2 (PParabolic.FunctionSpaces.spatialMeasure D) := hconst.mono' u.memLp.aestronglyMeasurable (by
    filter_upwards [hbound] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using hx)
  have hl2 : Tendsto (fun k => eLpNorm (fun x => a (σ k) x-u x) 2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (by norm_num) (by norm_num) (fun k => (ham (σ k)).aestronglyMeasurable) hu2 hconst ?_ hae
    intro k
    exact Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using (ha (σ k)).2.2.2 x)
  refine ⟨fun k => a (σ k), ?_, hap.comp hσ.tendsto_atTop, hag.comp hσ.tendsto_atTop, hl2⟩
  intro k
  exact ⟨(ha (σ k)).1,(ha (σ k)).2.1,(ha (σ k)).2.2.1,
    (ha (σ k)).2.2.2,han hpos (σ k)⟩

/-- The positive tails of a mixed zero-trace function converge to zero in
both scalar norms and in every spatial gradient coordinate. -/
private theorem source_nonnegative_truncation_tails {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hu2 : MemLp u 2 (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ∃ w : ℕ → PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∀ k, (w k).toFun = fun x => max (u x-(k:ℝ)) 0) ∧
      (∀ k, (w k).grad = fun x i => if (k:ℝ) < u x then u.grad x i else 0) ∧
      Tendsto (fun k => eLpNorm (w k).toFun p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (w k).toFun 2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun k => eLpNorm (fun x => (w k).grad x i)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  have hex (k : ℕ) := PParabolic.FunctionSpaces.Internal.exists_w10p_positivePart p u (c := (k:ℝ)) (Nat.cast_nonneg k)
  choose w hw hwg using hex
  have hvbound (k : ℕ) : ∀ x, ‖(w k).toFun x‖ ≤ ‖u x‖ := by
    intro x
    rw [hw k]
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by have := Nat.cast_nonneg (α := ℝ) k; linarith [le_abs_self (u x)]) (abs_nonneg _)
  have htend (x : PParabolic.Space n) : Tendsto (fun k => (w k).toFun x) atTop (𝓝 0) := by
    obtain ⟨K,hK⟩ := exists_nat_gt (u x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with k hk
    have hk' : u x < (k:ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hk)
    rw [hw k]
    change (0 : ℝ) = max (u x-(k:ℝ)) 0
    exact (max_eq_right (sub_nonpos.mpr hk'.le)).symm
  have h2 (k : ℕ) : MemLp (w k).toFun 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    hu2.norm.mono' (w k).memLp.aestronglyMeasurable (Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using hvbound k x))
  have hp := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    (fun k => (w k).memLp.aestronglyMeasurable) (MemLp.zero) u.memLp
    (fun k => Eventually.of_forall (hvbound k)) (Eventually.of_forall htend)
  have ht2 := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (fun k => (h2 k).aestronglyMeasurable) (MemLp.zero) hu2
    (fun k => Eventually.of_forall (hvbound k)) (Eventually.of_forall htend)
  refine ⟨w,hw,hwg,?_,?_,?_⟩
  · simpa only [Pi.zero_apply, sub_zero, PParabolic.Exponent.q, PParabolic.FunctionSpaces.spatialMeasure] using hp
  · simpa only [Pi.zero_apply, sub_zero] using ht2
  · intro i
    have hbound (k : ℕ) : ∀ x, ‖(w k).grad x i‖ ≤ ‖u.grad x i‖ := by
      intro x
      rw [hwg k]
      dsimp only
      split_ifs <;> simp
    have hpoint (x : PParabolic.Space n) : Tendsto (fun k => (w k).grad x i) atTop (𝓝 0) := by
      obtain ⟨K,hK⟩ := exists_nat_gt (u x)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop K] with k hk
      have hk' : u x < (k:ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hk)
      rw [hwg k]
      dsimp only
      rw [if_neg (not_lt_of_ge hk'.le)]
    have hh := PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun k => ((w k).gradMemLp i).aestronglyMeasurable) (MemLp.zero) (u.gradMemLp i)
      (fun k => Eventually.of_forall (hbound k)) (Eventually.of_forall hpoint)
    simpa only [Pi.zero_apply, sub_zero, PParabolic.Exponent.q, PParabolic.FunctionSpaces.spatialMeasure] using hh

/-- Truncations of a nonnegative mixed zero-trace function are bounded,
nonnegative and converge in both value norms and each gradient coordinate. -/
private theorem source_bounded_nonnegative_truncations {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hu2 : MemLp u 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u x) :
    ∃ v : ℕ → PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∀ k, (v k).toFun = fun x => u x-max (u x-(k:ℝ)) 0) ∧
      (∀ k, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (v k) x ∧ |(v k) x| ≤ (k:ℝ)) ∧
      Tendsto (fun k => eLpNorm (fun x => (v k) x-u x) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => (v k) x-u x) 2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun k => eLpNorm (fun x => (v k).grad x i-u.grad x i)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  obtain ⟨w,hw,hwg,hwp,hw2,hwgrad⟩ := source_nonnegative_truncation_tails p u hu2
  have hex (k : ℕ) := PParabolic.FunctionSpaces.Internal.exists_w10p_sub hD p u (w k)
  choose v hv hvg using hex
  have hvalue (k : ℕ) : (v k).toFun = fun x => u x-max (u x-(k:ℝ)) 0 := by
    rw [hv k,hw k]
    rfl
  have hvp (k : ℕ) (q : ℝ≥0∞) :
      eLpNorm (fun x => (v k) x-u x) q (PParabolic.FunctionSpaces.spatialMeasure D) =
        eLpNorm (w k).toFun q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have he : (fun x => (v k) x-u x) = fun x => -(w k) x := by
      funext x
      rw [hv k]
      change u x-(w k) x-u x = -(w k) x
      ring
    rw [he]
    change eLpNorm (-(w k).toFun) q (PParabolic.FunctionSpaces.spatialMeasure D) = _
    exact eLpNorm_neg _ _ _
  refine ⟨v,hvalue,?_,?_,?_,?_⟩
  · intro k
    filter_upwards [hpos] with x hx
    rw [hvalue k]
    dsimp only
    have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    by_cases h : u x ≤ (k:ℝ)
    · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, abs_of_nonneg hx]
      exact ⟨hx,h⟩
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
      have he : u x-(u x-(k:ℝ)) = (k:ℝ) := by ring
      rw [he, abs_of_nonneg hk]
      exact ⟨hk,le_rfl⟩
  · simpa only [hvp] using hwp
  · simpa only [hvp] using hw2
  · intro i
    have he (k : ℕ) : (fun x => (v k).grad x i-u.grad x i) =
        fun x => -(w k).grad x i := by
      funext x
      rw [hvg k]
      dsimp only
      ring
    have hnorm (k : ℕ) : eLpNorm (fun x => -(w k).grad x i) p.q (PParabolic.FunctionSpaces.spatialMeasure D) =
        eLpNorm (fun x => (w k).grad x i) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
      change eLpNorm (-(fun x => (w k).grad x i)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) = _
      exact eLpNorm_neg _ _ _
    simpa only [he,hnorm] using hwgrad i
/-- Nonnegative zero-trace mixed data admit nonnegative compactly supported
smooth approximants simultaneously in W1p and L². -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_nonnegative_spatial_density {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (hu2 : MemLp u 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u x) :
    ∃ a : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ HasCompactSupport (a k) ∧
        tsupport (a k) ⊆ D ∧ ∀ x, 0 ≤ a k x) ∧
      Tendsto (fun k => eLpNorm (fun x => a k x-u x) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (a k) x -
        PParabolic.HilbertVec.ofVec (u.grad x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => a k x-u x) 2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  obtain ⟨v,_hv,hbound,hvp,hv2,hvgrad⟩ := Wiener.Resolutivity.Dirichlet.source_bounded_nonnegative_truncations p hD u hu2 hpos
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hvm (k : ℕ) : MemLp (v k) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hc : MemLp (fun _ : PParabolic.Space n => (k:ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const _
    apply hc.mono' (v k).memLp.aestronglyMeasurable
    filter_upwards [hbound k] with x hx
    simpa only [Real.norm_eq_abs] using hx.2
  have hgu : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    MemLp.of_eval_piLp u.gradMemLp
  have hgv (k : ℕ) : MemLp (fun x => PParabolic.HilbertVec.ofVec ((v k).grad x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    MemLp.of_eval_piLp (v k).gradMemLp
  have hvg : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.HilbertVec.ofVec ((v k).grad x)-PParabolic.HilbertVec.ofVec (u.grad x))
      p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p (fun k => ((hgv k).sub hgu).aestronglyMeasurable)
    intro i
    change Tendsto (fun k => eLpNorm (fun x => (v k).grad x i-u.grad x i)
      p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0)
    exact hvgrad i
  have hex (k : ℕ) := Wiener.Resolutivity.Dirichlet.source_bounded_nonnegative_spatial_density p hD hDb
    (v k) (k:ℝ) (Nat.cast_nonneg k) ((hbound k).mono fun _ hx => hx.2)
    ((hbound k).mono fun _ hx => hx.1)
  choose A hA hAp hAg hA2 using hex
  let ε : ℕ → ℝ≥0∞ := fun k => (↑(k+1) : ℝ≥0∞)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hselect (k : ℕ) : ∃ j,
      eLpNorm (fun x => A k j x-(v k) x) p.q (PParabolic.FunctionSpaces.spatialMeasure D) < ε k ∧
      eLpNorm (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (A k j) x-
        PParabolic.HilbertVec.ofVec ((v k).grad x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) < ε k ∧
      eLpNorm (fun x => A k j x-(v k) x) 2 (PParabolic.FunctionSpaces.spatialMeasure D) < ε k := by
    have he : 0 < ε k := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k+1))
    exact (((hAp k).eventually_lt_const he).and
      (((hAg k).eventually_lt_const he).and ((hA2 k).eventually_lt_const he))).exists
  choose J hJp hJg hJ2 using hselect
  let z : ℕ → PParabolic.Space n → ℝ := fun k => A k (J k)
  have hzm (k : ℕ) (q : ℝ≥0∞) : MemLp (z k) q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (((hA k (J k)).1.continuous.memLp_of_hasCompactSupport (hA k (J k)).2.1).restrict D)
  have hzg (k : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (z k)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hA k (J k)).1 (hA k (J k)).2.1
  refine ⟨z,?_,?_,?_,?_⟩
  · intro k
    exact ⟨(hA k (J k)).1,(hA k (J k)).2.1,(hA k (J k)).2.2.1,
      (hA k (J k)).2.2.2.2⟩
  · exact PParabolic.Analysis.Internal.tendsto_eLpNorm_sub_of_diagonal_error (show 1 ≤ p.q from Fact.out) hε
      (fun k => ((hzm k p.q).sub (v k).memLp).aestronglyMeasurable)
      (fun k => ((v k).memLp.sub u.memLp).aestronglyMeasurable)
      (fun k => (hJp k).le) hvp
  · exact PParabolic.Analysis.Internal.tendsto_eLpNorm_sub_of_diagonal_error (show 1 ≤ p.q from Fact.out) hε
      (fun k => ((hzg k).sub (hgv k)).aestronglyMeasurable)
      (fun k => ((hgv k).sub hgu).aestronglyMeasurable)
      (fun k => (hJg k).le) hvg
  · exact PParabolic.Analysis.Internal.tendsto_eLpNorm_sub_of_diagonal_error (by norm_num : (1 : ℝ≥0∞) ≤ 2) hε
      (fun k => ((hzm k 2).sub (hvm k)).aestronglyMeasurable)
      (fun k => ((hvm k).sub hu2).aestronglyMeasurable)
      (fun k => (hJ2 k).le) hv2


end Wiener.Resolutivity.Dirichlet
end
