/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Wiener
end Wiener


/-! Bounded Carathéodory superposition.
Completed-measurable scalar sections and continuity on one common AE set suffice
for graph composition and bounded superposition convergence. Scalar fields need
no pointwise bound. The original real bound may be negative on a zero measure.
The time-cell averaged assertion is not addressed here. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f : X → ℝ → ℝ}

/-- Graph composition from finite-valued approximations of the actual scalar
field. No assertion about a product-null set is pulled back to its graph. -/
theorem _root_.PParabolic.Analysis.Internal.aestronglyMeasurable_superposition
    (hm : ∀ r, AEStronglyMeasurable (fun x => f x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (f x))
    {z : X → ℝ} (hz : AEStronglyMeasurable z μ) :
    AEStronglyMeasurable (fun x => f x (z x)) μ := by
  classical
  let hs := hz.stronglyMeasurable_mk
  let ρ : ℕ → SimpleFunc X ℝ := hs.approx
  have happrox (k : ℕ) : AEStronglyMeasurable (fun x => f x (ρ k x)) μ := by
    have hsum := Finset.aestronglyMeasurable_sum (ρ k).range
      (fun r _ => (hm r).indicator ((ρ k).measurableSet_fiber r))
    convert hsum using 1
    funext x
    simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq]
    simp only [SimpleFunc.mem_range_self, ite_true]
  apply aestronglyMeasurable_of_tendsto_ae atTop happrox
  filter_upwards [hc, hz.ae_eq_mk] with x hx hzx
  rw [hzx]
  exact hx.continuousAt.tendsto.comp (hs.tendsto_approx x)

/-- On a finite measure, the original all-scalar bound gives every Lq membership
of the actual superposition, even at infinity. No sign assumption on M is used. -/
theorem _root_.PParabolic.Analysis.Internal.memLp_superposition [IsFiniteMeasure μ]
    (hm : ∀ r, AEStronglyMeasurable (fun x => f x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (f x)) {M : ℝ}
    (hb : ∀ᵐ x ∂μ, ∀ r, |f x r| ≤ M)
    {z : X → ℝ} (hz : AEStronglyMeasurable z μ) (q : ℝ≥0∞) :
    MemLp (fun x => f x (z x)) q μ := by
  apply MemLp.of_bound (PParabolic.Analysis.Internal.aestronglyMeasurable_superposition hm hc hz) M
  exact hb.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx (z x)

/-- AE scalar continuity carries convergence in measure through a Caratheodory
superposition. No bound or uniform modulus of continuity is needed. -/
theorem _root_.PParabolic.Analysis.Internal.tendstoInMeasure_superposition [IsFiniteMeasure μ]
    (hm : ∀ r, AEStronglyMeasurable (fun x => f x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (f x))
    {zj : ℕ → X → ℝ} {z : X → ℝ}
    (hzj : ∀ j, AEStronglyMeasurable (zj j) μ)
    (hz : TendstoInMeasure μ zj atTop z) :
    TendstoInMeasure μ (fun j x => f x (zj j x)) atTop (fun x => f x (z x)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun j => PParabolic.Analysis.Internal.aestronglyMeasurable_superposition hm hc (hzj j))).mpr
  intro ns hns
  obtain ⟨ms, hms, hlim⟩ := (hz.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hc, hlim] with x hx hzx
  exact hx.continuousAt.tendsto.comp hzx

/-- Actual bounded Caratheodory superpositions converge in every finite Lq,
including q = 1 and q below two. Dominated convergence is applied to norm
moments along an AE-convergent further subsequence of every subsequence. -/
theorem _root_.PParabolic.Analysis.Internal.tendsto_eLpNorm_superposition [IsFiniteMeasure μ]
    (hm : ∀ r, AEStronglyMeasurable (fun x => f x r) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (f x)) {M : ℝ}
    (hb : ∀ᵐ x ∂μ, ∀ r, |f x r| ≤ M)
    {zj : ℕ → X → ℝ} {z : X → ℝ}
    (hzj : ∀ j, AEStronglyMeasurable (zj j) μ)
    (hzm : AEStronglyMeasurable z μ)
    (hz : TendstoInMeasure μ zj atTop z) {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun j => eLpNorm (fun x => f x (zj j x) - f x (z x))
      (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hqpos).ne'
  have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  let d : ℕ → X → ℝ := fun j x => f x (zj j x) - f x (z x)
  have hd (j : ℕ) : MemLp (d j) (ENNReal.ofReal q) μ :=
    (PParabolic.Analysis.Internal.memLp_superposition hm hc hb (hzj j) _).sub (PParabolic.Analysis.Internal.memLp_superposition hm hc hb hzm _)
  have hbound (j : ℕ) : ∀ᵐ x ∂μ, ‖d j x‖ ≤ 2 * |M| := by
    filter_upwards [hb] with x hx
    calc
      ‖d j x‖ ≤ ‖f x (zj j x)‖ + ‖f x (z x)‖ := norm_sub_le _ _
      _ ≤ |M| + |M| := add_le_add
        ((hx _).trans (le_abs_self M)) ((hx _).trans (le_abs_self M))
      _ = 2 * |M| := (two_mul _).symm
  have heq (j : ℕ) : eLpNorm (d j) (ENNReal.ofReal q) μ =
      ENNReal.ofReal ((∫ x, ‖d j x‖ ^ q ∂μ) ^ q⁻¹) := by
    simpa only [ENNReal.toReal_ofReal hqpos.le] using
      (hd j).eLpNorm_eq_integral_rpow_norm hq0 hqtop
  change Tendsto (fun j => eLpNorm (d j) (ENNReal.ofReal q) μ) atTop (𝓝 0)
  simp_rw [heq]
  have hmoment : Tendsto (fun j => ∫ x, ‖d j x‖ ^ q ∂μ) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, _, hlim⟩ := (hz.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hdom := tendsto_integral_of_dominated_convergence
      (fun _ : X => (2 * |M|) ^ q)
      (fun j => (Real.continuous_rpow_const hqpos.le).comp_aestronglyMeasurable
        (hd (ns (ms j))).aestronglyMeasurable.norm)
      (integrable_const _) (fun j => (hbound (ns (ms j))).mono fun x hx => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hx hqpos.le)
      (f := fun _ : X => (0 : ℝ)) ?_
    · simpa only [integral_zero] using hdom
    · filter_upwards [hc, hlim] with x hx hzx
      have ht : Tendsto (fun j => d (ns (ms j)) x) atTop (𝓝 0) := by
        simpa only [d, Function.comp_apply, sub_self] using
          (hx.continuousAt.tendsto.comp hzx).sub_const (f x (z x))
      simpa only [norm_zero, Real.zero_rpow hqpos.ne'] using
        ht.norm.rpow_const (Or.inr hqpos.le)
  have hroot := hmoment.rpow_const (Or.inr (inv_pos.mpr hqpos).le)
  simpa only [Real.zero_rpow (inv_pos.mpr hqpos).ne', ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal hroot

end Wiener
