/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.StrongWeak
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness


/-! Assuming strong convergence on the finite original time measure, convergence passes to
lower exponents. In particular, the `p > 2` range gives an `L²(H)` bound. -/

public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Replacement.Compactness

/-- Assuming `h` gives convergence at exponent `q` and `hqr` identifies `q` with `r`, the
convergence and membership proofs transfer to exponent `r`. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.reindex_toLp_tendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)] (hqr : q = r)
    (f : ℕ → α → E) (v : α → E) (hv : MemLp v q μ)
    (hf : ∀ j, MemLp (f j) q μ)
    (h : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hv.toLp v))) :
    ∃ hvr : MemLp v r μ, ∃ hfr : ∀ j, MemLp (f j) r μ,
      Tendsto (fun j => (hfr j).toLp (f j)) atTop (𝓝 (hvr.toLp v)) := by
  cases hqr
  exact ⟨hv, hf, h⟩

/-- Assuming `h` gives strong convergence in `Lᵖ` on a finite measure space, the sequence
converges strongly in every `Lʳ` with `r ≤ p`. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.tendsto_lower_exponent
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] (p r : PParabolic.Exponent) (hrp : r.val ≤ p.val)
    (f : ℕ → α → E) (hf : ∀ j, MemLp (f j) p.q μ) (U : Lp E p.q μ)
    (h : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 U)) :
    ∃ hU : MemLp (fun t => U t) r.q μ, ∃ hfr : ∀ j, MemLp (f j) r.q μ,
      Tendsto (fun j => (hfr j).toLp (f j)) atTop (𝓝 (hU.toLp (fun t => U t))) := by
  have hqp : r.q ≤ p.q := ENNReal.ofReal_le_ofReal hrp
  let hU := (Lp.memLp U).mono_exponent hqp
  let hfr := fun j => (hf j).mono_exponent hqp
  refine ⟨hU, hfr, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  let d := fun j t => f j t - U t
  have hclass (j : ℕ) : ((hf j).sub (Lp.memLp U)).toLp (d j) =
      (hf j).toLp (f j) - U := by
    change (MemLp.sub (hf j) (Lp.memLp U)).toLp (f j - fun t => U t) = _
    rw [MemLp.toLp_sub (hf j) (Lp.memLp U), Lp.toLp_coeFn]
  have hnorm : Tendsto (fun j => ‖((hf j).sub (Lp.memLp U)).toLp (d j)‖) atTop (𝓝 0) := by
    simp only [hclass]
    simpa only [sub_self, norm_zero] using (h.sub_const U).norm
  have he : Tendsto (fun j => eLpNorm (d j) p.q μ) atTop (𝓝 0) := by
    simp only [Lp.norm_toLp] at hnorm
    exact (ENNReal.tendsto_toReal_zero_iff (fun j => ((hf j).sub (Lp.memLp U)).eLpNorm_ne_top)).mp
      (show Tendsto (fun j => (eLpNorm (d j) p.q μ).toReal) atTop (𝓝 0) from hnorm)
  have hmass : μ Set.univ ^ (1 / r.q.toReal - 1 / p.q.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg
      (by rw [r.q_toReal, p.q_toReal]
          exact sub_nonneg.mpr (one_div_le_one_div_of_le r.pos hrp)) (measure_ne_top _ _)
  have hu := ENNReal.Tendsto.mul_const he (Or.inr hmass)
  rw [zero_mul] at hu
  have her : Tendsto (fun j => eLpNorm (d j) r.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => bot_le)
    exact Eventually.of_forall fun j =>
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp ((hf j).sub (Lp.memLp U)).aestronglyMeasurable
  have ht := (ENNReal.tendsto_toReal_zero_iff (fun j => ((hfr j).sub hU).eLpNorm_ne_top)).mpr her
  convert ht using 1
  ext j
  rw [← MemLp.toLp_sub, Lp.norm_toLp]

end Wiener.Replacement.Compactness
