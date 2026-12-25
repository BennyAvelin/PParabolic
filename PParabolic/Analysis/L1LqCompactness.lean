/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Finiteness
namespace Wiener
end Wiener


/-! Interpolation from L¹ and a bounded finite Lq norm to L², on an arbitrary
measure space. These internal analytic lemmas do not assert compact embedding.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener

/-- The L¹ weight in interpolation between L¹ and Lq at L². -/
def _root_.PParabolic.Analysis.l1LqInterpolationExponent (q : ℝ) : ℝ := (q - 2) / (2 * (q - 1))

theorem _root_.PParabolic.Analysis.l1LqInterpolationExponent_pos {q : ℝ} (hq : 2 < q) :
    0 < PParabolic.Analysis.l1LqInterpolationExponent q := by
  exact div_pos (sub_pos.mpr hq) (mul_pos (by norm_num) (by linarith only [hq]))

theorem _root_.PParabolic.Analysis.Internal.l1LqInterpolationExponent_lt_one {q : ℝ} (hq : 2 < q) :
    PParabolic.Analysis.l1LqInterpolationExponent q < 1 := by
  apply (div_lt_one (mul_pos (by norm_num) (by linarith only [hq]))).mpr
  linarith only [hq]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Constant-one interpolation, without a finite-measure assumption or pointwise cap. -/
theorem _root_.PParabolic.Analysis.Internal.eLpNorm_two_le_one_rpow_mul_q_rpow {f : α → ℝ} {q : ℝ}
    (hf : AEStronglyMeasurable f μ) (hq : 2 < q) :
    eLpNorm f 2 μ ≤
      eLpNorm f 1 μ ^ PParabolic.Analysis.l1LqInterpolationExponent q *
        eLpNorm f (ENNReal.ofReal q) μ ^ (1 - PParabolic.Analysis.l1LqInterpolationExponent q) := by
  let a : ℝ := (q - 2) / (q - 1)
  let b : ℝ := 1 / (q - 1)
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  have hqm : 0 < q - 1 := by linarith only [hq]
  have ha : 0 ≤ a := (div_pos (sub_pos.mpr hq) hqm).le
  have hb : 0 ≤ b := (one_div_pos.mpr hqm).le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have habq : a + q * b = 2 := by dsimp [a, b]; field_simp; ring
  have hat : a * (1 / 2) = PParabolic.Analysis.l1LqInterpolationExponent q := by
    dsimp [a, PParabolic.Analysis.l1LqInterpolationExponent]; field_simp
  have hbt : b * (1 / 2) = (1 / q) * (1 - PParabolic.Analysis.l1LqInterpolationExponent q) := by
    dsimp [b, PParabolic.Analysis.l1LqInterpolationExponent]
    field_simp
    ring
  have hpoint (x : α) :
      ‖f x‖ₑ ^ a * (‖f x‖ₑ ^ q) ^ b = ‖f x‖ₑ ^ (2 : ℝ) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg a (q * b) ha (mul_nonneg hq0.le hb), habq]
  have hholder := ENNReal.lintegral_mul_norm_pow_le hf.enorm (hf.enorm.pow_const q) ha hb hab
  simp_rw [hpoint] at hholder
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf,
    eLpNorm_eq_eLpNorm' (by positivity) (by finiteness) hf, ENNReal.toReal_ofReal hq0.le]
  calc
    eLpNorm' f 2 μ ≤
        ((∫⁻ x, ‖f x‖ₑ ∂μ) ^ a * (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ b) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hholder (by norm_num)
    _ = eLpNorm' f 1 μ ^ PParabolic.Analysis.l1LqInterpolationExponent q *
        eLpNorm' f q μ ^ (1 - PParabolic.Analysis.l1LqInterpolationExponent q) := by
      simp only [eLpNorm', one_div_one, ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.rpow_mul, hat, hbt]

/-- Vanishing in L¹ and a uniform finite Lq bound imply vanishing in L².
The index filter and the underlying measure are arbitrary. -/
private theorem tendsto_eLpNorm_two_zero_of_one_of_bounded
    {ι : Type*} {l : Filter ι} {f : ι → α → ℝ} {q : ℝ} {M : ℝ≥0∞}
    (hq : 2 < q) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hM : M ≠ ∞) (hbound : ∀ i, eLpNorm (f i) (ENNReal.ofReal q) μ ≤ M)
    (h1 : Tendsto (fun i => eLpNorm (f i) 1 μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) 2 μ) l (𝓝 0) := by
  have htheta := PParabolic.Analysis.l1LqInterpolationExponent_pos hq
  have htheta' : 0 ≤ 1 - PParabolic.Analysis.l1LqInterpolationExponent q :=
    sub_nonneg.mpr (PParabolic.Analysis.Internal.l1LqInterpolationExponent_lt_one hq).le
  have hlim := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
    (ENNReal.rpow_ne_top_of_nonneg htheta' hM) htheta).comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun i => ?_)
  calc
    eLpNorm (f i) 2 μ ≤
        eLpNorm (f i) 1 μ ^ PParabolic.Analysis.l1LqInterpolationExponent q *
          eLpNorm (f i) (ENNReal.ofReal q) μ ^ (1 - PParabolic.Analysis.l1LqInterpolationExponent q) :=
      PParabolic.Analysis.Internal.eLpNorm_two_le_one_rpow_mul_q_rpow (hf i) hq
    _ ≤ M ^ (1 - PParabolic.Analysis.l1LqInterpolationExponent q) *
        eLpNorm (f i) 1 μ ^ PParabolic.Analysis.l1LqInterpolationExponent q := by
      rw [mul_comm]
      gcongr
      exact hbound i

/-- The L¹ limit inherits the uniform Lq bound by convergence in measure.
Consequently the differences converge to zero in L², with no bound on their
pointwise values and no assumed Lq membership of the limit. -/
private theorem tendsto_eLpNorm_two_sub_zero_of_one_of_bounded
    {ι : Type*} {l : Filter ι} [NeBot l] [IsCountablyGenerated l]
    {f : ι → α → ℝ} {g : α → ℝ} {q : ℝ} {M : ℝ≥0∞}
    (hq : 2 < q) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : AEStronglyMeasurable g μ) (hM : M ≠ ∞)
    (hbound : ∀ i, eLpNorm (f i) (ENNReal.ofReal q) μ ≤ M)
    (h1 : Tendsto (fun i => eLpNorm (f i - g) 1 μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i - g) 2 μ) l (𝓝 0) := by
  have hgq : eLpNorm g (ENNReal.ofReal q) μ ≤ M :=
    eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbound)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h1) hf
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hq])
  exact tendsto_eLpNorm_two_zero_of_one_of_bounded hq (fun i => (hf i).sub hg)
    (ENNReal.add_ne_top.mpr ⟨hM, hM⟩)
    (fun i => (eLpNorm_sub_le hq1).trans (add_le_add (hbound i) hgq)) h1

/-- Strong L¹ convergence and a uniform finite Lq bound give strong L²
convergence of actual L² AE classes to the specified limit. -/
private theorem tendsto_Lp_two_of_one_of_bounded
    {ι : Type*} {l : Filter ι} [NeBot l] [IsCountablyGenerated l]
    {u : ι → Lp ℝ 2 μ} {g : Lp ℝ 2 μ} {q : ℝ} {M : ℝ≥0∞}
    (hq : 2 < q) (hM : M ≠ ∞)
    (hbound : ∀ i, eLpNorm (u i) (ENNReal.ofReal q) μ ≤ M)
    (h1 : Tendsto (fun i => eLpNorm ((u i : α → ℝ) - (g : α → ℝ)) 1 μ) l (𝓝 0)) :
    Tendsto u l (𝓝 g) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u g).mpr
  exact tendsto_eLpNorm_two_sub_zero_of_one_of_bounded hq
    (fun i => Lp.aestronglyMeasurable (u i)) (Lp.aestronglyMeasurable g) hM hbound h1

/-- Interpolation gives actual L² membership from L¹ and Lq membership. -/
private theorem memLp_two_of_one_of_q {f : α → ℝ} {q : ℝ} (hq : 2 < q)
    (h1 : MemLp f 1 μ) (hqf : MemLp f (ENNReal.ofReal q) μ) : MemLp f 2 μ := by
  refine (memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)).2
    ((PParabolic.Analysis.Internal.eLpNorm_two_le_one_rpow_mul_q_rpow
      h1.aestronglyMeasurable hq).trans_lt ?_)
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (PParabolic.Analysis.l1LqInterpolationExponent_pos hq).le h1.eLpNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg
      (sub_nonneg.mpr (PParabolic.Analysis.Internal.l1LqInterpolationExponent_lt_one hq).le) hqf.eLpNorm_ne_top)

/-- L¹-Cauchy AE classes with a uniform finite Lq bound are L²-Cauchy.
The L¹ and L² representatives need only agree almost everywhere. -/
private theorem cauchySeq_Lp_two_of_one_of_bounded
    {u : ℕ → Lp ℝ 2 μ} {v : ℕ → Lp ℝ 1 μ} {q : ℝ} {M : ℝ≥0∞}
    (hq : 2 < q) (hM : M ≠ ∞)
    (hbound : ∀ n, eLpNorm (u n) (ENNReal.ofReal q) μ ≤ M)
    (hae : ∀ n, (u n : α → ℝ) =ᵐ[μ] v n) (h1 : CauchySeq v) :
    CauchySeq u := by
  have h1dist := ENNReal.tendsto_ofReal
    (cauchySeq_iff_tendsto_dist_atTop_0.mp h1)
  have h1raw : Tendsto (fun ij : ℕ × ℕ =>
      eLpNorm ((u ij.1 : α → ℝ) - (u ij.2 : α → ℝ)) 1 μ) atTop (𝓝 0) := by
    have heq (ij : ℕ × ℕ) :
        eLpNorm ((u ij.1 : α → ℝ) - (u ij.2 : α → ℝ)) 1 μ =
          ENNReal.ofReal (dist (v ij.1) (v ij.2)) := by
      rw [← edist_dist, Lp.edist_def]
      exact eLpNorm_congr_ae ((hae ij.1).sub (hae ij.2))
    simpa only [heq, ENNReal.ofReal_zero] using h1dist
  have h2raw := tendsto_eLpNorm_two_zero_of_one_of_bounded hq
    (fun ij : ℕ × ℕ => (Lp.aestronglyMeasurable (u ij.1)).sub (Lp.aestronglyMeasurable (u ij.2)))
    (ENNReal.add_ne_top.mpr ⟨hM, hM⟩)
    (fun ij : ℕ × ℕ =>
      (eLpNorm_sub_le
        (show 1 ≤ ENNReal.ofReal q by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith only [hq]))).trans
        (add_le_add (hbound ij.1) (hbound ij.2))) h1raw
  have h2dist : Tendsto (fun ij : ℕ × ℕ => edist (u ij.1) (u ij.2)) atTop (𝓝 0) := by
    simpa only [Lp.edist_def] using h2raw
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2dist
  simpa only [Function.comp_def, ENNReal.toReal_zero, ← dist_edist] using ht

/-- Completeness produces an actual L² AE class from L¹-Cauchy data and a
uniform finite Lq bound. Neither L² membership nor its limit is assumed. -/
theorem _root_.PParabolic.Analysis.Internal.exists_Lp_two_limit_of_one_cauchy_of_bounded
    {f : ℕ → α → ℝ} {q : ℝ} {M : ℝ≥0∞}
    (hq : 2 < q) (hf : ∀ n, MemLp (f n) 1 μ) (hM : M ≠ ∞)
    (hbound : ∀ n, eLpNorm (f n) (ENNReal.ofReal q) μ ≤ M)
    (h1 : CauchySeq (fun n => (hf n).toLp (f n))) :
    ∃ u : Lp ℝ 2 μ,
      Tendsto (fun n => eLpNorm (f n - (u : α → ℝ)) 2 μ) atTop (𝓝 0) := by
  have hf2 (n : ℕ) : MemLp (f n) 2 μ :=
    Wiener.memLp_two_of_one_of_q hq (hf n)
      ((memLp_iff_eLpNorm_of_pos (p := ENNReal.ofReal q) (ENNReal.ofReal_pos.mpr (by linarith))).2
        ((hbound n).trans_lt (lt_top_iff_ne_top.mpr hM)))
  let u : ℕ → Lp ℝ 2 μ := fun n => (hf2 n).toLp (f n)
  have hu : CauchySeq u := Wiener.cauchySeq_Lp_two_of_one_of_bounded hq hM
    (fun n => (eLpNorm_congr_ae (hf2 n).coeFn_toLp).trans_le (hbound n))
    (fun n => (hf2 n).coeFn_toLp.trans (hf n).coeFn_toLp.symm) h1
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨g, ?_⟩
  have heq (n : ℕ) : eLpNorm (f n - (g : α → ℝ)) 2 μ = edist (u n) g := by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hf2 n).coeFn_toLp.symm.sub (EventuallyEq.refl _ _))
  simpa only [heq] using tendsto_iff_edist_tendsto_0.mp hg

/-- A supplied L¹-convergent subsequence of a uniformly Lq-bounded family
has an actual L² limit along the same strictly increasing indices. This does
not supply the L¹ subsequence or the higher-exponent bound. -/
private theorem exists_Lp_two_subseq_limit_of_one_of_bounded
    {f : ℕ → α → ℝ} {q : ℝ} {M : ℝ≥0∞}
    (hq : 2 < q) (hf : ∀ n, MemLp (f n) 1 μ) (hM : M ≠ ∞)
    (hbound : ∀ n, eLpNorm (f n) (ENNReal.ofReal q) μ ≤ M)
    (hsub : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v : Lp ℝ 1 μ,
      Tendsto (fun n => (hf (σ n)).toLp (f (σ n))) atTop (𝓝 v)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : Lp ℝ 2 μ,
      Tendsto (fun n => eLpNorm (f (σ n) - (u : α → ℝ)) 2 μ) atTop (𝓝 0) := by
  obtain ⟨σ, hσ, v, hv⟩ := hsub
  exact ⟨σ, hσ, PParabolic.Analysis.Internal.exists_Lp_two_limit_of_one_cauchy_of_bounded hq
    (fun n => hf (σ n)) hM (fun n => hbound (σ n)) hv.cauchySeq⟩

end Wiener
