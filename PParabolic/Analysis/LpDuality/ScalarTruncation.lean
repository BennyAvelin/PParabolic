/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.Analysis.ConjugateExponent
public import Mathlib.MeasureTheory.Function.Holder
namespace Wiener
end Wiener
namespace Wiener.LpDuality
end Wiener.LpDuality


/-! Bounded scalar radial tests and exact truncated conjugate moments. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace Wiener.LpDuality

/-- Scalar bounded radial test for proving conjugate integrability. -/
noncomputable def _root_.PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation {alpha : Type*} (q : Real) (n : Nat)
    (g : alpha → Real) : alpha → Real :=
  Set.indicator {x | |g x| ≤ (n : Real)}
    (fun x => |g x| ^ (q - 2) * g x)

/-- The scalar radial truncation is a.e. strongly measurable. -/
private theorem aestronglyMeasurable_scalarRadialTruncation
    {alpha : Type*} [MeasurableSpace alpha] {mu : Measure alpha}
    {q : Real} {n : Nat} {g : alpha → Real}
    (hg : AEStronglyMeasurable g mu) :
    AEStronglyMeasurable (PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation q n g) mu := by
  apply AEStronglyMeasurable.indicator₀
  · exact (hg.norm.aemeasurable.pow_const (q - 2)).aestronglyMeasurable.mul hg
  · change NullMeasurableSet ((fun x => |g x|) ⁻¹' Set.Iic (n : Real)) mu
    exact hg.norm.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic

/-- Pointwise absolute-value identity for the radial truncation. -/
theorem _root_.PParabolic.Analysis.Internal.LpDuality.abs_scalarRadialTruncation
    {alpha : Type*} {q : Real} (hq : 1 < q) (n : Nat)
    (g : alpha → Real) (x : alpha) :
    |PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation q n g x| =
      if |g x| ≤ (n : Real) then |g x| ^ (q - 1) else 0 := by
  by_cases hx : |g x| ≤ (n : Real)
  · rw [show PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation q n g x =
        |g x| ^ (q - 2) * g x by
      simp [PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation, hx]]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    simp only [if_pos hx]
    calc
      |g x| ^ (q - 2) * |g x| =
          |g x| ^ (q - 2) * |g x| ^ (1 : Real) := by
            rw [Real.rpow_one]
      _ = |g x| ^ ((q - 2) + 1) :=
        (Real.rpow_add' (abs_nonneg _) (by nlinarith [hq])).symm
      _ = |g x| ^ (q - 1) := by congr 1; ring
  · rw [show PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation q n g x = 0 by
      simp [PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation, hx]]
    simp [hx]

/-- Every scalar radial truncation belongs to every finite `L^p` space on a
finite measure. -/
theorem _root_.PParabolic.Analysis.Internal.LpDuality.memLp_scalarRadialTruncation
    {alpha : Type*} [MeasurableSpace alpha] {mu : Measure alpha}
    [IsFiniteMeasure mu] {p : ENNReal} {q : Real}
    (hq : 1 < q) (n : Nat) {g : alpha → Real}
    (hg : AEStronglyMeasurable g mu) :
    MemLp (PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation q n g) p mu := by
  apply MemLp.of_bound (Wiener.LpDuality.aestronglyMeasurable_scalarRadialTruncation hg)
    ((n : Real) ^ (q - 1))
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, PParabolic.Analysis.Internal.LpDuality.abs_scalarRadialTruncation hq]
  by_cases hx : |g x| ≤ (n : Real)
  · rw [if_pos hx]
    exact Real.rpow_le_rpow (abs_nonneg _) hx (sub_pos.mpr hq).le
  · rw [if_neg hx]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- Pairing the radial test with the original scalar recovers the truncated
conjugate moment. -/
theorem _root_.PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation_mul_self
    {alpha : Type*} {q : Real} (hq : 1 < q) (n : Nat)
    (g : alpha → Real) (x : alpha) :
    PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation q n g x * g x =
      if |g x| ≤ (n : Real) then |g x| ^ q else 0 := by
  by_cases hx : |g x| ≤ (n : Real)
  · rw [show PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation q n g x =
        |g x| ^ (q - 2) * g x by
      simp [PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation, hx]]
    simp only [if_pos hx]
    rw [mul_assoc, ← pow_two, ← sq_abs]
    rw [← Real.rpow_natCast]
    calc
      |g x| ^ (q - 2) * |g x| ^ (2 : Real) =
          |g x| ^ ((q - 2) + 2) :=
        (Real.rpow_add' (abs_nonneg _) (by
          intro hzero
          norm_num at hzero
          linarith)).symm
      _ = |g x| ^ q := by congr 1; ring
  · rw [show PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation q n g x = 0 by
      simp [PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation, hx]]
    simp [hx]

/-- The `r`-power of the radial test agrees with the same truncated
`q`-moment when `r` and `q` are conjugate. -/
private theorem abs_scalarRadialTruncation_rpow_conjugate
    {alpha : Type*} (r : PParabolic.Exponent) (n : Nat)
    (g : alpha → Real) (x : alpha) :
    |PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation r.dual.q.toReal n g x| ^
        r.q.toReal =
      if |g x| ≤ (n : Real) then
        |g x| ^ r.dual.q.toReal else 0 := by
  let : ENNReal.HolderConjugate r.q r.dual.q :=
    r.holder_conjugate
  have hrOne : 1 < r.q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by norm_num) r.q_lt_top.ne).mpr r.q_one_lt
  have hqOne : 1 < r.dual.q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by norm_num)
      r.dual.q_lt_top.ne).mpr r.dual.q_one_lt
  have hreal : r.q.toReal.HolderConjugate
      r.dual.q.toReal :=
    ENNReal.HolderConjugate.toReal hrOne
  rw [PParabolic.Analysis.Internal.LpDuality.abs_scalarRadialTruncation hqOne]
  by_cases hx : |g x| ≤ (n : Real)
  · simp only [if_pos hx]
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    exact hreal.symm.sub_one_mul_conj
  · simp only [if_neg hx]
    exact Real.zero_rpow (zero_lt_one.trans hrOne).ne'

/-- The truncated scalar `q`-moment, kept in `ENNReal` for monotone
convergence and cancellation. -/
noncomputable def _root_.PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment {alpha : Type*} (q : Real) (n : Nat)
    (g : alpha → Real) : alpha → ENNReal :=
  Set.indicator {x | |g x| ≤ (n : Real)} (fun x => ‖g x‖ₑ ^ q)

/-- Truncated scalar moments are a.e. measurable. -/
private theorem aemeasurable_scalarTruncatedMoment
    {alpha : Type*} [MeasurableSpace alpha] {mu : Measure alpha}
    {q : Real} {n : Nat} {g : alpha → Real}
    (hg : AEStronglyMeasurable g mu) :
    AEMeasurable (PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment q n g) mu := by
  apply AEMeasurable.indicator₀
  · exact hg.enorm.pow_const q
  · change NullMeasurableSet ((fun x => |g x|) ⁻¹' Set.Iic (n : Real)) mu
    exact hg.norm.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic

/-- Truncated moments increase with the truncation level. -/
private theorem monotone_scalarTruncatedMoment
    {alpha : Type*} {q : Real} (g : alpha → Real) (x : alpha) :
    Monotone (fun n : Nat => PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment q n g x) := by
  intro m n hmn
  by_cases hn : |g x| ≤ (n : Real)
  · by_cases hm : |g x| ≤ (m : Real)
    · simp [PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment, hm, hn]
    · simp [PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment, hm, hn]
  · have hm : ¬ |g x| ≤ (m : Real) := by
      intro hxm
      apply hn
      exact hxm.trans (by exact_mod_cast hmn)
    simp [PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment, hm, hn]

/-- The pointwise supremum of the bounded truncations is the full scalar
moment. -/
private theorem iSup_scalarTruncatedMoment_eq_enorm_rpow
    {alpha : Type*} {q : Real} (g : alpha → Real) (x : alpha) :
    (⨆ n : Nat, PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment q n g x) = ‖g x‖ₑ ^ q := by
  apply le_antisymm
  · apply iSup_le
    intro n
    by_cases hn : |g x| ≤ (n : Real)
    · simp [PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment, hn]
    · simp [PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment, hn]
  · obtain ⟨n, hn⟩ := exists_nat_ge |g x|
    exact le_iSup_of_le n (by simp [PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment, hn])

/-- Monotone convergence for the scalar truncated moments. -/
private theorem lintegral_enorm_rpow_eq_iSup_lintegral_scalarTruncatedMoment
    {alpha : Type*} [MeasurableSpace alpha] {mu : Measure alpha}
    {q : Real} {g : alpha → Real}
    (hg : AEStronglyMeasurable g mu) :
    (∫⁻ x, ‖g x‖ₑ ^ q ∂mu) =
      ⨆ n : Nat, ∫⁻ x, PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment q n g x ∂mu := by
  rw [← lintegral_iSup'
    (fun n => aemeasurable_scalarTruncatedMoment (n := n) hg)
    (Filter.Eventually.of_forall
      (fun x => monotone_scalarTruncatedMoment g x))]
  apply lintegral_congr
  intro x
  exact (iSup_scalarTruncatedMoment_eq_enorm_rpow g x).symm

/-- The `L^r` norm of the bounded radial test has exactly the truncated
conjugate moment as its `r`-th power. -/
theorem _root_.PParabolic.Analysis.Internal.LpDuality.eLpNorm_scalarRadialTruncation_rpow_eq_scalarTruncatedMoment
    {alpha : Type*} [MeasurableSpace alpha] {mu : Measure alpha}
    (r : PParabolic.Exponent) (n : Nat) (g : alpha → Real)
    (hg : AEStronglyMeasurable g mu) :
    (eLpNorm (PParabolic.Analysis.Internal.LpDuality.scalarRadialTruncation r.dual.q.toReal n g)
      r.q mu) ^ r.q.toReal =
      ∫⁻ x, PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment r.dual.q.toReal n g x ∂mu := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans r.q_one_lt).ne'
    r.q_lt_top.ne (Wiener.LpDuality.aestronglyMeasurable_scalarRadialTruncation hg),
    ← ENNReal.rpow_mul]
  have hrZero : r.q.toReal ≠ 0 :=
    (ENNReal.toReal_pos (zero_lt_one.trans r.q_one_lt).ne'
      r.q_lt_top.ne).ne'
  rw [one_div, inv_mul_cancel₀ hrZero, ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg,
    Real.norm_eq_abs, Wiener.LpDuality.abs_scalarRadialTruncation_rpow_conjugate]
  by_cases hx : |g x| ≤ (n : Real)
  · have hxmem : x ∈ {y | |g y| ≤ (n : Real)} := hx
    rw [if_pos hx, PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment, Set.indicator_of_mem hxmem]
    rw [← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  · have hxmem : x ∉ {y | |g y| ≤ (n : Real)} := hx
    rw [if_neg hx, PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment, Set.indicator_of_notMem hxmem]
    exact ENNReal.ofReal_zero

/-- Extended-real cancellation for the radial-truncation bootstrap. -/
theorem _root_.PParabolic.Analysis.Internal.LpDuality.eLpNorm_le_of_scalarTruncated_cross_bound
    {alpha : Type*} [MeasurableSpace alpha] {mu : Measure alpha}
    {q : Real} {g : alpha → Real} {A : ENNReal}
    (hq : 1 < q) (hg : AEStronglyMeasurable g mu)
    (htrunc : ∀ n : Nat,
      (∫⁻ x, PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment q n g x ∂mu) ≠ ∞ ∧
      (∫⁻ x, PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment q n g x ∂mu) ≤
        A * (∫⁻ x, PParabolic.Analysis.Internal.LpDuality.scalarTruncatedMoment q n g x ∂mu) ^
          (1 - q⁻¹)) :
    eLpNorm g (ENNReal.ofReal q) mu ≤ A := by
  have root_le : ∀ {J B : ENNReal}, J ≠ ∞ →
      J ≤ B * J ^ (1 - q⁻¹) → J ≤ B ^ q := by
    intro J B hJtop hJ
    by_cases hJzero : J = 0
    · rw [hJzero]
      exact bot_le
    have hJpos : 0 < J := lt_of_le_of_ne bot_le (Ne.symm hJzero)
    have he : 0 ≤ 1 - q⁻¹ :=
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)).le
    have hfacPos : 0 < J ^ (1 - q⁻¹) := ENNReal.rpow_pos hJpos hJtop
    have hfacTop : J ^ (1 - q⁻¹) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg he hJtop
    have hfactor : J = J ^ (1 - q⁻¹) * J ^ q⁻¹ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ he
        (inv_nonneg.mpr (by linarith : 0 ≤ q))]
      rw [show (1 - q⁻¹) + q⁻¹ = 1 by ring, ENNReal.rpow_one]
    have hroot : J ^ q⁻¹ ≤ B := by
      apply (ENNReal.mul_le_mul_iff_left hfacPos.ne' hfacTop).mp
      calc
        J ^ q⁻¹ * J ^ (1 - q⁻¹) =
            J ^ (1 - q⁻¹) * J ^ q⁻¹ := mul_comm _ _
        _ = J := hfactor.symm
        _ ≤ B * J ^ (1 - q⁻¹) := hJ
    have hqZero : q ≠ 0 := by linarith
    calc
      J = (J ^ q⁻¹) ^ q := by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hqZero,
          ENNReal.rpow_one]
      _ ≤ B ^ q := ENNReal.rpow_le_rpow hroot (by linarith)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ENNReal.ofReal_pos.mpr (by linarith : 0 < q)).ne'
    ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
  have hmoment : (∫⁻ x, ‖g x‖ₑ ^ q ∂mu) ≤ A ^ q := by
    rw [Wiener.LpDuality.lintegral_enorm_rpow_eq_iSup_lintegral_scalarTruncatedMoment hg]
    apply iSup_le
    intro n
    exact root_le (htrunc n).1 (htrunc n).2
  calc
    (∫⁻ x, ‖g x‖ₑ ^ q ∂mu) ^ (1 / q) ≤
        (A ^ q) ^ (1 / q) :=
      ENNReal.rpow_le_rpow hmoment (by positivity)
    _ = A := by
      rw [show (1 / q : Real) = q⁻¹ by ring, ← ENNReal.rpow_mul]
      rw [mul_inv_cancel₀ (by linarith : q ≠ 0), ENNReal.rpow_one]


end Wiener.LpDuality
