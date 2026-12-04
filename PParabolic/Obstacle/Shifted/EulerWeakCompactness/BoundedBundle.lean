/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ActualTriple
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.WeakStar
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Combine
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private instance proveRN155cBundleDualTimeNormedAddCommGroup
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedAddCommGroup (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedAddCommGroup p hD T

private instance proveRN155cBundleDualTimeNormedSpace
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedSpace ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace p hD T

private instance proveRN155cBundleDualTimeModule
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    Module ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) :=
  (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace p hD T).toModule

/-- Extend bounds on a tail to the original sequence by bounding its finite prefix. -/
private theorem cData_c11_extend_tail_norm_bound
    (N : ℕ) (C : ℝ) (b c d e : ℕ → ℝ)
    (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k)
    (hd : ∀ k, 0 ≤ d k) (he : ∀ k, 0 ≤ e k)
    (hTail : ∀ k, b (N + k) ≤ C ∧ c (N + k) ≤ C ∧
      d (N + k) ≤ C ∧ e (N + k) ≤ C) :
    ∃ Cglobal : ℝ, ∀ k,
      b k ≤ Cglobal ∧ c k ≤ Cglobal ∧
      d k ≤ Cglobal ∧ e k ≤ Cglobal := by
  let prefixTerm : ℕ → ℝ := fun k => b k + c k + d k + e k
  let prefixSum : ℝ := ∑ k ∈ Finset.range N, prefixTerm k
  let Cglobal : ℝ := max C 0 + prefixSum
  have hPrefixTermNonneg (k : ℕ) : 0 ≤ prefixTerm k := by
    change 0 ≤ b k + c k + d k + e k
    linarith [hb k, hc k, hd k, he k]
  have hPrefixSumNonneg : 0 ≤ prefixSum := by
    dsimp only [prefixSum]
    exact Finset.sum_nonneg (fun k hk => hPrefixTermNonneg k)
  have hCToGlobal : C ≤ Cglobal := by
    dsimp only [Cglobal]
    linarith [le_max_left C 0, hPrefixSumNonneg]
  have hPrefixToGlobal : prefixSum ≤ Cglobal := by
    dsimp only [Cglobal]
    linarith [le_max_right C 0]
  refine ⟨Cglobal, ?_⟩
  intro k
  by_cases hk : N ≤ k
  · have hTail' := hTail (k - N)
    have hEq : N + (k - N) = k := Nat.add_sub_of_le hk
    have hTail'' : b k ≤ C ∧ c k ≤ C ∧ d k ≤ C ∧ e k ≤ C := by
      simpa only [hEq] using hTail'
    exact ⟨le_trans hTail''.1 hCToGlobal,
      le_trans hTail''.2.1 hCToGlobal,
      le_trans hTail''.2.2.1 hCToGlobal,
      le_trans hTail''.2.2.2 hCToGlobal⟩
  · have hklt : k < N := Nat.lt_of_not_ge hk
    have hkMem : k ∈ Finset.range N := Finset.mem_range.mpr hklt
    have hOneTerm : prefixTerm k ≤ prefixSum := by
      dsimp only [prefixSum]
      exact Finset.single_le_sum
        (fun j hj => hPrefixTermNonneg j) hkMem
    have hbPrefix : b k ≤ prefixTerm k := by
      change b k ≤ b k + c k + d k + e k
      linarith [hc k, hd k, he k]
    have hcPrefix : c k ≤ prefixTerm k := by
      change c k ≤ b k + c k + d k + e k
      linarith [hb k, hd k, he k]
    have hdPrefix : d k ≤ prefixTerm k := by
      change d k ≤ b k + c k + d k + e k
      linarith [hb k, hc k, he k]
    have hePrefix : e k ≤ prefixTerm k := by
      change e k ≤ b k + c k + d k + e k
      linarith [hb k, hc k, hd k]
    exact ⟨le_trans (le_trans hbPrefix hOneTerm) hPrefixToGlobal,
      le_trans (le_trans hcPrefix hOneTerm) hPrefixToGlobal,
      le_trans (le_trans hdPrefix hOneTerm) hPrefixToGlobal,
      le_trans (le_trans hePrefix hOneTerm) hPrefixToGlobal⟩

/-- Joint weak and ordered weak-star compactness after shifting the tail. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_c11_bounded_bundle_subsequence
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (H : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hμfinite : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (C : ℝ)
    (hBound : ∀ k, ‖u k‖ ≤ C ∧ ‖du k‖ ≤ C ∧
      ‖xi k‖ ≤ C ∧ ‖mu k‖ ≤ C)
    (hReactionOrder : ∀ k, 0 ≤ mu k ∧ mu k ≤ H) :
    ∃ uLimit : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    ∃ duLimit : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    ∃ xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
    ∃ muLimit : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      (∀ L : StrongDual ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L uLimit))) ∧
      (∀ L : StrongDual ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
        Tendsto (fun k => L (du (σ k))) atTop (𝓝 (L duLimit))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi (σ k))) atTop (𝓝 (L xiLimit))) ∧
      0 ≤ muLimit ∧ muLimit ≤ H ∧
      (∀ v : Lp ℝ (1 : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, mu (σ k) y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
          atTop (𝓝 (∫ y, muLimit y * v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) := by
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hμfinite
  have hμseparable : IsSeparable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hUref : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11SourceTimeLpReflexive p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      d.T d.T_pos
  have hDuref0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11SourceTimeDualLpReflexive p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos
  have hDuref : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)) := by
    simpa only [Wiener.Resolutivity.Obstacle.proveRN155cBundleDualTimeNormedAddCommGroup,
      Wiener.Resolutivity.Obstacle.proveRN155cBundleDualTimeNormedSpace] using hDuref0
  have hXiref : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) :=
    PParabolic.FunctionSpaces.Internal.FiniteTargetLp.surjective_inclusionInDoubleDual
      (α := PParabolic.Space n × ℝ) (E := PParabolic.HilbertVec n)
      (μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) p.dual
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.exists_common_weak_and_weakStar_ordered_subsequence
    (X := PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (Y := PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (Z := Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (α := PParabolic.Space n × ℝ) (μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    hUref hDuref hXiref u du xi
    ⟨C, fun k => (hBound k).1⟩
    ⟨C, fun k => (hBound k).2.1⟩
    ⟨C, fun k => (hBound k).2.2.1⟩
    H mu hReactionOrder

private theorem proveRN155cBundleEachNormLeOfSum
    {a b c d e C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hs : a + b + c + d + e ≤ C) :
    b ≤ C ∧ c ≤ C ∧ d ≤ C ∧ e ≤ C := by
  constructor
  · linarith only [ha, hb, hc, hd, he, hs]
  constructor
  · linarith only [ha, hb, hc, hd, he, hs]
  constructor
  · linarith only [ha, hb, hc, hd, he, hs]
  · linarith only [ha, hb, hc, hd, he, hs]

private theorem proveRN155cBundleUniformTailBound
    (epsilon : ℕ → ℝ) (hepsilon_pos : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (a b c d e : ℕ → ℝ)
    (hSum : ∃ C : ℝ, ∀ k, 0 < epsilon k → epsilon k ≤ 1 →
      a k + b k + c k + d k + e k ≤ C)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k) (he : ∀ k, 0 ≤ e k) :
    ∃ N : ℕ, ∃ C : ℝ, ∀ k,
      b (N + k) ≤ C ∧ c (N + k) ≤ C ∧
      d (N + k) ≤ C ∧ e (N + k) ≤ C := by
  obtain ⟨C, hC⟩ := hSum
  have hsmallEvent : ∀ᶠ k in atTop, epsilon k < 1 :=
    hepsilon_zero.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hsmallEvent
  have hsmall (k : ℕ) : epsilon (N + k) ≤ 1 := by
    have hk := hN (N + k) (Nat.le_add_right N k)
    change epsilon (N + k) < 1 at hk
    exact hk.le
  have hBound (k : ℕ) :=
    proveRN155cBundleEachNormLeOfSum (ha (N + k)) (hb (N + k))
      (hc (N + k)) (hd (N + k)) (he (N + k))
      (hC (N + k) (hepsilon_pos (N + k)) (hsmall k))
  exact ⟨N, C, hBound⟩

/-- Extend a scalar sum bound to uniform bounds for four norm sequences. -/
private theorem cData_c11_global_norm_bound_from_scalar
    (epsilon : ℕ → ℝ) (hepsilon_pos : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (a b c d e : ℕ → ℝ)
    (hSum : ∃ C : ℝ, ∀ k, 0 < epsilon k → epsilon k ≤ 1 →
      a k + b k + c k + d k + e k ≤ C)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k) (he : ∀ k, 0 ≤ e k) :
    ∃ Cglobal : ℝ, ∀ k,
      b k ≤ Cglobal ∧ c k ≤ Cglobal ∧
      d k ≤ Cglobal ∧ e k ≤ Cglobal := by
  obtain ⟨N, C, hTail⟩ := proveRN155cBundleUniformTailBound epsilon
    hepsilon_pos hepsilon_zero a b c d e hSum ha hb hc hd he
  exact cData_c11_extend_tail_norm_bound N C b c d e hb hc hd he hTail

end Wiener.Resolutivity.Obstacle
end
