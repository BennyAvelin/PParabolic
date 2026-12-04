/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Analysis.SmoothCompactCutoff
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

namespace Wiener.Comparison

/-- Smooth compactly supported cutoffs can be chosen nested and decreasing.
Empty K is allowed. This is a construction, not a new obstacle carrier. -/
theorem _root_.PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ)),
      IsCompact S ∧ S ⊆ U ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (h j) ∧ HasCompactSupport (h j) ∧
        tsupport (h j) ⊆ S ∧
        K ⊆ interior {z | h j z = 1} ∧
        ∀ z, 0 ≤ h j z ∧ h j z ≤ 1) ∧
      (∀ z, Antitone (fun j => h j z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
        ∀ᶠ j in atTop, tsupport (h j) ⊆ O) := by
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hεpos (j : ℕ) : 0 < ε j := by
    dsimp [ε]
    positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using tendsto_one_div_add_atTop_nhds_zero_nat
  let V : ℕ → Set (PParabolic.Space n × ℝ) :=
    fun j => U ∩ Metric.thickening (ε j) K
  have hVopen (j : ℕ) : IsOpen (V j) :=
    hU.inter Metric.isOpen_thickening
  have hKV (j : ℕ) : K ⊆ V j := by
    intro z hz
    exact ⟨hKU hz, Metric.self_subset_thickening (hεpos j) K hz⟩
  have hcut (j : ℕ) : ∃ g : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ V j ∧ (∀ z, g z ∈ Icc 0 1) ∧
      ∀ᶠ z in 𝓝ˢ K, g z = 1 := by
    exact PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK (hVopen j) (hKV j)
  choose g hgD hgC hgS hg01 hgOne using hcut
  let h : ℕ → PParabolic.Space n × ℝ → ℝ :=
    Nat.rec (g 0) (fun j hj z => hj z * g (j + 1) z)
  have hzero : h 0 = g 0 := rfl
  have hsucc (j : ℕ) : h (j + 1) = fun z => h j z * g (j + 1) z := rfl
  have hD (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (h j) := by
    induction j with
    | zero => simpa only [hzero] using hgD 0
    | succ j ih =>
        rw [hsucc]
        exact ih.mul (hgD (j + 1))
  have hC (j : ℕ) : HasCompactSupport (h j) := by
    induction j with
    | zero => simpa only [hzero] using hgC 0
    | succ j ih =>
        rw [hsucc]
        exact ih.mul_right
  have hS (j : ℕ) : tsupport (h j) ⊆ tsupport (g 0) := by
    induction j with
    | zero => simpa only [hzero] using (subset_rfl : tsupport (g 0) ⊆ tsupport (g 0))
    | succ j ih =>
        rw [hsucc]
        exact tsupport_mul_subset_left.trans ih
  have hV (j : ℕ) : tsupport (h j) ⊆ V j := by
    induction j with
    | zero => simpa only [hzero] using hgS 0
    | succ j ih =>
        rw [hsucc]
        exact tsupport_mul_subset_right.trans (hgS (j + 1))
  have hRange (j : ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ h j z ∧ h j z ≤ 1 := by
    induction j with
    | zero => exact ⟨(hg01 0 z).1, (hg01 0 z).2⟩
    | succ j ih =>
        rw [hsucc]
        have hg := hg01 (j + 1) z
        constructor
        · exact mul_nonneg ih.1 hg.1
        · nlinarith [mul_nonneg ih.1 (sub_nonneg.mpr hg.2)]
  have hOne (j : ℕ) : ∀ᶠ z in 𝓝ˢ K, h j z = 1 := by
    induction j with
    | zero => simpa only [hzero] using hgOne 0
    | succ j ih =>
        rw [hsucc]
        filter_upwards [ih, hgOne (j + 1)] with z hprev hnext
        rw [hprev, hnext, one_mul]
  let S : Set (PParabolic.Space n × ℝ) := tsupport (g 0)
  have hScompact : IsCompact S := hgC 0
  have hSU : S ⊆ U := (hgS 0).trans Set.inter_subset_left
  refine ⟨h, S, hScompact, hSU, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hD j, hC j, ?_, ?_, hRange j⟩
    · simpa only [S] using hS j
    · intro z hz
      apply mem_interior_iff_mem_nhds.mpr
      exact (hOne j).filter_mono (nhds_le_nhdsSet hz)
  · intro z
    apply antitone_nat_of_succ_le
    intro j
    rw [hsucc]
    have hg := hg01 (j + 1) z
    have hp := hRange j z
    nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hg.2)]
  · intro O hO hKO
    obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKO
    filter_upwards [hεlim.eventually (Iio_mem_nhds hδ)] with j hj
    intro z hz
    have hzV : z ∈ V j := hV j hz
    have hzClosed : z ∈ Metric.cthickening (ε j) K :=
      (Metric.thickening_subset_cthickening (ε j) K) hzV.2
    exact hδO ((Metric.cthickening_mono (le_of_lt hj) K) hzClosed)

end Wiener.Comparison
