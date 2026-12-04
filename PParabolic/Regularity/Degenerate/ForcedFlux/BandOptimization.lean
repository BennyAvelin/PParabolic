/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicCover
import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicScale
import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicSeries
import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicFlux
import PParabolic.Regularity.Degenerate.ForcedFlux.LevelBand
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Reusable dyadic band bounds for the forced flux norm. -/

public section
open MeasureTheory Set Function
open scoped ENNReal
noncomputable section

namespace PParabolic.Regularity.Internal.Necessity

/-- (manuscript, `app:forced-difference-proof`) (manuscript, `nec:app:forced-difference-proof`). The
full extended flux integral equals the sum over the disjoint positive dyadic bands. Zero-level
gradient locality removes the zero-level remainder, without assuming global flux integrability.
-/
theorem lintegral_flux_norm_eq_tsum_dyadic_bands
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {n : ℕ}
    (p : PParabolic.Exponent) (w : α → ℝ)
    (hw : AEStronglyMeasurable w μ)
    (hnw : ∀ᵐ y ∂μ, 0 ≤ w y)
    (g : α → PParabolic.HilbertVec n)
    (hz : ∀ᵐ y ∂μ, w y = 0 → g y = 0)
    (k₀ : ℝ) (hk₀ : 0 < k₀) :
    (∫⁻ y, ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) =
      ∑' j : ℤ, ∫⁻ y in
        {y | k₀ * (2:ℝ)^j < w y ∧ w y ≤ 2 * (k₀ * (2:ℝ)^j)},
        ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ := by
  let band : ℤ → Set α := fun j =>
    {y | k₀ * (2:ℝ)^j < w y ∧ w y ≤ 2 * (k₀ * (2:ℝ)^j)}
  let flux : α → ℝ≥0∞ := fun y => ENNReal.ofReal (‖g y‖ ^ (p.val - 1))
  have hband (j : ℤ) : NullMeasurableSet (band j) μ := by
    exact (nullMeasurableSet_lt aemeasurable_const hw.aemeasurable).inter
      (nullMeasurableSet_le hw.aemeasurable aemeasurable_const)
  have hdisjoint : Pairwise (AEDisjoint μ on band) := by
    exact (PParabolic.Regularity.Internal.Necessity.forced_dyadic_bands_disjoint
      w k₀ hk₀).mono fun _ _ h => h.aedisjoint
  have hbands :
      (∫⁻ y in {y | 0 < w y}, flux y ∂μ) =
        ∑' j : ℤ, ∫⁻ y in band j, flux y ∂μ := by
    have h := lintegral_iUnion₀ hband hdisjoint flux
    rw [← PParabolic.Regularity.Internal.Necessity.forced_dyadic_band_cover w k₀ hk₀] at h
    exact h
  have hpositive :
      flux =ᵐ[μ] ({y | 0 < w y}.indicator flux) := by
    filter_upwards [hnw, hz] with y hyw hzero
    by_cases hy : 0 < w y
    · simp [flux, hy]
    · have hy0 : w y = 0 := le_antisymm (le_of_not_gt hy) hyw
      have hg0 : g y = 0 := hzero hy0
      simp [flux, hy, hg0, Real.zero_rpow (sub_pos.mpr p.one_lt).ne']
  have hwhole :
      (∫⁻ y, flux y ∂μ) = ∫⁻ y in {y | 0 < w y}, flux y ∂μ := by
    calc
      (∫⁻ y, flux y ∂μ) = ∫⁻ y, ({y | 0 < w y}.indicator flux) y ∂μ :=
        lintegral_congr_ae hpositive
      _ = ∫⁻ y in {y | 0 < w y}, flux y ∂μ :=
        lintegral_indicator₀
          (nullMeasurableSet_lt aemeasurable_const hw.aemeasurable) flux
  calc
    (∫⁻ y, ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) =
        ∫⁻ y, flux y ∂μ := by rfl
    _ = ∫⁻ y in {y | 0 < w y}, flux y ∂μ := hwhole
    _ = ∑' j : ℤ, ∫⁻ y in band j, flux y ∂μ := hbands
    _ = ∑' j : ℤ, ∫⁻ y in
        {y | k₀ * (2:ℝ)^j < w y ∧ w y ≤ 2 * (k₀ * (2:ℝ)^j)},
        ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ := by
      simp [band, flux]

private theorem forcedDifference_ofReal_geometric_series
    (c r q : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hs : HasSum (fun j : ℕ => r ^ j) q) :
    ∑' j : ℕ, ENNReal.ofReal (c * r ^ j) = ENNReal.ofReal (c * q) := by
  calc
    ∑' j : ℕ, ENNReal.ofReal (c * r ^ j) =
        ∑' j : ℕ, ENNReal.ofReal c * ENNReal.ofReal (r ^ j) := by
      congr 1
      funext j
      rw [ENNReal.ofReal_mul hc]
    _ = ENNReal.ofReal c * ∑' j : ℕ, ENNReal.ofReal (r ^ j) :=
      ENNReal.tsum_mul_left
    _ = ENNReal.ofReal c * ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg hr _) hs.summable,
        hs.tsum_eq]
    _ = ENNReal.ofReal (c * q) := (ENNReal.ofReal_mul hc).symm

/-- (manuscript, `app:forced-difference-proof`) (manuscript, `nec:app:forced-difference-proof`). In
the positive finite-mass branch, split the ENNReal band sum at its optimized height. The
geometric tails give a finite full flux integral first; only then is real integrability used to
apply the real-valued dyadic estimate. -/
private theorem forcedDifference_positive_mass_flux_bound_aux
    {α : Type*} [MeasurableSpace α] {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (μ : Measure α) (w : α → ℝ)
    (hw : AEStronglyMeasurable w μ)
    (hnw : ∀ᵐ y ∂μ, 0 ≤ w y)
    (g : α → PParabolic.HilbertVec n)
    (hg : AEStronglyMeasurable g μ)
    (hz : ∀ᵐ y ∂μ, w y = 0 → g y = 0)
    (L H M D : ℝ) (hL : 0 < L) (hH : 0 < H)
    (hM : 0 < M) (hD : 0 < D)
    (hbands : ∀ k : ℝ, 0 < k →
      Integrable (fun y => ‖g y‖ ^ (p.val - 1))
        (μ.restrict {y | k < w y ∧ w y ≤ 2 * k}) ∧
      (∫ y in {y | k < w y ∧ w y ≤ 2 * k},
        ‖g y‖ ^ (p.val - 1) ∂μ) ≤
        L * M * D ^ (1 / p.val) * k ^ ((p.val - 2) / p.val) ∧
      (∫ y in {y | k < w y ∧ w y ≤ 2 * k},
        ‖g y‖ ^ (p.val - 1) ∂μ) ≤
        H * M ^ (1 + 1 / (n : ℝ)) * k ^ (-1 / (n : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      (∫⁻ y, ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) ≤
        ENNReal.ofReal (C * D ^ (1 / ((n : ℝ) * (p.val - 2) + p.val)) *
          M ^ (1 + (p.val - 2) / ((n : ℝ) * (p.val - 2) + p.val))) ∧
      Integrable (fun y => ‖g y‖ ^ (p.val - 1)) μ ∧
      (∫ y, ‖g y‖ ^ (p.val - 1) ∂μ) ≤
        C * D ^ (1 / ((n : ℝ) * (p.val - 2) + p.val)) *
          M ^ (1 + (p.val - 2) / ((n : ℝ) * (p.val - 2) + p.val)) := by
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let k0 : ℝ := M ^ (p.val / lam) * D ^ (-(n : ℝ) / lam)
  let a : ℝ := (p.val - 2) / p.val
  let b : ℝ := 1 / (n : ℝ)
  let r1 : ℝ := (2 : ℝ) ^ (-a)
  let r2 : ℝ := (2 : ℝ) ^ (-b)
  let common : ℝ := D ^ (1 / lam) * M ^ (1 + (p.val - 2) / lam)
  let lowCoeff : ℝ := L * M * D ^ (1 / p.val) * k0 ^ a
  let highCoeff : ℝ := H * M ^ (1 + b) * k0 ^ (-b)
  let C : ℝ := H * (1 - r2)⁻¹ + L * (1 - r1)⁻¹
  have htail := PParabolic.Regularity.Internal.Necessity.forced_flux_geometric_tails
    n hn p hp
  rcases htail with ⟨_ha, _hb, hr1, hr1lt, hr2, hr2lt, hs1, hs2⟩
  have hscale := PParabolic.Regularity.Internal.Necessity.forced_flux_splitting_scale
    n hn p hp D M hD hM
  rcases hscale with ⟨_hlam, hk0, hscaleLow, hscaleHigh⟩
  have hlowCoeff : 0 ≤ lowCoeff := by
    dsimp [lowCoeff]
    positivity
  have hhighCoeff : 0 ≤ highCoeff := by
    dsimp [highCoeff]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos
      (mul_pos hH (inv_pos.mpr (sub_pos.mpr hr2lt)))
      (mul_pos hL (inv_pos.mpr (sub_pos.mpr hr1lt)))
  have hscaleLow' : M * D ^ (1 / p.val) * k0 ^ a = common := by
    simpa [a, common, k0, lam] using hscaleLow
  have hscaleHigh' : M ^ (1 + b) * k0 ^ (-b) = common := by
    simpa [b, common, k0, lam, neg_div] using hscaleHigh
  have hlowScale : lowCoeff = L * common := by
    dsimp [lowCoeff]
    calc
      L * M * D ^ (1 / p.val) * k0 ^ a =
          L * (M * D ^ (1 / p.val) * k0 ^ a) := by ring
      _ = L * common := by rw [hscaleLow']
  have hhighScale : highCoeff = H * common := by
    dsimp [highCoeff]
    calc
      H * M ^ (1 + b) * k0 ^ (-b) = H * (M ^ (1 + b) * k0 ^ (-b)) := by ring
      _ = H * common := by rw [hscaleHigh']
  have hfluxSM : AEStronglyMeasurable
      (fun y => ‖g y‖ ^ (p.val - 1)) μ := by
    apply (Real.continuous_rpow_const (by linarith [hp] : 0 ≤ p.val - 1))
      |>.comp_aestronglyMeasurable
    exact hg.norm
  have hfluxMeas : AEMeasurable
      (fun y => ENNReal.ofReal (‖g y‖ ^ (p.val - 1))) μ :=
    hfluxSM.aemeasurable.ennreal_ofReal
  have hfluxNonneg (y : α) : 0 ≤ ‖g y‖ ^ (p.val - 1) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hbandLowENN (k : ℝ) (hk : 0 < k) :
      (∫⁻ y in {y | k < w y ∧ w y ≤ 2 * k},
        ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) ≤
        ENNReal.ofReal (L * M * D ^ (1 / p.val) * k ^ a) := by
    obtain ⟨hbi, hbound, _⟩ := hbands k hk
    calc
      _ = ENNReal.ofReal
          (∫ y in {y | k < w y ∧ w y ≤ 2 * k},
            ‖g y‖ ^ (p.val - 1) ∂μ) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal hbi
          (ae_of_all _ fun y => hfluxNonneg y)
      _ ≤ ENNReal.ofReal (L * M * D ^ (1 / p.val) * k ^ a) :=
        ENNReal.ofReal_le_ofReal hbound
  have hbandHighENN (k : ℝ) (hk : 0 < k) :
      (∫⁻ y in {y | k < w y ∧ w y ≤ 2 * k},
        ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) ≤
        ENNReal.ofReal (H * M ^ (1 + b) * k ^ (-b)) := by
    obtain ⟨hbi, _, hbound⟩ := hbands k hk
    calc
      _ = ENNReal.ofReal
          (∫ y in {y | k < w y ∧ w y ≤ 2 * k},
            ‖g y‖ ^ (p.val - 1) ∂μ) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal hbi
          (ae_of_all _ fun y => hfluxNonneg y)
      _ ≤ ENNReal.ofReal (H * M ^ (1 + b) * k ^ (-b)) := by
        simpa only [b, neg_div] using ENNReal.ofReal_le_ofReal hbound
  have hposBand (j : ℕ) :
      (∫⁻ y in {y | k0 * (2 : ℝ) ^ (j : ℤ) < w y ∧
          w y ≤ 2 * (k0 * (2 : ℝ) ^ (j : ℤ))},
        ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) ≤
        ENNReal.ofReal (highCoeff * r2 ^ j) := by
    have hk : 0 < k0 * (2 : ℝ) ^ (j : ℤ) :=
      mul_pos hk0 (zpow_pos (by norm_num) _)
    have h := hbandHighENN (k0 * (2 : ℝ) ^ (j : ℤ)) hk
    have hpowers := PParabolic.Regularity.Internal.Necessity.forced_dyadic_height_powers
      k0 b hk0 j
    rw [hpowers.1] at h
    have heq : H * M ^ (1 + b) * (k0 ^ (-b) * r2 ^ j) = highCoeff * r2 ^ j := by
      dsimp [highCoeff, r2]
      ring
    rw [heq] at h
    exact h
  have hnegBand (j : ℕ) :
      (∫⁻ y in {y | k0 * (2 : ℝ) ^ (-((j : ℤ) + 1)) < w y ∧
          w y ≤ 2 * (k0 * (2 : ℝ) ^ (-((j : ℤ) + 1)))},
        ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) ≤
        ENNReal.ofReal (lowCoeff * r1 ^ j) := by
    have hk : 0 < k0 * (2 : ℝ) ^ (-((j : ℤ) + 1)) :=
      mul_pos hk0 (zpow_pos (by norm_num) _)
    have h := hbandLowENN (k0 * (2 : ℝ) ^ (-((j : ℤ) + 1))) hk
    have hpowers := PParabolic.Regularity.Internal.Necessity.forced_dyadic_height_powers
      k0 a hk0 j
    rw [hpowers.2] at h
    have hpow : r1 ^ (j + 1) ≤ r1 ^ j :=
      pow_le_pow_of_le_one hr1.le hr1lt.le (Nat.le_succ j)
    have hcoeff :
        L * M * D ^ (1 / p.val) * (k0 ^ a * r1 ^ (j + 1)) =
          lowCoeff * r1 ^ (j + 1) := by
      dsimp [lowCoeff]
      ring
    rw [hcoeff] at h
    have hmul : lowCoeff * r1 ^ (j + 1) ≤ lowCoeff * r1 ^ j :=
      mul_le_mul_of_nonneg_left hpow hlowCoeff
    exact h.trans (ENNReal.ofReal_le_ofReal hmul)
  have hnatBand (j : ℕ) :
      (∫⁻ y in {y | k0 * (2 : ℝ) ^ (j : ℤ) < w y ∧
          w y ≤ 2 * (k0 * (2 : ℝ) ^ (j : ℤ))},
        ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) +
        (∫⁻ y in {y | k0 * (2 : ℝ) ^ (-((j : ℤ) + 1)) < w y ∧
          w y ≤ 2 * (k0 * (2 : ℝ) ^ (-((j : ℤ) + 1)))},
        ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) ≤
        ENNReal.ofReal (highCoeff * r2 ^ j) +
          ENNReal.ofReal (lowCoeff * r1 ^ j) :=
    add_le_add (hposBand j) (hnegBand j)
  have hsumBound :
      (∑' j : ℤ, ∫⁻ y in {y | k0 * (2 : ℝ) ^ j < w y ∧
          w y ≤ 2 * (k0 * (2 : ℝ) ^ j)},
        ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) ≤
        ENNReal.ofReal
          (highCoeff * (1 - r2)⁻¹ + lowCoeff * (1 - r1)⁻¹) := by
    let bands : ℤ → ℝ≥0∞ := fun j =>
      ∫⁻ y in {y | k0 * (2 : ℝ) ^ j < w y ∧
        w y ≤ 2 * (k0 * (2 : ℝ) ^ j)},
        ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ
    have hsplit := tsum_nat_add_neg_add_one (ENNReal.summable (f := bands))
    calc
      ∑' j : ℤ, bands j =
          ∑' j : ℕ, (bands (j : ℤ) + bands (-((j : ℤ) + 1))) := hsplit.symm
      _ ≤ ∑' j : ℕ,
          (ENNReal.ofReal (highCoeff * r2 ^ j) +
            ENNReal.ofReal (lowCoeff * r1 ^ j)) :=
        ENNReal.tsum_le_tsum hnatBand
      _ = ENNReal.ofReal (highCoeff * (1 - r2)⁻¹) +
          ENNReal.ofReal (lowCoeff * (1 - r1)⁻¹) := by
        rw [ENNReal.tsum_add,
          forcedDifference_ofReal_geometric_series highCoeff r2 (1 - r2)⁻¹
            hhighCoeff hr2.le hs2,
          forcedDifference_ofReal_geometric_series lowCoeff r1 (1 - r1)⁻¹
            hlowCoeff hr1.le hs1]
      _ = ENNReal.ofReal
          (highCoeff * (1 - r2)⁻¹ + lowCoeff * (1 - r1)⁻¹) := by
        exact (ENNReal.ofReal_add
          (mul_nonneg hhighCoeff (inv_nonneg.mpr (sub_nonneg.mpr hr2lt.le)))
          (mul_nonneg hlowCoeff (inv_nonneg.mpr (sub_nonneg.mpr hr1lt.le)))).symm
  have hsumEquality := lintegral_flux_norm_eq_tsum_dyadic_bands
    μ p w hw hnw g hz k0 hk0
  have hlintegralBound :
      (∫⁻ y, ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) ≤
        ENNReal.ofReal (C * common) := by
    calc
      _ = ∑' j : ℤ, ∫⁻ y in {y | k0 * (2 : ℝ) ^ j < w y ∧
          w y ≤ 2 * (k0 * (2 : ℝ) ^ j)},
            ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ := hsumEquality
      _ ≤ ENNReal.ofReal
          (highCoeff * (1 - r2)⁻¹ + lowCoeff * (1 - r1)⁻¹) := hsumBound
      _ = ENNReal.ofReal (C * common) := by
        congr 1
        calc
          highCoeff * (1 - r2)⁻¹ + lowCoeff * (1 - r1)⁻¹ =
              H * common * (1 - r2)⁻¹ + L * common * (1 - r1)⁻¹ := by
            rw [hhighScale, hlowScale]
          _ = C * common := by
            dsimp [C]
            ring
  have hlintegralFinite :
      (∫⁻ y, ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) < ⊤ :=
    hlintegralBound.trans_lt ENNReal.ofReal_lt_top
  have hfluxIntegrable : Integrable (fun y => ‖g y‖ ^ (p.val - 1)) μ := by
    have htoReal := integrable_toReal_of_lintegral_ne_top hfluxMeas
      hlintegralFinite.ne
    apply htoReal.congr
    exact ae_of_all μ fun y =>
      ENNReal.toReal_ofReal (hfluxNonneg y)
  have hrealBound := PParabolic.Regularity.Internal.Necessity.forced_dyadic_integral_bound
    μ n hn p hp w hw hnw g hfluxIntegrable hz L H M D k0 hL.le hH.le hM hD hk0
    (fun k hk => (hbands k hk).2.1)
    (fun k hk => (hbands k hk).2.2)
  have hshape : C * common =
      C * D ^ (1 / ((n : ℝ) * (p.val - 2) + p.val)) *
        M ^ (1 + (p.val - 2) / ((n : ℝ) * (p.val - 2) + p.val)) := by
    dsimp [common, lam]
    ring
  refine ⟨C, hC, ?_, hfluxIntegrable, ?_⟩
  · rw [← hshape]
    exact hlintegralBound
  · calc
      (∫ y, ‖g y‖ ^ (p.val - 1) ∂μ) ≤
          highCoeff * (1 - r2)⁻¹ + lowCoeff * (1 - r1)⁻¹ := by
        simpa only [highCoeff, lowCoeff, b, a, k0, neg_div] using hrealBound
      _ = C * common := by
        rw [hhighScale, hlowScale]
        dsimp [C]
        ring
      _ = C * D ^ (1 / ((n : ℝ) * (p.val - 2) + p.val)) *
          M ^ (1 + (p.val - 2) / ((n : ℝ) * (p.val - 2) + p.val)) := hshape

/-- (manuscript, `app:forced-difference-proof`) (manuscript, `nec:app:forced-difference-proof`). The
positive finite-mass flux bound, with a constant chosen before the measure and data. -/
theorem integral_flux_norm_le_of_dyadic_band_bounds
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (L H : ℝ) (hL : 0 < L) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ)
    (_hw : AEStronglyMeasurable w μ)
    (_hnw : ∀ᵐ y ∂μ, 0 ≤ w y)
    (g : α → PParabolic.HilbertVec n)
    (_hg : AEStronglyMeasurable g μ)
    (_hz : ∀ᵐ y ∂μ, w y = 0 → g y = 0)
    (M D : ℝ)
    (_hM : 0 < M) (_hD : 0 < D)
    (_hbands : ∀ k : ℝ, 0 < k →
      Integrable (fun y => ‖g y‖ ^ (p.val - 1))
        (μ.restrict {y | k < w y ∧ w y ≤ 2 * k}) ∧
      (∫ y in {y | k < w y ∧ w y ≤ 2 * k},
        ‖g y‖ ^ (p.val - 1) ∂μ) ≤
        L * M * D ^ (1 / p.val) * k ^ ((p.val - 2) / p.val) ∧
      (∫ y in {y | k < w y ∧ w y ≤ 2 * k},
        ‖g y‖ ^ (p.val - 1) ∂μ) ≤
        H * M ^ (1 + 1 / (n : ℝ)) * k ^ (-1 / (n : ℝ))),
      (∫⁻ y, ENNReal.ofReal (‖g y‖ ^ (p.val - 1)) ∂μ) ≤
        ENNReal.ofReal (C * D ^ (1 / ((n : ℝ) * (p.val - 2) + p.val)) *
          M ^ (1 + (p.val - 2) / ((n : ℝ) * (p.val - 2) + p.val))) ∧
      Integrable (fun y => ‖g y‖ ^ (p.val - 1)) μ ∧
      (∫ y, ‖g y‖ ^ (p.val - 1) ∂μ) ≤
        C * D ^ (1 / ((n : ℝ) * (p.val - 2) + p.val)) *
          M ^ (1 + (p.val - 2) / ((n : ℝ) * (p.val - 2) + p.val)) := by
  obtain ⟨C, hC, hbound⟩ :=
    PParabolic.Regularity.Internal.Necessity.exists_forced_dyadic_flux_constant
      n hn p hp L H hL hH
  refine ⟨C, hC, ?_⟩
  intro α _ μ w hw hnw g hg hz M D hM hD hbands
  obtain ⟨_, _, _, hi, _⟩ := forcedDifference_positive_mass_flux_bound_aux
    hn p hp μ w hw hnw g hg hz L H M D hL hH hM hD hbands
  have hr := hbound μ w hw hnw g hi hz M D hM hD
    (fun k hk => (hbands k hk).2.1)
    (fun k hk => (hbands k hk).2.2)
  refine ⟨?_, hi, hr⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg (g y)) _)]
  exact ENNReal.ofReal_le_ofReal hr

/-- (manuscript, `app:forced-difference-proof`) (manuscript, `nec:app:forced-difference-proof`).
Restricting to `{k < w}` gives a finite measure carrier from the low distribution estimate. The
cap at `4*k` contains the band `{k < w ≤ 2*k}`, including its closed upper endpoint. -/
theorem integral_flux_norm_on_band_le
    {α : Type*} [MeasurableSpace α] {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : 2 < p.val) (μ : Measure α) (w : α → ℝ)
    (g : α → PParabolic.HilbertVec n)
    (hw : AEStronglyMeasurable w μ)
    (henergy : Integrable (fun y => ‖g y‖ ^ p.val) μ)
    (M T H : ℝ) (hM : 0 < M) (hT : 0 < T) (hH : 0 < H)
    (hcap : ∀ r : ℝ, 0 < r →
      (∫⁻ y, if 0 < w y ∧ w y < r then
        ENNReal.ofReal (‖g y‖ ^ p.val) else 0 ∂μ) ≤
        ENNReal.ofReal ((2:ℝ) ^ (p.val - 2) * r * M))
    (hlow : ∀ k : ℝ, 0 < k →
      μ {y | k < w y} ≤ ENNReal.ofReal (T * M / k))
    (hhigh : ∀ k : ℝ, 0 < k →
      μ {y | k < w y} ≤ ENNReal.ofReal
        (H * M ^ (1 + p.val / (n:ℝ)) *
          k ^ (-(p.val - 1 + p.val / (n:ℝ)))))
    (k : ℝ) (hk : 0 < k) :
    Integrable (fun y => ‖g y‖ ^ (p.val - 1))
        (μ.restrict {y | k < w y ∧ w y ≤ 2*k}) ∧
      (∫ y, ‖g y‖ ^ (p.val - 1)
        ∂(μ.restrict {y | k < w y ∧ w y ≤ 2*k})) ≤
        ((2:ℝ) ^ (p.val - 2) * (4*k) * M) ^ ((p.val - 1) / p.val) *
          (T * M / k) ^ (1 / p.val) ∧
      (∫ y, ‖g y‖ ^ (p.val - 1)
        ∂(μ.restrict {y | k < w y ∧ w y ≤ 2*k})) ≤
        ((2:ℝ) ^ (p.val - 2) * (4*k) * M) ^ ((p.val - 1) / p.val) *
          (H * M ^ (1 + p.val / (n:ℝ)) *
            k ^ (-(p.val - 1 + p.val / (n:ℝ)))) ^ (1 / p.val) := by
  let band : Set α := {y | k < w y ∧ w y ≤ 2*k}
  let cap : Set α := {y | 0 < w y ∧ w y < 4*k}
  let gpow : α → ℝ := fun y => ‖g y‖ ^ p.val
  let capFun : α → ℝ := fun y => if y ∈ cap then gpow y else 0
  let μband : Measure α := μ.restrict band
  have hband_le : band ⊆ {y | k < w y} := fun _ hy => hy.1
  have hlevel_finite : μ {y | k < w y} < ⊤ := by
    exact (hlow k hk).trans_lt ENNReal.ofReal_lt_top
  have hband_finite : μ band < ⊤ := by
    calc
      μ band ≤ μ {y | k < w y} := measure_mono hband_le
      _ ≤ ENNReal.ofReal (T * M / k) := hlow k hk
      _ < ⊤ := ENNReal.ofReal_lt_top
  let : IsFiniteMeasure μband :=
    ⟨by simpa only [μband, Measure.restrict_apply_univ] using hband_finite⟩
  have hcapNull : NullMeasurableSet cap μ := by
    apply (nullMeasurableSet_lt aemeasurable_const hw.aemeasurable).inter
    exact nullMeasurableSet_lt hw.aemeasurable aemeasurable_const
  have hcapInt : Integrable capFun μ := by
    have hh := henergy.indicator₀ hcapNull
    have heq : cap.indicator gpow = capFun := by
      funext y
      exact Set.indicator_apply _ _ _
    rwa [heq] at hh
  have hcapNonneg : 0 ≤ᵐ[μ] capFun := ae_of_all _ (fun y => by
    by_cases hy : y ∈ cap
    · simp [capFun, hy, gpow]
      positivity
    · simp [capFun, hy])
  have hcapOfReal : ENNReal.ofReal (∫ y, capFun y ∂μ) =
      ∫⁻ y, if y ∈ cap then ENNReal.ofReal (gpow y) else 0 ∂μ := by
    calc
      ENNReal.ofReal (∫ y, capFun y ∂μ) =
          ∫⁻ y, ENNReal.ofReal (capFun y) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hcapInt hcapNonneg
      _ = ∫⁻ y, if y ∈ cap then ENNReal.ofReal (gpow y) else 0 ∂μ := by
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ cap <;> simp [capFun, hy]
  have hcap_subset : band ⊆ cap := by
    intro y hy
    refine ⟨lt_trans hk hy.1, ?_⟩
    linarith [hy.2, hk]
  have hcap_energy : (∫ y, gpow y ∂μband) ≤
      (2:ℝ) ^ (p.val - 2) * (4*k) * M := by
    have hcapENN : (∫⁻ y, if y ∈ cap then ENNReal.ofReal (gpow y) else 0 ∂μ) ≤
        ENNReal.ofReal ((2:ℝ) ^ (p.val - 2) * (4*k) * M) := by
      simpa [cap, gpow] using hcap (4*k) (by positivity)
    have hcapENN' : ENNReal.ofReal (∫ y, capFun y ∂μ) ≤
        ENNReal.ofReal ((2:ℝ) ^ (p.val - 2) * (4*k) * M) := by
      simpa only [hcapOfReal] using hcapENN
    have hcapReal : (∫ y, capFun y ∂μ) ≤
        (2:ℝ) ^ (p.val - 2) * (4*k) * M := by
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcapENN'
      rw [ENNReal.toReal_ofReal (integral_nonneg (fun y => by
        by_cases hy : y ∈ cap
        · simp [capFun, hy, gpow]
          positivity
        · simp [capFun, hy])),
        ENNReal.toReal_ofReal (by positivity)] at hreal
      exact hreal
    have heq : gpow =ᵐ[μband] (fun y => if y ∈ cap then gpow y else 0) := by
      filter_upwards [ae_restrict_mem₀ (show NullMeasurableSet band μ from
        (nullMeasurableSet_lt aemeasurable_const hw.aemeasurable).inter
          (nullMeasurableSet_le hw.aemeasurable aemeasurable_const))] with y hy
      change k < w y ∧ w y ≤ 2*k at hy
      have hpos : 0 < w y := lt_trans hk hy.1
      have hlt : w y < 4*k := by linarith [hy.2]
      simp [gpow, cap, hpos, hlt]
    rw [integral_congr_ae heq]
    calc
      (∫ y, (if y ∈ cap then gpow y else 0) ∂μband) ≤
          ∫ y, (if y ∈ cap then gpow y else 0) ∂μ :=
        integral_mono_measure Measure.restrict_le_self
          (ae_of_all _ (fun y => by
            by_cases hy : y ∈ cap
            · simp [hy, gpow]
              positivity
            · simp [hy]))
          hcapInt
      _ ≤ (2:ℝ) ^ (p.val - 2) * (4*k) * M := by
        simpa only [capFun, gpow] using hcapReal
  have hmass_low : μband.real univ ≤ T * M / k := by
    rw [show μband = μ.restrict band by rfl, measureReal_restrict_apply_univ]
    calc
      (μ band).toReal ≤ (μ {y | k < w y}).toReal :=
        ENNReal.toReal_mono hlevel_finite.ne (measure_mono hband_le)
      _ ≤ T * M / k := by
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlow k hk)).trans_eq
          (ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hT.le hM.le) hk.le))
  have hmass_high : μband.real univ ≤
      H * M ^ (1 + p.val / (n:ℝ)) *
        k ^ (-(p.val - 1 + p.val / (n:ℝ))) := by
    rw [show μband = μ.restrict band by rfl, measureReal_restrict_apply_univ]
    calc
      (μ band).toReal ≤ (μ {y | k < w y}).toReal :=
        ENNReal.toReal_mono hlevel_finite.ne (measure_mono hband_le)
      _ ≤ H * M ^ (1 + p.val / (n:ℝ)) *
          k ^ (-(p.val - 1 + p.val / (n:ℝ))) := by
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hhigh k hk)).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
  have hholder :=
    PParabolic.Regularity.Internal.Necessity.integral_gradient_flux_le_energy_measure
      μband p g (henergy.restrict)
  have hE_nonneg : 0 ≤ ∫ y, gpow y ∂μband :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hμ_nonneg : 0 ≤ μband.real univ := measureReal_nonneg
  have hp0 : 0 < p.val := by linarith
  have hα : 0 ≤ (p.val - 1) / p.val :=
    div_nonneg (sub_nonneg.mpr (by linarith)) hp0.le
  have hβ : 0 ≤ 1 / p.val := div_nonneg (by norm_num) hp0.le
  have hbase : 0 < (2:ℝ) ^ (p.val - 2) * (4*k) * M := by
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)) hM
  have hlowBase : 0 < T * M / k := div_pos (mul_pos hT hM) hk
  have hhighBase : 0 < H * M ^ (1 + p.val / (n:ℝ)) *
      k ^ (-(p.val - 1 + p.val / (n:ℝ))) := by
    have hn0 : 0 < (n:ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
    exact mul_pos (mul_pos hH (Real.rpow_pos_of_pos hM _))
      (Real.rpow_pos_of_pos hk _)
  refine ⟨hholder.1, ?_, ?_⟩
  · calc
      (∫ y, ‖g y‖ ^ (p.val - 1) ∂μband) ≤
          (∫ y, gpow y ∂μband) ^ ((p.val - 1) / p.val) *
            (μband.real univ) ^ (1 / p.val) := hholder.2
      _ ≤ ((2:ℝ) ^ (p.val - 2) * (4*k) * M) ^ ((p.val - 1) / p.val) *
            (T * M / k) ^ (1 / p.val) := by
        exact mul_le_mul
          (Real.rpow_le_rpow hE_nonneg hcap_energy hα)
          (Real.rpow_le_rpow hμ_nonneg hmass_low hβ)
          (Real.rpow_nonneg hμ_nonneg _) (Real.rpow_nonneg hbase.le _)
  · calc
      (∫ y, ‖g y‖ ^ (p.val - 1) ∂μband) ≤
          (∫ y, gpow y ∂μband) ^ ((p.val - 1) / p.val) *
            (μband.real univ) ^ (1 / p.val) := hholder.2
      _ ≤ ((2:ℝ) ^ (p.val - 2) * (4*k) * M) ^ ((p.val - 1) / p.val) *
            (H * M ^ (1 + p.val / (n:ℝ)) *
              k ^ (-(p.val - 1 + p.val / (n:ℝ)))) ^ (1 / p.val) := by
        exact mul_le_mul
          (Real.rpow_le_rpow hE_nonneg hcap_energy hα)
          (Real.rpow_le_rpow hμ_nonneg hmass_high hβ)
          (Real.rpow_nonneg hμ_nonneg _) (Real.rpow_nonneg hbase.le _)
end PParabolic.Regularity.Internal.Necessity
