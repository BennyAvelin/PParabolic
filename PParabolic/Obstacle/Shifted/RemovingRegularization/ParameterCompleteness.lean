/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Obstacle.Shifted.RemovingRegularization.FluxError
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Obstacle

local notation "C24Parameter" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}

private theorem norm_le_of_sq_bound (A x e : ℝ) (hA : 0 ≤ A)
    (_hx : 0 ≤ x) (he : 0 ≤ e) (hsq : x ^ 2 ≤ A * e ^ 2) :
    x ≤ (A + 1) * e := by
  have hA' : A ≤ (A + 1) ^ 2 := by nlinarith
  have hsq' : x ^ 2 ≤ ((A + 1) * e) ^ 2 := by
    calc
      x ^ 2 ≤ A * e ^ 2 := hsq
      _ ≤ (A + 1) ^ 2 * e ^ 2 := mul_le_mul_of_nonneg_right hA' (sq_nonneg e)
      _ = ((A + 1) * e) ^ 2 := by ring
  have he' : 0 ≤ (A + 1) * e := mul_nonneg (by linarith) he
  nlinarith

private theorem c24_pair_distance_tendsto
    {ι α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (l : Filter ι) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (r : ι → ℝ) (e : ι → ι → ℝ) (F : ι → α)
    (hr : Tendsto r l (𝓝 0))
    (he0 : ∀ i j, 0 ≤ e i j)
    (heB : ∀ i j, e i j ≤ B * (r i + r j))
    (hAerr : ∀ i j, ‖F i - F j‖ ^ 2 ≤ A * (e i j) ^ 2) :
    Tendsto (fun ij : ι × ι => dist (F ij.1) (F ij.2)) (l ×ˢ l) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hA1 : 0 < A + 1 := by linarith
  have hB1 : 0 < B + 1 := by linarith
  have hsum_tendsto : Tendsto
      (fun ij : ι × ι => r ij.1 + r ij.2) (l ×ˢ l) (𝓝 0) := by
    simpa using (hr.comp tendsto_fst).add (hr.comp tendsto_snd)
  have hsmall := hsum_tendsto.eventually_lt_const
    (show 0 < ε / (2 * (A + 1) * (B + 1)) by positivity)
  filter_upwards [hsmall] with ij hsum
  have hdist : dist (F ij.1) (F ij.2) ≤ (A + 1) * e ij.1 ij.2 := by
    rw [dist_eq_norm]
    exact norm_le_of_sq_bound A _ _ hA (norm_nonneg _) (he0 _ _) (hAerr _ _)
  have hprod : B * (r ij.1 + r ij.2) ≤ ε / (2 * (A + 1)) := by
    calc
      B * (r ij.1 + r ij.2) ≤ B * (ε / (2 * (A + 1) * (B + 1))) :=
        mul_le_mul_of_nonneg_left hsum.le hB
      _ = (ε / (2 * (A + 1))) * (B / (B + 1)) := by field_simp
      _ ≤ ε / (2 * (A + 1)) := by
        have hratio : B / (B + 1) ≤ 1 := by
          rw [div_le_one hB1]
          linarith
        calc
          ε / (2 * (A + 1)) * (B / (B + 1)) ≤
              (ε / (2 * (A + 1))) * 1 :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = ε / (2 * (A + 1)) := by ring
  calc
    dist (dist (F ij.1) (F ij.2)) 0 = dist (F ij.1) (F ij.2) := by
      rw [Real.dist_eq]
      simp [abs_of_nonneg (dist_nonneg : 0 ≤ dist (F ij.1) (F ij.2))]
    _ ≤ (A + 1) * e ij.1 ij.2 := hdist
    _ ≤ (A + 1) * (B * (r ij.1 + r ij.2)) :=
      mul_le_mul_of_nonneg_left (heB _ _) (le_of_lt hA1)
    _ ≤ ε / 2 := by
      calc
        _ = (A + 1) * (B * (r ij.1 + r ij.2)) := rfl
        _ ≤ (A + 1) * (ε / (2 * (A + 1))) :=
          mul_le_mul_of_nonneg_left hprod (le_of_lt hA1)
        _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- A squared Cauchy estimate with the regularization error bound gives all-parameter
limits in uniform H and strong gradient Lp. The parameter filter is the full
neighborhood of zero restricted to admissible regularization values, so every
admissible sequence converging to zero converges to this same pair. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_parameter_family_filter_complete
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (C : ℝ) (hC : 0 ≤ C)
    (U : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (V : C24Parameter → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (R : C24Parameter → C24Parameter →
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (E : C24Parameter → C24Parameter →
      Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hE : ∀ δ σ, ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      E δ σ y = PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y ((R δ σ) y) -
        PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y ((R δ σ) y))
    (hC22 : ∀ δ σ,
      ‖U δ - U σ‖ ^ 2 + ‖V δ - V σ‖ ^ 2 ≤ C * ‖E δ σ‖ ^ 2) :
    (∀ δ σ,
      (∀ y, ‖PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y ((R δ σ) y) -
        PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y ((R δ σ) y)‖ ≤
          2 * (2 : ℝ) ^ (2 - p.val) *
            ((δ.val : ℝ) ^ (p.val - 1) + (σ.val : ℝ) ^ (p.val - 1))) ∧
      ‖E δ σ‖ ≤ 2 * (2 : ℝ) ^ (2 - p.val) *
        ((δ.val : ℝ) ^ (p.val - 1) + (σ.val : ℝ) ^ (p.val - 1)) *
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ ^ (1 / p.conjugate)) ∧
    (∀ δ σ,
      ‖U δ - U σ‖ ^ 2 + ‖V δ - V σ‖ ^ 2 ≤ C * ‖E δ σ‖ ^ 2) ∧
    ∃! z : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      Tendsto U (Filter.comap (Subtype.val : C24Parameter → NNReal)
        (nhdsWithin 0 (Set.Ioi (0 : NNReal)))) (𝓝 z.1) ∧
      Tendsto V (Filter.comap (Subtype.val : C24Parameter → NNReal)
        (nhdsWithin 0 (Set.Ioi (0 : NNReal)))) (𝓝 z.2) ∧
      ∀ δseq : ℕ → C24Parameter,
        Tendsto δseq atTop (Filter.comap (Subtype.val : C24Parameter → NNReal)
          (nhdsWithin 0 (Set.Ioi (0 : NNReal)))) →
        Tendsto (fun k => U (δseq k)) atTop (𝓝 z.1) ∧
        Tendsto (fun k => V (δseq k)) atTop (𝓝 z.2) := by
  let S := C24Parameter
  let L : Filter NNReal := nhdsWithin 0 (Set.Ioi (0 : NNReal))
  let l : Filter S := Filter.comap (Subtype.val : S → NNReal) L
  have hpos : Set.Ioi (0 : NNReal) ∈ L := self_mem_nhdsWithin
  have hlt : Set.Iio (1 : NNReal) ∈ L :=
    (eventually_lt_nhds (show (0 : NNReal) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hrange : Set.range (Subtype.val : S → NNReal) ∈ L := by
    apply Filter.mem_of_superset (inter_mem hpos hlt)
    intro x hx
    refine ⟨⟨x, hx.1, le_of_lt hx.2⟩, rfl⟩
  have hmap : Filter.map (Subtype.val : S → NNReal) l = L :=
    Filter.map_comap_of_mem hrange
  have hl : NeBot l := by
    apply (Filter.map_neBot_iff (f := (Subtype.val : S → NNReal))).mp
    rw [hmap]
    infer_instance
  have hval : Tendsto (Subtype.val : S → NNReal) l L := Filter.map_comap_le
  have hval0 : Tendsto (Subtype.val : S → NNReal) l (𝓝 (0 : NNReal)) :=
    hval.mono_right nhdsWithin_le_nhds
  have hvalReal : Tendsto (fun i : S => (i.val : ℝ)) l (𝓝 0) :=
    (continuous_subtype_val.tendsto (0 : NNReal)).comp hval0
  have hrpow : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hpow : Tendsto (fun i : S => (i.val : ℝ) ^ (p.val - 1)) l (𝓝 0) :=
    by
      have hpow' := ((Real.continuous_rpow_const hrpow.le).tendsto (0 : ℝ)).comp hvalReal
      change Tendsto (fun i : S => (i.val : ℝ) ^ (p.val - 1)) l
        (𝓝 ((0 : ℝ) ^ (p.val - 1))) at hpow'
      simpa only [Real.zero_rpow (ne_of_gt hrpow)] using hpow'
  let B : ℝ := 2 * (2 : ℝ) ^ (2 - p.val) *
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ ^ (1 / p.conjugate)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE0 : ∀ δ σ, 0 ≤ ‖E δ σ‖ := fun _ _ => norm_nonneg _
  have hB3 : ∀ δ σ,
      (∀ y, ‖PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y ((R δ σ) y) -
        PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y ((R δ σ) y)‖ ≤
          2 * (2 : ℝ) ^ (2 - p.val) *
            ((δ.val : ℝ) ^ (p.val - 1) + (σ.val : ℝ) ^ (p.val - 1))) ∧
      ‖E δ σ‖ ≤ 2 * (2 : ℝ) ^ (2 - p.val) *
        ((δ.val : ℝ) ^ (p.val - 1) + (σ.val : ℝ) ^ (p.val - 1)) *
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ ^ (1 / p.conjugate) := by
    intro δ σ
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_shifted_error_field_bound d hp (R δ σ) δ.val σ.val (E δ σ) (hE δ σ)
  have hEB3 : ∀ δ σ, ‖E δ σ‖ ≤ B *
      ((δ.val : ℝ) ^ (p.val - 1) + (σ.val : ℝ) ^ (p.val - 1)) := by
    intro δ σ
    have hh := hB3 δ σ
    calc
      ‖E δ σ‖ ≤ 2 * (2 : ℝ) ^ (2 - p.val) *
          ((δ.val : ℝ) ^ (p.val - 1) + (σ.val : ℝ) ^ (p.val - 1)) *
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ ^ (1 / p.conjugate) := hh.2
      _ = B * ((δ.val : ℝ) ^ (p.val - 1) + (σ.val : ℝ) ^ (p.val - 1)) := by
        dsimp [B]
        ring
  have hC22U : ∀ δ σ, ‖U δ - U σ‖ ^ 2 ≤ C * ‖E δ σ‖ ^ 2 := by
    intro δ σ
    exact (le_add_of_nonneg_right (sq_nonneg ‖V δ - V σ‖)).trans (hC22 δ σ)
  have hC22V : ∀ δ σ, ‖V δ - V σ‖ ^ 2 ≤ C * ‖E δ σ‖ ^ 2 := by
    intro δ σ
    exact (le_add_of_nonneg_left (sq_nonneg ‖U δ - U σ‖)).trans (hC22 δ σ)
  have hdistU : Tendsto (fun ij : S × S => dist (U ij.1) (U ij.2)) (l ×ˢ l) (𝓝 0) :=
    Wiener.Resolutivity.Obstacle.c24_pair_distance_tendsto l C B hC hB (fun i : S => (i.val : ℝ) ^ (p.val - 1))
      (fun i j => ‖E i j‖) U hpow hE0 hEB3 hC22U
  have hdistV : Tendsto (fun ij : S × S => dist (V ij.1) (V ij.2)) (l ×ˢ l) (𝓝 0) :=
    Wiener.Resolutivity.Obstacle.c24_pair_distance_tendsto l C B hC hB (fun i : S => (i.val : ℝ) ^ (p.val - 1))
      (fun i j => ‖E i j‖) V hpow hE0 hEB3 hC22V
  have hcU : Cauchy (Filter.map U l) := by
    apply cauchy_map_iff'.mpr
    rw [Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    exact hdistU
  have hcV : Cauchy (Filter.map V l) := by
    apply cauchy_map_iff'.mpr
    rw [Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    exact hdistV
  obtain ⟨Ulim, hUlim⟩ := cauchy_map_iff_exists_tendsto.mp hcU
  obtain ⟨Vlim, hVlim⟩ := cauchy_map_iff_exists_tendsto.mp hcV
  refine ⟨hB3, hC22, ⟨(Ulim, Vlim), ?_, ?_⟩⟩
  · refine ⟨hUlim, hVlim, ?_⟩
    intro δseq hδseq
    exact ⟨hUlim.comp hδseq, hVlim.comp hδseq⟩
  · intro z hz
    apply Prod.ext
    · exact tendsto_nhds_unique hz.1 hUlim
    · exact tendsto_nhds_unique hz.2.1 hVlim

end Wiener.Resolutivity.Obstacle
