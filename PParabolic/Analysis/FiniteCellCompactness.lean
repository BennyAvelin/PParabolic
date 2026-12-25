/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Compactness.Compact
namespace Wiener
end Wiener
namespace Wiener.FiniteCell
end Wiener.FiniteCell
namespace Wiener.FiniteCell.PositiveCell
end Wiener.FiniteCell.PositiveCell


/-!
Finite-cell averages of globally L¹-bounded families form a totally bounded
subset of L¹. Cells need positive finite mass, but need not form a partition.
This is only a finite-rank ingredient; no approximation estimate is asserted.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Wiener.FiniteCell

variable {α ι J : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The actual L¹ class of a measurable finite-mass cell indicator. -/
def _root_.PParabolic.Analysis.Internal.FiniteCell.indicatorLp (A : Set α) (hA : MeasurableSet A) (hfinite : μ A < ∞) :
    Lp ℝ 1 μ :=
  (memLp_indicator_const (μ := μ) 1 hA.nullMeasurableSet (1 : ℝ) (Or.inr hfinite.ne)).toLp
    (A.indicator fun _ => (1 : ℝ))

private theorem indicatorLp_ae (A : Set α) (hA : MeasurableSet A) (hfinite : μ A < ∞) :
    ⇑(PParabolic.Analysis.Internal.FiniteCell.indicatorLp A hA hfinite) =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) :=
  MemLp.coeFn_toLp _

/-- The literal finite linear combination of the actual indicator classes. -/
private def stepLp [Fintype ι] (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i))
    (hfinite : ∀ i, μ (A i) < ∞) (a : ι → ℝ) : Lp ℝ 1 μ :=
  ∑ i, a i • PParabolic.Analysis.Internal.FiniteCell.indicatorLp (A i) (hA i) (hfinite i)

/-- The whole representative is the literal sum, up to one global null set. -/
private theorem stepLp_ae [Fintype ι] (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i))
    (hfinite : ∀ i, μ (A i) < ∞) (a : ι → ℝ) :
    ⇑(stepLp A hA hfinite a) =ᵐ[μ]
      (fun x => ∑ i, a i * (A i).indicator (fun _ => (1 : ℝ)) x) := by
  classical
  have hsum (s : Finset ι) :
      ⇑(∑ i ∈ s, a i • PParabolic.Analysis.Internal.FiniteCell.indicatorLp (A i) (hA i) (hfinite i)) =ᵐ[μ]
        (fun x => ∑ i ∈ s, a i * (A i).indicator (fun _ => (1 : ℝ)) x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero _ _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (a i • PParabolic.Analysis.Internal.FiniteCell.indicatorLp (A i) (hA i) (hfinite i))
        (∑ j ∈ s, a j • PParabolic.Analysis.Internal.FiniteCell.indicatorLp (A j) (hA j) (hfinite j)),
        Lp.coeFn_smul (a i) (PParabolic.Analysis.Internal.FiniteCell.indicatorLp (A i) (hA i) (hfinite i)),
        indicatorLp_ae (A i) (hA i) (hfinite i), ih] with x hadd hsmul hind hrest
      simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hind, hrest]
  exact hsum Finset.univ

private theorem continuous_stepLp [Fintype ι] (A : ι → Set α)
    (hA : ∀ i, MeasurableSet (A i)) (hfinite : ∀ i, μ (A i) < ∞) :
    Continuous (stepLp A hA hfinite) := by
  classical
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

/-- A finite real coefficient box is compact, also for empty index types. -/
private theorem isCompact_coefficient_box [Fintype ι] (K : ℝ) :
    IsCompact {a : ι → ℝ | ∀ i, ‖a i‖ ≤ K} := by
  convert isCompact_pi_infinite (fun _ : ι => isCompact_closedBall (0 : ℝ) K) using 1
  ext a
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]

/-- A uniformly bounded coefficient family has a totally bounded range of
finite-rank step functions. -/
private theorem totallyBounded_range_stepLp [Fintype ι] (A : ι → Set α)
    (hA : ∀ i, MeasurableSet (A i)) (hfinite : ∀ i, μ (A i) < ∞)
    (a : J → ι → ℝ) {K : ℝ} (ha : ∀ j i, ‖a j i‖ ≤ K) :
    TotallyBounded (Set.range fun j => stepLp A hA hfinite (a j)) := by
  have hc := (isCompact_coefficient_box (ι := ι) K).image (continuous_stepLp A hA hfinite)
  apply hc.totallyBounded.subset
  rintro y ⟨j, rfl⟩
  exact ⟨a j, ha j, rfl⟩

/-- Geometric cell data; positivity and finite mass are part of the carrier. -/
structure _root_.PParabolic.Analysis.Internal.FiniteCell.PositiveCell (μ : Measure α) where
  carrier : Set α
  measurableSet : MeasurableSet carrier
  mass_pos : 0 < μ carrier
  mass_lt_top : μ carrier < ∞

/-- The real mass of a positive finite cell is positive. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.PositiveCell.toReal_mass_pos (c : PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) :
    0 < (μ c.carrier).toReal :=
  ENNReal.toReal_pos c.mass_pos.ne' c.mass_lt_top.ne

/-- The literal integral average on a positive finite-mass cell. -/
def _root_.PParabolic.Analysis.Internal.FiniteCell.cellAverage (c : PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) (f : Lp ℝ 1 μ) : ℝ :=
  (μ c.carrier).toReal⁻¹ * ∫ x in c.carrier, f x ∂μ

/-- L¹ membership supplies the required integrability on every cell. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.integrableOn_l1 (f : Lp ℝ 1 μ) (A : Set α) :
    IntegrableOn (fun x => f x) A μ :=
  (L1.integrable_coeFn f).integrableOn

/-- The coefficient estimate uses the global integral of the absolute value,
with no pointwise bound on the original representative. -/
private theorem abs_cellAverage_le_integral_abs (c : PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) (f : Lp ℝ 1 μ) :
    |PParabolic.Analysis.Internal.FiniteCell.cellAverage c f| ≤ (μ c.carrier).toReal⁻¹ * ∫ x, |f x| ∂μ := by
  have hfi : Integrable (fun x => |f x|) μ := (L1.integrable_coeFn f).abs
  have hbound : |∫ x in c.carrier, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    calc
      |∫ x in c.carrier, f x ∂μ| ≤ ∫ x in c.carrier, |f x| ∂μ :=
        by simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := μ.restrict c.carrier) (fun x => f x))
      _ ≤ ∫ x, |f x| ∂μ :=
        setIntegral_le_integral hfi (Filter.Eventually.of_forall (fun x => abs_nonneg (f x)))
  simpa only [PParabolic.Analysis.Internal.FiniteCell.cellAverage, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    using mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- The same estimate in the actual L¹ norm. -/
private theorem norm_cellAverage_le (c : PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) (f : Lp ℝ 1 μ) :
    ‖PParabolic.Analysis.Internal.FiniteCell.cellAverage c f‖ ≤ (μ c.carrier).toReal⁻¹ * ‖f‖ := by
  rw [L1.norm_eq_integral_norm]
  exact abs_cellAverage_le_integral_abs c f

/-- A single coefficient bound determined by the cells and B, before all functions.
The maximum handles even negative B and empty families without an extra premise. -/
private def coefficientBound [Fintype ι] (cells : ι → PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) (B : ℝ) : ℝ :=
  (∑ i, (μ (cells i).carrier).toReal⁻¹) * max B 0

private theorem norm_cellAverage_le_coefficientBound [Fintype ι]
    (cells : ι → PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) {B : ℝ} (f : Lp ℝ 1 μ) (hf : ‖f‖ ≤ B) (i : ι) :
    ‖PParabolic.Analysis.Internal.FiniteCell.cellAverage (cells i) f‖ ≤ coefficientBound cells B := by
  classical
  have hi : (μ (cells i).carrier).toReal⁻¹ ≤
      ∑ k, (μ (cells k).carrier).toReal⁻¹ :=
    Finset.single_le_sum (f := fun k => (μ (cells k).carrier).toReal⁻¹)
      (fun k _ => inv_nonneg.mpr ENNReal.toReal_nonneg) (Finset.mem_univ i)
  calc
    ‖PParabolic.Analysis.Internal.FiniteCell.cellAverage (cells i) f‖ ≤ (μ (cells i).carrier).toReal⁻¹ * ‖f‖ :=
      norm_cellAverage_le _ _
    _ ≤ (μ (cells i).carrier).toReal⁻¹ * max B 0 :=
      mul_le_mul_of_nonneg_left (hf.trans (le_max_left B 0))
        (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ ≤ coefficientBound cells B :=
      mul_le_mul_of_nonneg_right hi (le_max_right B 0)

/-- The actual finite-cell average, as a literal finite sum in L¹. -/
def _root_.PParabolic.Analysis.Internal.FiniteCell.averageLp [Fintype ι] (cells : ι → PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) (f : Lp ℝ 1 μ) : Lp ℝ 1 μ :=
  ∑ i, PParabolic.Analysis.Internal.FiniteCell.cellAverage (cells i) f •
    PParabolic.Analysis.Internal.FiniteCell.indicatorLp (cells i).carrier (cells i).measurableSet (cells i).mass_lt_top

/-- Whole-expression AE characterization of the finite-cell average. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.averageLp_ae [Fintype ι] (cells : ι → PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ) (f : Lp ℝ 1 μ) :
    ⇑(PParabolic.Analysis.Internal.FiniteCell.averageLp cells f) =ᵐ[μ] (fun x => ∑ i,
      ((μ (cells i).carrier).toReal⁻¹ * ∫ y in (cells i).carrier, f y ∂μ) *
        (cells i).carrier.indicator (fun _ => (1 : ℝ)) x) :=
  Wiener.FiniteCell.stepLp_ae (fun i => (cells i).carrier) (fun i => (cells i).measurableSet)
    (fun i => (cells i).mass_lt_top) (fun i => PParabolic.Analysis.Internal.FiniteCell.cellAverage (cells i) f)

/-- A globally L¹-bounded family has a totally bounded range of its cell
averages. -/
theorem _root_.PParabolic.Analysis.Internal.FiniteCell.totallyBounded_range_averageLp [Fintype ι] (cells : ι → PParabolic.Analysis.Internal.FiniteCell.PositiveCell μ)
    (f : J → Lp ℝ 1 μ) {B : ℝ} (hf : ∀ j, ‖f j‖ ≤ B) :
    TotallyBounded (Set.range fun j => PParabolic.Analysis.Internal.FiniteCell.averageLp cells (f j)) := by
  exact Wiener.FiniteCell.totallyBounded_range_stepLp (fun i => (cells i).carrier)
    (fun i => (cells i).measurableSet) (fun i => (cells i).mass_lt_top)
    (fun j i => PParabolic.Analysis.Internal.FiniteCell.cellAverage (cells i) (f j))
    (fun j i => Wiener.FiniteCell.norm_cellAverage_le_coefficientBound cells (f j) (hf j) i)

end Wiener.FiniteCell
