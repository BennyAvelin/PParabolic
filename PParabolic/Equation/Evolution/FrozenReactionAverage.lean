/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
The scalar-cell continuity argument uses Mathlib's Bochner integral APIs
(Apache-2.0). -/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeCells
public import PParabolic.Analysis.BoundedSuperposition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Literal uniform-cell averages with the scalar state evaluated at the outer time.
-/

@[expose] public section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Evolution

variable {Y : Type*} [MeasurableSpace Y] {b T : ℝ}

/-- The original cell integral. The state is evaluated at `(y,t)`, never `(y,s)`. -/
def _root_.PParabolic.Equation.Internal.Evolution.frozenTimeAverage (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (x : Y × PParabolic.FunctionSpaces.Evolution.Time b T) : ℝ :=
  (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ * ∫ s,
    f x.1 s (z x) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN x.2).castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN x.2).succ)

private theorem integral_scalar_conditions
    {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
    {h M : ℝ} (hh : 0 < h) (hmass : ν.real univ = h) (g : A → ℝ → ℝ)
    (hm : ∀ r : ℚ, AEStronglyMeasurable (fun a => g a r) ν)
    (hg : ∀ᵐ a ∂ν, Continuous (g a) ∧ ∀ r, |g a r| ≤ M) :
    Continuous (fun r => h⁻¹ * ∫ a, g a r ∂ν) ∧
      ∀ r, |h⁻¹ * ∫ a, g a r ∂ν| ≤ M := by
  have hm' := PParabolic.Equation.Internal.Evolution.aestronglyMeasurable_all_scalar_of_rat ν g hm (hg.mono fun _ hx => hx.1)
  have hb (r : ℝ) : ∀ᵐ a ∂ν, ‖g a r‖ ≤ M :=
    hg.mono fun _ hx => hx.2 r
  constructor
  · exact continuous_const.mul (continuous_of_dominated hm' hb (integrable_const M)
      (hg.mono fun _ hx => hx.1))
  · intro r
    rw [abs_mul, abs_of_pos (inv_pos.mpr hh)]
    have hi := norm_integral_le_of_norm_le_const (hb r)
    rw [Real.norm_eq_abs, hmass] at hi
    calc
      _ ≤ h⁻¹ * (M * h) := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hh.le)
      _ = M := by field_simp

private theorem cell_scalar_conditions
    (μ : Measure Y) [IsFiniteMeasure μ] (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M) (k : Fin N) :
    (∀ r, AEStronglyMeasurable (fun y => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ *
      ∫ s, f y s r ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) μ) ∧
    ∀ᵐ y ∂μ, Continuous (fun r => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ *
      ∫ s, f y s r ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) ∧
      ∀ r, |(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ * ∫ s, f y s r ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)| ≤ M := by
  let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)
  let : IsFiniteMeasure ν := by dsimp [ν, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hle : μ.prod ν ≤ μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  constructor
  · intro r
    exact ((hm r).mono_measure hle).integral_prod_right'.const_mul _
  · have hsections : ∀ᵐ y ∂μ, ∀ r : ℚ,
        AEStronglyMeasurable (fun s => f y s r) ν :=
      ae_all_iff.mpr fun r => ((hm (r : ℝ)).mono_measure hle).prodMk_left
    filter_upwards [hsections, ae_ae_of_ae_prod (hg.filter_mono (ae_mono hle))]
      with y hy hgy
    exact integral_scalar_conditions ν (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN)
      (by rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ _ _ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hN k).le,
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]) (f y) hy hgy

/-- Assuming the section measurability (`hm`), continuity and bound (`hg`), and
raw-state measurability (`hz`), the average is jointly measurable. -/
private theorem aestronglyMeasurable_frozenTimeAverage
    (μ : Measure Y) [IsFiniteMeasure μ] (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    {z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (hz : AEStronglyMeasurable z (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    AEStronglyMeasurable (PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt hN f z) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  classical
  let a (k : Fin N) (x : Y × PParabolic.FunctionSpaces.Evolution.Time b T) (r : ℝ) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ * ∫ s, f x.1 s r ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)
  have ha (k : Fin N) : AEStronglyMeasurable (fun x => a k x (z x))
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
    obtain ⟨hs, hc⟩ := cell_scalar_conditions μ hbt hN f M hm hg k
    exact PParabolic.Analysis.Internal.aestronglyMeasurable_superposition
      (fun r => (hs r).comp_fst) ((quasiMeasurePreserving_fst.ae hc).mono fun _ hx => hx.1) hz
  have hsum := Finset.aestronglyMeasurable_sum Finset.univ (fun k _ =>
    (ha k).indicator ((PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_uniformCellIndex_fiber hbt hN k).preimage measurable_snd))
  convert hsum using 1
  funext x
  simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rfl

/-- Under the section measurability and common continuity and bound assumptions
(`hm`, `hg`), the average satisfies the original bound almost everywhere. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.ae_norm_frozenTimeAverage_le
    (μ : Measure Y) [IsFiniteMeasure μ] (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    (z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) :
    ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), ‖PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt hN f z x‖ ≤ |M| := by
  have hall : ∀ᵐ y ∂μ, ∀ k : Fin N, _ :=
    ae_all_iff.mpr fun k => (Wiener.Evolution.cell_scalar_conditions μ hbt hN f M hm hg k).2
  filter_upwards [quasiMeasurePreserving_fst.ae hall] with x hx
  exact ((hx (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN x.2)).2 (z x)).trans (le_abs_self M)

/-- Assuming section measurability (`hm`), continuity and boundedness (`hg`),
and raw-state measurability (`hz`), the average belongs to every `L^q`, including
the zero and infinite exponents. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.memLp_frozenTimeAverage
    (μ : Measure Y) [IsFiniteMeasure μ] (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    {z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (hz : AEStronglyMeasurable z (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (q : ℝ≥0∞) : MemLp (PParabolic.Equation.Internal.Evolution.frozenTimeAverage hbt hN f z) q (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
  MemLp.of_bound (Wiener.Evolution.aestronglyMeasurable_frozenTimeAverage μ hbt hN f M hm hg hz) |M|
    (PParabolic.Equation.Internal.Evolution.ae_norm_frozenTimeAverage_le μ hbt hN f M hm hg z)

/-- Assuming section measurability (`hm`), continuity and boundedness (`hg`),
and raw-state measurability (`hz`), the integrand with the state evaluated at
each point is integrable on the full triple product. The projection pulls back
the common almost-everywhere conditions before composition with the state. -/
private theorem integrable_frozen_integrand
    (μ : Measure Y) [IsFiniteMeasure μ]
    (f : Y → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (M : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (fun x : Y × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1 x.2 r)
      (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hg : ∀ᵐ x ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      Continuous (f x.1 x.2) ∧ ∀ r, |f x.1 x.2 r| ≤ M)
    {z : Y × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} (hz : AEStronglyMeasurable z (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) :
    Integrable (fun x : (Y × PParabolic.FunctionSpaces.Evolution.Time b T) × PParabolic.FunctionSpaces.Evolution.Time b T => f x.1.1 x.2 (z x.1))
      ((μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  have hp : QuasiMeasurePreserving
      (fun x : (Y × PParabolic.FunctionSpaces.Evolution.Time b T) × PParabolic.FunctionSpaces.Evolution.Time b T => (x.1.1, x.2))
      ((μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap
      (quasiMeasurePreserving_fst (μ := μ) (ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (Measure.QuasiMeasurePreserving.id (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
  have hg' := hp.ae hg
  apply (MemLp.of_bound (PParabolic.Analysis.Internal.aestronglyMeasurable_superposition
    (fun r => (hm r).comp_quasiMeasurePreserving hp)
    (hg'.mono fun _ hx => hx.1) hz.comp_fst) M
      (hg'.mono fun x hx => hx.2 (z x.1)) : MemLp _ 1 _).integrable le_rfl

end Wiener.Evolution
end
