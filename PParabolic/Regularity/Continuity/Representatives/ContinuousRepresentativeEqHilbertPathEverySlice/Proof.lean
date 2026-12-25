/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Degenerate.Necessity.ForcedFlux
public import PParabolic.Regularity.Degenerate.InteriorContinuity
public import PParabolic.Boundary.Necessity.GrowthShortTime
public import PParabolic.Boundary.Necessity.ForcedWaitingVanishing
public import PParabolic.Equation.API.WeakForcedSolution
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Proof module for `PParabolic.continuous_representative_eq_hpath_every_slice`. -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

private theorem b1_continuousRepresentative_slice_memLp
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) {b T : ℝ}
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (PParabolic.spaceTimeCylinder D b T))
    (M : ℝ) (_hM : 0 ≤ M)
    (hbound : ∀ z ∈ PParabolic.spaceTimeCylinder D b T, |V z| ≤ M)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    MemLp (fun x => V (x, t.val)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  have hslice : ContinuousOn (fun x => V (x, t.val)) D := by
    exact hV.comp (continuousOn_id.prodMk continuousOn_const) (by
      intro x hx
      exact ⟨hx, t.property⟩)
  apply MemLp.of_bound (hslice.aestronglyMeasurable hD.measurableSet) M
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  exact hbound (x, t.val) ⟨hx, t.property⟩

private noncomputable def b1_continuousRepresentative_sliceLp
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) {b T : ℝ}
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (PParabolic.spaceTimeCylinder D b T))
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ PParabolic.spaceTimeCylinder D b T, |V z| ≤ M)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.FunctionSpaces.ValueLp D :=
  (b1_continuousRepresentative_slice_memLp hD hbD V hV M hM hbound t).toLp
    (fun x => V (x, t.val))

private theorem b1_continuousRepresentative_sliceLp_continuous
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) {b T : ℝ}
    (_hbt : b < T) (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (PParabolic.spaceTimeCylinder D b T))
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ PParabolic.spaceTimeCylinder D b T, |V z| ≤ M) :
    Continuous (b1_continuousRepresentative_sliceLp hD hbD V hV M hM hbound) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  have hVtime (x : PParabolic.Space n) (hx : x ∈ D) :
      Continuous (fun s : PParabolic.FunctionSpaces.Evolution.Time b T => V (x, s.val)) := by
    apply hV.comp_continuous (continuous_const.prodMk continuous_subtype_val)
    intro s
    exact ⟨hx, s.property⟩
  apply continuous_iff_seqContinuous.mpr
  intro s t hst
  let f : ℕ → PParabolic.Space n → ℝ := fun k x => V (x, (s k).val)
  let g : PParabolic.Space n → ℝ := fun x => V (x, t.val)
  let c : PParabolic.Space n → ℝ := fun _ => M
  have hmemf (k : ℕ) : MemLp (f k) 2 μ := by
    exact b1_continuousRepresentative_slice_memLp hD hbD V hV M hM hbound (s k)
  have hmemg : MemLp g 2 μ :=
    b1_continuousRepresentative_slice_memLp hD hbD V hV M hM hbound t
  have hmemc : MemLp c 2 μ := memLp_const M
  have hdom : ∀ k, ∀ᵐ x ∂μ, ‖f k x‖ ≤ ‖c x‖ := by
    intro k
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    change ‖V (x, (s k).val)‖ ≤ ‖M‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM]
    exact hbound (x, (s k).val) ⟨hx, (s k).property⟩
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (g x)) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact (hVtime x hx).tendsto t |>.comp hst
  have hnorm : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
      (fun k => (hmemf k).aestronglyMeasurable) hmemg hmemc hdom hpoint
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (μ := μ) (p := (2 : ℝ≥0∞)) f hmemf g hmemg).2 hnorm
  change Tendsto (fun k =>
    (b1_continuousRepresentative_slice_memLp hD hbD V hV M hM hbound (s k)).toLp
      (fun x => V (x, (s k).val))) atTop
    (𝓝 ((b1_continuousRepresentative_slice_memLp hD hbD V hV M hM hbound t).toLp
      (fun x => V (x, t.val))))
  exact hLp

/-- continuous_representative_eq_hpath_every_slice`; (manuscript, `lem:forced-flux`). -/
theorem PParabolic.Internal.TierB.continuous_representative_eq_hpath_every_slice
    {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) (b T : ℝ) (hbt : b < T)
    (V : PParabolic.Space n × ℝ → ℝ)
    (hV : ContinuousOn V (PParabolic.spaceTimeCylinder D b T))
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ PParabolic.spaceTimeCylinder D b T, |V z| ≤ M)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (u.interior t : PParabolic.Space n → ℝ) := by
  let vPath := b1_continuousRepresentative_sliceLp hD hbD V hV M hM hbound
  have hvPath : Continuous vPath := by
    exact b1_continuousRepresentative_sliceLp_continuous hD hbD hbt V hV M hM hbound
  have hshareLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      vPath t = u.interior t := by
    filter_upwards [hshare] with t ht
    apply Lp.ext
    exact (b1_continuousRepresentative_slice_memLp hD hbD V hV M hM hbound t).coeFn_toLp.trans ht
  let : Measure.IsOpenPosMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Measure.IsOpenPosMeasure.comap (volume : Measure ℝ)
      isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hdense : Dense {t : PParabolic.FunctionSpaces.Evolution.Time b T | vPath t = u.interior t} :=
    Measure.dense_of_ae hshareLp
  have hpath : vPath = fun t => u.interior t :=
    Continuous.ext_on hdense hvPath u.continuous_interior (fun t ht => ht)
  intro t
  have hclass : vPath t = u.interior t := congrFun hpath t
  exact ((b1_continuousRepresentative_slice_memLp hD hbD V hV M hM hbound t).coeFn_toLp).symm.trans
    (EventuallyEq.of_eq (congrArg (fun f : PParabolic.FunctionSpaces.ValueLp D =>
      (f : PParabolic.Space n → ℝ)) hclass))

end
end
