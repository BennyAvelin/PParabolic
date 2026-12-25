/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SourceGraphLattice
public import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Analysis.Exponent
import Mathlib.Data.Set.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Defs
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimeRep
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimeLattice
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositiveGradient
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle




@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

namespace Wiener.Resolutivity.Obstacle

private theorem c18RestrictedMemLp {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (t : ℝ) :
    MemLp ((Set.Ioc 0 t).indicator (fun s : ℝ => u s)) p.q
      (PParabolic.FunctionSpaces.timeMeasure T) :=
  (Lp.memLp u).indicator measurableSet_Ioc.nullMeasurableSet

private noncomputable def c18RestrictedTest {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (t : ℝ) : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T :=
  (c18RestrictedMemLp hD u t).toLp
    ((Set.Ioc 0 t).indicator (fun s : ℝ => u s))

private theorem c18RestrictedTest_coe {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (t : ℝ) :
    (c18RestrictedTest hD u t : ℝ → PParabolic.MixedGraph p hD) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] (Set.Ioc 0 t).indicator (fun s : ℝ => u s) :=
  (c18RestrictedMemLp hD u t).coeFn_toLp

private theorem c18_time_minimum_value {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure T,
      (PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v s).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => min ((u s).val.snd x) ((v s).val.snd x) := by
  have htime := PParabolic.Obstacle.Internal.sourceTimeMinimum_characterization hn p hD T hT u v
  filter_upwards [htime] with s hs
  have hlat := (PParabolic.Obstacle.Internal.sourceMixedMinimum_characterization hn p hD (u s) (v s)).1
  have hclass := Lp.ext_iff.mp
    (congrArg (fun z : PParabolic.MixedGraph p hD => z.val.snd) hs)
  exact hclass.trans hlat

private theorem c18_time_maximum_value {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure T,
      (PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v s).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => max ((u s).val.snd x) ((v s).val.snd x) := by
  have htime := PParabolic.Obstacle.Internal.sourceTimeMaximum_characterization hn p hD T hT u v
  filter_upwards [htime] with s hs
  have hlat := (PParabolic.Obstacle.Internal.sourceMixedMaximum_characterization hn p hD (u s) (v s)).1
  have hclass := Lp.ext_iff.mp
    (congrArg (fun z : PParabolic.MixedGraph p hD => z.val.snd) hs)
  exact hclass.trans hlat

private theorem c18_splice_min_coe {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ} (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (t : ℝ) :
    (fun s : ℝ => (u - c18RestrictedTest hD
      (PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v)) t) s) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure T]
      fun s => if s ∈ Set.Ioc 0 t then
        PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v s else u s := by
  let d := PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v)
  let r := c18RestrictedTest hD d t
  have hsub : ((u - r : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) : ℝ → PParabolic.MixedGraph p hD) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] fun s => u s - r s := Lp.coeFn_sub _ _
  have hminSub : (PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v :
      ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
        fun s => u s - d s := Lp.coeFn_sub _ _
  have hr := c18RestrictedTest_coe hD d t
  filter_upwards [hsub, hr, hminSub] with s hsub hs hminSub
  by_cases ht : s ∈ Set.Ioc 0 t
  · have hs' : r s = d s := by
      simpa only [Set.indicator_of_mem ht] using hs
    simp only [ht]
    calc
      ((u - r : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) : ℝ → PParabolic.MixedGraph p hD) s = u s - r s := hsub
      _ = u s - d s := congrArg (fun z : PParabolic.MixedGraph p hD => u s - z) hs'
      _ = PParabolic.Obstacle.Internal.sourceTimeMinimum hn p hD T hT u v s := hminSub.symm
  · have hs' : r s = 0 := by
      simpa only [Set.indicator, if_neg ht] using hs
    simp only [ht]
    calc
      ((u - r : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) : ℝ → PParabolic.MixedGraph p hD) s = u s - r s := hsub
      _ = u s := by
        calc
          u s - r s = u s - 0 := congrArg (fun z : PParabolic.MixedGraph p hD => u s - z) hs'
          _ = u s := sub_zero _

private theorem c18_splice_max_coe {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ} (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (t : ℝ) :
    (fun s : ℝ => (v + c18RestrictedTest hD
      (PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v)) t) s) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure T]
      fun s => if s ∈ Set.Ioc 0 t then
        PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v s else v s := by
  let d := PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v)
  let r := c18RestrictedTest hD d t
  have hadd : ((v + r : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) : ℝ → PParabolic.MixedGraph p hD) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] fun s => v s + r s := Lp.coeFn_add _ _
  have hmaxAdd : (PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v :
      ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
        fun s => v s + d s := Lp.coeFn_add _ _
  have hr := c18RestrictedTest_coe hD d t
  filter_upwards [hadd, hr, hmaxAdd] with s hadd hs hmaxAdd
  by_cases ht : s ∈ Set.Ioc 0 t
  · have hs' : r s = d s := by
      simpa only [Set.indicator_of_mem ht] using hs
    simp only [ht]
    calc
      ((v + r : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) : ℝ → PParabolic.MixedGraph p hD) s = v s + r s := hadd
      _ = v s + d s := congrArg (fun z : PParabolic.MixedGraph p hD => v s + z) hs'
      _ = PParabolic.Obstacle.Internal.sourceTimeMaximum hn p hD T hT u v s := hmaxAdd.symm
  · have hs' : r s = 0 := by
      simpa only [Set.indicator, if_neg ht] using hs
    simp only [ht]
    calc
      ((v + r : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) : ℝ → PParabolic.MixedGraph p hD) s = v s + r s := hadd
      _ = v s := by
        calc
          v s + r s = v s + 0 := congrArg (fun z : PParabolic.MixedGraph p hD => v s + z) hs'
          _ = v s := add_zero _

/-- The initial comparison estimate for the actual common source data. The stored obstacle is
`d.psiExtension`; `psi2` is the second compactly supported smooth obstacle,
and the single `CData` fixes the common domain, coefficient, flux, and `q`. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_step1 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (psi2 : PParabolic.Space n × ℝ → ℝ)
    (_hpsi2_smooth : ContDiff ℝ (⊤ : ℕ∞) psi2)
    (_hpsi2_compact : HasCompactSupport psi2)
    (_hpsi2_support : tsupport psi2 ⊆ d.Q)
    (_hpsi2_nonpos : ∀ y ∈ d.Q, psi2 y ≤ 0)
    (hpsi : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,s) ≤ psi2 (x,s))
    (w1 w2 : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (hobs1 : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,s) ≤ (w1 s).val.snd x)
    (hobs2 : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      psi2 (x,s) ≤ (w2 s).val.snd x)
    (t : ℝ) (_ht0 : 0 ≤ t) (_htT : t ≤ d.T) :
    ∃ dplus r v1 v2 : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      dplus = PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos (w1 - w2) ∧
      (r : ℝ → PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T]
        (Set.Ioc 0 t).indicator (fun s => dplus s) ∧
      v1 = w1 - r ∧
      v2 = w2 + r ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (dplus s).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          fun x => Set.indicator {y | ((w1 - w2) s).val.snd y > 0}
            (fun y => ((w1 - w2) s).val.fst.val.snd y) x) ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        (v1 s).val.snd x = if s ∈ Set.Ioc 0 t then
          min ((w1 s).val.snd x) ((w2 s).val.snd x) else (w1 s).val.snd x) ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        (v2 s).val.snd x = if s ∈ Set.Ioc 0 t then
          max ((w1 s).val.snd x) ((w2 s).val.snd x) else (w2 s).val.snd x) ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        d.psiExtension (x,s) ≤ (v1 s).val.snd x) ∧
      (∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        psi2 (x,s) ≤ (v2 s).val.snd x) := by
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let dplus := PParabolic.Obstacle.Internal.sourceTimePositivePart d.dimension_pos p hD d.T d.T_pos (w1 - w2)
  let r := Wiener.Resolutivity.Obstacle.c18RestrictedTest hD dplus t
  let v1 := w1 - r
  let v2 := w2 + r
  have hsp1 := Wiener.Resolutivity.Obstacle.c18_splice_min_coe d.dimension_pos p hD d.T_pos w1 w2 t
  have hsp2 := Wiener.Resolutivity.Obstacle.c18_splice_max_coe d.dimension_pos p hD d.T_pos w1 w2 t
  have hminVal := Wiener.Resolutivity.Obstacle.c18_time_minimum_value d.dimension_pos p hD d.T d.T_pos w1 w2
  have hmaxVal := Wiener.Resolutivity.Obstacle.c18_time_maximum_value d.dimension_pos p hD d.T d.T_pos w1 w2
  have hgrad := PParabolic.Obstacle.Internal.sourceA5_time_positive_gradient d.dimension_pos p hD
    d.T d.T_pos (w1 - w2)
  have hv1val : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v1 s).val.snd x = if s ∈ Set.Ioc 0 t then
        min ((w1 s).val.snd x) ((w2 s).val.snd x) else (w1 s).val.snd x := by
    filter_upwards [hsp1, hminVal] with s hs hm
    by_cases ht : s ∈ Set.Ioc 0 t
    · have hEq : v1 s = PParabolic.Obstacle.Internal.sourceTimeMinimum d.dimension_pos p hD d.T d.T_pos w1 w2 s := by
        simpa only [if_pos ht] using hs
      have hclass := Lp.ext_iff.mp
        (congrArg (fun z : PParabolic.MixedGraph p hD => z.val.snd) hEq)
      filter_upwards [hclass, hm] with x hx hmx
      simpa only [if_pos ht] using hx.trans hmx
    · have hEq : v1 s = w1 s := by simpa only [if_neg ht] using hs
      have hclass := Lp.ext_iff.mp
        (congrArg (fun z : PParabolic.MixedGraph p hD => z.val.snd) hEq)
      filter_upwards [hclass] with x hx
      simpa only [if_neg ht] using hx
  have hv2val : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v2 s).val.snd x = if s ∈ Set.Ioc 0 t then
        max ((w1 s).val.snd x) ((w2 s).val.snd x) else (w2 s).val.snd x := by
    filter_upwards [hsp2, hmaxVal] with s hs hm
    by_cases ht : s ∈ Set.Ioc 0 t
    · have hEq : v2 s = PParabolic.Obstacle.Internal.sourceTimeMaximum d.dimension_pos p hD d.T d.T_pos w1 w2 s := by
        simpa only [if_pos ht] using hs
      have hclass := Lp.ext_iff.mp
        (congrArg (fun z : PParabolic.MixedGraph p hD => z.val.snd) hEq)
      filter_upwards [hclass, hm] with x hx hmx
      simpa only [if_pos ht] using hx.trans hmx
    · have hEq : v2 s = w2 s := by simpa only [if_neg ht] using hs
      have hclass := Lp.ext_iff.mp
        (congrArg (fun z : PParabolic.MixedGraph p hD => z.val.snd) hEq)
      filter_upwards [hclass] with x hx
      simpa only [if_neg ht] using hx
  have hv1obs : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      d.psiExtension (x,s) ≤ (v1 s).val.snd x := by
    filter_upwards [hpsi, hobs1, hobs2, hv1val] with s hpsi hobs1 hobs2 hv1
    by_cases ht : s ∈ Set.Ioc 0 t
    · filter_upwards [hpsi, hobs1, hobs2, hv1] with x hψ h1 h2 hval
      have hmin : (v1 s).val.snd x = min ((w1 s).val.snd x) ((w2 s).val.snd x) := by
        simpa only [if_pos ht] using hval
      calc
        d.psiExtension (x,s) ≤ min ((w1 s).val.snd x) ((w2 s).val.snd x) :=
          le_min h1 (hψ.trans h2)
        _ = (v1 s).val.snd x := hmin.symm
    · filter_upwards [hobs1, hv1] with x h1 hval
      have hv : (v1 s).val.snd x = (w1 s).val.snd x := by
        simpa only [if_neg ht] using hval
      exact h1.trans_eq hv.symm
  have hv2obs : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      psi2 (x,s) ≤ (v2 s).val.snd x := by
    filter_upwards [hobs2, hv2val] with s hobs2 hv2
    by_cases ht : s ∈ Set.Ioc 0 t
    · filter_upwards [hobs2, hv2] with x h2 hval
      have hmax : (v2 s).val.snd x = max ((w1 s).val.snd x) ((w2 s).val.snd x) := by
        simpa only [if_pos ht] using hval
      calc
        psi2 (x,s) ≤ max ((w1 s).val.snd x) ((w2 s).val.snd x) :=
          h2.trans (le_max_right _ _)
        _ = (v2 s).val.snd x := hmax.symm
    · filter_upwards [hobs2, hv2] with x h2 hval
      have hv : (v2 s).val.snd x = (w2 s).val.snd x := by
        simpa only [if_neg ht] using hval
      exact h2.trans_eq hv.symm
  refine ⟨dplus, r, v1, v2, ?_, ?_, rfl, rfl, ?_, hv1val, hv2val,
    hv1obs, hv2obs⟩
  · rfl
  · simpa only [r, Wiener.Resolutivity.Obstacle.c18RestrictedTest] using Wiener.Resolutivity.Obstacle.c18RestrictedTest_coe hD dplus t
  · simpa only [dplus, hD, PParabolic.ShiftedObstacleData.D] using hgrad

end Wiener.Resolutivity.Obstacle
end
