/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalTruncation
namespace Wiener
end Wiener


/-! Spatial lattice operations in the source mixed graph. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Wiener
/-- The timewise minimum and maximum are formed from the source positive part. -/
noncomputable def _root_.PParabolic.Obstacle.Internal.sourceTimeMinimum {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T :=
  u - PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v)

noncomputable def _root_.PParabolic.Obstacle.Internal.sourceTimeMaximum {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) (hT : 0 < T)
    (u v : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T :=
  v + PParabolic.Obstacle.Internal.sourceTimePositivePart hn p hD T hT (u - v)

noncomputable def _root_.PParabolic.Obstacle.Internal.sourceMixedMinimum {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.MixedGraph p hD) :
    PParabolic.MixedGraph p hD :=
  u - PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u - v)

noncomputable def _root_.PParabolic.Obstacle.Internal.sourceMixedMaximum {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.MixedGraph p hD) :
    PParabolic.MixedGraph p hD :=
  v + PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u - v)

private theorem sourceA5_min_identity (a b : ℝ) :
    a - max (a - b) 0 = min a b := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · have h' : b < a := lt_of_not_ge h
    rw [min_eq_right h'.le, max_eq_left (sub_nonneg.mpr h'.le)]
    ring

private theorem sourceA5_max_identity (a b : ℝ) :
    b + max (a - b) 0 = max a b := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · have h' : b < a := lt_of_not_ge h
    rw [max_eq_left h'.le, max_eq_left (sub_nonneg.mpr h'.le)]
    ring

private theorem sourceA5_min_gradient_identity {n : ℕ} (a b : PParabolic.Space n → ℝ)
    (ga gb : PParabolic.Space n → PParabolic.HilbertVec n) (x : PParabolic.Space n) :
    ga x - (if 0 < a x - b x then ga x - gb x else 0) =
      Set.indicator {y | a y ≤ b y} ga x + Set.indicator {y | a y > b y} gb x := by
  by_cases h : a x ≤ b x
  · simp [h]
  · have h' : b x < a x := lt_of_not_ge h
    simp [h, h', sub_pos.mpr h']

private theorem sourceA5_max_gradient_identity {n : ℕ} (a b : PParabolic.Space n → ℝ)
    (ga gb : PParabolic.Space n → PParabolic.HilbertVec n) (x : PParabolic.Space n) :
    gb x + (if 0 < a x - b x then ga x - gb x else 0) =
      Set.indicator {y | a y > b y} ga x + Set.indicator {y | a y ≤ b y} gb x := by
  by_cases h : a x ≤ b x
  · simp [h]
  · have h' : b x < a x := lt_of_not_ge h
    simp [h, h', sub_pos.mpr h']

/-- Spatial lattice operations retain their actual source values and the
displayed branch gradients, including agreement on the equality set. -/
private structure SourceA5LatticeData {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.MixedGraph p hD) where
  z : PParabolic.MixedGraph p hD
  w : PParabolic.MixedGraph p hD
  hzvalue : (z.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    fun x => u.val.snd x - v.val.snd x
  hzscalar : (z.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    fun x => u.val.snd x - v.val.snd x
  hzgrad : (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    fun x => u.val.fst.val.snd x - v.val.fst.val.snd x
  hwvalue : w.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    fun x => max (z.val.snd x) 0
  hwgrad : (w.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 (z.val.fst.val.fst : PParabolic.Space n → ℝ)
      (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
  minEq : PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD u v = u - w
  maxEq : PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD u v = v + w

private noncomputable def sourceA5_lattice_data {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.MixedGraph p hD) :
    SourceA5LatticeData hn p hD u v := by
  let z := u - v
  let w := PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z
  have hzvalue : (z.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => u.val.snd x - v.val.snd x := by
    change ((u.val.snd - v.val.snd : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => u.val.snd x - v.val.snd x
    exact Lp.coeFn_sub _ _
  have hzscalar : (z.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => u.val.snd x - v.val.snd x := by
    filter_upwards [z.property, hzvalue] with x hz hsubx
    calc
      z.val.fst.val.fst x = z.val.snd x := hz
      _ = u.val.snd x - v.val.snd x := hsubx
  have hzgrad : (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => u.val.fst.val.snd x - v.val.fst.val.snd x := by
    have hzclass : z.val.fst.val.snd = u.val.fst.val.snd - v.val.fst.val.snd := rfl
    rw [hzclass]
    exact Lp.coeFn_sub _ _
  have hw := PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD z
  exact ⟨z, w, hzvalue, hzscalar, hzgrad, hw.1, hw.2.2.1, rfl, rfl⟩

private theorem sourceA5_lattice_values {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.MixedGraph p hD) :
    ((PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD u v).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => min (u.val.snd x) (v.val.snd x))) ∧
    ((PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD u v).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x) (v.val.snd x))) := by
  let d := sourceA5_lattice_data hn p hD u v
  have hminValue : (PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD u v).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => min (u.val.snd x) (v.val.snd x) := by
    have hsub : (u.val.snd - d.w.val.snd : PParabolic.FunctionSpaces.ValueLp D) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => u.val.snd x - d.w.val.snd x := Lp.coeFn_sub _ _
    have hclass : (PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD u v).val.snd = u.val.snd - d.w.val.snd :=
      congrArg (fun q : PParabolic.MixedGraph p hD => q.val.snd) d.minEq
    filter_upwards [hsub, d.hwvalue, d.hzvalue] with x hsub hwval hzval
    rw [← hclass] at hsub
    rw [hsub, hwval, hzval]
    exact sourceA5_min_identity _ _
  have hmaxValue : (PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD u v).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max (u.val.snd x) (v.val.snd x) := by
    have hsum : (v.val.snd + d.w.val.snd : PParabolic.FunctionSpaces.ValueLp D) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => v.val.snd x + d.w.val.snd x := Lp.coeFn_add _ _
    have hclass : (PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD u v).val.snd = v.val.snd + d.w.val.snd :=
      congrArg (fun q : PParabolic.MixedGraph p hD => q.val.snd) d.maxEq
    filter_upwards [hsum, d.hwvalue, d.hzvalue] with x hsum hwval hzval
    rw [← hclass] at hsum
    rw [hsum, hwval, hzval]
    exact sourceA5_max_identity _ _
  exact ⟨hminValue, hmaxValue⟩

private theorem sourceA5_lattice_minGradient {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.MixedGraph p hD) :
    (PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD u v).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => Set.indicator {y | u.val.snd y ≤ v.val.snd y}
          (fun y => u.val.fst.val.snd y) x +
        Set.indicator {y | u.val.snd y > v.val.snd y}
          (fun y => v.val.fst.val.snd y) x) := by
  let d := sourceA5_lattice_data hn p hD u v
  have hminGradient :
      (PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD u v).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Set.indicator {y | u.val.snd y ≤ v.val.snd y}
            (fun y => u.val.fst.val.snd y) x +
          Set.indicator {y | u.val.snd y > v.val.snd y}
            (fun y => v.val.fst.val.snd y) x) := by
    have hsub : (u.val.fst.val.snd - d.w.val.fst.val.snd : Lp _ p.q _)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u.val.fst.val.snd x - d.w.val.fst.val.snd x :=
      Lp.coeFn_sub _ _
    have hclass : (PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD u v).val.fst.val.snd =
        u.val.fst.val.snd - d.w.val.fst.val.snd :=
      congrArg (fun q : PParabolic.MixedGraph p hD => q.val.fst.val.snd) d.minEq
    filter_upwards [hsub, d.hwgrad, d.hzscalar, d.hzgrad]
      with x hsub hwgrad hzs hzg
    rw [← hclass] at hsub
    calc
      _ = u.val.fst.val.snd x - d.w.val.fst.val.snd x := hsub
      _ = u.val.fst.val.snd x -
          PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0
            (d.z.val.fst.val.fst : PParabolic.Space n → ℝ)
            (d.z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x := by rw [hwgrad]
      _ = Set.indicator {y | u.val.snd y ≤ v.val.snd y}
            (fun y => u.val.fst.val.snd y) x +
          Set.indicator {y | u.val.snd y > v.val.snd y}
            (fun y => v.val.fst.val.snd y) x := by
        change u.val.fst.val.snd x -
            (if 0 < d.z.val.fst.val.fst x then d.z.val.fst.val.snd x else 0) = _
        simpa only [hzs, hzg] using sourceA5_min_gradient_identity u.val.snd v.val.snd
          u.val.fst.val.snd v.val.fst.val.snd x
  exact hminGradient

private theorem sourceA5_lattice_maxGradient {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.MixedGraph p hD) :
    (PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD u v).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => Set.indicator {y | u.val.snd y > v.val.snd y}
          (fun y => u.val.fst.val.snd y) x +
        Set.indicator {y | u.val.snd y ≤ v.val.snd y}
          (fun y => v.val.fst.val.snd y) x) := by
  let d := sourceA5_lattice_data hn p hD u v
  have hmaxGradient :
      (PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD u v).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Set.indicator {y | u.val.snd y > v.val.snd y}
            (fun y => u.val.fst.val.snd y) x +
          Set.indicator {y | u.val.snd y ≤ v.val.snd y}
            (fun y => v.val.fst.val.snd y) x) := by
    have hsum : (v.val.fst.val.snd + d.w.val.fst.val.snd : Lp _ p.q _)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v.val.fst.val.snd x + d.w.val.fst.val.snd x :=
      Lp.coeFn_add _ _
    have hclass : (PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD u v).val.fst.val.snd =
        v.val.fst.val.snd + d.w.val.fst.val.snd :=
      congrArg (fun q : PParabolic.MixedGraph p hD => q.val.fst.val.snd) d.maxEq
    filter_upwards [hsum, d.hwgrad, d.hzscalar, d.hzgrad]
      with x hsum hwgrad hzs hzg
    rw [← hclass] at hsum
    calc
      _ = v.val.fst.val.snd x + d.w.val.fst.val.snd x := hsum
      _ = v.val.fst.val.snd x +
          PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0
            (d.z.val.fst.val.fst : PParabolic.Space n → ℝ)
            (d.z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x := by rw [hwgrad]
      _ = Set.indicator {y | u.val.snd y > v.val.snd y}
            (fun y => u.val.fst.val.snd y) x +
          Set.indicator {y | u.val.snd y ≤ v.val.snd y}
            (fun y => v.val.fst.val.snd y) x := by
        change v.val.fst.val.snd x +
            (if 0 < d.z.val.fst.val.fst x then d.z.val.fst.val.snd x else 0) = _
        simpa only [hzs, hzg] using sourceA5_max_gradient_identity u.val.snd v.val.snd
          u.val.fst.val.snd v.val.fst.val.snd x
  exact hmaxGradient

private theorem sourceA5_lattice_equalGradient {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.MixedGraph p hD) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u.val.snd x = v.val.snd x →
      u.val.fst.val.snd x = v.val.fst.val.snd x := by
  let d := sourceA5_lattice_data hn p hD u v
  have heqlevel := PParabolic.FunctionSpaces.Internal.Replacement.Order.local_gradient_zero_on_zero p hD
    (Lp.memLp (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD d.z).val.fst)
    (Lp.memLp (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD d.z).val.snd)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD d.z).property
  have heqgrad : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u.val.snd x = v.val.snd x →
        u.val.fst.val.snd x = v.val.fst.val.snd x := by
    filter_upwards [heqlevel, d.z.property, u.property, v.property,
      d.hzgrad, d.hzvalue] with x hz hzc hu hv hzg hvdiff hEq
    have hvalueZero : d.z.val.snd x = 0 := by
      rw [hvdiff, hEq]
      ring
    have hscalar : (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD d.z).val.fst x = 0 := by
      change d.z.val.fst.val.fst x = 0
      rw [hzc, hvalueZero]
    have hgrad := hz hscalar
    change (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD d.z.val.fst).val.snd x = 0 at hgrad
    change d.z.val.fst.val.snd x = 0 at hgrad
    have hzero : d.z.val.fst.val.snd x = 0 := by
      apply (PParabolic.HilbertVec.linearEquivVec n).injective
      simpa using hgrad
    rw [hzg] at hzero
    exact sub_eq_zero.mp hzero
  exact heqgrad

theorem _root_.PParabolic.Obstacle.Internal.source_A5_spatial_lattice {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.MixedGraph p hD) :
    ((PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD u v).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => min (u.val.snd x) (v.val.snd x))) ∧
    ((PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD u v).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => Set.indicator {y | u.val.snd y ≤ v.val.snd y}
          (fun y => u.val.fst.val.snd y) x +
        Set.indicator {y | u.val.snd y > v.val.snd y}
          (fun y => v.val.fst.val.snd y) x)) ∧
    ((PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD u v).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x) (v.val.snd x))) ∧
    ((PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD u v).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => Set.indicator {y | u.val.snd y > v.val.snd y}
          (fun y => u.val.fst.val.snd y) x +
        Set.indicator {y | u.val.snd y ≤ v.val.snd y}
          (fun y => v.val.fst.val.snd y) x)) ∧
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u.val.snd x = v.val.snd x →
      u.val.fst.val.snd x = v.val.fst.val.snd x) := by
  obtain ⟨hminValue, hmaxValue⟩ := Wiener.sourceA5_lattice_values hn p hD u v
  exact ⟨hminValue, Wiener.sourceA5_lattice_minGradient hn p hD u v,
    hmaxValue, Wiener.sourceA5_lattice_maxGradient hn p hD u v,
    Wiener.sourceA5_lattice_equalGradient hn p hD u v⟩

theorem _root_.PParabolic.Obstacle.Internal.sourceMixedMinimum_characterization {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.MixedGraph p hD) :
    ((PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD u v).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => min (u.val.snd x) (v.val.snd x))) ∧
    ((PParabolic.Obstacle.Internal.sourceMixedMinimum hn p hD u v).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => Set.indicator {y | u.val.snd y ≤ v.val.snd y}
          (fun y => u.val.fst.val.snd y) x +
        Set.indicator {y | u.val.snd y > v.val.snd y}
          (fun y => v.val.fst.val.snd y) x)) := by
  have h := PParabolic.Obstacle.Internal.source_A5_spatial_lattice hn p hD u v
  exact ⟨h.1, h.2.1⟩

theorem _root_.PParabolic.Obstacle.Internal.sourceMixedMaximum_characterization {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.MixedGraph p hD) :
    ((PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD u v).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x) (v.val.snd x))) ∧
    ((PParabolic.Obstacle.Internal.sourceMixedMaximum hn p hD u v).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => Set.indicator {y | u.val.snd y > v.val.snd y}
          (fun y => u.val.fst.val.snd y) x +
        Set.indicator {y | u.val.snd y ≤ v.val.snd y}
          (fun y => v.val.fst.val.snd y) x)) := by
  have h := PParabolic.Obstacle.Internal.source_A5_spatial_lattice hn p hD u v
  exact ⟨h.2.2.1, h.2.2.2.1⟩


end Wiener
end
