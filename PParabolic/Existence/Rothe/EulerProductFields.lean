/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerOperator
public import PParabolic.Existence.Rothe.EulerScheme
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Product-space gradient and flux fields for piecewise constant Euler paths. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerProductFieldsGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerProductFieldsGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The product-space gradient which is constant on each Euler time cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  ∑ k : Fin N, (Set.univ ×ˢ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
    (fun z => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ) z.1) y

/-- The piecewise Euler-family gradient belongs to the product-space gradient class. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u) p.q (PParabolic.Existence.Rothe.productMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  change MemLp _ p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct
  apply memLp_finsetSum
  intro k _
  apply ((Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ))).comp_fst
    (PParabolic.FunctionSpaces.timeMeasure d.T)).indicator
  have hm : MeasurableSet (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) := measurableSet_Ioc
  convert hm.preimage (measurable_snd : Measurable (Prod.snd : PParabolic.Space n × ℝ → ℝ)) using 1
  ext z
  simp

/-- A time in one Euler cell belongs to no other cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGradientCell_other_not_mem {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) (k j : Fin N) (hkj : k ≠ j) (t : ℝ)
    (htk : (k.val : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) :
    t ∉ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN j := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerCell_other_not_mem d N hN htau k j hkj t htk

/-- On its indexed cell, the piecewise Euler gradient equals that cell's gradient. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (k : Fin N)
    (x : PParabolic.Space n) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ) x := by
  classical
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct
  rw [Finset.sum_eq_single k]
  · simp [ht]
  · intro j _ hj
    have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := div_pos d.T_pos (by exact_mod_cast hN)
    have hnot := PParabolic.Existence.Internal.Existence.Rothe.eulerGradientCell_other_not_mem d N hN htau k j (Ne.symm hj) t
      (by simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerCell] using ht)
    simp [hnot]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The piecewise Euler gradient agrees a.e. with the gradient of the right-continuous
Euler bar path. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      (fun y => PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1) := by
  have hself : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, y ∈ d.Q := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Existence.Rothe.cylinder_open d).measurableSet
  filter_upwards [hself] with y hy
  have ht : y.2 ∈ Set.Ioo (0 : ℝ) d.T := hy.2
  obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN ⟨y.2, ht⟩
  have hb : PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2 = u k.succ := by
    change PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource d N hN u ⟨y.2, ⟨ht.1, ht.2.le⟩⟩ = u k.succ
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource_cell d N hN u k ⟨y.2, ⟨ht.1, ht.2.le⟩⟩ hk
  rw [hb]
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct_cell d N hN u k y.1 y.2 hk

/-- The full abstract field applied to the piecewise Euler gradient is in the
product-space dual exponent. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerFamilyFluxProduct_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (fun y => PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u y))
      p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Rothe.productMeasure d) := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.cylinder_finite d
  have hsum : MemLp (fun y : PParabolic.Space n × ℝ =>
      ∑ k : Fin N, (Set.univ ×ˢ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
        (fun z => (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d (u k.succ)) z) y)
      p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := by
    change MemLp _ p.dual.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    apply memLp_finsetSum
    intro k _
    apply (Lp.memLp (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d (u k.succ))).indicator
    have hm : MeasurableSet (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) := measurableSet_Ioc
    convert hm.preimage (measurable_snd : Measurable (Prod.snd : PParabolic.Space n × ℝ → ℝ)) using 1
    ext z
    simp
  have hself : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, y ∈ d.Q := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Existence.Rothe.cylinder_open d).measurableSet
  have hflux : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ∀ k : Fin N,
      (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d (u k.succ) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) y =
        PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ) y.1) := by
    exact ae_all_iff.mpr fun k => PParabolic.Existence.Internal.Existence.Rothe.fluxProduct_ae d (u k.succ)
  have heq : (fun y : PParabolic.Space n × ℝ =>
      PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u y)) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      (fun y => ∑ k : Fin N, (Set.univ ×ˢ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
        (fun z => (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d (u k.succ)) z) y) := by
    filter_upwards [hself, hflux] with y hy hflux
    obtain ⟨k, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCell_cover d N hN ⟨y.2, hy.2⟩
    have htau : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := div_pos d.T_pos (by exact_mod_cast hN)
    have hsumEq : (∑ j : Fin N, (Set.univ ×ˢ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN j).indicator
        (fun z => (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d (u j.succ)) z) y) =
        (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d (u k.succ)) y := by
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hj
        have hnot := PParabolic.Existence.Internal.Existence.Rothe.eulerGradientCell_other_not_mem d N hN htau k j
          (Ne.symm hj) y.2 (by simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerCell] using hk)
        simp [hnot]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    have hgrad := PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct_cell d N hN u k y.1 y.2 hk
    calc
      PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u y) =
          PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (u k.succ) y.1) := by rw [hgrad]
      _ = (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d (u k.succ)) y := (hflux k).symm
      _ = ∑ j : Fin N, (Set.univ ×ˢ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN j).indicator
          (fun z => (PParabolic.Existence.Internal.Existence.Rothe.fluxProduct d (u j.succ)) z) y := hsumEq.symm
  exact (memLp_congr_ae heq).mpr hsum

/-- The product flux of the actual Euler bar path belongs to the dual exponent. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerSourceFluxProduct_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) :
    MemLp (fun y => PParabolic.RotheData.fullF d y
      (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1))
      p.dual.q (PParabolic.Existence.Rothe.productMeasure d) := by
  have heq : (fun y : PParabolic.Space n × ℝ =>
      PParabolic.RotheData.fullF d y (PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct d N hN u y)) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
      (fun y => PParabolic.RotheData.fullF d y
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1)) := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerGradientProduct_source d N hN u] with y hy
    rw [hy]
  exact (memLp_congr_ae heq).mp (PParabolic.Existence.Internal.Existence.Rothe.eulerFamilyFluxProduct_memLp d N hN u)

/-- The product-space value which is constant on each Euler time cell. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerValueProduct {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (y : PParabolic.Space n × ℝ) : ℝ :=
  ∑ k : Fin N, (Set.univ ×ˢ PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k).indicator
    (fun z => PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) z.1) y

end Wiener.Existence.Rothe
end
