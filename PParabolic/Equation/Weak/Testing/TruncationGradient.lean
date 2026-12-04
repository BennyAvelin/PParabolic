/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Obstacle.Reduction.EnergyLocalData
import PParabolic.Analysis.LpSections
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.CompactSupport
import PParabolic.FunctionSpaces.Sobolev.Truncation.Localization
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Order.Compact

/-! The spatial weak gradient of the positive-part truncation of an obstacle
energy profile on almost every time slice.-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Equation.LocalEnergy.Weak

/-- Transfer the positive-part slice gradient from the fixed cutoff core to the same
original function and its supplied physical gradient.
-/
theorem obstacle_energy_truncation_gradient
    {n : ℕ} (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b a : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hdata : GeneralReference.ObstacleEnergyData p D b a u G) (ε : ℝ) (hε : 0 < ε)
    (T : ℝ) (hbT : b < T) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      FunctionSpaces.HasWeakGradientOn D.carrier
        (fun x => max (u (x, t) - ε) 0)
        (fun x i => if ε < u (x, t) then G (x, t) i else 0) := by
  classical
  let R : ℝ := T + 1
  have hbR : b < R := by dsimp [R]; linarith
  obtain ⟨c⟩ :=
    GeneralReference.obstacle_energy_local_core p D b a u G hdata R ε hbR hε
  let μ : Measure (Space n) := volume.restrict D.carrier
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmeasure :
      Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T = μ.prod ν := rfl
  have hfProd : MemLp c.f 2 (μ.prod ν) := by
    rw [← hmeasure, Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact c.f2.restrict (D.carrier ×ˢ Ioo b T)
  have hHProd : MemLp c.H p.q (μ.prod ν) := by
    rw [← hmeasure, Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact c.Hp.restrict (D.carrier ×ˢ Ioo b T)
  have hfMeas : ∀ᵐ t ∂ν,
      AEStronglyMeasurable (fun x => c.f (x, t)) μ :=
    hfProd.aestronglyMeasurable.prodMk_right
  have hfSlice : ∀ᵐ t ∂ν,
      MemLp (fun x => c.f (x, t)) p.q μ := by
    filter_upwards [hfMeas] with t ht
    apply MemLp.of_bound ht a
    filter_upwards with x
    have hx := c.range (x, t)
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hHSlice :=
    Analysis.Internal.ae_memLp_sections (μ := μ) (ν := ν) p hHProd
  filter_upwards [c.sections.filter_mono (ae_mono Measure.restrict_le_self),
    hfSlice, hHSlice, ae_restrict_mem measurableSet_Ioo] with t hsection hfSliceT hhSliceT ht
  have htR : t ∈ Ioo b R := by
    refine ⟨ht.1, ?_⟩
    dsimp [R]
    linarith [ht.2]
  have hweakF :=
    FunctionSpaces.Internal.Replacement.Order.weakGradient_restrict_univ
      (D := D.carrier) hsection
  let shifted : FunctionSpaces.W1pFunction D.carrier p.q :=
    { toFun := fun x => c.f (x, t) - ε
      grad := fun x => (c.H (x, t)).toVec
      memLp := by
        have heq : (fun x => c.f (x, t) - ε) =
            (fun x => c.f (x, t)) + (fun _ : Space n => -ε) := by
          funext x
          change c.f (x, t) - ε = c.f (x, t) + (-ε)
          ring
        rw [heq]
        exact hfSliceT.add (memLp_const (-ε))
      gradMemLp := fun i => by
        simpa only [HilbertVec.toVec] using hhSliceT.eval_piLp i
      hasWeakGradient := by
        have hconst : FunctionSpaces.HasWeakGradientOn D.carrier
            (fun _ : Space n => -ε) (fun _ : Space n => (0 : Space n)) :=
          Equation.Internal.LocalEnergy.Weak.weakGradient_const D.carrier (-ε)
        have hsum := FunctionSpaces.Internal.weakGradient_add_of_memLp
          D.geometry.1 p hfSliceT (memLp_const (-ε))
          (fun i => by simpa only [HilbertVec.toVec] using hhSliceT.eval_piLp i)
          (fun _ => MemLp.zero) hweakF hconst
        simpa only [← sub_eq_add_neg, HilbertVec.toVec, Pi.zero_apply,
          PiLp.zero_apply, zero_add, add_zero] using hsum }
  have hweakCore :
      FunctionSpaces.HasWeakGradientOn D.carrier
        (fun x => max (c.f (x, t) - ε) 0)
        (fun x i => if ε < c.f (x, t) then c.H (x, t) i else 0) := by
    simpa only [shifted, sub_pos, HilbertVec.toVec] using
      FunctionSpaces.Internal.Replacement.Order.local_positivePart_weakGradient
        p D.geometry.1 shifted
  have hvalue :
      (fun x => max (c.f (x, t) - ε) 0) =ᵐ[volume.restrict D.carrier]
        (fun x => max (u (x, t) - ε) 0) := by
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    exact c.truncation (x, t) ⟨hx, htR⟩
  have hgradient : ∀ i : Fin n,
      (fun x => if ε < c.f (x, t) then c.H (x, t) i else 0) =ᵐ[volume.restrict D.carrier]
        (fun x => if ε < u (x, t) then G (x, t) i else 0) := by
    intro i
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    have htr := c.truncation (x, t) ⟨hx, htR⟩
    have hmask : (ε < c.f (x, t)) ↔ ε < u (x, t) := by
      have hpos := congrArg (fun y : ℝ => 0 < y) htr
      simpa only [lt_max_iff, lt_self_iff_false, sub_pos, or_false] using
        Iff.of_eq hpos
    by_cases huε : ε < u (x, t)
    · have hactive := (c.active (x, t) ⟨hx, htR⟩ huε).2.1
      simp [hmask.mpr huε, huε, hactive]
    · have hfε : ¬ ε < c.f (x, t) := fun hfε => huε (hmask.mp hfε)
      simp [hfε, huε]
  exact FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
    (hu := hweakCore) hvalue hgradient


end PParabolic.Equation.LocalEnergy.Weak
