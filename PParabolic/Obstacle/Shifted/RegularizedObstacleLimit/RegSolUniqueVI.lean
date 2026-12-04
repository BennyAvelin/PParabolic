/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem rgu1_reaction_nonneg
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : Fin 2 → d.X) (mu : Fin 2 → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (i : Fin 2) (v : d.X)
    (hmu : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ mu i y)
    (hcontact : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      mu i y * (P (u i) y - d.psiExtension y) = 0)
    (hfeasible : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ P v y) :
    0 ≤ ∫ y, mu i y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hmumem : MemLp (fun y => mu i y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (Lp.memLp (mu i)).mono_exponent le_top
  have hmuint : Integrable (fun y => mu i y * P (v-u i) y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hmumem.integrable_mul (Lp.memLp (P (v-u i)))
  have hmap : P (v-u i) = P v - P (u i) := map_sub P v (u i)
  have hmapAE : (P (v-u i) : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => P v y - P (u i) y := by
    calc
      (P (v-u i) : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          (P v - P (u i) : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) := Lp.ext_iff.mp hmap
      _ =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => P v y - P (u i) y := by
        filter_upwards [Lp.coeFn_sub (P v) (P (u i))] with y hy
        exact hy
  apply integral_nonneg_of_ae
  filter_upwards [hmu, hfeasible, hcontact, hmapAE] with y hy hψv hct hmapy
  have hmul : 0 ≤ mu i y * (P v y - d.psiExtension y) :=
    mul_nonneg hy (sub_nonneg.mpr hψv)
  have hsplit : mu i y * (P v y - P (u i) y) +
      mu i y * (P (u i) y - d.psiExtension y) =
        mu i y * (P v y - d.psiExtension y) := by ring
  have hfirst : mu i y * (P v y - P (u i) y) =
      mu i y * (P v y - d.psiExtension y) := by
    simpa only [hct, add_zero] using hsplit
  have hsign : 0 ≤ mu i y * (P v y - P (u i) y) := by rw [hfirst]; exact hmul
  calc
    0 ≤ mu i y * (P v y - P (u i) y) := hsign
    _ = mu i y * P (v-u i) y := congrArg (fun z : ℝ => mu i y * z) hmapy.symm

private theorem rgu1_split_integral
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : Fin 2 → d.X) (mu : Fin 2 → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (i : Fin 2) (v : d.X) :
    (∫ y, (d.q y + mu i y) * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, d.q y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        ∫ y, mu i y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hqtop : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp d.q
  have hqmem : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hqtop.mono_exponent le_top
  have hmumem : MemLp (fun y => mu i y) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (Lp.memLp (mu i)).mono_exponent le_top
  have hqint : Integrable (fun y => d.q y * P (v-u i) y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hqmem.integrable_mul (Lp.memLp (P (v-u i)))
  have hmuint : Integrable (fun y => mu i y * P (v-u i) y)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hmumem.integrable_mul (Lp.memLp (P (v-u i)))
  calc
    (∫ y, (d.q y + mu i y) * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, (d.q y * P (v-u i) y + mu i y * P (v-u i) y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
            apply integral_congr_ae
            filter_upwards with y
            ring
    _ = _ := integral_add hqint hmuint

/-- The variational inequality obtained from the complete regular-solution equation,
obstacle bound, reaction positivity, and contact condition. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_variational_inequality
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : Fin 2 → d.X) (du : Fin 2 → d.XStar)
    (mu : Fin 2 → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (i : Fin 2)
    (hEquation : ∀ w : d.X,
      (∫ t, du i t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u i) y))
          (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + mu i y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hContact : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      mu i y * (P (u i) y - d.psiExtension y) = 0)
    (hMuNonneg : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ mu i y)
    (v : d.X) (hFeasible : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ P v y) :
    0 ≤ (∫ t, du i t ((v-u i).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u i) y))
        (G (v-u i) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
      ∫ y, d.q y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hEq := hEquation (v-u i)
  have hsplit := Wiener.Resolutivity.Obstacle.rgu1_split_integral d P u mu i v
  have hreact := Wiener.Resolutivity.Obstacle.rgu1_reaction_nonneg d P u mu i v
    hMuNonneg hContact hFeasible
  have hsum :
      (∫ t, du i t ((v-u i).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u i) y))
          (G (v-u i) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      (∫ y, d.q y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        ∫ y, mu i y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hEq.trans hsplit
  calc
    0 ≤ ∫ y, mu i y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hreact
    _ = (∫ y, d.q y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        ∫ y, mu i y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
        ∫ y, d.q y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by ring
    _ = (∫ t, du i t ((v-u i).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u i) y))
          (G (v-u i) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
        ∫ y, d.q y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
          exact congrArg (fun z : ℝ => z -
            ∫ y, d.q y * P (v-u i) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hsum.symm

end Wiener.Resolutivity.Obstacle
end
