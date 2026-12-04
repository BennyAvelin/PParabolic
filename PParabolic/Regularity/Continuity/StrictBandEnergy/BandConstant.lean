/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Order.Filter.Defs
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Geometry
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PParabolic.Regularity.Continuity.RawTruncationEnergy
import PParabolic.Regularity.Continuity.IntrinsicAffineEnergyTransport
import PParabolic.Regularity.Continuity.BackwardMeasureToPoint
import PParabolic.Regularity.Degenerate.MeasureToPoint.CylinderGeometry

import PParabolic.Regularity.Continuity.LowerTruncationEnergy
import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Equation.Weak.JointTest
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Weak.TruncatedEnergySteps
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Regularity.Continuity.ZeroSetPoincareOnCube
import PParabolic.Regularity.Continuity.RawTruncationEnergy
import Mathlib.Tactic

import PParabolic.Regularity.Continuity.StrictBandEnergy.StrictSliceVectorBands
import PParabolic.Regularity.Continuity.StrictBandEnergy.VectorBandEnergyEstimate
import PParabolic.Regularity.Continuity.StrictBandEnergy.OriginalGradientEnergy
namespace Wiener
end Wiener


public section

open Set MeasureTheory
open Filter
open scoped ENNReal NNReal Topology


namespace Wiener

theorem _root_.PParabolic.Regularity.Internal.dr64_claim3_dominating_constant {n : ℕ} (hn : 1 ≤ n)
    {p : PParabolic.Exponent} (hp : 2 < p.val) (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∀ Cbase : ℝ, 0 ≤ Cbase → ∃ C : ℝ, 0 < C ∧ Cbase ≤ C ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (L0 : ℝ), 0 < L0 →
      ∀ (S : ℝ), S = 8*(L0/(2:ℝ)^m)^(2-p.val) →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U) →
      ∀ (w : PParabolic.Space n × ℝ → ℝ),
        PParabolic.IsWeakSupersolution p U w →
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
        (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) S),
          β*(volume {x : PParabolic.Space n | ∀ i, |x i| < 4}).toReal ≤
            (volume {x | (∀ i, |x i| < 4) ∧ L0 < w (x,t)}).toReal) →
        ∀ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.IsWeakSupersolutionWith p U w G →
          PParabolic.IsWeakSupersolutionWith p U w G ∧
          let K4 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 4
          let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder K4 (S/8) S
          let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
          let A : Set (PParabolic.Space n × ℝ) := {z | z ∈ Q ∧ w z ≤ L0/(2:ℝ)^m}
          let D : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
            {z | z ∈ Q ∧ L0/(2:ℝ)^(j+1) < w z ∧ w z < L0/(2:ℝ)^j}
          A = {z | w z ≤ L0/(2:ℝ)^m} ∩ Q ∧
          (∀ (j : ℕ), j < m → D j =
            {z | L0/(2:ℝ)^(j+1) < w z} ∩ {z | w z < L0/(2:ℝ)^j} ∩ Q) ∧
          (∀ (i : ℕ), i < m → ∀ (j : ℕ), j < m → i ≠ j → Disjoint (D i) (D j)) ∧
          (∀ (j : ℕ), j < m → μ (D j) = volume (D j)) ∧
          (∑ j ∈ Finset.range m, volume (D j)) ≤ volume K4 * ENNReal.ofReal S ∧
          (let r : ℝ := (p.val-1)/p.val
           ∀ (j : ℕ), j < m →
             μ.real A ≤ C * S^(1/p.val) * (μ.real (D j))^r) ∧
          (let r : ℝ := (p.val-1)/p.val
           μ.real A ≤ C * S * (m:ℝ)^(-r)) := by
  intro Cbase hCbase
  obtain ⟨C0,hC0,hData⟩ := PParabolic.Regularity.Internal.dr64_claim3_for_original_gradient hn hp β hβ hβ1
  refine ⟨C0+Cbase, by linarith, by linarith, ?_⟩
  intro m hm L0 hL0 S hS U hU hcontain w hw hnon hfrac G hRaw
  obtain ⟨hRaw',hA,hD,hdis,hmeas,hsum,hband,hfinal⟩ :=
    hData m hm L0 hL0 S hS U hU hcontain w hw hnon hfrac G hRaw
  have hSpos : 0 < S := by rw [hS]; positivity
  have hC : C0 ≤ C0+Cbase := by linarith
  refine ⟨hRaw',hA,hD,hdis,hmeas,hsum,?_,?_⟩
  · dsimp only
    intro j hj
    exact (hband j hj).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hSpos.le _))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  · exact hfinal.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC hSpos.le)
        (Real.rpow_nonneg (Nat.cast_nonneg m) _))

end Wiener
