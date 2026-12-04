/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- PParabolic/Obstacle/Shifted/C18PairAlgebra.lean. -/
module
import PParabolic.Analysis.Exponent
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.Obstacle.Shifted.SourceGraphLattice.TimePositive
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Obstacle.Shifted.SourceGraphLattice
import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18PairAlgebraXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18PairAlgebraVNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedAddCommGroup (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18PairAlgebraVNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18PairAlgebraSpatialFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18PairAlgebraTimeFinite {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem c18_integral_neg_of_ae {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (h : f =ᵐ[μ] fun x => -g x) :
    (∫ x, f x ∂μ) = -(∫ x, g x ∂μ) := by
  calc
    (∫ x, f x ∂μ) = ∫ x, -g x ∂μ := integral_congr_ae h
    _ = -(∫ x, g x ∂μ) := integral_neg g

private theorem c18_integral_sub_of_ae {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g h : α → ℝ) (hg : Integrable g μ) (hh : Integrable h μ)
    (heq : f =ᵐ[μ] fun x => g x - h x) :
    (∫ x, f x ∂μ) = (∫ x, g x ∂μ) - ∫ x, h x ∂μ := by
  calc
    (∫ x, f x ∂μ) = ∫ x, (g x - h x) ∂μ := integral_congr_ae heq
    _ = (∫ x, g x ∂μ) - ∫ x, h x ∂μ := integral_sub hg hh

private theorem c18_integrable_of_ae_neg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (hf : Integrable f μ)
    (heq : f =ᵐ[μ] fun x => -g x) : Integrable g μ := by
  apply hf.neg.congr
  filter_upwards [heq] with x hx
  exact (congrArg Neg.neg hx).trans (neg_neg (g x))

private theorem c18_time_pair_neg_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (du : d.XStar) (r : d.X) :
    (fun t => du t ((-r).1 t)) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      fun t => -(du t (r.1 t)) := by
  filter_upwards [Lp.coeFn_neg r] with t ht
  exact (congrArg (fun z : d.V => du t z) ht).trans (map_neg (du t) (r.1 t))

private theorem c18_time_pair_neg {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (du : d.XStar) (r : d.X) :
    (∫ t, du t ((-r).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, du t (r.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) :=
  c18_integral_neg_of_ae _ _ _ (c18_time_pair_neg_ae d du r)

private theorem c18_flux_pair_neg_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u r : d.X) :
    (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
      (G (-r) y)) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G r y)) := by
  have hmap : G (-r) = -G r := map_neg G r
  have hcoe : (G (-r) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(G r y) := by
    exact (Lp.ext_iff.mp hmap).trans (Lp.coeFn_neg (G r))
  filter_upwards [hcoe] with y hy
  exact (congrArg (fun z : PParabolic.HilbertVec n => inner ℝ
    (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) z) hy).trans (inner_neg_right _ _)

private theorem c18_flux_pair_neg {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u r : d.X) :
    (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
      (G (-r) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      -(∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
        (G r y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  c18_integral_neg_of_ae _ _ _ (c18_flux_pair_neg_ae d G u r)

private theorem c18_q_pair_neg {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (r : d.X) :
    (∫ y, d.q y * P (-r) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      -(∫ y, d.q y * P r y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hmap : P (-r) = -P r := map_neg P r
  have hcoe : (P (-r) : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(P r y) := by
    exact (Lp.ext_iff.mp hmap).trans (Lp.coeFn_neg (P r))
  apply c18_integral_neg_of_ae
  filter_upwards [hcoe] with y hy
  exact (congrArg (fun z : ℝ => d.q y * z) hy).trans (mul_neg _ _)

private theorem c18_time_pair_sub {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (du1 du2 : d.XStar) (r : d.X)
    (h1 : Integrable (fun t => du1 t (r.1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T))
    (h2 : Integrable (fun t => du2 t (r.1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T)) :
    (∫ t, (du1-du2) t (r.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (∫ t, du1 t (r.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
        ∫ t, du2 t (r.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  apply c18_integral_sub_of_ae _ _ _ _ h1 h2
  filter_upwards [Lp.coeFn_sub du1 du2] with t ht
  exact (congrArg (fun z : StrongDual ℝ d.V => z (r.1 t)) ht).trans
    (by rfl)

private theorem c18_flux_pair_sub {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 r : d.X)
    (h1 : Integrable (fun y => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y)) (G r y))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h2 : Integrable (fun y => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y)) (G r y))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y) -
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y)) (G r y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
    (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y))
      (G r y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
    (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y))
      (G r y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  apply c18_integral_sub_of_ae _ _ _ _ h1 h2
  filter_upwards with y
  exact inner_sub_left _ _ _

private theorem c18_vi_real_cancel (a1 a2 b1 b2 c a1neg b1neg cneg : ℝ)
    (ha : a1neg = -a1) (hb : b1neg = -b1) (hc : cneg = -c)
    (h1 : a1neg + b1neg ≥ cneg) (h2 : a2 + b2 ≥ c) :
    (a1-a2) + (b1-b2) ≤ 0 := by
  linarith only [ha, hb, hc, h1, h2]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_add_spliced_variational_inequalities {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u1 u2 r : d.X) (du1 du2 : d.XStar)
    (hVI1 :
      (∫ t, du1 t ((-r).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y))
          (G (-r) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P (-r) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hVI2 :
      (∫ t, du2 t (r.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y))
          (G r y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≥
        ∫ y, d.q y * P r y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (hTime1 : Integrable (fun t => du1 t (r.1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hTime2 : Integrable (fun t => du2 t (r.1 t)) (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hFlux1 : Integrable (fun y => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y)) (G r y))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hFlux2 : Integrable (fun y => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y)) (G r y))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    (∫ t, (du1-du2) t (r.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y) -
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y)) (G r y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ 0 := by
  let a1 : ℝ := ∫ t, du1 t (r.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let a2 : ℝ := ∫ t, du2 t (r.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let b1 : ℝ := ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y))
    (G r y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let b2 : ℝ := ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y))
    (G r y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let c : ℝ := ∫ y, d.q y * P r y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let an : ℝ := ∫ t, du1 t ((-r).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let bn : ℝ := ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y))
    (G (-r) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let cn : ℝ := ∫ y, d.q y * P (-r) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have ha : an = -a1 := Wiener.Resolutivity.Obstacle.c18_time_pair_neg d du1 r
  have hb : bn = -b1 := Wiener.Resolutivity.Obstacle.c18_flux_pair_neg d G u1 r
  have hc : cn = -c := Wiener.Resolutivity.Obstacle.c18_q_pair_neg d P r
  have h1 : an + bn ≥ cn := hVI1
  have h2 : a2 + b2 ≥ c := hVI2
  have hh : (a1-a2) + (b1-b2) ≤ 0 :=
    Wiener.Resolutivity.Obstacle.c18_vi_real_cancel a1 a2 b1 b2 c an bn cn ha hb hc h1 h2
  have ht : (∫ t, (du1-du2) t (r.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) = a1-a2 :=
    Wiener.Resolutivity.Obstacle.c18_time_pair_sub d du1 du2 r hTime1 hTime2
  have hf : (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u1 y) -
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u2 y)) (G r y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = b1-b2 :=
    Wiener.Resolutivity.Obstacle.c18_flux_pair_sub d G u1 u2 r hFlux1 hFlux2
  exact (congrArg₂ (fun x y : ℝ => x+y) ht hf).le.trans hh

end Wiener.Resolutivity.Obstacle
end
