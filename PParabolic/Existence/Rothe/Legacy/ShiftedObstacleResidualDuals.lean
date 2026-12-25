/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.BoundedResidualDual
import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.FunctionSpaces.Sobolev.WeakGradient
import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
import PParabolic.Existence.Resolutivity.Flux.Segment
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The residual and positive dual functionals for the original shifted-obstacle data. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Wiener.Resolutivity.Obstacle

/-- The source spatial gradient of the fixed smooth obstacle. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVecL n
    (fun i => fderiv ℝ d.psiExtension y (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ)))

/-- The actual time derivative of the fixed smooth obstacle. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  fderiv ℝ d.psiExtension y (0, 1)

/-! The two smooth flux terms whose difference is the source shifted flux. -/

def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstaclePlusFluxExtension {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y)

def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleBackgroundFluxExtension {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.Equation.Internal.regularizedFlux p d.delta (d.aExtension y)

/-- The shifted flux at the obstacle gradient, using the fixed smooth extension of `a`. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstaclePlusFluxExtension d y - PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleBackgroundFluxExtension d y

/-- The classical spatial divergence, defined by the coordinate trace of the joint derivative. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  ∑ i : Fin n,
    (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d) y (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) i

private def cDataObstaclePlusDivergence {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  ∑ i : Fin n,
    (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstaclePlusFluxExtension d) y
      (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) i

private def cDataObstacleBackgroundDivergence {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  ∑ i : Fin n,
    (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleBackgroundFluxExtension d) y
      (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) i

/-- The residual formula on the original source cylinder. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (y : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d y -
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y - d.q y

/-- The obstacle flux agrees on `Q` with the source shifted flux `F(∇ψ)`. -/
private theorem cDataObstacleFluxExtension_eq_source {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (y : PParabolic.Space n × ℝ) (hy : y ∈ d.Q) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d y =
      d.F ⟨y, hy⟩ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) := by
  simp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstaclePlusFluxExtension,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleBackgroundFluxExtension, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient,
    PParabolic.ShiftedObstacleData.F, PParabolic.ShiftedObstacleData.A, PParabolic.ShiftedObstacleData.a]

/-- The regularized flux in the C data is continuously differentiable. -/
private theorem cData_regularizedFlux_contDiff_one {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ContDiff ℝ 1 (PParabolic.Equation.Internal.regularizedFlux (n := n) p d.delta) := by
  by_cases hp : p.val ≤ 2
  · have hrange := d.delta_range
    rw [if_pos hp] at hrange
    obtain ⟨hd, _⟩ := hrange
    have hpositive (z : PParabolic.HilbertVec n) : 0 < (d.delta : ℝ) ^ 2 + ‖z‖ ^ 2 := by
      positivity
    have hbase : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : PParabolic.HilbertVec n => (d.delta : ℝ) ^ 2 + ‖z‖ ^ 2) := by
      exact contDiff_const.add (contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞)))
    have hpow : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : PParabolic.HilbertVec n => ((d.delta : ℝ) ^ 2 + ‖z‖ ^ 2) ^ ((p.val - 2) / 2)) := by
      apply hbase.rpow_const_of_ne
      intro z
      exact ne_of_gt (hpositive z)
    have hformula : PParabolic.Equation.Internal.regularizedFlux p d.delta = fun z : PParabolic.HilbertVec n =>
        ((d.delta : ℝ) ^ 2 + ‖z‖ ^ 2) ^ ((p.val - 2) / 2) • z := by
      funext z
      exact PParabolic.Equation.Internal.regularizedFlux_of_pos p (NNReal.coe_pos.mpr hd) z
    rw [hformula]
    exact (hpow.smul contDiff_id).of_le (by simp)
  · have hd : d.delta = 0 := by simpa [hp] using d.delta_range
    rw [hd]
    have hz : PParabolic.Equation.Internal.regularizedFlux (n := n) p 0 = PParabolic.Equation.pFlux (n := n) p := by
      funext z
      exact PParabolic.Equation.Internal.regularizedFlux_zero_parameter p z
    rw [hz]
    exact PParabolic.Existence.Internal.Replacement.contDiff_pFlux_source p (lt_of_not_ge hp)

/-- The smooth obstacle gradient is continuously differentiable on space-time. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient_contDiff_one {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ContDiff ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d) := by
  have hpsi : ContDiff ℝ 2 d.psiExtension :=
    d.psiExtension_smooth.of_le
      (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) from
        WithTop.coe_le_coe.2 (OrderTop.le_top (2 : ℕ∞)))
  have hderiv : ContDiff ℝ 1
      (fun z : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) =>
        (fderiv ℝ d.psiExtension z.1) z.2) :=
    hpsi.contDiff_fderiv_apply (by norm_num)
  have hcoord (i : Fin n) :
      ContDiff ℝ 1 (fun y : PParabolic.Space n × ℝ =>
        (fderiv ℝ d.psiExtension y) (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) := by
    have hmap : ContDiff ℝ 1
        (fun y : PParabolic.Space n × ℝ => (y, (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ)))) := by fun_prop
    exact hderiv.comp hmap
  have hcoords' : ContDiff ℝ 1
      (fun y : PParabolic.Space n × ℝ => fun i : Fin n =>
        (fderiv ℝ d.psiExtension y) (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) :=
    contDiff_pi.mpr hcoord
  have hgradEq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d = fun y : PParabolic.Space n × ℝ =>
      PParabolic.HilbertVec.ofVecL n
        (fun i : Fin n => (fderiv ℝ d.psiExtension y) (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) := rfl
  rw [hgradEq]
  exact (PParabolic.HilbertVec.ofVecL n).contDiff.comp hcoords'

/-- The two source flux terms are C¹ on the fixed neighborhood of the closed cylinder. -/
private theorem cDataObstacleFluxParts_contDiffOn_one {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ContDiffOn ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstaclePlusFluxExtension d) d.aNeighborhood ∧
    ContDiffOn ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleBackgroundFluxExtension d) d.aNeighborhood := by
  have ha : ContDiffOn ℝ 1 d.aExtension d.aNeighborhood :=
    d.aExtension_smooth.of_le
      (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) from
        WithTop.coe_le_coe.2 (OrderTop.le_top (1 : ℕ∞)))
  have hg : ContDiffOn ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d) d.aNeighborhood :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient_contDiff_one d).contDiffOn
  have hsum : ContDiffOn ℝ 1
      (fun y => d.aExtension y + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) d.aNeighborhood := ha.add hg
  have hreg := cData_regularizedFlux_contDiff_one d
  exact ⟨hreg.comp_contDiffOn hsum, hreg.comp_contDiffOn ha⟩

/-- The source shifted flux is C¹ on the fixed neighborhood of the closed cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension_contDiffOn_one {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ContDiffOn ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d) d.aNeighborhood := by
  change ContDiffOn ℝ 1
    (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstaclePlusFluxExtension d y - PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleBackgroundFluxExtension d y)
    d.aNeighborhood
  exact (Wiener.Resolutivity.Obstacle.cDataObstacleFluxParts_contDiffOn_one d).1.sub
    (Wiener.Resolutivity.Obstacle.cDataObstacleFluxParts_contDiffOn_one d).2

private theorem cData_traceDivergence_continuousOn_closure {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : ContDiffOn ℝ 1 f d.aNeighborhood) :
    ContinuousOn (fun y : PParabolic.Space n × ℝ =>
      ∑ i : Fin n, (fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) i)
      (closure d.Q) := by
  have hdf : ContinuousOn (fderiv ℝ f) d.aNeighborhood :=
    hf.continuousOn_fderiv_of_isOpen d.aNeighborhood_open (by norm_num)
  have htrace (i : Fin n) : ContinuousOn
      (fun y : PParabolic.Space n × ℝ => (fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) i)
      d.aNeighborhood := by
    have hdirection : ContinuousOn
        (fun y : PParabolic.Space n × ℝ => fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ)))
        d.aNeighborhood := hdf.clm_apply continuousOn_const
    have hi : Continuous (fun z : PParabolic.HilbertVec n => z i) := by fun_prop
    exact hi.comp_continuousOn hdirection
  have hsum : ContinuousOn
      (fun y : PParabolic.Space n × ℝ =>
        ∑ i : Fin n, (fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) i)
      d.aNeighborhood := by
    exact continuousOn_finsetSum _ (fun i hi => htrace i)
  exact hsum.mono d.aNeighborhood_contains_closedCylinder

/-- The residual flux divergence is continuous on the closed source cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence_continuousOn_closure {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ContinuousOn (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d) (closure d.Q) := by
  change ContinuousOn (fun y : PParabolic.Space n × ℝ =>
    ∑ i : Fin n, (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d) y
      (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) i) (closure d.Q)
  exact Wiener.Resolutivity.Obstacle.cData_traceDivergence_continuousOn_closure d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension_contDiffOn_one d)

private theorem cDataObstaclePlusDivergence_continuousOn_closure {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ContinuousOn (cDataObstaclePlusDivergence d) (closure d.Q) := by
  change ContinuousOn (fun y : PParabolic.Space n × ℝ =>
    ∑ i : Fin n, (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstaclePlusFluxExtension d) y
      (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) i) (closure d.Q)
  exact cData_traceDivergence_continuousOn_closure d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstaclePlusFluxExtension d)
    (cDataObstacleFluxParts_contDiffOn_one d).1

private theorem cDataObstacleBackgroundDivergence_continuousOn_closure
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ContinuousOn (cDataObstacleBackgroundDivergence d) (closure d.Q) := by
  change ContinuousOn (fun y : PParabolic.Space n × ℝ =>
    ∑ i : Fin n, (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleBackgroundFluxExtension d) y
      (PParabolic.FunctionSpaces.Internal.basisVec i, (0 : ℝ))) i) (closure d.Q)
  exact cData_traceDivergence_continuousOn_closure d
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleBackgroundFluxExtension d) (cDataObstacleFluxParts_contDiffOn_one d).2

/-- Translation identifies the source domain with its Euclidean ball. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataDomain_eq_translate_ball {n : ℕ} (center : PParabolic.Space n) (radius : ℝ) :
    PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius = (fun x : PParabolic.Space n => x + center) '' PParabolic.euclideanBall radius := by
  ext x
  constructor
  · intro hx
    refine ⟨x - center, hx, ?_⟩
    simp
  · rintro ⟨z, hz, rfl⟩
    simpa [PParabolic.Existence.Resolutivity.Obstacle.cDataDomain] using hz

/-- The source spatial domain is bounded. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Bornology.IsBounded d.D := by
  change Bornology.IsBounded (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataDomain_eq_translate_ball]
  exact (LipschitzWith.mk_one (fun x y : PParabolic.Space n => by simp)).isBounded_image
    (PParabolic.Analysis.isBounded_euclideanBall d.radius)

/-- The source cylinder is bounded and has compact closure. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_bounded {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Bornology.IsBounded d.Q := by
  change Bornology.IsBounded (d.D ×ˢ Ioo 0 d.T)
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).prod (Metric.isBounded_Ioo 0 d.T)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_closure_compact {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsCompact (closure d.Q) :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_bounded d).isCompact_closure

/-- The continuous time derivative of the fixed smooth obstacle. -/
private theorem cDataObstacleTimeDerivative_continuous {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d) := by
  have hpsi : ContDiff ℝ 2 d.psiExtension :=
    d.psiExtension_smooth.of_le
      (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) from
        WithTop.coe_le_coe.2 (OrderTop.le_top (2 : ℕ∞)))
  have hd : ContDiff ℝ 1
      (fun z : (PParabolic.Space n × ℝ) × (PParabolic.Space n × ℝ) =>
        (fderiv ℝ d.psiExtension z.1) z.2) :=
    hpsi.contDiff_fderiv_apply (by norm_num)
  have hmap : Continuous (fun y : PParabolic.Space n × ℝ =>
      (y, ((0 : PParabolic.Space n), (1 : ℝ)))) := by fun_prop
  have heval : Continuous (fun y : PParabolic.Space n × ℝ =>
      (fderiv ℝ d.psiExtension y) ((0 : PParabolic.Space n), (1 : ℝ))) := by
    exact hd.continuous.comp hmap
  change Continuous (fun y : PParabolic.Space n × ℝ =>
    (fderiv ℝ d.psiExtension y) ((0 : PParabolic.Space n), (1 : ℝ))) at heval
  exact heval

/-- A continuous scalar field is bounded on the compact source cylinder closure. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (closure d.Q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closure d.Q, ‖f y‖ ≤ C := by
  let g : PParabolic.Space n × ℝ → ℝ := fun y => ‖f y‖
  have hg : ContinuousOn g (closure d.Q) := hf.norm
  have himage : IsCompact (g '' closure d.Q) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_closure_compact d).image_of_continuousOn hg
  obtain ⟨C, hC⟩ := himage.bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro y hy
  have hmem : g y ∈ g '' closure d.Q := ⟨y, hy, rfl⟩
  exact (hC hmem).trans (le_max_left _ _)

/-- The source cylinder is measurable. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : IsOpen d.Q := by
  change IsOpen (d.D ×ˢ Ioo 0 d.T)
  exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius |>.prod isOpen_Ioo

/-- Product measure on `Q` agrees with the source cylinder measure. -/
theorem _root_.PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    volume.restrict d.Q = (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  change volume.restrict (d.D ×ˢ Ioo 0 d.T) =
    (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
  rw [PParabolic.FunctionSpaces.spatialMeasure, PParabolic.FunctionSpaces.timeMeasure, Measure.prod_restrict,
    ← Measure.volume_eq_prod]

/-- The source spatial ball has positive measure. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    0 < volume d.D := by
  have hopenpos : Measure.IsOpenPosMeasure (volume : Measure (PParabolic.Space n)) :=
    (MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)).toIsOpenPosMeasure
  have hne : volume d.D ≠ 0 :=
    hopenpos.open_pos d.D (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨d.center, by
      change PParabolic.spatialLength (d.center - d.center) < d.radius
      simpa [PParabolic.spatialLength] using d.radius_pos⟩
  exact hne.bot_lt

/-- The source cylinder restriction is finite. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (volume.restrict d.Q) :=
  isFiniteMeasure_restrict.mpr
    ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_bounded d).measure_lt_top (μ := volume)).ne

/-- An `L∞` representative is bounded almost everywhere by its norm. -/
private theorem cData_linf_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ (∞ : ℝ≥0∞) μ) : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g‖ := by
  have htop : eLpNorm (g : α → ℝ) (∞ : ℝ≥0∞) μ ≠ (∞ : ℝ≥0∞) :=
    (Lp.memLp g).eLpNorm_ne_top
  have heq : eLpNormEssSup (g : α → ℝ) μ = ENNReal.ofReal ‖g‖ := by
    calc
      eLpNormEssSup (g : α → ℝ) μ = eLpNorm (g : α → ℝ) (∞ : ℝ≥0∞) μ :=
        (eLpNorm_exponent_top (Lp.aestronglyMeasurable g)).symm
      _ = ENNReal.ofReal ((eLpNorm (g : α → ℝ) (∞ : ℝ≥0∞) μ).toReal) :=
        (ENNReal.ofReal_toReal htop).symm
      _ = ENNReal.ofReal ‖g‖ := by rw [Lp.norm_def]
  filter_upwards [enorm_ae_le_eLpNormEssSup (g : α → ℝ) μ] with x hx
  have h : ENNReal.ofReal ‖g x‖ ≤ ENNReal.ofReal ‖g‖ := by
    simpa only [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs, heq] using hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h

/-- The fixed residual's `q` term is essentially bounded. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_q_ae_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∀ᵐ y ∂(volume.restrict d.Q), ‖d.q y‖ ≤ ‖d.q‖ :=
  Wiener.Resolutivity.Obstacle.cData_linf_ae_bound d.q

/-- The source residual formula is strongly measurable on `Q`. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_aestronglyMeasurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    AEStronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d) (volume.restrict d.Q) := by
  let _ : IsFiniteMeasure (volume.restrict d.Q) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  have htime : AEStronglyMeasurable
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d)
      (volume.restrict d.Q) :=
    (Wiener.Resolutivity.Obstacle.cDataObstacleTimeDerivative_continuous d).continuousOn.aestronglyMeasurable
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  have hdiv_cont : ContinuousOn (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d) d.Q :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence_continuousOn_closure d).mono subset_closure
  have hdiv : AEStronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d)
      (volume.restrict d.Q) :=
    hdiv_cont.aestronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction
  exact (htime.sub hdiv).sub (Lp.aestronglyMeasurable d.q)

/-- The source residual is essentially bounded on `Q`. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_ae_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂(volume.restrict d.Q),
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y‖ ≤ C := by
  obtain ⟨Ct, hCt0, hCt⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d)
    (Wiener.Resolutivity.Obstacle.cDataObstacleTimeDerivative_continuous d).continuousOn
  obtain ⟨Cd, hCd0, hCd⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence_continuousOn_closure d)
  refine ⟨Ct + Cd + ‖d.q‖, by positivity, ?_⟩
  filter_upwards [self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_q_ae_bound d] with y hy hq
  have hycl : y ∈ closure d.Q := subset_closure hy
  have ht := hCt y hycl
  have hd := hCd y hycl
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction
  calc
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d y -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y - d.q y‖ ≤
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d y‖ +
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y‖ + ‖d.q y‖ := by
      calc
        _ ≤ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d y -
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y‖ + ‖d.q y‖ := norm_sub_le _ _
        _ ≤ (‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleTimeDerivative d y‖ +
              ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y‖) + ‖d.q y‖ := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ Ct + Cd + ‖d.q‖ := by gcongr

/-- The residual belongs to source `L∞` and `Lp'` on the original cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d) ∞ (volume.restrict d.Q) ∧
    MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d) p.dual.q (volume.restrict d.Q) := by
  let _ : IsFiniteMeasure (volume.restrict d.Q) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_ae_bound d
  have hsm := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_aestronglyMeasurable d
  exact ⟨MemLp.of_bound hsm C hbound, MemLp.of_bound hsm C hbound⟩

/-- The spatial divergence in the residual is bounded on the closed cylinder. -/
private theorem cData_step1_spatial_divergence_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃ Cplus Cbackground Cshift : ℝ,
      0 ≤ Cplus ∧ 0 ≤ Cbackground ∧ 0 ≤ Cshift ∧
      ContinuousOn (cDataObstaclePlusDivergence d) (closure d.Q) ∧
      ContinuousOn (cDataObstacleBackgroundDivergence d) (closure d.Q) ∧
      ContinuousOn (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d) (closure d.Q) ∧
      ∀ y ∈ closure d.Q,
        ‖cDataObstaclePlusDivergence d y‖ ≤ Cplus ∧
        ‖cDataObstacleBackgroundDivergence d y‖ ≤ Cbackground ∧
        ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d y‖ ≤ Cshift := by
  obtain ⟨Cplus, hCplus, hplus⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (cDataObstaclePlusDivergence d) (cDataObstaclePlusDivergence_continuousOn_closure d)
  obtain ⟨Cbackground, hCbackground, hbackground⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d (cDataObstacleBackgroundDivergence d)
      (cDataObstacleBackgroundDivergence_continuousOn_closure d)
  obtain ⟨Cshift, hCshift, hshift⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence_continuousOn_closure d)
  refine ⟨Cplus, Cbackground, Cshift, hCplus, hCbackground, hCshift,
    cDataObstaclePlusDivergence_continuousOn_closure d,
    cDataObstacleBackgroundDivergence_continuousOn_closure d,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleDivergence_continuousOn_closure d, ?_⟩
  intro y hy
  exact ⟨hplus y hy, hbackground y hy, hshift y hy⟩

/-- Product Lebesgue measure on the original source cylinder. -/
abbrev _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)

/-- All source function assertions for the one fixed residual class. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (R : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  volume.restrict d.Q = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ∧
  (R : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d ∧
  MemLp (R : PParabolic.Space n × ℝ → ℝ) (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  MemLp (Lp.posPart R : PParabolic.Space n × ℝ → ℝ) (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  MemLp (R : PParabolic.Space n × ℝ → ℝ) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  MemLp (Lp.posPart R : PParabolic.Space n × ℝ → ℝ) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  MemLp (Lp.negPart R : PParabolic.Space n × ℝ → ℝ) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, Lp.posPart R y = max (R y) 0) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, Lp.negPart R y = max (-R y) 0) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ Lp.posPart R y) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, R y ≤ Lp.posPart R y) ∧
  (∀ (y : PParabolic.Space n × ℝ) (hy : y ∈ d.Q), PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d y =
    d.F ⟨y, hy⟩ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y))

/-- The bounded time-dual representations of the positive and negative parts of
this residual class. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualDualFacts {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (R : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∃ Gplus Gminus : PParabolic.FunctionSpaces.Internal.sourceTimeDual p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (Lp.posPart R) Gplus ∧
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (Lp.negPart R) Gminus ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ v : PParabolic.MixedGraph p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, 0 ≤
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v :
          PParabolic.Space n → ℝ) x) → 0 ≤ Gplus t v) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ v : PParabolic.MixedGraph p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, 0 ≤
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v :
          PParabolic.Space n → ℝ) x) → 0 ≤ Gminus t v)

/-- The complete conclusion for the original data. -/
structure _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualParentConclusion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Prop where
  exists_source_residual :
    ∃ R : Lp ℝ (∞ : ℝ≥0∞) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R ∧ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualDualFacts d R

/-- The source residual, its positive and negative parts, and their positive
dual functionals all come from the fixed `CData` object. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_residual_parent {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualParentConclusion d := by
  refine ⟨?_⟩
  let μ := (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)
  have hmeasure : volume.restrict d.Q = μ := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure] using PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d
  have hRmemCylinder := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_memLp d).1
  have hRdualCylinder := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_memLp d).2
  have hRmem : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d) (∞ : ℝ≥0∞) μ := by
    change MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d) (∞ : ℝ≥0∞)
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hRmemCylinder
  have hRdual : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d) p.dual.q μ := by
    change MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d) p.dual.q
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hRdualCylinder
  let R : Lp ℝ (∞ : ℝ≥0∞) μ := hRmem.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d)
  have hRae : (R : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d :=
    hRmem.coeFn_toLp
  have hRdual' : MemLp (R : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
    (memLp_congr_ae hRae).mpr hRdual
  have hplusDual : MemLp (Lp.posPart R : PParabolic.Space n × ℝ → ℝ) p.dual.q μ := by
    exact (memLp_congr_ae (Lp.coeFn_posPart R)).mpr hRdual'.pos_part
  have hminusDual : MemLp (Lp.negPart R : PParabolic.Space n × ℝ → ℝ) p.dual.q μ := by
    exact (memLp_congr_ae (Lp.coeFn_negPart_eq_max R)).mpr hRdual'.neg_part
  have horder : (∀ᵐ y ∂μ, 0 ≤ Lp.posPart R y) ∧
      (∀ᵐ y ∂μ, R y ≤ Lp.posPart R y) := by
    constructor
    · filter_upwards [Lp.coeFn_posPart R] with y hy
      rw [hy]
      exact le_max_right _ _
    · filter_upwards [Lp.coeFn_posPart R] with y hy
      rw [hy]
      exact le_max_left _ _
  have hplus_formula : ∀ᵐ y ∂μ, Lp.posPart R y = max (R y) 0 :=
    Lp.coeFn_posPart R
  have hminus_formula : ∀ᵐ y ∂μ, Lp.negPart R y = max (-R y) 0 :=
    Lp.coeFn_negPart_eq_max R
  obtain ⟨_G, Gplus, Gminus, _hRpair, _hRbound, hplusPair, _hplusBound,
    hminusPair, _hminusBound, hplusPos, hminusPos, _hUnique⟩ :=
    PParabolic.Existence.Internal.source_A6_dual_parent d.dimension_pos p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d) d.T d.T_pos R
  have hidentity : ∀ (y : PParabolic.Space n × ℝ) (hy : y ∈ d.Q),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleFluxExtension d y =
        d.F ⟨y, hy⟩ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) := by
    intro y hy
    exact Wiener.Resolutivity.Obstacle.cDataObstacleFluxExtension_eq_source d y hy
  refine ⟨R, ?_, ?_⟩
  · unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts
    exact ⟨hmeasure, hRae, Lp.memLp R, Lp.memLp (Lp.posPart R), hRdual', hplusDual,
      hminusDual, hplus_formula, hminus_formula, horder.1, horder.2, hidentity⟩
  · unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualDualFacts
    exact ⟨Gplus, Gminus, hplusPair, hminusPair, hplusPos, hminusPos⟩

/-- The residual and positive-part bounds and their
positive dual functionals for the original source data. -/
private theorem cData_step2_residual_bounds_and_duals {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualParentConclusion d :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_residual_parent d

end Wiener.Resolutivity.Obstacle

end
