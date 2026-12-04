/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle


attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219bBaseModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

/-- Type of the joint value map on the source Bochner space. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Type :=
  d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

/-- Type of the joint gradient map on the source Bochner space. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Type :=
  d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

/-- Source time-Bochner solution carrier. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Type := d.X

/-- Source time-Bochner derivative carrier. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Type := d.XStar

/-- Continuous source H-path carrier. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Type :=
  PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T

/-- Source value-map section identity for the fixed product representative. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) where
  holds : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
    P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x

/-- Source gradient-map section identity for the fixed product representative. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) where
  holds : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
    G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x

/-- The fixed joint value and gradient maps. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d
  G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d

/-- The section identities for one fixed pair of joint maps. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) where
  value_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d maps.P
  gradient_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d maps.G

/-- An X element, a time-derivative element in `XStar`, and an `H` path. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d
  derivative : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType d
  U : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d

/-- Source sequences, selected sequences, and designated objects, with
equalities identifying each selected sequence with its source subsequence. The
record alone does not assert convergence. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  subseq : ℕ → ℕ
  uSource : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d
  uSeq : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d
  u : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d
  duSource : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType d
  duSeq : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType d
  du : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType d
  xiSource : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  muSource : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  USource : ℕ → ℝ → d.H
  USeq : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d
  U : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d
  selected_u : ∀ k, uSeq k = uSource (subseq k)
  selected_du : ∀ k, duSeq k = duSource (subseq k)
  selected_xi : ∀ k, xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] xiSource (subseq k)
  selected_mu : ∀ k, muSeq k = muSource (subseq k)
  selected_path : ∀ k (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
    USeq k t = USource (subseq k) t.val

/-- The source time-inclusion of the selected solution. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolTimeValueType {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :=
  Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolTimeValueType d :=
  PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T w

/-- The source representative agrees with the continuous path associated with the selected limit. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d) (U : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d) where
  holds :
    ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolTimeValueType d) : ℝ → d.H) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => if ht : t ∈ Set.Ioo 0 d.T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)

/-- The time-dual test pairing occurring in the selected derivative identity. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimePairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (du : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType d) (v : d.V) (φ : ℝ → ℝ) : ℝ :=
  ∫ t, du t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T

/-- The source-state test pairing in the selected derivative identity. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolStatePairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d) (v : d.V) (φ : ℝ → ℝ) : ℝ :=
  ∫ t, inner ℝ
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T w t)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t
    ∂PParabolic.FunctionSpaces.timeMeasure d.T

/-- The selected `d.XStar` object is the distributional time derivative of its
continuous `H` representative. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolDerivativeSpec {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d) (du : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType d) where
  holds : ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimePairing d du v φ = -PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolStatePairing d w v φ

/-- Maps, path, and derivative attached to a selected-limit record. This
structure records no source equation, extraction, or convergence property by
itself, and is not a solution carrier. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d
  map_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps
  c11Limits : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d
  objects : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d
  objects_are_c11_limits : objects = {
    w := c11Limits.u
    derivative := c11Limits.du
    U := c11Limits.U
  }
  path_agrees : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d objects.w objects.U
  derivative_spec : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolDerivativeSpec d objects.w objects.derivative

/-- Zero initial trace for the selected continuous path. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolInitial {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d) where
  holds : base.objects.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0

/-- Obstacle bound for the selected limit. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolObstacle {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d) where
  holds : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P w y

/-- Boundedness and nonnegativity of the selected reaction. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolReactionBounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (reaction : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) where
  holds : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    0 ≤ reaction y ∧ reaction y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y

/-- Left side of the weak equation for the fixed source data and maps. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d)
    (du : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType d) : d.X → ℝ :=
  fun v => (∫ t, du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w y))
      (G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

/-- Right side of the weak equation for the fixed source data and maps. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationRhs {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (reaction : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    d.X → ℝ :=
  fun v => ∫ y, (d.q y + reaction y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

/-- Weak equation with the source shifted flux. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolEquation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d) (du : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType d)
    (reaction : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) where
  holds : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs d G w du = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationRhs d P reaction

/-- Complementarity for the reaction and obstacle solution. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolContact {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d)
    (reaction : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) where
  holds : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    reaction y * (P w y - d.psiExtension y) = 0

/-- The complete regularized-solution conclusions at the fixed data and selected limit. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d) where
  reaction : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  reaction_is_selected_c11_limit : reaction = base.c11Limits.mu
  initial : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolInitial d base
  obstacle : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolObstacle d base.maps.P base.objects.w
  reaction_bounds : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolReactionBounds d reaction
  equation : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolEquation d base.maps.P base.maps.G base.objects.w
    base.objects.derivative reaction
  contact : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolContact d base.maps.P base.objects.w reaction

/-- Residual in the variational inequality for the fixed source objects. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d) (du : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType d) (v : d.X) : ℝ :=
  (∫ t, du t ((v - w).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
    ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G w y))
      (G (v - w) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
    ∫ y, d.q y * P (v - w) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d

/-- The variational inequality for every source-feasible competitor. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolVariational {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d) (du : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType d) where
  holds : ∀ v : d.X,
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P v y) →
    0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d P G w du v

/-- The variational-inequality conclusions include the residual, reaction bound,
and contact condition for the same data and source objects. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d) (c14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14 d base) where
  variational : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolVariational d base.maps.P base.maps.G base.objects.w
    base.objects.derivative
  residual_equation : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolEquation d base.maps.P base.maps.G base.objects.w
    base.objects.derivative c14.reaction
  reaction_bounds : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolReactionBounds d c14.reaction
  contact : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolContact d base.maps.P base.objects.w c14.reaction

end Wiener.Resolutivity.Obstacle
end
