/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Analysis.Exponent
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Data.Real.Basic
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Argument

private def c26IdentificationInput (p : PParabolic.Exponent) (n : ℕ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
  ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
    let w := F.limit g data a
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g w.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g w.u w.U ∧
    ∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(F.limit g data (seq.fields k).coefficient).U t - w.U t‖ < ε) ∧
      Tendsto (fun k =>
        (F.limit g data (seq.fields k).coefficient).G
          (F.limit g data (seq.fields k).coefficient).u) atTop (𝓝 (w.G w.u))

/-- Gradient sections and path agreement for the physical correction family. -/
private theorem c30ClaimsGradientPath {n : ℕ} (p : PParabolic.Exponent)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (hclaims : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F) :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
      (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g (F.limit g data a).G ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g (F.limit g data a).u (F.limit g data a).U := by
  delta PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims at hclaims
  rcases hclaims with ⟨hfirst, _hrest⟩
  intro g data a
  exact ⟨(hfirst g data a).1, (hfirst g data a).2.1⟩

/-- Approximation stability for the same physical correction family. -/
private def c30ApproximationFields {n : ℕ} (p : PParabolic.Exponent)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a),
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(F.limit g data (seq.fields k).coefficient).U t -
            (F.limit g data a).U t‖ < ε) ∧
      Tendsto (fun k =>
        (F.limit g data (seq.fields k).coefficient).G
          (F.limit g data (seq.fields k).coefficient).u) atTop
        (𝓝 ((F.limit g data a).G (F.limit g data a).u))

private theorem c30ClaimsApproximationFields {n : ℕ} (p : PParabolic.Exponent)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (hclaims : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F) : c30ApproximationFields p F := by
  delta PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims at hclaims
  rcases hclaims with ⟨hfirst, _hrest⟩
  intro g data a seq
  exact ((hfirst g data a).2.2.2.1 seq)

/-- Combine the limit fields with the same-family regularized pin. -/
private theorem c30FieldsToC26 {n : ℕ} (p : PParabolic.Exponent)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hpin : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R)
    (hgradientPath : ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
      (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g (F.limit g data a).G ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g (F.limit g data a).u (F.limit g data a).U)
    (happrox : c30ApproximationFields p F) :
    c26IdentificationInput p n F R := by
  refine ⟨hpin, ?_⟩
  intro g data a
  refine ⟨(hgradientPath g data a).1, (hgradientPath g data a).2, ?_⟩
  intro seq
  exact happrox g data a seq

/-- The physical correction hypotheses supply the limit identification for the
same families of corrections and regularized corrections. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Argument.negative_c30_c26_identification {n : ℕ} (p : PParabolic.Exponent)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
        (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g w.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g w.u w.U ∧
        ∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
              ‖(F.limit g data (seq.fields k).coefficient).U t - w.U t‖ < ε) ∧
          Tendsto (fun k =>
            (F.limit g data (seq.fields k).coefficient).G
              (F.limit g data (seq.fields k).coefficient).u) atTop
            (𝓝 (w.G w.u)) := by
  change Wiener.Resolutivity.Argument.c26IdentificationInput p n F R
  exact Wiener.Resolutivity.Argument.c30FieldsToC26 p F R h30.2.1
    (Wiener.Resolutivity.Argument.c30ClaimsGradientPath p Cen Cst F h30.1)
    (Wiener.Resolutivity.Argument.c30ClaimsApproximationFields p Cen Cst F h30.1)

end Wiener.Resolutivity.Argument
end
