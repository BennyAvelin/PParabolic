/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheExtractionDerivative
public import PParabolic.Existence.Rothe.RotheExtractionRestriction
public import PParabolic.Existence.Rothe.RotheExtractionSourceFamilyFolded
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The common derivative identity on the time subtype. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputVAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputVAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputVAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputVSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputXSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputDualAdd d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rx1DerivativeOutputXStarSpace d).toModule

set_option maxHeartbeats 500000 in
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_derivative_output {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hC : 0 ≤ C)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d P G)
    (hdata :
      (∀ j, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
        (b j) (der j) (flux j) (err j) G) ∧
      (∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
        (Nat.le_add_left 1 j)))
    (sigma : ℕ → ℕ) (U : d.X) (D B : d.XStar)
    (hcommon : StrictMono sigma ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun j => L (bar (sigma j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun j => L (hat (sigma j))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (der (sigma j))) atTop (𝓝 (L D))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun j => L (b (sigma j))) atTop (𝓝 (L B)))) :
    ∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d D) t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          ((PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d U) t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  have hp := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_source_family_properties hn d epsilon he C u bar hat b der
    flux err G hC P hmaps hdata.1
  have hd := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_common_derivative hn d epsilon he u hat der
    hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2.1 sigma U D
    hcommon.2.2.2.1 hcommon.2.2.1
  have hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => U.1 t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d U) t) := by
    exact (Lp.coeFn_compMeasurePreserving U
      (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T)).symm
  have hD : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => D.1 t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d D) t) := by
    exact (Lp.coeFn_compMeasurePreserving D
      (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T)).symm
  exact PParabolic.Existence.Internal.Existence.Rothe.rothe_source_derivative_to_subtype d U D
    (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d U) (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d D) hU hD hd

end Wiener.Existence.Rothe
end
