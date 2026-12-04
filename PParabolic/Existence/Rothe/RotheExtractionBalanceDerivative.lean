/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheExtractionBalanceCompose
public import PParabolic.Existence.Rothe.RotheExtractionDerivativeOutput
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The cell balance and weak derivative on one common subsequence. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeVAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeVAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeVAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeVSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeXSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeDualAdd d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rx1BalanceDerivativeXStarSpace d).toModule

set_option maxHeartbeats 500000 in
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_balance_derivative {n : ℕ} {p : PParabolic.Exponent}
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
  ((∀ j, PParabolic.Existence.Internal.Existence.Rothe.sourceEulerDStepLp d (sigma j + 1) (Nat.le_add_left 1 (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j))) +
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerBStepLp d epsilon he (sigma j + 1) (Nat.le_add_left 1 (sigma j))
        (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1)
          (Nat.le_add_left 1 (sigma j))) =
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQAverage d (sigma j + 1) (Nat.le_add_left 1 (sigma j))) ∧
    PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d D + PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d B =
      PParabolic.Existence.Internal.Existence.Rothe.sourceEulerQRestricted d) ∧
  (∀ (v : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d D) t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          ((PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d U) t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) := by
  constructor
  · exact PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_balance_outputs hn d epsilon he C u bar hat b der flux err G
      hC P hmaps hdata sigma U D B hcommon
  · exact PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_derivative_output hn d epsilon he C u bar hat b der flux err G
      hC P hmaps hdata sigma U D B hcommon

end Wiener.Existence.Rothe
end
