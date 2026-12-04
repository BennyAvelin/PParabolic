/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FamilyErrorGap
public import PParabolic.Existence.Rothe.RotheExtractionGapLimit
public import PParabolic.Existence.Rothe.RotheUniqueEuler
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Convergence of the selected interpolation errors. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1SelectedGapXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1SelectedGapXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1SelectedGapXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X := (PParabolic.Existence.Internal.Existence.Rothe.rx1SelectedGapXSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1SelectedGapVAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1SelectedGapVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1SelectedGapVModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.V := (PParabolic.Existence.Internal.Existence.Rothe.rx1SelectedGapVSpace d).toModule

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_selected_gap {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (C : ℝ)
    (u : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V) (bar hat : ℕ → d.X)
    (b der : ℕ → d.XStar)
    (flux : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hmaps : PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d P G)
    (hdata :
      (∀ j, PParabolic.Existence.Internal.Existence.Rothe.c6JointFamilyRow d epsilon he C j (u j) (bar j) (hat j)
        (b j) (der j) (flux j) (err j) G) ∧
      (∀ j, u j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (j + 1)
        (Nat.le_add_left 1 j)))
    (sigma : ℕ → ℕ) (hsigma : StrictMono sigma) :
    (∀ j, MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (sigma j + 1) (by omega)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (sigma j + 1) (by omega)
            (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val))
      2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
    Tendsto (fun j => lpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (sigma j + 1) (by omega)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (sigma j + 1) (by omega)
            (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val))
      2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) atTop (𝓝 0) := by
  have herrors := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_family_error_gap d epsilon he C u bar hat b der flux err
    P G hmaps hdata.1
  have herr : ∀ j, (err (sigma j) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (sigma j + 1) (Nat.le_add_left 1 (sigma j))
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1)
            (Nat.le_add_left 1 (sigma j))) t -
        PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (sigma j + 1)
          (Nat.le_add_left 1 (sigma j))
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1)
            (Nat.le_add_left 1 (sigma j))) t)) := by
    intro j
    have hk := congrArg
      (fun knots : Fin ((sigma j + 1) + 1) → d.V =>
        fun t : ℝ => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (sigma j + 1)
            (Nat.le_add_left 1 (sigma j)) knots t -
          PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (sigma j + 1)
            (Nat.le_add_left 1 (sigma j)) knots t)) (hdata.2 (sigma j))
    exact (herrors.1 (sigma j)).trans
      (Filter.Eventually.of_forall (fun t => congrFun hk t))
  exact PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_gap_limit hn d epsilon he sigma hsigma
    (fun j => err (sigma j)) herr C (fun j => (herrors.2 (sigma j)).2.2)

end Wiener.Existence.Rothe
end
