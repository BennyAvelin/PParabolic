/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheCommonSourceLimits
public import PParabolic.Existence.Rothe.RotheExtractionBalanceDerivative
public import PParabolic.Existence.Rothe.RotheExtractionMaps
public import PParabolic.Existence.Rothe.RotheExtractionQAverage
public import PParabolic.Existence.Rothe.RotheExtractionSelectedGap
public import PParabolic.Existence.Rothe.RotheExtractionStageE
public import PParabolic.Existence.Rothe.RotheExtractionTimeBridge
public import PParabolic.Existence.Rothe.RotheExtractionWeakOutput
public import PParabolic.Existence.Rothe.RotheSourceBound
public import PParabolic.Existence.Rothe.JointMaps
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Assemble the common limits, balance and weak derivative into the extraction stage. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyVAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyVAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyVAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyVSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyXModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyXSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyDualAdd d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyDualSpace d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyXStarModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.XStar :=
  (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyXStarSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyVTimeAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup
      (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyVAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyVTimeSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ
      (Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) d.V inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyVAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyVSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyDualTimeAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyDualAdd d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyDualTimeSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rx1AssemblyDualSpace d) ⟨p.dual.q_one_lt.le⟩

/-- The index shift used to turn a selected subsequence into positive mesh sizes. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionIndex (sigma : ℕ → ℕ) : ℕ → ℕ := fun j => sigma j + 1

/-- A strictly increasing index sequence remains strictly increasing after the shift. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_index_strict {sigma : ℕ → ℕ}
    (hsigma : StrictMono sigma) : StrictMono (PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionIndex sigma) := by
  intro i j hij
  have hs := hsigma hij
  simp only [PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionIndex]
  omega

/-- Uniformly bounded affine interpolants remain bounded after time restriction. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_affine_bound {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (C : ℝ) (sigma : ℕ → ℕ)
    (knots : ∀ j : ℕ, Fin ((j + 1) + 1) → d.V)
    (hat : ℕ → d.X)
    (hcanonical : ∀ j, knots j = PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he
      (j + 1) (by omega))
    (hhatID : ∀ j,
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((hat j : ℝ → d.V) t)) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (j + 1) (by omega) (knots j))
    (hhatBound : ∀ j, ‖hat j‖ ≤ max C (Real.rpow C (1 / p.val))) :
    ∃ M : ℝ, ∀ j, ‖@PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p d.T d.T_pos (sigma j + 1) (by omega)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega))‖ ≤ M := by
  let R : d.X →L[ℝ] Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) :=
    PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d
  have hnorm (z : d.X) : ‖R z‖ = ‖z‖ := by
    change ‖Lp.compMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T) z‖ = ‖z‖
    exact Lp.norm_compMeasurePreserving z (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeSubtypeMeasurePreserving d.T)
  refine ⟨max C (Real.rpow C (1 / p.val)), ?_⟩
  intro j
  have hhatID' :
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((hat (sigma j) : ℝ → d.V) t)) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (sigma j + 1) (by omega)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) := by
    simpa only [hcanonical (sigma j)] using hhatID (sigma j)
  have hEq : R (hat (sigma j)) = @PParabolic.Existence.Internal.Existence.Rothe.rotheAffineKnotsLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p d.T d.T_pos (sigma j + 1) (by omega)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) := by
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_hat_eq d (sigma j + 1) (by omega)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega))
      (hat (sigma j)) hhatID'
  calc
    _ = ‖R (hat (sigma j))‖ := congrArg norm hEq.symm
    _ = ‖hat (sigma j)‖ := hnorm (hat (sigma j))
    _ ≤ max C (Real.rpow C (1 / p.val)) := hhatBound (sigma j)

set_option maxHeartbeats 500000 in
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_from_common_limits {n : ℕ} {p : PParabolic.Exponent}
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
    PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionStageE d
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) epsilon he := by
  have hp := PParabolic.Existence.Internal.Existence.Rothe.rothe_c6_source_family_properties hn d epsilon he C u bar hat b der
    flux err G hC P hmaps hdata.1
  have hweak := PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_weak_output d epsilon he C u bar hat b der
    flux err G hC P hmaps hdata sigma U D B hcommon
  have hbd := PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_balance_derivative hn d epsilon he C u bar hat b der
    flux err G hC P hmaps hdata sigma U D B hcommon
  have hbalance := hbd.1
  have hderivative := hbd.2
  have haffine := PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_affine_bound hn d epsilon he C sigma u hat
    hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
  have hgap := PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_selected_gap hn d epsilon he C u bar hat b der
    flux err G P hmaps hdata sigma hcommon.1
  refine ⟨(fun j => sigma j + 1), (fun j => Nat.le_add_left 1 (sigma j)),
    PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionV d U, PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d D,
    PParabolic.Existence.Internal.Existence.Rothe.rotheExtractionRestrictionDual d B, ?_⟩
  exact ⟨PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_index_strict hcommon.1, haffine, hgap.2, hbalance.1,
    PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_qAverage_limit d sigma hcommon.1,
    hweak.1, hweak.2.1, hweak.2.2.1, hweak.2.2.2, hbalance.2, hderivative⟩

end Wiener.Existence.Rothe
end
