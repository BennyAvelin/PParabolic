/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FixedData
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.JointMapData
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.FluxBridge
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Topology Wiener.Existence.Rothe
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputVAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputFactQ {p : PParabolic.Exponent} : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputFactDualQ {p : PParabolic.Exponent} : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputVAdd d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputVAdd d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputVSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputDualAdd d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.c6JointOutputDualSpace d) ⟨p.dual.q_one_lt.le⟩

/-- A fixed-mesh generic Euler output with its value and gradient map representatives. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (C : ℝ) : Prop :=
    ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X)
      (bN dN : d.XStar)
      (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
      (err : Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
      (u 0 = 0 ∧ ∀ k : Fin N,
        PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) k) ∧
      ((↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) ∧
      ((fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) ∧
      ((↑bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u)) ∧
      ((↑dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u) ∧
      ((flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
        (fun y => PParabolic.RotheData.fullF d y (Gmap barX y))) ∧
      ((↑err : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
          PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t))) ∧
      Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩,
          Finset.mem_univ _⟩
          (fun k : Fin N => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ)‖ ^ 2) +
        ∑ k : Fin N,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
        Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C ∧
      ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ C ∧
      ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3) *
        ∑ k : Fin N,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ∧
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3) *
        ∑ k : Fin N,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤
        C * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN

/-- Uniform output for one abstract datum and its compatible value and gradient maps. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointFixedSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Pmap : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Rothe.productMeasure d))
      (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d)),
      PParabolic.Existence.Internal.Existence.Rothe.c6C10JointMapData d Pmap Gmap →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        PParabolic.Existence.Internal.Existence.Rothe.c6JointOutput d Gmap epsilon he N hN C

/-- Identify the Euler interpolant's flux as a joint space–time representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointOutput_of_raw {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (Gmap : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Rothe.productMeasure d))
    (hG : ∀ w : d.X,
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        Gmap w (x,t) = PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (w.val t) x)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (C : ℝ)
    (hraw :
    ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X)
      (bN dN : d.XStar)
      (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Rothe.productMeasure d))
      (err : Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
      (u 0 = 0 ∧ ∀ k : Fin N,
        PParabolic.Existence.Internal.Existence.Rothe.eulerDCell d N hN u k + PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerC6QDualElement d) k) ∧
      ((↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u) ∧
      ((fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u) ∧
      (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerPPath d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath d epsilon he N hN u) ∧
      (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath d N hN u ∧
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Rothe.productMeasure d]
        PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u ∧
      (err : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t -
          PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u t)) ∧
      Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩,
          Finset.mem_univ _⟩
          (fun k : Fin N => ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ)‖ ^ 2) +
        ∑ k : Fin N,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
        Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C ∧
      ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ C ∧
      ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3) *
        ∑ k : Fin N,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ∧
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN / 3) *
        ∑ k : Fin N,
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤
        C * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) :
    PParabolic.Existence.Internal.Existence.Rothe.c6JointOutput d Gmap epsilon he N hN C := by
  obtain ⟨u, barX, hatX, bN, dN, flux, err, hu, hbar, hhat, hb, hd, hflux,
    herr, henergy, hdual, herror, htail⟩ := hraw
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hfluxSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) = PParabolic.Existence.Internal.Existence.Rothe.eulerBarFlux d N hN u (x,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hflux)
  have hjoint := PParabolic.Existence.Internal.Existence.Rothe.rotheC6_flux_joint_representation d N hN u barX hbar Gmap hG
    flux hfluxSections
  exact ⟨u, barX, hatX, bN, dN, flux, err, hu, hbar, hhat, hb, hd, hjoint, herr,
    henergy, hdual, herror, htail⟩

/-- The fixed-data Euler construction gives uniform bounds and a joint flux representative. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6JointFixedSource_from_production {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : PParabolic.Existence.Internal.Existence.Rothe.c6JointFixedSource d := by
  obtain ⟨C, hC, hproduction⟩ := PParabolic.Existence.Internal.Existence.Rothe.c6EulerExistenceAndBounds d
  refine ⟨C, hC, ?_⟩
  intro Pmap Gmap hmaps epsilon he N hN
  obtain ⟨u, barX, hatX, bN, dN, flux, err, hrelation, hbar, hhat,
      hb, hd, hflux, herr, henergy, hdual, herror, htail⟩ :=
    (hproduction epsilon he N hN).source_at
  exact PParabolic.Existence.Internal.Existence.Rothe.c6JointOutput_of_raw d Gmap hmaps.2 epsilon he N hN C
    ⟨u, barX, hatX, bN, dN, flux, err,
      ⟨hrelation.initial_eq, hrelation.cell_eq⟩, hbar.holds, hhat.holds, hb, hd,
      hflux, herr, henergy, hdual, herror, htail⟩

end Wiener.Existence.Rothe
end
