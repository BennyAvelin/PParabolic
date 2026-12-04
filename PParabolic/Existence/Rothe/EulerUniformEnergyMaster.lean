/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerUniformProviders
public import PParabolic.Existence.Rothe.EulerUniformDualEnergy
public import PParabolic.Existence.Rothe.EulerHTimeBounds
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The complete uniform energy and growth inputs for one abstract Euler family. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal BigOperators Wiener.Existence.Rothe
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformEnergyMasterGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformEnergyMasterGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformEnergyMasterDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformEnergyMasterDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

set_option maxHeartbeats 10000000 in
/-- The actual Euler family for a fixed evolution record has uniform source,
penalty, flux, and graph-energy bounds over all meshes and penalty parameters. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformEnergyMaster {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ cp Cp K B C D E F G J Z : ℝ,
      cp = d.c ∧ Cp = d.C ∧
      0 < cp ∧ 0 < Cp ∧ 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F ∧
      0 ≤ G ∧ 0 ≤ J ∧ 0 ≤ Z ∧
      (∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellPhysicalLoad d v N hN k ≤
          PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val) + G *
            (∫ t in PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k,
              (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q
                    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
                (eLpNorm (fun x => d.coefficient (x,t)) p.dual.q
                    (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate)
              ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
        (∫ y, ‖PParabolic.RotheData.fullF d y
          (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
            ∂PParabolic.Existence.Rothe.productMeasure d) ≤
          J * (d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN * ‖u k.succ‖ ^ p.val)) ∧
      (2 < p.val → ∀ v : d.V,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ∧
        (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          Z * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖) ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        ∃ s : PParabolic.Existence.Internal.Existence.Rothe.EulerSourceDualEnergyPath d cp K B C D E F epsilon he N hN,
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d N hN s.u t.val)‖ ^ p.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2) ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN s.u t.val‖ ^ p.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
            d.T * (2 * (d.T * (B + K))) ^ (p.val / 2) := by
  obtain ⟨cp, Cp, K, B, C, D, E, F, hcpEq, hCpEq, hcp, hCp,
    hK, hB, hC, hD, hE, hF, hsource⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceDualEnergy d
  obtain ⟨G, J, Z, hG, hJ, hZ, hproviders⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.eulerUniformAdditionalProviders d
  rcases hproviders with ⟨hload, hflux, hfinite⟩
  refine ⟨cp, Cp, K, B, C, D, E, F, G, J, Z,
    hcpEq, hCpEq, hcp, hCp, hK, hB, hC, hD, hE, hF, hG, hJ, hZ,
      (by
        intro v N hN k
        simpa only [← hcpEq] using hload v N hN k),
      hflux, hfinite, ?_⟩
  intro epsilon he N hN
  obtain ⟨s⟩ := hsource epsilon he N hN
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hknots : ∀ k : Fin (N+1), ‖j (s.u k)‖ ^ 2 ≤ 2 * (d.T * (B + K)) := by
    intro k
    have h := s.knotBudget k
    change ‖j (s.u k)‖ ^ 2 / 2 ≤ d.T * (B + K) at h
    have h' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h
    calc
      _ ≤ (d.T * (B + K)) * 2 := h'
      _ = 2 * (d.T * (B + K)) := by ring
  have htime := PParabolic.Existence.Internal.Existence.Rothe.eulerSourceHTimeBounds d N hN s.u
    (2 * (d.T * (B + K))) hknots
  exact ⟨s, htime.1, htime.2⟩

end Wiener.Existence.Rothe
end
