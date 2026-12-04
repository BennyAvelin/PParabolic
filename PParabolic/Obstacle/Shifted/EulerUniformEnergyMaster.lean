/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerEnergyCore
import PParabolic.Obstacle.Shifted.EulerUniformDualEnergy
import PParabolic.Obstacle.Shifted.EulerUniformProviders
import PParabolic.Obstacle.Shifted.EulerHTimeBounds
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformEnergyMasterGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformEnergyMasterGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformEnergyMasterDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformEnergyMasterDualNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

/-- Uniform source-energy master with one Euler family for each discretization. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformEnergyMaster (p : PParabolic.Exponent) :
    ∃ cp Cp : ℝ, 0 < cp ∧ 0 < Cp ∧ ∀ {n : ℕ} (_hn : 1 ≤ n)
      (center : PParabolic.Space n) (radius A Delta H QH : ℝ) (_hA : 0 ≤ A) (_hDelta : 0 ≤ Delta) (_hH : 0 ≤ H),
    ∃ K B C D E F G J Z : ℝ,
      0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ 0 ≤ F ∧ 0 ≤ G ∧ 0 ≤ J ∧ 0 ≤ Z ∧
      ∀ (d : PParabolic.ShiftedObstacleData n p), d.center = center → d.radius = radius → (d.delta : ℝ) ≤ Delta →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A ∧ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y‖ ≤ H) →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, |d.q y| + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤ QH) →
      (2 < p.val → ∀ v : d.V,
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ∧
        (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 - 1 / p.val) *
            ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
          Z * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖) ∧
      (∀ (v : d.V) (N : ℕ) (hN : 1 ≤ N) (k : Fin N),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d v N hN k ≤
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp / 2 * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val) + G *
          (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
            (1 + (eLpNorm (fun x => d.q (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate +
              (eLpNorm (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) p.dual.q
                (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal ^ p.conjugate) ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V),
        (∫ y, ‖PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u y.2) y.1)‖ ^ p.conjugate
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
        J * (d.T + ∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val)) ∧
      let W : ℝ := C * ((d.T * (B + K)) / (cp / 2) +
        d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))
      let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        ∃ u : Fin (N+1) → d.V, (u 0 = 0 ∧
          (∀ k : Fin N,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
          (∀ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellKnotEnergy d N u k +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * (cp * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u k.succ)‖ ^ p.val) ≤
          (∫ t in PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
            ∫ x, Cp * (‖d.aExtension (x,t)‖ ^ p.val + (d.delta : ℝ) ^ p.val)
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerCellPhysicalLoad d (u k.succ) N hN k) ∧
          (∀ j, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerKnotHalf d N u j ≤ d.T * (B + K)) ∧
          (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerJumpHalf d N u k) ≤ d.T * (B + K) ∧
          (∑ k : Fin N, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerGradCell d cp N hN u k) ≤ d.T * (B + K) ∧
          (∑ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN * ‖u k.succ‖ ^ p.val) ≤
          W ∧
          MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
          MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T =>
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val =
            j
              (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))) ∧
        ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile d.T_pos hN u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          W ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          D * (d.T + W) ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerBAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          E * (d.T + W) ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
          (2 : ℝ) ^ p.conjugate *
            ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerQNorm d t.val ^ p.conjugate
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) + F *
              (d.T + W)) ∧
          (∀ t : Set.Ioc (0 : ℝ) d.T,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u t =
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDualDifference d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (D := d.D)
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t)) ∧
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
            ‖j (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.val)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤
              d.T * (2 * (d.T * (B + K))) ^ (p.val / 2)) ∧
          ((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ d.T * (2 * (d.T * (B + K))) ^ (p.val / 2))) := by
  have hbase0 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformControlledDualEnergy p
  obtain ⟨cp, Cp, hcp, hCp, hbase⟩ := hbase0
  refine ⟨cp, Cp, hcp, hCp, ?_⟩
  intro n hn center radius A Delta H QH hA hDelta hH
  have hdata := hbase hn center radius A Delta H QH hA hDelta hH
  obtain ⟨K, B, C, D, E, F, hK, hB, hC, hD, hE, hF, hfam⟩ := hdata
  have hmore := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformAdditionalProviders hn p center radius A Delta cp hA hDelta hcp
  obtain ⟨G, J, Z, hG, hJ, hZ, hproviders⟩ := hmore
  refine ⟨K, B, C, D, E, F, G, J, Z, hK, hB, hC, hD, hE, hF, hG, hJ, hZ, ?_⟩
  intro d hc hr hdel hprod hQ
  have ha : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ‖d.aExtension y‖ ≤ A := hprod.mono fun _ h => h.1
  have hs := hproviders d hc hr hdel ha
  have habs := hs.1
  have hflux := hs.2.1
  have hfinite := hs.2.2
  refine ⟨hfinite, habs, hflux, ?_⟩
  dsimp only
  intro epsilon hp N hN
  have hu := hfam d hc hr hdel hprod hQ epsilon hp N hN
  cases hu with
  | intro u hc0 =>
    have hu0 := hc0.1
    have hc1 := hc0.2
    have hstep := hc1.1
    have hc2 := hc1.2
    have hcell := hc2.1
    have hc3 := hc2.2
    have hknots := hc3.1
    have hc4 := hc3.2
    have hjump := hc4.1
    have hc5 := hc4.2
    have hgrad := hc5.1
    have hc6 := hc5.2
    have hgraph := hc6.1
    have hc7 := hc6.2
    have hbar := hc7.1
    have hc8 := hc7.2
    have hhat := hc8.1
    have hc9 := hc8.2
    have hhatid := hc9.1
    have hc10 := hc9.2
    have hhatbound := hc10.1
    have hc11 := hc10.2
    have hP := hc11.1
    have hc12 := hc11.2
    have hBop := hc12.1
    have hc13 := hc12.2
    have hderivBound := hc13.1
    have hc14 := hc13.2
    have hderiv := hc14
    have hHknots : ∀ k : Fin (N+1),
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k)‖ ^ 2 ≤
          2 * (d.T * (B + K)) := by
      intro k
      have h := hknots k
      change ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k)‖ ^ 2 / 2 ≤ d.T * (B + K) at h
      linarith only [h]
    have hHtime := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceHTimeBounds d N hN u (2 * (d.T * (B + K))) hHknots
    exact ⟨u, ⟨hu0, hstep, hcell, hknots, hjump, hgrad, hgraph, hbar, hhat, hhatid⟩,
      hhatbound, hP, hBop, hderivBound, hderiv, hHtime.1, hHtime.2⟩

end Wiener.Resolutivity.Obstacle
end
