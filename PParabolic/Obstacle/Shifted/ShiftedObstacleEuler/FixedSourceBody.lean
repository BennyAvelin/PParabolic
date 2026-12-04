/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.FluxBridge
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory
open scoped ENNReal Topology

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointOutput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (C : ℝ) : Prop :=
    ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X)
      (bN dN : d.XStar)
      (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
      (u 0 = 0 ∧ ∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
      ((↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) ∧
      ((fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) ∧
      (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) ∧
      (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u ∧
      ((flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap barX y))) ∧
      (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)) ∧
      Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩,
          Finset.mem_univ _⟩
          (fun k : Fin N => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ)‖ ^ 2) +
        ∑ k : Fin N,
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
        Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C ∧
      ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ C ∧
      ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
        ∑ k : Fin N,
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ∧
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
        ∑ k : Fin N,
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤
        C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN

private theorem c6JointOutput_of_raw {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ w : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
      ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        Gmap w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.val t) x)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (C : ℝ)
    (hraw :
    ∃ (u : Fin (N + 1) → d.V) (barX hatX : d.X)
      (bN dN : d.XStar)
      (flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (err : Lp (PParabolic.FunctionSpaces.ValueLp d.D) 2 (PParabolic.FunctionSpaces.timeMeasure d.T)),
      (u 0 = 0 ∧ ∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ∧
      ((↑barX : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) ∧
      ((fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d ((↑hatX : ℝ → d.V) t)) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) ∧
      (bN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) ∧
      (dN : ℝ → StrongDual ℝ d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u ∧
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u ∧
      (err : ℝ → PParabolic.FunctionSpaces.ValueLp d.D) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t -
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t)) ∧
      Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩,
          Finset.mem_univ _⟩
          (fun k : Fin N => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ)‖ ^ 2) +
        ∑ k : Fin N,
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 +
        Real.rpow ‖barX‖ p.val + Real.rpow ‖hatX‖ p.val ≤ C ∧
      ‖bN‖ + ‖dN‖ + ‖flux‖ ≤ C ∧
      ‖err‖ ^ 2 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
        ∑ k : Fin N,
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ∧
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / 3) *
        ∑ k : Fin N,
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerC6HInclusion d (u k.succ - u k.castSucc)‖ ^ 2 ≤
        C * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointOutput d Gmap epsilon he N hN C := by
  obtain ⟨u, bar, hat, b, der, flux, err, hu, hb, hh, hB, hD, hF, hE,
    henergy, hdual, herror, htail⟩ := hraw
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let rxf4RawSpatialFinite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let rxf4RawTimeFinite : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hFsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (flux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (x,t) = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEulerBarFlux d N hN u (x,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hF)
  have hjoint := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheC6_flux_joint_representation d N hN u bar hb Gmap hG flux hFsections
  exact ⟨u, bar, hat, b, der, flux, err, hu, hb, hh, hB, hD, hjoint, hE,
    henergy, hdual, herror, htail⟩

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFixedSource (p : PParabolic.Exponent) {n : ℕ} (_hn : 1 ≤ n)
    (center : PParabolic.Space n) (radius T : ℝ) (_hT : 0 < T)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (delta : NNReal) (qNorm hNorm : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6DataMatch p center radius T aQ delta qNorm hNorm d →
    ∀ (_P : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (Gmap : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      (∀ w : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
        ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          _P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x) →
      (∀ w : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T,
        ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
          Gmap w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.val t) x) →
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointOutput d Gmap epsilon he N hN C

/-- Joint source Euler output, with the source constant fixed before the
represented data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFixedSource_from_production {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (center : PParabolic.Space n) (radius T : ℝ) (hT : 0 < T)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (delta : NNReal) (qNorm hNorm : ℝ) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFixedSource p hn center radius T hT aQ delta qNorm hNorm := by
  obtain ⟨C, hC, hrows⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6EulerExistenceAndBounds p hn center radius T hT aQ delta qNorm hNorm
  refine ⟨C, hC, ?_⟩
  intro d hd P G _hP hG epsilon he N hN
  exact Wiener.Resolutivity.Obstacle.c6JointOutput_of_raw d G hG epsilon he N hN C
    (hrows d hd epsilon he N hN)

end Wiener.Resolutivity.Obstacle
end
