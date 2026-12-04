/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPaths
import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorBridge
import PParabolic.Analysis.Monotone.EulerUniqueness
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.UniqueSource
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Integrable
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
open MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamGraphAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamExponentFact (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩

/-- The source equations determine the complete zero-initial Euler path. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_family_unique {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (m : ℕ) (u v : Fin ((m+1)+1) → PParabolic.MixedGraph p hD)
    (h0 : u 0 = v 0)
    (hu : ∀ (k : Fin (m+1)) (x : PParabolic.MixedGraph p hD),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ * (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ) - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD x) +
        ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ) x - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t x)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.succ)) = 0)
    (hv : ∀ (k : Fin (m+1)) (x : PParabolic.MixedGraph p hD),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ * (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v k.succ) - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD x) +
        ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (v k.succ) x - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t x)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.succ)) = 0) : u = v := by
  let μ : Fin (m+1) → Measure (PParabolic.FunctionSpaces.Evolution.Time a b) := fun k => PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.succ)
  have hle (k : Fin (m+1)) : μ k ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b := Measure.restrict_le_self
  have hInt (k : Fin (m+1)) (z : PParabolic.MixedGraph p hD) :
      Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t z) (μ k) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_operator_integrable p hD hn hDb F z).mono_measure (hle k)
  have hq (k : Fin (m+1)) : Integrable (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) (μ k) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_forcing_integrable hn p hD hDb F).mono_measure (hle k)
  have hm (k : Fin (m+1)) : ∀ᵐ t ∂μ k, ∀ x y,
      0 ≤ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t x - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t y) (x-y) :=
    Filter.Eventually.of_forall (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_monotone_source hn p hD hDb F t)
  apply PParabolic.Analysis.Internal.Resolutivity.Dirichlet.euler_family_unique_integral (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
    (m+1) μ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)
    hInt hq hm (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ (inv_pos.mpr (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos m))) u v h0
  · intro k x
    simpa only [sub_apply, map_sub] using hu k x
  · intro k x
    simpa only [sub_apply, map_sub] using hv k x

/-- Assuming the gradient identity `hgrad` and forcing identity `hqeq`, the
averaged equation is the source integral equation. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_averaged_equation_is_source {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hgrad : ∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t)
    (hqeq : ∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (x : PParabolic.MixedGraph p hD), PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) x =
        -PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t x - ∫ y,
          inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
            (x.val.fst.val.snd y) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (m : ℕ) (u : Fin ((m+1)+1) → PParabolic.MixedGraph p hD)
    (k : Fin (m+1)) (x : PParabolic.MixedGraph p hD)
    (heq :
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ * inner ℝ ((u k.succ).val.snd - (u k.castSucc).val.snd) x.val.snd +
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamDualSpace p hD) a b hab (m+1) (Nat.succ_pos m)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (u k.succ)) k) x =
      (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12FamDualSpace p hD) a b hab (m+1) (Nat.succ_pos m)
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) k) x) :
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹ * (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ) - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD x) +
        ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ) x - PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t x)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.succ)) = 0 := by
  have hB (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD) :
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v := by
    ext x
    exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_shifted_operator_eq_source hn p hD hDb F t _ (hgrad _) v x).symm
  have hq (t : PParabolic.FunctionSpaces.Evolution.Time a b) : PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_forcing_eq_source hn p hD hDb F t _ _ (hqeq t)).symm
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.succ)
  have hμ : μ ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b := Measure.restrict_le_self
  have hi := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_operator_integrable p hD hn hDb F (u k.succ)).mono_measure hμ
  have hqint := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_forcing_integrable hn p hD hDb F).mono_measure hμ
  have h := heq
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, hB, hq] at h
  exact @PParabolic.Analysis.Internal.Resolutivity.Dirichlet.averaged_dual_equation_to_integral (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD)
    inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    μ (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u k.succ))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) hi hqint (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m+1))⁻¹
    (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.succ) - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD x)) x h

end Wiener.Resolutivity.Dirichlet
end
