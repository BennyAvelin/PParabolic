/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Supporting estimates for the Dirichlet evolution energy bound. -/
module
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSupport
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakPayload
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.DerivativeWeak
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.AffineWeak
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointAdapter
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakLimits
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakPayload
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Endpoint
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Unique
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.SourceBound
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.UniqueSource
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Integrable
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
open MeasureTheory Filter Set Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyGraphAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyExponentLower (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyDualLower (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyTimeGraphAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedAddCommGroup (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) ⟨p.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyTimeGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedSpace ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) ℝ inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyTimeDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedAddCommGroup (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyDualAdd p hD) ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyTimeDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedSpace ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD)) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyDualAdd p hD) ℝ inferInstance
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyDualSpace p hD) ⟨p.dual.q_one_lt.le⟩

private theorem dd12_family_sub_integrals {T V : Type*} [MeasurableSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure T)
    (B q : T → StrongDual ℝ V) (hB : Integrable B μ) (hq : Integrable q μ)
    (v : V) (A c : ℝ) (he : A + (∫ t, B t v ∂μ) = ∫ t, q t v ∂μ) :
    c * (A + ∫ t, (B t v - q t v) ∂μ) = 0 := by
  have hb : Integrable (fun t => B t v) μ :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hB
  have hq' : Integrable (fun t => q t v) μ :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hq
  rw [integral_sub hb hq', ← he]
  ring

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_family_source_scaled {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (z : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (he : (∀ N, z N 0 = 0) ∧ ∀ (N : ℕ) (k : Fin (N + 1)) (v : PParabolic.MixedGraph p hD),
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z N k.succ - z N k.castSucc))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (z N k.succ) v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) :
    ∀ N : ℕ, z N 0 = 0 ∧ ∀ (k : Fin (N + 1)) (v : PParabolic.MixedGraph p hD),
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
        (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z N k.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z N k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
        ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (z N k.succ) v -
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) = 0 := by
  intro N
  refine ⟨he.1 N, ?_⟩
  intro k v
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)
  have hB := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_operator_integrable p hD hn hDb F (z N k.succ)).mono_measure
    (show μ ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b from Measure.restrict_le_self)
  have hq := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_forcing_integrable hn p hD hDb F).mono_measure
    (show μ ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b from Measure.restrict_le_self)
  have hs := @Wiener.Resolutivity.Dirichlet.dd12_family_sub_integrals (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD)
    inferInstance (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyGraphAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointFamilyGraphSpace p hD) μ
    (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (z N k.succ))
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) hB hq v
    (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z N k.succ - z N k.castSucc))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ (he.2 N k v)
  simpa only [map_sub, μ] using hs


end Wiener.Resolutivity.Dirichlet
end
