/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Reflexive
import PParabolic.Analysis.BidualTransfer
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace Wiener
end Wiener

/-! The mixed Sobolev and Hilbert graph used in the product bidual argument. -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener

private theorem dense_hToDual_of_reflexive {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : V →L[ℝ] H) (hj : Function.Injective j)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V)) :
    DenseRange (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j) := by
  let J := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
  let S := J.range.topologicalClosure
  have hclosed : IsClosed (S : Set (StrongDual ℝ V)) := Submodule.isClosed_topologicalClosure _
  intro f
  change f ∈ closure (Set.range J)
  change f ∈ (S : Set (StrongDual ℝ V))
  by_contra hnot
  obtain ⟨B, c, hbelow, habove⟩ := geometric_hahn_banach_closed_point S.convex hclosed hnot
  have hvanish (a : S) : B (a : StrongDual ℝ V) = 0 := by
    by_contra ha
    let t : ℝ := (c + 1) / B (a : StrongDual ℝ V)
    have ht := hbelow (t • (a : StrongDual ℝ V)) (S.smul_mem t a.property)
    have hteq : B (t • (a : StrongDual ℝ V)) = c + 1 := by
      rw [map_smul]
      dsimp [t]
      field_simp [ha]
    linarith only [ht, hteq]
  obtain ⟨v, hv⟩ := href B
  have hvzero : j v = 0 := by
    have hinner : inner ℝ (j v) (j v) = 0 := by
      have hmem : J (j v) ∈ S := J.range.le_topologicalClosure ⟨j v, rfl⟩
      have h := hvanish ⟨J (j v), hmem⟩
      have he := congrArg (fun F : StrongDual ℝ (StrongDual ℝ V) => F (J (j v))) hv
      have heval : J (j v) v = 0 := by
        simpa only [NormedSpace.dual_def] using he.trans h
      change inner ℝ (j v) (j v) = 0 at heval
      exact heval
    exact inner_self_eq_zero.mp hinner
  have hv0 : v = 0 := hj (by simpa only [map_zero] using hvzero)
  have hB : B = 0 := by simpa only [hv0, map_zero] using hv.symm
  have hcpos : 0 < c := by simpa only [map_zero] using hbelow 0 S.zero_mem
  rw [hB] at habove
  simp only [zero_apply] at habove
  linarith only [hcpos, habove]

instance _root_.PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  (PParabolic.MixedGraph p hD).normedSpace

instance _root_.PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_isClosed p hD).completeSpace_coe

/-- The source intersection is a reflexive Banach space, and its literal
pairs identify with the Euler classes by their value and gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.source_function_space_A1 {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) :
    Nonempty (CompleteSpace (PParabolic.MixedGraph p hD)) ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.MixedGraph p hD)) ∧
    (∀ v : PParabolic.MixedGraph p hD,
      ‖v‖ = (‖v.val.fst.val.fst‖ ^ p.val + ‖v.val.fst.val.snd‖ ^ p.val) ^ (1 / p.val) + ‖v.val.snd‖) ∧
    Function.Bijective (PParabolic.FunctionSpaces.Internal.sourceMixedGraphEnergyEquiv p hD) ∧
    (∀ v : PParabolic.MixedGraph p hD,
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphEnergyEquiv p hD v).value = v.val.snd ∧
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphEnergyEquiv p hD v).gradient = v.val.fst.val.snd) ∧
    (∀ w : PParabolic.FunctionSpaces.EnergySpace p D,
      ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphEnergyEquiv p hD).symm w).val.snd = w.value ∧
      ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphEnergyEquiv p hD).symm w).val.fst.val.snd = w.gradient) := by
  refine ⟨⟨inferInstance⟩, PParabolic.FunctionSpaces.Internal.sourceMixedGraph_reflexive p hD, ?_,
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphEnergyEquiv p hD).bijective, ?_, ?_⟩
  · intro v
    rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD, PParabolic.FunctionSpaces.ZeroTraceClass.norm_eq p hD]
  · intro v
    exact ⟨rfl, rfl⟩
  · intro w
    exact ⟨rfl, rfl⟩

/-- The adjoint sends an L2 class to its scalar product with the source value. -/
def _root_.PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    PParabolic.FunctionSpaces.ValueLp D →L[ℝ] StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (V := PParabolic.MixedGraph p hD) (H := PParabolic.FunctionSpaces.ValueLp D)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)

theorem _root_.PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint_injective {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    Function.Injective (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD) := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  exact PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_injective
    (V := PParabolic.MixedGraph p hD) (H := PParabolic.FunctionSpaces.ValueLp D) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_dense p hD hDb)

private theorem sourceMixedAdjoint_dense {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : DenseRange (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD) := by
  let _ : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  exact dense_hToDual_of_reflexive (V := PParabolic.MixedGraph p hD) (H := PParabolic.FunctionSpaces.ValueLp D)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_reflexive p hD)

/-- The source value map and its Hilbert adjoint are continuous injections
with dense ranges. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.source_function_space_A2 {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    Function.Injective (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) ∧ DenseRange (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) ∧
    Function.Injective (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD) ∧ DenseRange (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD) ∧
    (∀ (h : PParabolic.FunctionSpaces.ValueLp D) (v : PParabolic.MixedGraph p hD),
      PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD h v = inner ℝ h (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) := by
  refine ⟨PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_dense p hD hDb,
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint_injective p hD hDb, Wiener.sourceMixedAdjoint_dense p hD, ?_⟩
  intro h v
  rfl


end Wiener
end
