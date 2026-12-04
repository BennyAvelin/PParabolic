/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPaths
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.SourceFamily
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
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12BoundGraphAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12BoundGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12BoundDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12BoundDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12BoundExponentFact (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
private theorem dd12_knot_norm_bound_of_energy {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b) (M : ℕ → ℕ) (hM : ∀ j, 0 < M j)
    (z : (j : ℕ) → Fin (M j + 1) → PParabolic.MixedGraph p hD) (C : ℝ)
    (henergy : ∀ j k,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k)‖ ^ 2 +
        (∑ i : Fin (M j), ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j i.succ) -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j i.castSucc)‖ ^ 2) +
        (∑ i : Fin (M j), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j) *
          ‖(z j i.succ).val.fst.val.snd‖ ^ p.val) ≤ C) :
    ∀ j k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k)‖ ≤ Real.sqrt C := by
  intro j k
  have hs : 0 ≤ ∑ i : Fin (M j), ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j i.succ) -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j i.castSucc)‖ ^ 2 := by
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hg : 0 ≤ ∑ i : Fin (M j), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (M j) *
      ‖(z j i.succ).val.fst.val.snd‖ ^ p.val := by
    exact Finset.sum_nonneg (fun i _ => mul_nonneg
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (hM j)).le (Real.rpow_nonneg (norm_nonneg _) _))
  have hk : ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k)‖ ^ 2 ≤ C := by
    have h := henergy j k
    linarith
  have hC : 0 ≤ C := (sq_nonneg _).trans hk
  exact (Real.le_sqrt (norm_nonneg _) hC).2 hk


theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_family_knot_bound {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (z0 : (N : ℕ) → Fin ((N + 1) + 1) → PParabolic.MixedGraph p hD)
    (hEuler : ∀ N : ℕ,
    (z0 N 0 = 0 ∧ ∀ (k : Fin (N + 1)) (v : PParabolic.MixedGraph p hD),
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
          (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 N k.succ) -
              PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 N k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
            ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (z0 N k.succ) v -
                PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v)
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
                (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) = 0)) :
    ∃ C : ℝ, ∀ N k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 N k)‖ ≤ C := by
  obtain ⟨g, e, z, C, Q, G, hC, hQ, hG, hg, hgrad, hgB, hq, hqeq, hqB,
    hz, hid, heq, hbudget, hrest⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_euler_energy_paths p hD hn hDb hab F
  have hSame (N : ℕ) : z0 N = z N := by
    apply PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_family_unique hn p hD hDb hab F N (z0 N) (z N)
    · rw [(hEuler N).1, hz N]
    · exact (hEuler N).2
    · intro k x
      exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_averaged_equation_is_source hn p hD hDb hab F g e hgrad hqeq N (z N) k x (heq N k x)
  have hbound : ∀ N k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z N k)‖ ≤ Real.sqrt C := by
    exact Wiener.Resolutivity.Dirichlet.dd12_knot_norm_bound_of_energy p hD hab (fun N => N + 1)
      (fun N => Nat.succ_pos N) z C hbudget
  refine ⟨Real.sqrt C, ?_⟩
  intro N k
  rw [hSame N]
  exact hbound N k
end Wiener.Resolutivity.Dirichlet
end
