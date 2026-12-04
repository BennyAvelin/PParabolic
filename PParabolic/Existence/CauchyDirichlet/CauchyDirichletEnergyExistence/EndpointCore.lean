/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointHelper
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointNode_exponent_q_fact (p : PParabolic.Exponent) : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointNode_exponent_dual_q_fact (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointNode_exponent_holder (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.q p.dual.q :=
  p.holder_conjugate
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointNode_exponent_holder_reverse (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointNode_sourceGraphAddGroup {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12EndpointNode_sourceGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

/-- The source shifted-flux pairing for the prescribed smooth lift. -/
private def dd12ShiftedPairing {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD) : ℝ :=
  ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x +
      v.val.fst.val.snd x) - PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x))
    (z.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D

/-- The source forcing pairing, including the unshifted lift flux. -/
private def dd12ForcingPairing {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (z : PParabolic.MixedGraph p hD) : ℝ :=
  -(∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x *
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
  ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x))
    (z.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D

/-- The literal weak form of the source Euler cell, with one fixed lift and knot family. -/
private def dd12EulerCellResidual {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {a b : ℝ} (hab : a < b)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) {N : ℕ} (hN : 0 < N)
    (knots : Fin (N + 1) → PParabolic.MixedGraph p hD) (k : Fin N)
    (z : PParabolic.MixedGraph p hD) : ℝ :=
  (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹ *
    (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots k.succ) -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) +
      ∫ t, (dd12ShiftedPairing p F t (knots k.succ) z - dd12ForcingPairing p F t z)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ))



private abbrev stageActualDualData {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (z : (N : ℕ) → Fin ((N + 1) + 1) → PParabolic.MixedGraph p hD)
    (beta : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) : Prop :=
  (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.MixedGraph p hD,
    q t v = dd12ForcingPairing p F t v) ∧
  (∀ N, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.MixedGraph p hD,
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos N) t
    beta N t v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
      ∫ τ, dd12ShiftedPairing p F τ (z N k.succ) v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ))

/-- The energy-estimate statement for the lifted Euler family. -/
private abbrev stageEnergyPartial {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (z : (N : ℕ) → Fin ((N + 1) + 1) → PParabolic.MixedGraph p hD)
    (beta : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) : Prop :=
  stageActualDualData p hD hab F z beta q ∧
  (∀ N : ℕ,
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos N) (z N) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos N) (fun i => z N i.succ) t)‖ ^ 2
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1) *
      (∑ i : Fin (N + 1), ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z N i.succ) -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z N i.castSucc)‖ ^ 2) / 3) ∧
  Tendsto (fun N : ℕ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos N) (z N) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos N) (fun i => z N i.succ) t)‖ ^ 2
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop (𝓝 0) ∧
  ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ N : ℕ,
    (∀ k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z N k)‖ ^ 2 +
      (∑ i : Fin (N + 1), ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z N i.succ) -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z N i.castSucc)‖ ^ 2) +
      (∑ i : Fin (N + 1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1) *
        ‖(z N i.succ).val.fst.val.snd‖ ^ p.val) ≤ C) ∧
    ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12StepGraphTimeLp p hD hab (Nat.succ_pos N) (z N)‖ ≤ C ∧
    ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (Nat.succ_pos N) (z N)‖ ≤ C ∧
    ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (Nat.succ_pos N) (z N)‖ ≤ C ∧
    ‖beta N‖ ≤ C ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.MixedGraph p hD,
      let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos N) t
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (Nat.succ_pos N) (z N) t v + beta N t v =
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
          ∫ τ, dd12ForcingPairing p F τ v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
              (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) ∧
    (p.val ≤ 2 →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos N) (fun i => z N i.succ) t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (b-a) * C ^ (p.val / 2) ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos N) (z N) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (b-a) * C ^ (p.val / 2)) ∧
    (2 < p.val → ∀ v : PParabolic.MixedGraph p hD,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v‖ ≤ (volume D).toReal ^ (1 / 2 - 1 / p.val) *
        ‖v.val.fst.val.fst‖ ∧ ‖v.val.fst.val.fst‖ ≤ A * ‖v.val.fst.val.snd‖)

private def stageWeak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xs : ℕ → E) (x : E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, Tendsto (fun j => L (xs j)) atTop (𝓝 (L x))
private theorem stageWeak_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xs : ℕ → E} {x y : E} (h : stageWeak xs x) (heq : x = y) : stageWeak xs y := by
  cases heq
  exact h

/-- Weak-limit conditions along a subsequence for the step and affine profiles
of the lifted Euler family, for the given dual sequences `beta` and `q`. -/
private abbrev stageWeakLimits {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b)
    (z : (N : ℕ) → Fin ((N + 1) + 1) → PParabolic.MixedGraph p hD)
    (beta : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) : Prop :=
  ∃ (σ : ℕ → ℕ), StrictMono σ ∧
  ∃ (u uhat : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (huhat : MemLp uhat p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
    stageWeak (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12StepGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (z (σ j))) (hu.toLp u) ∧
    stageWeak (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (z (σ j))) (huhat.toLp uhat) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (Nat.succ_pos (σ j)) (z (σ j))))
        atTop (𝓝 (L (hd.toLp d)))) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (beta (σ j))) atTop (𝓝 (L blim))) ∧
    huhat.toLp uhat = hu.toLp u ∧
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
    hd.toLp d + blim = q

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


private abbrev stageEndpointConclusion {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (z0 : (N : ℕ) → Fin ((N + 1) + 1) → PParabolic.MixedGraph p hD)
    (σ : ℕ → ℕ) (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) : Prop :=
      let M := fun j => σ j + 1
      let hM : ∀ j, 0 < M j := fun j => Nat.succ_pos (σ j)
      let z := fun j => z0 (σ j)
      ∃ C : ℝ, ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a b,
        (∀ j t, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t)‖ ≤ C) ∧
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t) ∧
        (∀ j (v : PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
          ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ∧
        (∀ (v : PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
          Tendsto (fun j => ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) atTop
            (𝓝 (∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
        (∀ L : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
          Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (hM j) (z j))) atTop
            (𝓝 (L (hu.toLp u)))) ∧
        (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
          Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
              (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) ∧
        (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
          Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
              (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) ∧
        U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 ∧
        (∀ L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ, Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (z j (Fin.last (M j))))) atTop (𝓝 (L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab))))) ∧
        ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 ≤
          liminf (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j (Fin.last (M j)))‖ ^ 2) atTop

/-- Endpoint traces and terminal lower semicontinuity for the source Euler family. -/
private abbrev stageFixedWeak {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b)
    (z0 : (N : ℕ) → Fin ((N + 1) + 1) → PParabolic.MixedGraph p hD)
    (beta : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (σ : ℕ → ℕ)
    (u uhat : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (huhat : MemLp uhat p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    : Prop :=
    (∀ L : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12StepGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (z0 (σ j))))
        atTop (𝓝 (L (hu.toLp u)))) ∧
    (∀ L : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (z0 (σ j))))
        atTop (𝓝 (L (huhat.toLp uhat)))) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (Nat.succ_pos (σ j)) (z0 (σ j))))
        atTop (𝓝 (L (hd.toLp d)))) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (beta (σ j))) atTop (𝓝 (L blim))) ∧
    huhat.toLp uhat = hu.toLp u ∧
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
    hd.toLp d + blim = q


private abbrev stageWeakExtract {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b)
    (z : (N : ℕ) → Fin ((N + 1) + 1) → PParabolic.MixedGraph p hD)
    (σ : ℕ → ℕ) (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) : Prop :=
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
    stageWeak (fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (z (σ j))) (hu.toLp u) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (Nat.succ_pos (σ j)) (z (σ j))))
        atTop (𝓝 (L (hd.toLp d))))

private theorem stageWeak_project {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b)
    (z : (N : ℕ) → Fin ((N + 1) + 1) → PParabolic.MixedGraph p hD)
    (beta : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (σ : ℕ → ℕ) (u uhat : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (huhat : MemLp uhat p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : stageFixedWeak p hD hab z beta q σ u uhat d blim hu huhat hd) :
    stageWeakExtract p hD hab z σ u d hu hd := by
  exact ⟨hw.2.2.2.2.2.1, stageWeak_transport hw.2.1 hw.2.2.2.2.1, hw.2.2.1⟩

private theorem stageEnergy_project {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (z : (N : ℕ) → Fin ((N + 1) + 1) → PParabolic.MixedGraph p hD)
    (beta : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hen : stageEnergyPartial p hD hab F z beta q) :
    ∃ C : ℝ, ∀ N k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z N k)‖ ≤ C := by
  obtain ⟨hData, hGap, hGapLimit, C, A, hC, hA, hEnergy⟩ := hen
  refine ⟨Real.sqrt C, ?_⟩
  exact dd12_knot_norm_bound_of_energy p hD hab (fun N => N + 1)
    (fun N => Nat.succ_pos N) z C (fun N => (hEnergy N).1)

private theorem stageComposition {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (z0 : (N : ℕ) → Fin ((N + 1) + 1) → PParabolic.MixedGraph p hD)
    (hz : ∀ N, z0 N 0 = 0)
    (beta : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hknots : ∃ C : ℝ, ∀ N k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 N k)‖ ≤ C)
    (σ : ℕ → ℕ) (u uhat : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (huhat : MemLp uhat p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : stageFixedWeak p hD hab z0 beta q σ u uhat d blim hu huhat hd) :
    stageEndpointConclusion p hD hab z0 σ u d hu := by
  obtain ⟨hDist, hAff, hDual⟩ :=
    stageWeak_project p hD hab z0 beta q σ u uhat d blim hu huhat hd hw
  obtain ⟨C, hknots⟩ := hknots
  have hzero : ∀ j, z0 (σ j) 0 = 0 :=
    fun j => hz (σ j)
  obtain ⟨U, hUniform, hrep, hId, hPoint, hWeak, hObs, hSmoothTest, hTest, hInit, hTerm, hLiminf⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_conditional hn p hD hDb hab (fun j => σ j + 1)
      (fun j => Nat.succ_pos (σ j)) (fun j => z0 (σ j))
      hu hd hDist hAff hDual hzero C (fun j k => hknots (σ j) k)
  exact ⟨C, U, hUniform, hrep, hId, hPoint,
    hWeak, hSmoothTest, hTest, hInit, hTerm, hLiminf⟩

private theorem source_shift_eq {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z = dd12ShiftedPairing p F t v z := by
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator_apply]
  rfl
private theorem source_force_eq {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v = dd12ForcingPairing p F t v := by
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing_apply_actual]
  unfold dd12ForcingPairing
  have hv : (fun x : PParabolic.Space n => v.val.fst.val.fst x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x) := v.property
  have hi : (∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * v.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x *
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  rw [hi]

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_core (p : PParabolic.Exponent) {n : ℕ} (hn : 1 ≤ n)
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
                (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) = 0))
    (hknots : ∃ C : ℝ, ∀ N k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 N k)‖ ≤ C)
    (beta : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (σ : ℕ → ℕ) (_hσ : StrictMono σ)
    (u uhat : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (huhat : MemLp uhat p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWeak :     (∀ L : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12StepGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (z0 (σ j))))
        atTop (𝓝 (L (hu.toLp u)))) ∧
    (∀ L : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (z0 (σ j))))
        atTop (𝓝 (L (huhat.toLp uhat)))) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (Nat.succ_pos (σ j)) (z0 (σ j))))
        atTop (𝓝 (L (hd.toLp d)))) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (beta (σ j))) atTop (𝓝 (L blim))) ∧
    huhat.toLp uhat = hu.toLp u ∧
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
    hd.toLp d + blim = q) :
      let M := fun j => σ j + 1
      let hM : ∀ j, 0 < M j := fun j => Nat.succ_pos (σ j)
      let z := fun j => z0 (σ j)
      ∃ C : ℝ, ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a b,
        (∀ j t, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t)‖ ≤ C) ∧
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t) ∧
        (∀ j (v : PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
          ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ∧
        (∀ (v : PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
          Tendsto (fun j => ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) atTop
            (𝓝 (∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
        (∀ L : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
          Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (hM j) (z j))) atTop
            (𝓝 (L (hu.toLp u)))) ∧
        (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
          Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
              (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) ∧
        (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
          Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
              (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) ∧
        U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 ∧
        (∀ L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ, Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (z j (Fin.last (M j))))) atTop (𝓝 (L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab))))) ∧
        ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 ≤
          liminf (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j (Fin.last (M j)))‖ ^ 2) atTop := by
  have hz : ∀ N, z0 N 0 = 0 := by
    exact fun N => (hEuler N).1
  have hw : Wiener.Resolutivity.Dirichlet.stageFixedWeak p hD hab z0 beta q σ u uhat d blim hu huhat hd := hWeak
  change Wiener.Resolutivity.Dirichlet.stageEndpointConclusion p hD hab z0 σ u d hu
  exact Wiener.Resolutivity.Dirichlet.stageComposition hn p hD hDb hab z0 hz beta q hknots σ u uhat d blim hu huhat hd hw

end Wiener.Resolutivity.Dirichlet
end
