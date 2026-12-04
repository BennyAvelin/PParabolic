/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointHelper
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakLimitEndpointBounds
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
private def dd12EndpointWeak {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (bN : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (σ : ℕ → ℕ) (U Uhat : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dlim blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) : Prop :=
  let u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD := U
  let uhat : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD := Uhat
  let d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) := dlim
  let hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp U
  let huhat : MemLp uhat p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp Uhat
  let hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp dlim
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  letI : NormedAddCommGroup ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩
  letI : NormedSpace ℝ ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
  (∀ L : (@ContinuousLinearMap ℝ ℝ inferInstance inferInstance (RingHom.id ℝ) (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance inferInstance ℝ inferInstance inferInstance (@NormedSpace.toModule ℝ (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩)) (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩)) inferInstance),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12StepGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (hu.toLp u)))) ∧
    (∀ L : (@ContinuousLinearMap ℝ ℝ inferInstance inferInstance (RingHom.id ℝ) (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance inferInstance ℝ inferInstance inferInstance (@NormedSpace.toModule ℝ (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩)) (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩)) inferInstance),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (huhat.toLp uhat)))) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (hd.toLp d)))) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (bN (σ j))) atTop (𝓝 (L blim))) ∧
    huhat.toLp uhat = hu.toLp u ∧
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
    hd.toLp d + blim = q

private def dd12EndpointShort {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD) (σ : ℕ → ℕ)
    (U : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dlim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) : Prop :=
  ∃ V : PParabolic.FunctionSpaces.Evolution.HPath D a b, ((fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((fun t : PParabolic.FunctionSpaces.Evolution.Time a b => U t) t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      V (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 ∧
      (∀ (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.zero_lt_succ (σ j)) (knots (σ j)) t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
        ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))) τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD),
        Tendsto (fun j => ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))) τ v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) atTop
          (𝓝 (∫ τ, (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => dlim t) τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
      (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.ValueLp D),
        Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) (Fin.last (σ j + 1))))) atTop (𝓝 (L (V (PParabolic.FunctionSpaces.Evolution.terminalTime hab))))) ∧
      ((‖V (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 : ℝ) : EReal) ≤
        liminf (fun j => ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) (Fin.last (σ j + 1)))‖ ^ 2 : ℝ) : EReal)) atTop

private theorem dd12_endpoint_with_folded_inputs {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (bN : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hEuler : ∀ N : ℕ,
    (knots N 0 = 0 ∧ ∀ (k : Fin (N + 1)) (v : PParabolic.MixedGraph p hD),
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
          (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.succ) -
              PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
            ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots N k.succ) v -
                PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v)
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
                (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) = 0))
    (hSourceData : ((∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.MixedGraph p hD,
    q t v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v) ∧
  (∀ N, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.MixedGraph p hD,
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos N) t
    bN N t v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
      ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F τ (knots N k.succ) v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ))))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (U Uhat : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dlim blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWeak : dd12EndpointWeak p hD hab knots q bN σ U Uhat dlim blim) :
    dd12EndpointShort p hD hab knots σ U dlim := by
  unfold dd12EndpointWeak at hWeak
  unfold dd12EndpointShort
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_landed_endpoint_supplies_m2 p n hn D hD hDb a b hab F knots bN q hEuler hSourceData
    σ hσ (fun t => U t) (fun t => Uhat t) (fun t => dlim t) blim (Lp.memLp U) (Lp.memLp Uhat) (Lp.memLp dlim) hWeak
/-- Assuming the discrete Euler identity `hEuler`, source-data identities
`hSourceData`, and weak-limit statement `hWeak`, the endpoint profiles satisfy
the source weak-class conditions. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_apply_source_classes {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (bN : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hEuler : ∀ N : ℕ,
    (knots N 0 = 0 ∧ ∀ (k : Fin (N + 1)) (v : PParabolic.MixedGraph p hD),
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
          (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.succ) -
              PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots N k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
            ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots N k.succ) v -
                PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v)
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
                (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) = 0))
    (hSourceData : ((∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.MixedGraph p hD,
    q t v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v) ∧
  (∀ N, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.MixedGraph p hD,
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos N) t
    bN N t v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
      ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F τ (knots N k.succ) v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ))))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (U Uhat : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dlim blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWeak : let u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD := U
  let uhat : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD := Uhat
  let d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) := dlim
  let hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp U
  let huhat : MemLp uhat p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp Uhat
  let hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp dlim
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  letI : NormedAddCommGroup ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩
  letI : NormedSpace ℝ ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
  (∀ L : (@ContinuousLinearMap ℝ ℝ inferInstance inferInstance (RingHom.id ℝ) (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance inferInstance ℝ inferInstance inferInstance (@NormedSpace.toModule ℝ (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩)) (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩)) inferInstance),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12StepGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (hu.toLp u)))) ∧
    (∀ L : (@ContinuousLinearMap ℝ ℝ inferInstance inferInstance (RingHom.id ℝ) (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance inferInstance ℝ inferInstance inferInstance (@NormedSpace.toModule ℝ (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩)) (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩)) inferInstance),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (huhat.toLp uhat)))) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (hd.toLp d)))) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (bN (σ j))) atTop (𝓝 (L blim))) ∧
    huhat.toLp uhat = hu.toLp u ∧
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
    hd.toLp d + blim = q) :
    ∃ V : PParabolic.FunctionSpaces.Evolution.HPath D a b, ((fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((fun t : PParabolic.FunctionSpaces.Evolution.Time a b => U t) t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => V (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      V (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 ∧
      (∀ (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.zero_lt_succ (σ j)) (knots (σ j)) t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
        ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))) τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD),
        Tendsto (fun j => ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) k.succ - knots (σ j) k.castSucc)))) τ v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) atTop
          (𝓝 (∫ τ, (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => dlim t) τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
      (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.ValueLp D),
        Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) (Fin.last (σ j + 1))))) atTop (𝓝 (L (V (PParabolic.FunctionSpaces.Evolution.terminalTime hab))))) ∧
      ((‖V (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 : ℝ) : EReal) ≤
        liminf (fun j => ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots (σ j) (Fin.last (σ j + 1)))‖ ^ 2 : ℝ) : EReal)) atTop := by
  change Wiener.Resolutivity.Dirichlet.dd12EndpointShort p hD hab knots σ U dlim
  exact Wiener.Resolutivity.Dirichlet.dd12_endpoint_with_folded_inputs hn p hD hDb hab F knots bN q hEuler hSourceData σ hσ U Uhat dlim blim hWeak

end Wiener.Resolutivity.Dirichlet
end
