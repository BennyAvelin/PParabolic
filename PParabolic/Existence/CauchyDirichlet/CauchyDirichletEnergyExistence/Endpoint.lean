/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointHelper
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointCore
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.SourceBound
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
open MeasureTheory Filter Set
open Wiener Wiener.Resolutivity
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Wrapper_exponent_q_fact (p : PParabolic.Exponent) : Fact (1 ≤ p.q) :=
  ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Wrapper_exponent_dual_q_fact (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Wrapper_exponent_holder (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.q p.dual.q :=
  p.holder_conjugate
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Wrapper_exponent_holder_reverse (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Wrapper_sourceGraphAddGroup {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Wrapper_sourceGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_source (p : PParabolic.Exponent) {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (z0 : (N : ℕ) → Fin ((N + 1) + 1) → PParabolic.MixedGraph p hD)
    (beta : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hEuler : ∀ N : ℕ,
    (z0 N 0 = 0 ∧ ∀ (k : Fin (N + 1)) (v : PParabolic.MixedGraph p hD),
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
          (inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 N k.succ) -
              PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 N k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
            ∫ t, (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (z0 N k.succ) v -
                PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v)
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
                (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ)) = 0))
    (_hSourceData : ((∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.MixedGraph p hD,
    q t v = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v) ∧
  (∀ N, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v : PParabolic.MixedGraph p hD,
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab (Nat.succ_pos N) t
    beta N t v = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ *
      ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F τ (z0 N k.succ) v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos N) k.succ))))
    (σ : ℕ → ℕ) (_hσ : StrictMono σ)
    (u uhat : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (huhat : MemLp uhat p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hWeak : letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
      letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
      letI : NormedAddCommGroup ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
        @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩
      letI : NormedSpace ℝ ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
        @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
      (∀ L : (@ContinuousLinearMap ℝ ℝ inferInstance inferInstance (RingHom.id ℝ) (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance inferInstance ℝ inferInstance inferInstance (@NormedSpace.toModule ℝ (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩)) (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩)) inferInstance),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12StepGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (z0 (σ j))))
        atTop (𝓝 (L (hu.toLp u)))) ∧
    (∀ L : (@ContinuousLinearMap ℝ ℝ inferInstance inferInstance (RingHom.id ℝ) (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance inferInstance ℝ inferInstance inferInstance (@NormedSpace.toModule ℝ (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩)) (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩)) inferInstance),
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
      letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
      letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
      letI : NormedAddCommGroup ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
        @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩
      letI : NormedSpace ℝ ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
        @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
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
        (∀ L : (@ContinuousLinearMap ℝ ℝ inferInstance inferInstance (RingHom.id ℝ) (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance inferInstance ℝ inferInstance inferInstance (@NormedSpace.toModule ℝ (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩)) (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩)) inferInstance),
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
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_core p hn hD hDb hab F z0 hEuler
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_family_knot_bound hn p hD hDb hab F z0 hEuler) beta q σ _hσ u uhat d blim hu huhat hd hWeak
end Wiener.Resolutivity.Dirichlet

end
