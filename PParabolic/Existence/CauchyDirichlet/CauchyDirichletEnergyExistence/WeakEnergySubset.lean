/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPaths
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakEnergyBridge
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open MeasureTheory Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet
section
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSubsetGraphAdd : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSubsetGraphSpace : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSubsetDualAdd : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSubsetDualSpace : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD)) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ)
    inferInstance ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSubsetExponentLower : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSubsetExponentFinite : Fact (p.q ≠ ∞) := ⟨p.q_lt_top.ne⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSubsetDualLower : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSubsetDualFinite : Fact (p.dual.q ≠ ∞) := ⟨p.dual.q_lt_top.ne⟩

/-- The energy estimates and identities hold for the given source Euler family. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_given_euler_energy_subset (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : (m : ℕ) → Fin (m + 2) → PParabolic.MixedGraph p hD)
    (hu0 : ∀ m, u m 0 = 0)
    (hu : ∀ (m : ℕ) (k : Fin (m + 1)) (z : PParabolic.MixedGraph p hD),
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u m k.succ - u m k.castSucc)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (u m k.succ) z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.succ)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.succ)) :
    ∃ (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD)),
      Continuous g ∧
      (∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t) ∧
      MemLp (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t z, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t) z =
        -PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t z - ∫ x,
          inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
            (z.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ,
        ‖(PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => u m k.succ))‖ ≤ A ∧
        ‖(PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (u m) p.q).toLp
          (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (u m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ≤ A) ∧
      Tendsto (fun m => (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t)
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal ^ 2) atTop (𝓝 0) ∧
      (∀ (m : ℕ) (z : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) z.val.snd *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t z * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ (m : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time a b), PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m) t =
        (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSubsetDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSubsetDualSpace p hD)
          a b hab (m + 1) (Nat.succ_pos m)
          (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t))) t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m) t) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ,
        ∃ (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (u m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
          (hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (u m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        ‖hb.toLp _‖ ≤ K ∧ ‖hd.toLp _‖ ≤ K) := by
  have hsource := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_euler_energy_paths n p D hD hn hDb a b hab F
  obtain ⟨g, e, w, _C, _Q, _G, hs⟩ := hsource
  rcases hs with ⟨_, _, _, hg, hgrad, _, hqmem, hqeq, _, hw0, _, hAvg, hrest⟩
  rcases hrest with ⟨_, _, _, _, _, hLpPaths, _, _, _, hAffine, hSlope, _,
    hDualLp, _, _, hEgapLim⟩
  have hident : u = w := by
    funext m
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_given_euler_eq_energy_chain p hD hn hDb hab F m (u m) (w m) g e
      hgrad hqeq (hu0 m) (hw0 m) (hu m) (hAvg m)
  subst w
  exact ⟨g,e,hg,hgrad,hqmem,hqeq,hLpPaths,hEgapLim,hAffine,hSlope,hDualLp⟩
end
end Wiener.Resolutivity.Dirichlet
end
