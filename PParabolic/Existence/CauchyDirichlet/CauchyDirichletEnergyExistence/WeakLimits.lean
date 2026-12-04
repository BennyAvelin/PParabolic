/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Weak limits for Euler paths. -/
module
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakCompactness
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPaths
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSteps
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Nemytskii
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorBridge
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakEnergySubset
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section
open MeasureTheory Filter Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet
section DD12Source

variable {n : ℕ} (p : PParabolic.Exponent)
  {D : Set (PParabolic.Space n)} (hD : IsOpen D)
  {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)

local notation "X" => (PParabolic.MixedGraph p hD)
open scoped Lean.Elab.Command in
@[local app_unexpander PParabolic.MixedGraph]
private aux_def unexpand Wiener.sourceMixedGraph : Lean.PrettyPrinter.Unexpander := fun
  | `($f:ident p hD) => Lean.withRef f `(X)
  | _ => throw ()
local notation "H" => (PParabolic.FunctionSpaces.ValueLp D)
open scoped Lean.Elab.Command in
@[local app_unexpander PParabolic.FunctionSpaces.ValueLp]
private aux_def unexpand Wiener.ValueLp : Lean.PrettyPrinter.Unexpander := fun
  | `($f:ident D) => Lean.withRef f `(H)
  | _ => throw ()

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsGraphAdd : NormedAddCommGroup X := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsGraphSpace : NormedSpace ℝ X := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualAdd : NormedAddCommGroup (StrongDual ℝ X) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ X ℝ
    (inferInstance : NormedAddCommGroup X)
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualSpace : NormedSpace ℝ (StrongDual ℝ X) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ X ℝ
    (inferInstance : SeminormedAddCommGroup X)
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

-- The source averaging operator is defined for finite Bochner exponents;
-- these four instances follow directly from p : Exponent and its dual.
local instance (priority := 10) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsExponentLower : Fact (1 ≤ p.q) := ⟨le_of_lt p.q_one_lt⟩
local instance (priority := 10) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsExponentFinite : Fact (p.q ≠ ∞) := ⟨ne_of_lt p.q_lt_top⟩
local instance (priority := 10) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualLower : Fact (1 ≤ p.dual.q) := ⟨le_of_lt p.dual.q_one_lt⟩
local instance (priority := 10) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualFinite : Fact (p.dual.q ≠ ∞) := ⟨ne_of_lt p.dual.q_lt_top⟩
local instance (priority := 10) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsHolder : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate


/-- Weak limits of the actual source Euler paths for the given zero-initial chain. -/
private def dd12WeakEnergyPayload (knots : (m : ℕ) → Fin (m + 2) → X) : Prop :=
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
        ‖(PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => knots m k.succ) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => knots m k.succ))‖ ≤ A ∧
        ‖(PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (knots m) p.q).toLp
          (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (knots m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))‖ ≤ A) ∧
      Tendsto (fun m => (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (knots m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
          PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => (knots m k.succ).val.snd) t)
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal ^ 2) atTop (𝓝 0) ∧
      (∀ (m : ℕ) (z : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (knots m k).val.snd) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) z.val.snd *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m) t z * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ (m : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time a b), PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m) t =
        (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD))
          (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualSpace p hD)
          a b hab (m + 1) (Nat.succ_pos m)
          (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t))) t -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (knots m) t) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ,
        ∃ (hb : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (knots m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
          (hd : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        ‖hb.toLp _‖ ≤ K ∧ ‖hd.toLp _‖ ≤ K)

private def dd12WeakConclusion (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    (knots : (m : ℕ) → Fin (m + 2) → X) : Prop :=
    ∃ (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (q : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (barU hatU : ℕ → Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (dN bN : ℕ → Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (U Uhat : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (d bLim : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (σ : ℕ → ℕ),
      Continuous g ∧
      (∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t) ∧
      (q =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) ∧
      (∀ m, barU m =
        (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => knots m k.succ) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => knots m k.succ))) ∧
      (∀ m, hatU m =
        (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (knots m) p.q).toLp
          (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (knots m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      (∀ m, dN m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m)) ∧
      (∀ m, bN m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (knots m)) ∧
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (barU (σ k))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (hatU (σ k))) atTop (𝓝 (L Uhat))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (dN (σ k))) atTop (𝓝 (L d))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (bN (σ k))) atTop (𝓝 (L bLim))) ∧
      Uhat = U ∧
      (∀ (v : X) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (U t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      d + bLim = q

private theorem dd12WeakCompose (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    (knots : (m : ℕ) → Fin (m + 2) → X)
    (hsource : dd12WeakEnergyPayload p hD hab F knots) :
    dd12WeakConclusion p hD hab F hn hDb knots := by
  obtain ⟨g,e,hg,hgrad,hqmem,hqeq,hPaths,hGap,hAffine,hSlope,hDual⟩ := hsource
  let qf : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ X := fun t =>
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceLiftForcing p hD (g (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (e t)
  let q : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hqmem.toLp qf
  let barU : ℕ → Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := fun m =>
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => knots m k.succ) p.q).toLp
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => knots m k.succ))
  let hatU : ℕ → Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := fun m =>
    (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (knots m) p.q).toLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (knots m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  obtain ⟨K,_hK,hbound⟩ := hDual
  let hb (m : ℕ) : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (knots m))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Classical.choose (hbound m)
  let hd (m : ℕ) : MemLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Classical.choose (Classical.choose_spec (hbound m))
  let bN : ℕ → Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := fun m =>
    (hb m).toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (knots m))
  let dN : ℕ → Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := fun m =>
    (hd m).toLp (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m))
  have hbar : ∀ m, barU m = _ := fun _ => rfl
  have hhat : ∀ m, hatU m = _ := fun _ => rfl
  have hDprofile : ∀ m, dN m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m) := fun m => (hd m).coeFn_toLp
  have hBprofile : ∀ m, bN m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (knots m) := fun m => (hb m).coeFn_toLp
  have hqSource : (fun t => q t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] qf := hqmem.coeFn_toLp
  have hqActual : q =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t := by
    filter_upwards [hqSource] with t ht
    rw [ht]
    exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_forcing_eq_source hn p hD hDb F t _ _ (hqeq t)).symm
  have hEnergy : (∃ C : ℝ, ∀ m, ‖barU m‖ ≤ C) ∧
      (∃ C : ℝ, ∀ m, ‖hatU m‖ ≤ C) ∧
      (∃ C : ℝ, ∀ m, ‖dN m‖ ≤ C) ∧
      (∃ C : ℝ, ∀ m, ‖bN m‖ ≤ C) := by
    obtain ⟨A,_hA,hA⟩ := hPaths
    refine ⟨⟨A, fun m => (hA m).1⟩, ⟨A, fun m => (hA m).2⟩,
      ⟨K, ?_⟩, ⟨K, ?_⟩⟩
    · intro m
      exact (Classical.choose_spec (Classical.choose_spec (hbound m))).2
    · intro m
      exact (Classical.choose_spec (Classical.choose_spec (hbound m))).1
  let J : X →L[ℝ] H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  have hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_space hn p hD hDb).2.2.1
  have hJ : Function.Injective J := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion_injective p hD
  have hGapJ : Tendsto (fun m => (eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => J (knots m k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => J (knots m k.succ)) t)
      2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal ^ 2) atTop (𝓝 0) := hGap
  obtain ⟨gap,hgapProfile,hgap⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_gap_profiles p hab J knots barU hatU hbar hhat hGapJ
  have hRaw : ∀ (m : ℕ) (v : X) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ
        (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => J (knots m k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (J v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m) t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := hAffine
  have hDist := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakAffineTransfer p hab J knots hatU dN
    (fun m => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m)) hhat hDprofile hRaw
  have hDavg : ∀ m, dN m =
      @PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceUniformCellAverageLp a b hab (StrongDual ℝ X)
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualSpace p hD)
        (inferInstance : CompleteSpace (StrongDual ℝ X)) p.dual.q m q - bN m := by
    intro m
    exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLpSlopeIdentity (StrongDual ℝ X)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualSpace p hD)
      (inferInstance : CompleteSpace (StrongDual ℝ X)) p.dual a b hab m q qf
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m))
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (knots m)) hqSource (hd m) (hb m) (hSlope m)
  have hQavg := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakSourceAverageTendsto (StrongDual ℝ X)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualAdd p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakLimitsDualSpace p hD)
    (inferInstance : CompleteSpace (StrongDual ℝ X)) p.dual a b hab q
  obtain ⟨U,Uhat,d,bLim,σ,hσ,hbarweak,hhatweak,hdweak,hbweak,hident,hdist,hsum⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_limits_from_sequence_facts hab p hX J hJ barU hatU dN bN q hEnergy
      gap hgapProfile hgap hDist hDavg hQavg
  exact ⟨g,q,barU,hatU,dN,bN,U,Uhat,d,bLim,σ,hg,hgrad,hqActual,hbar,hhat,
    hDprofile,hBprofile,hσ,hbarweak,hhatweak,hdweak,hbweak,hident,hdist,hsum⟩

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_limits (hn : 1 ≤ n) (hDb : Bornology.IsBounded D)
    (knots : (m : ℕ) → Fin (m + 2) → X)
    (h0 : ∀ m, knots m 0 = 0)
    (hEuler : ∀ (m : ℕ) (k : Fin (m + 1)) (z : X),
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (knots m k.succ - knots m k.castSucc))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) +
      (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (knots m k.succ) z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.succ)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab (Nat.succ_pos m) k.succ)) :
    ∃ (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (q : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (barU hatU : ℕ → Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (dN bN : ℕ → Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (U Uhat : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (d bLim : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (σ : ℕ → ℕ),
      Continuous g ∧
      (∀ t, (g t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t) ∧
      (q =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t) ∧
      (∀ m, barU m =
        (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hab (Nat.succ_pos m) (fun k => knots m k.succ) p.q).toLp
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos m) (fun k => knots m k.succ))) ∧
      (∀ m, hatU m =
        (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hab (Nat.succ_pos m) (knots m) p.q).toLp
          (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (knots m) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      (∀ m, dN m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab m (knots m)) ∧
      (∀ m, bN m =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerFluxProfile p hD hab m g (knots m)) ∧
      StrictMono σ ∧
      (∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (barU (σ k))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (hatU (σ k))) atTop (𝓝 (L Uhat))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (dN (σ k))) atTop (𝓝 (L d))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (bN (σ k))) atTop (𝓝 (L bLim))) ∧
      Uhat = U ∧
      (∀ (v : X) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (U t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      d + bLim = q := by
  have hs : Wiener.Resolutivity.Dirichlet.dd12WeakEnergyPayload p hD hab F knots :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_given_euler_energy_subset p hD hn hDb hab F knots h0 hEuler
  change Wiener.Resolutivity.Dirichlet.dd12WeakConclusion p hD hab F hn hDb knots
  exact Wiener.Resolutivity.Dirichlet.dd12WeakCompose p hD hab F hn hDb knots hs

end DD12Source

end Wiener.Resolutivity.Dirichlet

end
