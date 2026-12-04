/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakLimits
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointHelper
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerFamilyUnscaled
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyDiscrete
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakFluxConvergence
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakSlopeConvergence
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakSlopeToLp
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakFluxToLp
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakBalanceAE
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointSlopeClass
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointPathClasses
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Weak-limit conditions for the literal Minty profiles. -/
@[expose] public section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The full weak-limit conditions for the source profiles and data. -/
private def dd12FullWeak {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (barU hatU : ℕ → Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dN bN : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U Uhat : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dlim blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (σ : ℕ → ℕ)
 : Prop :=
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
      (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (barU (σ k))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (hatU (σ k))) atTop (𝓝 (L Uhat))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (dN (σ k))) atTop (𝓝 (L dlim))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (bN (σ k))) atTop (𝓝 (L blim))) ∧
      Uhat = U ∧
      (∀ (v : (PParabolic.MixedGraph p hD)) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (U t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, dlim t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      dlim + blim = q

private theorem dd12EndpointClaim1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (barU hatU : ℕ → Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dN bN : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U Uhat : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dlim blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (σ : ℕ → ℕ)
    (hfull : dd12FullWeak hn p hD hDb hab F knots g q barU hatU dN bN U Uhat dlim blim σ) :
  let u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD := U
  let hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp U
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  letI : NormedAddCommGroup ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩
  letI : NormedSpace ℝ ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
  (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12StepGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (hu.toLp u)))) := by
  rcases hfull with ⟨_hgc, _hg, _hq, hbar, hhat, hdN, _hbN, _hσ, hbarw, hhatw, hdw, hbw, hident, hdist, hsum⟩
  try dsimp only
  intro L
  have he j := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_step_class_eq p hD hab (σ j) (knots (σ j)) (barU (σ j)) (hbar (σ j))
  simpa only [he, Lp.toLp_coeFn] using hbarw L

private theorem dd12EndpointClaim2 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (barU hatU : ℕ → Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dN bN : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U Uhat : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dlim blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (σ : ℕ → ℕ)
    (hfull : dd12FullWeak hn p hD hDb hab F knots g q barU hatU dN bN U Uhat dlim blim σ) :
  let uhat : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD := Uhat
  let huhat : MemLp uhat p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp Uhat
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  letI : NormedAddCommGroup ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩
  letI : NormedSpace ℝ ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
  (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (huhat.toLp uhat)))) := by
  rcases hfull with ⟨_hgc, _hg, _hq, hbar, hhat, hdN, _hbN, _hσ, hbarw, hhatw, hdw, hbw, hident, hdist, hsum⟩
  try dsimp only
  intro L
  have he j := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_affine_class_eq p hD hab (σ j) (knots (σ j)) (hatU (σ j)) (hhat (σ j))
  simpa only [he, Lp.toLp_coeFn] using hhatw L

private theorem dd12EndpointClaim3 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (barU hatU : ℕ → Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dN bN : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U Uhat : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dlim blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (σ : ℕ → ℕ)
    (hfull : dd12FullWeak hn p hD hDb hab F knots g q barU hatU dN bN U Uhat dlim blim σ) :
  let d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) := dlim
  let hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp dlim
  letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
  letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  letI : NormedAddCommGroup ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
    @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩
  letI : NormedSpace ℝ ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
    @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
  (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (hd.toLp d)))) := by
  rcases hfull with ⟨_hgc, _hg, _hq, hbar, hhat, hdN, _hbN, _hσ, hbarw, hhatw, hdw, hbw, hident, hdist, hsum⟩
  try dsimp only
  intro L
  have he j := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_slope_class_eq p hD hab (σ j) (knots (σ j)) (dN (σ j)) (hdN (σ j))
  simpa only [he, Lp.toLp_coeFn] using hdw L

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_weak_from_source_data_a {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (knots : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (g : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (q : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (barU hatU : ℕ → Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dN bN : ℕ → Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U Uhat : Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (dlim blim : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (σ : ℕ → ℕ)
    (hfull : Continuous g ∧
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
      (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (barU (σ k))) atTop (𝓝 (L U))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (hatU (σ k))) atTop (𝓝 (L Uhat))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (dN (σ k))) atTop (𝓝 (L dlim))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
        Tendsto (fun k => L (bN (σ k))) atTop (𝓝 (L blim))) ∧
      Uhat = U ∧
      (∀ (v : (PParabolic.MixedGraph p hD)) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (U t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, dlim t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      dlim + blim = q) :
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
  (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12StepGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (hu.toLp u)))) ∧
    (∀ L : StrongDual ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (huhat.toLp uhat)))) ∧
    (∀ L : Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivativeTimeLp p hD hab (Nat.succ_pos (σ j)) (knots (σ j))))
        atTop (𝓝 (L (hd.toLp d)))) := by
  exact ⟨Wiener.Resolutivity.Dirichlet.dd12EndpointClaim1 hn p hD hDb hab F knots g q barU hatU dN bN U Uhat dlim blim σ hfull,
    Wiener.Resolutivity.Dirichlet.dd12EndpointClaim2 hn p hD hDb hab F knots g q barU hatU dN bN U Uhat dlim blim σ hfull,
    Wiener.Resolutivity.Dirichlet.dd12EndpointClaim3 hn p hD hDb hab F knots g q barU hatU dN bN U Uhat dlim blim σ hfull⟩
end Wiener.Resolutivity.Dirichlet
end
