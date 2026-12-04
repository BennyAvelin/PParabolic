/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakLimits
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakFluxConvergence
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakSlopeConvergence
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakSlopeToLp
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakFluxToLp
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakBalanceAE
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Weak limits of the literal Minty profiles. -/
@[expose] public section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The weak-limit properties for these Euler profiles and their limit data. -/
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

private theorem dd12WeakClaim4 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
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
    let flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) := blim
    let hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp blim
    (∃ hbn : ∀ j, MemLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
        ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
          Tendsto (fun j => L ((hbn j).toLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))))) atTop (𝓝 (L (hflux.toLp flux)))) := by
  rcases hfull with ⟨_hgc, hg, hq, hbar, hhat, hdN, hbN, _hσ, hbarw, hhatw, hdw, hbw, hident, hdist, hsum⟩
  dsimp only
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_flux_convergence_actual_toLp hn p hD hDb hab F g hg knots σ bN blim hbN hbw

private theorem dd12WeakClaim5 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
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
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, dlim t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  rcases hfull with ⟨_hgc, hg, hq, hbar, hhat, hdN, hbN, _hσ, hbarw, hhatw, hdw, hbw, hident, hdist, hsum⟩
  dsimp only
  intro v φ hφ hc hsub
  have hh := hdist v φ hφ hc hsub
  linarith only [hh]

private theorem dd12WeakClaim6 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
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
    let flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) := blim
    ((fun t => d t + flux t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)) := by
  rcases hfull with ⟨_hgc, hg, hq, hbar, hhat, hdN, hbN, _hσ, hbarw, hhatw, hdw, hbw, hident, hdist, hsum⟩
  dsimp only
  exact @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_balance_ae (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    inferInstance (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p.dual.q ⟨p.dual.q_one_lt.le⟩
    dlim blim q (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F) hsum hq



theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_source_weak_minty_bundle_b {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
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
    let d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) := dlim
    let flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD) := blim
    let hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := Lp.memLp blim
    (∃ hbn : ∀ j, MemLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b),
        ∀ L : StrongDual ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)),
          Tendsto (fun j => L ((hbn j).toLp (@PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (StrongDual ℝ (PParabolic.MixedGraph p hD)) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedAddCommGroup p hD) (PParabolic.Existence.Internal.dd12MintyGraphDualNormedSpace p hD) a b hab (σ j + 1) (Nat.zero_lt_succ (σ j)) (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => knots (σ j) k.succ) t))))) atTop (𝓝 (L (hflux.toLp flux)))) ∧
    (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, dlim t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
    ((fun t => d t + flux t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)) := by
  exact ⟨Wiener.Resolutivity.Dirichlet.dd12WeakClaim4 hn p hD hDb hab F knots g q barU hatU dN bN U Uhat dlim blim σ hfull,
    Wiener.Resolutivity.Dirichlet.dd12WeakClaim5 hn p hD hDb hab F knots g q barU hatU dN bN U Uhat dlim blim σ hfull,
    Wiener.Resolutivity.Dirichlet.dd12WeakClaim6 hn p hD hDb hab F knots g q barU hatU dN bN U Uhat dlim blim σ hfull⟩
end Wiener.Resolutivity.Dirichlet
end
