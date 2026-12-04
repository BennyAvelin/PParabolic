/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private def c29PhysicalDiagonalGood {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (δseq : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (k j : ℕ) : Prop :=
  let a0 := aseq.fields k
  let b0 := bseq.fields k
  let sa := F.limit g data a0.coefficient
  let sb := F.limit g data b0.coefficient
  let δ := δseq j
  let za := R.solution g data a0 δ
  let zb := R.solution g data b0 δ
  (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data a0 δ za t - sa.U t‖ < ((k : ℝ) + 1)⁻¹) ∧
  dist (za.maps.G za.lim.u) (sa.G sa.u) < ((k : ℝ) + 1)⁻¹ ∧
  (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b0 δ zb t - sb.U t‖ < ((k : ℝ) + 1)⁻¹) ∧
  dist (zb.maps.G zb.lim.u) (sb.G sb.u) < ((k : ℝ) + 1)⁻¹

/-- Assuming `hident` identifies the regularized and limiting data, a common
increasing regularization diagonal gives the uniform path and gradient error
bounds for both source approximations. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_common_physical_diagonal {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (hp : p.val ≤ 2) (δseq : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδ : Tendsto (fun j => (δseq j).val) atTop (𝓝 0)) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧
      Tendsto (fun k => (δseq (idx k)).val) atTop (𝓝 0) ∧
      ∀ k,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δseq (idx k))
            (R.solution g data (aseq.fields k) (δseq (idx k))) t -
            (F.limit g data (aseq.fields k).coefficient).U t‖ < ((k : ℝ) + 1)⁻¹) ∧
        dist ((R.solution g data (aseq.fields k) (δseq (idx k))).maps.G
          (R.solution g data (aseq.fields k) (δseq (idx k))).lim.u)
          ((F.limit g data (aseq.fields k).coefficient).G
            (F.limit g data (aseq.fields k).coefficient).u) < ((k : ℝ) + 1)⁻¹ ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δseq (idx k))
            (R.solution g data (bseq.fields k) (δseq (idx k))) t -
            (F.limit g data (bseq.fields k).coefficient).U t‖ < ((k : ℝ) + 1)⁻¹) ∧
        dist ((R.solution g data (bseq.fields k) (δseq (idx k))).maps.G
          (R.solution g data (bseq.fields k) (δseq (idx k))).lim.u)
          ((F.limit g data (bseq.fields k).coefficient).G
            (F.limit g data (bseq.fields k).coefficient).u) < ((k : ℝ) + 1)⁻¹ := by
  have heps (k : ℕ) : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
  have hgoodEventually : ∀ k, ∀ᶠ j in atTop,
      Wiener.Resolutivity.Obstacle.c29PhysicalDiagonalGood F R g data aseq bseq δseq k j := by
    intro k
    let sa := F.limit g data (aseq.fields k).coefficient
    let sb := F.limit g data (bseq.fields k).coefficient
    have hpropA := ((hident.1 g data (aseq.fields k)).1 hp).1
    have hpropB := ((hident.1 g data (bseq.fields k)).1 hp).1
    have hconvA := hpropA δseq hδ
    have hconvB := hpropB δseq hδ
    have hpathAE := hconvA.1 _ (heps k)
    have hpathBE := hconvB.1 _ (heps k)
    have hgradAE := hconvA.2.eventually (Metric.ball_mem_nhds _ (heps k))
    have hgradBE := hconvB.2.eventually (Metric.ball_mem_nhds _ (heps k))
    filter_upwards [hpathAE, hgradAE, hpathBE, hgradBE] with j hpa hga hpb hgb
    exact ⟨hpa, hga, hpb, hgb⟩
  have hthreshold : ∀ k, ∃ m, ∀ j, m ≤ j →
      Wiener.Resolutivity.Obstacle.c29PhysicalDiagonalGood F R g data aseq bseq δseq k j := by
    intro k
    exact Filter.eventually_atTop.1 (hgoodEventually k)
  let m : ℕ → ℕ := fun k => Classical.choose (hthreshold k)
  have hm (k j : ℕ) (hkj : m k ≤ j) :
      Wiener.Resolutivity.Obstacle.c29PhysicalDiagonalGood F R g data aseq bseq δseq k j :=
    Classical.choose_spec (hthreshold k) j hkj
  let idx : ℕ → ℕ := Nat.rec (m 0)
    (fun k prev => max (prev + 1) (m (k + 1)))
  have hidx_step (k : ℕ) : idx (k + 1) = max (idx k + 1) (m (k + 1)) := rfl
  have hm_idx : ∀ k, m k ≤ idx k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [hidx_step]
        exact Nat.le_max_right _ _
  have hidx_strict_step : ∀ k, idx k < idx (k + 1) := by
    intro k
    rw [hidx_step]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ hidx_strict_step
  have hidx_ge : ∀ k, k ≤ idx k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        rw [hidx_step]
        exact le_trans (Nat.succ_le_succ ih) (Nat.le_max_left _ _)
  have hidx_tendsto : Tendsto idx atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with k hk
    exact hk.trans (hidx_ge k)
  refine ⟨idx, hidx_strict, hδ.comp hidx_tendsto, ?_⟩
  intro k
  simpa only [Wiener.Resolutivity.Obstacle.c29PhysicalDiagonalGood] using hm k (idx k) (hm_idx k)

end Wiener.Resolutivity.Obstacle
end
