/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PhysicalDiagonal
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.RegularizedFluxLimits
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology

private theorem c29_tendsto_of_distance_bound {α : Type*} [PseudoMetricSpace α]
    (f g : ℕ → α) (z : α) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 z)) (hfg : ∀ k, dist (f k) (g k) ≤ r k) :
    Tendsto f atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h1 := hr.eventually_lt_const (half_pos hε)
  have h2 := hg.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [h1, h2] with k hk1 hk2
  have hk2' : dist (g k) z < ε/2 := hk2
  calc
    dist (f k) z ≤ dist (f k) (g k) + dist (g k) z := dist_triangle _ _ _
    _ ≤ r k + dist (g k) z := add_le_add (hfg k) (le_refl _)
    _ < ε := by linarith only [hk1, hk2']

private theorem c29_c27_convergence {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (a z : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (a0 z0 : Lp (PParabolic.HilbertVec n) p.q μ)
    (ha : Tendsto a atTop (𝓝 a0)) (hz : Tendsto z atTop (𝓝 z0)) :
    Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (a k) (z k)) atTop (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a0 z0)) :=
  (PParabolic.Obstacle.Internal.strong_flux_C27_step2 p hn a z a0 z0 ha hz).2

private theorem c29_tendsto_of_path_bounds {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (U V : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) (Z : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T)
    (hV : Tendsto V atTop (𝓝 Z))
    (hUV : ∀ k, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
      ‖U k t - V k t‖ < ((k : ℝ)+1)⁻¹) : Tendsto U atTop (𝓝 Z) := by
  have hr : Tendsto (fun k : ℕ => ((k : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply c29_tendsto_of_distance_bound U V Z _ hr hV
  intro k
  rw [dist_eq_norm]
  exact (ContinuousMap.norm_le _ (by positivity)).2 (fun t => (hUV k t).le)

private def c29PhysicalDiagonalLimitAt {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (δseq : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (idx : ℕ → ℕ) : Prop :=
      let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δseq (idx k))
          (R.solution g data (aseq.fields k) (δseq (idx k)))
      let Ub : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δseq (idx k))
          (R.solution g data (bseq.fields k) (δseq (idx k)))
      let ga : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
        (R.solution g data (aseq.fields k) (δseq (idx k))).maps.G
          (R.solution g data (aseq.fields k) (δseq (idx k))).lim.u
      let gb : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
        (R.solution g data (bseq.fields k) (δseq (idx k))).maps.G
          (R.solution g data (bseq.fields k) (δseq (idx k))).lim.u
      let wa := F.limit g data a
      let wb := F.limit g data b
      (∀ k,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖Ua k t - (F.limit g data (aseq.fields k).coefficient).U t‖ < ((k : ℝ)+1)⁻¹) ∧
        dist (ga k) ((F.limit g data (aseq.fields k).coefficient).G
          (F.limit g data (aseq.fields k).coefficient).u) < ((k : ℝ)+1)⁻¹ ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖Ub k t - (F.limit g data (bseq.fields k).coefficient).U t‖ < ((k : ℝ)+1)⁻¹) ∧
        dist (gb k) ((F.limit g data (bseq.fields k).coefficient).G
          (F.limit g data (bseq.fields k).coefficient).u) < ((k : ℝ)+1)⁻¹) ∧
      Tendsto Ua atTop (𝓝 wa.U) ∧ Tendsto Ub atTop (𝓝 wb.U) ∧
      Tendsto ga atTop (𝓝 (wa.G wa.u)) ∧ Tendsto gb atTop (𝓝 (wb.G wb.u)) ∧
      Tendsto (fun k => Ua k - Ub k) atTop (𝓝 (wa.U - wb.U)) ∧
      Tendsto (fun k => ga k - gb k) atTop (𝓝 (wa.G wa.u - wb.G wb.u)) ∧
      Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (gb k)) atTop
        (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a (wb.G wb.u))) ∧
      Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (bseq.fields k).coefficient (gb k)) atTop
        (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p b (wb.G wb.u))) ∧
      Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (gb k) -
        PParabolic.Obstacle.Internal.shiftedFluxLp p (bseq.fields k).coefficient (gb k)) atTop
        (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a (wb.G wb.u) - PParabolic.Obstacle.Internal.shiftedFluxLp p b (wb.G wb.u)))

/-- Assuming `hident` identifies the smooth limits with the regularized family
and gives convergence along background approximations, and `he` bounds the
chosen regularized approximants by their path and gradient errors, the common
diagonal converges to both specified limits in their paths, gradients,
differences, and shifted fluxes. -/
private theorem c29_given_physical_diagonal_limits {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (δseq : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) (idx : ℕ → ℕ)
    (he :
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
            (F.limit g data (bseq.fields k).coefficient).u) < ((k : ℝ) + 1)⁻¹) :
    c29PhysicalDiagonalLimitAt F R g data aseq bseq δseq idx := by
  let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δseq (idx k))
      (R.solution g data (aseq.fields k) (δseq (idx k)))
  let Ub : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δseq (idx k))
      (R.solution g data (bseq.fields k) (δseq (idx k)))
  let ga : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
    (R.solution g data (aseq.fields k) (δseq (idx k))).maps.G
      (R.solution g data (aseq.fields k) (δseq (idx k))).lim.u
  let gb : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
    (R.solution g data (bseq.fields k) (δseq (idx k))).maps.G
      (R.solution g data (bseq.fields k) (δseq (idx k))).lim.u
  have hsource := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_pair_approximation_limits p F R hident g data a b aseq bseq
  have hUA := c29_tendsto_of_path_bounds g Ua
    (fun k => (F.limit g data (aseq.fields k).coefficient).U) (F.limit g data a).U
    hsource.1 (fun k => (he k).1)
  have hUB := c29_tendsto_of_path_bounds g Ub
    (fun k => (F.limit g data (bseq.fields k).coefficient).U) (F.limit g data b).U
    hsource.2.1 (fun k => (he k).2.2.1)
  have hr : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hga := c29_tendsto_of_distance_bound ga
    (fun k => (F.limit g data (aseq.fields k).coefficient).G
      (F.limit g data (aseq.fields k).coefficient).u)
    ((F.limit g data a).G (F.limit g data a).u) _ hr hsource.2.2.1
    (fun k => (he k).2.1.le)
  have hgb := c29_tendsto_of_distance_bound gb
    (fun k => (F.limit g data (bseq.fields k).coefficient).G
      (F.limit g data (bseq.fields k).coefficient).u)
    ((F.limit g data b).G (F.limit g data b).u) _ hr hsource.2.2.2.1
    (fun k => (he k).2.2.2.le)
  have hfa := c29_c27_convergence p g.dim_pos
    (fun k => (aseq.fields k).coefficient) gb a
    ((F.limit g data b).G (F.limit g data b).u) aseq.tends hgb
  have hfb := c29_c27_convergence p g.dim_pos
    (fun k => (bseq.fields k).coefficient) gb b
    ((F.limit g data b).G (F.limit g data b).u) bseq.tends hgb
  exact ⟨he, hUA, hUB, hga, hgb, hUA.sub hUB, hga.sub hgb, hfa, hfb, hfa.sub hfb⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_physical_diagonal_limits {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (hp : p.val ≤ 2) (δseq : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδ : Tendsto (fun j => (δseq j).val) atTop (𝓝 0)) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧
      Tendsto (fun k => (δseq (idx k)).val) atTop (𝓝 0) ∧
      let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δseq (idx k))
          (R.solution g data (aseq.fields k) (δseq (idx k)))
      let Ub : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δseq (idx k))
          (R.solution g data (bseq.fields k) (δseq (idx k)))
      let ga : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
        (R.solution g data (aseq.fields k) (δseq (idx k))).maps.G
          (R.solution g data (aseq.fields k) (δseq (idx k))).lim.u
      let gb : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
        (R.solution g data (bseq.fields k) (δseq (idx k))).maps.G
          (R.solution g data (bseq.fields k) (δseq (idx k))).lim.u
      let wa := F.limit g data a
      let wb := F.limit g data b
      (∀ k,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖Ua k t - (F.limit g data (aseq.fields k).coefficient).U t‖ < ((k : ℝ)+1)⁻¹) ∧
        dist (ga k) ((F.limit g data (aseq.fields k).coefficient).G
          (F.limit g data (aseq.fields k).coefficient).u) < ((k : ℝ)+1)⁻¹ ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖Ub k t - (F.limit g data (bseq.fields k).coefficient).U t‖ < ((k : ℝ)+1)⁻¹) ∧
        dist (gb k) ((F.limit g data (bseq.fields k).coefficient).G
          (F.limit g data (bseq.fields k).coefficient).u) < ((k : ℝ)+1)⁻¹) ∧
      Tendsto Ua atTop (𝓝 wa.U) ∧ Tendsto Ub atTop (𝓝 wb.U) ∧
      Tendsto ga atTop (𝓝 (wa.G wa.u)) ∧ Tendsto gb atTop (𝓝 (wb.G wb.u)) ∧
      Tendsto (fun k => Ua k - Ub k) atTop (𝓝 (wa.U - wb.U)) ∧
      Tendsto (fun k => ga k - gb k) atTop (𝓝 (wa.G wa.u - wb.G wb.u)) ∧
      Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (gb k)) atTop
        (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a (wb.G wb.u))) ∧
      Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (bseq.fields k).coefficient (gb k)) atTop
        (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p b (wb.G wb.u))) ∧
      Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (gb k) -
        PParabolic.Obstacle.Internal.shiftedFluxLp p (bseq.fields k).coefficient (gb k)) atTop
        (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a (wb.G wb.u) - PParabolic.Obstacle.Internal.shiftedFluxLp p b (wb.G wb.u))) := by
  have hd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_common_physical_diagonal F R hident g data aseq bseq hp δseq hδ
  rcases hd with ⟨idx, hidx, hδi, he⟩
  refine ⟨idx, hidx, hδi, ?_⟩
  exact Wiener.Resolutivity.Obstacle.c29_given_physical_diagonal_limits F R hident g data aseq bseq δseq idx he

end Wiener.Resolutivity.Obstacle
end
