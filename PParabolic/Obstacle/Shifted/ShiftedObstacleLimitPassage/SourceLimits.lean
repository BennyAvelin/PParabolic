/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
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

/-- Identification of the given limits, with the given canonical
regularized family. Only representation and defining convergence occur here. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification (p : PParabolic.Exponent) (n : ℕ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
  ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
    let w := F.limit g data a
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g w.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g w.u w.U ∧
    ∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(F.limit g data (seq.fields k).coefficient).U t - w.U t‖ < ε) ∧
      Tendsto (fun k =>
        (F.limit g data (seq.fields k).coefficient).G
          (F.limit g data (seq.fields k).coefficient).u) atTop (𝓝 (w.G w.u))

/-- The two distributional assertions, without inherited bounds. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalEquations (p : PParabolic.Exponent) (n : ℕ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
    let w := F.limit g data a
    (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ g.Q → (∀ y, 0 ≤ φ y) →
      0 ≤ ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ) ∧
    (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → O ⊆ g.Q →
      ∀ M : ℝ, g.T * ‖data.q‖ < M → (∀ y ∈ O, data.psi y = -M) →
      ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ O →
      (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ.restrict O) = 0)

/-- The singular estimate for fixed source geometry and norm bounds. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalSingularEstimate {n : ℕ} (p : PParabolic.Exponent) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (K B C : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  ∀ (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), ‖data.q‖ ≤ K →
    ∀ a b : Lp (PParabolic.HilbertVec n) p.q g.μ, ‖a‖ + ‖b‖ ≤ B →
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
      ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
    ‖(F.limit g data a).G (F.limit g data a).u -
      (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) ≤
    C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
      PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ (2 : ℕ)

/-- The degenerate estimate with the source p-prime exponent. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalDegenerateEstimate (p : PParabolic.Exponent) (n : ℕ) (Cst : ℝ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
  ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a b : Lp (PParabolic.HilbertVec n) p.q g.μ),
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
      ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
    ‖(F.limit g data a).G (F.limit g data a).u -
      (F.limit g data b).G (F.limit g data b).u‖ ^ p.val ≤
    Cst * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
      PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ p.dual.val

/-- The literal source supremum of squared H norms is the squared uniform path norm. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_hpath_sup_sq {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (U : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) :
    (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖U t‖ ^ (2 : ℕ)) = ‖U‖ ^ (2 : ℕ) := by
  let _ : Nonempty (PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T) := ⟨PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos⟩
  have hb : BddAbove (Set.range (fun t => ‖U t‖ ^ (2 : ℕ))) := by
    refine ⟨‖U‖ ^ 2, ?_⟩
    rintro x ⟨t, rfl⟩
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (U.norm_coe_le_norm t)
  have htop : (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖U t‖ ^ (2 : ℕ)) ≤ ‖U‖ ^ 2 := by
    apply ciSup_le
    intro t
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (U.norm_coe_le_norm t)
  let M : ℝ := ⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖U t‖ ^ (2 : ℕ)
  have hM : 0 ≤ M := le_trans (sq_nonneg _) (le_ciSup hb (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos))
  have hs := Real.sq_sqrt hM
  have hn : ‖U‖ ≤ Real.sqrt M := by
    apply (ContinuousMap.norm_le U (Real.sqrt_nonneg _)).2
    intro t
    have ht : ‖U t‖ ^ 2 ≤ M := le_ciSup hb t
    have ht0 := norm_nonneg (U t)
    have hs0 := Real.sqrt_nonneg M
    nlinarith only [ht, ht0, hs0, hs]
  have hlow : ‖U‖ ^ 2 ≤ M := by
    calc
      ‖U‖ ^ 2 ≤ (Real.sqrt M) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hn
      _ = M := hs
  exact le_antisymm htop hlow

private theorem c29_hpath_tendsto_of_uniform {n : ℕ} (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (U : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T) (V : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖U k t - V t‖ < ε) :
    Tendsto U atTop (𝓝 V) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with k hk
  rw [dist_eq_norm]
  have hnorm : ‖U k - V‖ ≤ ε / 2 :=
    (ContinuousMap.norm_le (U k - V) (half_pos hε).le).2 (fun t => (hk t).le)
  exact hnorm.trans_lt (half_lt_self hε)

/-- Convergence of the actual two source approximation families, including
uniform paths, both gradients, the exact crossed error, and the full source
supremum-plus-gradient quantities in both source exponents. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_pair_approximation_limits {n : ℕ} (p : PParabolic.Exponent)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a b : Lp (PParabolic.HilbertVec n) p.q g.μ)
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b) :
    let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T :=
      fun k => (F.limit g data (aseq.fields k).coefficient).U
    let Ub : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T :=
      fun k => (F.limit g data (bseq.fields k).coefficient).U
    let ga : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (F.limit g data (aseq.fields k).coefficient).G
        (F.limit g data (aseq.fields k).coefficient).u
    let gb : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (F.limit g data (bseq.fields k).coefficient).G
        (F.limit g data (bseq.fields k).coefficient).u
    let wa := F.limit g data a
    let wb := F.limit g data b
    let E : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q g.μ := fun k =>
      PParabolic.Obstacle.Internal.shiftedFluxLp p (aseq.fields k).coefficient (gb k) -
        PParabolic.Obstacle.Internal.shiftedFluxLp p (bseq.fields k).coefficient (gb k)
    let Eab : Lp (PParabolic.HilbertVec n) p.dual.q g.μ :=
      PParabolic.Obstacle.Internal.shiftedFluxLp p a (wb.G wb.u) - PParabolic.Obstacle.Internal.shiftedFluxLp p b (wb.G wb.u)
    Tendsto Ua atTop (𝓝 wa.U) ∧ Tendsto Ub atTop (𝓝 wb.U) ∧
    Tendsto ga atTop (𝓝 (wa.G wa.u)) ∧ Tendsto gb atTop (𝓝 (wb.G wb.u)) ∧
    Tendsto (fun k => Ua k - Ub k) atTop (𝓝 (wa.U - wb.U)) ∧
    Tendsto (fun k => ga k - gb k) atTop (𝓝 (wa.G wa.u - wb.G wb.u)) ∧
    Tendsto E atTop (𝓝 Eab) ∧
    Tendsto (fun k => ‖E k‖ ^ (2 : ℕ)) atTop (𝓝 (‖Eab‖ ^ (2 : ℕ))) ∧
    Tendsto (fun k => ‖E k‖ ^ p.dual.val) atTop (𝓝 (‖Eab‖ ^ p.dual.val)) ∧
    Tendsto (fun k =>
      (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖(Ua k - Ub k) t‖ ^ (2 : ℕ)) +
        ‖ga k - gb k‖ ^ (2 : ℕ)) atTop
      (𝓝 ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖(wa.U - wb.U) t‖ ^ (2 : ℕ)) +
        ‖wa.G wa.u - wb.G wb.u‖ ^ (2 : ℕ))) ∧
    Tendsto (fun k =>
      (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖(Ua k - Ub k) t‖ ^ (2 : ℕ)) +
        ‖ga k - gb k‖ ^ p.val) atTop
      (𝓝 ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖(wa.U - wb.U) t‖ ^ (2 : ℕ)) +
        ‖wa.G wa.u - wb.G wb.u‖ ^ p.val)) := by
  have ha := hident.2 g data a
  have hb := hident.2 g data b
  have hUa := Wiener.Resolutivity.Obstacle.c29_hpath_tendsto_of_uniform g _ _ (ha.2.2 aseq).1
  have hUb := Wiener.Resolutivity.Obstacle.c29_hpath_tendsto_of_uniform g _ _ (hb.2.2 bseq).1
  have hga := (ha.2.2 aseq).2
  have hgb := (hb.2.2 bseq).2
  have hUdiff := hUa.sub hUb
  have hGdiff := hga.sub hgb
  have hEa := (PParabolic.Obstacle.Internal.strong_flux_C27_step2 p g.dim_pos
    (fun k => (aseq.fields k).coefficient)
    (fun k => (F.limit g data (bseq.fields k).coefficient).G
      (F.limit g data (bseq.fields k).coefficient).u)
    a ((F.limit g data b).G (F.limit g data b).u) aseq.tends hgb).2
  have hEb := (PParabolic.Obstacle.Internal.strong_flux_C27_step2 p g.dim_pos
    (fun k => (bseq.fields k).coefficient)
    (fun k => (F.limit g data (bseq.fields k).coefficient).G
      (F.limit g data (bseq.fields k).coefficient).u)
    b ((F.limit g data b).G (F.limit g data b).u) bseq.tends hgb).2
  have hE := hEa.sub hEb
  have hEsq := hE.norm.pow 2
  have hEdual := hE.norm.rpow_const (Or.inr p.dual.pos.le)
  have hUsq := hUdiff.norm.pow 2
  have hGsq := hGdiff.norm.pow 2
  have hGp := hGdiff.norm.rpow_const (Or.inr p.pos.le)
  refine ⟨hUa, hUb, hga, hgb, hUdiff, hGdiff, hE, hEsq, hEdual, ?_, ?_⟩
  · simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_hpath_sup_sq] using hUsq.add hGsq
  · simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_hpath_sup_sq] using hUsq.add hGp

end Wiener.Resolutivity.Obstacle
end
