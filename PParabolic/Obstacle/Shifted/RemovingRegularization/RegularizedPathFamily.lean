/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RemovingRegularization.CarrierError
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolComparison
import PParabolic.Obstacle.Shifted.SingularObstacleStability
import PParabolic.Obstacle.Shifted.GradientErrorStability
import PParabolic.Obstacle.Shifted.RemovingRegularization.ParameterCompleteness
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local notation "C24Parameter" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}
private theorem c24RegSolPathsEq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d r := by rfl

private theorem c24_hpath_sq_le_sSup {n : ℕ} {D : Set (PParabolic.Space n)}
    {T : ℝ} (hT : 0 ≤ T) (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) :
    ‖u‖ ^ 2 ≤ sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T => ‖u t‖ ^ 2)) := by
  let f : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → ℝ := fun t => ‖u t‖ ^ 2
  let t₀ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := ⟨0, le_rfl, hT⟩
  have hnormPoint : ∀ t, ‖u t‖ ≤ ‖u‖ :=
    (ContinuousMap.norm_le u (norm_nonneg u)).1 le_rfl
  have hBdd : BddAbove (Set.range f) := by
    refine ⟨‖u‖ ^ 2, ?_⟩
    rintro x ⟨t, rfl⟩
    have ht := hnormPoint t
    nlinarith [norm_nonneg (u t)]
  have hmem (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) : f t ∈ Set.range f :=
    Set.mem_range_self t
  have hsup_nonneg : 0 ≤ sSup (Set.range f) := by
    have hle := le_csSup hBdd (hmem t₀)
    dsimp [f] at hle
    have hn : 0 ≤ ‖u t₀‖ ^ 2 := sq_nonneg ‖u t₀‖
    linarith
  have hbound (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) : f t ≤ sSup (Set.range f) :=
    le_csSup hBdd (hmem t)
  have hnorm : ‖u‖ ≤ Real.sqrt (sSup (Set.range f)) := by
    apply (ContinuousMap.norm_le u (Real.sqrt_nonneg _)).2
    intro t
    have hs := hbound t
    dsimp [f] at hs
    have hr : 0 ≤ Real.sqrt (sSup (Set.range f)) := Real.sqrt_nonneg _
    nlinarith [norm_nonneg (u t), Real.sq_sqrt hsup_nonneg, hr]
  calc
    ‖u‖ ^ 2 ≤ Real.sqrt (sSup (Set.range f)) ^ 2 := by
      nlinarith [norm_nonneg u, Real.sqrt_nonneg (sSup (Set.range f))]
    _ = sSup (Set.range f) := Real.sq_sqrt hsup_nonneg

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_carrier_family_step1_source
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (hp : p.val ≤ 2)
    (z : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
    :
    (∃ C : ℝ, 0 < C ∧ ∀ (δ σ : C24Parameter),
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z σ‖ ^ 2 +
        ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z δ - PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ‖ ^ 2 ≤
            C * ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierError d hp z δ σ‖ ^ 2) ∧
    (∀ (δ σ : C24Parameter),
      ((∀ y, ‖PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ y) -
        PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z σ y)‖ ≤
          2 * (2 : ℝ) ^ (2 - p.val) *
            ((δ.val : ℝ) ^ (p.val - 1) + (σ.val : ℝ) ^ (p.val - 1))) ∧
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierError d hp z δ σ‖ ≤
          2 * (2 : ℝ) ^ (2 - p.val) *
            ((δ.val : ℝ) ^ (p.val - 1) + (σ.val : ℝ) ^ (p.val - 1)) *
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ ^ (1 / p.conjugate))) ∧
    ∃! lim : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T ×
        Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z)
        (Filter.comap (Subtype.val : C24Parameter → NNReal)
          (nhdsWithin 0 (Set.Ioi (0 : NNReal)))) (𝓝 lim.1) ∧
      Tendsto (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z)
        (Filter.comap (Subtype.val : C24Parameter → NNReal)
          (nhdsWithin 0 (Set.Ioi (0 : NNReal)))) (𝓝 lim.2) ∧
      ∀ δseq : ℕ → C24Parameter,
        Tendsto δseq atTop (Filter.comap (Subtype.val : C24Parameter → NNReal)
          (nhdsWithin 0 (Set.Ioi (0 : NNReal)))) →
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z (δseq k))
          atTop (𝓝 lim.1) ∧
        Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z (δseq k))
          atTop (𝓝 lim.2) := by
  let U : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := fun δ =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp z δ
  let V : C24Parameter → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := fun δ =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp z δ
  let E : C24Parameter → C24Parameter →
      Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    fun δ σ => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierError d hp z δ σ
  have hE : ∀ δ σ, ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      E δ σ y = PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y (V σ y) -
        PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y (V σ y) := by
    intro δ σ
    change ↑↑(PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierError d hp z δ σ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y (V σ y) -
        PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y (V σ y))
    exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierError_memLp d hp z δ σ).coeFn_toLp
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let m : ℝ := μ.real Set.univ
  let Q : ℝ := ‖d.q‖
  let B : ℝ := 2 * (eLpNorm d.aExtension p.q μ).toReal
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hT : 0 ≤ d.T := d.T_pos.le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨C, hC, hFamily⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_singular_stability_source (n := n) p hp m d.T Q B hm hT hB
  have hCnonneg : 0 ≤ C := hC.le
  have hBound : ∀ δ σ,
      ‖U δ - U σ‖ ^ 2 + ‖V δ - V σ‖ ^ 2 ≤ C * ‖E δ σ‖ ^ 2 := by
    intro δ σ
    let dδ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ
    let dσ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp σ
    have hσ : if p.val ≤ 2 then 0 < σ.val ∧ σ.val ≤ 1 else σ.val = 0 := by
      simp [hp, σ.property]
    have hBdata :
        (eLpNorm dδ.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dδ)).toReal +
          (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dδ)).toReal ≤ B := by
      have hμδ : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dδ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := rfl
      rw [hμδ]
      simp [B, μ, dδ, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt]
      nlinarith
    have hSource := hFamily dδ rfl rfl rfl dδ.aNeighborhood dδ.aNeighborhood_open
      dδ.aExtension dδ.aExtension_smooth dδ.aNeighborhood_contains_closedCylinder
      σ.val hσ (z δ) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24StageCarrier d hp z δ σ) hBdata
    have hPath : ‖U δ - U σ‖ ^ 2 ≤
        sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖U δ t - U σ t‖ ^ 2)) := by
      exact Wiener.Resolutivity.Obstacle.c24_hpath_sq_le_sSup d.T_pos.le (U δ - U σ)
    have hGrad : ‖V δ - V σ‖ =
        (eLpNorm (fun y => V δ y - V σ y) p.q μ).toReal := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_ae (Lp.coeFn_sub (V δ) (V σ)))
    have hErr : ‖E δ σ‖ =
        (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y (V σ y) -
          PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y (V σ y)) p.dual.q μ).toReal := by
      dsimp [E, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierError]
      exact Lp.norm_toLp _ _
    have hEst :
        sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖U δ t - U σ t‖ ^ 2)) +
          (eLpNorm (fun y => V δ y - V σ y) p.q μ).toReal ^ 2 ≤
        C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y (V σ y) -
          PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y (V σ y)) p.dual.q μ).toReal ^ 2 := hSource
    calc
      ‖U δ - U σ‖ ^ 2 + ‖V δ - V σ‖ ^ 2 ≤
          sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖U δ t - U σ t‖ ^ 2)) +
            (eLpNorm (fun y => V δ y - V σ y) p.q μ).toReal ^ 2 :=
        add_le_add hPath (by rw [hGrad])
      _ ≤ C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y (V σ y) -
          PParabolic.Existence.Internal.shiftedFlux p σ.val d.aExtension y (V σ y)) p.dual.q μ).toReal ^ 2 := hEst
      _ = C * ‖E δ σ‖ ^ 2 := by rw [hErr]
  have hComplete := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_parameter_family_filter_complete d hp C hCnonneg U V
    (fun _ σ => V σ) E hE hBound
  rcases hComplete with ⟨hB3, hDistance, hLimit⟩
  exact ⟨⟨C, hC, hDistance⟩, hB3, hLimit⟩


end Wiener.Resolutivity.Obstacle
end
