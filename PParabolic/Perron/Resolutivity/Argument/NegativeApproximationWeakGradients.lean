/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Perron.Resolutivity.Argument.FSourceWeakGradient
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationFiniteEnergy
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationValueLimits
import PParabolic.Perron.Resolutivity.Argument.ResolutivityCompactness.Bounds
import PParabolic.Perron.Resolutivity.Argument.ResolutivityCompactness.PathBound
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
private theorem convergence_to_ae_pinned {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℝ≥0∞} (f : ℕ → α → ℝ) (w v : α → ℝ)
    (hpin : v =ᵐ[μ] w) (hw : MemLp w r μ)
    (hconv : Tendsto (fun k => eLpNorm (fun z => f k z - w z) r μ) atTop (𝓝 0)) :
    MemLp v r μ ∧ Tendsto (fun k => eLpNorm (fun z => f k z - v z) r μ) atTop (𝓝 0) := by
  refine ⟨hw.ae_eq hpin.symm, ?_⟩
  exact hconv.congr (fun k => eLpNorm_congr_ae (hpin.mono fun z hz =>
    congrArg (fun x : ℝ => f k z - x) hz.symm))

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_weak_gradients {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ))
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) 
    (h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hF7b :
      (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z = sInf (Set.range fun m =>
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = sInf (Set.range fun m =>
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)) ∧
      ∃ B : ℝ, 0 ≤ B ∧
        (∀ j, PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections (wt j)) ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections w ∧
        (∀ j m, ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1‖ ≤ B ∧
          ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2‖ ≤ B) ∧
        (∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)‖ ≤ B) ∧ ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤ B) :
    (∀ j, Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z)
      p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) ∧
    (∃ B : ℝ, 0 ≤ B ∧
      (∀ j m, ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1‖ ≤ B) ∧
      (∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)‖ ≤ B)) ∧
    (∀ j, ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun m => L (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1))
        atTop (𝓝 (L (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j))))) := by
  rcases hF7b with ⟨hwt, _hw, B, hB, hwtsec, _hwsec, hfiniteBound, hwtBound, _hwBound⟩
  have hvalue := PParabolic.Perron.Internal.Resolutivity.Argument.negative_f7a_value_limits p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  have hp := hvalue.2.2.2.2 p.q p.q_one_lt.le p.q_lt_top.ne
  have hsections := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12a_finite_identities p d D c Cen Cst F R h30 W hW H ns
  let E₁ (j : ℕ) := ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j‖ ^ p.val +
    d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q ^ (2 : ℕ) * (volume d.Q).toReal
  let S₁ (j : ℕ) := Real.sqrt (|Cen| * E₁ j)
  have hE₁ (j : ℕ) : 0 ≤ E₁ j := by
    dsimp [E₁]
    exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) <|
      mul_nonneg (mul_nonneg d.T_pos.le (sq_nonneg _)) ENNReal.toReal_nonneg
  have hS₁ (j : ℕ) : 0 ≤ S₁ j := Real.sqrt_nonneg _
  have hPath₁ (j m : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      ‖(PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1.path t‖ ≤ S₁ j := by
    let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q (c.ψ (ns m))
    let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
    let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
    let a := PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j
    let phys := F.limit g data a
    have hpathEq : (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1.path = phys.U := by
      dsimp only [a, phys]
      rw [hW]
      dsimp only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt, PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30, PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData,
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData, PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce]
      rfl
    have hclaims := h30.1.1 g data a
    have henergy := hclaims.2.2.2.2.2.1
    have hgeomT : g.T = d.T := by rfl
    have hgeomQ : g.Q = d.Q := by rfl
    have hq : ‖data.q‖ = PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q := by
      change ‖c.q.val‖ = ‖c.q.val‖
      rfl
    let Eraw := ‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
    have henergy' : (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖phys.U t‖ ^ (2 : ℕ)) +
        ‖phys.G phys.u‖ ^ p.val ≤ Cen * Eraw := henergy
    have hEraw_nonneg : 0 ≤ Eraw := by
      dsimp [Eraw]
      exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) <|
        mul_nonneg (mul_nonneg g.T_pos.le (sq_nonneg _)) ENNReal.toReal_nonneg
    have hbound := PParabolic.Perron.Internal.Resolutivity.Argument.rfub4_path_from_energy d g.T phys.U ‖phys.G phys.u‖ Cen Eraw
      (norm_nonneg _) hEraw_nonneg henergy'
    have hEraw : Eraw = E₁ j := by
      dsimp only [Eraw, E₁, a, PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm]
      rw [hgeomT, hq, hgeomQ]
      rfl
    calc
      ‖(PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1.path t‖ = ‖phys.U t‖ := by
        rw [hpathEq]
        rfl
      _ ≤ Real.sqrt (|Cen| * Eraw) := hbound t
      _ = S₁ j := by dsimp only [S₁]; rw [hEraw]
  obtain ⟨A,hA,hbound⟩ := PParabolic.Perron.Internal.Resolutivity.Argument.rfub4_source_xnorm_bound d
  refine ⟨?_,⟨B,hB,fun j m => (hfiniteBound j m).1,hwtBound⟩,?_⟩
  · intro j
    exact (Wiener.Resolutivity.Argument.convergence_to_ae_pinned
      (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)
      _ (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j)) (hwt j) (hp.1 j).2.1 (hp.1 j).2.2).2
  · intro j
    have hconv := Wiener.Resolutivity.Argument.convergence_to_ae_pinned
      (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)
      _ (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j)) (hwt j) (hp.1 j).2.1 (hp.1 j).2.2
    apply PParabolic.Perron.Internal.Resolutivity.Argument.source_gradient_weak_of_value_strong d
      (fun m => (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1) (wt j)
      (fun m => (hsections j m).1) (hwtsec j) _ hconv.2
    refine ⟨A * B + S₁ j * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val), ?_⟩
    intro m
    calc
      ‖(PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1.value‖ ≤
          A * ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1‖ +
            S₁ j * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) :=
        hbound _ (S₁ j) (hS₁ j) (hsections j m).1 (hsections j m).2.1 (hPath₁ j m)
      _ ≤ A * B + S₁ j * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) :=
        add_le_add (mul_le_mul_of_nonneg_left (hfiniteBound j m).1 hA.le) le_rfl
end Wiener.Resolutivity.Argument
end
