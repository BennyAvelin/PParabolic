/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationFixedFlux
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.ShiftedMinty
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
private theorem source_shifted_coe {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (a ξ : Lp (PParabolic.HilbertVec n) p.q μ) :
    (PParabolic.Obstacle.Internal.shiftedFluxLp p a ξ : α → PParabolic.HilbertVec n) =ᵐ[μ]
      (fun z => PParabolic.Equation.pFlux p (a z + ξ z) - PParabolic.Equation.pFlux p (a z)) := by
  filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (a + ξ)) (PParabolic.Equation.Internal.pFluxLp p a),
    PParabolic.Equation.Internal.coeFn_pFluxLp p (a + ξ), PParabolic.Equation.Internal.coeFn_pFluxLp p a, Lp.coeFn_add a ξ]
    with z hs ha hb hadd
  change (PParabolic.Equation.Internal.pFluxLp p (a + ξ) - PParabolic.Equation.Internal.pFluxLp p a) z = _
  rw [hs,Pi.sub_apply,ha,hb,hadd,Pi.add_apply]

private theorem source_shifted_error_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (a b ξ : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ξ - PParabolic.Obstacle.Internal.shiftedFluxLp p b ξ‖ =
      (eLpNorm (fun z => PParabolic.Equation.pFlux p (a z + ξ z) - PParabolic.Equation.pFlux p (a z) -
        PParabolic.Equation.pFlux p (b z + ξ z) + PParabolic.Equation.pFlux p (b z)) p.dual.q μ).toReal := by
  rw [Lp.norm_def]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub (PParabolic.Obstacle.Internal.shiftedFluxLp p a ξ) (PParabolic.Obstacle.Internal.shiftedFluxLp p b ξ),
    source_shifted_coe p a ξ,source_shifted_coe p b ξ] with z hz ha hb
  rw [hz,Pi.sub_apply,ha,hb]
  abel

private theorem source_path_sq_le_sup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U V : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    ‖U t - V t‖ ^ (2 : ℕ) ≤ (⨆ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖U s - V s‖ ^ (2 : ℕ)) := by
  have hc : Continuous (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖U s - V s‖ ^ (2 : ℕ)) :=
    (continuous_norm.comp (U.continuous.sub V.continuous)).pow 2
  exact le_csSup (isCompact_range hc).isBounded.bddAbove ⟨t,rfl⟩

private theorem uniform_paths_of_sq_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d) (V : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ j t, ‖U j t - V t‖ ^ (2 : ℕ) ≤ r j) :
    PParabolic.Perron.Internal.Resolutivity.Argument.uniformPathConvergence U V := by
  intro ε hε
  have he := hr.eventually (Iio_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [he] with j hj
  intro t
  have hh : ‖U j t - V t‖ ^ (2 : ℕ) < ε ^ (2 : ℕ) := (hbound j t).trans_lt hj
  nlinarith only [hh, hε, norm_nonneg (U j t - V t)]

/-- Assuming `h30` gives the physical family estimates, `hW` identifies the obstacle family,
`h6a` gives the positive-limit bounds, and `h6d` gives the positive-background estimates, the
negative paths converge uniformly for every fixed cutoff `m`. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_fixed_m_uniform_paths {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) 
    (h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H) :
    ∀ m, PParabolic.Perron.Internal.Resolutivity.Argument.uniformPathConvergence (fun j => (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1.path)
      (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2.path := by
  have hbg : PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H :=
    h6d.2
  obtain ⟨B,hB,hbounds⟩ := hbg.2
  have hflux := PParabolic.Perron.Internal.Resolutivity.Argument.negative_fixed_increment_flux_limit p d Θ D c W H ns h6a h6d
  let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d
  let b := PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H
  let a := PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns
  have ha (j : ℕ) : ‖a j‖ + ‖b‖ ≤ B + ‖b‖ := add_le_add (hbounds j) le_rfl
  intro m
  let data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData (PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q (c.ψ (ns m)))
  let ξ : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2
  have hp₁ (j : ℕ) : (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1.path = (F.limit g data (a j)).U := by
    change (W c.q (c.ψ (ns m)) (a j)).path = _
    rw [hW]
    rfl
  have hp₂ : (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2.path = (F.limit g data b).U := by
    rw [hW]
    rfl
  have hg₂ : (F.limit g data b).G (F.limit g data b).u = ξ := by
    dsimp only [ξ]
    rw [hW]
    rfl
  let err (j : ℕ) := (eLpNorm (PParabolic.Perron.Internal.Resolutivity.Argument.sourceFluxError (a j) b (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2)
    p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal
  have herr : Tendsto err atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hflux m).2
    exact hh
  have hnorm (j : ℕ) : ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (a j) ξ - PParabolic.Obstacle.Internal.shiftedFluxLp p b ξ‖ = err j := by
    rw [Wiener.Resolutivity.Argument.source_shifted_error_norm p]
    rfl
  have hnormPhys (j : ℕ) : ‖PParabolic.Obstacle.Internal.shiftedFluxLp p (a j)
      ((F.limit g data b).G (F.limit g data b).u) - PParabolic.Obstacle.Internal.shiftedFluxLp p b
      ((F.limit g data b).G (F.limit g data b).u)‖ = err j := by
    rw [hg₂]
    exact hnorm j
  by_cases hp : p.val ≤ 2
  · obtain ⟨C,hC,hst⟩ := h30.1.2.2.1 hp g (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) (B + ‖b‖)
      (norm_nonneg _) (add_nonneg hB (norm_nonneg _))
    have hlim : Tendsto (fun j => C * err j ^ (2 : ℕ)) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using tendsto_const_nhds.mul (herr.pow 2)
    apply Wiener.Resolutivity.Argument.uniform_paths_of_sq_bound d _ _ _ hlim
    intro j t
    have hstj := hst data (le_refl _) (a j) b (ha j)
    have hsup := Wiener.Resolutivity.Argument.source_path_sq_le_sup d (F.limit g data (a j)).U (F.limit g data b).U t
    have hest := hstj.trans_eq (congrArg (fun r : ℝ => C * r ^ (2 : ℕ)) (hnormPhys j))
    rw [hp₁,hp₂]
    have hgrad : 0 ≤ ‖(F.limit g data (a j)).G (F.limit g data (a j)).u -
        (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) := sq_nonneg _
    exact hsup.trans ((le_add_of_nonneg_right hgrad).trans hest)
  · have hp' : 2 < p.val := lt_of_not_ge hp
    have hlim : Tendsto (fun j => Cst * err j ^ p.dual.val) atTop (𝓝 0) := by
      have he := herr.rpow_const (Or.inr p.dual.pos.le)
      simpa only [Real.zero_rpow p.dual.pos.ne',mul_zero] using tendsto_const_nhds.mul he
    apply Wiener.Resolutivity.Argument.uniform_paths_of_sq_bound d _ _ _ hlim
    intro j t
    have hstj := h30.1.2.2.2 hp' g data (a j) b
    have hsup := Wiener.Resolutivity.Argument.source_path_sq_le_sup d (F.limit g data (a j)).U (F.limit g data b).U t
    have hest := hstj.trans_eq (congrArg (fun r : ℝ => Cst * r ^ p.dual.val) (hnormPhys j))
    rw [hp₁,hp₂]
    have hgrad : 0 ≤ ‖(F.limit g data (a j)).G (F.limit g data (a j)).u -
        (F.limit g data b).G (F.limit g data b).u‖ ^ p.val := Real.rpow_nonneg (norm_nonneg _) _
    exact hsup.trans ((le_add_of_nonneg_right hgrad).trans hest)
end Wiener.Resolutivity.Argument
end
