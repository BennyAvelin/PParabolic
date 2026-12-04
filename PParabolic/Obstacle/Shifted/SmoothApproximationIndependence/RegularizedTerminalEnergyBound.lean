/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedEnergy
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The data, gradient, reaction, and path of a regularized solution satisfy
the conditions required for its energy estimate. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_regsol_c14_witness {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d z.base.maps z.base.objects.w z.base.objects.derivative
      z.c14.reaction (fun t => if ht : t ∈ Set.Icc 0 d.T then
        z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0) := by
  let U : ℝ → d.H := fun t => if ht : t ∈ Set.Icc 0 d.T then
    z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0
  have hcont : ContinuousOn U (Set.Icc 0 d.T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Set.Icc 0 d.T).domRestrict U = z.base.objects.U := by
      funext t
      change (if h : (t : ℝ) ∈ Set.Icc 0 d.T then
        z.base.objects.U ⟨t, h.1, h.2⟩ else 0) = z.base.objects.U t
      rw [dif_pos t.property]
    rw [hEq]
    exact z.base.objects.U.continuous
  have hinit : U 0 = 0 := by
    have hzero := z.c14.initial.holds
    have h0 : (0 : ℝ) ∈ Set.Icc 0 d.T := ⟨le_rfl, d.T_pos.le⟩
    change (if ht : (0 : ℝ) ∈ Set.Icc 0 d.T then
      z.base.objects.U ⟨0, ht.1, ht.2⟩ else 0) = 0
    rw [dif_pos h0]
    simpa only [PParabolic.FunctionSpaces.Evolution.initialTime] using hzero
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo 0 d.T := by
    dsimp [PParabolic.FunctionSpaces.timeMeasure]
    exact self_mem_ae_restrict measurableSet_Ioo
  have hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        z.base.objects.w t := by
    filter_upwards [htime, z.base.path_agrees.holds] with t ht h
    have hIcc : t ∈ Set.Icc 0 d.T := ⟨ht.1.le, ht.2.le⟩
    have hU : U t = z.base.objects.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht.1, ht.2⟩) := by
      change (if h : t ∈ Set.Icc 0 d.T then
        z.base.objects.U ⟨t, h.1, h.2⟩ else 0) = _
      rw [dif_pos hIcc]
      rfl
    have hAt := h
    change (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        z.base.objects.w) t =
      (if h' : t ∈ Set.Ioo 0 d.T then
        z.base.objects.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, h'.1, h'.2⟩) else 0) at hAt
    have hbranch : (if h' : t ∈ Set.Ioo 0 d.T then
        z.base.objects.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, h'.1, h'.2⟩) else 0) =
        z.base.objects.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht.1, ht.2⟩) := dif_pos ht
    exact hU.trans (hbranch.symm.trans hAt.symm)
  refine ⟨hcont, hinit, hpath, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimePairing, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolStatePairing] using
      z.base.derivative_spec.holds
  · exact z.c14.obstacle.holds
  · exact z.c14.reaction_bounds.holds
  · intro v
    change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs d z.base.maps.G z.base.objects.w
        z.base.objects.derivative v =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationRhs d z.base.maps.P z.c14.reaction v
    exact congrFun z.c14.equation.holds v
  · exact z.c14.contact.holds

/-- A positive constant depending only on `p` bounds the energy of every
regularized solution in terms of its source, background, and regularization
parameter. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_actual_regsol_C20_bound (p : PParabolic.Exponent) :
    ∃ Cₚ : ℝ, 0 < Cₚ ∧
      ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (z : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
        let U : ℝ → d.H := fun t => if ht : t ∈ Set.Icc 0 d.T then
          z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d z.base.maps z.base.objects.w
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_regsol_c14_witness d z).1) Cₚ := by
  have hC20 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy p
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_statement at hC20
  obtain ⟨Cₚ, hCₚ, hbound⟩ := hC20
  refine ⟨Cₚ, hCₚ, ?_⟩
  intro n d z
  let U : ℝ → d.H := fun t => if ht : t ∈ Set.Icc 0 d.T then
    z.base.objects.U ⟨t, ht.1, ht.2⟩ else 0
  exact hbound d z.base.maps z.base.map_sections z.base.objects.w
    z.base.objects.derivative U z.c14.reaction (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_regsol_c14_witness d z)

end Wiener.Resolutivity.Obstacle
end
