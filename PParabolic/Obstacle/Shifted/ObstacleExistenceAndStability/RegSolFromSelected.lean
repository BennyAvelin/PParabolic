/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.ObstacleTest
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.PreContact
import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.DirectVI
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUnique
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
open PParabolic.Obstacle.Internal.Resolutivity.Obstacle
open PParabolic.Existence.Internal.Resolutivity.Obstacle
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30SelectedAssemblyModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule

private theorem c30_c14_carrier_result {p : PParabolic.Exponent} {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) :
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14StageResult d maps selected) := by
  obtain ⟨hContinuous, hZero, hRep, hDerivative, hObstacle, hBounds⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_precontact_facts
      d maps sections lim ULimit selected
  have hEquationValue := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_precontact_equation
    d maps sections lim ULimit selected).2
  have hEquation : ∀ v : d.X,
      (∫ t, lim.du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
          (maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + lim.mu y) * maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    intro v
    exact congrFun hEquationValue v
  have hContact := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_contact_of_direct_vi
    d maps sections lim ULimit selected
  let base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d := selected.base
  have hBaseLimits : base.c11Limits = lim := selected.base_c11Limits
  have hBaseObjects0 := base.objects_are_c11_limits
  have hBaseObjects : base.objects =
      ({ w := lim.u, derivative := lim.du, U := lim.U } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) := by
    have hRecord :
        (⟨base.c11Limits.u, base.c11Limits.du,
          base.c11Limits.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) =
        (⟨lim.u, lim.du, lim.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) :=
      congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d =>
        (⟨l.u, l.du, l.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d)) hBaseLimits
    exact hBaseObjects0.trans hRecord
  have hBaseUAt (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      base.objects.U t = lim.U t := by
    rw [hBaseObjects]
  have hBasePath (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      base.objects.U t = ULimit t.val := selected.base_path t
  have hLimPath : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, lim.U t = ULimit t.val := by
    intro t
    exact (hBaseUAt t).symm.trans (hBasePath t)
  have hInitial : lim.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
    calc
      lim.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) =
          ULimit (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val := hLimPath _
      _ = ULimit 0 := by simp
      _ = 0 := hZero
  have hBaseMaps : base.maps = maps := selected.base_maps
  have hBaseW : base.objects.w = lim.u := by
    have h := congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.w) hBaseObjects
    simpa using h
  have hBaseDu : base.objects.derivative = lim.du := by
    have h := congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.derivative) hBaseObjects
    simpa using h
  have hBasePAt (w : d.X) : base.maps.P w = maps.P w := by
    exact congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P w) hBaseMaps
  have hBaseGAt (w : d.X) : base.maps.G w = maps.G w := by
    exact congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.G w) hBaseMaps
  have hBaseGsol : base.maps.G base.objects.w = maps.G lim.u := by
    calc
      _ = maps.G base.objects.w :=
        congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.G base.objects.w) hBaseMaps
      _ = maps.G lim.u := congrArg (fun w : d.X => maps.G w) hBaseW
  have hEquationTransport :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolEquation d base.maps.P base.maps.G base.objects.w
        base.objects.derivative lim.mu :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRegSolTransportEquation d maps base lim hBaseDu hBasePAt hBaseGAt
      hBaseGsol hEquation
  have c14 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRegSolMakeC14 d maps lim base hBaseLimits hBaseUAt hBaseMaps
    hBaseW hInitial hObstacle hBounds hEquationTransport hContact
  have hC15Input : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15Input d maps lim := by
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15Input
    exact ⟨⟨ULimit, hContinuous, hZero, hRep, hDerivative⟩,
      hObstacle, hBounds, hEquation, hContact⟩
  exact ⟨c14, hC15Input⟩

private theorem c30_selected_vi_at_base {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : CDataRegSolMaps d)
    (sections : CDataRegSolMapSections d maps) (lim : CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : CDataRegSolSelectedLimits d maps sections lim ULimit) :
    ∀ v : d.X, (∀ᵐ y ∂cDataProductMeasure d, d.psiExtension y ≤ selected.base.maps.P v y) →
      0 ≤ c14RegSolVIResidual d selected.base.maps.P selected.base.maps.G
        selected.base.objects.w selected.base.objects.derivative v := by
  intro v hv
  let base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d := selected.base
  have hBaseLimits : base.c11Limits = lim := selected.base_c11Limits
  have hBaseObjects0 := base.objects_are_c11_limits
  have hBaseObjects : base.objects =
      ({ w := lim.u, derivative := lim.du, U := lim.U } :
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) := by
    have hRecord :
        (⟨base.c11Limits.u, base.c11Limits.du,
          base.c11Limits.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) =
        (⟨lim.u, lim.du, lim.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) :=
      congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d =>
        (⟨l.u, l.du, l.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d)) hBaseLimits
    exact hBaseObjects0.trans hRecord
  have hBaseW0 : base.objects.w = lim.u := by
    have h := congrArg
      (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.w) hBaseObjects
    simpa using h
  have hBaseDu0 : base.objects.derivative = lim.du := by
    have h := congrArg
      (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.derivative) hBaseObjects
    simpa using h
  have hBaseW : selected.base.objects.w = lim.u := by
    simpa [base] using hBaseW0
  have hBaseDu : selected.base.objects.derivative = lim.du := by
    simpa [base] using hBaseDu0
  have hBaseMaps := selected.base_maps
  have hBaseP : selected.base.maps.P = maps.P := congrArg
    (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P) hBaseMaps
  have hBaseG : selected.base.maps.G = maps.G := congrArg
    (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.G) hBaseMaps
  have hFeasible : ∀ᵐ y ∂cDataProductMeasure d, d.psiExtension y ≤ maps.P v y := by
    filter_upwards [hv] with y hy
    calc
      d.psiExtension y ≤ selected.base.maps.P v y := hy
      _ = maps.P v y := congrArg (fun P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d => P v y) hBaseP
  have hVI := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_selected_direct_vi
    d maps sections lim ULimit selected v hFeasible
  change 0 ≤ c14RegSolVIResidual d selected.base.maps.P selected.base.maps.G
    selected.base.objects.w selected.base.objects.derivative v
  rw [hBaseP, hBaseG, hBaseW, hBaseDu]
  exact hVI

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_regsol_of_selected {p : PParabolic.Exponent} {n : ℕ}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (ULimit : ℝ → d.H) (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) :
    Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) := by
  let contact : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14StageResult d maps selected :=
    Classical.choice (Wiener.Resolutivity.Obstacle.c30_c14_carrier_result d maps sections lim ULimit selected)
  have c15 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15 d selected.base contact.c14 := {
    variational := ⟨c30_selected_vi_at_base d maps sections lim ULimit selected⟩
    residual_equation := contact.c14.equation
    reaction_bounds := contact.c14.reaction_bounds
    contact := contact.c14.contact
  }
  refine ⟨{ maps := maps
            sections := sections
            lim := lim
            ULimit := ULimit
            selected := selected
            base := selected.base
            base_is_selected := rfl
            c14 := contact.c14
            c15 := c15
            unique := ?_ }⟩
  intro u du mu U hPair
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_regularized_solution_unique d maps.P maps.G
    sections.value_sections.holds sections.gradient_sections.holds u du mu U hPair

end Wiener.Resolutivity.Obstacle
end
