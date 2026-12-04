/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_of_continuous {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : ℝ → d.H) (hCont : ContinuousOn U (Set.Icc 0 d.T)) :
    ContinuousMap (Set.Icc (0 : ℝ) d.T) d.H := ⟨fun t => U t, hCont.domRestrict⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_value {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : ℝ → d.H) (hCont : ContinuousOn U (Set.Icc 0 d.T))
    (t : Set.Icc (0 : ℝ) d.T) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_of_continuous d U hCont t = U t.1 := rfl

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_zero {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : ℝ → d.H) (hCont : ContinuousOn U (Set.Icc 0 d.T)) (hzero : U 0 = 0) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_of_continuous d U hCont ⟨0, Set.left_mem_Icc.mpr d.T_pos.le⟩ = 0 := by
  rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_value]
  exact hzero

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_norm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : ℝ → d.H) (hCont : ContinuousOn U (Set.Icc 0 d.T)) :
    ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_of_continuous d U hCont‖ = ⨆ t : Set.Icc (0 : ℝ) d.T, ‖U t.1‖ := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  rfl

public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_source_representative {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (J U : ℝ → d.H) : Prop :=
  U =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] J

public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_representative_statement {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (J : ℝ → d.H)
    (V : ContinuousMap (Set.Icc (0 : ℝ) d.T) d.H) : Prop :=
  J =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => if ht : t ∈ Set.Ioo (0 : ℝ) d.T then
    V ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩⟩ else 0)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_representative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U J : ℝ → d.H) (V : ContinuousMap (Set.Icc (0 : ℝ) d.T) d.H)
    (hV : ∀ t, V t = U t.1)
    (hRep : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_source_representative d J U) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_representative_statement d J V := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_representative_statement PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_path_source_representative at *
  have hSelf : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo 0 d.T := by
    change ∀ᵐ t ∂volume.restrict (Set.Ioo 0 d.T), t ∈ Set.Ioo 0 d.T
    exact self_mem_ae_restrict measurableSet_Ioo
  filter_upwards [hRep, hSelf] with t hrep ht
  rw [dif_pos ht]
  calc
    J t = U t := hrep.symm
    _ = V ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩⟩ := (hV ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩⟩).symm

end Wiener.Resolutivity.Obstacle
end
