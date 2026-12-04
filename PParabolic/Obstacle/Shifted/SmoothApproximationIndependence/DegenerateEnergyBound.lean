/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.RegularizedTerminalEnergyBound
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedEnergySupremum
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedSolutionBarrier
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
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
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219bBaseModule

private theorem c26_energy_regsol_fields {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    s.base.maps = s.maps ∧ s.base.objects.w = s.lim.u ∧
    s.base.objects.derivative = s.lim.du ∧ s.c14.reaction = s.lim.mu := by
  have hm : s.base.maps = s.maps := by
    rw [s.base_is_selected]
    exact s.selected.base_maps
  have hl : s.base.c11Limits = s.lim := by
    rw [s.base_is_selected]
    exact s.selected.base_c11Limits
  have ho := s.base.objects_are_c11_limits
  rw [hl] at ho
  exact ⟨hm, congrArg PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects.w ho,
    congrArg PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects.derivative ho,
    s.c14.reaction_is_selected_c11_limit.trans
      (congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d => l.mu) hl)⟩

private theorem c26_energy_terminal_slice {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (f : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIntegral d d.T f = ∫ y, f y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d).measurableSet
  apply integral_congr_ae
  filter_upwards [hself] with y hy
  have ht : y.2 ∈ Set.Ioc (0 : ℝ) d.T := ⟨hy.2.1, hy.2.2.le⟩
  simp only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SliceIndicator, if_pos ht, one_mul]

private theorem c26_energy_terminal_sup_nonneg {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (U : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) :
    0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared d U (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) := by
  have hf : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖U t‖ ^ 2) :=
    U.continuous.norm.pow 2
  have hb : BddAbove (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖U t‖ ^ 2)) := by
    simpa only [Set.image_univ] using (isCompact_univ.image hf).bddAbove
  have hsub : Set.range (fun s : {s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T // s.val ≤ d.T} =>
      ‖U s.val‖ ^ 2) ⊆ Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T => ‖U t‖ ^ 2) := by
    rintro z ⟨s, rfl⟩
    exact ⟨s.val, rfl⟩
  let s0 : {s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T // s.val ≤ d.T} :=
    ⟨PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos, d.T_pos.le⟩
  exact (sq_nonneg ‖U s0.val‖).trans
    (le_csSup (hb.mono hsub) (Set.mem_range_self s0))


private theorem c26_lp_norm_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (g : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖g‖ = (∫ y, ‖g y‖ ^ p.val ∂μ) ^ (1 / p.val) := by
  rw [Lp.norm_def,
    (Lp.memLp g).eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  simp only [PParabolic.Exponent.q_toReal, one_div]

private def C26GradientBound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (K : ℝ)
    (g : Lp (PParabolic.HilbertVec n) p.q μ) : Prop :=
  (∫ y, ‖g y‖ ^ p.val ∂μ) ≤ K ∧ ‖g‖ ≤ K ^ (1 / p.val)

attribute [local irreducible] C26GradientBound

private theorem c26_drop_sup_degenerate (p : PParabolic.Exponent) (hp : 2 < p.val)
    (Cp A J R E : ℝ) (hA : 0 ≤ A)
    (h : A + J ≤ Cp * (if p.val ≤ 2 then R else E)) : J ≤ Cp * E := by
  have h' := (le_add_of_nonneg_left hA).trans h
  exact h'.trans_eq (congrArg (fun z : ℝ => Cp * z) (if_neg (not_le_of_gt hp)))

private theorem c26_degenerate_energy_at {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (hp : 2 < p.val) (Cp : ℝ)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X) (UP : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T)
    (hSource : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d maps w UP Cp) :
    C26GradientBound p
      (Cp * (d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)) (maps.G w) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion at hSource
  have ht := hSource (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)
  have hnon := c26_energy_terminal_sup_nonneg d UP
  have hgrad := c26_drop_sup_degenerate p hp Cp
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared d UP (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d d.T +
      (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d d.T +
      d.T * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d d.T)
    (d.T * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d d.T) hnon ht
  have hInt : (∫ y, ‖maps.G w y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      Cp * (d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) := by
    simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral,
      c26_energy_terminal_slice, integral_const, smul_eq_mul, mul_one] using hgrad
  unfold C26GradientBound
  refine ⟨hInt, ?_⟩
  exact (c26_lp_norm_integral p (maps.G w)).trans_le
    (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hInt (by positivity))

/-- In the degenerate range, the uniform estimate controls the source joint gradient independently
of the smooth background, with the exponent-only constant chosen before data. -/
private theorem c26_degenerate_regsol_gradient_bound (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
      let g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := s.maps.G s.lim.u
      (∫ y, ‖g y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
        Cp * (d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ) ∧
      ‖g‖ ≤ (Cp * (d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)) ^ (1 / p.val) := by
  let result := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_actual_regsol_C20_bound p
  let Cp : ℝ := Classical.choose result
  have hCp : 0 < Cp := (Classical.choose_spec result).1
  refine ⟨Cp, hCp, ?_⟩
  intro n d s
  let U : ℝ → d.H := fun t => if ht : t ∈ Set.Icc 0 d.T then
    s.base.objects.U ⟨t, ht.1, ht.2⟩ else 0
  let UP : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_regsol_c14_witness d s).1
  have hSource : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d s.base.maps
      s.base.objects.w UP Cp := (Classical.choose_spec result).2 (n := n) d s
  have h := c26_degenerate_energy_at d hp Cp s.base.maps s.base.objects.w UP hSource
  have hfields := c26_energy_regsol_fields d s
  have heq : s.base.maps.G s.base.objects.w = s.maps.G s.lim.u :=
    (congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.G s.base.objects.w) hfields.1).trans
      (congrArg (fun u : d.X => s.maps.G u) hfields.2.1)
  have hFinal : C26GradientBound p
      (Cp * (d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)) (s.maps.G s.lim.u) :=
    Eq.mp (congrArg (C26GradientBound p
      (Cp * (d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ))) heq) h
  unfold C26GradientBound at hFinal
  exact hFinal

/-- The fixed given smooth limits have one gradient bound in the degenerate
range; the bound precedes every smooth background. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_degenerate_smooth_gradient_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)) (hp : 2 < p.val) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d, ‖(smooth b).G (smooth b).u‖ ≤ Z := by
  let result := Wiener.Resolutivity.Obstacle.c26_degenerate_regsol_gradient_bound p hp
  let Cp : ℝ := Classical.choose result
  have hCp : 0 < Cp := (Classical.choose_spec result).1
  let Z : ℝ := (Cp * (d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)) ^ (1 / p.val)
  have hT := d.T_pos
  have hMass : 0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ := ENNReal.toReal_nonneg
  have hZ : 0 ≤ Z := Real.rpow_nonneg (by positivity) _
  refine ⟨Z, hZ, ?_⟩
  intro b
  let δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0, by simp [not_le_of_gt hp]⟩
  have h := (Classical.choose_spec result).2 (n := n) (b.data δ) (r b δ)
  have hpin := ((pin b).2.2.2 δ hp).2
  exact (congrArg norm hpin).trans_le h.2

end Wiener.Resolutivity.Obstacle
end
