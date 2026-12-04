/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedEnergy
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedSolutionBarrier
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.SingularObstacleStability.SingularStabilityInputs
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
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

/-- Change only the regularization and smooth background; all source data stay fixed. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
    (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
    (σ : NNReal) (hσ : if p.val ≤ 2 then 0 < σ ∧ σ ≤ 1 else σ = 0) : PParabolic.ShiftedObstacleData n p :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background.data
    ({ neighborhood := N
       isOpen_neighborhood := hN
       field := b
       smooth := hb
       covers := hNc
       memLp := by exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_continuousOn_closure_memLp d b (hb.continuousOn.mono hNc) } :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) ⟨σ, hσ⟩

private theorem c22_regsol_fields {n : ℕ} {p : PParabolic.Exponent}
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

attribute [local irreducible] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue

private theorem c22_regsol_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : ContinuousOn s.ULimit (Set.Icc 0 d.T) :=
  s.selected.c11_body.2.2.2.2.2.1

private theorem c22_regsol_initial {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) : s.ULimit 0 = 0 :=
  s.selected.c11_body.2.2.2.2.2.2.1

private theorem c22_regsol_time_agreement {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, s.ULimit t =
      PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T s.lim.u t :=
  s.selected.c11_body.2.2.2.2.2.2.2.1

private theorem c22_regsol_derivative {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, s.lim.du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        d.T s.lim.u t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) :=
  s.selected.c11_body.2.2.2.2.2.2.2.2.2.1

private theorem c22_regsol_value_eq {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    s.base.maps.P s.base.objects.w = s.maps.P s.lim.u := by
  have h := c22_regsol_fields d s
  exact (congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P s.base.objects.w) h.1).trans
    (congrArg (fun w : d.X => s.maps.P w) h.2.1)

private theorem c22_regsol_obstacle {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ s.maps.P s.lim.u y := by
  have he := congrArg (fun v : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ v y) (c22_regsol_value_eq d s)
  exact Eq.mp he s.c14.obstacle.holds

private theorem c22_regsol_reaction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ s.lim.mu y ∧ s.lim.mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := by
  have he := congrArg (fun mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, 0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)
    (c22_regsol_fields d s).2.2.2
  exact Eq.mp he s.c14.reaction_bounds.holds

private theorem c22_regsol_equation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs d s.maps.G s.lim.u s.lim.du =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationRhs d s.maps.P s.lim.mu := by
  have hm : s.base.maps = s.maps := (c22_regsol_fields d s).1
  have hw : s.base.objects.w = s.lim.u := (c22_regsol_fields d s).2.1
  have hf : s.base.objects.derivative = s.lim.du := (c22_regsol_fields d s).2.2.1
  have hmu : s.c14.reaction = s.lim.mu := (c22_regsol_fields d s).2.2.2
  have hL0 := congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs d m.G s.base.objects.w s.base.objects.derivative) hm
  have hL1 := congrArg (fun w : d.X =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs d s.maps.G w s.base.objects.derivative) hw
  have hL2 := congrArg (fun f : d.XStar =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs d s.maps.G s.lim.u f) hf
  have hR0 := congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationRhs d m.P s.c14.reaction) hm
  have hR1 := congrArg (fun mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationRhs d s.maps.P mu) hmu
  exact (hL0.trans (hL1.trans hL2)).symm.trans
    (s.c14.equation.holds.trans (hR0.trans hR1))

private theorem c22_regsol_contact {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, s.lim.mu y * (s.maps.P s.lim.u y - d.psiExtension y) = 0 := by
  have he := congrArg₂ (fun (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (v : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) =>
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, mu y * (v y - d.psiExtension y) = 0)
    (c22_regsol_fields d s).2.2.2 (c22_regsol_value_eq d s)
  exact Eq.mp he s.c14.contact.holds

/-- The complete characterization of the canonical source objects. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_regsol_c14_witness {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d s.maps s.lim.u s.lim.du s.lim.mu s.ULimit := by
  exact ⟨Wiener.Resolutivity.Obstacle.c22_regsol_continuous d s, Wiener.Resolutivity.Obstacle.c22_regsol_initial d s,
    Wiener.Resolutivity.Obstacle.c22_regsol_time_agreement d s, Wiener.Resolutivity.Obstacle.c22_regsol_derivative d s,
    Wiener.Resolutivity.Obstacle.c22_regsol_obstacle d s, Wiener.Resolutivity.Obstacle.c22_regsol_reaction d s,
    fun v => congrFun (Wiener.Resolutivity.Obstacle.c22_regsol_equation d s) v, Wiener.Resolutivity.Obstacle.c22_regsol_contact d s⟩

/-- The same continuous representative, restricted to the source closed interval. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d s.ULimit (by exact Wiener.Resolutivity.Obstacle.c22_regsol_continuous d s)


/-- The flat second datum equals the background-data construction. -/
private theorem c22SecondData_eq_background_data {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d) (σ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d b.neighborhood b.isOpen_neighborhood b.field b.smooth b.covers
      σ.val σ.property = b.data σ := rfl

/-- The source closed-time path is the time restriction of the same ULimit. -/
private theorem c22RegSolPath_eq_C20_path {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d s =
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d s.ULimit (by exact c22_regsol_continuous d s) := rfl

private theorem c22_terminal_slice {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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

private theorem c22_terminal_sup_nonneg {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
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

private def c22C20Body (p : PParabolic.Exponent) (Cp : ℝ) : Prop :=
  ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) (w : d.X) (f : d.XStar)
    (U : ℝ → d.H) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps w f mu U),
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d maps w (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_pathOfC14 d U h14.1) Cp

attribute [local irreducible] c22C20Body

private def c22C20OnRegSol {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (Cp : ℝ) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion d s.maps s.lim.u (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d s) Cp

attribute [local irreducible] c22C20OnRegSol

private theorem c22_C20_on_regsol {n : ℕ} {p : PParabolic.Exponent}
    (Cp : ℝ) (hAll : c22C20Body p Cp) (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    c22C20OnRegSol d s Cp := by
  unfold c22C20Body at hAll
  unfold c22C20OnRegSol
  exact @hAll n d s.maps s.sections s.lim.u s.lim.du s.ULimit s.lim.mu
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_regsol_c14_witness d s)

/-- Terminal gradient part of the source time energy estimate bound. -/
private def C22TerminalEnergyAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (u : d.X) (Cp : ℝ) : Prop :=
  (∫ y, ‖G u y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
    Cp * ((∫ y, ‖d.aExtension y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (d.delta : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ +
      d.T * ‖d.q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ)

attribute [local irreducible] C22TerminalEnergyAt

private theorem c22_drop_sup (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (Cp A J R E : ℝ) (hA : 0 ≤ A)
    (h : A + J ≤ Cp * (if p.val ≤ 2 then R else E)) : J ≤ Cp * R := by
  have h' : J ≤ Cp * (if p.val ≤ 2 then R else E) :=
    (le_add_of_nonneg_left hA).trans h
  exact h'.trans_eq (congrArg (fun z : ℝ => Cp * z) (if_pos hp))

private theorem c22_terminal_energy_from_C20 {n : ℕ} {p : PParabolic.Exponent}
    (hp : p.val ≤ 2) (Cp : ℝ) (hAll : c22C20Body p Cp)
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) :
    C22TerminalEnergyAt d s.maps.G s.lim.u Cp := by
  have h : c22C20OnRegSol d s Cp := c22_C20_on_regsol Cp hAll d s
  unfold c22C20OnRegSol PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_gradient_assertion at h
  have ht := h (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)
  have hn := c22_terminal_sup_nonneg d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d s)
  have he := c22_drop_sup p hp Cp
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22RegSolPath d s) (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (s.maps.G s.lim.u) d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d d.T +
      (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d d.T +
      d.T * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d d.T)
    (d.T * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d d.T) hn ht
  change PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (s.maps.G s.lim.u) d.T ≤
    Cp * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d d.T +
      (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d d.T +
      d.T * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d d.T) at he
  unfold C22TerminalEnergyAt
  simpa only [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral, c22_terminal_slice, integral_const, smul_eq_mul, mul_one] using he

/-- One constant depending only on the exponent controls every canonical regularized solution. -/
private theorem c22_terminal_energy_family_folded (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
      C22TerminalEnergyAt d s.maps.G s.lim.u Cp := by
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy p
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_regularized_energy_statement at h
  obtain ⟨Cp, hCp, hAll⟩ := h
  have hBody : c22C20Body p Cp := by
    unfold c22C20Body
    exact @hAll
  exact ⟨Cp, hCp, fun d s => c22_terminal_energy_from_C20 hp Cp hBody d s⟩
/-- A single constant depending only on the exponent bounds the integrated `p`-energy of every canonical regularized solution in terms of the source data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_terminal_energy_family (p : PParabolic.Exponent) (hp : p.val ≤ 2) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d),
      (
    (∫ y, ‖(s.maps.G) (s.lim.u) y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)) ≤
      (Cp) * ((∫ y, ‖(d).aExtension y‖ ^ p.val ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)) +
        ((d).delta : ℝ) ^ p.val * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)).real Set.univ +
        (d).T * ‖(d).q‖ ^ 2 * (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure (d)).real Set.univ)
  ) := by
  have h := @Wiener.Resolutivity.Obstacle.c22_terminal_energy_family_folded p hp
  unfold Wiener.Resolutivity.Obstacle.C22TerminalEnergyAt at h
  exact h

end Wiener.Resolutivity.Obstacle
end
