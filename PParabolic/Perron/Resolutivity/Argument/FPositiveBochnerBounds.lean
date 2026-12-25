/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

public section
@[expose] public section
/- Source-time norm estimates for the obstacle family. -/
namespace Wiener.Resolutivity.Argument
noncomputable section
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Set Filter
open scoped ENNReal Topology
local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveBochnerBoundsGraphGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveBochnerBoundsGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveBochnerBoundsGraphComplete {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

private noncomputable def c10gGradientTimeMap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) p.q
        (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let g : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  exact g.compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T)

private theorem c10g_gradient_time_norm {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) :
    ‖c10gGradientTimeMap d u‖ = ‖G‖ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let g : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  have hmap : ∀ᵐ t ∂ν, (c10gGradientTimeMap d u) t = g (u.1 t) := by
    change ∀ᵐ t ∂ν, (g.compLpL p.q ν u) t = g (u.1 t)
    exact g.coeFn_compLpL u
  have hsec : ∀ᵐ t ∂ν,
      ((c10gGradientTimeMap d u) t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
        fun x => G (x,t) := by
    filter_upwards [hmap, hG] with t ht hGt
    rw [ht]
    filter_upwards [hGt] with x hx
    exact hx.symm
  exact PParabolic.FunctionSpaces.Internal.norm_eq_of_lp_sections p G (c10gGradientTimeMap d u) hsec
private theorem c10g_norm_sum_lp {α E F H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup H]
    {μ : Measure α} (p : PParabolic.Exponent) (u : Lp E p.q μ) (g : Lp F p.q μ)
    (h : Lp H p.q μ) (A : ℝ) (hA : 0 ≤ A)
    (hpoint : ∀ᵐ t ∂μ, ‖u t‖ ≤ A * ‖g t‖ + ‖h t‖) :
    ‖u‖ ≤ A * ‖g‖ + ‖h‖ := by
  let gn : Lp ℝ p.q μ := (Lp.memLp g).norm.toLp (fun t => ‖g t‖)
  let hn : Lp ℝ p.q μ := (Lp.memLp h).norm.toLp (fun t => ‖h t‖)
  let w : Lp ℝ p.q μ := A • gn + hn
  have hw : ∀ᵐ t ∂μ, ‖u t‖ ≤ ‖w t‖ := by
    filter_upwards [hpoint, Lp.coeFn_add (A • gn) hn, Lp.coeFn_smul A gn,
      (Lp.memLp g).norm.coeFn_toLp, (Lp.memLp h).norm.coeFn_toLp] with t ht hwadd hwsm hg hh
    have hwval : w t = A * ‖g t‖ + ‖h t‖ := by
      change (A • gn + hn) t = _
      rw [hwadd, Pi.add_apply, hwsm, Pi.smul_apply, hg, hh]
      rfl
    have hnonneg : 0 ≤ A * ‖g t‖ + ‖h t‖ :=
      add_nonneg (mul_nonneg hA (norm_nonneg _)) (norm_nonneg _)
    calc
      ‖u t‖ ≤ A * ‖g t‖ + ‖h t‖ := ht
      _ = ‖w t‖ := by rw [hwval, Real.norm_of_nonneg hnonneg]
  have hgn : ‖gn‖ = ‖g‖ := by
    change ‖(Lp.memLp g).norm.toLp (fun t => ‖g t‖)‖ = ‖g‖
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  have hhn : ‖hn‖ = ‖h‖ := by
    change ‖(Lp.memLp h).norm.toLp (fun t => ‖h t‖)‖ = ‖h‖
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable h), ← Lp.norm_def]
  calc
    ‖u‖ ≤ ‖w‖ := Lp.norm_le_norm_of_ae_le hw
    _ ≤ ‖A • gn‖ + ‖hn‖ := norm_add_le _ _
    _ = A * ‖g‖ + ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg hA, hgn, hhn]


private noncomputable def c10gHilbertTimeMap {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T →L[ℝ]
      Lp (PParabolic.FunctionSpaces.ValueLp d.D) p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T

private theorem c10g_norm_bounded_by_constant {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (u : Lp E p.q μ) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ M) :
    ‖u‖ ≤ M * μ.real Set.univ ^ (1 / p.val) := by
  let c := (Lp.const p.q μ) M
  have hc := Lp.coeFn_const p.q μ M
  have hn : ‖u‖ ≤ ‖c‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu, hc] with x hx hy
    change c x = M at hy
    rw [hy, Real.norm_eq_abs, abs_of_nonneg hM]
    exact hx
  have hcNorm := Lp.norm_const' p.q μ M p.q_ne_zero p.q_lt_top.ne
  simp only [PParabolic.Exponent.q_toReal, Real.norm_eq_abs, abs_of_nonneg hM] at hcNorm
  exact hn.trans hcNorm.le
private theorem time_path_lp_bound {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (p : PParabolic.Exponent) (v : Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, E)) (S : ℝ) (hS : 0 ≤ S)
    (hv : (v : ℝ → E) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      (fun t => if ht : t ∈ Set.Ioo 0 T then
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0))
    (hsup : ∀ t, ‖U t‖ ≤ S) :
    ‖v‖ ≤ S * (PParabolic.FunctionSpaces.timeMeasure T).real Set.univ ^ (1 / p.val) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  apply c10g_norm_bounded_by_constant p v S hS
  filter_upwards [hv] with t ht
  by_cases hmem : t ∈ Set.Ioo 0 T
  · have heq : v t = U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, hmem⟩) :=
      ht.trans (dif_pos hmem)
    exact (congrArg norm heq).le.trans (hsup _)
  · have heq : v t = 0 := ht.trans (dif_neg hmem)
    exact (congrArg norm heq).le.trans (by simpa only [norm_zero] using hS)

private theorem c10g_hilbert_time_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (U : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d) (S : ℝ) (hS : 0 ≤ S)
    (hU : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d u U)
    (hsup : ∀ t, ‖U t‖ ≤ S) :
    ‖c10gHilbertTimeMap d u‖ ≤
      S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) := by
  change ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d u‖ ≤ _
  exact time_path_lp_bound d.T p (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d u) U S hS hU.holds hsup


private theorem c10g_graph_norm_from_components {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (A : ℝ) (hA : 0 ≤ A)
    (hpoint : ∀ v : d.V, ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (G : Lp (PParabolic.HilbertVec n) p.q ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) :
    ‖u‖ ≤ A * ‖G‖ + ‖c10gHilbertTimeMap d u‖ := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let g : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d
  let j : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp d.D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  have hg : ∀ᵐ t ∂ν, (c10gGradientTimeMap d u) t = g (u.1 t) := by
    change ∀ᵐ t ∂ν, (g.compLpL p.q ν u) t = g (u.1 t)
    exact g.coeFn_compLpL u
  have hh : ∀ᵐ t ∂ν, (c10gHilbertTimeMap d u) t = j (u.1 t) := by
    change ∀ᵐ t ∂ν, (j.compLpL p.q ν u) t = j (u.1 t)
    exact j.coeFn_compLpL u
  have ht : ∀ᵐ t ∂ν, ‖u.1 t‖ ≤ A * ‖(c10gGradientTimeMap d u) t‖ +
      ‖(c10gHilbertTimeMap d u) t‖ := by
    filter_upwards [hg, hh] with t hgt hht
    calc
      ‖u.1 t‖ ≤ A * ‖g (u.1 t)‖ + ‖j (u.1 t)‖ := hpoint (u.1 t)
      _ = A * ‖(c10gGradientTimeMap d u) t‖ + ‖(c10gHilbertTimeMap d u) t‖ :=
        congrArg₂ (fun x y : ℝ => A * x + y) (congrArg norm hgt).symm
          (congrArg norm hht).symm
  have hnorm : ‖u‖ ≤ A * ‖c10gGradientTimeMap d u‖ + ‖c10gHilbertTimeMap d u‖ :=
    @c10g_norm_sum_lp ℝ _ _ _ _ _ _ _ ν p u (c10gGradientTimeMap d u)
      (c10gHilbertTimeMap d u) A hA ht
  have hgn : ‖c10gGradientTimeMap d u‖ = ‖G‖ :=
    @c10g_gradient_time_norm n p d u G hG
  exact hnorm.trans_eq (congrArg (fun x : ℝ => A * x + ‖c10gHilbertTimeMap d u‖) hgn)

private def sourceGraphTimeEstimate {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (A : ℝ) : Prop :=
  ∀ (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathType d) (S : ℝ), 0 ≤ S →
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x) →
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d u U → (∀ t, ‖U t‖ ≤ S) →
    ‖u‖ ≤ A * ‖G‖ + S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val)

private theorem c10g_graph_time_of_sup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ A : ℝ, 0 < A ∧ sourceGraphTimeEstimate d A := by
  have hsel := @PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_gradient_bound n p d
  rcases hsel with ⟨A, hA, hpoint⟩
  refine ⟨A, hA, ?_⟩
  intro u G U S hS hG hU hsup
  have hg : ‖u‖ ≤ A * ‖G‖ + ‖c10gHilbertTimeMap d u‖ :=
    @c10g_graph_norm_from_components n p d A hA.le hpoint u G hG
  have hh : ‖c10gHilbertTimeMap d u‖ ≤
      S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) :=
    @c10g_hilbert_time_bound n p d u U S hS hU hsup
  exact hg.trans (add_le_add le_rfl hh)

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positiveBochnerBoundsXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.positive_corrections_bochner_bounded_of_obstacleBounds {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (Cen : ℝ) (hbounds : PParabolic.Perron.Internal.Resolutivity.Argument.obstacleBounds d W Cen) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ,
      ‖(W c.minusH (c.ψ j) (-D.gradient)).value‖ ≤ B := by
  have hEstimate : ∃ A : ℝ, 0 < A ∧ Wiener.Resolutivity.Argument.sourceGraphTimeEstimate d A :=
    @Wiener.Resolutivity.Argument.c10g_graph_time_of_sup n p d
  rcases hEstimate with ⟨A, hA, hXestimate⟩
  let E : ℝ := Cen * (Real.rpow ‖-D.gradient‖ p.val +
    d.T * (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.minusH) ^ 2 * (volume d.Q).toReal)
  have hE0 : 0 ≤ E := by
    let u := W c.minusH (c.ψ 0) (-D.gradient)
    have henergy := (hbounds c.minusH (c.ψ 0) (-D.gradient)).2.2.2.1
      (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)
    have hn : 0 ≤ ‖u.path (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)‖ ^ 2 := sq_nonneg _
    have hg : 0 ≤ Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u) p.val :=
      Real.rpow_nonneg (by exact norm_nonneg _) _
    exact le_trans (add_nonneg hn hg) henergy
  refine ⟨A * (1 + E) + Real.sqrt E *
      (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val), ?_, ?_⟩
  · exact add_nonneg (mul_nonneg hA.le (by linarith))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg
        (by positivity) _))
  · intro j
    let u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d :=
      W c.minusH (c.ψ j) (-D.gradient)
    have hobs := hbounds c.minusH (c.ψ j) (-D.gradient)
    have henergy : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
        ‖u.path t‖ ^ 2 + Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u) p.val ≤ E := by
      intro t
      have h : ‖u.path t‖ ^ 2 + Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u) p.val ≤
          Cen * (Real.rpow ‖-D.gradient‖ p.val +
            d.T * (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.minusH) ^ 2 * (volume d.Q).toReal) :=
        hobs.2.2.2.1 t
      exact h
    have hgradpow : Real.rpow (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u) p.val ≤ E := by
      have h := henergy (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
    have hgradnorm : PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u ≤ 1 + E := by
      by_cases hsmall : PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u ≤ 1
      · linarith
      · have hlarge : 1 < PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u := lt_of_not_ge hsmall
        have hpow : PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u ^ (1 : ℝ) ≤
            PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm u ^ p.val :=
          Real.rpow_le_rpow_of_exponent_le hlarge.le p.one_lt.le
        rw [Real.rpow_one] at hpow
        exact (hpow.trans hgradpow).trans (by linarith)
    have hpathbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
        ‖u.path t‖ ≤ Real.sqrt E := by
      intro t
      have h := henergy t
      have hterm : ‖u.path t‖ ^ 2 ≤ E := by
        exact (le_add_of_nonneg_right
          (Real.rpow_nonneg (by exact norm_nonneg _) _)).trans h
      exact (Real.le_sqrt (norm_nonneg _) hE0).2 hterm
    have hs : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u := hobs.1
    rcases hs with ⟨hSections⟩
    have hG := hSections.gradient_sections.holds u.value
    have hp : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity u := hobs.2.1
    rcases hp with ⟨hpath, _⟩
    have hnorm : ‖u.value‖ ≤ A * ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ +
        Real.sqrt E * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) := by
      exact hXestimate u.value (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u) u.path (Real.sqrt E)
        (Real.sqrt_nonneg _) hG hpath.some hpathbound
    have hGnorm : ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ ≤ 1 + E := by
      simpa [PParabolic.Perron.Internal.Resolutivity.Argument.sourceGradientNorm] using hgradnorm
    change ‖u.value‖ ≤ _
    calc
      ‖(W c.minusH (c.ψ j) (-D.gradient)).value‖ ≤
          A * ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient u‖ +
            Real.sqrt E * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) := hnorm
      _ ≤ A * (1 + E) +
            Real.sqrt E * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / p.val) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hGnorm hA.le) le_rfl

end
end Wiener.Resolutivity.Argument
