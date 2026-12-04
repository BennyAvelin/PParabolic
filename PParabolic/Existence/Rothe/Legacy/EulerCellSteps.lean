/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
public import PParabolic.Existence.Rothe.Legacy.CDataEvolutionNorms
public import PParabolic.Existence.Rothe.EulerCellSteps
public import PParabolic.Existence.Rothe.EulerGraphPoincare
public import PParabolic.Existence.Rothe.EulerCellCoercivity
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Analysis.LpSections
import PParabolic.Analysis.FiniteMeasureNormConvergence
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
import PParabolic.Existence.Rothe.Legacy.EulerCellContinuity
import PParabolic.Analysis.Monotone.Surjectivity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Poincaré control for the graph space of the source Euler cells. -/
@[expose] public section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
noncomputable section
local instance _root_.PParabolic.Existence.Internal.instEulerCellSteps0e344716 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.instEulerCellSteps202b9f8b {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The value component of the actual Euler graph is controlled by its gradient. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_poincare {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : d.V,
      (eLpNorm (fun x => v.val.fst.val.fst x) p.q (volume.restrict d.D)).toReal ≤
        R * (eLpNorm (fun x => v.val.fst.val.snd x) p.q (volume.restrict d.D)).toReal := by
  exact PParabolic.Existence.Internal.Existence.Rothe.euler_graph_poincare
    (↑d : PParabolic.RotheData n p)

/-- The source Euler graph is reflexive and separable. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_reflexive_separable {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ d.V) ∧
    Nonempty (TopologicalSpace.SeparableSpace d.V) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.euler_graph_reflexive_separable
    (↑d : PParabolic.RotheData n p)

/-- The source flux and capped penalty give the pointwise coercivity bound. -/
private theorem cDataEuler_pointwise_lower (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p)
      (epsilon : ℝ), 0 < epsilon → ∀ (y : PParabolic.Space n × ℝ) (z : PParabolic.HilbertVec n) (s a : ℝ),
      c * ‖z‖ ^ p.val - C * (‖d.aExtension y‖ ^ p.val + (d.delta : ℝ) ^ p.val) -
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y * |a| ≤
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * a := by
  obtain ⟨c, C, hc, hC, hflux⟩ := PParabolic.Existence.Internal.shiftedFlux_coercivity p
  refine ⟨c, C, hc, hC, ?_⟩
  intro n d epsilon he y z s a
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp
    have hr := d.delta_range
    simpa [show ¬ p.val ≤ 2 by linarith] using hr
  have hf := (hflux d.dimension_pos d.delta hd (d.aExtension y) z).1
  have hh : 0 ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y := le_max_right _ _
  have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt_bounds (epsilon := epsilon)
    (h := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) (s := s) he hh
  have hb' : PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt epsilon (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) s =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s := by
    simp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta]
  rw [hb'] at hb
  have hp : -PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y * |a| ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * a := by
    have hab := abs_le.mpr ⟨hb.1, by linarith [hb.2, hh]⟩
    have hm := abs_mul (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s) a
    have hprod : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * a| ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y * |a| := by
      rw [hm]
      exact mul_le_mul_of_nonneg_right hab (abs_nonneg a)
    simpa only [neg_mul] using neg_le_of_abs_le hprod
  have heq : PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => d.aExtension y) () z =
      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z := rfl
  rw [heq] at hf
  linarith only [hf, hp]

/-- The pivot contribution to the source Euler pairing is the squared H norm. -/
private theorem cDataEuler_pivot_self {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v =
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 := by
  calc
    _ = inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) :=
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot_pairing d _ v
    _ = _ := real_inner_self_eq_norm_sq _

/-- The background and penalty coefficients have source-cylinder bounds. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_coefficient_bounds {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ A H : ℝ, 0 ≤ A ∧ 0 ≤ H ∧
      (∀ y ∈ closure d.Q, ‖d.aExtension y‖ ≤ A) ∧
      (∀ᵐ y ∂(volume.restrict d.Q), PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y ≤ H) := by
  have ha : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  obtain ⟨A, hA, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) ha.norm
  obtain ⟨H, hH, hh⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction_ae_bound d
  refine ⟨A, H, hA, hH, ?_, ?_⟩
  · intro y hy
    simpa only [Real.norm_eq_abs, abs_norm] using hbound y hy
  · filter_upwards [hh] with y hy
    have hy' : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y ≤ H := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hy)).2
    change max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤ H
    exact max_le hy' hH

/-- Uniform source-cylinder form of the pointwise lower bound. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_uniform_pointwise_lower (p : PParabolic.Exponent) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p),
      ∃ K H : ℝ, 0 ≤ K ∧ 0 ≤ H ∧ ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ᵐ y ∂(volume.restrict d.Q), ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
          c * ‖z‖ ^ p.val - K - H * |a| ≤
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z +
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * a := by
  have hc : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_c p := by
    unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_c
    exact (Classical.choose_spec
      (Classical.choose_spec (PParabolic.Existence.Internal.shiftedFlux_pointwise_bounds p))).1
  refine ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_c p, hc, ?_⟩
  intro n d
  let dE : PParabolic.RotheData n p := ↑d
  obtain ⟨K, H, hK, hH, hpoint⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.euler_uniform_pointwise_lower dE
  refine ⟨K, H, hK, hH, ?_⟩
  intro epsilon he
  have hfull : ∀ᵐ y ∂(volume.restrict d.Q), ∀ z : PParabolic.HilbertVec n,
      PParabolic.RotheData.fullF dE y z =
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z := by
    rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.fullF_toEvolutionData_ae d
  have hcE : dE.c = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEvolution_c p := rfl
  filter_upwards [hpoint epsilon he, hfull] with y hy hfy
  intro z s a
  have hβ : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon dE.coefficient y s := by
    have h := congrFun (congrFun (congrFun (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta_evolution d) epsilon) y) s
    change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s =
      PParabolic.Existence.Internal.Existence.Rothe.eulerBeta dE epsilon y s at h
    exact h
  simpa only [hfy z, hβ, hcE] using hy z s a

private theorem spatial_lower_aux {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (c K H : ℝ)
    (hbound : ∀ᵐ y ∂(volume.restrict d.Q), ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
      c * ‖z‖ ^ p.val - K - H * |a| ≤
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * a)
    (v : d.V) : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val - K * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ -
        H * (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t v := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hprod : ∀ᵐ y ∂(μ.prod ν), ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
      c * ‖z‖ ^ p.val - K - H * |a| ≤
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * a := by
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact hbound
  have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
      c * ‖z‖ ^ p.val - K - H * |a| ≤
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) z) z +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t) s * a :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hprod)
  let G := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v
  let P := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  have hG : Integrable (fun x => ‖G x‖ ^ p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using (Lp.memLp G).integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hP : Integrable (fun x => |P x|) μ := by
    have hm : MemLp (P : PParabolic.Space n → ℝ) p.q μ := Lp.memLp P
    have hi : Integrable (P : PParabolic.Space n → ℝ) μ := hm.integrable p.q_one_lt.le
    simpa only [Real.norm_eq_abs] using hi.norm
  have hleft : Integrable (fun x => c * ‖G x‖ ^ p.val - K - H * |P x|) μ :=
    ((hG.const_mul c).sub (integrable_const K)).sub (hP.const_mul H)
  filter_upwards [hsections, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_aePairing d epsilon he v] with t ht hpair
  have hmono := integral_mono_ae hleft (hpair v).1 (by
    filter_upwards [ht] with x hx
    exact hx (G x) (P x - d.psiExtension (x,t)) (P x))
  have hcalc : (∫ x, (c * ‖G x‖ ^ p.val - K - H * |P x|) ∂μ) =
      c * ‖G‖ ^ p.val - K * μ.real Set.univ - H * (∫ x, |P x| ∂μ) := by
    have hsub1 : (∫ x, c * ‖G x‖ ^ p.val - K - H * |P x| ∂μ) =
        (∫ x, c * ‖G x‖ ^ p.val - K ∂μ) - ∫ x, H * |P x| ∂μ := by
      simpa only [Pi.sub_apply] using
        integral_sub ((hG.const_mul c).sub (integrable_const K)) (hP.const_mul H)
    have hsub2 : (∫ x, c * ‖G x‖ ^ p.val - K ∂μ) =
        (∫ x, c * ‖G x‖ ^ p.val ∂μ) - ∫ _x, K ∂μ := by
      simpa only [Pi.sub_apply] using integral_sub (hG.const_mul c) (integrable_const K)
    rw [hsub1, hsub2, integral_const_mul, integral_const_mul, integral_const,
      smul_eq_mul, ← PParabolic.Analysis.Internal.lp_norm_rpow_integral p G]
    ring
  rw [hcalc, ← (hpair v).2] at hmono
  exact hmono

/-- Spatial integration of the source pointwise bound at almost every time. -/
private theorem cDataEuler_spatial_lower {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ c K H : ℝ, 0 < c ∧ 0 ≤ K ∧ 0 ≤ H ∧
        ∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val - K * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ -
            H * (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t v := by
  obtain ⟨c, hc, hpoint⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_uniform_pointwise_lower p
  have hchosen : ∃ K H : ℝ, 0 ≤ K ∧ 0 ≤ H ∧ ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ᵐ y ∂(volume.restrict d.Q), ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
        c * ‖z‖ ^ p.val - K - H * |a| ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * a :=
    @hpoint n d
  obtain ⟨K, H, hK, hH, hbound⟩ := hchosen
  refine ⟨c, K, H, hc, hK, hH, ?_⟩
  intro v
  exact spatial_lower_aux d epsilon he c K H (hbound epsilon he) v

/-- Each literal Euler cell has time measure equal to the time step. -/
private theorem cDataEulerCell_measure {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) =
      ENNReal.ofReal (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) := by
  let τ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN
  have htau : 0 < τ := div_pos d.T_pos (by exact_mod_cast hN)
  have hNmul : (N : ℝ) * τ = d.T := by
    dsimp [τ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
    field_simp
  have hkN : ((k.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt
  have hk0 : 0 ≤ (k.val : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) htau.le
  have hkT : ((k.val + 1 : ℕ) : ℝ) * τ ≤ d.T := by
    rw [← hNmul]
    exact mul_le_mul_of_nonneg_right hkN htau.le
  have hdiff : ((k.val + 1 : ℕ) : ℝ) * τ - (k.val : ℝ) * τ = τ := by
    push_cast
    ring
  change (volume.restrict (Set.Ioo 0 d.T))
    (Set.Ioc ((k.val : ℝ) * τ) (((k.val + 1 : ℕ) : ℝ) * τ)) = ENNReal.ofReal τ
  rw [Measure.restrict_apply measurableSet_Ioc]
  apply le_antisymm
  · calc
      _ ≤ volume (Set.Ioc ((k.val : ℝ) * τ) (((k.val + 1 : ℕ) : ℝ) * τ)) :=
        measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal τ := by rw [Real.volume_Ioc, hdiff]
  · calc
      ENNReal.ofReal τ = volume (Set.Ioo ((k.val : ℝ) * τ) (((k.val + 1 : ℕ) : ℝ) * τ)) := by
        rw [Real.volume_Ioo, hdiff]
      _ ≤ _ := measure_mono (by
        intro t ht
        exact ⟨⟨ht.1, ht.2.le⟩, ⟨lt_of_le_of_lt hk0 ht.1, lt_of_lt_of_le ht.2 hkT⟩⟩)

private theorem average_dual_lower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → StrongDual ℝ V)
    (hf : Integrable f μ) (v : V) (τ L : ℝ) (htau : 0 < τ)
    (hmass : μ.real Set.univ = τ) (hL : ∀ᵐ t ∂μ, L ≤ f t v) :
    L ≤ (τ⁻¹ • ∫ t, f t ∂μ) v := by
  have hEval : Integrable (fun t => f t v) μ :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hf
  have hmono : (∫ _t, L ∂μ) ≤ ∫ t, f t v ∂μ :=
    integral_mono_ae (integrable_const L) hEval hL
  have hbase : τ * L ≤ ∫ t, f t v ∂μ := by
    simpa only [integral_const, smul_eq_mul, hmass] using hmono
  rw [smul_apply, smul_eq_mul, ContinuousLinearMap.integral_apply hf]
  have h := mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr htau.le)
  simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt htau), one_mul] using h

/-- A lower bound valid almost everywhere in a time cell passes to its source average. -/
private theorem average_lower_aux {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (k : Fin N)
    (v : d.V) (L : ℝ)
    (hL : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, L ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t v) :
    L ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstance
  have hB : Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) μ :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_integrable d epsilon he v).mono_measure Measure.restrict_le_self
  have hτ : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos (by exact_mod_cast hN)
  have hmass : μ.real Set.univ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
    simp only [Measure.real, μ, Measure.restrict_apply_univ, cDataEulerCell_measure d N hN k,
      ENNReal.toReal_ofReal hτ.le]
  have hout := @average_dual_lower d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    μ inferInstance (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) hB v (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) L hτ hmass
    (ae_restrict_of_ae (s := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) hL)
  exact hout

/-- The actual source cell average obeys the integrated coercivity estimate. -/
private theorem cDataEuler_cell_lower {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ c K H : ℝ, 0 < c ∧ 0 ≤ K ∧ 0 ≤ H ∧
      ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V),
        c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val - K * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ -
          H * (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v := by
  obtain ⟨c, K, H, hc, hK, hH, hspatial⟩ := cDataEuler_spatial_lower d epsilon he
  refine ⟨c, K, H, hc, hK, hH, ?_⟩
  intro N hN k v
  exact average_lower_aux d epsilon he N hN k v _ (hspatial v)

/-- The source spatial value has its finite-measure L1 bound in terms of H. -/
private theorem cDataEuler_value_l1_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (v : d.V) :
    (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
      ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 : ℝ) *
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let u := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  have hv : (u : PParabolic.Space n → ℝ) =ᵐ[μ]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v : PParabolic.Space n → ℝ) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  have hsq : (∫ x, ‖u x‖ ^ (2 : ℕ) ∂μ) = ‖u‖ ^ (2 : ℕ) := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Real.norm_eq_abs, RCLike.inner_apply, conj_trivial]
    rw [sq_abs, pow_two]
  have hroot : (‖u‖ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = ‖u‖ := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg u)]
    norm_num
  have hum : MemLp (u : PParabolic.Space n → ℝ) 2 μ := Lp.memLp u
  have hh := PParabolic.Analysis.Internal.integral_norm_le_measure_rpow_mul_integral_sq_rpow hum
  rw [hsq, hroot] at hh
  have heq : (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂μ) =
      ∫ x, ‖u x‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx, Real.norm_eq_abs]
  rw [heq]
  exact hh

/-- The cell operator has the source coercive lower estimate. -/
private theorem cDataEuler_cell_coercive_lower {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 +
        c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val -
          C * (1 + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ≤
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v := by
  have hselected : ∃ c K H : ℝ, 0 < c ∧ 0 ≤ K ∧ 0 ≤ H ∧
      ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V),
        c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val - K * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ -
          H * (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v :=
    @cDataEuler_cell_lower n p d epsilon he
  obtain ⟨c, K, H, hc, hK, hH, hcell⟩ := hselected
  let M := (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ
  let C := K * M + H * M ^ (1 / 2 : ℝ)
  have hM : 0 ≤ M := measureReal_nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨c, C, hc, hC, ?_⟩
  intro N hN k v
  have hv := cDataEuler_value_l1_bound d v
  have hcell' := hcell N hN k v
  have hprod := mul_le_mul_of_nonneg_left hv hH
  have hnorm : 0 ≤ ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := norm_nonneg _
  have h1 : 0 ≤ (K * M) * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := by positivity
  have h2 : 0 ≤ H * M ^ (1 / 2 : ℝ) := by positivity
  have hp := cDataEuler_pivot_self d v
  dsimp [C] at *
  rw [hp]
  nlinarith only [hcell', hprod, h1, h2, hnorm]

/-- Poincaré controls the full graph norm by its gradient and H components. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_gradient_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ A : ℝ, 0 < A ∧ ∀ v : d.V,
      ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := by
  have h := PParabolic.Existence.Internal.Existence.Rothe.euler_graph_gradient_bound
    (↑d : PParabolic.RotheData n p)
  rw [← PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_eq_eulerGradientMap d] at h
  exact h

private theorem graph_power_coercivity (p a c C A M : ℝ)
    (hp : 1 < p) (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 < A) :
    ∃ R : ℝ, 0 < R ∧ ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x ≤ A*y+z → R ≤ x → M*x ≤ a*z^2+c*y^p-C*(1+z) := by
  let m := max M 0
  have hm : 0 ≤ m := le_max_right _ _
  have hMm : M ≤ m := le_max_left _ _
  let B := (C+m)^2/a
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have haB : a*B = (C+m)^2 := by dsimp [B]; field_simp
  have hquad (z : ℝ) (hz : 0 ≤ z) : -B ≤ a*z^2-(C+m)*z := by
    by_contra hh
    have hs := sq_nonneg (a*z-(C+m))
    have hpos : 0 ≤ a*(C+m)*z := by positivity
    have hneg : a*(a*z^2-(C+m)*z+B) < 0 :=
      mul_neg_of_pos_of_neg ha (by linarith)
    nlinarith only [hs, haB, hpos, hneg]
  let D := (m*A+B+C+1)/c
  have hpow : ∀ᶠ y : ℝ in Filter.atTop, D ≤ y ^ (p-1) :=
    Filter.tendsto_atTop.1 (tendsto_rpow_atTop (sub_pos.mpr hp)) D
  obtain ⟨Q0, hQ0⟩ := Filter.eventually_atTop.1 hpow
  let Q := max Q0 1
  have hQ : 1 ≤ Q := le_max_right _ _
  have hQ0' : Q0 ≤ Q := le_max_left _ _
  let S := (m*A*Q+2*C+m+1)/a + 1
  have hS : 1 ≤ S := by
    have hh : 0 ≤ (m*A*Q+2*C+m+1)/a := div_nonneg (by positivity) ha.le
    dsimp [S]
    linarith
  have hSbound : m*A*Q+2*C+m+1 ≤ a*S := by
    dsimp [S]
    have hx : a * ((m*A*Q+2*C+m+1)/a) = m*A*Q+2*C+m+1 := by field_simp
    nlinarith only [hx, ha]
  refine ⟨A*Q+S, by positivity, ?_⟩
  intro x y z hx hy hz hgraph hlarge
  have hMx : M*x ≤ m*x := mul_le_mul_of_nonneg_right hMm hx
  have hmx : m*x ≤ m*(A*y+z) := mul_le_mul_of_nonneg_left hgraph hm
  have hcy : 0 ≤ c*y^p := mul_nonneg hc.le (Real.rpow_nonneg hy p)
  by_cases hyQ : Q ≤ y
  · have hy1 : 1 ≤ y := hQ.trans hyQ
    have hQ0y : Q0 ≤ y := hQ0'.trans hyQ
    have hpy := hQ0 y hQ0y
    have hpowmul : m*A+B+C+1 ≤ c*y^(p-1) := by
      have h := mul_le_mul_of_nonneg_left hpy hc.le
      dsimp [D] at h
      have he : c*((m*A+B+C+1)/c) = m*A+B+C+1 := by field_simp
      linarith only [h, he]
    have hpyeq : y^p = y^(p-1)*y := by
      rw [← Real.rpow_add_one (by linarith : y ≠ 0)]
      congr 1
      ring
    have hpyprod := mul_le_mul_of_nonneg_right hpowmul hy
    rw [mul_assoc, ← hpyeq] at hpyprod
    have hquadratic := hquad z hz
    have hbig : 0 ≤ (B+C+1)*(y-1) := mul_nonneg (by positivity) (by linarith)
    nlinarith only [hMx, hmx, hpyprod, hquadratic, hbig]
  · have hyQ' : y ≤ Q := le_of_not_ge hyQ
    have hzS : S ≤ z := by nlinarith only [hlarge, hgraph, hyQ', hA]
    have hz1 : 1 ≤ z := hS.trans hzS
    have haSz : m*A*Q+2*C+m+1 ≤ a*z := by
      exact hSbound.trans (mul_le_mul_of_nonneg_left hzS ha.le)
    have hzprod := mul_le_mul_of_nonneg_right haSz hz
    have hmy : m*A*y ≤ m*A*Q := mul_le_mul_of_nonneg_left hyQ' (mul_nonneg hm hA.le)
    have hbig : 0 ≤ (m*A*Q)*(z-1) := mul_nonneg (by positivity) (by linarith)
    have hbigC : 0 ≤ C*(z-1) := mul_nonneg hC (by linarith)
    nlinarith only [hMx, hmx, hzprod, hmy, hcy, hbig, hbigC, hz1]

/-- The source Euler cell operator is coercive in the full graph norm. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_cell_coercive {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : d.V, R ≤ ‖v‖ →
      M ≤ ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v) / ‖v‖ := by
  have hselected : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 +
        c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val -
          C * (1 + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ≤
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v :=
    Wiener.Resolutivity.Obstacle.cDataEuler_cell_coercive_lower d epsilon he
  obtain ⟨c, C, hc, hC, hlower⟩ := hselected
  have hg : ∃ A : ℝ, 0 < A ∧ ∀ v : d.V,
      ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_gradient_bound d
  obtain ⟨A, hA, hgraph⟩ := hg
  have hτ : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos (by exact_mod_cast hN)
  intro M
  have hr : ∃ R : ℝ, 0 < R ∧ ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x ≤ A*y+z → R ≤ x → M*x ≤
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹*z^2+c*y^p.val-C*(1+z) :=
    Wiener.Resolutivity.Obstacle.graph_power_coercivity p.val (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹
      c C A M p.one_lt (inv_pos.mpr hτ) hc hC hA
  obtain ⟨R, hR, hpower⟩ := hr
  refine ⟨R, hR, ?_⟩
  intro v hv
  have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hR hv
  apply (le_div_iff₀ hvpos).mpr
  have hh := hpower ‖v‖ ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hgraph v) hv
  exact hh.trans (hlower N hN k v)

private theorem stationary_with_pivot {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (L : V →L[ℝ] StrongDual ℝ V) (B : V → StrongDual ℝ V)
    (hL : ∀ v, 0 ≤ L v v)
    (hmono : ∀ v w, 0 ≤ (B v - B w) (v-w))
    (hcont : Continuous B)
    (hbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ v, ‖v‖ ≤ R → ‖B v‖ ≤ C)
    (hcoercive : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : V, R ≤ ‖v‖ →
      M ≤ ((L v + B v) v) / ‖v‖) :
    ∀ f : StrongDual ℝ V, ∃ v : V, L v + B v = f := by
  apply PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_stationary_monotone_solution href (fun v => L v + B v)
  · intro v w
    have h1 := hL (v-w)
    have h2 := hmono v w
    have hLdiff : L v - L w = L (v-w) := (L.map_sub v w).symm
    have heq : (L v + B v - (L w + B w)) (v-w) =
        L (v-w) (v-w) + (B v - B w) (v-w) := by
      rw [show L v + B v - (L w + B w) = (L v - L w) + (B v - B w) by abel,
        hLdiff, add_apply]
    rw [heq]
    linarith only [h1, h2]
  · exact L.continuous.add hcont
  · intro R hR
    obtain ⟨C, hC⟩ := hbounded R hR
    refine ⟨‖L‖ * R + C, ?_⟩
    intro v hv
    calc
      ‖L v + B v‖ ≤ ‖L v‖ + ‖B v‖ := norm_add_le _ _
      _ ≤ ‖L‖ * R + C := add_le_add
        ((L.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg L))) (hC v hv)
  · exact hcoercive

private theorem cDataEuler_exists_cell_aux {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (k : Fin N)
    (f : StrongDual ℝ d.V) : ∃ u : d.V,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he u) k = f := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let : TopologicalSpace.SeparableSpace d.V := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_reflexive_separable d).2.some
  have href := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_reflexive_separable d).1
  let τ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN
  have hτ : 0 < τ := div_pos d.T_pos (by exact_mod_cast hN)
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let L : d.V →L[ℝ] StrongDual ℝ d.V := (τ⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d).comp j
  let B : d.V → StrongDual ℝ d.V := fun v =>
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k
  have hL : ∀ v : d.V, 0 ≤ L v v := by
    intro v
    change 0 ≤ τ⁻¹ * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (j v) v
    rw [cDataEuler_pivot_self]
    positivity
  have hm : ∀ v w : d.V, 0 ≤ (B v - B w) (v-w) := by
    intro v w
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_monotone d epsilon he N hN k v w
  have hb : Continuous B := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_continuous d epsilon he N hN k
  have hbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ v : d.V, ‖v‖ ≤ R → ‖B v‖ ≤ C := by
    intro R hR
    obtain ⟨C, _, hC⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_bounded d epsilon he N hN k R hR
    exact ⟨C, hC⟩
  have hco : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : d.V, R ≤ ‖v‖ →
      M ≤ ((L v + B v) v) / ‖v‖ := by
    intro M
    have hselected : ∃ R : ℝ, 0 < R ∧ ∀ v : d.V, R ≤ ‖v‖ →
      M ≤ ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v) / ‖v‖ :=
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_cell_coercive d epsilon he N hN k M
    obtain ⟨R, hR, hRbound⟩ := hselected
    refine ⟨R, hR, ?_⟩
    intro v hv
    have hh := hRbound v hv
    change M ≤ (τ⁻¹ * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (j v) v + B v v) / ‖v‖ at hh
    change M ≤ (τ⁻¹ * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (j v) v + B v v) / ‖v‖
    exact hh
  have hsolution : ∃ u : d.V, L u + B u = f :=
    @stationary_with_pivot d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_graph_reflexive_separable d).2.some
      href L B hL hm hb hbounded hco f
  exact hsolution

private theorem exists_shifted_solution {V H W : Type*} [AddCommGroup H] [AddCommGroup W]
    (j : V → H) (T : H →+ W) (B : V → W) (q : W) (g : H)
    (h : ∃ u, T (j u) + B u = q + T g) :
    ∃ u, T (j u - g) + B u = q := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  rw [map_sub, sub_add_eq_add_sub]
  exact sub_eq_of_eq_add hu

private theorem cDataEuler_exists_cell_forcing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (k : Fin N)
    (g : PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) (q : StrongDual ℝ d.V) : ∃ u : d.V,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u - g) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he u) k = q := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let τ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let B : d.V → StrongDual ℝ d.V := fun v => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k
  have hsolution : ∃ u : d.V, τ⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (j u) + B u =
      q + τ⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d g :=
    cDataEuler_exists_cell_aux d epsilon he N hN k (q + τ⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d g)
  have hshift : ∃ u : d.V, (τ⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d) (j u - g) + B u = q :=
    exists_shifted_solution j (τ⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d).toAddMonoidHom B q g hsolution
  exact hshift

/-- The stationary theorem constructs the actual Euler cell for an arbitrary H datum. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_exists_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (k : Fin N)
    (g : PParabolic.FunctionSpaces.ValueLp (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)) : ∃ u : d.V,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) u - g) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he u) k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k := by
  exact Wiener.Resolutivity.Obstacle.cDataEuler_exists_cell_forcing d epsilon he N hN k g
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)

private theorem finite_step_recursion {V : Type*} [Zero V] (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → V → V → Prop) (hstep : ∀ k : Fin N, ∀ v : V, ∃ w : V, P k v w) :
    ∃ u : Fin (N+1) → V, u 0 = 0 ∧ ∀ k : Fin N, P k (u k.castSucc) (u k.succ) := by
  classical
  let chooseStep : Fin N → V → V := fun k v => Classical.choose (hstep k v)
  have chooseSpec : ∀ k v, P k v (chooseStep k v) := fun k v => Classical.choose_spec (hstep k v)
  let f : ℕ → V := Nat.rec 0 (fun m v => chooseStep ⟨min m (N-1), by omega⟩ v)
  refine ⟨fun j => f j.val, rfl, ?_⟩
  intro k
  have he : (⟨min k.val (N-1), by omega⟩ : Fin N) = k := by
    apply Fin.ext
    exact Nat.min_eq_left (by omega)
  change P k (f k.val) (f (k.val+1))
  change P k (f k.val) (chooseStep ⟨min k.val (N-1), by omega⟩ (f k.val))
  rw [he]
  exact chooseSpec k (f k.val)

private theorem cDataEuler_exists_graph_step {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V) :
    ∃ w : d.V, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w-v)) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w) k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let q : StrongDual ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k
  have hcell : ∃ w : d.V,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (j w - j v) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w) k = q :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_exists_cell d epsilon he N hN k (j v)
  obtain ⟨w, hw⟩ := hcell
  refine ⟨w, ?_⟩
  change (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (j (w-v)) +
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w) k = q
  have hmap : j (w-v) = j w - j v := j.map_sub w v
  have heq : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (j (w-v)) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w) k =
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (j w - j v) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w) k :=
      congrArg (fun y => (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d y +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w) k) hmap
  exact heq.trans hw

/-- Starting from zero, all knots of the actual source Euler scheme exist. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_exists_scheme {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) :
    ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧ ∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k := by
  let : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  let j := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let q : Fin N → StrongDual ℝ d.V := fun k => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k
  let P : Fin N → d.V → d.V → Prop := fun k v w =>
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (j (w-v)) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he w) k = q k
  have hstep : ∀ k : Fin N, ∀ v : d.V, ∃ w : d.V, P k v w := by
    intro k v
    exact Wiener.Resolutivity.Obstacle.cDataEuler_exists_graph_step d epsilon he N hN k v
  have hex : ∃ u : Fin (N+1) → d.V, u 0 = 0 ∧
      ∀ k : Fin N, P k (u k.castSucc) (u k.succ) :=
    Wiener.Resolutivity.Obstacle.finite_step_recursion N hN P hstep
  obtain ⟨u, hu0, hu⟩ := hex
  refine ⟨u, hu0, ?_⟩
  intro k
  exact hu k

/-- The source cell lower bound with the structural coefficient chosen before the data. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_cell_coercive_lower_uniform (p : PParabolic.Exponent) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
          ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 +
        c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val -
          C * (1 + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ≤
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ *
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v := by
  have hglobal : ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (d : PParabolic.ShiftedObstacleData n p),
      ∃ K H : ℝ, 0 ≤ K ∧ 0 ≤ H ∧ ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ᵐ y ∂(volume.restrict d.Q), ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
          c * ‖z‖ ^ p.val - K - H * |a| ≤
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * a :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_uniform_pointwise_lower p
  obtain ⟨c, hc, hpoint⟩ := hglobal
  refine ⟨c, hc, ?_⟩
  intro n d
  have hselected : ∃ K H : ℝ, 0 ≤ K ∧ 0 ≤ H ∧ ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ᵐ y ∂(volume.restrict d.Q), ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
        c * ‖z‖ ^ p.val - K - H * |a| ≤
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) z + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s * a :=
    @hpoint n d
  obtain ⟨K, H, hK, hH, hbound⟩ := hselected
  let M := (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ
  let C := K * M + H * M ^ (1 / 2 : ℝ)
  have hM : 0 ≤ M := measureReal_nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro epsilon he N hN k v
  have hspace : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val - K * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ -
        H * (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t v :=
    Wiener.Resolutivity.Obstacle.spatial_lower_aux d epsilon he c K H (hbound epsilon he) v
  have hcell : c * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ^ p.val - K * M -
        H * (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v :=
    Wiener.Resolutivity.Obstacle.average_lower_aux d epsilon he N hN k v _ hspace
  have hv := Wiener.Resolutivity.Obstacle.cDataEuler_value_l1_bound d v
  have hprod := mul_le_mul_of_nonneg_left hv hH
  have hnorm : 0 ≤ ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := norm_nonneg _
  have h1 : 0 ≤ (K * M) * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := by positivity
  have h2 : 0 ≤ H * M ^ (1 / 2 : ℝ) := by positivity
  have hp := Wiener.Resolutivity.Obstacle.cDataEuler_pivot_self d v
  dsimp [C] at *
  rw [hp]
  nlinarith only [hcell, hprod, h1, h2, hnorm]

/-- The displayed lower bound is the pairing of the literal source cell operator. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEuler_cell_operator_pairing {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V) :
    ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k) v =
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v) k v := by
  simp only [add_apply, smul_apply, smul_eq_mul]

end
end Wiener.Resolutivity.Obstacle
end
