/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellSteps
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PParabolic.Analysis.FiniteMeasureNormConvergence
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Coercive lower bounds for averaged abstract Euler cell operators. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellCoercivityGraphNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellCoercivityGraphNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellCoercivityDualNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ d.V ℝ
    (inferInstance : NormedAddCommGroup d.V) inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance (RingHom.id ℝ) inferInstance

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellCoercivityDualNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- The pivot pairing with the graph inclusion is the squared `H` norm. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_pivot_self {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p)
    (v : d.V) :
    PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v =
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 := by
  calc
    _ = inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) :=
      PParabolic.Existence.Internal.Existence.Rothe.eulerPivot_pairing d _ v
    _ = _ := real_inner_self_eq_norm_sq _

/-- The nonnegative penalty coefficient has a uniform essential bound on the
evolution cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_coefficient_bounds {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, d.coefficient y ≤ H := by
  let H := lpNorm d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d)
  have hmem : MemLp d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d) :=
    PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d
  have hbound : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ‖d.coefficient y‖ ≤ H :=
    ae_le_lpNorm_exponent_top hmem
  refine ⟨H, lpNorm_nonneg, ?_⟩
  filter_upwards [hbound] with y hy
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hy)

/-- Uniform pointwise coercivity after the coefficient is bounded. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_uniform_pointwise_lower {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ K H : ℝ, 0 ≤ K ∧ 0 ≤ H ∧ ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᵐ y ∂volume.restrict d.Q, ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
        d.c * ‖z‖ ^ p.val - K - H * |a| ≤
          inner ℝ (PParabolic.RotheData.fullF d y z) z +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y s * a := by
  obtain ⟨H, hH, hcoeff⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_coefficient_bounds d
  refine ⟨d.C * d.B, H, mul_nonneg d.C_pos.le d.B_nonneg, hH, ?_⟩
  intro epsilon he
  have hcoercive : ∀ᵐ y ∂volume.restrict d.Q, ∀ z,
      d.c * ‖z‖ ^ p.val - d.C * d.B ≤
        inner ℝ (PParabolic.RotheData.fullF d y z) z := by
    rw [PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Existence.Rothe.fullF_coercive_ae d
  have hcoeff' : ∀ᵐ y ∂volume.restrict d.Q, d.coefficient y ≤ H := by
    rw [PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact hcoeff
  filter_upwards [hcoercive, hcoeff'] with y hy hc
  intro z s a
  have hnonneg : 0 ≤ d.coefficient y := d.coefficient_nonneg y
  have hpen := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyAt_bounds (epsilon := epsilon)
    (h := d.coefficient y) (s := s) he hnonneg
  have habs : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y s| ≤ d.coefficient y := by
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta]
    exact abs_le.mpr ⟨by linarith [hpen.1], by linarith [hpen.2, hnonneg]⟩
  have hprod : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y s * a| ≤
      d.coefficient y * |a| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg a)
  have hpen' : -d.coefficient y * |a| ≤
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y s * a := by
    simpa only [neg_mul] using neg_le_of_abs_le hprod
  have hcoef : d.coefficient y * |a| ≤ H * |a| :=
    mul_le_mul_of_nonneg_right hc (abs_nonneg a)
  have hflux := hy z
  linarith

/-- Integrating the pointwise lower bound in space gives a lower bound for the
fixed-time source Euler operator for almost every time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.spatial_lower_aux {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (K H : ℝ)
    (hbound : ∀ᵐ y ∂volume.restrict d.Q,
      ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
        d.c * ‖z‖ ^ p.val - K - H * |a| ≤
          inner ℝ (PParabolic.RotheData.fullF d y z) z +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y s * a)
    (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val -
          K * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ -
          H * (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
        PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t v := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hprod : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d,
      ∀ (z : PParabolic.HilbertVec n) (s a : ℝ),
        d.c * ‖z‖ ^ p.val - K - H * |a| ≤
          inner ℝ (PParabolic.RotheData.fullF d y z) z +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon d.coefficient y s * a := by
    rw [← PParabolic.Existence.Rothe.cylinder_measure_eq d]
    exact hbound
  have hsections := PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialSections_ae d hprod
  let G := PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v
  let P := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  have hG : Integrable (fun x => ‖G x‖ ^ p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using (Lp.memLp G).integrable_norm_rpow
      (PParabolic.Exponent.q_ne_zero p) p.q_lt_top.ne
  have hP : Integrable (fun x => |P x|) μ := by
    have hm : MemLp (P : PParabolic.Space n → ℝ) p.q μ := Lp.memLp P
    have hi : Integrable (P : PParabolic.Space n → ℝ) μ := hm.integrable p.q_one_lt.le
    simpa only [Real.norm_eq_abs] using hi.norm
  have hleft : Integrable (fun x =>
      d.c * ‖G x‖ ^ p.val - K - H * |P x|) μ :=
    ((hG.const_mul d.c).sub (integrable_const K)).sub (hP.const_mul H)
  filter_upwards [hsections, PParabolic.Existence.Internal.Existence.Rothe.eulerB_aePairing d epsilon he v] with t ht hpair
  have hmono := integral_mono_ae hleft (hpair v).1 (by
    filter_upwards [ht] with x hx
    exact hx (G x) (P x - d.psiExtension (x,t)) (P x))
  have hcalc :
      (∫ x, (d.c * ‖G x‖ ^ p.val - K - H * |P x|) ∂μ) =
        d.c * ‖G‖ ^ p.val - K * μ.real Set.univ - H * (∫ x, |P x| ∂μ) := by
    have hsub1 :
        (∫ x, d.c * ‖G x‖ ^ p.val - K - H * |P x| ∂μ) =
          (∫ x, d.c * ‖G x‖ ^ p.val - K ∂μ) -
            ∫ x, H * |P x| ∂μ := by
      simpa only [Pi.sub_apply] using
        integral_sub ((hG.const_mul d.c).sub (integrable_const K))
          (hP.const_mul H)
    have hsub2 :
        (∫ x, d.c * ‖G x‖ ^ p.val - K ∂μ) =
          (∫ x, d.c * ‖G x‖ ^ p.val ∂μ) - ∫ _x, K ∂μ := by
      simpa only [Pi.sub_apply] using integral_sub
        (hG.const_mul d.c) (integrable_const K)
    rw [hsub1, hsub2, integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul, ← PParabolic.Analysis.Internal.lp_norm_rpow_integral p G]
    ring
  rw [hcalc, ← (hpair v).2] at hmono
  exact hmono

/-- Spatial coercivity with constants from the evolution record and the
essential coefficient bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_spatial_lower {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ K H : ℝ, 0 ≤ K ∧ 0 ≤ H ∧
      ∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val -
            K * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ -
            H * (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t v := by
  obtain ⟨K, H, hK, hH, hpoint⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_uniform_pointwise_lower d
  refine ⟨K, H, hK, hH, ?_⟩
  intro v
  exact PParabolic.Existence.Internal.Existence.Rothe.spatial_lower_aux d epsilon he K H (hpoint epsilon he) v

/-- A literal Euler time cell has measure equal to its time step. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCell_measure {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) =
      ENNReal.ofReal (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) := by
  let τ := PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN
  have htau : 0 < τ := div_pos d.T_pos (by exact_mod_cast hN)
  have hNmul : (N : ℝ) * τ = d.T := by
    dsimp [τ, PParabolic.Existence.Internal.Existence.Rothe.eulerTau]
    have hN0 : (N : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
    field_simp
  have hkN : ((k.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast k.isLt
  have hk0 : 0 ≤ (k.val : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) htau.le
  have hkT : ((k.val + 1 : ℕ) : ℝ) * τ ≤ d.T := by
    rw [← hNmul]
    exact mul_le_mul_of_nonneg_right hkN htau.le
  have hdiff : ((k.val + 1 : ℕ) : ℝ) * τ - (k.val : ℝ) * τ = τ := by
    push_cast
    ring
  change (volume.restrict (Set.Ioo 0 d.T))
    (Set.Ioc ((k.val : ℝ) * τ) (((k.val + 1 : ℕ) : ℝ) * τ)) =
      ENNReal.ofReal τ
  rw [Measure.restrict_apply measurableSet_Ioc]
  apply le_antisymm
  · calc
      _ ≤ volume (Set.Ioc ((k.val : ℝ) * τ)
          (((k.val + 1 : ℕ) : ℝ) * τ)) := measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal τ := by rw [Real.volume_Ioc, hdiff]
  · calc
      ENNReal.ofReal τ = volume (Set.Ioo ((k.val : ℝ) * τ)
          (((k.val + 1 : ℕ) : ℝ) * τ)) := by rw [Real.volume_Ioo, hdiff]
      _ ≤ _ := measure_mono (by
        intro t ht
        exact ⟨⟨ht.1, ht.2.le⟩,
          ⟨lt_of_le_of_lt hk0 ht.1, lt_of_lt_of_le ht.2 hkT⟩⟩)

/-- A scalar lower bound on a finite-measure time interval passes to the
normalized Bochner average of dual-valued functions. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.average_dual_lower {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → StrongDual ℝ V) (hf : Integrable f μ) (v : V)
    (τ L : ℝ) (htau : 0 < τ) (hmass : μ.real Set.univ = τ)
    (hL : ∀ᵐ t ∂μ, L ≤ f t v) :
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

/-- Almost-everywhere coercivity on a time cell passes to the actual Euler
cell average. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.average_lower_aux {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V) (L : ℝ)
    (hL : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      L ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v t v) :
    L ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k v := by
  let μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  letI : IsFiniteMeasure μ := inferInstance
  have hB : Integrable (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) μ :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerB_integrable d epsilon he v).mono_measure Measure.restrict_le_self
  have hτ : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    div_pos d.T_pos (by exact_mod_cast hN)
  have hmass : μ.real Set.univ = PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN := by
    simp only [Measure.real, μ, Measure.restrict_apply_univ,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCell_measure d N hN k, ENNReal.toReal_ofReal hτ.le]
  exact @PParabolic.Existence.Internal.Existence.Rothe.average_dual_lower d.V
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    μ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) hB v
    (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN) L hτ hmass
    (ae_restrict_of_ae (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) hL)

/-- The averaged Euler operator satisfies the integrated coercivity bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_cell_lower {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ K H : ℝ, 0 ≤ K ∧ 0 ≤ H ∧
      ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V),
        d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val -
            K * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ -
            H * (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x|
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
          PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k v := by
  obtain ⟨K, H, hK, hH, hspatial⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_spatial_lower d epsilon he
  refine ⟨K, H, hK, hH, ?_⟩
  intro N hN k v
  exact PParabolic.Existence.Internal.Existence.Rothe.average_lower_aux d epsilon he N hN k v _ (hspatial v)

/-- The spatial value of a graph element has an L1 bound controlled by its
`H` norm on the finite measure domain. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_value_l1_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ≤
      (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / 2 : ℝ) *
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let u := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  have hv : (u : PParabolic.Space n → ℝ) =ᵐ[μ]
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v :
        PParabolic.Space n → ℝ) :=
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
  have heq :
      (∫ x, |PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x| ∂μ) =
        ∫ x, ‖u x‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx, Real.norm_eq_abs]
  rw [heq]
  exact hh

/-- The cell coercivity estimate in terms of the graph inclusion norm. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_cell_coercive_lower {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V),
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
            ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 +
          c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val -
            C * (1 + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ≤
          (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
              PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k v := by
  obtain ⟨K, H, hK, hH, hcell⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_cell_lower d epsilon he
  let c := d.c
  have hc : 0 < c := d.c_pos
  let M := (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ
  let C := K * M + H * M ^ (1 / 2 : ℝ)
  have hM : 0 ≤ M := measureReal_nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨c, C, hc, hC, ?_⟩
  intro N hN k v
  have hv := PParabolic.Existence.Internal.Existence.Rothe.euler_value_l1_bound d v
  have hcell' := hcell N hN k v
  have hprod := mul_le_mul_of_nonneg_left hv hH
  have hnorm : 0 ≤ ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := norm_nonneg _
  have h1 : 0 ≤ (K * M) * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := by positivity
  have h2 : 0 ≤ H * M ^ (1 / 2 : ℝ) := by positivity
  have hp := PParabolic.Existence.Internal.Existence.Rothe.euler_pivot_self d v
  dsimp [C] at *
  rw [hp]
  nlinarith only [hcell', hprod, h1, h2, hnorm]

/-- Poincare controls the graph norm by its gradient and value components. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_graph_gradient_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ A : ℝ, 0 < A ∧ ∀ v : d.V,
      ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ +
        ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := by
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt d.dimension_pos)⟩
  have hselected :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : PParabolic.FunctionSpaces.ZeroTraceClass p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius), ‖w‖ ≤ C * ‖w.val.snd‖ :=
    PParabolic.FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d)
  obtain ⟨C, hC, hbound⟩ := hselected
  refine ⟨C + 1, by linarith, ?_⟩
  intro v
  have hv := hbound v.val.fst
  have hgrad : 0 ≤ ‖v.val.fst.val.snd‖ := norm_nonneg _
  have hvnorm : ‖v‖ = ‖v.val.fst‖ + ‖v.val.snd‖ :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  have hgradEq : PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v = v.val.fst.val.snd :=
    PParabolic.Existence.Internal.Existence.Rothe.gradientMap_apply d v
  have hincl : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v = v.val.snd := rfl
  rw [hvnorm, hgradEq, hincl]
  calc
    _ ≤ C * ‖v.val.fst.val.snd‖ + ‖v.val.snd‖ := add_le_add hv le_rfl
    _ ≤ (C + 1) * ‖v.val.fst.val.snd‖ + ‖v.val.snd‖ := by
      have hs : C * ‖v.val.fst.val.snd‖ ≤
          (C + 1) * ‖v.val.fst.val.snd‖ := by
        nlinarith only [hgrad]
      exact add_le_add hs le_rfl

/-- A scalar coercivity estimate for a graph norm split into its two
nonnegative components. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.graph_power_coercivity (p a c C A M : ℝ)
    (hp : 1 < p) (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C)
    (hA : 0 < A) :
    ∃ R : ℝ, 0 < R ∧ ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x ≤ A * y + z → R ≤ x →
        M * x ≤ a * z ^ 2 + c * y ^ p - C * (1 + z) := by
  let m := max M 0
  have hm : 0 ≤ m := le_max_right _ _
  have hMm : M ≤ m := le_max_left _ _
  let B := (C + m) ^ 2 / a
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have haB : a * B = (C + m) ^ 2 := by dsimp [B]; field_simp
  have hquad (z : ℝ) (hz : 0 ≤ z) :
      -B ≤ a * z ^ 2 - (C + m) * z := by
    by_contra hh
    have hs := sq_nonneg (a * z - (C + m))
    have hpos : 0 ≤ a * (C + m) * z := by positivity
    have hneg : a * (a * z ^ 2 - (C + m) * z + B) < 0 :=
      mul_neg_of_pos_of_neg ha (by linarith)
    nlinarith only [hs, haB, hpos, hneg]
  let D := (m * A + B + C + 1) / c
  have hpow : ∀ᶠ y : ℝ in Filter.atTop, D ≤ y ^ (p - 1) :=
    Filter.tendsto_atTop.1 (tendsto_rpow_atTop (sub_pos.mpr hp)) D
  obtain ⟨Q0, hQ0⟩ := Filter.eventually_atTop.1 hpow
  let Q := max Q0 1
  have hQ : 1 ≤ Q := le_max_right _ _
  have hQ0' : Q0 ≤ Q := le_max_left _ _
  let S := (m * A * Q + 2 * C + m + 1) / a + 1
  have hS : 1 ≤ S := by
    have hh : 0 ≤ (m * A * Q + 2 * C + m + 1) / a :=
      div_nonneg (by positivity) ha.le
    dsimp [S]
    linarith
  have hSbound : m * A * Q + 2 * C + m + 1 ≤ a * S := by
    dsimp [S]
    have hx : a * ((m * A * Q + 2 * C + m + 1) / a) =
        m * A * Q + 2 * C + m + 1 := by field_simp
    nlinarith only [hx, ha]
  refine ⟨A * Q + S, by positivity, ?_⟩
  intro x y z hx hy hz hgraph hlarge
  have hMx : M * x ≤ m * x := mul_le_mul_of_nonneg_right hMm hx
  have hmx : m * x ≤ m * (A * y + z) :=
    mul_le_mul_of_nonneg_left hgraph hm
  have hcy : 0 ≤ c * y ^ p := mul_nonneg hc.le (Real.rpow_nonneg hy p)
  by_cases hyQ : Q ≤ y
  · have hy1 : 1 ≤ y := hQ.trans hyQ
    have hQ0y : Q0 ≤ y := hQ0'.trans hyQ
    have hpy := hQ0 y hQ0y
    have hpowmul : m * A + B + C + 1 ≤ c * y ^ (p - 1) := by
      have h := mul_le_mul_of_nonneg_left hpy hc.le
      dsimp [D] at h
      have he : c * ((m * A + B + C + 1) / c) = m * A + B + C + 1 := by
        field_simp
      linarith only [h, he]
    have hpyeq : y ^ p = y ^ (p - 1) * y := by
      rw [← Real.rpow_add_one (by linarith : y ≠ 0)]
      congr 1
      ring
    have hpyprod := mul_le_mul_of_nonneg_right hpowmul hy
    rw [mul_assoc, ← hpyeq] at hpyprod
    have hquadratic := hquad z hz
    have hbig : 0 ≤ (B + C + 1) * (y - 1) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith only [hMx, hmx, hpyprod, hquadratic, hbig]
  · have hyQ' : y ≤ Q := le_of_not_ge hyQ
    have hzS : S ≤ z := by nlinarith only [hlarge, hgraph, hyQ', hA]
    have hz1 : 1 ≤ z := hS.trans hzS
    have haSz : m * A * Q + 2 * C + m + 1 ≤ a * z :=
      hSbound.trans (mul_le_mul_of_nonneg_left hzS ha.le)
    have hzprod := mul_le_mul_of_nonneg_right haSz hz
    have hmy : m * A * y ≤ m * A * Q :=
      mul_le_mul_of_nonneg_left hyQ' (mul_nonneg hm hA.le)
    have hbig : 0 ≤ (m * A * Q) * (z - 1) :=
      mul_nonneg (by positivity) (by linarith)
    have hbigC : 0 ≤ C * (z - 1) := mul_nonneg hC (by linarith)
    nlinarith only [hMx, hmx, hzprod, hmy, hcy, hbig, hbigC, hz1]

/-- The averaged Euler cell operator is coercive in the full graph norm. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_cell_coercive {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v : d.V, R ≤ ‖v‖ →
      M ≤ ((PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
        PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k v) / ‖v‖ := by
  obtain ⟨c, C, hc, hC, hlower⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_cell_coercive_lower d epsilon he
  obtain ⟨A, hA, hgraph⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_graph_gradient_bound d
  have hτ : 0 < PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN :=
    div_pos d.T_pos (by exact_mod_cast hN)
  intro M
  obtain ⟨R, hR, hpower⟩ :=
    PParabolic.Existence.Internal.Existence.Rothe.graph_power_coercivity p.val (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ c C A M
      p.one_lt (inv_pos.mpr hτ) hc hC hA
  refine ⟨R, hR, ?_⟩
  intro v hv
  have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hR hv
  apply (le_div_iff₀ hvpos).mpr
  have hh := hpower ‖v‖ ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hgraph v) hv
  exact hh.trans (hlower N hN k v)

/-- A lower bound uniform in the time grid and penalty cap for one fixed
evolution datum. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_cell_coercive_lower_uniform {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
        (k : Fin N) (v : d.V),
        (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
            ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ^ 2 +
          d.c * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ p.val -
            C * (1 + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖) ≤
          (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ *
              PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
            PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k v := by
  obtain ⟨K, H, hK, hH, hpoint⟩ := PParabolic.Existence.Internal.Existence.Rothe.euler_uniform_pointwise_lower d
  let M := (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ
  let C := K * M + H * M ^ (1 / 2 : ℝ)
  have hM : 0 ≤ M := measureReal_nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro epsilon he N hN k v
  have hspace := PParabolic.Existence.Internal.Existence.Rothe.spatial_lower_aux d epsilon he K H (hpoint epsilon he) v
  have hcell := PParabolic.Existence.Internal.Existence.Rothe.average_lower_aux d epsilon he N hN k v _ hspace
  have hv := PParabolic.Existence.Internal.Existence.Rothe.euler_value_l1_bound d v
  have hprod := mul_le_mul_of_nonneg_left hv hH
  have hnorm : 0 ≤ ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := norm_nonneg _
  have h1 : 0 ≤ (K * M) * ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ := by positivity
  have h2 : 0 ≤ H * M ^ (1 / 2 : ℝ) := by positivity
  have hp := PParabolic.Existence.Internal.Existence.Rothe.euler_pivot_self d v
  dsimp [C] at *
  rw [hp]
  nlinarith only [hcell, hprod, h1, h2, hnorm]

/-- The displayed coercivity expression is the pairing of the literal source
cell operator. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.euler_cell_operator_pairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) (v : d.V) :
    ((PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k) v =
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ * PParabolic.Existence.Internal.Existence.Rothe.eulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) v +
        PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (PParabolic.Existence.Internal.Existence.Rothe.eulerB d epsilon he v) k v := by
  simp only [add_apply, smul_apply, smul_eq_mul]

end Wiener.Existence.Rothe
end
