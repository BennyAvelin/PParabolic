/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Basic.Adapters
public import PParabolic.FunctionSpaces.Sobolev.Energy.SourceSpaces
public import PParabolic.GeneralReference.ReferenceDomain

import PParabolic.Analysis.TestFunctions.TimeCutoff
import PParabolic.Equation.Weak.Basic.DownwardJump
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Zero past continuation pasting

Extend a future energy solution by zero before its nonnegative initial trace.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.Equation.LocalEnergy.Weak
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff RealInnerProductSpace

namespace PParabolic.Supersolutions

/-- Auxiliary normalized-kernel limit -/
private theorem pure_zero_normalized_trace_limit_core {s c : ℝ} (_hsc : s < c)
    (A : ℝ → ℝ) (hA : Continuous A) (ε : ℕ → ℝ)
    (hε : ∀ j, 0 < ε j) (hε0 : Tendsto ε atTop (𝓝 0))
    (θ : ℕ → ℝ → ℝ) (hθc : ∀ j, Continuous (θ j))
    (hθ0 : ∀ j t, 0 ≤ θ j t)
    (hθsupp : ∀ j t, t ∉ Icc (s + ε j) (s + 2 * ε j) → θ j t = 0)
    (hθnorm : ∀ j, (∫ t in Ioo s c, θ j t) = 1) :
    Tendsto (fun j => ∫ t in Ioo s c, θ j t * A t) atTop (𝓝 (A s)) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨δ, hδ, hδclose⟩ :=
    (Metric.continuousAt_iff.mp hA.continuousAt) (r / 2) (by positivity)
  have hsmall : ∀ᶠ j in atTop, ε j < δ / 2 :=
    hε0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall] with j hj
  have hi : IntegrableOn (θ j) (Ioo s c) :=
    (hθc j).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hiA : IntegrableOn (fun t => θ j t * A t) (Ioo s c) :=
    ((hθc j).mul hA).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hiA' : IntegrableOn (fun t => θ j t * (A t - A s)) (Ioo s c) :=
    ((hθc j).mul (hA.sub continuous_const)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hdiff :
      (∫ t in Ioo s c, θ j t * A t) - A s =
        ∫ t in Ioo s c, θ j t * (A t - A s) := by
    calc
      _ = (∫ t in Ioo s c, θ j t * A t) -
            (∫ t in Ioo s c, θ j t * A s) := by
              rw [integral_mul_const, hθnorm, one_mul]
      _ = _ := by
          rw [← integral_sub hiA (hi.mul_const (A s))]
          congr with t
          ring
  have hpoint (t : ℝ) : ‖θ j t * (A t - A s)‖ ≤ θ j t * (r / 2) := by
    by_cases ht : t ∈ Icc (s + ε j) (s + 2 * ε j)
    · have hts : dist t s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1, hε j])]
        linarith [ht.2]
      have hv := hδclose hts
      rw [Real.dist_eq] at hv
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hθ0 j t), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hv.le (hθ0 j t)
    · simp [hθsupp j t ht]
  rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in Ioo s c, ‖θ j t * (A t - A s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioo s c, θ j t * (r / 2) :=
      integral_mono_ae hiA'.norm (hi.mul_const _) (Eventually.of_forall hpoint)
    _ = r / 2 := by rw [integral_mul_const, hθnorm, one_mul]
    _ < r := by linarith

/-- Auxiliary product-measure conversion -/
private theorem pure_zero_cutoff_pairing_fubini_core {n : ℕ}
    (D : Set (Space n)) {s c : ℝ} (V φ : Space n × ℝ → ℝ)
    (θ : ℝ → ℝ) (P L : HPath D s c)
    (hV : ∀ᵐ t ∂timeMeasure s c,
      (fun x => V (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))
    (hL : ∀ t : ClosedTime s c,
      (L t : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => φ (x, t.val)))
    (hi : Integrable (fun y => V y * φ y * θ y.2)
      (Equation.LocalEnergy.Weak.cylinderMeasure D s c)) :
    (∫ y, V y * φ y * θ y.2 ∂Equation.LocalEnergy.Weak.cylinderMeasure D s c) =
      ∫ t : Time s c, θ t.val * inner ℝ (P.interior t) (L (Time.toClosed t))
        ∂timeMeasure s c := by
  have his : Integrable
      (fun y : Space n × Time s c => V (y.1, y.2.val) * φ (y.1, y.2.val) * θ y.2.val)
      (spaceTimeMeasure D s c) :=
    memLp_one_iff_integrable.mp
      (Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
        (memLp_one_iff_integrable.mpr hi))
  rw [← Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D s c
      (fun y => V y * φ y * θ y.2)]
  change (∫ y : Space n × Time s c,
      V (y.1, y.2.val) * φ (y.1, y.2.val) * θ y.2.val
        ∂(spatialMeasure D).prod (timeMeasure s c)) = _
  rw [integral_prod_symm _ his]
  apply integral_congr_ae
  filter_upwards [hV] with t ht
  rw [L2.inner_def, mul_comm (θ t.val), ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ht, hL (Time.toClosed t)] with x hVx hLx
  simp [hVx, hLx, mul_comm]

/-- Integrate the signed future equation against normalized smooth cutoffs to
recover the positive initial trace term. The lifting path is defined on the
closed time interval, so its pairing supplies the limit at `s`.-/
private theorem pure_zero_signed_future_boundary_core {n : ℕ}
    (p : Exponent) (D : Set (Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) {b s c : ℝ} (hbs : b < s) (hsc : s < c)
    (P : HPath D s c) (V : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (henergy : HasEnergyOn p D s c V G)
    (hsolution : IsLocalWeakSolution p D s c V G)
    (hV : ∀ᵐ t ∂timeMeasure s c,
      (fun x => V (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ))
    (φ : Analysis.smoothTestSubmodule (D ×ˢ Ioo b c)) :
    Integrable (weakIntegrand p V G φ.val) (Equation.LocalEnergy.Weak.cylinderMeasure D s c) ∧
    (∫ y, weakIntegrand p V G φ.val y ∂Equation.LocalEnergy.Weak.cylinderMeasure D s c) =
      ∫ x, P (initialTime hsc) x * φ.val (x, s) ∂spatialMeasure D := by
  let η := Equation.LocalEnergy.Weak.cylinderMeasure D s c
  let : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  let : IsFiniteMeasure (volume.restrict (Ioo s c)) := ⟨by simp⟩
  let : IsFiniteMeasure η :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo s c))))
  let ε := fun j : ℕ => (c - s) / (4 * ((j : ℝ) + 1))
  have hε (j : ℕ) : 0 < ε j := by
    dsimp [ε]
    positivity
  have h2ε (j : ℕ) : s + 2 * ε j < c := by
    dsimp [ε]
    have hp : 0 < 4 * ((j : ℝ) + 1) := by positivity
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have hh : 2 * ((c - s) / (4 * ((j : ℝ) + 1))) < c - s := by
      rw [← mul_div_assoc, div_lt_iff₀ hp]
      nlinarith [mul_nonneg hj (sub_nonneg.mpr hsc.le)]
    linarith
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have hden : Tendsto (fun j : ℕ => (4 : ℝ) * ((j : ℝ) + 1)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    exact tendsto_const_nhds.div_atTop hden
  let χ := fun j => PParabolic.Analysis.shiftedSmoothTimeStep s (ε j)
  let θ := fun j t => PParabolic.Analysis.shiftedSmoothTimeStepDerivative s (ε j) t
  have hχdiff (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (χ j) := by
    dsimp [χ, PParabolic.Analysis.shiftedSmoothTimeStep]
    exact Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).div_const (ε j)).sub contDiff_const)
  have hθc (j : ℕ) : Continuous (θ j) := by
    dsimp [θ, PParabolic.Analysis.shiftedSmoothTimeStepDerivative]
    exact (hχdiff j).continuous_deriv (by simp)
  let Lifting : PParabolic.Existence.Replacement.SmoothLifting D s c :=
    ⟨φ.val, univ, isOpen_univ, subset_univ _, φ.property.1.contDiffOn⟩
  obtain ⟨L, hL⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_lifting_HPath ho hb Lifting
  have hL' : ∀ t : ClosedTime s c,
      (L t : Space n → ℝ) =ᵐ[spatialMeasure D] (fun x => φ.val (x, t.val)) := hL
  let A := fun t => inner ℝ (P (projIcc s c hsc.le t)) (L (projIcc s c hsc.le t))
  have hA : Continuous A :=
    (P.continuous.comp continuous_projIcc).inner (L.continuous.comp continuous_projIcc)
  have hi :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      henergy hb φ.property.1 φ.property.2.1
  refine ⟨hi, ?_⟩
  have hpair (j : ℕ) :
      (∫ y, χ j y.2 * weakIntegrand p V G φ.val y ∂η) =
        ∫ t in Ioo s c, θ j t * A t := by
    obtain ⟨ψ, _hψval, hχrange, hχleft, hχright, hθnonneg, hθsupport, hθnorm, hproduct⟩ :=
      PParabolic.Analysis.shiftedSmoothTimeStep_mul_test D b s c (ε j) hbs hsc (hε j) (h2ε j) φ
    have hweak := hsolution.equation ψ
    have hprod : weakIntegrand p V G ψ.val = fun y =>
        χ j y.2 * weakIntegrand p V G φ.val y - V y * φ.val y * θ j y.2 := by
      funext y
      exact hproduct p V G y
    have hχmem : MemLp (fun y : Space n × ℝ => χ j y.2) ⊤ η :=
      MemLp.of_bound ((hχdiff j).continuous.comp continuous_snd).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hχrange y.2).1]
          exact (hχrange y.2).2)
    have hχI : Integrable (fun y => χ j y.2 * weakIntegrand p V G φ.val y) η :=
      hi.smul_of_top_right hχmem
    have hθφ : MemLp (fun y : Space n × ℝ => φ.val y * θ j y.2) ⊤ η :=
      (φ.property.1.continuous.mul ((hθc j).comp continuous_snd)).memLp_of_hasCompactSupport
        (φ.property.2.1.mul_right)
    have hVint : Integrable V η := henergy.value_memLp.integrable (le_of_lt p.q_one_lt)
    have hcorr : Integrable (fun y => V y * φ.val y * θ j y.2) η := by
      have heq : (fun y => V y * φ.val y * θ j y.2) =
          V * (fun y => φ.val y * θ j y.2) := by
        funext y
        simp only [Pi.mul_apply]
        ring
      rw [heq]
      exact hVint.smul_of_top_left hθφ
    rw [hprod, integral_sub hχI hcorr, sub_eq_zero] at hweak
    rw [hweak, pure_zero_cutoff_pairing_fubini_core D V φ.val (θ j) P L hV hL' hcorr]
    have hproj (t : Time s c) :
        projIcc s c hsc.le t.val = Time.toClosed t :=
      projIcc_of_mem hsc.le
        (show t.val ∈ Icc s c from ⟨t.property.1.le, t.property.2.le⟩)
    calc
      _ = ∫ t : Time s c, θ j t.val * A t.val ∂timeMeasure s c := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by simp [A, hproj t, HPath.interior]
      _ = _ := by
        rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_timeMeasure s c,
          (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integral_map]
  have hlimleft : Tendsto
      (fun j => ∫ y, χ j y.2 * weakIntegrand p V G φ.val y ∂η) atTop
      (𝓝 (∫ y, weakIntegrand p V G φ.val y ∂η)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖weakIntegrand p V G φ.val y‖)
    · intro j
      exact (((hχdiff j).continuous.comp continuous_snd).aestronglyMeasurable.mul
        hi.aestronglyMeasurable)
    · exact hi.norm
    · intro j
      obtain ⟨_ψ, _hψval, hχrange, _hχleft, _hχright, _hθnonneg, _hθsupport,
        _hθnorm, _hproduct⟩ :=
        PParabolic.Analysis.shiftedSmoothTimeStep_mul_test D b s c (ε j) hbs hsc (hε j) (h2ε j) φ
      exact Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχrange y.2).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχrange y.2).2
    · have hη : η = volume.restrict (D ×ˢ Ioo s c) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        rfl
      rw [hη]
      filter_upwards [ae_restrict_mem (ho.measurableSet.prod measurableSet_Ioo)] with y hy
      have hh : ∀ᶠ j in atTop, ε j < (y.2 - s) / 2 :=
        hε0.eventually (gt_mem_nhds (by linarith [hy.2.1]))
      apply tendsto_const_nhds.congr'
      filter_upwards [hh] with j hj
      have hχ : χ j y.2 = 1 := by
        obtain ⟨_ψ, _hψval, _hχrange, _hχleft, hχright, _hθnonneg, _hθsupport,
          _hθnorm, _hproduct⟩ :=
          PParabolic.Analysis.shiftedSmoothTimeStep_mul_test D b s c (ε j) hbs hsc (hε j) (h2ε j) φ
        apply hχright
        have hh' : 2 ≤ (y.2 - s) / ε j := (le_div_iff₀ (hε j)).2 (by linarith)
        linarith
      simp [hχ]
  have hlimright := pure_zero_normalized_trace_limit_core hsc A hA ε hε hε0 θ hθc
    (fun j t => by
      obtain ⟨_ψ, _hψval, _hχrange, _hχleft, _hχright, hθnonneg, _hθsupport,
        _hθnorm, _hproduct⟩ :=
        PParabolic.Analysis.shiftedSmoothTimeStep_mul_test D b s c (ε j) hbs hsc (hε j) (h2ε j) φ
      exact hθnonneg t)
    (fun j t => by
      obtain ⟨_ψ, _hψval, _hχrange, _hχleft, _hχright, _hθnonneg, hθsupport,
        _hθnorm, _hproduct⟩ :=
        PParabolic.Analysis.shiftedSmoothTimeStep_mul_test D b s c (ε j) hbs hsc (hε j) (h2ε j) φ
      exact hθsupport t)
    (fun j => by
      obtain ⟨_ψ, _hψval, _hχrange, _hχleft, _hχright, _hθnonneg, _hθsupport, hθnorm,
        _hproduct⟩ :=
        PParabolic.Analysis.shiftedSmoothTimeStep_mul_test D b s c (ε j) hbs hsc (hε j) (h2ε j) φ
      exact hθnorm)
  have hlimit := tendsto_nhds_unique hlimleft
    (hlimright.congr' (Eventually.of_forall fun j => (hpair j).symm))
  rw [hlimit]
  have hproj : projIcc s c hsc.le s = initialTime hsc :=
    projIcc_of_mem hsc.le (show s ∈ Icc s c from ⟨le_rfl, hsc.le⟩)
  change inner ℝ (P (projIcc s c hsc.le s)) (L (projIcc s c hsc.le s)) = _
  rw [hproj, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hL' (initialTime hsc)] with x hx
  simp [hx, mul_comm]

/-- Zero-extend the fixed raw future pair through its initial time. The extension has
full energy and is a weak supersolution; every signed joint test is integrable and
has the positive initial jump identity against the same datum `g`.
-/
theorem isWeakSupersolution_zero_before_trace {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b s c : ℝ}
    (hbs : b < s) (hsc : s < c)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D.carrier s c)
    (hPg : P (PParabolic.FunctionSpaces.Evolution.initialTime hsc) = g)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, 0 ≤ g x)
    (Z : PParabolic.FunctionSpaces.Evolution.Time s c →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (M : ℝ) (V : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hfuture :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier s c V G ∧
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D.carrier s c V G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
        (fun x => V (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (P.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => G (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (Z t).gradientLp) ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier s c,
        0 ≤ V y ∧ V y ≤ M) :
    let A : Set (PParabolic.Space n × ℝ) := {y | s < y.2}
    let J : PParabolic.Space n × ℝ → ℝ := A.indicator V
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := A.indicator G
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c J H ∧
      PParabolic.IsWeakSupersolution p (D.carrier ×ˢ Set.Ioo b c) J ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Set.Ioo b c),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val)
          (volume.restrict (D.carrier ×ˢ Set.Ioo b c)) ∧
        (∫ y in D.carrier ×ˢ Set.Ioo b c,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val y) =
          ∫ x, g x * φ.val (x, s) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
  intro A J H
  let hD := D.geometry.1
  let hb := D.geometry.2.2.1
  have hmeasure (s' : ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier s' c =
        volume.restrict (D.carrier ×ˢ Set.Ioo s' c) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rfl
  have hsect : Set.Ioi s ∩ Set.Ioo b c = Set.Ioo s c := by
    ext t
    constructor
    · intro ht
      exact ⟨ht.1, ht.2.2⟩
    · intro ht
      exact ⟨ht.1, hbs.trans ht.1, ht.2⟩
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_snd
  have hre :
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b c).restrict A =
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier s c := by
    rw [hmeasure b, hmeasure s, Measure.restrict_restrict hA]
    congr 1
    ext ⟨x, t⟩
    change (s < t ∧ x ∈ D.carrier ∧ b < t ∧ t < c) ↔
      (x ∈ D.carrier ∧ s < t ∧ t < c)
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.2⟩,
      fun h => ⟨h.2.1, h.1, hbs.trans h.2.1, h.2.2⟩⟩
  rcases hfuture with ⟨henergy, hsolution, hsections, _hbound⟩
  have hV := hsections.mono fun t ht => ht.1
  have hWG : ∀ᵐ t ∂volume.restrict (Set.Ioo b c), s < t →
      PParabolic.FunctionSpaces.HasWeakGradientOn D.carrier
        (fun x => V (x, t)) (fun x i => G (x, t) i) := by
    apply (ae_restrict_iff' measurableSet_Ioi).1
    rw [Measure.restrict_restrict measurableSet_Ioi, hsect]
    exact henergy.weakGradient
  have hfull :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c J H := by
    refine ⟨?_, ?_, ?_⟩
    · rw [memLp_indicator_iff_restrict hA.nullMeasurableSet, hre]
      exact henergy.value_memLp
    · rw [memLp_indicator_iff_restrict hA.nullMeasurableSet, hre]
      exact henergy.gradient_memLp
    · filter_upwards [hWG] with t ht
      by_cases hst : s < t
      · simpa [J, H, A, hst] using ht hst
      · simpa [J, H, A, hst] using
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D.carrier 0
  have heq (φ : PParabolic.Analysis.smoothTestSubmodule
      (D.carrier ×ˢ Set.Ioo b c)) :
      (∫ y in D.carrier ×ˢ Set.Ioo b c,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val y) =
        ∫ x, g x * φ.val (x, s) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
    have hpast :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p J H φ.val =
          A.indicator (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ.val) := by
      funext y
      by_cases hy : y ∈ A
      · simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, J, H, A, hy]
      · simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, J, H, A, hy,
          PParabolic.Equation.Internal.pFlux_zero]
    rw [← hmeasure b, hpast, integral_indicator hA, hre]
    exact (pure_zero_signed_future_boundary_core p D.carrier hD hb hbs hsc P V G
      henergy hsolution hV φ).2.trans (by rw [hPg])
  have hlocalEnergy :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy hfull
  obtain ⟨hlocal, hcoh⟩ := hlocalEnergy.open_carriers
  refine ⟨hfull, ⟨hlocal, H, hcoh, ?_⟩, fun φ => ⟨?_, heq φ⟩⟩
  · intro φ hφ
    rw [heq]
    exact integral_nonneg_of_ae (hg.mono fun x hx => mul_nonneg hx (hφ (x, s)))
  · rw [← hmeasure b]
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
      hfull hb φ.property.1 φ.property.2.1

end PParabolic.Supersolutions
