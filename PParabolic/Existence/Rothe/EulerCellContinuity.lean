/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerScheme
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.OutputMonotone
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Continuity and monotonicity consequences for abstract Euler time sections. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.instEulerCellContinuity65868414 (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

local instance _root_.PParabolic.Existence.Internal.instEulerCellContinuity9df66bf2 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

local instance _root_.PParabolic.Existence.Internal.instEulerCellContinuitya3e551a9 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.RotheData n p) :
    NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

private theorem euler_pairing_difference_nonneg {n : ℕ}
    (a b z y : PParabolic.HilbertVec n) (c e u v : ℝ)
    (hf : 0 ≤ inner ℝ (a-b) (z-y))
    (hp : 0 ≤ (c-e) * (u-v)) :
    0 ≤ (inner ℝ a (z-y) + c * (u-v)) -
      (inner ℝ b (z-y) + e * (u-v)) := by
  rw [inner_sub_left] at hf
  nlinarith

set_option maxHeartbeats 400000 in
/-- The abstract source Euler operator is monotone at every common good time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_monotone {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v w : d.V) :
    0 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v -
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht w) (v - w) := by
  let G := PParabolic.Existence.Internal.Existence.Rothe.gradientMap d
  let P := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  have hv := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_apply d epsilon he t ht v (v-w)
  have hw := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_apply d epsilon he t ht w (v-w)
  have ht' := ht
  have hgrad : (G (v-w) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      fun x => G v x - G w x := by
    rw [map_sub]
    exact Lp.coeFn_sub (G v) (G w)
  have hvalue : (P (v-w) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
      fun x => P v x - P w x := by
    have hsub : P (v-w) = P v - P w := P.map_sub v w
    exact (congrArg (fun u : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) =>
      (u : PParabolic.Space n → ℝ)) hsub).symm ▸ Lp.coeFn_sub (P v) (P w)
  rcases ht with ⟨_, _, _, _, _, _, hmono, _⟩
  have hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      0 ≤ PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v (v-w) t x -
        PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon w (v-w) t x := by
    filter_upwards [hgrad, hvalue, hmono] with x hgradx hvaluex hmonox
    change G (v-w) x = G v x - G w x at hgradx
    change P (v-w) x = P v x - P w x at hvaluex
    have hflux := hmonox (G v x) (G w x)
    have hpen := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_sub_mul_nonnegative epsilon he
      (fun y : PParabolic.Space n × ℝ => d.coefficient y) (x,t)
      (d.coefficient_nonneg (x,t)) (d.psiExtension (x,t)) (P v x) (P w x)
    have hlocal := Wiener.Existence.Rothe.euler_pairing_difference_nonneg
      (PParabolic.RotheData.fullF d (x,t) (G v x))
      (PParabolic.RotheData.fullF d (x,t) (G w x)) (G v x) (G w x)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun y => d.coefficient y) (x,t)
        (P v x - d.psiExtension (x,t)))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun y => d.coefficient y) (x,t)
        (P w x - d.psiExtension (x,t))) (P v x) (P w x) hflux hpen
    let Fv := PParabolic.RotheData.fullF d (x,t) (G v x)
    let Fw := PParabolic.RotheData.fullF d (x,t) (G w x)
    let βv := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun y => d.coefficient y) (x,t)
      (P v x - d.psiExtension (x,t))
    let βw := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun y => d.coefficient y) (x,t)
      (P w x - d.psiExtension (x,t))
    have hfluxV : inner ℝ Fv (G (v-w) x) = inner ℝ Fv (G v x - G w x) :=
      congrArg (inner ℝ Fv) hgradx
    have hfluxW : inner ℝ Fw (G (v-w) x) = inner ℝ Fw (G v x - G w x) :=
      congrArg (inner ℝ Fw) hgradx
    have hpenV : βv * P (v-w) x = βv * (P v x - P w x) :=
      congrArg (fun a : ℝ => βv * a) hvaluex
    have hpenW : βw * P (v-w) x = βw * (P v x - P w x) :=
      congrArg (fun a : ℝ => βw * a) hvaluex
    have hpairV := congrArg₂ (fun a b : ℝ => a + b) hfluxV hpenV
    have hpairW := congrArg₂ (fun a b : ℝ => a + b) hfluxW hpenW
    have hEq := congrArg₂ (fun a b : ℝ => a - b) hpairV hpairW
    simp only [PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand]
    exact hEq.symm ▸ hlocal
  calc
    0 ≤ ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v (v-w) t x -
      PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon w (v-w) t x ∂PParabolic.FunctionSpaces.spatialMeasure d.D :=
        integral_nonneg_of_ae hnonneg
    _ = (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht' v -
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht' w) (v-w) := by
        calc
          _ = (∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon v (v-w) t x
                ∂PParabolic.FunctionSpaces.spatialMeasure d.D) -
              ∫ x, PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand d epsilon w (v-w) t x
                ∂PParabolic.FunctionSpaces.spatialMeasure d.D := integral_sub hv.1 hw.1
          _ = _ := (congrArg₂ (fun a b : ℝ => a - b) hv.2 hw.2).symm

/-- The ambient field is monotone for almost every point of the space-time
cylinder. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.flux_inner_nonnegative {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ∀ z w,
      0 ≤ inner ℝ
        (PParabolic.RotheData.fullF d y z - PParabolic.RotheData.fullF d y w) (z - w) :=
  PParabolic.Existence.Internal.Existence.Rothe.fullF_monotone_ae d

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.source_pairing_difference_nonneg {n : ℕ}
    (a b z y : PParabolic.HilbertVec n) (c e u v : ℝ)
    (hf : 0 ≤ inner ℝ (a-b) (z-y))
    (hp : 0 ≤ (c-e) * (u-v)) :
    0 ≤ (inner ℝ a (z-y) + c * (u-v)) -
      (inner ℝ b (z-y) + e * (u-v)) := by
  rw [inner_sub_left] at hf
  nlinarith

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.source_pairing_difference_nonneg' {n : ℕ}
    (a b z y q : PParabolic.HilbertVec n) (c e u v k : ℝ)
    (hq : q = z-y) (hk : k = u-v)
    (hf : 0 ≤ inner ℝ (a-b) (z-y))
    (hp : 0 ≤ (c-e) * (u-v)) :
    0 ≤ (inner ℝ a q + c * k) - (inner ℝ b q + e * k) := by
  subst q
  subst k
  exact PParabolic.Existence.Internal.Existence.Rothe.source_pairing_difference_nonneg a b z y c e u v hf hp

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.integral_dual_difference_nonneg {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure ℝ) (f g : ℝ → StrongDual ℝ V) (z : V)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ t ∂μ, 0 ≤ f t z - g t z) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ (c • (∫ t, f t ∂μ) - c • (∫ t, g t ∂μ)) z := by
  have hfi : Integrable (fun t => f t z) μ :=
    (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp hf
  have hgi : Integrable (fun t => g t z) μ :=
    (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp hg
  have hI : 0 ≤ (∫ t, f t z ∂μ) - ∫ t, g t z ∂μ := by
    have h0 := integral_nonneg_of_ae h
    exact (integral_sub hfi hgi) ▸ h0
  have hmul := mul_nonneg hc hI
  have hpv := ContinuousLinearMap.integral_apply hf z
  have hpw := ContinuousLinearMap.integral_apply hg z
  simpa only [sub_apply, smul_apply, smul_eq_mul,
    hpv, hpw, mul_sub] using hmul

private theorem eulerNormPowerClass {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent)
    (u : Lp E p.q μ) :
    ∃ (m : MemLp (fun x => ‖u x‖ ^ (p.val - 1)) p.dual.q μ),
      ‖m.toLp (fun x => ‖u x‖ ^ (p.val - 1))‖ = ‖u‖ ^ (p.val - 1) := by
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  have hm := (Lp.memLp u).norm_rpow_div (q := ENNReal.ofReal r) (Or.inl p.q_ne_zero) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hm
  have hexp : p.q / ENNReal.ofReal r = p.dual.q :=
    (ENNReal.ofReal_div_of_pos hr).symm
  rw [hexp] at hm
  refine ⟨hm, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_norm_rpow _ (Lp.memLp u).aestronglyMeasurable hr]
  have heq : p.dual.q * ENNReal.ofReal r = p.q := by
    rw [← hexp]
    exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top
  rw [heq, ← ENNReal.toReal_rpow, ← Lp.norm_def]

private theorem eulerVectorNemytskiiNormBound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (G : α → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hm : ∀ z, AEStronglyMeasurable (fun x => G x z) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (G x))
    (g : α → ℝ) (hg : MemLp g p.dual.q μ) (C : ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ z, ‖G x z‖ ≤ C * (g x + ‖z‖ ^ (p.val - 1)))
    (u : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG u‖ ≤
      |C| * (‖hg.toLp g‖ + ‖u‖ ^ (p.val - 1)) := by
  obtain ⟨hp, hpNorm⟩ := eulerNormPowerClass p u
  let a := hg.norm.toLp (fun x => ‖g x‖)
  let b := hp.toLp (fun x => ‖u x‖ ^ (p.val - 1))
  have haNorm : ‖a‖ = ‖hg.toLp g‖ := by
    calc
      ‖a‖ = (eLpNorm (fun x => ‖g x‖) p.dual.q μ).toReal := Lp.norm_toLp _ _
      _ = (eLpNorm g p.dual.q μ).toReal := congrArg ENNReal.toReal (eLpNorm_norm g (p := p.dual.q) hg.aestronglyMeasurable)
      _ = ‖hg.toLp g‖ := (Lp.norm_toLp g hg).symm
  have hcmp : ‖PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hG u‖ ≤ |C| * ‖a+b‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C hG u,
      hg.norm.coeFn_toLp, hp.coeFn_toLp, Lp.coeFn_add a b, hG] with x hn ha hb hab hx
    change (a+b) x = a x + b x at hab
    rw [hn, hab, ha, hb]
    have hn : 0 ≤ ‖g x‖ + ‖u x‖ ^ (p.val - 1) := by positivity
    have h0 := (hx (u x)).trans (le_abs_self _)
    rw [abs_mul] at h0
    have h1 : |g x + ‖u x‖ ^ (p.val - 1)| ≤
        ‖g x‖ + ‖u x‖ ^ (p.val - 1) := by
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
          abs_add_le (g x) (‖u x‖ ^ (p.val - 1))
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact h0.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
  calc
    _ ≤ |C| * ‖a+b‖ := hcmp
    _ ≤ |C| * (‖a‖ + ‖b‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le a b) (abs_nonneg C)
    _ = _ := by rw [haNorm, hpNorm]

private theorem eulerClmPowerBound {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (v : V) (r : ℝ) (hr : 0 ≤ r) :
    ‖T v‖ ^ r ≤ ‖T‖ ^ r * ‖v‖ ^ r := by
  calc
    _ ≤ (‖T‖ * ‖v‖) ^ r := Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm v) hr
    _ = _ := Real.mul_rpow (norm_nonneg T) (norm_nonneg v)

private theorem eulerClmPowerNonneg {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (r : ℝ) : 0 ≤ ‖T‖ ^ r :=
  Real.rpow_nonneg (norm_nonneg T) r

private theorem eulerLpNormBoundByConstant {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (u : Lp E p.q μ) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ M) :
    ‖u‖ ≤ M * μ.real Set.univ ^ (1 / p.val) := by
  let c := Lp.const p.q μ M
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

/-- The structural growth data give one graph-space flux bound for every good
time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_uniform_growth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v : d.V),
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v‖ ≤ K * (1 + ‖v‖ ^ (p.val - 1)) := by
  letI : NormedAddCommGroup d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedSpace ℝ d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  let r : ℝ := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  let g : PParabolic.Space n → ℝ := fun _ => d.G ^ r
  let C' : ℝ := d.C * (2 : ℝ) ^ r
  have hg : MemLp g p.dual.q μ := memLp_const _
  let K : ℝ := |C'| * (‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d‖ ^ r + 1)
  refine ⟨K, by positivity, ?_⟩
  intro t ht v
  let G : PParabolic.Space n → PParabolic.HilbertVec n → PParabolic.HilbertVec n :=
    fun x z => PParabolic.RotheData.fullF d (x,t) z
  have hm : ∀ z, AEStronglyMeasurable (fun x => G x z) μ :=
    fun z => PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_field_section_measurable d t ht z
  have hc := ht.2.2.2.2.1
  have hG : ∀ᵐ x ∂μ, ∀ z,
      ‖G x z‖ ≤ C' * (g x + ‖z‖ ^ r) := by
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFlux_growth_bound d t ht] with x hx
    intro z
    simpa [G, C', g, r] using hx z
  let N := PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C' hG
  have heq : PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht = N ∘ PParabolic.Existence.Internal.Existence.Rothe.gradientMap d := by
    funext v
    apply Lp.ext
    filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_ae d t ht v,
      PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C' hG (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)]
      with x hx hN
    exact hx.trans hN.symm
  have hgrad := @Wiener.Existence.Rothe.eulerClmPowerBound d.V
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d) v r hr.le
  have hnorm := Wiener.Existence.Rothe.eulerVectorNemytskiiNormBound p G hm hc g hg C' hG
    (PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v)
  have habs : 0 ≤ |C'| := abs_nonneg _
  have heval := congrFun heq v
  rw [heval]
  have haux : ‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ r ≤
      (‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d‖ ^ r + 1) * (1 + ‖v‖ ^ r) := by
    calc
      _ ≤ ‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d‖ ^ r * ‖v‖ ^ r :=
        add_le_add le_rfl hgrad
      _ ≤ (‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d‖ ^ r * ‖v‖ ^ r) +
          (‖hg.toLp g‖ * ‖v‖ ^ r + ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d‖ ^ r + 1 + ‖v‖ ^ r) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  calc
    _ ≤ |C'| * (‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ^ r) := hnorm
    _ ≤ |C'| * ((‖hg.toLp g‖ + ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d‖ ^ r + 1) *
        (1 + ‖v‖ ^ r)) := mul_le_mul_of_nonneg_left haux habs
    _ = _ := by dsimp [K, r]; ring

private theorem eulerCoefficientUniformBound_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖d.coefficient (x,t)‖ ≤ H := by
  let H := lpNorm d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d)
  have hcoeff : MemLp d.coefficient ∞ (PParabolic.Existence.Rothe.productMeasure d) := PParabolic.Existence.Internal.Existence.Rothe.coefficient_memLp_product d
  have hbound : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure d, ‖d.coefficient y‖ ≤ H :=
    ae_le_lpNorm_exponent_top hcoeff
  exact ⟨H, lpNorm_nonneg,
    PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialSections_ae d hbound⟩

/-- A uniform coefficient bound controls all fixed-time capped penalty outputs. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_uniform_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (H : ℝ) (hH : 0 ≤ H)
    (hcoeff : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, ‖d.coefficient (x,t)‖ ≤ H)
    (v : d.V) :
    ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v‖ ≤
      H * (PParabolic.FunctionSpaces.spatialMeasure d.D).real Set.univ ^ (1 / p.dual.val) := by
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d).measure_lt_top.ne
  apply Wiener.Existence.Rothe.eulerLpNormBoundByConstant p.dual _ H hH
  filter_upwards [PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_ae d epsilon he t ht v, hcoeff]
    with x hp hc
  rw [hp]
  let u := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x - d.psiExtension (x,t)
  have hb := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar_bounds (epsilon := epsilon) (s := u) he
  have habs : |PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon u| ≤ 1 :=
    abs_le.mpr ⟨hb.1, by linarith [hb.2]⟩
  change ‖d.coefficient (x,t) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyScalar epsilon u‖ ≤ H
  rw [Real.norm_eq_abs, abs_mul]
  have hcn : |d.coefficient (x,t)| ≤ H := by
    simpa [Real.norm_eq_abs] using hc
  calc
    _ ≤ |d.coefficient (x,t)| * 1 :=
      mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ ≤ H := by simpa using hcn

private theorem euler_clm_uniform_growth {V X Y Z : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Z) (P : Y →L[ℝ] Z) (r K H : ℝ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : V → X) (q : V → Y),
      (∀ v, ‖f v‖ ≤ K * (1 + ‖v‖ ^ r)) →
      (∀ v, ‖q v‖ ≤ H) →
      ∀ v, ‖F (f v) + P (q v)‖ ≤ M * (1 + ‖v‖ ^ r) := by
  refine ⟨‖F‖ * K + ‖P‖ * H, by positivity, ?_⟩
  intro f q hf hp v
  have hv : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have hh : H ≤ H * (1 + ‖v‖ ^ r) := by nlinarith [mul_nonneg hH hv]
  calc
    _ ≤ ‖F (f v)‖ + ‖P (q v)‖ := norm_add_le _ _
    _ ≤ ‖F‖ * (K * (1 + ‖v‖ ^ r)) +
        ‖P‖ * (H * (1 + ‖v‖ ^ r)) := by
      exact add_le_add
        ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf v) (norm_nonneg F)))
        ((P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hp v).trans hh) (norm_nonneg P)))
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- The abstract Euler operator has a graph-ball bound for almost every time,
with constants supplied by the field growth and coefficient bound. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_uniform_growth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d, ∀ v : d.V,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤
          M * (1 + ‖v‖ ^ (p.val - 1)) := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let : NormedAddCommGroup d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedSpace ℝ d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  let : NormedSpace ℝ (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
  let PValue := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let P : Lp ℝ p.dual.q μ →L[ℝ] StrongDual ℝ d.V :=
    (PParabolic.Existence.Internal.Existence.Rothe.eulerDualPrecomposition PValue).comp
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q)
  let F : Lp (PParabolic.HilbertVec n) p.dual.q μ →L[ℝ] StrongDual ℝ d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.spatialFluxMap d
  obtain ⟨K, hK, hflux⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_uniform_growth d
  obtain ⟨H, hH, hcoeff⟩ := Wiener.Existence.Rothe.eulerCoefficientUniformBound_ae d
  let H' : ℝ := H * μ.real Set.univ ^ (1 / p.dual.val)
  have hH' : 0 ≤ H' := by
    dsimp [H']
    apply mul_nonneg hH
    exact Real.rpow_nonneg (by positivity) _
  obtain ⟨M, hM, hcombine⟩ := @Wiener.Existence.Rothe.euler_clm_uniform_growth d.V
    (Lp (PParabolic.HilbertVec n) p.dual.q μ) (Lp ℝ p.dual.q μ) (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance inferInstance inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
    F P (p.val - 1) K H' hK hH'
  refine ⟨M, hM, ?_⟩
  filter_upwards [hcoeff] with t hcoeff
  intro ht v
  have hpen : ∀ v, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v‖ ≤ H' := by
    intro v
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime_uniform_bound d epsilon he t ht H hH
      hcoeff v
  have hflux' : ∀ v, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v‖ ≤
      K * (1 + ‖v‖ ^ (p.val - 1)) := hflux t ht
  change ‖F (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v) +
    P (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonPenaltyAtTime d epsilon he t ht v)‖ ≤ _
  exact hcombine _ _ hflux' hpen v

/-- Every graph ball is bounded uniformly over almost every source time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_uniform_ball {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (R : ℝ)
    (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d, ∀ v : d.V,
        ‖v‖ ≤ R → ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤ M := by
  obtain ⟨K, hK, hk⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_uniform_growth d epsilon he
  refine ⟨K * (1 + R ^ (p.val - 1)), by positivity, ?_⟩
  filter_upwards [hk] with t ht
  intro ht' v hv
  have hp := Real.rpow_le_rpow (norm_nonneg v) hv (sub_nonneg.mpr p.one_lt.le)
  exact (ht ht' v).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hp) hK)

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerContinuousIntegralGoodTime {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : V → ℝ → W)
    (Good : ℝ → Prop) (A : ∀ t, Good t → V → W)
    (hgood : ∀ᵐ t ∂μ, Good t)
    (hsm : ∀ v, AEStronglyMeasurable (f v) μ)
    (hrep : ∀ v, ∀ᵐ t ∂μ, ∀ ht : Good t, A t ht v = f v t)
    (hcont : ∀ t ht, Continuous (A t ht))
    (hbound : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ,
      ∀ᵐ t ∂μ, ∀ ht : Good t, ∀ v, ‖v‖ ≤ R → ‖A t ht v‖ ≤ M) :
    Continuous (fun v => ∫ t, f v t ∂μ) := by
  apply continuous_iff_seqContinuous.mpr
  intro vs v hvs
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto vs hvs).subset_closedBall 0
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hv : ∀ j, ‖vs j‖ ≤ R' := by
    intro j
    have hj := hR (Set.mem_range_self j)
    rw [Metric.mem_closedBall, dist_zero_right] at hj
    exact hj.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hbound R' hR'
  have hrepAll : ∀ᵐ t ∂μ, ∀ j, ∀ ht : Good t,
      A t ht (vs j) = f (vs j) t :=
    ae_all_iff.mpr fun j => hrep (vs j)
  have hdom : ∀ j, ∀ᵐ t ∂μ, ‖f (vs j) t‖ ≤ (fun _ => M) t := by
    intro j
    filter_upwards [hM, hgood, hrep (vs j)] with t hb hg hr
    rw [← hr hg]
    exact hb hg (vs j) (hv j)
  have hlim : ∀ᵐ t ∂μ,
      Tendsto (fun j => f (vs j) t) atTop (𝓝 (f v t)) := by
    filter_upwards [hrepAll, hrep v, hgood] with t hr hr0 hg
    have hh : (fun j => f (vs j) t) = fun j => A t hg (vs j) :=
      funext fun j => (hr j hg).symm
    rw [hh, ← hr0 hg]
    exact ((hcont t hg).tendsto v).comp hvs
  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun j => hsm (vs j)) (integrable_const M) hdom hlim

/-- The graph-space dominated-convergence argument for an Euler cell average.
The common good-time operator supplies continuity, while the bound is uniform
on each graph ball over almost every time in the cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_continuous_of_good_time {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N)
    (f : d.V → ℝ → StrongDual ℝ d.V)
    (hgood : ∀ᵐ t ∂(PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k),
      t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d)
    (hsm : ∀ v, AEStronglyMeasurable (f v)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)))
    (hrep : ∀ v, ∀ᵐ t ∂(PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k),
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v = f v t)
    (hbound : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ,
      ∀ᵐ t ∂(PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k),
        ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d, ∀ v, ‖v‖ ≤ R →
          ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤ M) :
    Continuous (fun v => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (f v) k) := by
  let μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  letI : IsFiniteMeasure μ := inferInstance
  letI : NormedAddCommGroup d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedSpace ℝ d.V :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
  have hcont : Continuous (fun v =>
      @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance μ (f v)) :=
    @PParabolic.Existence.Internal.Existence.Rothe.eulerContinuousIntegralGoodTime d.V (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d) (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d)
    μ inferInstance f
    (fun t => t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d)
    (fun t ht v => PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v)
    hgood hsm hrep
    (fun t ht => PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_continuous d epsilon he t ht) hbound
  change Continuous (fun v => (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹ •
      @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d)
        (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d) inferInstance μ (f v))
  have hscalar : Continuous (fun _ : d.V => (PParabolic.Existence.Internal.Existence.Rothe.eulerTau d N hN)⁻¹) := continuous_const
  exact hscalar.smul hcont

/-- The abstract Euler cell average is continuous, using the structural
growth bound on graph balls and dominated convergence on the time cell. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N)
    (f : d.V → ℝ → StrongDual ℝ d.V)
    (hgood : ∀ᵐ t ∂(PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k),
      t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d)
    (hsm : ∀ v, AEStronglyMeasurable (f v)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k)))
    (hrep : ∀ v, ∀ᵐ t ∂(PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k),
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v = f v t) :
    Continuous (fun v => PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage d N hN (f v) k) := by
  apply PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage_continuous_of_good_time d epsilon he N hN k f hgood hsm hrep
  intro R hR
  obtain ⟨M, hM, hMtime⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_uniform_ball d epsilon he R hR
  refine ⟨M, ?_⟩
  filter_upwards [ae_restrict_of_ae
    (s := PParabolic.Existence.Internal.Existence.Rothe.eulerCell d N hN k) hMtime] with t ht hg v hv
  exact ht hg v hv

end Wiener.Existence.Rothe
end
