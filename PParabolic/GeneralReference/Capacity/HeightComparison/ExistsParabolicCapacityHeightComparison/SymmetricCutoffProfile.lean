/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
import PParabolic.GeneralReference.Balayage
import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Continuation.BalayageOrder
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.SymmetricProfiles
import PParabolic.FunctionSpaces.TimeDependent.ZeroTraceConvolution
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSymmetricAdmissibility
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! Proof of the fixed finite-box, two-height symmetric cutoff profile for the capacity comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

/-- Multiplication by a smooth time cutoff converts a jointly continuous section derivative into the weak time identity on a measurable spatial carrier. -/
private theorem continuous_source_time_parts {n : ℕ}
    (D : Set (Space n)) (hD : MeasurableSet D) (a c : ℝ) (hac : a < c)
    (f g : Space n × ℝ → ℝ)
    (hg : ContinuousOn g (D ×ˢ univ))
    (hder : ∀ x ∈ D, ∀ t, HasDerivAt (fun s => f (x,s)) (g (x,t)) t)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (φ : Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D ×ˢ Ioo a c) :
    let Q := D ×ˢ Ioo a c
    let F := fun z : Space n × ℝ => θ z.2 * f z
    let L := fun z : Space n × ℝ => deriv θ z.2 * f z + θ z.2 * g z
    MemLp F 2 (volume.restrict Q) → MemLp L 2 (volume.restrict Q) →
      (∫ z in Q, F z * Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
        -(∫ z in Q, L z * φ z) := by
  dsimp only
  let Q := D ×ˢ Ioo a c
  let F := fun z : Space n × ℝ => θ z.2 * f z
  let L := fun z : Space n × ℝ => deriv θ z.2 * f z + θ z.2 * g z
  intro hF hL
  have hφ2 : MemLp φ 2 (volume.restrict Q) :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hcφ).restrict Q
  have hφt2 : MemLp (Equation.LocalEnergy.Weak.testTimeDerivative φ) 2
      (volume.restrict Q) :=
    (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hcφ 2 volume).restrict Q
  have hI1 : Integrable
      (fun z => F z * Equation.LocalEnergy.Weak.testTimeDerivative φ z)
      (volume.restrict Q) := hF.integrable_mul hφt2
  have hI2 : Integrable (fun z => L z * φ z) (volume.restrict Q) :=
    hL.integrable_mul hφ2
  have hmeasure : volume.restrict Q =
      (volume.restrict D).prod (volume.restrict (Ioo a c)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hmeasure] at hI1 hI2 ⊢
  rw [integral_prod _ hI1, integral_prod _ hI2, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  have hmap : Continuous (fun t : ℝ => (x,t)) :=
    continuous_const.prodMk continuous_id
  have hmaps : MapsTo (fun t : ℝ => (x,t)) univ (D ×ˢ univ) :=
    fun t _ => ⟨hx, mem_univ t⟩
  have hgcont : Continuous (fun t => g (x,t)) :=
    continuousOn_univ.mp (hg.comp hmap.continuousOn hmaps)
  have hfdiff : Differentiable ℝ (fun t => f (x,t)) :=
    fun t => (hder x hx t).differentiableAt
  have hdeq : deriv (fun t => f (x,t)) = fun t => g (x,t) := by
    funext t
    exact (hder x hx t).deriv
  have hfC1 : ContDiff ℝ 1 (fun t => f (x,t)) :=
    contDiff_one_iff_deriv.mpr ⟨hfdiff, hdeq ▸ hgcont⟩
  have hφx : ContDiff ℝ (⊤ : ℕ∞) (fun t => φ (x,t)) :=
    hφ.comp (contDiff_const.prodMk contDiff_id)
  have hsφx : tsupport (fun t => φ (x,t)) ⊆ Ioo a c := by
    have hsub : tsupport (fun t => φ (x,t)) ⊆
        (fun t => (x,t)) ⁻¹' tsupport φ := by
      apply closure_minimal _ (isClosed_closure.preimage hmap)
      intro t ht
      exact subset_tsupport φ ht
    exact fun t ht => (hsφ (hsub ht)).2
  have hφa : φ (x,a) = 0 := by
    have h : (fun t => φ (x,t)) a = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun t : ℝ => φ (x,t))
        (fun ha => (hsφx ha).1.false)
    exact h
  have hφc : φ (x,c) = 0 := by
    have h : (fun t => φ (x,t)) c = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun t : ℝ => φ (x,t))
        (fun hc => (hsφx hc).2.false)
    exact h
  have hF1 : ContDiff ℝ 1 (fun t => θ t * f (x,t)) :=
    (hθ.of_le (by norm_num)).mul hfC1
  have hφ1 : ContDiff ℝ 1 (fun t => φ (x,t)) := hφx.of_le (by norm_num)
  have hFAC : AbsolutelyContinuousOnInterval (fun t => θ t * f (x,t)) a c :=
    hF1.contDiffOn.absolutelyContinuousOnInterval
  have hφAC : AbsolutelyContinuousOnInterval (fun t => φ (x,t)) a c :=
    hφ1.contDiffOn.absolutelyContinuousOnInterval
  have hp := hFAC.integral_mul_deriv_eq_deriv_mul hφAC
  rw [hφa, hφc, mul_zero, mul_zero, sub_self, zero_sub] at hp
  rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo] at hp
  have hFder (t : ℝ) : deriv (fun t => θ t * f (x,t)) t =
      deriv θ t * f (x,t) + θ t * g (x,t) :=
    (((hθ.differentiable (by simp) t).hasDerivAt).mul (hder x hx t)).deriv
  simpa only [F, L, Pi.neg_apply, hFder,
    Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section hφ x] using hp

/-- The double-convolution bounds extend to an arbitrary reference domain. -/
private theorem actual_symmetric_double_bounds {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1) :
    ∀ x ∈ d.domain.carrier, ∀ t : ℝ,
      0 ≤ (∫ v : ℝ,
        (∫ u : ℝ,
          (if d.bottom < u then PParabolic.GeneralReference.compactBalayageToReal p d (x,u) else 0) * κ (v-u)) * κ (t-v)) ∧
      (∫ v : ℝ,
        (∫ u : ℝ,
          (if d.bottom < u then PParabolic.GeneralReference.compactBalayageToReal p d (x,u) else 0) * κ (v-u)) * κ (t-v)) ≤ d.height ∧
      |∫ v : ℝ,
        (∫ u : ℝ,
          (if d.bottom < u then PParabolic.GeneralReference.compactBalayageToReal p d (x,u) else 0) * κ (v-u)) * deriv κ (t-v)| ≤
        d.height * ∫ u, |deriv κ u| := by
  classical
  intro x hx t
  let U := GeneralReference.continuation d.domain d.bottom
  let P := PParabolic.GeneralReference.compactBalayageToReal p d
  obtain ⟨u₀, hu₀, _hsuper, _hweak, hnonneg, hupper, _hzero, _hstrip, _hoff⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom (GeneralReference.compactObstacle d)
  have hψbound : ∀ z, (GeneralReference.compactObstacle d).function z ≤ d.height := by
    intro z
    by_cases hz : z ∈ d.compactSet
    · simp [GeneralReference.compactObstacle, hz]
    · simp [GeneralReference.compactObstacle, hz, d.height_pos.le]
  have hpotUpper := hupper d.height hψbound
  have hpot (z : Space n × ℝ) (hz : z ∈ U) : P z = u₀ z := by
    have h := congrArg EReal.toReal (hu₀ ⟨z,hz⟩).symm
    simpa [P, PParabolic.GeneralReference.compactBalayageToReal, U, hz] using h
  have hpotBounds (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ P z ∧ P z ≤ d.height := by
    rw [hpot z hz]
    exact ⟨hnonneg z hz, hpotUpper z hz⟩
  let f : ℝ → ℝ := (Ioi d.bottom).indicator (fun r => P (x,r))
  have hfmeas : AEStronglyMeasurable f volume := by
    simpa [f, P, U, PParabolic.GeneralReference.compactBalayageToReal, GeneralReference.continuation] using
      PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.actual_zero_extended_section_measurable
        hn p hp d x hx
  have hfb (r : ℝ) : |f r| ≤ d.height := by
    by_cases hr : d.bottom < r
    · have hb := hpotBounds (x,r) ⟨hx,hr⟩
      rw [show f r = P (x,r) from indicator_of_mem hr _]
      rw [abs_of_nonneg hb.1]
      exact hb.2
    · rw [show f r = 0 from indicator_of_notMem (by simpa [mem_Ioi] using hr) _, abs_zero]
      exact d.height_pos.le
  have hftop : MemLp f ∞ volume :=
    memLp_top_of_bound hfmeas d.height (Eventually.of_forall fun r => by
      simpa only [Real.norm_eq_abs] using hfb r)
  have hfloc : LocallyIntegrable f volume := hftop.locallyIntegrable Fact.out
  have hkabs : (∫ r : ℝ, |κ r|) = 1 := by
    simp_rw [abs_of_nonneg (hκnonneg _)]
    exact hκmass
  let Cκ : ℝ → ℝ := fun v => ∫ r : ℝ, f r * κ (v-r)
  have hCcont : Continuous Cκ := by
    exact (hcκ.contDiff_convolution_right (lsmul ℝ ℝ) hfloc hκ).continuous
  have hCbounds (v : ℝ) : |Cκ v| ≤ d.height := by
    have h := PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound
      f κ hfloc hκ.continuous hcκ d.height hfb v
    simpa only [Cκ, hkabs, mul_one] using h
  have hCnonneg (v : ℝ) : 0 ≤ Cκ v := by
    apply integral_nonneg
    intro r
    exact mul_nonneg (by
      by_cases hr : d.bottom < r
      · rw [show f r = P (x,r) from indicator_of_mem hr _]
        exact (hpotBounds (x,r) ⟨hx,hr⟩).1
      · rw [show f r = 0 from indicator_of_notMem (by simpa [mem_Ioi] using hr) _]
        ) (hκnonneg _)
  have hVb := PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound
    Cκ κ hCcont.locallyIntegrable hκ.continuous hcκ d.height hCbounds t
  have hJb := PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound
    Cκ (deriv κ) hCcont.locallyIntegrable (hκ.continuous_deriv (by norm_num))
      hcκ.deriv d.height hCbounds t
  have hVnonneg : 0 ≤ ∫ v : ℝ, Cκ v * κ (t-v) := by
    apply integral_nonneg
    intro v
    exact mul_nonneg (hCnonneg v) (hκnonneg _)
  have hVbound : |∫ v : ℝ, Cκ v * κ (t-v)| ≤ d.height := by
    simpa only [hkabs, mul_one] using hVb
  have hJbound : |∫ v : ℝ, Cκ v * deriv κ (t-v)| ≤
      d.height * ∫ v : ℝ, |deriv κ v| := hJb
  constructor
  · simpa only [P, PParabolic.GeneralReference.compactBalayageToReal, Cκ, f, Set.indicator_apply,
      mem_Ioi] using hVnonneg
  constructor
  · exact (abs_le.mp hVbound).2
  · simpa only [P, PParabolic.GeneralReference.compactBalayageToReal, Cκ, f, Set.indicator_apply,
      mem_Ioi] using hJbound

/-- For the supplied raw potential profile, symmetric time kernel and compact cutoff, construct
the smoothed value and gradient and identify the time derivative of the cutoff value on the slab. -/
theorem symmetric_cutoff_profile {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j)))
    (ε : ℝ) (hε : 0 < ε) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκeven : ∀ t, κ (-t) = κ t) (hκnonneg : ∀ t, 0 ≤ κ t)
    (hκmass : ∫ t, κ t = 1) (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (H : Space n × ℝ → HilbertVec n)
    (f : ℝ → FunctionSpaces.DirichletSpace hn p d.domain.geometry.1
      d.domain.geometry.2.2.1)
    (hraw : IsWeakSupersolutionWith p
      (GeneralReference.continuation d.domain d.bottom)
      (PParabolic.GeneralReference.compactBalayageToReal p d) H)
    (hEnergy : Integrable (fun z => ‖H z‖ ^ p.val)
      (volume.restrict (GeneralReference.continuation d.domain d.bottom)))
    (hf : MemLp f p.q volume)
    (hprofile : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      (((f t).scalarLp : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure d.domain.carrier]
          (fun x => PParabolic.GeneralReference.compactBalayageToReal p d (x,t))) ∧
      (((f t).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure d.domain.carrier] fun x => H (x,t)))
    (a c : ℝ) (hba : d.bottom < a) (hac : a < c)
    (hKQ : d.compactSet ⊆ d.domain.carrier ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a c) :
    let D := d.domain.carrier
    let Q := D ×ˢ Ioo a c
    let X := (volume.restrict D).prod volume
    let P : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p d
    let E : Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let E_H : Space n × ℝ → HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
    let V_k : Space n × ℝ → ℝ := fun z =>
      ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • E (z.1,u))
    let J_k : Space n × ℝ → ℝ := fun z =>
      ∫ v : ℝ, (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
    let A_k : Space n × ℝ → HilbertVec n := fun z =>
      ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • E_H (z.1,u))
    let F_θ : Space n × ℝ → ℝ := fun z => θ z.2 * V_k z
    let G_θ : Space n × ℝ → HilbertVec n := fun z => θ z.2 • A_k z
    let L_θ : Space n × ℝ → ℝ := fun z => deriv θ z.2 * V_k z + θ z.2 * J_k z
    MemLp E p.q X ∧ MemLp E_H p.q X ∧ MemLp V_k p.q X ∧ MemLp A_k p.q X ∧
    (∀ t : ℝ, ∃ W : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1,
      ((W.val.fst : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D]
        fun x => V_k (x,t)) ∧
      ((W.val.snd : Space n → HilbertVec n) =ᵐ[FunctionSpaces.spatialMeasure D]
        fun x => A_k (x,t)) ∧
      FunctionSpaces.HasWeakGradientOn D (fun x => V_k (x,t))
        (fun x i => (A_k (x,t)) i)) ∧
    (∀ z, z.1 ∈ D → 0 ≤ V_k z ∧ V_k z ≤ d.height) ∧
    (∀ z, z.1 ∈ D → |J_k z| ≤ d.height * ∫ u, |deriv κ u|) ∧
    ContinuousOn F_θ (D ×ˢ univ) ∧ ContinuousOn L_θ (D ×ˢ univ) ∧
    MemLp F_θ p.q (volume.restrict Q) ∧
    MemLp G_θ p.q (volume.restrict Q) ∧
    MemLp L_θ 2 (volume.restrict Q) ∧
    MemLp L_θ p.q (volume.restrict Q) ∧
    (∀ x ∈ D, ∀ t : ℝ, HasDerivAt (fun r => F_θ (x,r)) (L_θ (x,t)) t) ∧
    (∃ α β : ℝ, a < α ∧ α < β ∧ β < c ∧
      (∀ x ∈ D, ∀ t, t ∉ Icc α β →
        F_θ (x,t) = 0 ∧ G_θ (x,t) = 0 ∧ L_θ (x,t) = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a c),
        ∃ w : FunctionSpaces.W10pFunction D p.q,
          (fun x => F_θ (x,t)) =ᵐ[volume.restrict D]
            w.toW1pFunction.toFun ∧
          (fun x => G_θ (x,t)) =ᵐ[volume.restrict D]
            fun x => HilbertVec.ofVec (w.toW1pFunction.grad x)) ∧
      (∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Q →
        (∫ z in Q, F_θ z * Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
          -(∫ z in Q, L_θ z * φ z))) := by
  classical
  dsimp only
  let D := d.domain.carrier
  let U := GeneralReference.continuation d.domain d.bottom
  let Q : Set (Space n × ℝ) := D ×ˢ Ioo a c
  let X : Measure (Space n × ℝ) := (volume.restrict D).prod volume
  let P : Space n × ℝ → ℝ := PParabolic.GeneralReference.compactBalayageToReal p d
  let E : Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let E_H : Space n × ℝ → HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let V_k : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • E (z.1,u))
  let J_k : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
  let A_k : Space n × ℝ → HilbertVec n := fun z =>
    ∫ v : ℝ, κ (z.2-v) • (∫ u : ℝ, κ (v-u) • E_H (z.1,u))
  let F_θ : Space n × ℝ → ℝ := fun z => θ z.2 * V_k z
  let G_θ : Space n × ℝ → HilbertVec n := fun z => θ z.2 • A_k z
  let L_θ : Space n × ℝ → ℝ := fun z => deriv θ z.2 * V_k z + θ z.2 * J_k z
  let Eclass := FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
    (hn := hn) (p := p) (ho := d.domain.geometry.1)
    (hb := d.domain.geometry.2.2.1)
  let w : ℝ → FunctionSpaces.ZeroTraceClass p d.domain.geometry.1 :=
    fun t => Eclass (f t)
  have hwfull : MemLp w p.q volume := Eclass.toContinuousLinearMap.comp_memLp' hf
  have hw : MemLp w p.q (volume.restrict (Ioi d.bottom)) :=
    hwfull.mono_measure Measure.restrict_le_self
  have hwval : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ((w t).val.fst : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => P (x,t) := by
    filter_upwards [hprofile] with t ht
    simpa [w, Eclass, FunctionSpaces.DirichletSpace.scalarLp] using ht.1
  have hwgrad : ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ((w t).val.snd : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => H (x,t) := by
    filter_upwards [hprofile] with t ht
    simpa [w, Eclass, FunctionSpaces.DirichletSpace.gradientLp] using ht.2
  have hkernel := PParabolic.FunctionSpaces.Evolution.symmetric_kernel_zeroTrace_profile p
    d.domain.geometry.1 d.domain.geometry.2.2.1 d.bottom P H hraw hEnergy
    w hw hwval hwgrad κ hκ hcκ hκnonneg hκmass
  rcases hkernel with ⟨hEP, hEH, hV1, hG1, hVV, hGG, hW⟩
  have hEglobal : MemLp E p.q X := by
    simpa [E, X, P] using hEP
  have hEHglobal : MemLp E_H p.q X := by
    simpa [E_H, X] using hEH
  have hVglobal : MemLp V_k p.q X := by
    simpa [V_k, E, X, P, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hVV
  have hAglobal : MemLp A_k p.q X := by
    simpa [A_k, E_H, X, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hGG
  have hWprofile : ∀ t : ℝ, ∃ W : FunctionSpaces.ZeroTraceClass p d.domain.geometry.1,
      ((W.val.fst : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => V_k (x,t)) ∧
      ((W.val.snd : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D] fun x => A_k (x,t)) ∧
      FunctionSpaces.HasWeakGradientOn D (fun x => V_k (x,t))
        (fun x i => (A_k (x,t)) i) := by
    intro t
    simpa [V_k, A_k, E, E_H, P, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hW t
  have _hKQ := hKQ
  have _heven := hκeven
  have hQU : Q ⊆ U := by
    intro z hz
    exact ⟨hz.1, hba.trans hz.2.1⟩
  have _hKinside : d.compactSet ⊆ Q := hKQ
  let Vpoint : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, (∫ u : ℝ, E (z.1,u) * κ (v-u)) * κ (z.2-v)
  let Jpoint : Space n × ℝ → ℝ := fun z =>
    ∫ v : ℝ, (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
  have hVkEq (z : Space n × ℝ) : V_k z = Vpoint z := by
    dsimp [V_k, Vpoint]
    apply integral_congr_ae
    filter_upwards with v
    have hi : (∫ u : ℝ, κ (v-u) * E (z.1,u)) =
        ∫ u : ℝ, E (z.1,u) * κ (v-u) := by
      apply integral_congr_ae
      filter_upwards with u
      ring
    rw [hi]
    ring
  have hbounds := actual_symmetric_double_bounds hn p hp d κ
    hκ hcκ hκnonneg hκmass
  have hVkBounds : ∀ z, z.1 ∈ D → 0 ≤ V_k z ∧ V_k z ≤ d.height := by
    intro z hz
    have hb := hbounds z.1 hz z.2
    rw [hVkEq z]
    constructor
    · simpa [Vpoint, E, P, PParabolic.GeneralReference.compactBalayageToReal] using hb.1
    · simpa [Vpoint, E, P, PParabolic.GeneralReference.compactBalayageToReal] using hb.2.1
  have hJBounds : ∀ z, z.1 ∈ D →
      |J_k z| ≤ d.height * ∫ u : ℝ, |deriv κ u| := by
    intro z hz
    simpa [J_k, E, P] using (hbounds z.1 hz z.2).2.2
  have hcont := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.actual_symmetric_double_convolution_continuous
    hn p hp d lo hi s T hInterior hst hK ε hε κ hκ hcκ hκsupp
  rcases hcont with ⟨hVpointCont, hJpointCont⟩
  have hVkCont : ContinuousOn V_k (D ×ˢ univ) := by
    apply (hVpointCont.congr ?_)
    intro z hz
    exact hVkEq z
  have hJCont : ContinuousOn J_k (D ×ˢ univ) := by
    simpa [J_k, Jpoint, E, P, PParabolic.GeneralReference.compactBalayageToReal] using hJpointCont
  have hderivExport := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.actual_symmetric_double_time_derivative
    hn p hp d κ hκ hcκ
  have hVderiv : ∀ x ∈ D, ∀ t,
      HasDerivAt (fun r => V_k (x,r)) (J_k (x,t)) t := by
    intro x hx t
    have hrawder := hderivExport x hx t
    have heqfun : (fun r => V_k (x,r)) =
        (fun r => ∫ v : ℝ,
          (∫ u : ℝ, E (x,u) * κ (v-u)) * κ (r-v)) := by
      funext r
      exact hVkEq (x,r)
    rw [heqfun]
    simpa [J_k, E, P, PParabolic.GeneralReference.compactBalayageToReal] using hrawder
  have hDopen : IsOpen D := d.domain.geometry.1
  have hQopen : IsOpen Q := hDopen.prod isOpen_Ioo
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  have hQbounded : Bornology.IsBounded Q :=
    d.domain.geometry.2.2.1.prod (Metric.isBounded_Ioo a c)
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hQprod : volume.restrict Q =
      (volume.restrict D).prod (volume.restrict (Ioo a c)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hQle : volume.restrict Q ≤ X := by
    rw [hQprod]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hVq : MemLp V_k p.q (volume.restrict Q) :=
    hVglobal.mono_measure hQle
  have hAq : MemLp A_k p.q (volume.restrict Q) :=
    hAglobal.mono_measure hQle
  obtain ⟨C, hC⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hcθ.norm
  obtain ⟨C', hC'⟩ :=
    (hθ.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport
      hcθ.deriv.norm
  let Kθ := max C 0
  let Kθ' := max C' 0
  have hKθ0 : 0 ≤ Kθ := le_max_right _ _
  have hKθ'0 : 0 ≤ Kθ' := le_max_right _ _
  have hθbound (t : ℝ) : ‖θ t‖ ≤ Kθ :=
    (hC (Set.mem_range_self t)).trans (le_max_left _ _)
  have hθ'derivbound (t : ℝ) : ‖deriv θ t‖ ≤ Kθ' :=
    (hC' (Set.mem_range_self t)).trans (le_max_left _ _)
  have hθtop : MemLp (fun z : Space n × ℝ => θ z.2) ∞
      (volume.restrict Q) :=
    memLp_top_of_bound (hθ.continuous.comp continuous_snd).aestronglyMeasurable
      Kθ (Eventually.of_forall fun z => hθbound z.2)
  let : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hFq : MemLp F_θ p.q (volume.restrict Q) := by
    change MemLp (fun z => θ z.2 • V_k z) p.q (volume.restrict Q)
    exact MemLp.smul (p := ∞) (q := p.q) (r := p.q) hVq hθtop
  have hGq : MemLp G_θ p.q (volume.restrict Q) := by
    exact MemLp.smul (p := ∞) (q := p.q) (r := p.q) hAq hθtop
  let Lκ : ℝ := ∫ u : ℝ, |deriv κ u|
  let MF : ℝ := Kθ * d.height
  let ML : ℝ := Kθ' * d.height + Kθ * (d.height * Lκ)
  have hMF0 : 0 ≤ MF := mul_nonneg hKθ0 d.height_pos.le
  have hML0 : 0 ≤ ML := add_nonneg
    (mul_nonneg hKθ'0 d.height_pos.le)
    (mul_nonneg hKθ0 (mul_nonneg d.height_pos.le (integral_nonneg fun _ => abs_nonneg _)))
  have hVabs (z : Space n × ℝ) (hz : z ∈ Q) : |V_k z| ≤ d.height := by
    have hv := hVkBounds z hz.1
    rw [abs_of_nonneg hv.1]
    exact hv.2
  have hFbound (z : Space n × ℝ) (hz : z ∈ Q) : |F_θ z| ≤ MF := by
    change |θ z.2 * V_k z| ≤ Kθ * d.height
    rw [abs_mul]
    have hθabs : |θ z.2| ≤ Kθ := by
      simpa only [Real.norm_eq_abs] using hθbound z.2
    exact mul_le_mul hθabs (hVabs z hz) (abs_nonneg _) hKθ0
  have hLbound (z : Space n × ℝ) (hz : z ∈ Q) : |L_θ z| ≤ ML := by
    have hv := hVabs z hz
    have hj := hJBounds z hz.1
    have hθ'abs : |deriv θ z.2| ≤ Kθ' := by
      simpa only [Real.norm_eq_abs] using hθ'derivbound z.2
    have hθabs : |θ z.2| ≤ Kθ := by
      simpa only [Real.norm_eq_abs] using hθbound z.2
    calc
      |L_θ z| ≤ |deriv θ z.2| * |V_k z| + |θ z.2| * |J_k z| := by
        change |deriv θ z.2 * V_k z + θ z.2 * J_k z| ≤ _
        simpa only [abs_mul] using abs_add_le (deriv θ z.2 * V_k z)
          (θ z.2 * J_k z)
      _ ≤ ML := by
        change |deriv θ z.2| * |V_k z| + |θ z.2| * |J_k z| ≤
          Kθ' * d.height + Kθ * (d.height * Lκ)
        apply add_le_add
        · exact mul_le_mul hθ'abs hv (abs_nonneg _) hKθ'0
        · exact mul_le_mul hθabs (by simpa [Lκ] using hj) (abs_nonneg _) hKθ0
  have hQsubset : Q ⊆ D ×ˢ univ := by
    intro z hz
    exact ⟨hz.1, mem_univ z.2⟩
  have hθcont : ContinuousOn (fun z : Space n × ℝ => θ z.2) (D ×ˢ univ) :=
    (hθ.continuous.comp continuous_snd).continuousOn
  have hθ'cont : ContinuousOn (fun z : Space n × ℝ => deriv θ z.2) (D ×ˢ univ) :=
    ((hθ.continuous_deriv (by norm_num)).comp continuous_snd).continuousOn
  have hFcont : ContinuousOn F_θ (D ×ˢ univ) := by
    exact hθcont.mul hVkCont
  have hLcont : ContinuousOn L_θ (D ×ˢ univ) := by
    exact (hθ'cont.mul hVkCont).add (hθcont.mul hJCont)
  have hF2 : MemLp F_θ 2 (volume.restrict Q) :=
    MemLp.of_bound ((hFcont.mono hQsubset).aestronglyMeasurable hQmeas) MF
      ((ae_restrict_mem hQmeas).mono fun z hz => by
        simpa only [Real.norm_eq_abs] using hFbound z hz)
  have hL2 : MemLp L_θ 2 (volume.restrict Q) :=
    MemLp.of_bound ((hLcont.mono hQsubset).aestronglyMeasurable hQmeas) ML
      ((ae_restrict_mem hQmeas).mono fun z hz => by
        simpa only [Real.norm_eq_abs] using hLbound z hz)
  have hLpL : MemLp L_θ p.q (volume.restrict Q) :=
    MemLp.of_bound ((hLcont.mono hQsubset).aestronglyMeasurable hQmeas) ML
      ((ae_restrict_mem hQmeas).mono fun z hz => by
        simpa only [Real.norm_eq_abs] using hLbound z hz)
  have hFderiv : ∀ x ∈ D, ∀ t : ℝ,
      HasDerivAt (fun r => F_θ (x,r)) (L_θ (x,t)) t := by
    intro x hx t
    have hθd : HasDerivAt θ (deriv θ t) t :=
      ((hθ.differentiable (by simp) t).hasDerivAt)
    have hprod := hθd.mul (hVderiv x hx t)
    change HasDerivAt (θ * fun r => V_k (x,r))
      (deriv θ t * V_k (x,t) + θ t * J_k (x,t)) t
    exact hprod
  have htime : ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z in Q, F_θ z * Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
        -(∫ z in Q, L_θ z * φ z) := by
    intro φ hφ hcφ hsφ
    simpa [F_θ, L_θ] using
      continuous_source_time_parts D hDopen.measurableSet a c hac
        V_k J_k hJCont hVderiv θ hθ φ hφ hcφ hsφ hF2 hL2
  have hcutoff :=
    PParabolic.Capacity.Internal.Necessity.cutoff_exists_interior_time_support
      (n := n) a c hac θ hcθ hsθ (fun _ : Space n × ℝ => (1 : ℝ))
  rcases hcutoff with ⟨α, β, haα, hαβ, hβc, hθoutside⟩
  have hθzero : ∀ t, t ∉ Icc α β → θ t = 0 := by
    intro t ht
    have h := hθoutside (0,t) ht
    simpa only [mul_one] using h
  have hθsupport : tsupport θ ⊆ Icc α β := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hnot
    exact (Function.mem_support.mp ht) (hθzero t hnot)
  have hderivsupport : tsupport (deriv θ) ⊆ Icc α β := by
    change tsupport (fun t => fderiv ℝ θ t (1 : ℝ)) ⊆ Icc α β
    exact (tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := θ) (v := (1 : ℝ))).trans
      hθsupport
  have hvanish : ∀ x ∈ D, ∀ t, t ∉ Icc α β →
      F_θ (x,t) = 0 ∧ G_θ (x,t) = 0 ∧ L_θ (x,t) = 0 := by
    intro x hx t ht
    have hθ0 := hθzero t ht
    have hdθ0 : deriv θ t = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => ht (hderivsupport h)
    simp [F_θ, G_θ, L_θ, hθ0, hdθ0]
  have hslices : ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ w : FunctionSpaces.W10pFunction D p.q,
        (fun x => F_θ (x,t)) =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
        (fun x => G_θ (x,t)) =ᵐ[volume.restrict D]
          fun x => HilbertVec.ofVec (w.toW1pFunction.grad x) := by
    filter_upwards with t
    obtain ⟨W, hV, hA, _hgradient⟩ := hWprofile t
    obtain ⟨w, hwval, hwgrad⟩ := (θ t • W).property
    refine ⟨w, ?_, ?_⟩
    · have hsmul := Lp.coeFn_smul (θ t) W.val.fst
      filter_upwards [hsmul, hV, hwval] with x hsmulx hVx hwx
      change (θ t • W.val.fst : Lp ℝ p.q (volume.restrict D)) x = _ at hwx
      rw [hsmulx, Pi.smul_apply, hVx, smul_eq_mul] at hwx
      exact hwx
    · have hsmul := Lp.coeFn_smul (θ t) W.val.snd
      filter_upwards [hsmul, hA, hwgrad] with x hsmulx hAx hwx
      change (θ t • W.val.snd : Lp (HilbertVec n) p.q (volume.restrict D)) x = _ at hwx
      rw [hsmulx, Pi.smul_apply, hAx] at hwx
      exact hwx
  refine ⟨hEglobal, hEHglobal, hVglobal, hAglobal, hWprofile, hVkBounds,
    hJBounds, hFcont, hLcont, hFq, hGq, hL2, hLpL, hFderiv,
    ⟨α, β, haα, hαβ, hβc, hvanish, hslices, htime⟩⟩

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
