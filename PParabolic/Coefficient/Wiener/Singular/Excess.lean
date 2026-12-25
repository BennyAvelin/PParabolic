/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.Equation.Weak.TruncatedEnergySteps
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import all PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceKernel
import all PParabolic.FunctionSpaces.Sobolev.Restriction.SobolevRestriction
import all PParabolic.Regularity.Coefficient.Harnack.Tests
import PParabolic.Equation.Weak.Testing.CappedComparison
import PParabolic.Coefficient.Equation.ZeroExtension
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyCore
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Graph
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Coefficient.Equation.Evolution
import PParabolic.Coefficient.Regularity.LocalEstimates
import PParabolic.Coefficient.Regularity.FamilyModulus
public import PParabolic.Capacity.Coefficient.Reference
public import PParabolic.Coefficient.Wiener.Singular.Definitions

/-! The singular excess level and comparison traces. -/

public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology
open PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open PParabolic.FunctionSpaces (DirichletSpace ValueLp spatialMeasure smoothSpatialGradient)
open PParabolic.FunctionSpaces.Evolution (Time ClosedTime HPath DirichletDual timeMeasure)
open PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial
open PParabolic.Equation.Internal.LocalEnergy.Weak.Trace

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- For a structural weak solution with nonnegative source in dimension at least two and the
singular Wiener range, express the level increment above the nonnegative base level in terms of
the initial slice excess (`s:level-increment`). -/
theorem level_increment (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (C : ℝ) (hCpos : 0 < C)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (t₀ H : ℝ) (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) u G f)
    (henergy : HasEnergyOn p (euclideanBall (n := n) R) t₀ (t₀ + T) u G)
    (hub : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
      u z ∈ Icc 0 H)
    (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)), 0 ≤ f z)
    (ht : t₀ ≤ t₀ + T) (P : HPath (euclideanBall (n := n) R) t₀ (t₀ + T))
    (hP : ∀ᵐ t ∂timeMeasure t₀ (t₀ + T),
      (fun x => u (x, t.val)) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
        (P.interior t : Space n → ℝ))
    (c : ℝ) (hc : 0 ≤ c) :
    excessLevel n p C R T
        (sliceExcess (euclideanBall (n := n) R) (P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) c) c =
      c + C * (T ^ (-(n : ℝ) / ((n : ℝ) * (p.val - 2) + p.val)) *
        (sliceExcess (euclideanBall (n := n) R) (P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) c) ^
          (p.val / ((n : ℝ) * (p.val - 2) + p.val)) +
        (T / R ^ p.val) ^ (1 / (2 - p.val))) := rfl


variable {p : Exponent} {A : StructureOperator n} {D : Set (Space n)}
  {a b : ℝ} {hn : 2 ≤ n} {ho : IsOpen D} {hb : Bornology.IsBounded D}
  {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}

/-- The source and flux act on the original smooth spatial tests in the tensor identity. -/
private theorem tensor_eq_of_dual {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b) u G f)
    {d : Time a b → DirichletDual hn p ho hb}
    (hdraw : ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p ho hb,
      d t v = (∫ x, f (x, t.val) * v.scalarLp x ∂spatialMeasure D) -
        (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (v.gradientLp x) ∂spatialMeasure D))
    (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo a b) :
    let v := DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ
    (∫ t : Time a b, (∫ x, u (x, t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
      ∂timeMeasure a b) = -(∫ t, d t v * η t.val ∂timeMeasure a b) := by
  dsimp only
  let v := DirichletSpace.ofSupportedSmooth
    (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ
  have hval : (v.scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
    ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ
  have hg : (v.gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D] smoothSpatialGradient ψ :=
    ofSupportedSmooth_gradient_ae ψ hψ hcψ hsψ
  have hr : (∫ t, d t v * η t.val ∂timeMeasure a b) =
      ∫ t : Time a b, ((∫ x, f (x, t.val) * ψ x ∂spatialMeasure D) -
        (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (smoothSpatialGradient ψ x)
          ∂spatialMeasure D)) * η t.val ∂timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [hdraw] with t ht
    rw [ht v,
      integral_congr_ae (hval.mono fun x hx => congrArg (f (x, t.val) * ·) hx),
      integral_congr_ae (hg.mono fun x hx => congrArg (inner ℝ (A (x, t.val) (G (x, t.val)))) hx)]
  change _ = -(∫ t, d t v * η t.val ∂timeMeasure a b)
  rw [hr]
  exact hu.integral_tensor_identity (ν := ν) (Λ := Λ) ψ hψ hcψ hsψ η hη hcη hsη

/-- A compact spatial multiplier yields a closed time path on the original full slab. -/
private theorem exists_cutoff_path {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hp : IsEnergyExponent n p) (hab : a < b)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b) u G f)
    (hE : HasEnergyOn p D a b u G)
    {d : Time a b → DirichletDual hn p ho hb} (hd : MemLp d p.dual.q (timeMeasure a b))
    (hdraw : ∀ᵐ t ∂timeMeasure a b, ∀ v : DirichletSpace hn p ho hb,
      d t v = (∫ x, f (x, t.val) * v.scalarLp x ∂spatialMeasure D) -
        (∫ x, inner ℝ (A (x, t.val) (G (x, t.val))) (v.gradientLp x) ∂spatialMeasure D))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ t ∂timeMeasure a b, ∀ᵐ x ∂spatialMeasure D, |u (x, t.val)| ≤ M)
    (χ : Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D) :
    ∃ P : HPath D a b, ∀ᵐ t ∂timeMeasure a b,
      (P.interior t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => χ x * u (x, t.val) := by
  obtain ⟨w, hw, hraw⟩ := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
    (h := hE) ho hb
  have hrawTime := (ae_restrict_iff_subtype measurableSet_Ioo).mp hraw
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  let C := cutoffMultiplier (p := p) (ho := ho) hn hb χ hχ₁ hcχ hsχ
  let B : DirichletSpace hn p ho hb →L[ℝ] DirichletSpace hn p ho hb :=
    C.comp DirichletSpace.toSobolevContinuousLinearMap
  let adj : DirichletDual hn p ho hb →L[ℝ] DirichletDual hn p ho hb :=
    (ContinuousLinearMap.compL ℝ _ _ ℝ).flip B
  let hp' := (isEnergyExponent_iff n p).mp hp
  let J := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (hn := hn)
    (p := p) (ho := ho) (hb := hb) hp'
  let z : Time a b → DirichletSpace hn p ho hb := fun t => C (w t.val)
  have hwTime := memLp_on_time hw
  have hz : MemLp z p.q (timeMeasure a b) := C.comp_memLp' hwTime
  have hadj : MemLp (fun t => adj (d t)) p.dual.q (timeMeasure a b) := adj.comp_memLp' hd
  have hval : ∀ᵐ t ∂timeMeasure a b, (J (z t) : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => χ x * u (x, t.val) := by
    filter_upwards [hrawTime] with t ht
    exact (DirichletSpace.toValueLp_ae hp' (z t)).trans
      ((cutoffElement_value_ae hn hb χ hχ₁ hcχ hsχ (w t.val)).trans
        (ht.1.mono fun x hx => congrArg (χ x * ·) hx))
  have hwbound : ∀ᵐ t ∂timeMeasure a b, ∀ᵐ x ∂spatialMeasure D, |(w t.val).val.fst x| ≤ M := by
    filter_upwards [hrawTime, hbound] with t ht hMt
    filter_upwards [ht.1, hMt] with x hx hMx
    rw [hx]
    exact hMx
  have hH : MemLp (fun t => J (z t)) ∞ (timeMeasure a b) :=
    memLp_infty_cutoffValue hp' χ hχ₁ hcχ hsχ hwTime hM hwbound
  have hweak := weakIdentity_of_supportedSmooth hp' hH hadj
  have hcompact :
      ∀ (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
      (η : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
      let v := DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ
      (∫ t, inner ℝ (J (z t)) (J v) * deriv η t.val ∂timeMeasure a b) =
        -(∫ t, adj (d t) v * η t.val ∂timeMeasure a b) := by
    intro ψ hψ hcψ hsψ η hη hcη hsη
    let ψ' := χ * ψ
    have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ' := hχ.mul hψ
    have hcψ' : HasCompactSupport ψ' := hcχ.mul_right
    have hsψ' : tsupport ψ' ⊆ D := tsupport_mul_subset_left.trans hsχ
    let v := DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb)
      ψ hψ hcψ hsψ
    let v' := DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb)
      ψ' hψ' hcψ' hsψ'
    have hψv : (v.scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
      ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ
    have hψv' : (v'.scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] ψ' :=
      ofSupportedSmooth_scalar_ae ψ' hψ' hcψ' hsψ'
    have hB : B v = v' := by
      apply DirichletSpace.scalarLp_injective
      apply Lp.ext
      filter_upwards [cutoffElement_value_ae hn hb χ hχ₁ hcχ hsχ
        (DirichletSpace.toSobolevContinuousLinearMap v), hψv, hψv'] with x hx hv hv'
      change (B v).scalarLp x = χ x * v.scalarLp x at hx
      rw [hx, hv, hv']
      rfl
    change (∫ t, inner ℝ (J (z t)) (J v) * deriv η t.val ∂timeMeasure a b) =
      -(∫ t, d t (B v) * η t.val ∂timeMeasure a b)
    rw [hB]
    have hl : (∫ t, inner ℝ (J (z t)) (J v) * deriv η t.val ∂timeMeasure a b) =
        ∫ t, (∫ x, u (x, t.val) * ψ' x ∂spatialMeasure D) * deriv η t.val ∂timeMeasure a b := by
      apply integral_congr_ae
      filter_upwards [hval] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht, (DirichletSpace.toValueLp_ae hp' v).trans hψv] with x hx hv
      change (J v : Space n → ℝ) x = ψ x at hv
      simp only [hx, hv, Real.inner_apply, ψ', Pi.mul_apply]
      ring
    rw [hl]
    exact tensor_eq_of_dual (ν := ν) (Λ := Λ) hu hdraw ψ' hψ' hcψ' hsψ' η hη hcη hsη
  obtain ⟨P, ⟨hP, _, _, _⟩, _⟩ :=
    FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp' hab hz hadj hH
      (hweak hcompact)
  refine ⟨P, ?_⟩
  filter_upwards [hP, hval] with t ht hv
  change J (z t) = P.interior t at ht
  rwa [← ht]

/-- Uniform boundedness makes the spatial tails vanish in the pivot norm. -/
private theorem exists_path_of_cutoff_paths (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hab : a < b) {M : ℝ} (hM : 0 ≤ M)
    (humeas : ∀ᵐ t ∂timeMeasure a b, AEStronglyMeasurable (fun x => u (x, t.val)) (spatialMeasure D))
    (hbound : ∀ᵐ t ∂timeMeasure a b, ∀ᵐ x ∂spatialMeasure D, |u (x, t.val)| ≤ M)
    (hcutoff : ∀ χ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ D → ∃ P : HPath D a b, ∀ᵐ t ∂timeMeasure a b,
        (P.interior t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => χ x * u (x, t.val)) :
    ∃ P : HPath D a b, ∀ᵐ t ∂timeMeasure a b,
      (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ) := by
  classical
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : LocallyCompactSpace D := ho.locallyCompactSpace
  let C := CompactExhaustion.choice D
  let K : ℕ → Set (Space n) := fun j => Subtype.val '' C j
  have hKcompact (j : ℕ) : IsCompact (K j) := (C.isCompact j).image continuous_subtype_val
  have hKD (j : ℕ) : K j ⊆ D := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
  have hKmono : Monotone K := fun _ _ h => image_mono (C.subset h)
  have hKunion : ⋃ j, K j = D := by
    refine le_antisymm (iUnion_subset hKD) ?_
    intro x hx
    obtain ⟨j, hj⟩ := C.exists_mem (⟨x, hx⟩ : D)
    exact mem_iUnion.mpr ⟨j, ⟨⟨x, hx⟩, hj, rfl⟩⟩
  have hex (j : ℕ) := Analysis.Internal.exists_smooth_compact_cutoff (hKcompact j) ho (hKD j)
  choose χ hχ hcχ hsχ hχ01 hχone using hex
  choose Q hQ using fun j => hcutoff (χ j) (hχ j) (hcχ j) (hsχ j)
  let tail : ℕ → ValueLp D := fun j =>
    indicatorConstLp 2 (hKcompact j).isClosed.measurableSet.compl (measure_ne_top μ _) M
  have htail : Tendsto (fun j => ‖tail j‖) atTop (𝓝 0) := by
    have hμ : Tendsto (fun j => μ (K j)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ)
        (fun j => (hKcompact j).isClosed.measurableSet.compl.nullMeasurableSet)
        (fun i j hij => compl_subset_compl.mpr (hKmono hij))
        ⟨0, measure_ne_top μ _⟩
      have hz : μ Dᶜ = 0 := by
        change volume.restrict D Dᶜ = 0
        rw [Measure.restrict_apply ho.measurableSet.compl, compl_inter_self, measure_empty]
      rwa [← compl_iUnion, hKunion, hz] at h
    have hμr : Tendsto (fun j => μ.real (K j)ᶜ) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top μ _).2 hμ
    have hroot := (Real.continuousAt_rpow_const 0 (1 / (2 : ℝ)) (Or.inr (by norm_num))).tendsto.comp hμr
    convert hroot.const_mul ‖M‖ using 1
    · funext j
      dsimp only [tail, Function.comp_apply]
      rw [norm_indicatorConstLp (by norm_num) (by simp)]
      norm_num [μ]
    · rw [Real.zero_rpow (by norm_num : (1 / (2 : ℝ)) ≠ 0), mul_zero]
  have hae : ∀ᵐ t ∂timeMeasure a b, ∃ U : ValueLp D,
      (U : Space n → ℝ) =ᵐ[μ] (fun x => u (x, t.val)) ∧
      ∀ j, dist (Q j (Time.toClosed t)) U ≤ ‖tail j‖ := by
    filter_upwards [humeas, hbound, ae_all_iff.mpr hQ] with t hmeas hMt hQt
    have hU : MemLp (fun x => u (x, t.val)) 2 μ :=
      MemLp.of_bound hmeas M (hMt.mono fun _ hx => by rwa [Real.norm_eq_abs])
    let U := hU.toLp (fun x => u (x, t.val))
    refine ⟨U, hU.coeFn_toLp, fun j => ?_⟩
    rw [dist_eq_norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (Q j (Time.toClosed t)) U, hQt j, hU.coeFn_toLp,
      hMt, indicatorConstLp_coeFn (p := 2) (c := M)
        (hs := (hKcompact j).isClosed.measurableSet.compl) (hμs := measure_ne_top μ _)]
      with x hsub hxQ hxU hxM hxTail
    change (Q j (Time.toClosed t) : Space n → ℝ) x = χ j x * u (x, t.val) at hxQ
    change (tail j : Space n → ℝ) x = _ at hxTail
    rw [hsub]
    change ‖(Q j (Time.toClosed t) : Space n → ℝ) x - U x‖ ≤ ‖tail j x‖
    rw [hxQ, show U x = u (x, t.val) from hxU, hxTail, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hxK : x ∈ K j
    · have hχx : χ j x ∈ ({1} : Set ℝ) := by
        have h := eventually_nhdsSet_iff_forall.mp (hχone j) x hxK
        exact h.self_of_nhds
      rw [Set.mem_singleton_iff.mp hχx, one_mul, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [indicator_of_mem (show x ∈ (K j)ᶜ from hxK), ← sub_one_mul, abs_mul, abs_of_nonneg hM]
      have h01 := hχ01 j x
      have hχabs : |χ j x - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [h01.1], by linarith only [h01.2]⟩
      calc
        |χ j x - 1| * |u (x, t.val)| ≤ 1 * |u (x, t.val)| :=
          mul_le_mul_of_nonneg_right hχabs (abs_nonneg _)
        _ ≤ M := by simpa only [one_mul] using hxM
  -- Pass the almost-everywhere distance bound to the closed time interval.
  have hdense : DenseRange (fun t : Time a b => Time.toClosed t) := by
    change DenseRange (Set.inclusion (Ioo_subset_Icc_self : Ioo a b ⊆ Icc a b))
    rw [denseRange_inclusion_iff, closure_Ioo hab.ne]
  let : (timeMeasure a b).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hdist (i j : ℕ) : dist (Q i) (Q j) ≤ ‖tail i‖ + ‖tail j‖ := by
    apply (ContinuousMap.dist_le (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
    have hclosed : IsClosed {t : ClosedTime a b |
        dist (Q i t) (Q j t) ≤ ‖tail i‖ + ‖tail j‖} :=
      isClosed_le (continuous_dist.comp ((Q i).continuous.prodMk (Q j).continuous)) continuous_const
    have hdistAE : ∀ᵐ t ∂timeMeasure a b,
        dist (Q i (Time.toClosed t)) (Q j (Time.toClosed t)) ≤ ‖tail i‖ + ‖tail j‖ := by
      filter_upwards [hae] with t ht
      obtain ⟨U, _, hU⟩ := ht
      exact (dist_triangle _ U _).trans (add_le_add (hU i) (by rw [dist_comm]; exact hU j))
    have hcont := FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b
    have hpre := hclosed.preimage hcont
    have hall : ∀ t : Time a b, Time.toClosed t ∈ {s : ClosedTime a b |
        dist (Q i s) (Q j s) ≤ ‖tail i‖ + ‖tail j‖} := by
      intro t
      have hsub := closure_minimal
        (show {s : Time a b | dist (Q i (Time.toClosed s)) (Q j (Time.toClosed s)) ≤
          ‖tail i‖ + ‖tail j‖} ⊆ _ from subset_rfl) hpre
      rw [(Measure.dense_of_ae hdistAE).closure_eq] at hsub
      exact hsub (mem_univ t)
    have hsub := closure_minimal (range_subset_iff.mpr hall) hclosed
    intro t
    exact hsub (hdense t)
  have hcauchy : CauchySeq Q := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htail (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun i hi j hj => (hdist i j).trans_lt ?_⟩
    have hi' : ‖tail i‖ < ε / 2 := hN i hi
    have hj' : ‖tail j‖ < ε / 2 := hN j hj
    rw [← add_halves ε]
    exact add_lt_add hi' hj'
  obtain ⟨P, hP⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨P, ?_⟩
  filter_upwards [hae] with t ht
  obtain ⟨U, hU, hdistU⟩ := ht
  have htoP := ((continuous_eval_const (Time.toClosed t)).tendsto P).comp hP
  have htoU : Tendsto (fun j => Q j (Time.toClosed t)) atTop (𝓝 U) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) hdistU htail
  change (fun x => u (x, t.val)) =ᵐ[spatialMeasure D] (P (Time.toClosed t) : Space n → ℝ)
  rw [tendsto_nhds_unique htoP htoU]
  exact hU.symm

set_option linter.unusedVariables false in
/-- The full forced slab has identified Sobolev and dual profiles and a bounded closed
pivot path for the comparison. -/
theorem exists_forced_trace (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (t₀ H : ℝ) (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) u G f)
    (henergy : HasEnergyOn p (euclideanBall (n := n) R) t₀ (t₀ + T) u G)
    (hub : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
      u z ∈ Icc 0 H)
    (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)), 0 ≤ f z) :
    ∃ (P : HPath (euclideanBall (n := n) R) t₀ (t₀ + T))
      (z : Time t₀ (t₀ + T) → Sobolev p (Analysis.isOpen_euclideanBall (n := n) R))
      (e : Time t₀ (t₀ + T) → DirichletDual hn p
        (Analysis.isOpen_euclideanBall (n := n) R) (Analysis.isBounded_euclideanBall (n := n) R))
      (hpE : IsEnergyExponent n p),
      IsFullEnergyOn hn p _ _ hpE u G P z e ∧
        ∀ t : ClosedTime t₀ (t₀ + T),
          ∀ᵐ x ∂spatialMeasure (euclideanBall (n := n) R), (P t : Space n → ℝ) x ∈ Icc 0 H := by
  let D := euclideanBall (n := n) R
  let b := t₀ + T
  have ho : IsOpen D := Analysis.isOpen_euclideanBall R
  have hb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall R
  have hab : t₀ < b := lt_add_of_pos_right t₀ hT
  have hpE : IsEnergyExponent n p := hp.isEnergyExponent hn p
  let hp' := (isEnergyExponent_iff n p).mp hpE
  have hμ : cylinderMeasure D t₀ b = volume.restrict (spaceTimeCylinder D t₀ b) := by
    rw [cylinderMeasure, Measure.prod_restrict]
    rfl
  have hμle : cylinderMeasure D t₀ b ≤ volume := by
    rw [hμ]
    exact Measure.restrict_le_self
  have hflux := memLp_flux p (ν := ν) (Λ := Λ) A hμle henergy.gradient_memLp
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo t₀ b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D t₀ b) := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo t₀ b))))
  have hsource : MemLp f p.dual.q (cylinderMeasure D t₀ b) :=
    (hμ.symm ▸ hu.1.source_memLp : MemLp f ∞ (cylinderMeasure D t₀ b)).mono_exponent le_top
  obtain ⟨d, hd, hdraw⟩ := exists_source_flux_dual (hn := hn) (ho := ho) (hb := hb) hflux hsource
  have hubTime : ∀ᵐ t ∂timeMeasure t₀ b, ∀ᵐ x ∂spatialMeasure D, u (x, t.val) ∈ Icc 0 H :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp
      (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
        (show ∀ᵐ y ∂cylinderMeasure D t₀ b, u y ∈ Icc 0 H from hμ.symm ▸ hub))
  have hbound : ∀ᵐ t ∂timeMeasure t₀ b, ∀ᵐ x ∂spatialMeasure D, |u (x, t.val)| ≤ |H| := by
    filter_upwards [hubTime] with t ht
    filter_upwards [ht] with x hx
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans (le_abs_self H)
  have humeas : ∀ᵐ t ∂timeMeasure t₀ b, AEStronglyMeasurable (fun x => u (x, t.val)) (spatialMeasure D) := by
    obtain ⟨w, _, hraw⟩ := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
      (h := henergy) ho hb
    filter_upwards [(ae_restrict_iff_subtype measurableSet_Ioo).mp hraw] with t ht
    exact (Lp.aestronglyMeasurable (w t.val).val.fst).congr ht.1
  obtain ⟨P, hP⟩ := exists_path_of_cutoff_paths ho hb hab (abs_nonneg H) humeas hbound
    (exists_cutoff_path (ν := ν) (Λ := Λ) hpE hab hu henergy hd hdraw (abs_nonneg H) hbound)
  have hder : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp' P d := by
    apply weakIdentity_of_supportedSmooth hp' (P.memLp_interior ∞) hd
    intro ψ hψ hcψ hsψ η hη hcη hsη
    let v := DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := ho) (hb := hb) ψ hψ hcψ hsψ
    have hval : (v.scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
      ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ
    have hl : (∫ t, inner ℝ (P.interior t)
        (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v) * deriv η t.val
          ∂timeMeasure t₀ b) =
        ∫ t : Time t₀ b, (∫ x, u (x, t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
          ∂timeMeasure t₀ b := by
      apply integral_congr_ae
      filter_upwards [hP] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht, (DirichletSpace.toValueLp_ae hp' v).trans hval] with x hx hv
      simp only [← hx, hv, Real.inner_apply, mul_comm]
    change (∫ t, inner ℝ (P.interior t)
      (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v) * deriv η t.val
        ∂timeMeasure t₀ b) = -(∫ t, d t v * η t.val ∂timeMeasure t₀ b)
    rw [hl]
    exact tensor_eq_of_dual (ν := ν) (Λ := Λ) hu hdraw ψ hψ hcψ hsψ η hη hcη hsη
  rw [Exponent.dual_q] at hd
  obtain ⟨z, hz⟩ := exists_fullEnergyOn_of_energyOn (hp := hpE) hab henergy hP hd hder
  refine ⟨P, z, d, hpE, hz.toIsFullEnergyOn, P.interval_of_ae hab hb H ?_⟩
  filter_upwards [hP, hubTime] with t hPt ht
  filter_upwards [hPt, ht] with x hx hux
  exact hx ▸ hux

end PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology
open PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open PParabolic.FunctionSpaces (ValueLp spatialMeasure ZeroTraceClass)
open PParabolic.FunctionSpaces.Evolution (Time ClosedTime HPath timeMeasure initialTime terminalTime timeSliceMeasure)
open PParabolic.FunctionSpaces.Internal (sourceMixedInclusion)
open PParabolic.FunctionSpaces.Internal.Replacement.Order
  (positivePartClass positivePartClass_value_ae positivePartClass_gradient_ae)
open PParabolic.Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spatial_sections memLp_timeMeasure_iff)
open PParabolic.FunctionSpaces.Internal.Evolution (integral_timeMeasure_comp timeSlice)
open PParabolic.Analysis.Internal.Analysis
  (constantThreshold coeFn_constantThreshold positivePartEnergy positivePartEnergy_eq_integral_max
    positivePartEnergy_nonneg positivePartEnergy_eq_zero_iff)
open PParabolic.Existence.Internal.Resolutivity.Dirichlet
  (HasDD2GraphDerivative dd2_graphDerivative_sub source_orderedLift_positivePart_graph_export)
open PParabolic.Coefficient.Internal
  (CorrectionSlab MixedSlabBalance monotone_mixed_energy_evolution mixed_positive_part_closed_energy_identity)

namespace PParabolic.Coefficient.Internal

set_option autoImplicit false

variable {n : ℕ} {p : Exponent} {A : StructureOperator n} {D : Set (Space n)}
  {a b : ℝ} {ho : IsOpen D}

/-- The mixed balance with zero shift, flux load, source and reaction. -/
private theorem correction_homogeneous_balance {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (W : CorrectionSlab p ho a b)
    (hW : MixedSlabBalance W A 0 (fun z => A z 0 - 0) 0 0) :
    ∀ᵐ t ∂timeMeasure a b, ∀ ψ : MixedGraph p ho,
      W.derivative t ψ +
        (∫ x in D, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) (ψ.val.fst.val.snd x)) = 0 := by
  have hm : cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b) := by
    rw [cylinderMeasure, Measure.prod_restrict]
    rfl
  have hA0 : ∀ᵐ z ∂cylinderMeasure D a b, A z 0 = 0 := by
    rw [hm]
    exact ae_mono Measure.restrict_le_self (ae_flux_zero p (ν := ν) (Λ := Λ) A)
  unfold MixedSlabBalance at hW
  filter_upwards [hW, ae_timeMeasure_iff.mpr (ae_spatial_sections hA0)] with t ht ht0
  intro ψ
  have hflux : (∫ x in D, inner ℝ (A (x,t.val) (W.gradient (x,t.val)) - A (x,t.val) 0)
      (ψ.val.fst.val.snd x)) =
      ∫ x in D, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) (ψ.val.fst.val.snd x) := by
    apply integral_congr_ae
    filter_upwards [ht0] with x hx
    rw [hx, sub_zero]
  simpa only [Pi.zero_apply, zero_add, sub_zero, zero_mul, add_zero, integral_zero, hflux] using
    (ht ψ).2.2

private theorem correction_zero_lateral (W : CorrectionSlab p ho a b) :
    HasZeroLateralProfileOn p ho (Ioo a b) W.value W.gradient := by
  let Q : MixedGraph p ho →L[ℝ] SobolevZero p ho :=
    (WithLp.fstL 1 ℝ _ _).comp (MixedGraph p ho).subtypeL
  let w (t : ℝ) : SobolevZero p ho := if ht : t ∈ Ioo a b then Q (W.profile ⟨t, ht⟩) else 0
  have hw (t : Time a b) : w t.val = (W.profile t).val.fst := by
    simp only [w, dif_pos t.property]
    rfl
  refine ⟨w, memLp_timeMeasure_iff.mp ?_, ae_timeMeasure_iff.mp ?_⟩
  · exact MemLp.ae_eq (Eventually.of_forall fun t => (hw t).symm) (Q.comp_memLp' W.profile_memLp)
  · filter_upwards [W.profile_eq, W.value_eq, W.gradient_eq] with t hp hv hg
    rw [hw t]
    have hm : ((W.profile t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
        (sourceMixedInclusion p ho (W.profile t) : Space n → ℝ) := (W.profile t).property
    rw [hp] at hm
    exact ⟨hm.trans hv.symm, hg.symm⟩

set_option maxHeartbeats 900000 in
private theorem constant_graph_derivative (hab : a < b) (k : ValueLp D) :
    HasDD2GraphDerivative p ho (ContinuousMap.const (ClosedTime a b) k) 0 := by
  constructor
  intro ψ η hη hc hs
  have hi := intervalIntegral.integral_deriv_eq_sub
    (a := a) (b := b) (fun x _ => hη.differentiable (by simp) x)
    ((hη.continuous_deriv (by simp)).intervalIntegrable a b)
  have ha : η a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).1.false)
  have hb : η b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.false)
  rw [ha, hb, sub_self, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hi
  change (∫ t : Time a b, inner ℝ k (sourceMixedInclusion p ho ψ) * deriv η t.val
    ∂timeMeasure a b) = -(∫ t : Time a b, (0 : StrongDual ℝ (MixedGraph p ho)) ψ * η t.val
    ∂timeMeasure a b)
  rw [integral_const_mul, integral_timeMeasure_comp (deriv η), hi]
  simp only [mul_zero, zero_apply, zero_mul, integral_zero, neg_zero]

set_option maxHeartbeats 800000 in
/-- A homogeneous zero-lateral evolution stays below each nonnegative constant
that bounds its incoming section. -/
private theorem correction_cap {ν Λ : ℝ} [hA : IsPStructure p ν Λ A]
    (hn : 1 ≤ n) (hb : Bornology.IsBounded D) (hab : a < b)
    (Z : HPath D a b) (S : Time a b → MixedGraph p ho) (hS : MemLp S p.q (timeMeasure a b))
    (hSZ : ∀ᵐ t ∂timeMeasure a b, sourceMixedInclusion p ho (S t) = Z.interior t)
    (e : Time a b → StrongDual ℝ (MixedGraph p ho)) (he : MemLp e p.dual.q (timeMeasure a b))
    (hder : HasDD2GraphDerivative p ho Z e)
    (hbal : ∀ᵐ t ∂timeMeasure a b, ∀ ψ : MixedGraph p ho,
      e t ψ + (∫ x in D, inner ℝ (A (x,t.val) ((S t).val.fst.val.snd x))
        (ψ.val.fst.val.snd x)) = 0)
    (k : ℝ) (hk : 0 ≤ k)
    (hinit : ∀ᵐ x ∂spatialMeasure D, Z (initialTime hab) x ≤ k) :
    ∀ t : ClosedTime a b, ∀ᵐ x ∂spatialMeasure D, Z t x ≤ k := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let K : HPath D a b := ContinuousMap.const _ (constantThreshold (-k))
  let F : Existence.Replacement.SmoothLifting D a b :=
    ⟨fun _ => -k, univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have hK (t : ClosedTime a b) :
      (K t : Space n → ℝ) =ᵐ[spatialMeasure D] (fun _ => -k) :=
    coeFn_constantThreshold (-k)
  obtain ⟨s, _, hs, _, hsp, _, _, _⟩ :=
    source_orderedLift_positivePart_graph_export hn ho hb hab p F S hS
      (fun _ _ _ => neg_nonpos.mpr hk) K hK
  let d : HPath D a b := Z - (-K)
  have hKD : HasDD2GraphDerivative p ho (-K) 0 := by
    change HasDD2GraphDerivative p ho (ContinuousMap.const _ (-(constantThreshold (-k) : ValueLp D))) 0
    exact constant_graph_derivative hab _
  have hzero : MemLp (0 : Time a b → StrongDual ℝ (MixedGraph p ho)) p.dual.q (timeMeasure a b) := by
    exact memLp_const 0
  have hd : HasDD2GraphDerivative p ho d e := by
    simpa only [sub_zero] using dd2_graphDerivative_sub p ho Z (-K) e 0 he hzero hder hKD
  have hdvals (t : ClosedTime a b) :
      (d t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => Z t x - k := by
    change ((Z t - -K t : ValueLp D) : Space n → ℝ) =ᵐ[spatialMeasure D] _
    rw [sub_neg_eq_add]
    filter_upwards [Lp.coeFn_add (Z t) (K t), hK t] with x hx hx'
    rw [hx, Pi.add_apply, hx', sub_eq_add_neg]
  have hspos : ∀ᵐ t ∂timeMeasure a b,
      (sourceMixedInclusion p ho (s t) : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => max (d.interior t x) 0 := by
    filter_upwards [hSZ] with t ht
    change ((s t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] _
    rw [hsp t, ht]
    have hde : d.interior t = Z.interior t + K.interior t := by
      change Z.interior t - -K.interior t = _
      exact sub_neg_eq_add _ _
    rw [hde]
    exact Lp.coeFn_posPart _
  have hstrict : ∀ᵐ t ∂timeMeasure a b, ∀ᵐ x ∂spatialMeasure D,
      A (x,t.val) 0 = 0 ∧
        ∀ ξ η, ξ ≠ η → 0 < inner ℝ (A (x,t.val) ξ - A (x,t.val) η) (ξ - η) := by
    have hm : ∀ᵐ z ∂cylinderMeasure D a b,
        A z 0 = 0 ∧ ∀ ξ η, ξ ≠ η → 0 < inner ℝ (A z ξ - A z η) (ξ - η) := by
      rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ae_mono Measure.restrict_le_self ((ae_flux_zero p (ν := ν) (Λ := Λ) A).and hA.strictMono)
    exact ae_timeMeasure_iff.mpr (ae_spatial_sections hm)
  let m : MemLp (fun _ : Space n => -k) p.q (spatialMeasure D) := memLp_const (-k)
  let l : FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (m.toLp _, 0)
  have hlval : (l.fst : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => -k := m.coeFn_toLp
  have hlgrad : (l.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] 0 := Lp.coeFn_zero _ _ _
  have hl : l ∈ FunctionSpaces.Internal.sobolevGraph p ho := by
    apply FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
      (hu := Equation.Internal.LocalEnergy.Weak.weakGradient_const D (-k)) hlval.symm
    intro i
    exact hlgrad.mono fun x hx => by simp [hx]
  have hsign : ∀ᵐ t ∂timeMeasure a b, e t (s t) ≤ 0 := by
    filter_upwards [hbal, hSZ, hspos, hstrict] with t ht hst hpos hm
    let U : Sobolev p ho := ZeroTraceClass.toSobolev p ho (S t).val.fst + ⟨l, hl⟩
    have hUval : (U.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] (d.interior t : Space n → ℝ) := by
      have hmatch := (S t).property
      change ((S t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
        (sourceMixedInclusion p ho (S t) : Space n → ℝ) at hmatch
      rw [hst] at hmatch
      filter_upwards [Lp.coeFn_add (S t).val.fst.val.fst l.fst,
        hmatch, hlval, hdvals (Time.toClosed t)] with x hx h1 h2 h3
      change ((S t).val.fst.val.fst + l.fst) x = _
      change d.interior t x = Z.interior t x - k at h3
      rw [hx, Pi.add_apply, h1, h2, h3, sub_eq_add_neg]
    have hUgrad : (U.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        ((S t).val.fst.val.snd : Space n → HilbertVec n) := by
      filter_upwards [Lp.coeFn_add (S t).val.fst.val.snd l.snd, hlgrad] with x hx h0
      change ((S t).val.fst.val.snd + l.snd) x = _
      rw [hx, Pi.add_apply, h0, Pi.zero_apply, add_zero]
    have heq : ZeroTraceClass.toSobolev p ho (s t).val.fst = positivePartClass U := by
      apply Sobolev.value_injective p ho
      have hmatch : ((s t).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
          (sourceMixedInclusion p ho (s t) : Space n → ℝ) := (s t).property
      exact Lp.ext (hmatch.trans
        (hpos.trans ((hUval.symm.fun_comp (fun r : ℝ => max r 0)).trans
          (positivePartClass_value_ae U).symm)))
    have hgrad := positivePartClass_gradient_ae U
    rw [← heq] at hgrad
    have hnonneg : 0 ≤ ∫ x in D, inner ℝ (A (x,t.val) ((S t).val.fst.val.snd x))
        ((s t).val.fst.val.snd x) := by
      apply integral_nonneg_of_ae
      filter_upwards [hgrad, hUgrad, hm] with x hx hg hmono
      change (s t).val.fst.val.snd x = _ at hx
      change 0 ≤ inner ℝ (A (x,t.val) ((S t).val.fst.val.snd x)) ((s t).val.fst.val.snd x)
      rw [hx]
      simp only [FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq, hg]
      split_ifs
      · let ξ := (S t).val.fst.val.snd x
        by_cases h : ξ = 0
        · simp [show (S t).val.fst.val.snd x = 0 from h]
        · simpa only [hmono.1, sub_zero] using (hmono.2 ξ 0 h).le
      · rw [inner_zero_right]
    linarith only [ht (s t), hnonneg]
  obtain ⟨_, Φ, _, hΦ, _, hinc⟩ :=
    mixed_positive_part_closed_energy_identity p D ho hb a b hab d e he hd s hs hspos
  have hΦ0 : Φ a = 0 := by
    change Φ (initialTime hab).val = 0
    rw [hΦ]
    have hzero : (∫ x in D, (max (d (initialTime hab) x) 0) ^ (2 : ℕ)) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hdvals (initialTime hab), hinit] with x hx hle
      rw [hx, max_eq_right (sub_nonpos.mpr hle)]
      norm_num
    rw [show (∫ x in D, (max (d (initialTime hab) x) 0) ^ (2 : ℕ)) = 0 from hzero, zero_div]
  intro t
  have hle : initialTime hab ≤ t := t.property.1
  have hinc' := hinc (initialTime hab) t hle
  have hnonpos : Φ t.val ≤ 0 := by
    rw [show (initialTime hab).val = a from rfl, hΦ0, sub_zero] at hinc'
    rw [hinc']
    exact integral_nonpos_of_ae (ae_mono Measure.restrict_le_self hsign)
  have henergy : positivePartEnergy (d t) 0 = Φ t.val := by
    rw [hΦ, positivePartEnergy_eq_integral_max]
    have hr : (∫ x in D, (max (d t x) 0) ^ (2 : ℕ)) / 2 =
        ∫ x in D, (1 / 2 : ℝ) * (max (d t x) 0) ^ (2 : ℕ) := by
      rw [integral_const_mul]
      ring
    rw [hr]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx
    change (0 : ValueLp D) x = 0 at hx
    rw [hx, sub_zero]
  have hz := (positivePartEnergy_eq_zero_iff (d t) 0).mp
    (le_antisymm (henergy.trans_le hnonpos) (positivePartEnergy_nonneg _ _))
  filter_upwards [hz, hdvals t, Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hdx h0
  exact sub_nonpos.mp (hdx.symm.trans_le (hx.trans_eq h0))

set_option maxHeartbeats 1000000 in
/-- Return from the mixed slice balance to the original weak formulation on joint tests. -/
private theorem correction_weak_solution {ν Λ : ℝ} [IsPStructure p ν Λ A]
    (hb : Bornology.IsBounded D) {T : ℝ} (hT : 0 < T)
    (W : CorrectionSlab p ho a (a + T))
    (hbal : ∀ᵐ t ∂timeMeasure a (a + T), ∀ ψ : MixedGraph p ho,
      W.derivative t ψ +
        (∫ x in D, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) (ψ.val.fst.val.snd x)) = 0) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a (a + T)) W.value W.gradient 0 := by
  let b := a + T
  have hab : a < b := lt_add_of_pos_right a hT
  let U := spaceTimeCylinder D a b
  have hU : IsOpen U := ho.prod isOpen_Ioo
  have hμ : cylinderMeasure D a b = volume.restrict U := by
    rw [cylinderMeasure, Measure.prod_restrict]
    rfl
  have hraw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U W.value W.gradient := by
    refine ⟨hμ ▸ W.energy.value_memLp.aestronglyMeasurable,
      hμ ▸ W.energy.gradient_memLp.aestronglyMeasurable, fun E _ _ c d hcd hsub => ?_⟩
    rcases E.eq_empty_or_nonempty with hE | ⟨x, hx⟩
    · subst E
      have hμ0 : cylinderMeasure (∅ : Set (Space n)) c d = 0 := by
        simp only [cylinderMeasure, Measure.restrict_empty, Measure.zero_prod]
      refine ⟨by rw [hμ0]; exact memLp_measure_zero, by rw [hμ0]; exact memLp_measure_zero, ?_⟩
      filter_upwards with τ
      intro i φ _ _ _
      simp
    · have hspace : E ⊆ D := fun y hy =>
        (hsub (show (y,c) ∈ closure E ×ˢ Icc c d from
          ⟨subset_closure hy, left_mem_Icc.mpr hcd.le⟩)).1
      have htime : Ioo c d ⊆ Ioo a b := fun t ht =>
        (hsub (show (x,t) ∈ closure E ×ˢ Icc c d from
          ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩)).2
      exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict W.energy hspace htime
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU hraw MemLp.zero, fun φ => ?_⟩
  obtain ⟨ψ, hψ, hψv, hψg⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_in_X p ho hb φ
  obtain ⟨Q, hQc, hQ, hQd⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 hb φ
  obtain ⟨e, he, heval, heTest⟩ :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_value_path_graph_dual p ho (a := a) (H := T) Q hQc
  let V : HPath D a b := ⟨fun t => Q t.val, hQc.continuous.comp continuous_subtype_val⟩
  have hV : HasDD2GraphDerivative p ho V e := ⟨heTest⟩
  have hVψ : ∀ᵐ t ∂timeMeasure a b, sourceMixedInclusion p ho (ψ t) = V.interior t :=
    ae_of_all _ fun t => Lp.ext ((hψv t).trans (hQ t.val).symm)
  have hzero (t : ℝ) (ht : t = a ∨ t = b) : Q t = 0 := by
    apply Lp.ext
    filter_upwards [hQ t, Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hzx
    rw [hx, hzx]
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    have htz : a < t ∧ t < b := (φ.property.2.2 hz).2
    rcases ht with ht | ht <;> linarith
  let a₀ := initialTime hab
  let b₀ := terminalTime hab
  have hm : timeSliceMeasure a₀ b₀ = timeMeasure a b := by
    change (timeMeasure a b).restrict (timeSlice a₀ b₀) = _
    rw [show timeSlice a₀ b₀ = univ by
      ext t
      exact iff_true_intro ⟨t.property.1, t.property.2.le⟩, Measure.restrict_univ]
  have hprod :=
    Obstacle.Internal.Resolutivity.Dirichlet.dd2_graph_path_product p ho hT W.profile ψ W.path V W.derivative e
    W.profile_memLp hψ W.derivative_memLp he W.profile_eq hVψ W.derivative_eq hV a₀ b₀ hab.le
  have haV : V a₀ = 0 := hzero a (Or.inl rfl)
  have hbV : V b₀ = 0 := hzero b (Or.inr rfl)
  simp only [haV, hbV, hm, inner_zero_right, sub_self] at hprod
  let M := cylinderMeasure D a b
  let : IsFiniteMeasureOnCompacts M := by
    change IsFiniteMeasureOnCompacts (cylinderMeasure D a b)
    rw [hμ]
    infer_instance
  let J := fun z => A z (W.gradient z)
  let dφ := fun z => W.value z * testTimeDerivative φ.val z
  let jφ := fun z => inner ℝ (J z) (testSpatialGradient φ.val z)
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hdφ : Integrable dφ M := W.energy.value_memLp.integrable_mul
    (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q M)
  have hJ : MemLp J p.dual.q M := by
    have hle : M ≤ volume := by
      change cylinderMeasure D a b ≤ volume
      rw [hμ]
      exact Measure.restrict_le_self
    exact memLp_flux p (ν := ν) (Λ := Λ) A hle W.energy.gradient_memLp
  have hjφ : Integrable jφ M := Analysis.Internal.integrable_dual_inner p hJ
    (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q M)
  have hFub (g : Space n × ℝ → ℝ) (hg : Integrable g M) :
      (∫ z, g z ∂M) = ∫ t : Time a b, ∫ x, g (x,t.val) ∂spatialMeasure D ∂timeMeasure a b := by
    rw [integral_timeMeasure_comp (fun t => ∫ x, g (x,t) ∂spatialMeasure D)]
    exact integral_prod_symm g hg
  have hPair : (∫ t, e t (W.profile t) ∂timeMeasure a b) = ∫ z, dφ z ∂M := by
    rw [hFub dφ hdφ]
    apply integral_congr_ae
    filter_upwards [W.profile_eq, W.value_eq] with t ht hu
    rw [heval t (W.profile t), ht, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQd t.val, hu] with x hx hux
    simp only [dφ, hx, ← hux, Real.inner_apply, mul_comm]
  have hPair' : (∫ t, W.derivative t (ψ t) ∂timeMeasure a b) = -(∫ z, jφ z ∂M) := by
    rw [hFub jφ hjφ, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hbal] with t ht
    have hcongr : (∫ x in D, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) ((ψ t).val.fst.val.snd x)) =
        ∫ x, jφ (x,t.val) ∂spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hψg t] with x hx
      change (ψ t).val.fst.val.snd x = testSpatialGradient φ.val (x,t.val) at hx
      simp only [jφ, J, hx]
    exact eq_neg_of_add_eq_zero_left ((hcongr ▸ ht (ψ t)))
  rw [hPair, hPair'] at hprod
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [← hμ]
  calc
    _ = ∫ z, (-dφ) z + jφ z ∂M := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by simp only [weakIntegrand, Pi.neg_apply, dφ, jφ, J, neg_mul]
    _ = 0 := by
      rw [integral_add hdφ.neg hjφ, integral_neg']
      linarith only [hprod]

set_option maxHeartbeats 800000 in
private theorem correction_interval {ν Λ : ℝ} [hA : IsPStructure p ν Λ A]
    (hn : 1 ≤ n) (hb : Bornology.IsBounded D) (hab : a < b)
    (W : CorrectionSlab p ho a b)
    (hbal : ∀ᵐ t ∂timeMeasure a b, ∀ ψ : MixedGraph p ho,
      W.derivative t ψ +
        (∫ x in D, inner ℝ (A (x,t.val) (W.gradient (x,t.val))) (ψ.val.fst.val.snd x)) = 0)
    (k : ℝ) (hk : 0 ≤ k)
    (hi : ∀ᵐ x ∂spatialMeasure D, W.path (initialTime hab) x ∈ Icc (-k) 0) :
    ∀ᵐ z ∂cylinderMeasure D a b, -k ≤ W.value z ∧ W.value z ≤ 0 := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hbal' : ∀ᵐ t ∂timeMeasure a b, ∀ ψ : MixedGraph p ho,
      W.derivative t ψ +
        (∫ x in D, inner ℝ (A (x,t.val) ((W.profile t).val.fst.val.snd x))
          (ψ.val.fst.val.snd x)) = 0 := by
    filter_upwards [hbal, W.gradient_eq] with t ht hg
    intro ψ
    refine (congrArg (W.derivative t ψ + ·) (integral_congr_ae ?_)).trans (ht ψ)
    filter_upwards [hg] with x hx
    rw [hx]
  have hupper := correction_cap (ν := ν) (Λ := Λ) hn hb hab W.path W.profile W.profile_memLp
    W.profile_eq W.derivative W.derivative_memLp W.derivative_eq hbal' 0 le_rfl (hi.mono fun _ hx => hx.2)
  have hodd : ∀ᵐ t ∂timeMeasure a b, ∀ᵐ x ∂spatialMeasure D,
      ∀ ξ, A (x,t.val) (-ξ) = -A (x,t.val) ξ := by
    have hm : ∀ᵐ z ∂cylinderMeasure D a b, ∀ ξ, A z (-ξ) = -A z ξ := by
      rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ae_mono Measure.restrict_le_self hA.odd
    exact ae_timeMeasure_iff.mpr (ae_spatial_sections hm)
  have hbalNeg : ∀ᵐ t ∂timeMeasure a b, ∀ ψ : MixedGraph p ho,
      (-W.derivative) t ψ +
        (∫ x in D, inner ℝ (A (x,t.val) (((-W.profile) t).val.fst.val.snd x))
          (ψ.val.fst.val.snd x)) = 0 := by
    filter_upwards [hbal', hodd] with t ht hodd'
    intro ψ
    have hf : (∫ x in D, inner ℝ (A (x,t.val) (((-W.profile) t).val.fst.val.snd x))
        (ψ.val.fst.val.snd x)) =
        -(∫ x in D, inner ℝ (A (x,t.val) ((W.profile t).val.fst.val.snd x))
          (ψ.val.fst.val.snd x)) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hodd', Lp.coeFn_neg (W.profile t).val.fst.val.snd] with x hox hx
      change inner ℝ (A (x,t.val) ((-(W.profile t).val.fst.val.snd) x))
        (ψ.val.fst.val.snd x) = _
      rw [hx, Pi.neg_apply, hox, inner_neg_left]
    rw [hf]
    change -(W.derivative t ψ) + _ = 0
    linarith only [ht ψ]
  have hnegder : HasDD2GraphDerivative p ho (-W.path) (-W.derivative) := by
    have hz : MemLp (0 : Time a b → StrongDual ℝ (MixedGraph p ho)) p.dual.q (timeMeasure a b) := memLp_const 0
    have hdz : HasDD2GraphDerivative p ho (0 : HPath D a b) 0 := by
      simpa only [ContinuousMap.const_zero] using (constant_graph_derivative (p := p) (ho := ho) hab 0)
    simpa only [zero_sub] using dd2_graphDerivative_sub p ho 0 W.path 0 W.derivative
      hz W.derivative_memLp hdz W.derivative_eq
  have hnegSZ : ∀ᵐ t ∂timeMeasure a b, sourceMixedInclusion p ho ((-W.profile) t) = (-W.path).interior t := by
    filter_upwards [W.profile_eq] with t ht
    change sourceMixedInclusion p ho (-(W.profile t)) = -W.path.interior t
    rw [map_neg, ht]
  have hnegInit : ∀ᵐ x ∂spatialMeasure D, (-W.path) (initialTime hab) x ≤ k := by
    filter_upwards [hi, Lp.coeFn_neg (W.path (initialTime hab))] with x hx hn
    change (-W.path (initialTime hab)) x ≤ k
    rw [hn, Pi.neg_apply]
    linarith only [hx.1]
  have hlower := correction_cap (ν := ν) (Λ := Λ) hn hb hab (-W.path) (-W.profile) W.profile_memLp.neg
    hnegSZ (-W.derivative) W.derivative_memLp.neg hnegder hbalNeg k hk hnegInit
  let μ := FunctionSpaces.Evolution.spaceTimeMeasure D a b
  let ι := Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := a) (T := b)
  have hmap : MeasurePreserving ι μ (cylinderMeasure D a b) :=
    ⟨(Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime a b).measurable,
      Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D a b⟩
  have hu := W.energy.value_memLp.aestronglyMeasurable.neg.comp_measurePreserving hmap
  have ha : ∀ᵐ t ∂timeMeasure a b, (fun x => -W.value (x,t.val)) =ᵐ[spatialMeasure D]
      ((-W.path).interior t : Space n → ℝ) := by
    filter_upwards [W.value_eq] with t ht
    change _ =ᵐ[spatialMeasure D] (-W.path.interior t : ValueLp D)
    exact ht.neg.trans (Lp.coeFn_neg _).symm
  have hb' (t : Time a b) : ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (-W.path).interior t x ∧ (-W.path).interior t x ≤ k := by
    filter_upwards [hupper (Time.toClosed t), hlower (Time.toClosed t), Lp.coeFn_neg (W.path.interior t)]
      with x h₁ h₂ hx
    change 0 ≤ (-W.path.interior t) x ∧ (-W.path.interior t) x ≤ k
    exact ⟨by rw [hx, Pi.neg_apply]; exact neg_nonneg.mpr h₁, h₂⟩
  have hr := Existence.Internal.Evolution.ae_spaceTime_interval_of_slices hb (-W.path) k hu ha
    (Eventually.of_forall hb')
  have hr' : ∀ᵐ z ∂cylinderMeasure D a b, 0 ≤ -W.value z ∧ -W.value z ≤ k :=
    (Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (P := fun z => 0 ≤ -W.value z ∧ -W.value z ≤ k)).mp hr
  exact hr'.mono fun _ hz => ⟨by linarith only [hz.2], neg_nonneg.mp hz.1⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1400000 in
/-- The constant-lateral homogeneous replacement and its exact incoming excess mass. -/
theorem exists_excess_replacement (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T)
    (t₀ H : ℝ) (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) u G f)
    (henergy : HasEnergyOn p (euclideanBall (n := n) R) t₀ (t₀ + T) u G)
    (hub : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
      u z ∈ Icc 0 H)
    (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
      0 ≤ f z)
    (ht : t₀ ≤ t₀ + T) (P : HPath (euclideanBall (n := n) R) t₀ (t₀ + T))
    (hP : ∀ᵐ t ∂timeMeasure t₀ (t₀ + T),
      (fun x => u (x,t.val)) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
        (P.interior t : Space n → ℝ))
    (c : ℝ) (hc : 0 ≤ c) (hcH : c < H) :
    ∃ (v : Space n × ℝ → ℝ) (Gv : Space n × ℝ → HilbertVec n)
      (V : HPath (euclideanBall (n := n) R) t₀ (t₀ + T)),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) v Gv 0 ∧
      HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo t₀ (t₀ + T))
        (fun z => v z - H) Gv ∧
      (∀ᵐ t ∂timeMeasure t₀ (t₀ + T),
        (fun x => v (x,t.val)) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
          (V.interior t : Space n → ℝ)) ∧
      ((V ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
        fun x => max ((P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) x) c) ∧
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
        v z ∈ Icc c H) ∧
      (∫ x in (euclideanBall (n := n) R), (V ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) x - c) =
        (sliceExcess (euclideanBall (n := n) R) (P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) c) := by
  let D := euclideanBall (n := n) R
  let b := t₀ + T
  have ho : IsOpen D := Analysis.isOpen_euclideanBall R
  have hb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall R
  have hab : t₀ < b := lt_add_of_pos_right t₀ hT
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨Q, _, _, _, hQ, hQorder⟩ :=
    exists_forced_trace hn p hp hp₂ ν Λ ν₁ A R T hR hT t₀ H u f G hu henergy hub hf
  have hQP : Q = P := by
    apply FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hab
    filter_upwards [hQ.slices, hP] with t hqt hpt
    exact Lp.ext (hqt.1.symm.trans hpt)
  let a₀ := initialTime hab
  let U₀ := P a₀
  have hP0 : ∀ᵐ x ∂spatialMeasure D, U₀ x ∈ Icc 0 H := by
    change ∀ᵐ x ∂spatialMeasure D, P a₀ x ∈ Icc 0 H
    rw [← hQP]
    exact hQorder a₀
  have hmem : MemLp (fun x => max (U₀ x) c - H) 2 (spatialMeasure D) := by
    have he (x : Space n) : max (U₀ x) c - H = max (U₀ x - c) 0 + c - H := by
      calc
        _ = (max (U₀ x) c - c) + c - H := by rw [sub_add_cancel]
        _ = _ := by rw [← max_sub_sub_right (U₀ x) c c, sub_self]
    simp_rw [he]
    exact (((Lp.memLp U₀).sub (memLp_const c)).pos_part.add (memLp_const c)).sub (memLp_const H)
  let w₀ : ValueLp D := hmem.toLp _
  have hw₀ : (w₀ : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => max (U₀ x) c - H :=
    hmem.coeFn_toLp
  obtain ⟨W, hW, hW0⟩ := monotone_mixed_energy_evolution (by omega : 1 ≤ n) p ν Λ A
    D ho hb t₀ b hab 0 0 MemLp.zero MemLp.zero 0 MemLp.zero 0 le_rfl w₀
  have hbal := correction_homogeneous_balance (ν := ν) (Λ := Λ) W hW
  have hWsol := correction_weak_solution (ν := ν) (Λ := Λ) hb hT W hbal
  have hinit : ∀ᵐ x ∂spatialMeasure D, W.path a₀ x ∈ Icc (-(H - c)) 0 := by
    rw [show W.path a₀ = w₀ from hW0]
    filter_upwards [hw₀, hP0] with x hx hpx
    rw [hx]
    exact ⟨by linarith only [le_max_right (U₀ x) c], sub_nonpos.mpr (max_le hpx.2 hcH.le)⟩
  have hinterval := correction_interval (ν := ν) (Λ := Λ) (by omega : 1 ≤ n) hb hab W hbal
    (H - c) (sub_nonneg.mpr hcH.le) hinit
  let K : ValueLp D := constantThreshold H
  let V : HPath D t₀ b := W.path + ContinuousMap.const _ K
  let v : Space n × ℝ → ℝ := fun z => W.value z + H
  have hK : (K : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => H := coeFn_constantThreshold H
  have hV (t : ClosedTime t₀ b) : (V t : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => W.path t x + H := by
    filter_upwards [Lp.coeFn_add (W.path t) K, hK] with x hx hk
    change (W.path t + K) x = _
    rw [hx, Pi.add_apply, hk]
  have hV0 : (V a₀ : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => max (U₀ x) c := by
    filter_upwards [hV a₀, hw₀] with x hx hw
    rw [hx, show W.path a₀ = w₀ from hW0, hw, sub_add_cancel]
  refine ⟨v, W.gradient, V, hWsol.add_const H, ?_, ?_, hV0, ?_, ?_⟩
  · have hv : (fun z => v z - H) = W.value := by
      funext z
      exact add_sub_cancel_right (W.value z) H
    rw [hv]
    exact correction_zero_lateral W
  · filter_upwards [W.value_eq] with t ht
    filter_upwards [ht, hV (Time.toClosed t)] with x hx hv
    exact (congrArg (· + H) hx).trans hv.symm
  · have hm : cylinderMeasure D t₀ b = volume.restrict (spaceTimeCylinder D t₀ b) := by
      rw [cylinderMeasure, Measure.prod_restrict]
      rfl
    rw [← hm]
    filter_upwards [hinterval] with z hz
    change c ≤ W.value z + H ∧ W.value z + H ≤ H
    exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  · unfold sliceExcess
    apply integral_congr_ae
    filter_upwards [hV0] with x hx
    change V a₀ x - c = max (U₀ x - c) 0
    rw [hx, ← max_sub_sub_right (U₀ x) c c, sub_self]

section Smoothing

variable {U : Set (Space n × ℝ)}

/-- An almost-everywhere change of the value preserves the weak solution with the same gradient. -/
private theorem weak_solution_congr_ae {ν Λ : ℝ} [IsPStructure p ν Λ A]
    {u w f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (h : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U u G f) (huw : u =ᵐ[volume.restrict U] w) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U w G f := by
  have hraw := h.1.rawEnergy
  have hraw' : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U w G := by
    refine ⟨hraw.1.congr huw, hraw.2.1, ?_⟩
    intro D hD hDc a b hab hDU
    have hC : spaceTimeCylinder D a b ⊆ U := by
      intro z hz
      exact hDU ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have hmeasure : cylinderMeasure D a b ≤ volume.restrict U := by
      rw [cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_mono hC le_rfl
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hraw.2.2 D hD hDc a b hab hDU) (huw.filter_mono (ae_mono hmeasure)) EventuallyEq.rfl
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) h.1.isOpen hraw' h.1.source_memLp, ?_⟩
  intro φ
  rw [← h.2 φ]
  apply integral_congr_ae
  filter_upwards [huw] with z hz
  simp only [weakIntegrand, hz]

/-- Every time slice of a bounded continuous representative is the corresponding pivot. -/
private theorem slice_ae_eq_of_continuousOn {D : Set (Space n)} (ho : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b) {F : Space n × ℝ → ℝ}
    (hF : ContinuousOn F (D ×ˢ Ioo a b)) {M : ℝ} (hM : ∀ z ∈ D ×ˢ Ioo a b, |F z| ≤ M)
    (V : HPath D a b)
    (hrep : ∀ᵐ t ∂timeMeasure a b,
      (fun x => F (x, t.val)) =ᵐ[spatialMeasure D] (V.interior t : Space n → ℝ))
    (s : ℝ) (hs : s ∈ Ioo a b) :
    (fun x => F (x, s)) =ᵐ[spatialMeasure D] (V ⟨s, Ioo_subset_Icc_self hs⟩ : Space n → ℝ) := by
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let Vs : ValueLp D := V ⟨s, Ioo_subset_Icc_self hs⟩
  let E : ℝ → ValueLp D := IccExtend hab.le V
  have hE : Continuous E := V.continuous.Icc_extend'
  have hEt : ∀ t (ht : t ∈ Ioo a b), E t = V ⟨t, Ioo_subset_Icc_self ht⟩ := fun t ht =>
    IccExtend_of_mem hab.le V (Ioo_subset_Icc_self ht)
  let g : ℝ → ℝ := fun t => ∫ x, (F (x, t) - Vs x) ^ 2 ∂μ
  let h : ℝ → ℝ := fun t => ‖E t - Vs‖ ^ 2
  have hVs2 : Integrable (fun x => (Vs x) ^ 2) μ := (Lp.memLp Vs).integrable_sq
  have hbound : Integrable (fun x => 2 * M ^ 2 + 2 * (Vs x) ^ 2) μ :=
    (integrable_const _).add (hVs2.const_mul 2)
  have hslice_meas : ∀ t ∈ Ioo a b, AEStronglyMeasurable (fun x => (F (x, t) - Vs x) ^ 2) μ := by
    intro t ht
    have hc : ContinuousOn (fun x => F (x, t)) D :=
      hF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hx, ht⟩)
    exact ((hc.aestronglyMeasurable ho.measurableSet).sub
      (Lp.aestronglyMeasurable Vs)).pow 2
  have hslice_bound : ∀ t ∈ Ioo a b, ∀ᵐ x ∂μ, ‖(F (x, t) - Vs x) ^ 2‖ ≤ 2 * M ^ 2 + 2 * (Vs x) ^ 2 := by
    intro t ht
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have h1 := hM (x, t) ⟨hx, ht⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h2 : F (x, t) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith only [h2, sq_nonneg (F (x, t) + Vs x)]
  have hg : ContinuousOn g (Ioo a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hnhds : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
    apply continuousAt_of_dominated (bound := fun x => 2 * M ^ 2 + 2 * (Vs x) ^ 2)
    · filter_upwards [hnhds] with r hr
      exact hslice_meas r hr
    · filter_upwards [hnhds] with r hr
      exact hslice_bound r hr
    · exact hbound
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      have hFx : ContinuousAt F (x, t) :=
        hF.continuousAt ((ho.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩)
      exact ((hFx.comp (continuous_const.prodMk continuous_id).continuousAt).sub
        continuousAt_const).pow 2
  have hh : ContinuousOn h (Ioo a b) :=
    ((hE.sub continuous_const).norm.pow 2).continuousOn
  have hnorm : ∀ W : ValueLp D, ‖W‖ ^ 2 = ∫ x, (W x) ^ 2 ∂μ := by
    intro W
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.inner_apply, sq]
  have hgh : g =ᵐ[volume.restrict (Ioo a b)] h := by
    have hrep' : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ (ht : t ∈ Ioo a b),
        (fun x => F (x, t)) =ᵐ[μ] (V ⟨t, Ioo_subset_Icc_self ht⟩ : Space n → ℝ) :=
      (ae_restrict_iff_subtype measurableSet_Ioo).mpr (by
        filter_upwards [hrep] with t ht _
        exact ht)
    filter_upwards [hrep', ae_restrict_mem measurableSet_Ioo] with t ht htI
    change (∫ x, (F (x, t) - Vs x) ^ 2 ∂μ) = ‖E t - Vs‖ ^ 2
    rw [hnorm, hEt t htI]
    apply integral_congr_ae
    filter_upwards [ht htI, Lp.coeFn_sub (V ⟨t, Ioo_subset_Icc_self htI⟩) Vs] with x hx hsub
    rw [hsub, Pi.sub_apply, hx]
  have heq := Measure.eqOn_open_of_ae_eq hgh isOpen_Ioo hg hh hs
  have hzero : g s = 0 := by
    rw [heq]
    change ‖E s - Vs‖ ^ 2 = 0
    rw [hEt s hs, sub_self, norm_zero]
    norm_num
  have hint : Integrable (fun x => (F (x, s) - Vs x) ^ 2) μ :=
    hbound.mono' (hslice_meas s hs) (hslice_bound s hs)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).mp hzero
  filter_upwards [hae] with x hx
  have hx' : (F (x, s) - Vs x) ^ 2 = 0 := hx
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hx')

end Smoothing

set_option linter.unusedVariables false in
/-- The final interior bound for the shifted homogeneous replacement, with the
terminal value represented by earlier essential spatial bounds. -/
theorem smoothed_replacement (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C > (0 : ℝ), ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (t₀ H : ℝ)
      (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) u G f)
      (henergy : HasEnergyOn p (euclideanBall (n := n) R) t₀ (t₀ + T) u G)
      (hub : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
        u z ∈ Icc 0 H)
      (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
        0 ≤ f z)
      (ht : t₀ ≤ t₀ + T) (P : HPath (euclideanBall (n := n) R) t₀ (t₀ + T))
      (hP : ∀ᵐ t ∂timeMeasure t₀ (t₀ + T),
        (fun x => u (x, t.val)) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
          (P.interior t : Space n → ℝ))
      (c : ℝ) (hc : 0 ≤ c) (hcH : c < H) (v : Space n × ℝ → ℝ)
      (Gv : Space n × ℝ → HilbertVec n) (V : HPath (euclideanBall (n := n) R) t₀ (t₀ + T))
      (hv : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) v Gv 0)
      (hV : ∀ᵐ t ∂timeMeasure t₀ (t₀ + T),
        (fun x => v (x, t.val)) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
          (V.interior t : Space n → ℝ))
      (hvb : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
        v z ∈ Icc c H)
      (hv₀ : (V ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
        fun x => max ((P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) x) c)
      (hvl : HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo t₀ (t₀ + T))
        (fun z => v z - H) Gv),
      ∀ δ > (0 : ℝ), ∃ t₁ ∈ Ioo t₀ (t₀ + T), ∀ᵐ t ∂volume.restrict (Ioo t₁ (t₀ + T)),
        ∀ᵐ x ∂spatialMeasure (euclideanBall (n := n) (θ * R)),
          v (x, t) ≤ excessLevel n p C R T
            (sliceExcess (euclideanBall (n := n) R) (P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) c) c + δ := by
  have hp' : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2 := by
    rcases (isWienerExponent_iff n p).mp hp with h | h
    · exact h
    · exact absurd hp₂ (not_lt.mpr h.le)
  obtain ⟨C, hC, hdgv⟩ := Internal.structuralDgvUpper hn p hp' ν Λ ν₁ θ hθ₀ hθ₁
  refine ⟨C, hC, ?_⟩
  intro A _ R T hR hT t₀ H u f G hu henergy hub hf ht P hP c hc hcH v Gv V hv hV hvb hv₀ hvl δ hδ
  have hball : FunctionSpaces.quantitativePhysicalBall (0 : Space n) R = euclideanBall R :=
    FunctionSpaces.Internal.quantitativePhysicalBall_zero R
  have hballθ : FunctionSpaces.quantitativePhysicalBall (0 : Space n) (θ * R) =
      euclideanBall (θ * R) := FunctionSpaces.Internal.quantitativePhysicalBall_zero (θ * R)
  have ho : IsOpen (euclideanBall (n := n) R) := Analysis.isOpen_euclideanBall R
  have hDb : Bornology.IsBounded (euclideanBall (n := n) R) := Analysis.isBounded_euclideanBall R
  have hU : IsOpen (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) :=
    ho.prod isOpen_Ioo
  have hab : t₀ < t₀ + T := lt_add_of_pos_right t₀ hT
  -- Use an interior representative with pointwise bounds.
  obtain ⟨α, C', -, -, -, hhol⟩ := Internal.sourceFreeInteriorHolder hn p hp ν Λ
    (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) ∅ hU isCompact_empty
    (empty_subset _) H
  obtain ⟨w, hwc, hwv, -⟩ := hhol A v ⟨Gv, hv⟩ (by
    filter_upwards [hvb] with z hz
    rw [abs_le]
    constructor <;> linarith only [hz.1, hz.2, hc])
  have hwle : ∀ z ∈ spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T), w z ≤ H := by
    apply Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae
      (μ := (volume : Measure (Space n × ℝ))) hU hwc
    filter_upwards [hwv, hvb] with z hz hb
    rw [hz]
    exact hb.2
  have hwge : ∀ z ∈ spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T), c ≤ w z := by
    intro z hz
    have h := Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae
      (μ := (volume : Measure (Space n × ℝ))) (f := fun z => -w z) (C := -c) hU hwc.neg (by
        filter_upwards [hwv, hvb] with z hz hb
        rw [hz]
        linarith only [hb.1]) z hz
    linarith only [h]
  have hw : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T))
      (fun z => w z + -c) Gv 0 :=
    (weak_solution_congr_ae (ν := ν) (Λ := Λ) hv hwv.symm).add_const (-c)
  -- Identify every interior slice with the corresponding energy pivot.
  have hμ : cylinderMeasure (euclideanBall (n := n) R) t₀ (t₀ + T) =
      volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) := by
    rw [cylinderMeasure, Measure.prod_restrict]
    rfl
  have hwvT : ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + T)),
      ∀ᵐ x ∂spatialMeasure (euclideanBall (n := n) R), w (x, t) = v (x, t) :=
    Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
      (show ∀ᵐ y ∂cylinderMeasure (euclideanBall (n := n) R) t₀ (t₀ + T), w y = v y from
        hμ.symm ▸ hwv)
  have hrep : ∀ᵐ t ∂timeMeasure t₀ (t₀ + T),
      (fun x => w (x, t.val)) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
        (V.interior t : Space n → ℝ) := by
    filter_upwards [(ae_restrict_iff_subtype measurableSet_Ioo).mp hwvT, hV] with t h1 h2
    filter_upwards [h1, h2] with x a b
    exact a.trans b
  have hslice := slice_ae_eq_of_continuousOn ho hDb hab hwc (M := H)
    (fun z hz => abs_le.mpr ⟨by linarith only [hwge z hz, hc, hcH], hwle z hz⟩) V hrep
  -- Compute the mass of the shifted bottom datum.
  let u₀ : Space n → ℝ := fun x => max ((P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) x) c - c
  let : IsFiniteMeasure (spatialMeasure (euclideanBall (n := n) R)) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hu₀ae : (fun x => (V ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) x - c)
      =ᵐ[spatialMeasure (euclideanBall (n := n) R)] u₀ := by
    filter_upwards [hv₀] with x hx
    simp only [u₀, hx]
  have hu₀ : MemLp u₀ 1 (volume.restrict (euclideanBall (n := n) R)) :=
    (((Lp.memLp (V ⟨t₀, left_mem_Icc.mpr ht⟩)).mono_exponent (by norm_num)).sub
      (memLp_const c)).ae_eq hu₀ae
  have hmass : (∫ y in euclideanBall (n := n) R, u₀ y) =
      sliceExcess (euclideanBall (n := n) R) (P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) c := by
    unfold sliceExcess
    apply integral_congr_ae
    filter_upwards with x
    simp only [u₀]
    rw [← max_sub_sub_right, sub_self]
  -- Use continuity of the bound as the elapsed time approaches T.
  let lam : ℝ := (n : ℝ) * (p.val - 2) + p.val
  let E := sliceExcess (euclideanBall (n := n) R) (P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) c
  let g : ℝ → ℝ := fun s => C * (s ^ (-(n : ℝ) / lam) * E ^ (p.val / lam) +
    (s / R ^ p.val) ^ (1 / (2 - p.val)))
  have hRp : 0 < R ^ p.val := Real.rpow_pos_of_pos hR _
  have hg : ContinuousAt g T := by
    apply continuousAt_const.mul
    apply ContinuousAt.add
    · exact ((continuousAt_id.rpow_const (Or.inl hT.ne')).mul continuousAt_const)
    · exact (continuousAt_id.div_const _).rpow_const (Or.inl (div_pos hT hRp).ne')
  obtain ⟨ε, hε, hεg⟩ := Metric.continuousAt_iff.mp hg δ hδ
  let r := min (T / 2) (ε / 2)
  have hr : 0 < r := lt_min (half_pos hT) (half_pos hε)
  refine ⟨t₀ + T - r, ⟨by linarith only [min_le_left (T / 2) (ε / 2), hT],
    by linarith only [hr]⟩, ?_⟩
  have hsub : Ioo (t₀ + T - r) (t₀ + T) ⊆ Ioo t₀ (t₀ + T) := fun t ht =>
    ⟨by linarith only [ht.1, min_le_left (T / 2) (ε / 2), hT], ht.2⟩
  have hθR : euclideanBall (n := n) (θ * R) ⊆ euclideanBall R := by
    intro x hx
    exact lt_trans (show spatialLength x < θ * R from hx) (by nlinarith only [hθ₁, hR])
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hwvT,
    ae_restrict_mem measurableSet_Ioo] with t htw htI
  filter_upwards [ae_mono (Measure.restrict_mono hθR le_rfl) htw,
    ae_restrict_mem (Analysis.isOpen_euclideanBall (θ * R)).measurableSet] with x hxw hx
  rw [← hxw]
  have htU : t ∈ Ioo t₀ (t₀ + T) := hsub htI
  have hτ : 0 < t - t₀ := sub_pos.mpr htU.1
  have hend : t₀ + (t - t₀) = t := by ring
  have hcyl : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall (0 : Space n) R) t₀
      (t₀ + (t - t₀)) ⊆ spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T) := by
    rw [hball, hend]
    exact fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans htU.2⟩
  have hopen : IsOpen (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall (0 : Space n) R)
      t₀ (t₀ + (t - t₀))) := by
    rw [hball]
    exact ho.prod isOpen_Ioo
  have htrace : Tendsto (fun s => eLpNorm (fun x => (w (x, s) + -c) - u₀ x) 1
      (volume.restrict (FunctionSpaces.quantitativePhysicalBall (0 : Space n) R)))
      (𝓝[Ioo t₀ (t₀ + (t - t₀))] t₀) (𝓝 0) := by
    rw [hball, hend]
    let F : ℝ → ValueLp (euclideanBall (n := n) R) := IccExtend hab.le V
    have hF : Continuous F := V.continuous.Icc_extend'
    have h0 : F t₀ = V ⟨t₀, left_mem_Icc.mpr ht⟩ :=
      IccExtend_of_mem hab.le V (left_mem_Icc.mpr ht)
    have hlim : Tendsto F (𝓝[Ioo t₀ t] t₀) (𝓝 (V ⟨t₀, left_mem_Icc.mpr ht⟩)) := by
      rw [← h0]
      exact hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply (Regularity.Internal.LocalEnergy.Upper.Energy.tendsto_L1_of_L2 hlim).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsU : s ∈ Ioo t₀ (t₀ + T) := ⟨hs.1, hs.2.trans htU.2⟩
    apply eLpNorm_congr_ae
    filter_upwards [hslice s hsU, hu₀ae] with x h1 h2
    have hFs : F s = V ⟨s, Ioo_subset_Icc_self hsU⟩ :=
      IccExtend_of_mem hab.le V (Ioo_subset_Icc_self hsU)
    rw [hFs, ← h1, ← h2]
    ring
  have hx' : x ∈ FunctionSpaces.quantitativePhysicalBall (0 : Space n) (θ * R) := by
    rw [hballθ]
    exact hx
  have hterm : Tendsto (fun s => w (x, s) + -c) (𝓝[Ioo t₀ (t₀ + (t - t₀))] (t₀ + (t - t₀)))
      (𝓝 (w (x, t₀ + (t - t₀)) + -c)) := by
    rw [hend]
    have hwx : ContinuousAt w (x, t) :=
      hwc.continuousAt (hU.mem_nhds ⟨hθR hx, htU⟩)
    exact ((hwx.comp (continuous_const.prodMk continuous_id).continuousAt).add
      continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have hbound := hdgv A 0 R t₀ (t - t₀) hR hτ (fun z => w z + -c) Gv u₀
    (hw.restrict hopen hcyl)
    (fun z hz => by have := hwge z (hcyl hz); show 0 ≤ w z + -c; linarith only [this])
    ((hwc.mono hcyl).add continuousOn_const)
    (by rw [hball]; exact hu₀) htrace x hx' hterm
  rw [hend, hball, hmass] at hbound
  have hlam : p.val - (n : ℝ) * (2 - p.val) = lam := by simp only [lam]; ring
  rw [hlam] at hbound
  have hdist : dist (t - t₀) T < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [htI.1, htI.2, min_le_right (T / 2) (ε / 2), hε]
  have hgt := hεg hdist
  rw [Real.dist_eq, abs_lt] at hgt
  change w (x, t) + -c ≤ g (t - t₀) at hbound
  rw [level_increment hn p hp hp₂ ν Λ ν₁ A θ hθ₀ hθ₁ C hC R T hR hT t₀ H u f G
    hu henergy hub hf ht P hP c hc]
  change w (x, t) ≤ c + g T + δ
  linarith only [hbound, hgt.2]

set_option linter.unusedVariables false in
/-- The smoothing bound holds on the closed terminal slice of the same homogeneous
replacement. -/
theorem replacement_terminal_trace (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C > (0 : ℝ), ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (t₀ H : ℝ)
      (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) u G f)
      (henergy : HasEnergyOn p (euclideanBall (n := n) R) t₀ (t₀ + T) u G)
      (hub : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
        u z ∈ Icc 0 H)
      (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
        0 ≤ f z)
      (ht : t₀ ≤ t₀ + T) (P : HPath (euclideanBall (n := n) R) t₀ (t₀ + T))
      (hP : ∀ᵐ t ∂timeMeasure t₀ (t₀ + T),
        (fun x => u (x, t.val)) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
          (P.interior t : Space n → ℝ))
      (c : ℝ) (hc : 0 ≤ c) (hcH : c < H) (v : Space n × ℝ → ℝ)
      (Gv : Space n × ℝ → HilbertVec n) (V : HPath (euclideanBall (n := n) R) t₀ (t₀ + T))
      (hv : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) v Gv 0)
      (hV : ∀ᵐ t ∂timeMeasure t₀ (t₀ + T),
        (fun x => v (x, t.val)) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
          (V.interior t : Space n → ℝ))
      (hvb : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
        v z ∈ Icc c H)
      (hv₀ : (V ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
        fun x => max ((P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) x) c)
      (hvl : HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo t₀ (t₀ + T))
        (fun z => v z - H) Gv),
      ∀ᵐ x ∂spatialMeasure (euclideanBall (n := n) (θ * R)),
        (V ⟨t₀ + T, right_mem_Icc.mpr ht⟩ : Space n → ℝ) x ≤ excessLevel n p C R T
          (sliceExcess (euclideanBall (n := n) R) (P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) c) c := by
  obtain ⟨C, hC, hsmooth⟩ := smoothed_replacement hn p hp hp₂ ν Λ ν₁ θ hθ₀ hθ₁
  refine ⟨C, hC, ?_⟩
  intro A _ R T hR hT t₀ H u f G hu henergy hub hf ht P hP c hc hcH v Gv V hv hV hvb hv₀ hvl
  have hsmooth := hsmooth A R T hR hT t₀ H u f G hu henergy hub hf ht P hP c hc hcH v Gv V
    hv hV hvb hv₀ hvl
  let Dθ := euclideanBall (n := n) (θ * R)
  have hθR : Dθ ⊆ euclideanBall R := by
    intro x hx
    exact lt_trans (show spatialLength x < θ * R from hx)
      (mul_lt_of_lt_one_left hR hθ₁)
  let W := spatialRestrictPath hθR V
  let F : ℝ → ValueLp Dθ := IccExtend ht W
  have hF : Continuous F := W.continuous.Icc_extend'
  have hrep : ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + T)),
      (F t : Space n → ℝ) =ᵐ[spatialMeasure Dθ] fun x => v (x, t) := by
    apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
    filter_upwards [spatialRestrictPath_raw hθR V (R := v) (hV.mono fun _ h => h.symm)]
      with t h
    rw [show F t.val = W ⟨t.val, Ioo_subset_Icc_self t.property⟩ from
      IccExtend_of_mem ht W (Ioo_subset_Icc_self t.property)]
    exact h
  let L := excessLevel n p C R T
    (sliceExcess (euclideanBall (n := n) R) (P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) c) c
  let : IsFiniteMeasure (spatialMeasure Dθ) :=
    isFiniteMeasure_restrict.mpr (Analysis.isBounded_euclideanBall (n := n) (θ * R)).measure_lt_top.ne
  have hle (δ : ℝ) (hδ : 0 < δ) :
      ∀ᵐ x ∂spatialMeasure Dθ, F (t₀ + T) x ≤ L + δ := by
    obtain ⟨t₁, ht₁, hwindow⟩ := hsmooth δ hδ
    let k : ValueLp Dθ := constantThreshold (L + δ)
    have hk : ∀ᵐ x ∂spatialMeasure Dθ, k x = L + δ := coeFn_constantThreshold _
    have hsub : Ioo t₁ (t₀ + T) ⊆ Ioo t₀ (t₀ + T) := fun _ h => ⟨ht₁.1.trans h.1, h.2⟩
    have horder : ∀ᵐ t ∂volume.restrict (Ioo t₁ (t₀ + T)),
        ∀ᵐ x ∂spatialMeasure Dθ, F t x ≤ k x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hrep, hwindow] with t heq hb
      filter_upwards [heq, hb, hk] with x hx hbx hkx
      rw [hx, hkx]
      exact hbx
    have hend := Analysis.Internal.Analysis.order_on_closed_interval_of_ae ht₁.2 F (fun _ => k)
      hF.continuousOn continuousOn_const horder (t₀ + T) (right_mem_Icc.mpr ht₁.2.le)
    filter_upwards [hend, hk] with x hx hkx
    simpa only [hkx] using hx
  have hseq (j : ℕ) : ∀ᵐ x ∂spatialMeasure Dθ, F (t₀ + T) x ≤ L + 1 / ((j : ℝ) + 1) :=
    hle _ (by positivity)
  have hlim : Tendsto (fun j : ℕ => L + 1 / ((j : ℝ) + 1)) atTop (𝓝 L) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := L)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hterminal : ∀ᵐ x ∂spatialMeasure Dθ, F (t₀ + T) x ≤ L :=
    (ae_all_iff.mpr hseq).mono fun _ hx => ge_of_tendsto' hlim hx
  rw [show F (t₀ + T) = W ⟨t₀ + T, right_mem_Icc.mpr ht⟩ from
    IccExtend_of_mem ht W (right_mem_Icc.mpr ht)] at hterminal
  filter_upwards [hterminal, restrictValue_ae hθR (V ⟨t₀ + T, right_mem_Icc.mpr ht⟩)]
    with x hx hxeq
  change restrictValue hθR (V ⟨t₀ + T, right_mem_Icc.mpr ht⟩) x ≤ L at hx
  simpa only [hxeq] using hx

end PParabolic.Coefficient.Internal

open Set Filter MeasureTheory
open scoped ENNReal Topology
open PParabolic.Equation.LocalEnergy.Weak
  (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient tendsto_backward_primitive_pairing)
open PParabolic.Equation.Internal.LocalEnergy.Weak
  (tendsto_eLpNorm_joint_average_sub)
open PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (sourceTimeExtension sourceTimeExtension_memLp spatialTimeTranslate_measurePreserving
    memLp_spatialMovingTimeAverage backwardDifference_forced_residual)
open PParabolic.Equation.Internal.LocalEnergy.Weak.Testing
  (backwardTimeAverage backwardTimeAverage_eq_reflected)
open PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized
  (convex_primitive_difference_le nonlinearValue nonlinearGradient nonlinearValue_support
    nonlinearGradient_eq_zero nonlinearTest_memLp nonlinearTest_spatialDistribution mixed_residual_nonpos
    tendsto_integral_mul_fixed)
open PParabolic.Equation.Internal.LocalEnergy.Weak.Trace
  (productTest contDiff_productTest hasCompactSupport_productTest productTest_timeDerivative)
open PParabolic.Analysis.Internal (movingTimeAverage)
open PParabolic.Coefficient.Harnack (hasEnergyOn_comp)

open Set Filter MeasureTheory
open scoped ENNReal Topology
open PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure)
open PParabolic.Equation.Internal.LocalEnergy.Weak
  (ae_spatial_sections exists_enclosing_subcylinder)
open PParabolic.Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)
open PParabolic.FunctionSpaces (spatialMeasure ZeroTraceClass)
open PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison
  (restrictSobolev restrictSobolev_value_ae restrictSobolev_gradient_ae)
open PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli (ae_eq_of_spatial_sections)

open Set Filter MeasureTheory
open scoped ENNReal Topology
open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure)
open PParabolic.FunctionSpaces (spatialMeasure smoothSpatialGradient ZeroTraceClass)
open PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial
  (memLp_cutoff_error continuous_spatialGradient hasCompactSupport_spatialGradient)
open PParabolic.FunctionSpaces.Internal.SobolevTruncation
  (tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated)

open Set Filter MeasureTheory
open scoped ENNReal Topology
open PParabolic.FunctionSpaces (spatialMeasure smoothSpatialGradient SobolevLpPair)
open PParabolic.FunctionSpaces.Internal
  (supportedSmoothPairs supportedSmoothPair memLp_smoothSpatialGradient
    zeroTraceGraph_eq_closure_supportedSmoothPairs)
open PParabolic.FunctionSpaces.Internal.BoundaryTrace
  (boundarySurfaceMeasure exists_boundary_layer_moment_estimate)
open PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison (restrictLp)
open Wiener.LocalEnergy.Singular.Comparison (restrictLp_ae)
open Wiener.BoundaryTrace (layer_lpNorm_of_moment)
open PParabolic.Equation.Internal.LocalEnergy.Weak
  (ae_timeMeasure_iff memLp_timeMeasure_iff)
open PParabolic.Equation.Internal.LocalEnergy.Weak.Trace (tsupport_productTest productTest_spatialGradient)
open PParabolic.FunctionSpaces.Evolution (Time HPath ClosedTime initialTime timeMeasure)
open PParabolic.FunctionSpaces (ValueLp)
open PParabolic.FunctionSpaces.Internal.BoundaryTrace (exists_quantitative_interior_cutoff)
open PParabolic.Analysis.Internal.Analysis (constantThreshold coeFn_constantThreshold)
open scoped InnerProductSpace

namespace PParabolic.Coefficient.Internal

private theorem excess_cylinder_measure {n : ℕ} (D : Set (Space n)) (a b : ℝ) :
    cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b) :=
  Measure.prod_restrict _ _

/-- Two Sobolev profiles of the same value have the same gradient on any
spatial subdomain on which both profiles are defined. -/
private theorem excess_local_profile_gradient {n : ℕ} {p : Exponent} {D E : Set (Space n)}
    (hD : IsOpen D) (hE : IsOpen E) (hED : E ⊆ D)
    (s : Sobolev p hD) (q : Sobolev p hE) {w : Space n → ℝ}
    (hs : (s.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] w)
    (hq : (q.val.fst : Space n → ℝ) =ᵐ[spatialMeasure E] w) :
    (s.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure E] q.val.snd := by
  let r := restrictSobolev p hD hE hED s
  have hqr : r = q := by
    apply Sobolev.value_injective p hE
    apply Lp.ext
    have hs' : (s.val.fst : Space n → ℝ) =ᵐ[spatialMeasure E] w :=
      ae_mono (Measure.restrict_mono hED le_rfl) hs
    exact (restrictSobolev_value_ae p hD hE hED s).trans (hs'.trans hq.symm)
  exact (restrictSobolev_gradient_ae p hD hE hED s).symm.trans
    (congrArg (fun q : Sobolev p hE => (q.val.snd : Space n → HilbertVec n)) hqr).eventuallyEq

/-- A zero-lateral profile controls the full energy of the locally coherent
positive part. Its canonical joint gradient comes from Bochner representatives. -/
private theorem excess_full_energy_from_lateral {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) {w : Space n × ℝ → ℝ} {K J : Space n × ℝ → HilbertVec n}
    (hloc : HasEnergyOnOpen p (spaceTimeCylinder D a b) w K)
    (hlat : HasZeroLateralProfileOn p hD (Ioo a b) w J) :
    HasEnergyOn p D a b w K ∧ HasZeroLateralProfileOn p hD (Ioo a b) w K := by
  let Q := spaceTimeCylinder D a b
  let μx := spatialMeasure D
  let μt := (volume : Measure ℝ).restrict (Ioo a b)
  let μ := cylinderMeasure D a b
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨s, hs, hsrep⟩ := hlat
  let L : SobolevZero p hD →L[ℝ] Lp (HilbertVec n) p.q μx :=
    (WithLp.sndL p.q ℝ _ _).comp (FunctionSpaces.zeroTraceGraph p hD).subtypeL
  have hL : MemLp (fun t => L (s t)) p.q μt := L.comp_memLp' hs
  obtain ⟨e, _, he⟩ := FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
    (μ := μx) (ν := μt) (E := HilbertVec n) p
  let g := e.symm (hL.toLp _)
  have hgrep : ∀ᵐ t ∂μt, (fun x => g (x,t)) =ᵐ[μx] ((s t).val.snd : Space n → HilbertVec n) := by
    filter_upwards [he (hL.toLp _), hL.coeFn_toLp] with t ht ht'
    rw [ht'] at ht
    exact ht.symm
  let : LocallyCompactSpace Q := (hD.prod isOpen_Ioo).locallyCompactSpace
  let E := CompactExhaustion.choice Q
  let S (j : ℕ) := (Subtype.val : Q → Space n × ℝ) '' E j
  have hSc (j : ℕ) : IsCompact (S j) := (E.isCompact j).image continuous_subtype_val
  have hSQ (j : ℕ) : S j ⊆ Q := by
    rintro z ⟨x, _, rfl⟩
    exact x.property
  choose D' hD' hcD' hsD a' b' haa' ha'b' hb'b hSD using
    fun j => exists_enclosing_subcylinder hD hab (hSc j) (hSQ j)
  let Q' (j : ℕ) := spaceTimeCylinder (D' j) (a' j) (b' j)
  have hQsub (j : ℕ) : Q' j ⊆ Q :=
    fun _ hz => ⟨hsD j (subset_closure hz.1), (haa' j).trans hz.2.1, hz.2.2.trans (hb'b j)⟩
  have hcover : Q = ⋃ j, Q' j := by
    apply Subset.antisymm _ (iUnion_subset hQsub)
    intro z hz
    obtain ⟨j, hj⟩ := E.exists_mem ⟨z, hz⟩
    exact mem_iUnion.mpr ⟨j, hSD j ⟨⟨z, hz⟩, hj, rfl⟩⟩
  have hgK : (g : Space n × ℝ → HilbertVec n) =ᵐ[μ] K := by
    change (g : Space n × ℝ → HilbertVec n) =ᵐ[cylinderMeasure D a b] K
    rw [excess_cylinder_measure, show spaceTimeCylinder D a b = Q from rfl, hcover]
    refine (ae_restrict_iUnion_iff Q' (fun y => g y = K y)).mpr fun j => ?_
    have he' := hloc.2.2 _ (hD' j) (hcD' j) _ _ (ha'b' j) fun _ hz =>
      ⟨hsD j hz.1, (haa' j).trans_le hz.2.1, hz.2.2.trans_lt (hb'b j)⟩
    obtain ⟨q, _, hqrep⟩ := HasEnergyOn.Internal.exists_profile (hD' j) ((hcD' j).isBounded.subset subset_closure) he'
    rw [show Q' j = spaceTimeCylinder (D' j) (a' j) (b' j) from rfl, ← excess_cylinder_measure]
    have hμsub : cylinderMeasure (D' j) (a' j) (b' j) ≤ μ := by
      rw [excess_cylinder_measure, show μ = cylinderMeasure D a b from rfl, excess_cylinder_measure]
      exact Measure.restrict_mono (hQsub j) le_rfl
    have hKμ : AEStronglyMeasurable K μ := by
      change AEStronglyMeasurable K (cylinderMeasure D a b)
      rw [excess_cylinder_measure]
      exact hloc.2.1
    apply ae_eq_of_spatial_sections ((Lp.aestronglyMeasurable g).mono_measure hμsub)
      (hKμ.mono_measure hμsub)
    have htsub : (volume : Measure ℝ).restrict (Ioo (a' j) (b' j)) ≤ μt :=
      Measure.restrict_mono (Ioo_subset_Ioo (haa' j).le (hb'b j).le) le_rfl
    filter_upwards [ae_mono htsub hgrep, ae_mono htsub hsrep, hqrep] with t hgt hst hqt
    have hxsub : spatialMeasure (D' j) ≤ μx :=
      Measure.restrict_mono (subset_closure.trans (hsD j)) le_rfl
    have hgt' : (fun x => g (x,t)) =ᵐ[spatialMeasure (D' j)] (s t).val.snd := ae_mono hxsub hgt
    exact hgt'.trans
      ((excess_local_profile_gradient hD (hD' j) (subset_closure.trans (hsD j))
        (ZeroTraceClass.toSobolev p hD (s t)) (q t) hst.1 hqt.1).trans hqt.2)
  have hKrep : ∀ᵐ t ∂μt, ((s t).val.snd : Space n → HilbertVec n) =ᵐ[μx] fun x => K (x,t) := by
    filter_upwards [hgrep, ae_spatial_sections hgK] with t ht hk using ht.symm.trans hk
  let z (t : ℝ) := ZeroTraceClass.toSobolev p hD (s t)
  have hz : MemLp z p.q μt :=
    (ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp_memLp' hs
  have hw : AEStronglyMeasurable w μ := by
    change AEStronglyMeasurable w (cylinderMeasure D a b)
    rw [excess_cylinder_measure]
    exact hloc.1
  refine ⟨Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile hD hbD z hz hw
    ((Lp.memLp g).ae_eq hgK).aestronglyMeasurable ?_, ⟨s, hs, ?_⟩⟩
  · filter_upwards [hsrep, hKrep] with t ht hk using ⟨ht.1, hk⟩
  · filter_upwards [hsrep, hKrep] with t ht hk using ⟨ht.1, hk⟩

private theorem excess_norm_restrict_strip {n : ℕ} {p : Exponent} {D S : Set (Space n)}
    (hS : MeasurableSet S) (v : Lp ℝ p.q (spatialMeasure D)) :
    ‖restrictLp p ℝ (inter_subset_left : D ∩ S ⊆ D) v‖ =
      lpNorm (S.indicator (v : Space n → ℝ)) p.q (spatialMeasure D) := by
  let v' := restrictLp p ℝ (inter_subset_left : D ∩ S ⊆ D) v
  have ha := restrictLp_ae p ℝ (inter_subset_left : D ∩ S ⊆ D) v
  change ‖v'‖ = _
  rw [Lp.norm_def, eLpNorm_congr_ae ha,
    ← toReal_eLpNorm,
    eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, Measure.restrict_restrict hS, inter_comm S D]

private theorem excess_lp_norm_indicator_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {f : α → E}
    (hf : MemLp f p μ) : lpNorm (S.indicator f) p μ ≤ lpNorm f p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_indicator_le f hS.nullMeasurableSet)

/-- A zero-trace spatial class has an Lp boundary strip bound of order
its thickness, uniformly in the class. -/
private theorem excess_zero_trace_layer {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hlD : Analysis.HasLipschitzBoundary D) :
    ∃ B δ₀ : ℝ, 0 < B ∧ 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ →
      ∀ z : SobolevZero p hD,
        lpNorm ({x | Metric.infDist x Dᶜ ≤ δ}.indicator (z.val.fst : Space n → ℝ))
          p.q (spatialMeasure D) ≤ B * δ * ‖z‖ := by
  obtain ⟨C, hC, δ₀, hδ₀, hlayer⟩ := exists_boundary_layer_moment_estimate hn hD hbD hlD p
  let C' := (3 * C) ^ (1 / p.val)
  have hC' : 0 < C' := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨2 * C', δ₀, by positivity, hδ₀, ?_⟩
  intro δ hδ hδsmall z
  let S : ℝ → Set (Space n) := fun r => {x | Metric.infDist x Dᶜ ≤ r}
  have hS (r : ℝ) : MeasurableSet (S r) :=
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  let L : SobolevLpPair p D →L[ℝ] Lp ℝ p.q (spatialMeasure (D ∩ S δ)) :=
    (restrictLp p ℝ inter_subset_left).comp (WithLp.fstL p.q ℝ _ _)
  have hclosed : IsClosed {v : SobolevLpPair p D | ‖L v‖ ≤ (2 * C') * δ * ‖v‖} :=
    isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)
  have hsmooth : supportedSmoothPairs p D ⊆
      {v : SobolevLpPair p D | ‖L v‖ ≤ (2 * C') * δ * ‖v‖} := by
    rintro v ⟨φ, hφ, hcφ, hsφ, rfl⟩
    let V := supportedSmoothPair p D φ hφ hcφ
    have hv : MemLp φ p.q (spatialMeasure D) :=
      (hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict D
    have hg := memLp_smoothSpatialGradient p (D := D) hφ hcφ
    have hva : (V.fst : Space n → ℝ) =ᵐ[spatialMeasure D] φ := hv.coeFn_toLp
    have hga : (V.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D] smoothSpatialGradient φ :=
      hg.coeFn_toLp
    have ht : ((0 : Lp ℝ p.q (boundarySurfaceMeasure D)) : HilbertVec n → ℝ)
        =ᵐ[boundarySurfaceMeasure D] fun ξ => φ ξ.toVec := by
      change _ =ᵐ[(Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict
        (HilbertVec.ofVec '' frontier D)] _
      have hfm : MeasurableSet (HilbertVec.ofVec '' frontier D) :=
        ((HilbertVec.continuousLinearEquivVec n).symm.toHomeomorph.isClosedMap _
          isClosed_frontier).measurableSet
      filter_upwards [Lp.coeFn_zero ℝ p.q (boundarySurfaceMeasure D), ae_restrict_mem hfm]
        with ξ hz hξ
      obtain ⟨x, hx, rfl⟩ := hξ
      rw [hz, Pi.zero_apply]
      exact (image_eq_zero_of_notMem_tsupport (fun hin => (disjoint_left.mp (disjoint_interior_frontier : Disjoint (interior D) (frontier D)))
        (hD.interior_eq.symm ▸ hsφ hin) hx)).symm
    have hl := layer_lpNorm_of_moment p hD φ hφ hcφ _ ht hC hδ
      (hlayer δ hδ hδsmall φ hφ hcφ)
    have hval : lpNorm φ p.q (spatialMeasure D) = ‖V.fst‖ := by
      rw [← toReal_eLpNorm, Lp.norm_def, eLpNorm_congr_ae hva]
    have hgrad : lpNorm (smoothSpatialGradient φ) p.q (spatialMeasure D) = ‖V.snd‖ := by
      rw [← toReal_eLpNorm, Lp.norm_def, eLpNorm_congr_ae hga]
    change ‖L V‖ ≤ (2 * C') * δ * ‖V‖
    change ‖restrictLp p ℝ inter_subset_left V.fst‖ ≤ _
    rw [excess_norm_restrict_strip (hS δ)]
    have hstrip : lpNorm ((S δ).indicator (V.fst : Space n → ℝ)) p.q (spatialMeasure D) =
        lpNorm ((S δ).indicator φ) p.q (spatialMeasure D) := by
      rw [← toReal_eLpNorm,
        ← toReal_eLpNorm,
        eLpNorm_congr_ae (hva.indicator)]
    rw [hstrip]
    simp only [norm_zero, mul_zero, zero_add] at hl
    calc
      _ ≤ C' * (δ * (lpNorm ((S (C * δ)).indicator φ) p.q (spatialMeasure D) +
          lpNorm ((S (C * δ)).indicator (smoothSpatialGradient φ)) p.q (spatialMeasure D))) := hl
      _ ≤ C' * (δ * (‖V.fst‖ + ‖V.snd‖)) := by
        rw [← hval, ← hgrad]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (excess_lp_norm_indicator_le (hS _) hv)
            (excess_lp_norm_indicator_le (hS _) hg)) hδ.le) hC'.le
      _ ≤ (2 * C') * δ * ‖V‖ := by
        calc
          _ ≤ C' * (δ * (‖V‖ + ‖V‖)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add (WithLp.norm_fst_le _ V) (WithLp.norm_snd_le _ V))
              hδ.le) hC'.le
          _ = _ := by ring
  have hz : z.val ∈ closure (supportedSmoothPairs p D) := by
    rw [← zeroTraceGraph_eq_closure_supportedSmoothPairs p hD]
    exact z.property
  have h := closure_minimal hsmooth hclosed hz
  change ‖restrictLp p ℝ inter_subset_left z.val.fst‖ ≤ _ at h
  rwa [excess_norm_restrict_strip (hS δ)] at h

private def excessBackwardAverage {n : ℕ} (h : ℝ) (F : Space n × ℝ → ℝ)
    (z : Space n × ℝ) : ℝ := backwardTimeAverage h (fun t => F (z.1,t)) z.2

private theorem excess_backward_average_memLp_limit {n : ℕ} (p : Exponent)
    (μ : Measure (Space n)) [SFinite μ] {F : Space n × ℝ → ℝ}
    (hF : MemLp F p.q (μ.prod volume))
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) :
    (∀ j, MemLp (excessBackwardAverage (h j) F) p.q (μ.prod volume)) ∧
      Tendsto (fun j => eLpNorm (excessBackwardAverage (h j) F - F) p.q (μ.prod volume))
        atTop (𝓝 0) := by
  let ρ (z : Space n × ℝ) := (z.1, -z.2)
  have hρ : MeasurePreserving ρ (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  let G := F ∘ ρ
  have hG := hF.comp_measurePreserving hρ
  let G' (j : ℕ) (z : Space n × ℝ) := movingTimeAverage (h j) (fun t => G (z.1,t)) z.2
  have hG' (j : ℕ) : MemLp (G' j) p.q (μ.prod volume) :=
    memLp_spatialMovingTimeAverage μ p hG (hh j)
  have he (j : ℕ) : excessBackwardAverage (h j) F = G' j ∘ ρ := by
    funext z
    rw [excessBackwardAverage, backwardTimeAverage_eq_reflected]
    simp only [G', G, ρ, Function.comp_apply]
  refine ⟨fun j => he j ▸ (hG' j).comp_measurePreserving hρ, ?_⟩
  apply (tendsto_eLpNorm_joint_average_sub μ p hG hh ht).congr
  intro j
  rw [he]
  have hpoint : G' j ∘ ρ - F = (G' j - G) ∘ ρ := by
    funext z
    simp only [G, ρ, Function.comp_apply, Pi.sub_apply, neg_neg, Prod.mk.eta]
  rw [hpoint, eLpNorm_comp_measurePreserving ((hG' j).sub hG).aestronglyMeasurable hρ]
  rfl

set_option maxHeartbeats 650000 in
/-- A compact tensor cutoff permits a convex test of a local equation with
an independently specified flux. Backward difference quotients act on the
unaveraged multiplier, so the convexity estimate holds before the limit. -/
private theorem excess_compact_chain {n : ℕ} {p : Exponent} {D : Set (Space n)} {a b : ℝ}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {w f : Space n × ℝ → ℝ} {Y F : Space n × ℝ → HilbertVec n}
    (hw : HasEnergyOn p D a b w Y) (hw2 : MemLp w 2 (cylinderMeasure D a b))
    (hf : MemLp f ∞ (cylinderMeasure D a b)) (hF : MemLp F p.dual.q (cylinderMeasure D a b))
    (hres : ∀ ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a b),
      (∫ z, -w z * testTimeDerivative ψ.val z + inner ℝ (F z) (testSpatialGradient ψ.val z) -
        f z * ψ.val z ∂cylinderMeasure D a b) ≤ 0)
    {χ : Space n → ℝ} {η : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hs : tsupport (productTest χ η) ⊆ spaceTimeCylinder D a b)
    (hχ0 : ∀ x, 0 ≤ χ x) (hη0 : ∀ t, 0 ≤ η t)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hN0 : ∀ r, 0 ≤ N r)
    (hN1 : ∀ r, N r ≤ 1) {C : ℝ} (hC : ∀ r, |deriv N r| ≤ C)
    (hJ : ∀ x, HasDerivAt J (N x) x) (hJ0 : J 0 = 0) (hJm : ConvexOn ℝ univ J) :
    let φ := productTest χ η;
    -(∫ z, J (w z) * testTimeDerivative φ z ∂cylinderMeasure D a b) +
      (∫ z, inner ℝ (F z) (nonlinearGradient φ N w Y z) ∂cylinderMeasure D a b) ≤
      (∫ z, f z * nonlinearValue φ N w z ∂cylinderMeasure D a b) := by
  dsimp only
  let μx := (volume : Measure (Space n)).restrict D
  let μ := μx.prod (volume : Measure ℝ)
  let μc := cylinderMeasure D a b
  let E := (univ : Set (Space n)) ×ˢ Ioo a b
  have hE : MeasurableSet E := MeasurableSet.univ.prod measurableSet_Ioo
  have hμc : μ.restrict E = μc := by
    change (μx.prod volume).restrict (univ ×ˢ Ioo a b) = μc
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μc :=
    inferInstanceAs (IsFiniteMeasure (μx.prod ((volume : Measure ℝ).restrict (Ioo a b))))
  let φ := productTest χ η
  have hφ := contDiff_productTest hχ hη
  have hcφ := hasCompactSupport_productTest hcχ hcη
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφ0 (z : Space n × ℝ) : 0 ≤ φ z := mul_nonneg (hχ0 z.1) (hη0 z.2)
  let U := sourceTimeExtension a b w
  let B (i : Fin n) := sourceTimeExtension a b (fun z => F z i)
  let R := sourceTimeExtension a b f
  have hU := sourceTimeExtension_memLp w hw.value_memLp
  have hU2 := sourceTimeExtension_memLp w hw2
  have hUi := sourceTimeExtension_memLp w
    (memLp_one_iff_integrable.mpr (hw.value_memLp.integrable p.q_one_lt.le))
  have hB (i : Fin n) := sourceTimeExtension_memLp _ (hF.eval_piLp i)
  have hR := sourceTimeExtension_memLp f (hf.mono_exponent (le_top : p.dual.q ≤ ⊤))
  have hR2 := sourceTimeExtension_memLp f (hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤))
  have heq_inner (v g : HilbertVec n) : inner ℝ v g = ∑ i, v i * g i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hres' (ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a b))
      (_ : ∀ z, 0 ≤ ψ.val z) :
      (∫ z, -U z * testTimeDerivative ψ.val z +
        (∑ i, B i z * testSpatialGradient ψ.val z i) - R z * ψ.val z ∂μ) ≤ 0 := by
    have he : (fun z => -U z * testTimeDerivative ψ.val z +
        (∑ i, B i z * testSpatialGradient ψ.val z i) - R z * ψ.val z) =
        E.indicator (fun z => -w z * testTimeDerivative ψ.val z +
          inner ℝ (F z) (testSpatialGradient ψ.val z) - f z * ψ.val z) := by
      funext z
      by_cases hz : z ∈ E
      · have hz' : z ∈ (univ : Set (Space n)) ×ˢ Ioo a b := hz
        simp only [U, B, R, sourceTimeExtension, indicator_of_mem hz, indicator_of_mem hz', heq_inner]
      · have hz' : z ∉ (univ : Set (Space n)) ×ˢ Ioo a b := hz
        simp only [U, B, R, sourceTimeExtension, indicator_of_notMem hz, indicator_of_notMem hz',
          neg_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
    rw [he, integral_indicator hE, hμc]
    exact hres ψ
  let ψ := nonlinearValue φ N w
  let Z := nonlinearGradient φ N w Y
  have hEN := hasEnergyOn_comp hD hbD hw hN hC
  have hbound : ∀ᵐ z ∂μc, ‖N (w z)‖ ≤ 1 :=
    Eventually.of_forall fun z => by simpa only [Real.norm_of_nonneg (hN0 _)] using hN1 (w z)
  have hid (s : ℝ) : |deriv (id : ℝ → ℝ) s| ≤ 1 := by simp
  have htest := nonlinearTest_memLp hD hbD hEN 1 hbound φ hφ1 hcφ hs id contDiff_id hid
  have hgrad := nonlinearTest_spatialDistribution hD hbD hEN 1 hbound φ hφ1 hcφ hs id contDiff_id hid
  have heval : nonlinearValue φ id (fun z => N (w z)) = ψ := rfl
  have hegrad : nonlinearGradient φ id (fun z => N (w z)) (fun z => deriv N (w z) • Y z) = Z := by
    funext z
    simp only [Z, nonlinearGradient, id_eq, deriv_id, mul_one, smul_smul]
  rw [heval, hegrad] at htest hgrad
  have hμ : μ ≤ (volume : Measure (Space n × ℝ)) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hψ := htest.1.mono_measure hμ
  have hZ := htest.2.mono_measure hμ
  have hψ0 : ∀ᵐ z ∂volume, 0 ≤ ψ z :=
    Eventually.of_forall fun z => mul_nonneg (hφ0 z) (hN0 _)
  have hsψ := nonlinearValue_support φ N w
  let h (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hh (j : ℕ) : 0 < h j := by dsimp only [h]; positivity
  have ht : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hBm, hBt⟩ := forall_and.mp
    (fun i => excess_backward_average_memLp_limit p.dual μx (hB i) hh ht)
  obtain ⟨hRm, hRt⟩ := excess_backward_average_memLp_limit p.dual μx hR hh ht
  have hRm2 := (excess_backward_average_memLp_limit (⟨2, by norm_num⟩ : Exponent)
    μx (by simpa only [Exponent.q, ENNReal.ofReal_ofNat] using hR2) hh ht).1
  let A (j : ℕ) (z : Space n × ℝ) := (h j)⁻¹ * (U z - U (z.1,z.2 - h j))
  have hAm (j : ℕ) : MemLp (A j) 2 μ := by
    have hmp := spatialTimeTranslate_measurePreserving μx (-h j)
    have hshift : MemLp (fun z => U (z.1,z.2 - h j)) 2 μ := by
      convert hU2.comp_measurePreserving hmp using 1
      funext z
      simp only [Function.comp_apply, sub_eq_add_neg, U]
    exact ((hU2.sub hshift).const_mul _)
  have hJ1 (r : ℝ) : |deriv J r| ≤ 1 := by rw [(hJ r).deriv, abs_of_nonneg (hN0 _)]; exact hN1 _
  have hJc : ContDiff ℝ 1 J := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun r => (hJ r).differentiableAt, ?_⟩
    rw [show deriv J = N from funext (fun r => (hJ r).deriv)]
    exact hN.continuous
  let Jχ (z : Space n × ℝ) := χ z.1 * J (U z)
  have hJU : MemLp (fun z => J (U z)) 1 μ := by
    have hLip := FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hJc hJ1
    apply hUi.norm.mono' (hJc.continuous.comp_aestronglyMeasurable hUi.aestronglyMeasurable)
    filter_upwards with z
    have h := hLip.dist_le_mul (U z) 0
    simpa only [dist_zero_right, hJ0, Real.toNNReal_one, NNReal.coe_one, one_mul] using h
  obtain ⟨M, hM⟩ := hcχ.exists_bound_of_continuous hχ.continuous
  have hJχ : Integrable Jχ μ :=
    (memLp_one_iff_integrable.mp hJU).bdd_mul
      (hχ.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hM z.1)
  have hprime₀ := (tendsto_backward_primitive_pairing μx Jχ hJχ η
      (hη.of_le (by simp)) hcη).comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hh⟩)
  have hprimEq (j : ℕ) :
      (∫ z, (h j)⁻¹ * (Jχ z - Jχ (z.1,z.2-h j)) * η z.2 ∂μ) =
      ∫ z, (h j)⁻¹ * (J (U z) - J (U (z.1,z.2-h j))) * φ z ∂μ := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [Jχ, φ, productTest]
    ring
  have hprime := hprime₀.congr hprimEq
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hψp : MemLp ψ p.q μ := by
    have hψc : MemLp ψ p.q μc := by
      obtain ⟨L, hL⟩ := hcφ.exists_bound_of_continuous hφ.continuous
      refine MemLp.of_bound (hφ.continuous.aestronglyMeasurable.mul
        (hN.continuous.comp_aestronglyMeasurable hw.value_memLp.aestronglyMeasurable)) L ?_
      filter_upwards with z
      change ‖φ z * N (w z)‖ ≤ L
      rw [norm_mul, Real.norm_of_nonneg (hN0 _)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hN1 _)).trans (hL z)
    have hψv : MemLp ψ p.q (volume.restrict (spaceTimeCylinder D a b)) := by
      rw [show volume.restrict (spaceTimeCylinder D a b) = μc from
        (Measure.prod_restrict D (Ioo a b)).symm]
      exact hψc
    exact (Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_global_of_support
      (hD.measurableSet.prod measurableSet_Ioo) hψv (hsψ.trans hs)).mono_measure hμ
  have hFluxLim (i : Fin n) :
      Tendsto (fun j => ∫ z, excessBackwardAverage (h j) (B i) z * Z z i ∂μ) atTop
        (𝓝 (∫ z, B i z * Z z i ∂μ)) := by
    simpa only [mul_comm (Z _ i)] using
      tendsto_integral_mul_fixed (hZ.eval_piLp i) (hB i) (hBm i) (hBt i)
  have hSourceLim :
      Tendsto (fun j => ∫ z, excessBackwardAverage (h j) R z * ψ z ∂μ) atTop
        (𝓝 (∫ z, R z * ψ z ∂μ)) := by
    simpa only [mul_comm (ψ _)] using tendsto_integral_mul_fixed hψp hR hRm hRt
  have hclose : ∀ᶠ j in atTop, tsupport φ ⊆ spaceTimeCylinder D (a + h j) b := by
    have hχproj : Prod.snd '' tsupport φ ⊆ Ioo a b := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hs hz).2
    have hcompact : IsCompact ((Prod.snd : Space n × ℝ → ℝ) '' tsupport φ) :=
      hcφ.isCompact.image continuous_snd
    by_cases hne : (Prod.snd '' tsupport φ).Nonempty
    · obtain ⟨t, htm, htle⟩ := hcompact.exists_isMinOn hne (f := id) continuousOn_id
      filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr (hχproj htm).1))] with j hj
      intro z hz
      have htz : t ≤ z.2 := htle (mem_image_of_mem _ hz)
      exact ⟨(hs hz).1, by linarith only [hj, htz], (hs hz).2.2⟩
    · exact Eventually.of_forall fun j z hz => (hne ⟨z.2, mem_image_of_mem _ hz⟩).elim
  have hdis : ∀ᶠ j in atTop,
      (∫ z, (h j)⁻¹ * (J (U z) - J (U (z.1,z.2-h j))) * φ z ∂μ) +
        (∑ i, ∫ z, excessBackwardAverage (h j) (B i) z * Z z i ∂μ) -
        (∫ z, excessBackwardAverage (h j) R z * ψ z ∂μ) ≤ 0 := by
    filter_upwards [hclose] with j hj
    have hr2 : MemLp (excessBackwardAverage (h j) R) 2 μ := by
      simpa only [Exponent.q, ENNReal.ofReal_ofNat] using hRm2 j
    have hq := mixed_residual_nonpos p hD (tsupport φ) hcφ.isCompact hj ψ Z hsψ
      htest.1 htest.2 hψ0 hgrad (A j - excessBackwardAverage (h j) R)
      (fun i => excessBackwardAverage (h j) (B i)) ((hAm j).sub hr2)
      (fun i => hBm i j) (fun ζ hζ => by
        have htest := (backwardDifference_forced_residual p U B R hU
          (memLp_one_iff_integrable.mp hUi) hB hR hres' (hh j) ζ hζ).2
        refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans_le htest
        dsimp only [A, excessBackwardAverage, Pi.sub_apply]
        ring)
    have hAi : Integrable (fun z => A j z * ψ z) μ := (hAm j).integrable_mul hψ
    have hRi : Integrable (fun z => excessBackwardAverage (h j) R z * ψ z) μ :=
      hr2.integrable_mul hψ
    have hprimI : Integrable
        (fun z => (h j)⁻¹ * (J (U z) - J (U (z.1,z.2-h j))) * φ z) μ := by
      have hJU' := memLp_one_iff_integrable.mp hJU
      have hshift : Integrable (fun z => J (U (z.1,z.2-h j))) μ := by
        convert (spatialTimeTranslate_measurePreserving μx (-h j)).integrable_comp_of_integrable
          hJU' using 1
        funext z
        simp only [Function.comp_apply, sub_eq_add_neg]
      obtain ⟨K, hK⟩ := hcφ.exists_bound_of_continuous hφ.continuous
      exact ((hJU'.sub hshift).const_mul (h j)⁻¹).mul_bdd
        hφ.continuous.aestronglyMeasurable (Eventually.of_forall hK)
    have hle : (∫ z, (h j)⁻¹ * (J (U z) - J (U (z.1,z.2-h j))) * φ z ∂μ) ≤
        ∫ z, A j z * ψ z ∂μ := by
      apply integral_mono_ae hprimI hAi
      filter_upwards with z
      by_cases hz : z ∈ tsupport φ
      · have hzE : z ∈ E := ⟨mem_univ _, (hs hz).2⟩
        have hUw : U z = w z := indicator_of_mem hzE _
        have h := convex_primitive_difference_le hJ hJm (U (z.1,z.2-h j)) (U z)
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hh j).le)) (hφ0 z)).trans_eq ?_
        dsimp only [A, ψ, nonlinearValue]
        rw [hUw]
        ring
      · simp only [A, ψ, nonlinearValue, image_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero, le_refl]
    have hsum : Integrable (fun z => ∑ i, excessBackwardAverage (h j) (B i) z * Z z i) μ :=
      integrable_finsetSum _ (fun i _ => (hBm i j).integrable_mul (hZ.eval_piLp i))
    have he : (fun z => (A j - excessBackwardAverage (h j) R) z * ψ z +
        ∑ i, excessBackwardAverage (h j) (B i) z * Z z i) =
        fun z => A j z * ψ z + (∑ i, excessBackwardAverage (h j) (B i) z * Z z i) -
          excessBackwardAverage (h j) R z * ψ z := by
      funext z
      simp only [Pi.sub_apply]
      ring
    have hneg := hq.2.2
    rw [he] at hneg
    have heq : (∫ z, A j z * ψ z + (∑ i, excessBackwardAverage (h j) (B i) z * Z z i) -
          excessBackwardAverage (h j) R z * ψ z ∂μ) =
        (∫ z, A j z * ψ z ∂μ) + (∑ i, ∫ z, excessBackwardAverage (h j) (B i) z * Z z i ∂μ) -
          (∫ z, excessBackwardAverage (h j) R z * ψ z ∂μ) := by
      calc
        _ = (∫ z, A j z * ψ z + (∑ i, excessBackwardAverage (h j) (B i) z * Z z i) ∂μ) -
            (∫ z, excessBackwardAverage (h j) R z * ψ z ∂μ) :=
          integral_sub (hAi.add hsum) hRi
        _ = _ := by
          have hpair (i : Fin n) : Integrable
              (fun z => excessBackwardAverage (h j) (B i) z * Z z i) μ :=
            (hBm i j).integrable_mul (hZ.eval_piLp i)
          have hpairSum :
              (∫ z, ∑ i, excessBackwardAverage (h j) (B i) z * Z z i ∂μ) =
                ∑ i, ∫ z, excessBackwardAverage (h j) (B i) z * Z z i ∂μ :=
            integral_finsetSum Finset.univ (fun i _ => hpair i)
          rw [integral_add hAi hsum, hpairSum]
    rw [heq] at hneg
    linarith only [hle, hneg]
  have hlim := le_of_tendsto
    ((hprime.add (tendsto_finsetSum Finset.univ (fun i _ => hFluxLim i))).sub hSourceLim) hdis
  have hset (z : Space n × ℝ) (hz : z ∉ E) : z ∉ tsupport φ :=
    fun hzs => hz ⟨mem_univ _, (hs hzs).2⟩
  have hUeq : U =ᵐ[μc] w := by
    rw [← hμc]
    filter_upwards [ae_restrict_mem hE] with z hz using indicator_of_mem hz w
  have hRe : R =ᵐ[μc] f := by
    rw [← hμc]
    filter_upwards [ae_restrict_mem hE] with z hz using indicator_of_mem hz f
  have hBe (i : Fin n) : B i =ᵐ[μc] fun z => F z i := by
    rw [← hμc]
    filter_upwards [ae_restrict_mem hE] with z hz using indicator_of_mem hz _
  have htime : (∫ z, Jχ z * deriv η z.2 ∂μ) =
      ∫ z, J (w z) * testTimeDerivative φ z ∂μc := by
    have hpt (z : Space n × ℝ) :
        Jχ z * deriv η z.2 = J (U z) * testTimeDerivative φ z := by
      rw [productTest_timeDerivative hχ hη]
      dsimp only [Jχ]
      ring
    simp_rw [hpt]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := E) (fun z hz => by
      rw [Equation.Internal.LocalEnergy.Weak.Renormalized.testTimeDerivative_eq_zero_of_notMem_tsupport
        (hset z hz), mul_zero]), hμc]
    exact integral_congr_ae (hUeq.mono fun z hz => congrArg (fun r => J r * testTimeDerivative φ z) hz)
  have hsource : (∫ z, R z * ψ z ∂μ) = ∫ z, f z * ψ z ∂μc := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := E) (fun z hz => by
      have hpz : ψ z = 0 := Function.notMem_support.mp (fun h => hset z hz (hsψ h))
      rw [hpz, mul_zero]), hμc]
    exact integral_congr_ae (hRe.mono fun z hz => congrArg (· * ψ z) hz)
  have hflux : (∑ i, ∫ z, B i z * Z z i ∂μ) = ∫ z, inner ℝ (F z) (Z z) ∂μc := by
    have hμc' : cylinderMeasure D a b ≤ μ := by
      change μc ≤ μ
      rw [← hμc]
      exact Measure.restrict_le_self
    have hi (i : Fin n) : Integrable (fun z => F z i * Z z i) μc :=
      (hF.eval_piLp i).integrable_mul ((hZ.mono_measure hμc').eval_piLp i)
    simp_rw [heq_inner]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := E) (fun z hz => by
      change B i z * nonlinearGradient φ N w Y z i = 0
      rw [nonlinearGradient_eq_zero φ N w Y (hset z hz), PiLp.zero_apply, mul_zero]), hμc]
    exact integral_congr_ae ((hBe i).mono fun z hz => congrArg (· * Z z i) hz)
  rw [htime, hflux, hsource] at hlim
  exact le_of_sub_nonpos hlim

private theorem excess_cutoff_bound {n : ℕ} {p : Exponent} {D : Set (Space n)}
    (hD : IsOpen D) {a b : ℝ} {w : Space n × ℝ → ℝ} (hw : MemLp w p.q (cylinderMeasure D a b))
    (s : ℝ → SobolevZero p hD) (_hs : MemLp s p.q (volume.restrict (Ioo a b)))
    (hs' : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((s t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => w (x,t))
    {χ : Space n → ℝ} (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    {δ C B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hgrad : ∀ x, ‖smoothSpatialGradient χ x‖ ≤ C / δ)
    (hgrad0 : ∀ x ∈ D, δ < Metric.infDist x Dᶜ → smoothSpatialGradient χ x = 0)
    (hstrip : ∀ z : SobolevZero p hD,
      lpNorm ({x | Metric.infDist x Dᶜ ≤ δ}.indicator (z.val.fst : Space n → ℝ))
        p.q (spatialMeasure D) ≤ B * δ * ‖z‖) :
    let V (z : Space n × ℝ) := w z • smoothSpatialGradient χ z.1;
    MemLp V p.q (cylinderMeasure D a b) ∧
      eLpNorm V p.q (cylinderMeasure D a b) ≤ ENNReal.ofReal (C * B) *
        eLpNorm s p.q (volume.restrict (Ioo a b)) := by
  dsimp only
  let μx := spatialMeasure D
  let μt := (volume : Measure ℝ).restrict (Ioo a b)
  let μ := cylinderMeasure D a b
  let V (z : Space n × ℝ) := w z • smoothSpatialGradient χ z.1
  have hVm : MemLp V p.q μ := hw.of_le_mul (c := C / δ)
    (hw.aestronglyMeasurable.smul ((continuous_spatialGradient hχ).comp continuous_fst).aestronglyMeasurable)
    (Eventually.of_forall fun z => by
      change ‖w z • smoothSpatialGradient χ z.1‖ ≤ C / δ * ‖w z‖
      rw [norm_smul, mul_comm (C / δ)]
      exact mul_le_mul_of_nonneg_left (hgrad z.1) (norm_nonneg _))
  refine ⟨hVm, ?_⟩
  let S : Set (Space n) := {x | Metric.infDist x Dᶜ ≤ δ}
  have hS : MeasurableSet S := (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  let v (t : ℝ) := ZeroTraceClass.toSobolev p hD (s t)
  let W (t : ℝ) : Lp (HilbertVec n) p.q μx :=
    (memLp_cutoff_error (v t) hχ hcχ).toLp (fun x => (v t).val.fst x • smoothSpatialGradient χ x)
  have hW : ∀ᵐ t ∂μt, (W t : Space n → HilbertVec n) =ᵐ[μx] fun x => V (x,t) := by
    filter_upwards [hs'] with t ht
    filter_upwards [(memLp_cutoff_error (v t) hχ hcχ).coeFn_toLp, ht] with x hx hval
    exact hx.trans (congrArg (fun r : ℝ => r • smoothSpatialGradient χ x) hval)
  have hWbound (t : ℝ) : ‖W t‖ ≤ C * B * ‖s t‖ := by
    let m := (s t).val.fst
    have hm : MemLp (S.indicator (m : Space n → ℝ)) p.q μx := (Lp.memLp m).indicator hS.nullMeasurableSet
    have hnorm : (fun x => ‖(v t).val.fst x • smoothSpatialGradient χ x‖) ≤ᵐ[μx]
        fun x => ‖(C / δ) • S.indicator (m : Space n → ℝ) x‖ := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      by_cases hxs : x ∈ S
      · rw [indicator_of_mem hxs, norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hC hδ.le),
          mul_comm (C / δ)]
        exact mul_le_mul_of_nonneg_left (hgrad x) (norm_nonneg _)
      · rw [indicator_of_notMem hxs, hgrad0 x hx (lt_of_not_ge hxs), smul_zero, smul_zero]
        simp only [norm_zero, le_refl]
    have hn' : ‖W t‖ ≤ C / δ * lpNorm (S.indicator (m : Space n → ℝ)) p.q μx := by
      dsimp only [W]
      rw [Lp.norm_toLp]
      calc
        _ ≤ (eLpNorm (fun x => (C / δ) • S.indicator (m : Space n → ℝ) x) p.q μx).toReal :=
          ENNReal.toReal_mono (hm.const_smul (C / δ)).eLpNorm_ne_top
            (eLpNorm_mono_ae (memLp_cutoff_error (v t) hχ hcχ).aestronglyMeasurable hnorm)
        _ = _ := by
          change (eLpNorm ((C / δ) • S.indicator (m : Space n → ℝ)) p.q μx).toReal = _
          rw [toReal_eLpNorm]
          change lpNorm ((C / δ) • S.indicator (m : Space n → ℝ)) p.q μx = _
          rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (div_nonneg hC hδ.le)]
    calc
      _ ≤ C / δ * (B * δ * ‖s t‖) :=
        hn'.trans (mul_le_mul_of_nonneg_left (hstrip (s t)) (div_nonneg hC hδ.le))
      _ = _ := by field_simp
  change eLpNorm V p.q (μx.prod μt) ≤ _
  have hnormEq := Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
    p.q_lt_top.ne hVm.aestronglyMeasurable W hW
  have hWmeas : AEStronglyMeasurable W μt :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hnormEq ▸ hVm.eLpNorm_ne_top)
  rw [hnormEq]
  have hnorm : (fun t => ‖W t‖) ≤ᵐ[μt] fun t => ‖(C * B) • s t‖ :=
    Eventually.of_forall fun t => by
      change ‖W t‖ ≤ ‖(C * B) • s t‖
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hC hB)]
      exact hWbound t
  exact (eLpNorm_mono_ae hWmeas hnorm).trans_eq (by
    change eLpNorm ((C * B) • s) p.q μt = _
    rw [eLpNorm_const_smul (C * B) s p.q μt, Real.enorm_of_nonneg (mul_nonneg hC hB)])

/-- Localization for compactly supported integrands on two cylinders. -/
private theorem excess_integral_localize {n : ℕ} {D E : Set (Space n)} {a b c d : ℝ}
    (h : Space n × ℝ → ℝ)
    (h₁ : ∀ z ∉ spaceTimeCylinder D a b, h z = 0)
    (h₂ : ∀ z ∉ spaceTimeCylinder E c d, h z = 0) :
    (∫ z, h z ∂cylinderMeasure D a b) = ∫ z, h z ∂cylinderMeasure E c d := by
  rw [excess_cylinder_measure, excess_cylinder_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂]

set_option maxHeartbeats 650000 in
/-- Compact sign testing, followed by removal of the monotone pairing.
Only the flux on the positive set enters the cutoff error. -/
private theorem excess_local_sign {n : ℕ} {p : Exponent} {D : Set (Space n)} {a b : ℝ}
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) (hab : a < b)
    {w f : Space n × ℝ → ℝ} {Y F Fpos : Space n × ℝ → HilbertVec n}
    (hw : HasEnergyOnOpen p (spaceTimeCylinder D a b) w Y)
    (hw2 : MemLp w 2 (cylinderMeasure D a b))
    (hf : MemLp f ∞ (cylinderMeasure D a b))
    (hf0 : ∀ᵐ z ∂cylinderMeasure D a b, 0 ≤ f z)
    (hF : ∀ (E : Set (Space n)) (c d : ℝ), IsOpen E → IsCompact (closure E) →
      c < d → closure E ×ˢ Icc c d ⊆ spaceTimeCylinder D a b →
      MemLp F p.dual.q (cylinderMeasure E c d))
    (hFpos : ∀ z, 0 < w z → Fpos z = F z)
    (hmono : ∀ᵐ z ∂cylinderMeasure D a b, 0 ≤ inner ℝ (F z) (Y z))
    (hres : ∀ ψ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a b),
      (∫ z, -w z * testTimeDerivative ψ.val z + inner ℝ (F z) (testSpatialGradient ψ.val z) -
        f z * ψ.val z ∂cylinderMeasure D a b) ≤ 0)
    {χ : Space n → ℝ} {η : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo a b)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hη0 : ∀ t, 0 ≤ η t)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    (hNoff : ∀ r ≤ 0, N r = 0) (hNm : Monotone N)
    {C : ℝ} (hC : ∀ r, |deriv N r| ≤ C)
    (hJ : ∀ x, HasDerivAt J (N x) x) (hJ0 : J 0 = 0) (hJm : ConvexOn ℝ univ J) :
    -(∫ z, J (w z) * (χ z.1 * deriv η z.2) ∂cylinderMeasure D a b) +
      (∫ z, inner ℝ (Fpos z) ((N (w z) * η z.2) • smoothSpatialGradient χ z.1)
        ∂cylinderMeasure D a b) ≤
      (∫ z, f z * η z.2 ∂cylinderMeasure D a b) := by
  let φ := productTest χ η
  have hcφ := hasCompactSupport_productTest hcχ hcη
  have hsφ : tsupport φ ⊆ spaceTimeCylinder D a b :=
    tsupport_productTest.trans (prod_mono hsχ hsη)
  have hφ1 : ContDiff ℝ 1 φ := (contDiff_productTest hχ hη).of_le (by simp)
  obtain ⟨E, hE, hEc, hED, c, d, hac, hcd, hdb, hφE⟩ :=
    exists_enclosing_subcylinder hD hab hcφ.isCompact hsφ
  have hfit : closure E ×ˢ Icc c d ⊆ spaceTimeCylinder D a b :=
    fun z hz => ⟨hED hz.1, hac.trans_le hz.2.1, hz.2.2.trans_lt hdb⟩
  let Q := spaceTimeCylinder D a b
  let Q' := spaceTimeCylinder E c d
  have hsub : Q' ⊆ Q := fun z hz => hfit ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  let μ := cylinderMeasure D a b
  let μ' := cylinderMeasure E c d
  let : IsFiniteMeasure (spatialMeasure E) :=
    isFiniteMeasure_restrict.mpr (hEc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo c d) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ' := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure E).prod ((volume : Measure ℝ).restrict (Ioo c d))))
  have hμ : μ' ≤ μ := by
    change cylinderMeasure E c d ≤ cylinderMeasure D a b
    rw [excess_cylinder_measure, excess_cylinder_measure]
    exact Measure.restrict_mono hsub le_rfl
  have hw' := hw.2.2 E hE hEc c d hcd hfit
  have hF' := hF E c d hE hEc hcd hfit
  have hEq (ψ : Analysis.smoothTestSubmodule Q') :
      (∫ z, -w z * testTimeDerivative ψ.val z + inner ℝ (F z) (testSpatialGradient ψ.val z) -
        f z * ψ.val z ∂μ') ≤ 0 := by
    let ψ' : Analysis.smoothTestSubmodule Q :=
      ⟨ψ.val, ψ.property.1, ψ.property.2.1, ψ.property.2.2.trans hsub⟩
    have hz (z : Space n × ℝ) (hz : z ∉ tsupport ψ.val) :
        -w z * testTimeDerivative ψ.val z + inner ℝ (F z) (testSpatialGradient ψ.val z) -
          f z * ψ.val z = 0 := by
      have hd : testSpatialGradient ψ.val z = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ ψ.val z (FunctionSpaces.Internal.basisVec i, 0) = 0
        rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
      rw [hd, Equation.Internal.LocalEnergy.Weak.Renormalized.testTimeDerivative_eq_zero_of_notMem_tsupport hz,
        image_eq_zero_of_notMem_tsupport hz, inner_zero_right, mul_zero, mul_zero, zero_add, sub_zero]
    rw [excess_integral_localize (D := E) (E := D) (c := a) (d := b) _ (fun z hz' =>
      hz z (fun h => hz' (ψ.property.2.2 h))) (fun z hz' =>
      hz z (fun h => hz' (hsub (ψ.property.2.2 h))))]
    exact hres ψ'
  have hchain := excess_compact_chain hE (hEc.isBounded.subset subset_closure)
    hw' (hw2.mono_measure hμ) (hf.mono_measure hμ) hF' hEq hχ hcχ hη hcη hφE
    (fun x => (hχ01 x).1) hη0 hN hN0 hN1 hC hJ hJ0 hJm
  let M (z : Space n × ℝ) := inner ℝ (F z) ((φ z * deriv N (w z)) • Y z)
  let X (z : Space n × ℝ) := inner ℝ (F z) (N (w z) • testSpatialGradient φ z)
  have hφtop : MemLp φ ∞ μ' := hφ1.continuous.memLp_of_hasCompactSupport hcφ
  have hM : Integrable M μ' := by
    have hv := FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound
      hw'.value_memLp.aestronglyMeasurable hw'.gradient_memLp hN hC
    apply (Analysis.Internal.integrable_dual_inner p hF' (hφtop.smul hv)).congr
    filter_upwards with z
    change inner ℝ (F z) (φ z • (deriv N (w z) • Y z)) = M z
    rw [smul_smul]
  have hX : Integrable X μ' := by
    have hNv : MemLp (fun z => N (w z)) ∞ μ' :=
      MemLp.of_bound (hN.continuous.comp_aestronglyMeasurable hw'.value_memLp.aestronglyMeasurable) 1
        (Eventually.of_forall fun z => by simpa only [Real.norm_of_nonneg (hN0 _)] using hN1 (w z))
    exact Analysis.Internal.integrable_dual_inner p hF'
      (hNv.smul (Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hφ1 hcφ p.q μ'))
  have hM0 : 0 ≤ ∫ z, M z ∂μ' := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono hμ hmono] with z hz
    dsimp only [M]
    rw [inner_smul_right]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hχ01 z.1).1 (hη0 z.2)) hNm.deriv_nonneg) hz
  change -(∫ z, J (w z) * testTimeDerivative φ z ∂μ') +
    (∫ z, inner ℝ (F z) (nonlinearGradient φ N w Y z) ∂μ') ≤ _ at hchain
  have hdecomp : (fun z => inner ℝ (F z) (nonlinearGradient φ N w Y z)) = (fun z => M z + X z) := by
    funext z
    simp only [nonlinearGradient, inner_add_right, M, X]
  rw [hdecomp, integral_add hM hX] at hchain
  have hsmall : -(∫ z, J (w z) * testTimeDerivative φ z ∂μ') + (∫ z, X z ∂μ') ≤
      ∫ z, f z * nonlinearValue φ N w z ∂μ' := by
    linarith only [hchain, hM0]
  have hoff {z : Space n × ℝ} (hz : z ∉ tsupport φ) : testSpatialGradient φ z = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ φ z (FunctionSpaces.Internal.basisVec i, 0) = 0
    rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
  rw [excess_integral_localize (D := E) (E := D) (c := a) (d := b)
      (fun z => J (w z) * testTimeDerivative φ z)
      (fun z hz => by rw [Equation.Internal.LocalEnergy.Weak.Renormalized.testTimeDerivative_eq_zero_of_notMem_tsupport
        (fun h => hz (hφE h)), mul_zero])
      (fun z hz => by rw [Equation.Internal.LocalEnergy.Weak.Renormalized.testTimeDerivative_eq_zero_of_notMem_tsupport
        (fun h => hz (hsφ h)), mul_zero]),
    excess_integral_localize (D := E) (E := D) (c := a) (d := b) X
      (fun z hz => by simp only [X, hoff (fun h => hz (hφE h)), smul_zero, inner_zero_right])
      (fun z hz => by simp only [X, hoff (fun h => hz (hsφ h)), smul_zero, inner_zero_right]),
    excess_integral_localize (D := E) (E := D) (c := a) (d := b)
      (fun z => f z * nonlinearValue φ N w z)
      (fun z hz => by
        have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hφE h))
        rw [nonlinearValue, hφz, zero_mul, mul_zero])
      (fun z hz => by
        have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hsφ h))
        rw [nonlinearValue, hφz, zero_mul, mul_zero])] at hsmall
  have hXeq (z : Space n × ℝ) : X z =
      inner ℝ (Fpos z) ((N (w z) * η z.2) • smoothSpatialGradient χ z.1) := by
    dsimp only [X]
    rw [productTest_spatialGradient hχ hη, smul_smul]
    by_cases hz : 0 < w z
    · rw [hFpos z hz]
    · rw [hNoff _ (le_of_not_gt hz), zero_mul, zero_smul, inner_zero_right, inner_zero_right]
  change -(∫ z, J (w z) * testTimeDerivative (productTest χ η) z ∂cylinderMeasure D a b) +
    (∫ z, X z ∂cylinderMeasure D a b) ≤ _ at hsmall
  simp_rw [productTest_timeDerivative hχ hη, hXeq] at hsmall
  apply hsmall.trans
  obtain ⟨L, hL⟩ := hcη.exists_bound_of_continuous hη.continuous
  have hwμ : AEStronglyMeasurable w μ := by
    change AEStronglyMeasurable w (cylinderMeasure D a b)
    rw [excess_cylinder_measure]
    exact hw.1
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure D).prod ((volume : Measure ℝ).restrict (Ioo a b))))
  have hI : Integrable (fun z => f z * η z.2) μ := hf.integrable_mul
    (memLp_one_iff_integrable.mpr (by
      have hηm : MemLp (fun z : Space n × ℝ => η z.2) ∞ μ :=
        MemLp.of_bound (hη.continuous.comp continuous_snd).aestronglyMeasurable _
          (Eventually.of_forall fun z => hL z.2)
      exact hηm.integrable le_top))
  have hfnv : Integrable (fun z => f z * nonlinearValue φ N w z) μ :=
    hI.norm.mono'
      (hf.aestronglyMeasurable.mul (hφ1.continuous.aestronglyMeasurable.mul
        (hN.continuous.comp_aestronglyMeasurable hwμ)))
      (by
        filter_upwards [hf0] with z hz
        have hNχ := mul_le_one₀ (hχ01 z.1).2 (hN0 (w z)) (hN1 _)
        rw [nonlinearValue, show φ z = χ z.1 * η z.2 from rfl, norm_mul, norm_mul,
          Real.norm_of_nonneg (hN0 _), Real.norm_of_nonneg (mul_nonneg (hχ01 z.1).1 (hη0 z.2))]
        calc
          _ = ‖f z‖ * (χ z.1 * N (w z) * η z.2) := by ring
          _ ≤ ‖f z‖ * (1 * η z.2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hNχ (hη0 z.2)) (norm_nonneg _)
          _ = _ := by rw [one_mul, norm_mul, Real.norm_of_nonneg (hη0 z.2)])
  apply integral_mono_ae hfnv hI
  filter_upwards [hf0] with z hz
  have hNχ := mul_le_one₀ (hχ01 z.1).2 (hN0 (w z)) (hN1 _)
  change f z * (χ z.1 * η z.2 * N (w z)) ≤ f z * η z.2
  rw [mul_right_comm (χ z.1)]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hNχ (hη0 z.2)) hz

set_option maxHeartbeats 650000 in
/-- Uniform layer control on the test and absolute continuity of the flux
integral make the boundary cutoff error vanish. -/
private theorem excess_cutoff_limit {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    {D : Set (Space n)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hlD : Analysis.HasLipschitzBoundary D) {a b : ℝ}
    {w f : Space n × ℝ → ℝ} {F : Space n × ℝ → HilbertVec n}
    (hw : MemLp (fun z => max (w z) 0) p.q (cylinderMeasure D a b))
    (hwm : AEStronglyMeasurable w (cylinderMeasure D a b))
    (hF : MemLp F p.dual.q (cylinderMeasure D a b))
    {K : Space n × ℝ → HilbertVec n}
    (hside : HasZeroLateralProfileOn p hD (Ioo a b) (fun z => max (w z) 0) K)
    {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    {J N : ℝ → ℝ} (hJ : Continuous J) (hJbounds : ∀ r, 0 ≤ J r ∧ J r ≤ max r 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hNb : ∀ r, |N r| ≤ C * max r 0)
    (hcompact : ∀ χ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ D → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      -(∫ z, J (w z) * (χ z.1 * deriv η z.2) ∂cylinderMeasure D a b) +
        (∫ z, inner ℝ (F z) ((N (w z) * η z.2) • smoothSpatialGradient χ z.1)
          ∂cylinderMeasure D a b) ≤
        (∫ z, f z * η z.2 ∂cylinderMeasure D a b)) :
    -(∫ z, J (w z) * deriv η z.2 ∂cylinderMeasure D a b) ≤
      (∫ z, f z * η z.2 ∂cylinderMeasure D a b) := by
  let μ := cylinderMeasure D a b
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b) : Measure ℝ) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure D).prod ((volume : Measure ℝ).restrict (Ioo a b))))
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcompl : Dᶜ.Nonempty := by
    by_contra hn
    have hu : D = univ := eq_univ_of_forall (fun x => by
      by_contra hx
      exact hn ⟨x, hx⟩)
    exact NormedSpace.unbounded_univ ℝ (Space n) (hu ▸ hbD)
  obtain ⟨s, hs, hsa⟩ := hside
  obtain ⟨B, δ₀, hB, hδ₀, hLayer⟩ := excess_zero_trace_layer hn p hD hbD hlD
  obtain ⟨Kc, hKc, hcut⟩ := exists_quantitative_interior_cutoff n hn
  let e (j : ℕ) := (δ₀ / 6) * (1 / ((j : ℝ) + 1))
  have he (j : ℕ) : 0 < e j := by dsimp only [e]; positivity
  have het : Tendsto e atTop (𝓝 0) := by
    simpa only [e, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ₀ / 6)
  have heSmall (j : ℕ) : 3 * e j < δ₀ := by
    have hj : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simp)
    have h := mul_le_mul_of_nonneg_left hj (show 0 ≤ δ₀ / 6 by positivity)
    dsimp only [e]
    linarith only [h, hδ₀]
  choose χ hχ hcχ hsχ hχ01 hplateau hgrad hzero using fun j => hcut D hD hbD (e j) (he j)
  let S (j : ℕ) : Set (Space n × ℝ) := {z | Metric.infDist z.1 Dᶜ ≤ 3 * e j}
  have hS (j : ℕ) : MeasurableSet (S j) :=
    (isClosed_le ((Metric.continuous_infDist_pt _).comp continuous_fst) continuous_const).measurableSet
  have hDae : ∀ᵐ z ∂μ, z.1 ∈ D := by
    change ∀ᵐ z ∂cylinderMeasure D a b, z.1 ∈ D
    rw [excess_cylinder_measure]
    exact (ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)).mono fun _ hz => hz.1
  have hfar : ∀ᵐ z ∂μ, ∀ᶠ j in atTop, 3 * e j < Metric.infDist z.1 Dᶜ := by
    filter_upwards [hDae] with z hz
    have hp : 0 < Metric.infDist z.1 Dᶜ :=
      (hD.isClosed_compl.notMem_iff_infDist_pos hcompl).mp (by simpa only [mem_compl_iff, not_not] using hz)
    exact (by simpa only [mul_zero] using het.const_mul 3 :
      Tendsto (fun j => 3 * e j) atTop (𝓝 0)).eventually (gt_mem_nhds hp)
  let F' (j : ℕ) := (S j).indicator F
  have hF' (j : ℕ) : MemLp (F' j) p.dual.q μ := hF.indicator (hS j).nullMeasurableSet
  have hFt : Tendsto (fun j => eLpNorm (F' j) p.dual.q μ) atTop (𝓝 0) := by
    have hbd (j : ℕ) : ∀ᵐ z ∂μ, ‖F' j z‖ ≤ ‖F z‖ :=
      Eventually.of_forall fun z => norm_indicator_le_norm_self _ _
    have hpt : ∀ᵐ z ∂μ, Tendsto (fun j => F' j z) atTop (𝓝 (0 : HilbertVec n)) := by
      filter_upwards [hfar] with z hz
      exact tendsto_const_nhds.congr' (hz.mono fun j hj =>
        (indicator_of_notMem (show z ∉ S j from hj.not_ge) F).symm)
    have h := tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (μ := μ) (p := p.dual.q) (f := F') (g := (0 : Space n × ℝ → HilbertVec n)) (h := F)
      (ne_of_gt (ENNReal.ofReal_pos.mpr p.dual.pos)) p.dual.q_lt_top.ne
      (fun j => (hF' j).aestronglyMeasurable) MemLp.zero hF hbd hpt
    apply h.congr
    intro j
    congr 1
    funext z
    exact sub_zero _
  let V (j : ℕ) (z : Space n × ℝ) := max (w z) 0 • smoothSpatialGradient (χ j) z.1
  let H := ENNReal.ofReal (3 * Kc * B) * eLpNorm s p.q (volume.restrict (Ioo a b))
  have hV (j : ℕ) : MemLp (V j) p.q μ ∧ eLpNorm (V j) p.q μ ≤ H := by
    apply excess_cutoff_bound hD hw s hs (hsa.mono fun _ hz => hz.1)
      ((hχ j).of_le (by simp)) (hcχ j) (δ := 3 * e j) (C := 3 * Kc) (B := B)
      (by positivity) (by positivity) hB.le
    · intro x
      have heq : 3 * Kc / (3 * e j) = Kc / e j := by field_simp
      rw [heq]
      exact hgrad j x
    · exact fun x _ hx => hzero j x (Or.inr hx)
    · exact hLayer _ (by positivity) (heSmall j)
  have hH : H ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.eLpNorm_ne_top
  obtain ⟨L, hL⟩ := hcη.exists_bound_of_continuous hη.continuous
  let M := max L 0
  have hM : 0 ≤ M := le_max_right _ _
  let X (j : ℕ) (z : Space n × ℝ) :=
    inner ℝ (F z) ((N (w z) * η z.2) • smoothSpatialGradient (χ j) z.1)
  have hX (j : ℕ) : ‖∫ z, X j z ∂μ‖ ≤ C * M * (eLpNorm (F' j) p.dual.q μ).toReal * H.toReal := by
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have hi := ((hF' j).norm.integrable_mul (hV j).1.norm).const_mul (C * M)
    have hn' : ∀ᵐ z ∂μ, ‖X j z‖ ≤ (C * M) * (‖F' j z‖ * ‖V j z‖) := by
      filter_upwards with z
      by_cases hz : z ∈ S j
      · change ‖X j z‖ ≤ (C * M) * (‖(S j).indicator F z‖ * ‖V j z‖)
        rw [indicator_of_mem hz]
        calc
          _ ≤ ‖F z‖ * ‖(N (w z) * η z.2) • smoothSpatialGradient (χ j) z.1‖ :=
            norm_inner_le_norm _ _
          _ = ‖F z‖ * (|N (w z)| * ‖η z.2‖ * ‖smoothSpatialGradient (χ j) z.1‖) := by
            rw [norm_smul, norm_mul, Real.norm_eq_abs (N (w z))]
          _ ≤ ‖F z‖ * ((C * max (w z) 0) * M * ‖smoothSpatialGradient (χ j) z.1‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul (hNb _) ((hL _).trans (le_max_left _ _)) (norm_nonneg _)
                (mul_nonneg hC (le_max_right _ _))) (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by
            rw [show ‖V j z‖ = max (w z) 0 * ‖smoothSpatialGradient (χ j) z.1‖ by
              dsimp only [V]
              rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _)]]
            ring
      · have hz' : 3 * e j < Metric.infDist z.1 Dᶜ := lt_of_not_ge hz
        simp only [X, V, hzero j z.1 (Or.inr hz'), smul_zero, inner_zero_right, norm_zero,
          mul_zero, le_refl]
    have hHölder := integral_mul_norm_le_Lp_mul_Lq
      p.real_holder_conjugate.symm (hF' j) (hV j).1
    have hH' : (∫ z, ‖F' j z‖ * ‖V j z‖ ∂μ) ≤
        (eLpNorm (F' j) p.dual.q μ).toReal * (eLpNorm (V j) p.q μ).toReal := by
      have hNf := (toReal_eLpNorm (p := p.dual.q)).trans
        (lpNorm_eq_integral_norm_rpow_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr p.dual.pos))
          p.dual.q_lt_top.ne (hF' j).aestronglyMeasurable)
      have hNg := (toReal_eLpNorm (p := p.q)).trans
        (lpNorm_eq_integral_norm_rpow_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr p.pos))
          p.q_lt_top.ne (hV j).1.aestronglyMeasurable)
      rw [hNf, hNg, p.dual.q_toReal, p.q_toReal, p.dual_val]
      simpa only [one_div] using hHölder
    calc
      _ ≤ ∫ z, (C * M) * (‖F' j z‖ * ‖V j z‖) ∂μ :=
        norm_integral_le_of_norm_le hi hn'
      _ = (C * M) * ∫ z, ‖F' j z‖ * ‖V j z‖ ∂μ := integral_const_mul _ _
      _ ≤ (C * M) * ((eLpNorm (F' j) p.dual.q μ).toReal * H.toReal) :=
        mul_le_mul_of_nonneg_left (hH'.trans (mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono hH (hV j).2) ENNReal.toReal_nonneg)) (mul_nonneg hC hM)
      _ = _ := by ring
  have hXlim : Tendsto (fun j => ∫ z, X j z ∂μ) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds _ (fun _ => norm_nonneg _) hX
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hFt
    simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero, zero_mul] using
      (ht.const_mul (C * M)).mul_const H.toReal
  have hηd := hη.continuous_deriv (by simp)
  have hηtop : MemLp (fun z : Space n × ℝ => deriv η z.2) ∞ μ := by
    obtain ⟨L, hL⟩ := hcη.deriv.exists_bound_of_continuous hηd
    exact MemLp.of_bound (hηd.comp continuous_snd).aestronglyMeasurable L
      (Eventually.of_forall fun z => hL z.2)
  have htime := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := fun j z => J (w z) * (χ j z.1 * deriv η z.2))
    (f := fun z => J (w z) * deriv η z.2)
    (fun z => max (w z) 0 * ‖deriv η z.2‖)
    (Eventually.of_forall fun j => (hJ.comp_aestronglyMeasurable hwm).mul
      (((hχ j).continuous.comp continuous_fst).aestronglyMeasurable.mul hηtop.aestronglyMeasurable))
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (hJbounds _).1, Real.norm_of_nonneg (hχ01 j _).1]
      exact mul_le_mul (hJbounds _).2
        (mul_le_of_le_one_left (norm_nonneg _) (hχ01 j _).2)
        (mul_nonneg (hχ01 j _).1 (norm_nonneg _)) (le_max_right _ _))
    (by
      have hi := (hw.integrable p.q_one_lt.le).mul_of_top_right hηtop.norm
      exact hi.congr (Eventually.of_forall fun z => by
        change ‖deriv η z.2‖ * max (w z) 0 = _
        exact mul_comm _ _))
    (by
      filter_upwards [hDae, hfar] with z hz hf
      apply tendsto_const_nhds.congr'
      filter_upwards [hf] with j hj
      rw [hplateau j z.1 hz hj, one_mul])
  have hlim := le_of_tendsto (htime.neg.add hXlim) (Eventually.of_forall fun j =>
    hcompact (χ j) (hχ j) (hcχ j) (hsχ j) (hχ01 j))
  simpa only [add_zero] using hlim

/-- The spatial integral of the Lipschitz primitive is continuous on the
given closed H path. The scalar distribution inequality therefore controls
the same closed endpoint appearing in the card. -/
private theorem excess_trace_endpoint {n : ℕ} {D : Set (Space n)} (hbD : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (P : HPath D a b) {w f : Space n × ℝ → ℝ}
    (hw : ∀ᵐ t ∂timeMeasure a b, (fun x => w (x,t.val)) =ᵐ[spatialMeasure D] P.interior t)
    (hi : ∀ᵐ x ∂spatialMeasure D, P (initialTime hab) x ≤ 0)
    (hfi : Integrable f (cylinderMeasure D a b))
    {J : ℝ → ℝ} (hJL : LipschitzWith 1 J) (hJ0 : ∀ r ≤ 0, J r = 0)
    (hJi : Integrable (fun z => J (w z)) (cylinderMeasure D a b))
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → (∀ t, 0 ≤ η t) →
      -(∫ z, J (w z) * deriv η z.2 ∂cylinderMeasure D a b) ≤
        (∫ z, f z * η z.2 ∂cylinderMeasure D a b)) :
    (∫ x, J (P ⟨b, right_mem_Icc.mpr hab.le⟩ x) ∂spatialMeasure D) ≤
      ∫ z, f z ∂cylinderMeasure D a b := by
  let μx := spatialMeasure D
  let μt := (volume : Measure ℝ).restrict (Ioo a b)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let Jp (t : ℝ) := hJL.compLp (hJ0 0 le_rfl) (P (projIcc a b hab.le t))
  let one : ValueLp D := constantThreshold 1
  let U (t : ℝ) := inner ℝ (Jp t) one
  let G (t : ℝ) := ∫ x, f (x,t) ∂μx
  have hU : Continuous U :=
    (hJL.continuous_compLp _ |>.comp (P.continuous.comp continuous_projIcc)).inner continuous_const
  have hG : Integrable G μt := hfi.integral_prod_right
  have hUform (t : ℝ) : U t = ∫ x, J (P (projIcc a b hab.le t) x) ∂μx := by
    rw [show U t = inner ℝ (Jp t) one from rfl, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hJL.coeFn_compLp (hJ0 0 le_rfl) (P (projIcc a b hab.le t)),
      coeFn_constantThreshold (μ := μx) 1] with x hx h1
    change inner ℝ (Jp t x) (one x) = _
    rw [Real.inner_apply, show one x = 1 from h1, mul_one, show Jp t x = _ from hx]
    rfl
  have hw' : ∀ᵐ t ∂μt, ∫ x, J (w (x,t)) ∂μx = U t := by
    apply ae_timeMeasure_iff.mp
    filter_upwards [hw] with t ht
    rw [hUform, projIcc_of_mem hab.le (show t.val ∈ Icc a b from (Time.toClosed t).property)]
    exact integral_congr_ae (ht.mono fun x hx => congrArg J hx)
  have hU0 : U a = 0 := by
    rw [hUform, projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)]
    exact integral_eq_zero_of_ae (hi.mono fun x hx => hJ0 _ hx)
  have hdistribution (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
      (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo a b) (hη0 : ∀ t, 0 ≤ η t) :
      (∫ t, -(deriv η t * U t) + η t * (-G t) ∂μt) ≤ 0 := by
    obtain ⟨C, hC⟩ := hcη.deriv.exists_bound_of_continuous (hη.continuous_deriv (by simp))
    obtain ⟨L, hL⟩ := hcη.exists_bound_of_continuous hη.continuous
    have hti : Integrable (fun z => J (w z) * deriv η z.2) (μx.prod μt) := hJi.mul_bdd ((hη.continuous_deriv (by simp)).comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hC z.2)
    have hsi : Integrable (fun z => f z * η z.2) (μx.prod μt) := hfi.mul_bdd (hη.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hL z.2)
    have hh := hweak η hη hcη hsη hη0
    change -(∫ z, J (w z) * deriv η z.2 ∂μx.prod μt) ≤
      (∫ z, f z * η z.2 ∂μx.prod μt) at hh
    rw [integral_prod_symm _ hti, integral_prod_symm _ hsi] at hh
    simp_rw [integral_mul_const] at hh
    rw [integral_congr_ae (hw'.mono fun t ht => congrArg (· * deriv η t) ht)] at hh
    have hUi : Integrable (fun t => -(deriv η t * U t)) μt :=
      (((hη.continuous_deriv (by simp)).mul hU).neg).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hGi : Integrable (fun t => η t * -G t) μt :=
      hG.neg.bdd_mul hη.continuous.aestronglyMeasurable (Eventually.of_forall hL)
    rw [integral_add hUi hGi, integral_neg]
    have hA : (∫ t, deriv η t * U t ∂μt) = ∫ t, U t * deriv η t ∂μt :=
      integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
    have hB : (∫ t, η t * -G t ∂μt) = -(∫ t, G t * η t ∂μt) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with t
      ring
    rw [hA, hB]
    linarith only [hh]
  have hh := Internal.correction_scalar_interval_inequality hU hG.neg hdistribution le_rfl le_rfl hab
  rw [hU0, sub_zero, intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc] at hh
  change U b + (∫ t, -G t ∂μt) ≤ 0 at hh
  rw [integral_neg] at hh
  have hlast := (le_of_sub_nonpos (by simpa only [sub_eq_add_neg] using hh : U b - ∫ t, G t ∂μt ≤ 0))
  rw [hUform, projIcc_of_mem hab.le (right_mem_Icc.mpr hab.le)] at hlast
  rw [show cylinderMeasure D a b = μx.prod μt from rfl, integral_prod_symm _ hfi]
  exact hlast

variable {n : ℕ}

set_option linter.unusedVariables false in
set_option maxHeartbeats 600000 in
/-- The terminal positive difference is bounded by the total forced mass
on the original cylinder. -/
theorem integrated_excess (hn : 2 ≤ n)
    (p : Exponent)
    (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2)
    (ν Λ : ℝ)
    (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (R T : ℝ)
    (hR : 0 < R)
    (hT : 0 < T)
    (t₀ H : ℝ)
    (u f : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) u G f)
    (henergy : HasEnergyOn p (euclideanBall (n := n) R) t₀ (t₀ + T) u G)
    (hub : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)), u z ∈ Icc 0 H)
    (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)), 0 ≤ f z)
    (ht : t₀ ≤ t₀ + T)
    (P : HPath (euclideanBall (n := n) R) t₀ (t₀ + T))
    (hP : ∀ᵐ t ∂timeMeasure t₀ (t₀ + T),
      (fun x => u (x,t.val)) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
        (P.interior t : Space n → ℝ))
    (v : Space n × ℝ → ℝ)
    (Gv : Space n × ℝ → HilbertVec n)
    (V : HPath (euclideanBall (n := n) R) t₀ (t₀ + T))
    (hv : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) v Gv 0)
    (hvl : HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo t₀ (t₀ + T))
      (fun z => v z - H) Gv)
    (hV : ∀ᵐ t ∂timeMeasure t₀ (t₀ + T),
      (fun x => v (x,t.val)) =ᵐ[spatialMeasure (euclideanBall (n := n) R)]
        (V.interior t : Space n → ℝ))
    (hinit : ∀ᵐ x ∂spatialMeasure (euclideanBall (n := n) R),
      (P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) x ≤
        (V ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) x)
    (hside : ∃ J : Space n × ℝ → HilbertVec n,
      HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall R) (Ioo t₀ (t₀ + T))
        (fun z => max (u z - v z) 0) J) :
    (∫ x in (euclideanBall (n := n) R),
      max ((P ⟨t₀ + T, right_mem_Icc.mpr ht⟩ : Space n → ℝ) x -
        (V ⟨t₀ + T, right_mem_Icc.mpr ht⟩ : Space n → ℝ) x) 0) ≤
      ∫ z in (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)), f z := by
  let D := euclideanBall (n := n) R
  let a := t₀
  let b := t₀ + T
  have hD : IsOpen D := Analysis.isOpen_euclideanBall R
  have hDb : Bornology.IsBounded D := Analysis.isBounded_euclideanBall R
  have hDl : Analysis.HasLipschitzBoundary D :=
    Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR
  have hab : a < b := lt_add_of_pos_right _ hT
  let μ := cylinderMeasure D a b
  let Q := spaceTimeCylinder D a b
  let μx := spatialMeasure D
  let μt := (volume : Measure ℝ).restrict (Ioo a b)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hμ : μ = volume.restrict Q := excess_cylinder_measure D a b
  have hμv := hμ.symm ▸ (Measure.restrict_le_self (μ := volume) (s := Q))
  let w (z : Space n × ℝ) := u z - v z
  let Y (z : Space n × ℝ) := G z - Gv z
  let K (z : Space n × ℝ) := if 0 < w z then Y z else 0
  let F (z : Space n × ℝ) := A z (G z) - A z (Gv z)
  let Fpos (z : Space n × ℝ) := A z (G z) - A z (G z - K z)
  have hloc : HasEnergyOnOpen p Q w Y := hu.1.rawEnergy.sub hv.1.rawEnergy
  have hlocpos : HasEnergyOnOpen p Q (fun z => max (w z) 0) K := by
    have h := (hv.1.rawEnergy.sub hu.1.rawEnergy).lower_positivePart 0
    simpa only [zero_sub, neg_sub, sub_lt_zero, sub_pos, K, w, Y, Pi.sub_apply] using h
  obtain ⟨J₀, hJ₀⟩ := hside
  obtain ⟨hpos, hlat⟩ := excess_full_energy_from_lateral hD hDb hab hlocpos hJ₀
  have hFp : MemLp Fpos p.dual.q μ :=
    (memLp_flux p (ν := ν) (Λ := Λ) A hμv henergy.gradient_memLp).sub
      (memLp_flux p (ν := ν) (Λ := Λ) A hμv (henergy.gradient_memLp.sub hpos.gradient_memLp))
  have hFm (E : Set (Space n)) (c d : ℝ) (hE : IsOpen E) (hEc : IsCompact (closure E))
      (hcd : c < d) (hfit : closure E ×ˢ Icc c d ⊆ Q) :
      MemLp F p.dual.q (cylinderMeasure E c d) := by
    have hme : cylinderMeasure E c d ≤ volume := by
      rw [excess_cylinder_measure]
      exact Measure.restrict_le_self
    exact (memLp_flux p (ν := ν) (Λ := Λ) A hme
      (hu.1.rawEnergy.2.2 E hE hEc c d hcd hfit).gradient_memLp).sub
        (memLp_flux p (ν := ν) (Λ := Λ) A hme
          (hv.1.rawEnergy.2.2 E hE hEc c d hcd hfit).gradient_memLp)
  have hFa (z : Space n × ℝ) (hz : 0 < w z) : Fpos z = F z := by
    dsimp only [Fpos, F, K, Y]
    rw [if_pos hz, sub_sub_cancel]
  have hmono : ∀ᵐ z ∂μ, 0 ≤ inner ℝ (F z) (Y z) := by
    filter_upwards [ae_mono hμv (IsPStructure.strictMono p ν Λ (𝒜 := A))] with z hz
    by_cases h : G z = Gv z
    · simp only [F, Y, h, sub_self, inner_zero_right, le_refl]
    · exact (hz _ _ h).le
  have hfm : MemLp f ∞ μ := hμ.symm ▸ hu.1.source_memLp
  have hf0 : ∀ᵐ z ∂μ, 0 ≤ f z := hμ.symm ▸ hf
  have hres (ψ : Analysis.smoothTestSubmodule Q) :
      (∫ z, -w z * testTimeDerivative ψ.val z + inner ℝ (F z) (testSpatialGradient ψ.val z) -
        f z * ψ.val z ∂μ) ≤ 0 := by
    rw [hμ]
    have hi := hu.1.integrableTests ψ
    have hv' := hv.1.integrableTests ψ
    have hf' := integrable_source_mul_test hu.1.source_memLp ψ
    have he (z : Space n × ℝ) :
        -w z * testTimeDerivative ψ.val z + inner ℝ (F z) (testSpatialGradient ψ.val z) -
          f z * ψ.val z =
        weakIntegrand A u G ψ z - weakIntegrand A v Gv ψ z - f z * ψ.val z := by
      dsimp only [w, F, weakIntegrand]
      rw [inner_sub_left]
      ring
    simp_rw [he]
    have hdiff : Integrable (fun z => weakIntegrand A u G ψ z - weakIntegrand A v Gv ψ z)
        (volume.restrict Q) := hi.sub hv'
    calc
      _ = (∫ z in Q, weakIntegrand A u G ψ z - weakIntegrand A v Gv ψ z) -
          (∫ z in Q, f z * ψ.val z) := integral_sub hdiff hf'
      _ = (∫ z in Q, weakIntegrand A u G ψ z) - (∫ z in Q, weakIntegrand A v Gv ψ z) -
          (∫ z in Q, f z * ψ.val z) :=
        congrArg (· - (∫ z in Q, f z * ψ.val z)) (integral_sub hi hv')
      _ ≤ 0 := by
        have huψ := hu.2 ψ
        have hvψ := hv.2 ψ
        change (∫ z in Q, weakIntegrand A u G ψ z) = ∫ z in Q, f z * ψ.val z at huψ
        change (∫ z in Q, weakIntegrand A v Gv ψ z) = ∫ z in Q, (0 : ℝ) * ψ.val z at hvψ
        simp only [huψ, hvψ, zero_mul, integral_zero, sub_zero, sub_self, le_refl]
  let W : HPath D a b := P - V
  have hW : ∀ᵐ t ∂timeMeasure a b, (fun x => w (x,t.val)) =ᵐ[μx] W.interior t := by
    filter_upwards [hP, hV] with t hp' hv'
    change (fun x => u (x,t.val)) =ᵐ[μx] (P.interior t : Space n → ℝ) at hp'
    change (fun x => v (x,t.val)) =ᵐ[μx] (V.interior t : Space n → ℝ) at hv'
    exact (hp'.sub hv').trans (Lp.coeFn_sub (P.interior t) (V.interior t)).symm
  have hW0 : ∀ᵐ x ∂μx, W (initialTime hab) x ≤ 0 := by
    filter_upwards [hinit, Lp.coeFn_sub (P (initialTime hab)) (V (initialTime hab))] with x hx he
    change (P (initialTime hab) - V (initialTime hab)) x ≤ 0
    rw [he, Pi.sub_apply]
    exact sub_nonpos.mpr hx
  have hwm : AEStronglyMeasurable w μ := hμ.symm ▸ hloc.1
  let W' (t : ℝ) := W (projIcc a b hab.le t)
  have hW' : MemLp W' 2 μt := by
    apply memLp_timeMeasure_iff.mp
    have h0 := W.memLp_interior 2
    exact h0.ae_eq (Eventually.of_forall fun t : Time a b => by
      change W (Time.toClosed t) = W (projIcc a b hab.le t.val)
      rw [projIcc_of_mem hab.le (show t.val ∈ Icc a b from (Time.toClosed t).property)]
      rfl)
  have hw2 : MemLp w 2 μ := by
    have hWs : ∀ᵐ t ∂μt, (W' t : Space n → ℝ) =ᵐ[μx] fun x => w (x,t) := by
      apply ae_timeMeasure_iff.mp
      filter_upwards [hW] with t ht
      change (W (projIcc a b hab.le t.val) : Space n → ℝ) =ᵐ[μx] fun x => w (x,t.val)
      rw [projIcc_of_mem hab.le (show t.val ∈ Icc a b from (Time.toClosed t).property)]
      exact ht.symm
    exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
      ((Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
        (by simp : (2 : ℝ≥0∞) ≠ ⊤) hwm W' hWs).trans_lt hW'.eLpNorm_lt_top)
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let N (j : ℕ) (r : ℝ) := Real.smoothTransition (r / ε j)
  let J (j : ℕ) (r : ℝ) := ∫ t in (0 : ℝ)..r, N j t
  have hN (j : ℕ) : ContDiff ℝ 1 (N j) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)
  have hN0 (j : ℕ) (r : ℝ) : 0 ≤ N j r := Real.smoothTransition.nonneg _
  have hN1 (j : ℕ) (r : ℝ) : N j r ≤ 1 := Real.smoothTransition.le_one _
  have hNoff (j : ℕ) (r : ℝ) (hr : r ≤ 0) : N j r = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr (hε j).le)
  have hNm (j : ℕ) : Monotone (N j) :=
    fun r s hrs => Real.smoothTransition.monotone (div_le_div_of_nonneg_right hrs (hε j).le)
  have hJ (j : ℕ) (r : ℝ) : HasDerivAt (J j) (N j r) r :=
    intervalIntegral.integral_hasDerivAt_right
      ((hN j).continuous.intervalIntegrable _ _)
      ((hN j).continuous.stronglyMeasurableAtFilter volume (𝓝 r)) (hN j).continuous.continuousAt
  have hJc (j : ℕ) : ContDiff ℝ 1 (J j) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun r => (hJ j r).differentiableAt, ?_⟩
    rw [show deriv (J j) = N j from funext (fun r => (hJ j r).deriv)]
    exact (hN j).continuous
  have hJL (j : ℕ) : LipschitzWith 1 (J j) := by
    have bound (r : ℝ) : |deriv (J j) r| ≤ 1 := by
      rw [(hJ j r).deriv, abs_of_nonneg (hN0 j r)]
      exact hN1 j r
    simpa only [Real.toNNReal_one] using
      FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound (hJc j) bound
  have hJm (j : ℕ) : ConvexOn ℝ univ (J j) := by
    apply Monotone.convexOn_univ_of_deriv (fun r => (hJ j r).differentiableAt)
    rw [show deriv (J j) = N j from funext (fun r => (hJ j r).deriv)]
    exact hNm j
  have hbounds (j : ℕ) (r : ℝ) :
      0 ≤ J j r ∧ J j r ≤ max r 0 ∧ max r 0 - ε j ≤ J j r :=
    Harnack.Internal.integral_smoothTransition_bounds (hε j) r
  have hJoff (j : ℕ) (r : ℝ) (hr : r ≤ 0) : J j r = 0 :=
    le_antisymm ((hbounds j r).2.1.trans_eq (max_eq_right hr)) (hbounds j r).1
  obtain ⟨L, hL0, hL⟩ := Analysis.exists_nonneg_bound_abs_deriv_smoothTransition
  have hNd (j : ℕ) (r : ℝ) : |deriv (N j) r| ≤ L / ε j := by
    have hdiff : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
    have he := (hdiff (r / ε j)).hasDerivAt.comp r ((hasDerivAt_id r).div_const (ε j))
    change HasDerivAt (N j) (deriv Real.smoothTransition (r / ε j) * (1 / ε j)) r at he
    rw [he.deriv, abs_mul, abs_of_pos (one_div_pos.mpr (hε j)), ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (hL _) (hε j).le
  have hNbd (j : ℕ) (r : ℝ) : |N j r| ≤ L / ε j * max r 0 := by
    have hLip := FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound (hN j) (hNd j)
    by_cases hr : r ≤ 0
    · rw [hNoff j r hr, max_eq_right hr, mul_zero, abs_zero]
    · have h := hLip.dist_le_mul r 0
      rw [hNoff j 0 le_rfl, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (le_of_not_ge hr), Real.coe_toNNReal _ (div_nonneg hL0 (hε j).le)] at h
      simpa only [max_eq_left (le_of_not_ge hr)] using h
  have hEstimate (j : ℕ) :
      (∫ x, J j (W ⟨b, right_mem_Icc.mpr hab.le⟩ x) ∂μx) ≤ ∫ z, f z ∂μ := by
    have hJi : Integrable (fun z => J j (w z)) μ :=
      (hpos.value_memLp.integrable p.q_one_lt.le).mono'
        ((hJc j).continuous.comp_aestronglyMeasurable hwm)
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (hbounds j (w z)).1]
          exact (hbounds j (w z)).2.1)
    apply excess_trace_endpoint hDb hab W hW hW0 (hfm.integrable le_top) (hJL j) (hJoff j) hJi
    intro η hη hcη hsη hη0
    apply excess_cutoff_limit hn hD hDb hDl hpos.value_memLp hwm hFp hlat hη hcη
      (hJc j).continuous (fun r => ⟨(hbounds j r).1, (hbounds j r).2.1⟩)
      (div_nonneg hL0 (hε j).le) (hNbd j)
    intro χ hχ hcχ hsχ hχ01
    exact excess_local_sign hD hDb hab hloc hw2 hfm hf0 hFm hFa hmono hres
      hχ hcχ hsχ hη hcη hsη hχ01 hη0 (hN j) (hN0 j) (hN1 j) (hNoff j)
      (hNm j) (hNd j) (hJ j) (hJoff j 0 le_rfl) (hJm j)
  let t₁ : ClosedTime a b := ⟨b, right_mem_Icc.mpr hab.le⟩
  have hlim : Tendsto (fun j => ∫ x, J j (W t₁ x) ∂μx) atTop
      (𝓝 (∫ x, max (W t₁ x) 0 ∂μx)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖W t₁ x‖)
    · exact Eventually.of_forall fun j => (hJc j).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    · exact Eventually.of_forall fun j => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hbounds j _).1]
        exact (hbounds j _).2.1.trans (max_le (le_abs_self _) (norm_nonneg _))
    · exact ((Lp.memLp (W t₁)).integrable (by norm_num)).norm
    · filter_upwards with x
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using tendsto_const_nhds.sub hεt) tendsto_const_nhds
        (fun j => (hbounds j _).2.2) (fun j => (hbounds j _).2.1)
  have h := le_of_tendsto hlim (Eventually.of_forall hEstimate)
  rw [hμ] at h
  refine Eq.trans_le (integral_congr_ae ?_) h
  filter_upwards [Lp.coeFn_sub (P t₁) (V t₁)] with x hx
  change max (P t₁ x - V t₁ x) 0 = max ((P t₁ - V t₁ : ValueLp D) x) 0
  rw [hx, Pi.sub_apply]

open FunctionSpaces.Internal.Replacement.Order
  (positivePartClass positivePartClass_value_ae positivePartClass_gradient_ae)
open Existence.Internal.Replacement.Order
  (lowerTest lowerTest_toSobolev memLp_lowerTest positivePartClass_eq_of_nonneg)

/-- The upper bound on the forced solution and the constant lateral lift of the
replacement give zero lateral trace for the positive part of their difference. -/
private theorem excess_positive_difference_lateral (hn : 2 ≤ n)
    {D : Set (Space n)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {a b H : ℝ} {p : Exponent} {u v : Space n × ℝ → ℝ}
    {G Gv : Space n × ℝ → HilbertVec n}
    (hu : HasEnergyOn p D a b u G)
    (hub : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a b), u z ≤ H)
    (hv : HasZeroLateralProfileOn p hD (Ioo a b) (fun z => v z - H) Gv) :
    ∃ J : Space n × ℝ → HilbertVec n,
      HasZeroLateralProfileOn p hD (Ioo a b) (fun z => max (u z - v z) 0) J := by
  let μt := (volume : Measure ℝ).restrict (Ioo a b)
  have hub' : ∀ᵐ t ∂μt, ∀ᵐ x ∂spatialMeasure D, u (x, t) ≤ H := by
    rw [← excess_cylinder_measure] at hub
    exact ae_spatial_sections hub
  obtain ⟨U, hU, hUrep⟩ := HasEnergyOn.Internal.exists_profile hD hbD
    (HasEnergyOn.Internal.add_const_bounded hbD (HasEnergyOn.Internal.neg_value_gradient hu) H)
  obtain ⟨Z, hZ, hZrep⟩ := hv
  let e := DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := hD) (hb := hbD)
  let W (t : ℝ) := e.symm (-Z t)
  have hW : MemLp W p.q μt := e.symm.toContinuousLinearMap.comp_memLp' hZ.neg
  let S (t : ℝ) := e (lowerTest (U t) (-W t))
  have hS : MemLp S p.q μt :=
    e.toContinuousLinearMap.comp_memLp' (memLp_lowerTest hU hW.neg)
  let B (t : ℝ) := ZeroTraceClass.toSobolev p hD (-Z t) - U t
  refine ⟨fun z => if 0 < u z - v z then G z - Gv z else 0, S, hS, ?_⟩
  filter_upwards [hub', hUrep, hZrep] with t ht htU htZ
  have hnonneg : ∀ᵐ x ∂spatialMeasure D, 0 ≤ (U t).val.fst x := by
    filter_upwards [ht, htU.1] with x hx hUx
    rw [hUx]
    linarith only [hx]
  have hclass : ZeroTraceClass.toSobolev p hD (S t) = positivePartClass (B t) := by
    change DirichletSpace.toSobolevContinuousLinearMap (lowerTest (U t) (-W t)) = _
    rw [lowerTest_toSobolev, neg_neg, positivePartClass_eq_of_nonneg _ hnonneg]
    rfl
  have hfst : (B t).val.fst = -(Z t).val.fst - (U t).val.fst := rfl
  have hsnd : (B t).val.snd = -(Z t).val.snd - (U t).val.snd := rfl
  have hvalue : ((B t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] fun x => u (x, t) - v (x, t) := by
    rw [hfst]
    filter_upwards [Lp.coeFn_sub (-(Z t).val.fst) (U t).val.fst, Lp.coeFn_neg (Z t).val.fst,
      htU.1, htZ.1] with x hx hneg hUx hZx
    rw [hx, Pi.sub_apply, hneg, Pi.neg_apply, hUx, hZx]
    ring
  have hgrad : ((B t).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      fun x => G (x, t) - Gv (x, t) := by
    rw [hsnd]
    filter_upwards [Lp.coeFn_sub (-(Z t).val.snd) (U t).val.snd, Lp.coeFn_neg (Z t).val.snd,
      htU.2, htZ.2] with x hx hneg hUx hZx
    rw [hx, Pi.sub_apply, hneg, Pi.neg_apply, hUx, hZx]
    abel
  constructor
  · have heq : (S t).val.fst = (positivePartClass (B t)).val.fst :=
      congrArg (fun w : Sobolev p hD => w.val.fst) hclass
    rw [heq]
    filter_upwards [positivePartClass_value_ae (B t), hvalue] with x hx hval
    rw [hx, hval]
  · have heq : (S t).val.snd = (positivePartClass (B t)).val.snd :=
      congrArg (fun w : Sobolev p hD => w.val.snd) hclass
    rw [heq]
    filter_upwards [positivePartClass_gradient_ae (B t), hvalue, hgrad] with x hx hval hg
    rw [hx]
    change (if 0 < (B t).val.fst x then (B t).val.snd x else 0) = _
    rw [hval, hg]

set_option linter.unusedVariables false in
/-- At the final time the excess over the smoothed replacement level is bounded
by the total forcing mass (`s:excess`). -/
theorem final_time_excess (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C > (0 : ℝ), ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (R T : ℝ) (hR : 0 < R)
      (hT : 0 < T) (t₀ H : ℝ) (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)) u G f)
      (henergy : HasEnergyOn p (euclideanBall (n := n) R) t₀ (t₀ + T) u G)
      (hub : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)),
        u z ∈ Icc 0 H)
      (hf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)), 0 ≤ f z)
      (ht : t₀ ≤ t₀ + T) (P : HPath (euclideanBall (n := n) R) t₀ (t₀ + T))
      (hP : ∀ᵐ t ∂timeMeasure t₀ (t₀ + T),
        (fun x => u (x,t.val)) =ᵐ[spatialMeasure (euclideanBall (n := n) R)] (P.interior t : Space n → ℝ))
      (c : ℝ) (hc : 0 ≤ c),
      sliceExcess (euclideanBall (n := n) (θ * R))
        (P ⟨t₀ + T, right_mem_Icc.mpr ht⟩ : Space n → ℝ)
        (excessLevel n p C R T
          (sliceExcess (euclideanBall (n := n) R) (P ⟨t₀, left_mem_Icc.mpr ht⟩ : Space n → ℝ) c) c) ≤
        ∫ z in (spaceTimeCylinder (euclideanBall (n := n) R) t₀ (t₀ + T)), f z := by
  obtain ⟨C, hC, hterminal⟩ := replacement_terminal_trace hn p hp hp₂ ν Λ ν₁ θ hθ₀ hθ₁
  refine ⟨C, hC, ?_⟩
  intro A _ R T hR hT t₀ H u f G hu henergy hub hf ht P hP c hc
  let D := euclideanBall (n := n) R
  let Dθ := euclideanBall (n := n) (θ * R)
  have hsubset : Dθ ⊆ D := fun _ hx =>
    (show spatialLength _ < θ * R from hx).trans (mul_lt_of_lt_one_left hR hθ₁)
  have hμ : spatialMeasure Dθ ≤ spatialMeasure D := Measure.restrict_mono hsubset le_rfl
  let : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
  let tBot : ClosedTime t₀ (t₀ + T) := ⟨t₀, left_mem_Icc.mpr ht⟩
  let tTop : ClosedTime t₀ (t₀ + T) := ⟨t₀ + T, right_mem_Icc.mpr ht⟩
  let E := sliceExcess D (P tBot : Space n → ℝ) c
  let L := excessLevel n p C R T E c
  change sliceExcess Dθ (P tTop : Space n → ℝ) L ≤ _
  by_cases hcH : c < H
  · obtain ⟨v, Gv, V, hv, hvl, hV, hv₀, hvb, _⟩ :=
      exists_excess_replacement hn p hp hp₂ ν Λ ν₁ A θ hθ₀ hθ₁ R T hR hT t₀ H u f G
        hu henergy hub hf ht P hP c hc hcH
    have hVtop : ∀ᵐ x ∂spatialMeasure Dθ, V tTop x ≤ L :=
      hterminal A R T hR hT t₀ H u f G hu henergy hub hf ht P hP c hc hcH v Gv V hv hV hvb hv₀ hvl
    have hinit : ∀ᵐ x ∂spatialMeasure D, P tBot x ≤ V tBot x := by
      filter_upwards [hv₀] with x hx
      change V tBot x = max (P tBot x) c at hx
      rw [hx]
      exact le_max_left _ _
    have hside := excess_positive_difference_lateral hn (Analysis.isOpen_euclideanBall R)
      (Analysis.isBounded_euclideanBall R) henergy (hub.mono fun _ hx => hx.2) hvl
    have htotal := integrated_excess hn p hp hp₂ ν Λ ν₁ A R T hR hT t₀ H u f G
      hu henergy hub hf ht P hP v Gv V hv hvl hV hinit hside
    have hdifference : Integrable (fun x => max (P tTop x - V tTop x) 0) (spatialMeasure D) :=
      ((Lp.memLp (P tTop)).sub (Lp.memLp (V tTop))).pos_part.integrable (by norm_num)
    have hsmall : Integrable (fun x => max (P tTop x - L) 0) (spatialMeasure Dθ) :=
      (((Lp.memLp (P tTop)).sub (memLp_const L)).pos_part.integrable (by norm_num)).mono_measure hμ
    calc
      sliceExcess Dθ (P tTop : Space n → ℝ) L ≤ ∫ x in Dθ, max (P tTop x - V tTop x) 0 := by
        apply integral_mono_ae hsmall (hdifference.mono_measure hμ)
        filter_upwards [hVtop] with x hx
        exact max_le_max_right 0 (sub_le_sub_left hx _)
      _ ≤ ∫ x in D, max (P tTop x - V tTop x) 0 :=
        integral_mono_measure hμ (Eventually.of_forall fun x => le_max_right _ _) hdifference
      _ ≤ _ := htotal
  · have hE : 0 ≤ E := integral_nonneg fun _ => le_max_right _ _
    have hlevel : c ≤ L := by
      change c ≤ excessLevel n p C R T E c
      rw [level_increment hn p hp hp₂ ν Λ ν₁ A θ hθ₀ hθ₁ C hC R T hR hT t₀ H u f G
        hu henergy hub hf ht P hP c hc]
      change c ≤ c + C * (T ^ _ * E ^ _ + (T / R ^ p.val) ^ _)
      apply le_add_of_nonneg_right
      positivity
    obtain ⟨Q, _, _, _, hQ, hQbound⟩ :=
      exists_forced_trace hn p hp hp₂ ν Λ ν₁ A R T hR hT t₀ H u f G hu henergy hub hf
    have hQP : Q = P := by
      apply FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq (lt_add_of_pos_right _ hT)
      filter_upwards [hQ.slices, hP] with t hqt hpt
      exact Lp.ext (hqt.1.symm.trans hpt)
    rw [hQP] at hQbound
    have hzero : (fun x => max (P tTop x - L) 0) =ᵐ[spatialMeasure Dθ] fun _ => 0 := by
      filter_upwards [ae_mono hμ (hQbound tTop)] with x hx
      exact max_eq_right (sub_nonpos.mpr (hx.2.trans ((le_of_not_gt hcH).trans hlevel)))
    unfold sliceExcess
    rw [integral_congr_ae hzero, integral_zero]
    exact integral_nonneg_of_ae hf

end PParabolic.Coefficient.Internal
