/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Reference
public import PParabolic.Regularity.Coefficient.Harnack.Plateau
import PParabolic.Coefficient.Equation.Evolution
import PParabolic.Coefficient.Equation.ZeroExtension
import PParabolic.Coefficient.Regularity.Lateral
import all PParabolic.Equation.Coefficient.Weak
import PParabolic.Equation.Weak.EnergyPassage.LocalGradientStability
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy

/-!
Proves that a nonnegative penalty profile extended by zero is a weak subsolution
on the source-free exterior and obtains a uniform radius by finite propagation.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace NNReal BoundedContinuousFunction

namespace PParabolic.Coefficient.Internal

open FunctionSpaces
open FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedInclusion)
open FunctionSpaces.Internal.Evolution
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spatial_sections)
open Equation.Internal.LocalEnergy.Weak.Trace
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative)

private theorem propagation_cylinder_measure {n : ℕ} (D : Set (Space n)) (b c : ℝ) :
    cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) :=
  Measure.prod_restrict _ _

/-- The full source and flux give the mixed derivative on the original Dirichlet path. -/
private theorem propagation_mixed_slab {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {f : Space n × ℝ → ℝ} (P : HPath D b c)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b c) u G f)
    (htrace : HasZeroLateralProfileOn p hD (Ioo b c) u G)
    (hP : ∀ t : ClosedTime b c, IsIdentifiedSlice u P t) :
    ∃ W : CorrectionSlab p hD b c, W.value = u ∧ W.gradient = G ∧
      ∀ᵐ τ ∂timeMeasure b c, ∀ v : MixedGraph p hD,
        W.derivative τ v =
          (∫ x, f (x,τ.val) * v.val.snd x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x,τ.val) (G (x,τ.val))) (v.val.fst.val.snd x) ∂spatialMeasure D) := by
  let hp' := (isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)
  have hgrad0 : testSpatialGradient (0 : Space n × ℝ → ℝ) = 0 := by
    funext z
    ext i
    simp [testSpatialGradient]
  have he := Coefficient.Internal.lateral_dirichlet_fullEnergy p hD hDb hbc (F := 0) contDiff_const
    (by simp [HasCompactSupport])
    hu.1.rawEnergy (by simpa only [hgrad0, sub_zero] using htrace)
  obtain ⟨d, hd, hdraw⟩ := PParabolic.Coefficient.exists_solution_window_dual
    (hn := hn) (ho := hD) (hb := hDb) (ν := ν) (Λ := Λ) hu he
  have hder : HasDistributionalTimeDerivative hn p hD hDb hp' P d := by
    apply weakIdentity_of_supportedSmooth hp' (P.memLp_interior ∞) hd
    intro ψ hψ hcψ hsψ η hη hcη hsη
    let v := DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := hD) (hb := hDb) ψ hψ hcψ hsψ
    have hval : (v.scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
      ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ
    have hg : (v.gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        smoothSpatialGradient ψ :=
      ofSupportedSmooth_gradient_ae ψ hψ hcψ hsψ
    have hl : (∫ t, inner ℝ (P.interior t)
        (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v) * deriv η t.val
          ∂timeMeasure b c) =
        ∫ t : Time b c, (∫ x, u (x,t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
          ∂timeMeasure b c := by
      apply integral_congr_ae
      filter_upwards with τ
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hP (Time.toClosed τ), (DirichletSpace.toValueLp_ae hp' v).trans hval]
        with x hx hv
      change u (x,τ.val) = P.interior τ x at hx
      simp only [← hx, hv, Real.inner_apply, mul_comm]
    have hr : (∫ t, d t v * η t.val ∂timeMeasure b c) =
        ∫ t : Time b c, ((∫ x, f (x,t.val) * ψ x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (smoothSpatialGradient ψ x)
            ∂spatialMeasure D)) * η t.val ∂timeMeasure b c := by
      apply integral_congr_ae
      filter_upwards [hdraw] with t ht
      rw [ht v,
        integral_congr_ae (hval.mono fun x hx => congrArg (f (x,t.val) * ·) hx),
        integral_congr_ae (hg.mono fun x hx => congrArg (inner ℝ (A (x,t.val) (G (x,t.val)))) hx)]
    change (∫ t, inner ℝ (P.interior t)
      (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v) * deriv η t.val
        ∂timeMeasure b c) = -(∫ t, d t v * η t.val ∂timeMeasure b c)
    rw [hl, hr]
    exact hu.integral_tensor_identity (ν := ν) (Λ := Λ) ψ hψ hcψ hsψ η hη hcη hsη
  obtain ⟨w, hw, hpv, hgw⟩ :=
    Coefficient.Internal.lateral_mixed_profile hn p hD hDb hp' P htrace hP
  let J := Coefficient.Internal.mixedGraph_toDirichlet hn p hD hDb
  let e (τ : Time b c) : StrongDual ℝ (MixedGraph p hD) := (d τ).comp J
  have heLp := Coefficient.Internal.memLp_precompose_dual J hd
  have hJ (v : MixedGraph p hD) :
      FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' (J v) =
        sourceMixedInclusion p hD v := by
    apply Lp.ext
    exact (DirichletSpace.toValueLp_ae hp' (J v)).trans v.property
  have hed : HasDD2GraphDerivative p hD P e := by
    constructor
    intro v θ hθ hcθ hsθ
    simpa only [e, ContinuousLinearMap.comp_apply, hJ] using hder (J v) θ hθ hcθ hsθ
  let W : CorrectionSlab p hD b c :=
    ⟨u, G, P, w, e, hw, heLp, he, hed, hpv,
      Eventually.of_forall (fun t => hP (Time.toClosed t)), hgw⟩
  refine ⟨W, rfl, rfl, ?_⟩
  filter_upwards [hdraw] with τ hτ v
  change d τ (J v) = _
  rw [hτ (J v)]
  change (∫ x, f (x,τ.val) * v.val.fst.val.fst x ∂spatialMeasure D) -
      (∫ x, inner ℝ (A (x,τ.val) (G (x,τ.val))) (v.val.fst.val.snd x) ∂spatialMeasure D) = _
  have hv : (v.val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] v.val.snd := v.property
  rw [integral_congr_ae (hv.mono fun x hx => congrArg (f (x,τ.val) * ·) hx)]

set_option maxHeartbeats 800000 in
/-- A nonpositive Dirichlet solution has the supersolution sign against a test
whose support misses its source, even if the test crosses the lateral wall. -/
private theorem propagation_signed_test {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D D₀ : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (W : CorrectionSlab p hD b c)
    (f : Space n × ℝ → ℝ)
    (hW : ∀ᵐ τ ∂timeMeasure b c, ∀ v : MixedGraph p hD,
      W.derivative τ v =
        (∫ x, f (x,τ.val) * v.val.snd x ∂spatialMeasure D) -
        (∫ x, inner ℝ (A (x,τ.val) (W.gradient (x,τ.val))) (v.val.fst.val.snd x)
          ∂spatialMeasure D))
    (hneg : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), W.value z ≤ 0)
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D₀ b c)) (hφ : ∀ z, 0 ≤ φ.val z)
    (hfφ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), f z * φ.val z = 0) :
    0 ≤ ∫ z in spaceTimeCylinder D b c, weakIntegrand A W.value W.gradient φ z := by
  let U := spaceTimeCylinder D b c
  let μ : Measure (Space n × ℝ) := volume.restrict U
  have hμ : cylinderMeasure D b c = μ := propagation_cylinder_measure D b c
  let F (z : Space n × ℝ) := A z (W.gradient z)
  let B (z : Space n × ℝ) := inner ℝ (F z) (testSpatialGradient φ.val z)
  let T (z : Space n × ℝ) := testTimeDerivative φ.val z
  have hVm : MemLp W.value p.q μ := hμ ▸ W.energy.value_memLp
  have hFm : MemLp F p.dual.q μ := PParabolic.Coefficient.memLp_flux p (ν := ν) (Λ := Λ)
    A Measure.restrict_le_self (by rw [← propagation_cylinder_measure]; exact W.energy.gradient_memLp)
  have hB : Integrable B μ := Analysis.Internal.integrable_dual_inner p hFm
    (Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q μ)
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hT : Integrable (fun z => T z * W.value z) μ :=
    (hVm.integrable_mul
      (Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q μ)).congr
        (ae_of_all _ fun z => mul_comm _ _)
  have hF0 : ∀ᵐ z ∂μ, W.value z = 0 → F z = 0 := by
    have hg := Equation.LocalEnergy.Weak.ae_coherent_gradient_eq_zero_on_level (hD.prod isOpen_Ioo)
      (HasEnergyOn.Internal.toLocalEnergy W.energy).open_carriers.2 0
    filter_upwards [hg, ae_mono Measure.restrict_le_self
      (PParabolic.Coefficient.ae_flux_zero (p := p) (ν := ν) (Λ := Λ) (A := A))]
      with z hz hA hzero
    change A z (W.gradient z) = 0
    rw [hz hzero, hA]
  have hBlim : Tendsto (fun ε => ∫ z, zeroExtensionTruncation ε (W.value z) * B z ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, B z ∂μ)) := by
    apply Internal.truncation_integral_tendsto hVm.aestronglyMeasurable hB
    filter_upwards [hneg, hF0] with z hnz hf
    rcases hnz.lt_or_eq with hnz | hnz
    · simpa only [one_mul] using
        (PParabolic.Coefficient.Internal.tendsto_zeroExtensionTruncation_of_neg hnz).mul
          (tendsto_const_nhds (x := B z))
    · have hB0 : B z = 0 := by simp [B, hf hnz]
      simp only [hB0, mul_zero, tendsto_const_nhds]
  have hTlim : Tendsto (fun ε => ∫ z, T z * zeroExtensionPrimitive ε (W.value z) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, T z * W.value z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun ε z => T z * zeroExtensionPrimitive ε (W.value z))
      (fun z => ‖T z * W.value z‖) ?_ ?_ hT.norm ?_
    · have hTc : Continuous T :=
        (φ.property.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (0,1)))
      exact Eventually.of_forall fun ε => hTc.aestronglyMeasurable.mul
        ((continuous_iff_continuousAt.mpr fun x =>
          (Internal.truncationPrimitive_hasDerivAt ε x).continuousAt).comp_aestronglyMeasurable
            hVm.aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ae_of_all _ fun z => by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (Internal.abs_zeroExtensionPrimitive_le ε hε _) (norm_nonneg _)
    · filter_upwards [hneg] with z hz
      exact (tendsto_const_nhds (x := T z)).mul
        (PParabolic.Coefficient.Internal.tendsto_zeroExtensionPrimitive hz)
  have htest (ε : ℝ) (hε : 0 < ε) :
      0 ≤ -(∫ z, T z * zeroExtensionPrimitive ε (W.value z) ∂μ) +
        ∫ z, zeroExtensionTruncation ε (W.value z) * B z ∂μ := by
    obtain ⟨v, hv, hvval, hvgrad, hvtime⟩ :=
      Internal.weighted_truncation_test_with_gradient hn p hD hDb hbc W φ hφ ε hε
    let Bε := fun z => zeroExtensionTruncation ε (W.value z) * B z
    have hθm : AEStronglyMeasurable (fun z => zeroExtensionTruncation ε (W.value z)) μ :=
      (continuous_const.min (((continuous_neg : Continuous fun r : ℝ => -r).max
        continuous_const).div_const ε)).comp_aestronglyMeasurable hVm.aestronglyMeasurable
    have hBε : Integrable Bε μ :=
      hB.bdd_mul hθm (ae_of_all _ fun z => Internal.zeroExtensionTruncation_norm_le hε _)
    obtain ⟨hBεt, hBεx⟩ := Internal.slab_integrable_sections hBε
    let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo b c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hFm' : MemLp F p.dual.q (cylinderMeasure D b c) := by rw [hμ]; exact hFm
    have hFx := ae_timeMeasure_iff.mpr (Analysis.Internal.ae_memLp_sections p.dual hFm')
    have hfφ' : ∀ᵐ z ∂cylinderMeasure D b c, f z * φ.val z = 0 := by rw [hμ]; exact hfφ
    have hsource := (ae_timeMeasure_iff (P := fun τ => ∀ᵐ x ∂spatialMeasure D,
      f (x,τ) * φ.val (x,τ) = 0)).mpr
      (ae_spatial_sections (P := fun z => f z * φ.val z = 0) hfφ')
    have hsign : ∀ᵐ τ ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D,
        φ.val (x,τ.val) * Internal.truncationSlope ε (W.value (x,τ.val)) *
          inner ℝ (F (x,τ.val)) (W.gradient (x,τ.val)) ≤ 0 := by
      refine (ae_timeMeasure_iff (P := fun r => ∀ᵐ x ∂spatialMeasure D,
        φ.val (x,r) * Internal.truncationSlope ε (W.value (x,r)) *
          inner ℝ (F (x,r)) (W.gradient (x,r)) ≤ 0)).mpr ?_
      apply ae_spatial_sections (P := fun z => φ.val z * Internal.truncationSlope ε (W.value z) *
        inner ℝ (F z) (W.gradient z) ≤ 0)
      change ∀ᵐ z ∂cylinderMeasure D b c, _
      rw [hμ]
      filter_upwards [ae_mono Measure.restrict_le_self
          (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
      have hco : 0 ≤ inner ℝ (F z) (W.gradient z) :=
        (mul_nonneg (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le
          (Real.rpow_nonneg (norm_nonneg _) _)).trans (hz _)
      have hslope : Internal.truncationSlope ε (W.value z) ≤ 0 := by
        unfold Internal.truncationSlope
        split_ifs <;> first | exact neg_nonpos.mpr (inv_nonneg.mpr hε.le) | exact le_rfl
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hφ z) hslope) hco
    have hle : ∀ᵐ τ ∂timeMeasure b c, 0 ≤ W.derivative τ (v τ) +
        ∫ x, Bε (x,τ.val) ∂spatialMeasure D := by
      filter_upwards [hW, hvval, hvgrad, hBεx, hFx, hsource, hsign]
        with τ hτ hval hgrad hBi hFi hf hsi
      have hsrc : ∫ x, f (x,τ.val) * (v τ).val.snd x ∂spatialMeasure D = 0 := by
        rw [← integral_zero]
        apply integral_congr_ae
        filter_upwards [hval, hf] with x hx hfx
        rw [hx, ← mul_assoc, hfx, zero_mul]
      have hflux : (∫ x, inner ℝ (F (x,τ.val)) ((v τ).val.fst.val.snd x) ∂spatialMeasure D) ≤
          ∫ x, Bε (x,τ.val) ∂spatialMeasure D := by
        apply integral_mono_ae (Analysis.Internal.integrable_dual_inner p hFi
          (Lp.memLp (v τ).val.fst.val.snd)) hBi
        filter_upwards [hgrad, hsi] with x hx hs
        rw [hx, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_le_of_nonpos_left hs
      rw [hτ (v τ), hsrc]
      linarith only [hflux]
    rw [← hvtime, Internal.slab_integral_fubini _ hBε, ← integral_add
      (FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p W.derivative_memLp hv) hBεt]
    exact integral_nonneg_of_ae hle
  have hlim := ge_of_tendsto (hTlim.neg.add hBlim) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact htest ε hε)
  have heq : weakIntegrand A W.value W.gradient φ = fun z => -(T z * W.value z) + B z := by
    funext z
    dsimp [weakIntegrand, T, B, F]
    ring
  rw [heq]
  change 0 ≤ ∫ z, (-(fun z => T z * W.value z)) z + B z ∂μ
  rw [integral_add hT.neg hB, integral_neg']
  exact hlim

set_option maxHeartbeats 800000 in
set_option linter.unusedVariables false in
/-- The nonnegative penalty extends across the lateral wall on the source-free exterior. -/
theorem _root_.PParabolic.Coefficient.Internal.penalty_exterior_weak_extension {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (hdeg : 2 < p.val) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (R : ℝ) (a : ℝ) (ha : 0 < a) (s t : ℝ) (hst : s < t) (L : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (P : HPath (quantitativePhysicalBall (0 : Space n) L) s t) (hweak : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) L) s t) u G f) (htrace : HasZeroLateralProfileOn p (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) L) (Ioo s t) u G) (hzero : P (initialTime hst) = 0) (hId : ∀ τ : ClosedTime s t, IsIdentifiedSlice u P τ) (hsource : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (PParabolic.Coefficient.Harnack.exterior R) s t), f z = 0) (hbound : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) L) s t), u z ∈ Icc 0 a) : let D := quantitativePhysicalBall (0 : Space n) L; let u₀ := (Prod.fst ⁻¹' D).indicator u; let G₀ := (Prod.fst ⁻¹' D).indicator G; PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder (PParabolic.Coefficient.Harnack.exterior R) s t) u₀ G₀ ∧ ∃ P₀ : HPath (PParabolic.Coefficient.Harnack.exterior R) s t, P₀ (initialTime hst) = 0 ∧ ∀ τ : ClosedTime s t, IsIdentifiedSlice u₀ P₀ τ := by
  intro D u₀ G₀
  let E := Harnack.exterior (n := n) R
  let U := spaceTimeCylinder D s t
  let V := spaceTimeCylinder E s t
  have hD : IsOpen D := FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _
  have hDb : Bornology.IsBounded D := FunctionSpaces.Internal.isBounded_quantitativePhysicalBall _ _
  have hE : IsOpen E := by
    have hc : Continuous (spatialLength (n := n)) := by
      rw [show spatialLength (n := n) = (fun x => ‖HilbertVec.ofVecL n x‖) from
        funext Analysis.spatialLength_eq_norm]
      exact (HilbertVec.ofVecL n).continuous.norm
    exact isOpen_lt continuous_const hc
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hV : IsOpen V := hE.prod isOpen_Ioo
  have htraceNeg : HasZeroLateralProfileOn p hD (Ioo s t) (-u) (-G) := by
    obtain ⟨w, hw, hwrep⟩ := htrace
    refine ⟨-w, hw.neg, ?_⟩
    filter_upwards [hwrep] with τ hτ
    exact ⟨(Lp.coeFn_neg (w τ).val.fst).trans hτ.1.neg,
      (Lp.coeFn_neg (w τ).val.snd).trans hτ.2.neg⟩
  obtain ⟨W, hw, hG, hbalance⟩ := propagation_mixed_slab hn p hp (ν := ν) (Λ := Λ)
    A hD hDb hst (-P) (hweak.neg (ν := ν) (Λ := Λ)) htraceNeg
    (fun τ => (hId τ).neg)
  have hraw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u₀ G₀ := by
    have huM : MemLp u p.q (volume.restrict U) := by
      rw [← propagation_cylinder_measure, ← neg_neg u, ← hw]
      exact W.energy.value_memLp.neg
    have hGM : MemLp G p.q (volume.restrict U) := by
      rw [← propagation_cylinder_measure, ← neg_neg G, ← hG]
      exact W.energy.gradient_memLp.neg
    have hu₀M : MemLp (U.indicator u) p.q (volume : Measure (Space n × ℝ)) :=
      (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr huM
    have hG₀M : MemLp (U.indicator G) p.q (volume : Measure (Space n × ℝ)) :=
      (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hGM
    have hmask {X : Type} [Zero X] {z : Space n × ℝ} (hz : z.2 ∈ Ioo s t) (v : Space n × ℝ → X) :
        U.indicator v z = (Prod.fst ⁻¹' D).indicator v z := by
      by_cases hx : z.1 ∈ D
      · simp only [indicator_of_mem (show z ∈ U from ⟨hx,hz⟩),
          indicator_of_mem (show z ∈ Prod.fst ⁻¹' D from hx)]
      · simp only [indicator_of_notMem (show z ∉ U from fun h => hx h.1),
          indicator_of_notMem (show z ∉ Prod.fst ⁻¹' D from hx)]
    have htV := ae_restrict_mem (μ := volume) hV.measurableSet
    refine ⟨(hu₀M.restrict V).aestronglyMeasurable.congr
        (htV.mono fun z hz => hmask hz.2 u),
      (hG₀M.restrict V).aestronglyMeasurable.congr (htV.mono fun z hz => hmask hz.2 G), ?_⟩
    intro K hK hKc b c hbc hfit
    let B := D ∪ K
    have hB := hD.union hK
    have hBb := hDb.union (hKc.isBounded.subset subset_closure)
    obtain ⟨_, _, _, _, _, _, henergy⟩ := correction_spatial_energy_zero_extension p D hD hDb
      s t hst B hB hBb subset_union_left W hBb
    have hsub : spaceTimeCylinder K b c ⊆ V := fun z hz =>
      hfit ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
    by_cases hKn : K.Nonempty
    · obtain ⟨x, hx⟩ := hKn
      have htime : Ioo b c ⊆ Ioo s t := fun τ hτ =>
        (hsub (show (x,τ) ∈ spaceTimeCylinder K b c from ⟨hx,hτ⟩)).2
      have hloc := HasEnergyOn.Internal.restrict
        (HasEnergyOn.Internal.neg_value_gradient (h := henergy)) (subset_union_right : K ⊆ B) htime
      apply HasEnergyOn.Internal.congr_ae hloc
      · rw [propagation_cylinder_measure]
        filter_upwards [ae_restrict_mem (hK.measurableSet.prod measurableSet_Ioo)] with z hz
        have hh := hmask (hsub hz).2 (-u)
        change -(U.indicator W.value z) = u₀ z
        rw [hw, hh]
        by_cases hx : z.1 ∈ D <;> simp [u₀, hx]
      · rw [propagation_cylinder_measure]
        filter_upwards [ae_restrict_mem (hK.measurableSet.prod measurableSet_Ioo)] with z hz
        have hh := hmask (hsub hz).2 (-G)
        change -(U.indicator W.gradient z) = G₀ z
        rw [hG, hh]
        by_cases hx : z.1 ∈ D <;> simp [G₀, hx]
    · rw [Set.not_nonempty_iff_eq_empty.mp hKn]
      refine ⟨?_, ?_, ?_⟩
      · simp [cylinderMeasure]
      · simp [cylinderMeasure]
      · exact Eventually.of_forall fun _ _ _ _ _ => by simp
  have hneg : ∀ᵐ z ∂volume.restrict U, W.value z ≤ 0 := by
    filter_upwards [hbound] with z hz
    rw [hw]
    exact neg_nonpos.mpr hz.1
  refine ⟨⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hV hraw MemLp.zero, ?_⟩, ?_⟩
  · intro φ hφ
    have hfφ : ∀ᵐ z ∂volume.restrict U, (-f) z * φ.val z = 0 := by
      filter_upwards [ae_mono (Measure.restrict_le_self (s := U))
        ((ae_restrict_iff' hV.measurableSet).mp hsource)] with z hz
      by_cases hzV : z ∈ V
      · simp [hz hzV]
      · rw [image_eq_zero_of_notMem_tsupport (fun hzφ => hzV (φ.property.2.2 hzφ)), mul_zero]
    have hge := propagation_signed_test (by omega : 1 ≤ n) p (ν := ν) (Λ := Λ) A hD hDb
      hst W (-f) (by simpa only [hG] using hbalance) hneg φ hφ hfφ
    rw [hw, hG, integral_congr_ae (PParabolic.Coefficient.weakIntegrand_neg
      (p := p) (ν := ν) (Λ := Λ) (A := A) (U := U) φ.val), integral_neg'] at hge
    have hpair : (∫ z in V, weakIntegrand A u₀ G₀ φ z) = ∫ z in U, weakIntegrand A u G φ z := by
      have hzeroV (z : Space n × ℝ) (hz : z ∉ V) : weakIntegrand A u₀ G₀ φ z = 0 :=
        PParabolic.Coefficient.weakIntegrand_eq_zero_of_notMem_tsupport (fun h => hz (φ.property.2.2 h))
      have hzeroU : ∀ᵐ z ∂(volume : Measure (Space n × ℝ)), z ∉ U →
          weakIntegrand A u₀ G₀ φ z = 0 := by
        filter_upwards [PParabolic.Coefficient.ae_flux_zero (p := p) (ν := ν) (Λ := Λ) (A := A)]
          with z hz hzU
        by_cases hzV : z ∈ V
        · have hzD : z.1 ∉ D := fun h => hzU ⟨h,hzV.2⟩
          simp [weakIntegrand, u₀, G₀, hzD, hz]
        · exact hzeroV z hzV
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV,
        ← setIntegral_eq_integral_of_ae_compl_eq_zero hzeroU]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      simp [weakIntegrand, u₀, G₀, hz.1]
    rw [hpair]
    simpa using hge
  · let Q := P.spatialZeroExtension hD (subset_univ D)
    let P₀ := spatialRestrictPath (subset_univ E) Q
    refine ⟨P₀, ?_, ?_⟩
    · change restrictValue (subset_univ E)
        (Obstacle.Internal.Evolution.valueZeroExtension hD (subset_univ D) (P _)) = 0
      rw [hzero, map_zero, map_zero]
    · intro τ
      have haeu := (ae_eq_restrict_iff_indicator_ae_eq hD.measurableSet).mp (hId τ)
      have hq := Obstacle.Internal.Evolution.valueZeroExtension_ae hD (subset_univ D) (P τ)
      have hq' : (Q τ : Space n → ℝ) =ᵐ[volume] D.indicator (P τ : Space n → ℝ) := by
        change ((Obstacle.Internal.Evolution.valueZeroExtension hD (subset_univ D) (P τ)) :
          Space n → ℝ) =ᵐ[volume] D.indicator (P τ : Space n → ℝ)
        simpa only [spatialMeasure, Measure.restrict_univ] using hq
      have huq : (fun x => u₀ (x,τ.val)) =ᵐ[volume] (Q τ : Space n → ℝ) := by
        filter_upwards [haeu, hq'] with x hx hqx
        rw [hqx, ← hx]
        by_cases h : x ∈ D <;> simp [u₀, h]
      have huE : (fun x => u₀ (x,τ.val)) =ᵐ[spatialMeasure E] (Q τ : Space n → ℝ) :=
        ae_mono Measure.restrict_le_self huq
      exact huE.trans (restrictValue_ae (subset_univ E) (Q τ)).symm

set_option linter.unusedVariables false in
/-- The propagation radius is uniform across finite references, fields, and closed penalty slices. -/
theorem _root_.PParabolic.Coefficient.Internal.uniform_penalty_exterior_propagation {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (hdeg : 2 < p.val) (hν : 0 < ν) (hΛ : 0 < Λ) (R : ℝ) (a : ℝ) (ha : 0 < a) (s t : ℝ) (hst : s < t) : ∃ c : ℝ, R < c ∧ ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (L : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (P : HPath (quantitativePhysicalBall (0 : Space n) L) s t) (hweak : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) L) s t) u G f) (htrace : HasZeroLateralProfileOn p (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall (0 : Space n) L) (Ioo s t) u G) (hzero : P (initialTime hst) = 0) (hId : ∀ τ : ClosedTime s t, IsIdentifiedSlice u P τ) (hsource : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (PParabolic.Coefficient.Harnack.exterior R) s t), f z = 0) (hbound : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) L) s t), u z ∈ Icc 0 a), c < L → let D := quantitativePhysicalBall (0 : Space n) L; let u₀ := (Prod.fst ⁻¹' D).indicator u; let G₀ := (Prod.fst ⁻¹' D).indicator G; PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder (PParabolic.Coefficient.Harnack.exterior R) s t) u₀ G₀ → (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (PParabolic.Coefficient.Harnack.exterior c) s t), u₀ z = 0) ∧ ∀ τ : ClosedTime s t, ∀ᵐ x ∂spatialMeasure (PParabolic.Coefficient.Harnack.exterior c), u₀ (x,τ.val) = 0 := by
  obtain ⟨c, hc, hprop⟩ :=
    Harnack.Internal.exists_finite_reference_exterior_radius_of_weak_extension
      n hn p hdeg (ν := ν) (Λ := Λ) hν hΛ (R := R) ha hst
  refine ⟨c, hc, ?_⟩
  intro A _ L u G f P hweak htrace hzero hId hsource hbound hcL D u₀ G₀ _
  have hext := penalty_exterior_weak_extension hn p hp ν Λ ν₁ hdeg A R a ha s t hst
    L u G f P hweak htrace hzero hId hsource hbound
  exact hprop L hcL A u G P hext.1 hbound hId hzero

end PParabolic.Coefficient.Internal
