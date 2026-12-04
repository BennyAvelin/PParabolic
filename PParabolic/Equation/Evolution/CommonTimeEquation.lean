/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators

import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.Trace.TestDensity
import PParabolic.Equation.Weak.Trace.ProductTest
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Common-time equations from integrated reaction and homogeneous residual identities.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
namespace PParabolic.Equation.Internal.Evolution
variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)
local notation "V" => DirichletSpace hn p ho hb
local notation "Vstar" => StrongDual ℝ V
private def zeroExtendReactionResidual {b T : ℝ} {X : Type*} [Zero X]
    (f : Time b T → X) (x : ℝ) : X :=
  if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0

private theorem zero_extend_dual_coe {b T : ℝ} {X : Type*} [Zero X]
    (f : Time b T → X) (t : Time b T) : zeroExtendReactionResidual f t.val = f t := by
  simp only [zeroExtendReactionResidual, dif_pos t.property]

private theorem integrable_zero_extend_dual {b T : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : Time b T → X) (hf : Integrable f (timeMeasure b T)) :
    Integrable (zeroExtendReactionResidual f) volume := by
  have hI : IntegrableOn (zeroExtendReactionResidual f) (Ioo b T) := by
    change Integrable (zeroExtendReactionResidual f) (volume.restrict (Ioo b T))
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, zero_extend_dual_coe, timeMeasure] using hf
  apply hI.integrable_of_forall_notMem_eq_zero
  intro x hx
  simp [zeroExtendReactionResidual, hx]

private theorem integral_zero_extend_dual_smul {b T : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : Time b T → X) (ψ : ℝ → ℝ) :
    (∫ x, ψ x • zeroExtendReactionResidual f x) =
      ∫ t : Time b T, ψ t.val • f t ∂timeMeasure b T := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioo b T) (fun x hx => by simp [zeroExtendReactionResidual, hx])]
  rw [← integral_subtype_comap measurableSet_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun t =>
    congrArg (fun z => ψ t.val • z) (zero_extend_dual_coe f t)
/-- (manuscript, `supp:lem:test-limit`): Identify the residual as zero in the
Bochner dual and use one full-measure time set for its physical equation against
every spatial test. The proof uses the integrated identity and the Banach-valued
fundamental lemma, without separability of the ambient dual.
-/
theorem ae_euler_equation_of_integral_equation
    {b T : ℝ} (_hbt : b < T)
    (d : Lp Vstar p.dual.q (timeMeasure b T))
    (Xi : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
    (r : Lp ℝ p.dual.q (spaceTimeMeasure D b T))
    (hAllTests : ∀ w : Lp V p.q (timeMeasure b T),
      Integrable (fun t => d t (w t)) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, inner ℝ (Xi (x, t)) ((w t).gradientLp x)
        ∂spatialMeasure D) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, r (x, t) * (w t).scalarLp x
        ∂spatialMeasure D) (timeMeasure b T) ∧
      (∫ t, d t (w t) ∂timeMeasure b T) +
        (∫ t, ∫ x, inner ℝ (Xi (x, t)) ((w t).gradientLp x)
          ∂spatialMeasure D ∂timeMeasure b T) =
        ∫ t, ∫ x, r (x, t) * (w t).scalarLp x
          ∂spatialMeasure D ∂timeMeasure b T)
    (residualRep : Time b T → Vstar)
    (hResidualMem : MemLp residualRep p.dual.q (timeMeasure b T))
    (hResidualPair : ∀ᵐ t ∂timeMeasure b T, ∀ v : V,
      Integrable (fun x => inner ℝ (Xi (x, t)) (v.gradientLp x))
        (spatialMeasure D) ∧
      Integrable (fun x => r (x, t) * v.scalarLp x) (spatialMeasure D) ∧
      residualRep t v = d t v +
        (∫ x, inner ℝ (Xi (x, t)) (v.gradientLp x) ∂spatialMeasure D) -
        (∫ x, r (x, t) * v.scalarLp x ∂spatialMeasure D)) :
    ∀ᵐ t ∂timeMeasure b T,
      residualRep t = 0 ∧
      ∀ v : V,
        Integrable (fun x => inner ℝ (Xi (x, t)) (v.gradientLp x))
          (spatialMeasure D) ∧
        Integrable (fun x => r (x, t) * v.scalarLp x) (spatialMeasure D) ∧
        residualRep t v = d t v +
          (∫ x, inner ℝ (Xi (x, t)) (v.gradientLp x) ∂spatialMeasure D) -
          (∫ x, r (x, t) * v.scalarLp x ∂spatialMeasure D) ∧
        d t v +
          (∫ x, inner ℝ (Xi (x, t)) (v.gradientLp x) ∂spatialMeasure D) =
          ∫ x, r (x, t) * v.scalarLp x ∂spatialMeasure D := by
  have hResidualInt : Integrable residualRep (timeMeasure b T) :=
    hResidualMem.integrable p.dual.q_one_lt.le
  have hIntegratedZero :
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Ioo b T →
        (∫ t : Time b T, ψ t.val • residualRep t ∂timeMeasure b T) = 0 := by
    intro ψ hψ hψc hψs
    let hψv : ∀ z : V,
        MemLp (fun t : Time b T => ψ t.val • z) p.q (timeMeasure b T) := by
      intro z
      have hcont : Continuous (fun x : ℝ => ψ x • z) :=
        hψ.continuous.smul continuous_const
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
      exact MemLp.of_bound (hcont.comp continuous_subtype_val).aestronglyMeasurable C
        (Eventually.of_forall fun t =>
          hC t.val ⟨t.property.1.le, t.property.2.le⟩)
    have hSmulInt : Integrable
        (fun t : Time b T => ψ t.val • residualRep t) (timeMeasure b T) :=
      PParabolic.FunctionSpaces.Internal.Evolution.integrable_time_smul hResidualInt hψ.continuous
    ext z
    rw [ContinuousLinearMap.integral_apply hSmulInt z]
    simp only [smul_apply, smul_eq_mul]
    let wMem := hψv z
    let w : Lp V p.q (timeMeasure b T) :=
      wMem.toLp (fun t : Time b T => ψ t.val • z)
    have hW : (fun t : Time b T => w t) =ᵐ[timeMeasure b T]
        (fun t => ψ t.val • z) := wMem.coeFn_toLp
    have hWData := hAllTests w
    rcases hWData with ⟨hDInt, hFluxInt, hReactInt, hIntegrated⟩
    have hPhysicalW : (fun t : Time b T => residualRep t (w t)) =ᵐ[timeMeasure b T]
        (fun t => d t (w t) +
          (∫ x, inner ℝ (Xi (x, t)) ((w t).gradientLp x) ∂spatialMeasure D) -
          (∫ x, r (x, t) * (w t).scalarLp x ∂spatialMeasure D)) := by
      filter_upwards [hResidualPair] with t ht
      rcases ht (w t) with ⟨_, _, hEquation⟩
      exact hEquation
    let fluxW : Time b T → ℝ := fun t =>
      ∫ x, inner ℝ (Xi (x, t)) ((w t).gradientLp x) ∂spatialMeasure D
    let reactW : Time b T → ℝ := fun t =>
      ∫ x, r (x, t) * (w t).scalarLp x ∂spatialMeasure D
    have hFluxWInt : Integrable fluxW (timeMeasure b T) := hFluxInt
    have hReactWInt : Integrable reactW (timeMeasure b T) := hReactInt
    have hIntegralSplit :
        (∫ t : Time b T, d t (w t) + fluxW t - reactW t ∂timeMeasure b T) =
          (∫ t, d t (w t) ∂timeMeasure b T) +
            (∫ t, fluxW t ∂timeMeasure b T) -
            (∫ t, reactW t ∂timeMeasure b T) := by
      calc
        (∫ t, d t (w t) + fluxW t - reactW t ∂timeMeasure b T) =
            (∫ t, d t (w t) + fluxW t ∂timeMeasure b T) -
              (∫ t, reactW t ∂timeMeasure b T) :=
          integral_sub (hDInt.add hFluxWInt) hReactWInt
        _ = _ := by rw [integral_add hDInt hFluxWInt]
    have hIntegrated' :
        (∫ t, d t (w t) ∂timeMeasure b T) +
          (∫ t, fluxW t ∂timeMeasure b T) =
            ∫ t, reactW t ∂timeMeasure b T := by
      simpa [fluxW, reactW] using hIntegrated
    have hResidualWZero :
        (∫ t : Time b T, residualRep t (w t) ∂timeMeasure b T) = 0 := by
      calc
        (∫ t, residualRep t (w t) ∂timeMeasure b T) =
            ∫ t, d t (w t) + fluxW t - reactW t ∂timeMeasure b T :=
          integral_congr_ae hPhysicalW
        _ = (∫ t, d t (w t) ∂timeMeasure b T) +
              (∫ t, fluxW t ∂timeMeasure b T) -
              (∫ t, reactW t ∂timeMeasure b T) := hIntegralSplit
        _ = 0 := by linarith only [hIntegrated']
    have hScalarZero :
        (∫ t : Time b T, ψ t.val * residualRep t z ∂timeMeasure b T) = 0 := by
      have hPair :
          (∫ t : Time b T, ψ t.val * residualRep t z ∂timeMeasure b T) =
            ∫ t : Time b T, residualRep t (w t) ∂timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [hW] with t ht
        rw [ht]
        simp only [map_smul, smul_eq_mul]
      rw [hPair]
      exact hResidualWZero
    exact hScalarZero
  have hResidualZeroReal :
      ∀ᵐ x ∂volume, x ∈ Ioo b T → zeroExtendReactionResidual residualRep x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((integrable_zero_extend_dual residualRep hResidualInt).locallyIntegrable.locallyIntegrableOn
        (Ioo b T))
    intro ψ hψ hψc hψs
    rw [integral_zero_extend_dual_smul]
    exact hIntegratedZero ψ hψ hψc hψs
  have hResidualZeroRestrict :
      ∀ᵐ x ∂(volume.restrict (Ioo b T)), zeroExtendReactionResidual residualRep x = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hResidualZeroReal
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hResidualZeroRestrict
  have hResidualZero : ∀ᵐ t ∂timeMeasure b T, residualRep t = 0 := by
    have hmap := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp
      hResidualZeroRestrict
    filter_upwards [hmap] with t ht
    rw [zero_extend_dual_coe] at ht
    exact ht
  filter_upwards [hResidualZero, hResidualPair] with t hResidualZeroT hPair
  refine ⟨hResidualZeroT, ?_⟩
  intro v
  rcases hPair v with ⟨hFluxInt, hReactInt, hResidualEquation⟩
  refine ⟨hFluxInt, hReactInt, hResidualEquation, ?_⟩
  have hResidualValue : residualRep t v = 0 := congrArg (fun f : Vstar => f v) hResidualZeroT
  have hEquationZero :
      d t v + (∫ x, inner ℝ (Xi (x, t)) (v.gradientLp x) ∂spatialMeasure D) -
        (∫ x, r (x, t) * v.scalarLp x ∂spatialMeasure D) = 0 := by
    rw [← hResidualValue]
    exact hResidualEquation.symm
  exact sub_eq_zero.mp hEquationZero

open FunctionSpaces FunctionSpaces.Evolution
private theorem exists_global_norm_bound_of_hasCompactSupport
    {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    {f : α → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C (0 : ℝ), le_max_right C (0 : ℝ), ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left C (0 : ℝ))
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simpa only [norm_zero] using le_max_right C (0 : ℝ)

private theorem separatedTest_properties
    {n : ℕ} {D : Set (Space n)} {δ τ : ℝ}
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ D)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Set.Ioo δ τ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Space n × ℝ => f z.1 * ψ z.2) ∧
    HasCompactSupport (fun z : Space n × ℝ => f z.1 * ψ z.2) ∧
    tsupport (fun z : Space n × ℝ => f z.1 * ψ z.2) ⊆ D ×ˢ Set.Ioo δ τ := by
  let Φ : Space n × ℝ → ℝ := fun z => f z.1 * ψ z.2
  have hΦsmooth : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    (hf.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  let K : Set (Space n × ℝ) := tsupport f ×ˢ tsupport ψ
  have hK : IsCompact K := hc.isCompact.prod hcψ.isCompact
  have hΦcompact : HasCompactSupport Φ := by
    apply HasCompactSupport.intro hK
    intro z hz
    have hzK : z.1 ∉ tsupport f ∨ z.2 ∉ tsupport ψ := by
      simpa only [K, Set.mem_prod, not_and_or] using hz
    rcases hzK with hx | ht
    · simp only [Φ]
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    · simp only [Φ]
      rw [image_eq_zero_of_notMem_tsupport ht, mul_zero]
  have hfx : tsupport (fun z : Space n × ℝ => f z.1) ⊆ Prod.fst ⁻¹' tsupport f := by
    apply closure_minimal
    · intro z hz
      change f z.1 ≠ 0 at hz
      exact subset_closure hz
    · exact (isClosed_tsupport f).preimage continuous_fst
  have hψt : tsupport (fun z : Space n × ℝ => ψ z.2) ⊆ Prod.snd ⁻¹' tsupport ψ := by
    apply closure_minimal
    · intro z hz
      change ψ z.2 ≠ 0 at hz
      exact subset_closure hz
    · exact (isClosed_tsupport ψ).preimage continuous_snd
  have hΦx : tsupport Φ ⊆ Prod.fst ⁻¹' tsupport f := by
    calc
      tsupport Φ ⊆ tsupport (fun z : Space n × ℝ => f z.1) := by
        exact tsupport_mul_subset_left
      _ ⊆ Prod.fst ⁻¹' tsupport f := hfx
  have hΦt : tsupport Φ ⊆ Prod.snd ⁻¹' tsupport ψ := by
    calc
      tsupport Φ ⊆ tsupport (fun z : Space n × ℝ => ψ z.2) := by
        simpa only [mul_comm] using
          (tsupport_mul_subset_left : tsupport (fun z : Space n × ℝ =>
            ψ z.2 * f z.1) ⊆ tsupport (fun z => ψ z.2))
      _ ⊆ Prod.snd ⁻¹' tsupport ψ := hψt
  refine ⟨hΦsmooth, hΦcompact, ?_⟩
  intro z hz
  exact ⟨hs (hΦx hz), hsψ (hΦt hz)⟩

private theorem integratedResidual_zero_of_supportedSmooth
    (p : Exponent) (hp2 : 2 < p.val)
    {n : ℕ} (hn : 2 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (_hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → DirichletDual hn p ho hb)
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D]
        (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : DirichletSpace hn p ho hb, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioo δ τ →
      (∫ t, inner ℝ (U.interior t)
        (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (old_energy_exponent_bridge hn hp2) φ) *
          deriv ψ t.val ∂timeMeasure δ τ) =
        -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D]
        ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D]
        ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Set.Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
    (R0 : Time δ τ → DirichletDual hn p ho hb)
    (hR0mem : MemLp R0 p.dual.q (timeMeasure δ τ))
    (hR0pair : ∀ᵐ t ∂timeMeasure δ τ, ∀ φ : DirichletSpace hn p ho hb,
      Integrable (fun x => inner ℝ
        (Equation.pFlux p ((u t).val.snd x)) (φ.gradientLp x))
        (spatialMeasure D) ∧
      R0 t φ = d t φ +
        ∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
          (φ.gradientLp x) ∂spatialMeasure D)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcf : HasCompactSupport f) (hsf : tsupport f ⊆ D)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Set.Ioo δ τ) :
    ∫ t, ψ t.val * R0 t
      (DirichletSpace.ofSupportedSmooth f hf hcf hsf) ∂timeMeasure δ τ = 0 := by
  let : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (spaceTimeMeasure D δ τ) :=
    inferInstanceAs (IsFiniteMeasure
      ((spatialMeasure D).prod (timeMeasure δ τ)))
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let w : DirichletSpace hn p ho hb :=
    DirichletSpace.ofSupportedSmooth f hf hcf hsf
  let Φ : Space n × ℝ → ℝ := fun z => f z.1 * ψ z.2
  have hL2f : MemLp f 2 (spatialMeasure D) :=
    (hf.continuous.memLp_of_hasCompactSupport hcf).restrict D
  have hValue : FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      (old_energy_exponent_bridge hn hp2) w = hL2f.toLp f := by
    rw [← DirichletSpace.toValueContinuousLinearMap_apply]
    simpa only [w] using DirichletSpace.toValueContinuousLinearMap_ofSupportedSmooth
      (old_energy_exponent_bridge hn hp2) f hf hcf hsf hL2f
  have hgrad : (fun x => w.gradientLp x) =ᵐ[spatialMeasure D]
      smoothSpatialGradient f := by
    have hgm := FunctionSpaces.Internal.memLp_smoothSpatialGradient
      (D := D) p hf hcf
    simpa only [w, DirichletSpace.ofSupportedSmooth, DirichletSpace.fromClass,
      DirichletSpace.gradientLp, FunctionSpaces.Internal.supportedSmoothPair,
      WithLp.toLp_snd] using hgm.coeFn_toLp
  have hΦprops := separatedTest_properties f hf hcf hsf ψ hψ hcψ hsψ
  have hΦsmooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    simpa only [Φ] using hΦprops.1
  have hΦcompact : HasCompactSupport Φ := by
    simpa only [Φ] using hΦprops.2.1
  have hΦsupport : tsupport Φ ⊆ D ×ˢ Set.Ioo δ τ := by
    simpa only [Φ] using hΦprops.2.2
  obtain ⟨vJ, GJ, hsections⟩ :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.exists_full_joint_value_gradient
      hb u hu
  have hvJae : v =ᵐ[spaceTimeMeasure D δ τ] vJ := by
    apply FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hv (Lp.aestronglyMeasurable vJ)
    filter_upwards [hvu, hsections] with t hvt hsec
    exact hvt.trans hsec.1.symm
  have hGJae : G =ᵐ[spaceTimeMeasure D δ τ] GJ := by
    apply FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hG (Lp.aestronglyMeasurable GJ)
    filter_upwards [hGu, hsections] with t hGt hsec
    exact hGt.trans hsec.2.symm
  have hvMem : MemLp v p.q (spaceTimeMeasure D δ τ) :=
    (Lp.memLp vJ).ae_eq hvJae.symm
  have hGMem : MemLp G p.q (spaceTimeMeasure D δ τ) :=
    (Lp.memLp GJ).ae_eq hGJae.symm
  have hfluxMem : MemLp (fun xt => Equation.pFlux p (G xt)) p.dual.q
      (spaceTimeMeasure D δ τ) := Equation.Internal.memLp_pFlux p hGMem
  have hψderivCont : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
  have hgradCont : Continuous (smoothSpatialGradient f) :=
    FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
      (hf.of_le (by simp))
  obtain ⟨Cf, hCf0, hCf⟩ :=
    exists_global_norm_bound_of_hasCompactSupport hf.continuous hcf
  obtain ⟨Cψ, hCψ0, hCψ⟩ :=
    exists_global_norm_bound_of_hasCompactSupport hψ.continuous hcψ
  obtain ⟨Cψd, hCψd0, hCψd⟩ :=
    exists_global_norm_bound_of_hasCompactSupport hψderivCont hcψ.deriv
  obtain ⟨Cg, hCg0, hCg⟩ := exists_global_norm_bound_of_hasCompactSupport
    hgradCont (FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcf)
  have hAcont : Continuous (fun xt : Space n × Time δ τ =>
      f xt.1 * deriv ψ xt.2.val) :=
    (hf.continuous.comp continuous_fst).mul
      (hψderivCont.comp (continuous_subtype_val.comp continuous_snd))
  have hBcont : Continuous (fun xt : Space n × Time δ τ =>
      ψ xt.2.val • smoothSpatialGradient f xt.1) :=
    (hψ.continuous.comp (continuous_subtype_val.comp continuous_snd)).smul
      (hgradCont.comp continuous_fst)
  have hAq : MemLp (fun xt : Space n × Time δ τ =>
      f xt.1 * deriv ψ xt.2.val) p.dual.q (spaceTimeMeasure D δ τ) := by
    apply MemLp.of_bound hAcont.aestronglyMeasurable (Cf * Cψd)
    filter_upwards with xt
    rw [norm_mul]
    exact mul_le_mul (hCf xt.1) (hCψd xt.2) (norm_nonneg _) hCf0
  have hBq : MemLp (fun xt : Space n × Time δ τ =>
      ψ xt.2.val • smoothSpatialGradient f xt.1) p.q
        (spaceTimeMeasure D δ τ) := by
    apply MemLp.of_bound hBcont.aestronglyMeasurable (Cψ * Cg)
    filter_upwards with xt
    rw [norm_smul]
    exact mul_le_mul (hCψ xt.2.val) (hCg xt.1) (norm_nonneg _) hCψ0
  have hAint : Integrable
      (fun xt : Space n × Time δ τ =>
        -v xt * (f xt.1 * deriv ψ xt.2.val))
      (spaceTimeMeasure D δ τ) := by
    have hmul := hvMem.integrable_mul hAq.neg
    exact hmul.congr (Filter.Eventually.of_forall fun xt => by
      simp only [Pi.neg_apply, Pi.mul_apply]
      ring)
  let A : Space n × Time δ τ → ℝ := fun xt =>
    -v xt * (f xt.1 * deriv ψ xt.2.val)
  let B : Space n × Time δ τ → ℝ := fun xt =>
    inner ℝ (Equation.pFlux p (G xt))
      (ψ xt.2.val • smoothSpatialGradient f xt.1)
  have hAint' : Integrable A (spaceTimeMeasure D δ τ) := by
    simpa only [A] using hAint
  have hBint : Integrable B (spaceTimeMeasure D δ τ) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hfluxMem hBq
  have hgradProduct (t : Time δ τ) (x : Space n) :
      smoothSpatialGradient (fun y => f y * ψ t.val) x =
        ψ t.val • smoothSpatialGradient f x := by
    let c : Space n → ℝ := fun _ => ψ t.val
    have hprod : (fun y : Space n => f y * ψ t.val) = f * c := by
      funext y
      rfl
    have hcgrad : smoothSpatialGradient c x = 0 := by
      apply PiLp.ext
      intro i
      simp [c, FunctionSpaces.smoothSpatialGradient]
    rw [hprod, _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.smoothSpatialGradient_mul
      hf contDiff_const x]
    simp only [hcgrad, smul_zero, zero_add, c]
  have hformula : ∀ xt : Space n × Time δ τ,
      -v xt * deriv (fun s => Φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => Φ (x,xt.2.val)) xt.1) =
      A xt + B xt := by
    intro xt
    simp only [A, B, Φ, deriv_const_mul_field, hgradProduct]
  have hPDE := heq Φ hΦsmooth hΦcompact hΦsupport
  have hPDEsimple : (∫ xt, A xt + B xt ∂spaceTimeMeasure D δ τ) = 0 := by
    calc
      _ = ∫ xt, -v xt * deriv (fun s => Φ (xt.1,s)) xt.2.val +
          inner ℝ (Equation.pFlux p (G xt))
            (smoothSpatialGradient (fun x => Φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ := by
        apply integral_congr_ae
        filter_upwards with xt
        exact (hformula xt).symm
      _ = 0 := hPDE
  have hPDEsum : (∫ xt, A xt ∂spaceTimeMeasure D δ τ) +
      (∫ xt, B xt ∂spaceTimeMeasure D δ τ) = 0 := by
    rw [← integral_add hAint' hBint]
    exact hPDEsimple
  have hAouter : Integrable (fun t : Time δ τ => ∫ x,
      A (x,t) ∂spatialMeasure D) (timeMeasure δ τ) :=
    hAint'.swap.integral_prod_left
  have hBouter : Integrable (fun t : Time δ τ => ∫ x,
      B (x,t) ∂spatialMeasure D) (timeMeasure δ τ) :=
    hBint.swap.integral_prod_left
  have hAprod : (∫ xt, A xt ∂spaceTimeMeasure D δ τ) =
      ∫ t, ∫ x, A (x,t) ∂spatialMeasure D ∂timeMeasure δ τ := by
    calc
      _ = ∫ z, A z.swap ∂((timeMeasure δ τ).prod (spatialMeasure D)) :=
        (integral_prod_swap A).symm
      _ = _ := (integral_integral (f := fun t x => A (x,t)) hAint'.swap).symm
  have hBprod : (∫ xt, B xt ∂spaceTimeMeasure D δ τ) =
      ∫ t, ∫ x, B (x,t) ∂spatialMeasure D ∂timeMeasure δ τ := by
    calc
      _ = ∫ z, B z.swap ∂((timeMeasure δ τ).prod (spatialMeasure D)) :=
        (integral_prod_swap B).symm
      _ = _ := (integral_integral (f := fun t x => B (x,t)) hBint.swap).symm
  have hAtime : (∫ t, ∫ x, A (x,t) ∂spatialMeasure D
      ∂timeMeasure δ τ) =
      ∫ t, -(inner ℝ (U.interior t)
        (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (old_energy_exponent_bridge hn hp2) w) *
          deriv ψ t.val) ∂timeMeasure δ τ := by
    apply integral_congr_ae
    filter_upwards [hvu, huU] with t hvt hUt
    have hAE : (fun x => A (x,t)) =ᵐ[spatialMeasure D]
        (fun x => -((U.interior t x * f x) * deriv ψ t.val)) := by
      filter_upwards [hvt, hUt] with x hvx hUx
      simp only [A]
      rw [hvx, hUx]
      ring
    rw [integral_congr_ae hAE, integral_neg, integral_mul_const]
    have hUinner : inner ℝ (U.interior t)
        (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (old_energy_exponent_bridge hn hp2) w) =
        ∫ x, U.interior t x * f x ∂spatialMeasure D := by
      rw [L2.inner_def, hValue]
      apply integral_congr_ae
      filter_upwards [hL2f.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial, hx]
      ring
    rw [hUinner]
  have hBtime : (∫ t, ∫ x, B (x,t) ∂spatialMeasure D
      ∂timeMeasure δ τ) =
      ∫ t, ψ t.val *
        (∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
          (w.gradientLp x) ∂spatialMeasure D) ∂timeMeasure δ τ := by
    apply integral_congr_ae
    filter_upwards [hGu] with t hGt
    have hfluxEq : (fun x =>
        inner ℝ (Equation.pFlux p (G (x,t)))
          (ψ t.val • smoothSpatialGradient f x)) =ᵐ[spatialMeasure D]
        (fun x => ψ t.val * inner ℝ
          (Equation.pFlux p ((u t).val.snd x)) (w.gradientLp x)) := by
      filter_upwards [hGt, hgrad] with x hGx hgradx
      rw [hGx, hgradx]
      simp only [real_inner_smul_right]
    rw [integral_congr_ae hfluxEq, integral_const_mul]
  have hψLp : MemLp (fun t : Time δ τ => ψ t.val) p.q
      (timeMeasure δ τ) := by
    apply MemLp.of_bound
      (f := fun t : Time δ τ => ψ t.val)
      ((hψ.continuous.comp continuous_subtype_val).aestronglyMeasurable) Cψ
    filter_upwards with t
    exact hCψ t.val
  have hDint : Integrable (fun t => d t w * ψ t.val)
      (timeMeasure δ τ) := by
    let eval : DirichletDual hn p ho hb →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ w
    have hdEval : MemLp (fun t => d t w) p.dual.q (timeMeasure δ τ) := by
      exact eval.comp_memLp' hd
    exact hdEval.integrable_mul hψLp
  let hQ : Time δ τ → ℝ := fun t =>
    ∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
      (w.gradientLp x) ∂spatialMeasure D
  have hQmul : Integrable (fun t => ψ t.val * hQ t)
      (timeMeasure δ τ) := by
    have hBiterEq : (fun t => ∫ x, B (x,t) ∂spatialMeasure D) =ᵐ[timeMeasure δ τ]
        (fun t => ψ t.val * hQ t) := by
      filter_upwards [hGu] with t hGt
      have hfluxEq : (fun x =>
          inner ℝ (Equation.pFlux p (G (x,t)))
            (ψ t.val • smoothSpatialGradient f x)) =ᵐ[spatialMeasure D]
          (fun x => ψ t.val * inner ℝ
            (Equation.pFlux p ((u t).val.snd x)) (w.gradientLp x)) := by
        filter_upwards [hGt, hgrad] with x hGx hgradx
        rw [hGx, hgradx]
        simp only [real_inner_smul_right]
      rw [integral_congr_ae hfluxEq, integral_const_mul]
    exact hBouter.congr hBiterEq
  have hR0Eval : MemLp (fun t => R0 t w) p.dual.q
      (timeMeasure δ τ) := by
    let eval : DirichletDual hn p ho hb →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ w
    exact eval.comp_memLp' hR0mem
  have hR0int : Integrable (fun t => ψ t.val * R0 t w)
      (timeMeasure δ τ) := hψLp.integrable_mul hR0Eval
  have hR0id : ∀ᵐ t ∂timeMeasure δ τ,
      R0 t w = d t w + hQ t := by
    filter_upwards [hR0pair] with t ht
    simpa [hQ] using (ht w).2
  have hsumIntegrable : Integrable
      (fun t => ψ t.val * (d t w + hQ t)) (timeMeasure δ τ) :=
    (hDint.add hQmul).congr (Filter.Eventually.of_forall fun t => by
      dsimp
      ring)
  have hAeval : (∫ t, ∫ x, A (x,t) ∂spatialMeasure D ∂timeMeasure δ τ) =
      ∫ t, d t w * ψ t.val ∂timeMeasure δ τ := by
    calc
      _ = ∫ t, -(inner ℝ (U.interior t)
          (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (old_energy_exponent_bridge hn hp2) w) *
            deriv ψ t.val) ∂timeMeasure δ τ := hAtime
      _ = -(∫ t, inner ℝ (U.interior t)
          (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (old_energy_exponent_bridge hn hp2) w) *
            deriv ψ t.val ∂timeMeasure δ τ) := by rw [integral_neg]
      _ = ∫ t, d t w * ψ t.val ∂timeMeasure δ τ := by
        rw [hderiv w ψ hψ hcψ hsψ]
        ring
  have hPDEtime :
      (∫ t, d t w * ψ t.val ∂timeMeasure δ τ) +
        (∫ t, ψ t.val * hQ t ∂timeMeasure δ τ) = 0 := by
    rw [hAprod, hBprod, hAeval, hBtime] at hPDEsum
    simpa [hQ] using hPDEsum
  have hR0id' : (∫ t, ψ t.val * R0 t w ∂timeMeasure δ τ) =
      ∫ t, ψ t.val * (d t w + hQ t) ∂timeMeasure δ τ := by
    apply integral_congr_ae
    filter_upwards [hR0id] with t ht
    rw [ht]
  calc
    (∫ t, ψ t.val * R0 t w ∂timeMeasure δ τ) =
        ∫ t, ψ t.val * (d t w + hQ t) ∂timeMeasure δ τ := hR0id'
    _ = ∫ t, (d t w * ψ t.val) + (ψ t.val * hQ t)
        ∂timeMeasure δ τ := by
      apply integral_congr_ae
      filter_upwards with t
      ring
    _ = (∫ t, d t w * ψ t.val ∂timeMeasure δ τ) +
        (∫ t, ψ t.val * hQ t ∂timeMeasure δ τ) := integral_add hDint hQmul
    _ = 0 := hPDEtime
/-- (manuscript, `nproof:homogeneous-replacement`,
`bridge:negative-part-membership`): The original time derivative and smooth
spacetime equation annihilate the common integrated residual in the Dirichlet dual.
-/
theorem integral_homogeneous_residual_eq_zero
    (p : Exponent) (hp2 : 2 < p.val)
    {n : ℕ} (hn : 2 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (_hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → DirichletDual hn p ho hb)
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D]
        (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : DirichletSpace hn p ho hb, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioo δ τ →
      (∫ t, inner ℝ (U.interior t)
        (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (old_energy_exponent_bridge hn hp2) φ) * deriv ψ t.val
          ∂timeMeasure δ τ) =
        -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D]
        ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D]
        ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Set.Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
    (R0 : Time δ τ → DirichletDual hn p ho hb)
    (hR0mem : MemLp R0 p.dual.q (timeMeasure δ τ))
    (hR0pair : ∀ᵐ t ∂timeMeasure δ τ, ∀ φ : DirichletSpace hn p ho hb,
      Integrable (fun x => inner ℝ
        (Equation.pFlux p ((u t).val.snd x)) (φ.gradientLp x))
        (spatialMeasure D) ∧
      R0 t φ = d t φ +
        ∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
          (φ.gradientLp x) ∂spatialMeasure D) :
    ∀ (ψ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo δ τ →
      (∫ t, ψ t.val • R0 t ∂timeMeasure δ τ) = 0 := by
  let : IsFiniteMeasure (timeMeasure δ τ) := inferInstance
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  intro ψ hψ hcψ hsψ
  have hψLp : MemLp (fun t : Time δ τ => ψ t.val) p.q
      (timeMeasure δ τ) := by
    obtain ⟨C, hC0, hC⟩ :=
      exists_global_norm_bound_of_hasCompactSupport hψ.continuous hcψ
    apply MemLp.of_bound
      (f := fun t : Time δ τ => ψ t.val)
      ((hψ.continuous.comp continuous_subtype_val).aestronglyMeasurable) C
    filter_upwards with t
    exact hC t.val
  have hweighted : MemLp (fun t : Time δ τ => ψ t.val • R0 t) 1
      (timeMeasure δ τ) := hR0mem.smul hψLp
  have hweightedInt : Integrable (fun t : Time δ τ => ψ t.val • R0 t)
      (timeMeasure δ τ) := hweighted.integrable (by norm_num)
  let J : DirichletDual hn p ho hb :=
    ∫ t : Time δ τ, ψ t.val • R0 t ∂timeMeasure δ τ
  have hJzero : J = 0 := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.dual_eq_zero_of_supportedSmooth (L := J)
    intro f hf hcf hsf
    let w : DirichletSpace hn p ho hb :=
      DirichletSpace.ofSupportedSmooth f hf hcf hsf
    have hSmoothZero := integratedResidual_zero_of_supportedSmooth
      p hp2 hn ho hb δ τ _hδτ U u d hu hd huU hderiv v G hv hG hvu hGu heq
      R0 hR0mem hR0pair f hf hcf hsf ψ hψ hcψ hsψ
    have hJf : J w = ∫ t, ψ t.val * R0 t w ∂timeMeasure δ τ := by
      let eval : DirichletDual hn p ho hb →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ w
      change eval (∫ t : Time δ τ, ψ t.val • R0 t ∂timeMeasure δ τ) = _
      rw [← eval.integral_comp_comm hweightedInt]
      apply integral_congr_ae
      filter_upwards with t
      simp [eval, smul_eq_mul]
    change J w = 0
    rw [hJf]
    exact hSmoothZero
  simpa only [J] using hJzero

private def zeroExtendDual {n : ℕ} {hn : 2 ≤ n} {p : Exponent}
    {D : Set (Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {δ τ : ℝ}
    (R0 : Time δ τ → DirichletDual hn p ho hb)
    (x : ℝ) : DirichletDual hn p ho hb :=
  if hx : x ∈ Set.Ioo δ τ then R0 ⟨x, hx⟩ else 0

private theorem zeroExtendDual_coe {n : ℕ} {hn : 2 ≤ n} {p : Exponent}
    {D : Set (Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {δ τ : ℝ} (R0 : Time δ τ → DirichletDual hn p ho hb)
    (t : Time δ τ) : zeroExtendDual R0 t.val = R0 t := by
  simp only [zeroExtendDual, dif_pos t.property]

private theorem integrableOn_zeroExtendDual {n : ℕ} {hn : 2 ≤ n} {p : Exponent}
    {D : Set (Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {δ τ : ℝ} (R0 : Time δ τ → DirichletDual hn p ho hb)
    (hR0 : Integrable R0 (timeMeasure δ τ)) :
    IntegrableOn (zeroExtendDual R0) (Set.Ioo δ τ) volume := by
  change Integrable (zeroExtendDual R0) (volume.restrict (Set.Ioo δ τ))
  rw [← map_comap_subtype_coe measurableSet_Ioo]
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
  simpa only [Function.comp_def, zeroExtendDual_coe, timeMeasure] using hR0

private theorem integral_zeroExtendDual_smul {n : ℕ} {hn : 2 ≤ n} {p : Exponent}
    {D : Set (Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {δ τ : ℝ} (R0 : Time δ τ → DirichletDual hn p ho hb)
    (ψ : ℝ → ℝ) :
    (∫ x, ψ x • zeroExtendDual R0 x) =
      ∫ t : Time δ τ, ψ t.val • R0 t ∂timeMeasure δ τ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioo δ τ) (fun x hx => by simp [zeroExtendDual, hx])]
  rw [← integral_subtype_comap measurableSet_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun t =>
    congrArg (fun z => ψ t.val • z) (zeroExtendDual_coe R0 t)

/-- (manuscript, `nproof:homogeneous-replacement`), (manuscript,
`bridge:weighted-power-test`): The Banach-valued distributional identity gives one
full-measure time set on which the residual vanishes as a Dirichlet dual and hence
on every Dirichlet test.
-/
theorem ae_homogeneous_equation_of_integral_residual
    (p : Exponent)
    {n : ℕ} (hn : 2 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (_hδτ : δ < τ)
    (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → DirichletDual hn p ho hb)
    (R0 : Time δ τ → DirichletDual hn p ho hb)
    (hR0mem : MemLp R0 p.dual.q (timeMeasure δ τ))
    (hIntegrated : ∀ (ψ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo δ τ →
      (∫ t, ψ t.val • R0 t ∂timeMeasure δ τ) = 0)
    (hR0pair : ∀ᵐ t ∂timeMeasure δ τ, ∀ φ : DirichletSpace hn p ho hb,
      Integrable (fun x => inner ℝ
        (Equation.pFlux p ((u t).val.snd x))
        (φ.gradientLp x)) (spatialMeasure D) ∧
      R0 t φ = d t φ + ∫ x, inner ℝ
        (Equation.pFlux p ((u t).val.snd x))
        (φ.gradientLp x) ∂spatialMeasure D) :
    ∀ᵐ t ∂timeMeasure δ τ, R0 t = 0 ∧ ∀ φ : DirichletSpace hn p ho hb,
      d t φ + ∫ x, inner ℝ
        (Equation.pFlux p ((u t).val.snd x))
        (φ.gradientLp x) ∂spatialMeasure D = 0 := by
  let _ : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hR0int : Integrable R0 (timeMeasure δ τ) :=
    hR0mem.integrable p.dual.q_one_lt.le
  have hzero : ∀ᵐ x ∂volume,
      x ∈ Set.Ioo δ τ → zeroExtendDual R0 x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (integrableOn_zeroExtendDual R0 hR0int).locallyIntegrableOn
    intro ψ hψ hcψ hsψ
    rw [integral_zeroExtendDual_smul]
    exact hIntegrated ψ hψ hcψ hsψ
  have hzeroI : ∀ᵐ x ∂volume.restrict (Set.Ioo δ τ),
      zeroExtendDual R0 x = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hzero
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hzeroI
  have hzeroTime : ∀ᵐ t ∂timeMeasure δ τ, R0 t = 0 := by
    have hmap :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hzeroI
    filter_upwards [hmap] with t ht
    rw [zeroExtendDual_coe] at ht
    exact ht
  filter_upwards [hzeroTime, hR0pair] with t hRt hpair
  refine ⟨hRt, ?_⟩
  intro φ
  calc
    d t φ + ∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
        (φ.gradientLp x) ∂spatialMeasure D = R0 t φ := (hpair φ).2.symm
    _ = 0 := by rw [hRt]; rfl

end PParabolic.Equation.Internal.Evolution
