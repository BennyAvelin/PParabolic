/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDualMaps
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceFluxDual
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.Analysis.LpDuality.InnerPairing
import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Equation.Operator.Euler.Equation
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Group.Continuity
import PParabolic.Equation.Weak.Trace.ProductTest

/-! The homogeneous weak equation on the zero-trace Sobolev dual.-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

namespace PParabolic.Equation.Internal.Evolution

private noncomputable instance dualContinuousENorm (p : Exponent) {n : ℕ}
    {D : Set (Space n)} (ho : IsOpen D) :
    ContinuousENorm (StrongDual ℝ (SobolevZero p ho)) := by
  let group : NormedAddCommGroup (StrongDual ℝ (SobolevZero p ho)) := inferInstance
  exact (@SeminormedAddGroup.toESeminormedAddMonoid (StrongDual ℝ (SobolevZero p ho))
    group.toSeminormedAddCommGroup.toSeminormedAddGroup).toContinuousENorm

private noncomputable instance dualESeminormedAddCommMonoid (p : Exponent)
    {n : ℕ} {D : Set (Space n)} (ho : IsOpen D) :
    ESeminormedAddCommMonoid (StrongDual ℝ (SobolevZero p ho)) :=
  (@NormedAddCommGroup.toENormedAddCommMonoid
    (StrongDual ℝ (SobolevZero p ho)) inferInstance).toESeminormedAddCommMonoid

private theorem abs_flux_pairing_le {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (f : Lp (HilbertVec n) p.dual.q (spatialMeasure D))
    (g : Lp (HilbertVec n) p.q (spatialMeasure D)) :
    ‖∫ x, inner ℝ (f x) (g x) ∂spatialMeasure D‖ ≤ ‖f‖ * ‖g‖ := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let B := innerSL ℝ (E := HilbertVec n)
  change ‖∫ x, B (f x) (g x) ∂spatialMeasure D‖ ≤ _
  rw [← B.lpPairing_eq_integral f g]
  calc
    ‖B.lpPairing (spatialMeasure D) p.dual.q p.q f g‖ ≤ ‖B.holder 1 f g‖ := by
      change ‖L1.integralCLM' ℝ (B.holder 1 f g)‖ ≤ _
      rw [← L1.integral_eq']
      exact L1.norm_integral_le _
    _ ≤ ‖B‖ * ‖f‖ * ‖g‖ := B.norm_holder_apply_apply_le f g
    _ ≤ 1 * ‖f‖ * ‖g‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg f))
        (norm_nonneg g)
    _ = ‖f‖ * ‖g‖ := by rw [one_mul]

private theorem norm_fluxDensityToDual_le {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (ho : IsOpen D) (f : Lp (HilbertVec n) p.dual.q (spatialMeasure D)) :
    ‖PParabolic.SobolevZero.fluxDensityToDual p ho f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro φ
  rw [PParabolic.SobolevZero.fluxDensityToDual_apply]
  exact (abs_flux_pairing_le p f φ.val.snd).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ φ.val) (norm_nonneg f))

private theorem memLp_fluxDensityToDual {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (ho : IsOpen D) {b T : ℝ}
    (F : Time b T → Lp (HilbertVec n) p.dual.q (spatialMeasure D))
    (hF : MemLp F p.dual.q (timeMeasure b T)) :
    MemLp (fun t => PParabolic.SobolevZero.fluxDensityToDual p ho (F t)) p.dual.q
      (timeMeasure b T) := by
  have hm : AEStronglyMeasurable
      (fun t => PParabolic.SobolevZero.fluxDensityToDual p ho (F t)) (timeMeasure b T) :=
    (PParabolic.SobolevZero.fluxDensityToDual p ho).continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable
  refine hF.of_enorm_le_mul (c := 1) hm ?_
  filter_upwards with t
  simp only [ENNReal.coe_one, one_mul]
  change (↑‖(PParabolic.SobolevZero.fluxDensityToDual p ho) (F t)‖₊ : ℝ≥0∞) ≤
    ↑‖F t‖₊
  exact ENNReal.coe_le_coe.2 (by exact_mod_cast norm_fluxDensityToDual_le p ho (F t))

private theorem memLp_raw_gradient_of_profile {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ}
    (u : Time b T → Sobolev p ho) (hu : MemLp u p.q (timeMeasure b T))
    (v : Space n × Time b T → ℝ) (G : Space n × Time b T → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D b T))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D b T))
    (hvu : ∀ᵐ t ∂timeMeasure b T, (fun x => v (x,t)) =ᵐ[spatialMeasure D]
      ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure b T, (fun x => G (x,t)) =ᵐ[spatialMeasure D]
      ((u t).val.snd : Space n → HilbertVec n)) :
    MemLp v p.q (spaceTimeMeasure D b T) ∧
      MemLp G p.q (spaceTimeMeasure D b T) := by
  obtain ⟨v', G', hsec⟩ :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.exists_full_joint_value_gradient hb u hu
  have hval : v =ᵐ[spaceTimeMeasure D b T] v' := by
    apply FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hv (Lp.aestronglyMeasurable v')
    filter_upwards [hvu, hsec] with t ht hs
    exact ht.trans hs.1.symm
  have hgrad : G =ᵐ[spaceTimeMeasure D b T] G' := by
    apply FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hG (Lp.aestronglyMeasurable G')
    filter_upwards [hGu, hsec] with t ht hs
    exact ht.trans hs.2.symm
  exact ⟨(Lp.memLp v').ae_eq hval.symm, (Lp.memLp G').ae_eq hgrad.symm⟩

private theorem exists_conjugateLp_flux_profile {n : ℕ} (p : Exponent) {D : Set (Space n)} {b T : ℝ}
    (G : Space n × Time b T → HilbertVec n)
    (hG : MemLp G p.q (spaceTimeMeasure D b T)) :
    ∃ F : Time b T → Lp (HilbertVec n) p.dual.q (spatialMeasure D),
      MemLp F p.dual.q (timeMeasure b T) ∧
      ∀ᵐ t ∂timeMeasure b T,
        (F t : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
          fun x => Equation.pFlux p (G (x,t)) := by
  have hflux := Equation.Internal.memLp_pFlux p hG
  let f := hflux.toLp (fun z => Equation.pFlux p (G z))
  obtain ⟨e, he, _⟩ := FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry
    D b T (E := HilbertVec n) p.dual.q p.dual.q_lt_top.ne
  refine ⟨fun t => e f t, Lp.memLp (e f), ?_⟩
  filter_upwards [he f,
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hflux.coeFn_toLp]
    with t ht hs
  exact ht.trans hs

private theorem memLp_top_comp_of_continuous {b T : ℝ} {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    MemLp (fun t : Time b T => ρ t.val) ∞ (timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ.continuousOn
  apply MemLp.of_bound (hρ.comp continuous_subtype_val).aestronglyMeasurable C
  exact Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩

private theorem integral_equation_for_separated_test {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hb : Bornology.IsBounded D) {b T : ℝ}
    (v : Space n × Time b T → ℝ) (G : Space n × Time b T → HilbertVec n)
    (hv : MemLp v p.q (spaceTimeMeasure D b T))
    (hG : MemLp G p.q (spaceTimeMeasure D b T))
    (heq : ∀ Φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ →
      HasCompactSupport Φ → tsupport Φ ⊆ D ×ˢ Ioo b T →
      (∫ z, -v z * deriv (fun s => Φ (z.1,s)) z.2.val +
        inner ℝ (Equation.pFlux p (G z))
          (smoothSpatialGradient (fun x => Φ (x,z.2.val)) z.1)
        ∂spaceTimeMeasure D b T) = 0)
    (ψ : Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hcρ : HasCompactSupport ρ) (hsρ : tsupport ρ ⊆ Ioo b T) :
    (∫ t, (∫ x, v (x,t) * ψ x ∂spatialMeasure D) * deriv ρ t.val
      ∂timeMeasure b T) =
    ∫ t, (∫ x, inner ℝ (Equation.pFlux p (G (x,t)))
      (smoothSpatialGradient ψ x) ∂spatialMeasure D) * ρ t.val
      ∂timeMeasure b T := by
  let : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (timeMeasure b T)))
  let f : Space n × Time b T → ℝ := fun z => v z * (ψ z.1 * deriv ρ z.2.val)
  let g : Space n × Time b T → ℝ := fun z =>
    inner ℝ (Equation.pFlux p (G z)) (ρ z.2.val • smoothSpatialGradient ψ z.1)
  have hψtop : MemLp ψ ∞ (spatialMeasure D) :=
    (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D
  have hρtop := memLp_top_comp_of_continuous (b := b) (T := T) hρ.continuous
  have hdρtop := memLp_top_comp_of_continuous (b := b) (T := T)
    (hρ.continuous_deriv (by simp))
  have hf : Integrable f (spaceTimeMeasure D b T) := by
    have ht := (hv.integrable p.q_one_lt.le).smul_of_top_right
      ((hψtop.comp_fst (timeMeasure b T)).mul (hdρtop.comp_snd (spatialMeasure D)))
    apply ht.congr
    filter_upwards with z
    change (ψ z.1 * deriv ρ z.2.val) * v z = v z * (ψ z.1 * deriv ρ z.2.val)
    ring
  have hg : Integrable g (spaceTimeMeasure D b T) :=
    Analysis.Internal.integrable_dual_inner p (Equation.Internal.memLp_pFlux p hG)
      ((hρtop.comp_snd (spatialMeasure D)).smul
        ((FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).comp_fst (timeMeasure b T)))
  let Φ := Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ ρ
  have hΦs : tsupport Φ ⊆ D ×ˢ Ioo b T := by
    intro z hz
    have hz' := Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hz
    exact ⟨hsψ hz'.1, hsρ hz'.2⟩
  have hgrad (t : ℝ) (x : Space n) :
      smoothSpatialGradient (fun y => ψ y * ρ t) x =
        ρ t • smoothSpatialGradient ψ x := by
    apply PiLp.ext
    intro i
    simp only [smoothSpatialGradient, HilbertVec.ofVec, PiLp.smul_apply, smul_eq_mul]
    rw [fderiv_mul_const (hψ.differentiable (by simp)).differentiableAt]
    rfl
  have hzero : (∫ z, -f z + g z ∂spaceTimeMeasure D b T) = 0 := by
    convert heq Φ
      (Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hψ hρ)
      (Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcψ hcρ)
      hΦs using 1
    apply integral_congr_ae
    filter_upwards with z
    dsimp [Φ, Equation.Internal.LocalEnergy.Weak.Trace.productTest]
    rw [deriv_const_mul_field, hgrad]
    dsimp [f, g]
    ring
  have hfg : (∫ z, f z ∂spaceTimeMeasure D b T) =
      ∫ z, g z ∂spaceTimeMeasure D b T := by
    have hadd : (∫ z, -f z + g z ∂spaceTimeMeasure D b T) =
        -(∫ z, f z ∂spaceTimeMeasure D b T) +
          ∫ z, g z ∂spaceTimeMeasure D b T := by
      simpa only [Pi.neg_apply, integral_neg] using integral_add hf.neg hg
    rw [hadd] at hzero
    linarith only [hzero]
  change (∫ z, f z ∂(spatialMeasure D).prod (timeMeasure b T)) =
    ∫ z, g z ∂(spatialMeasure D).prod (timeMeasure b T) at hfg
  rw [integral_prod_symm f hf, integral_prod_symm g hg] at hfg
  convert hfg using 1
  · apply integral_congr_ae
    filter_upwards with t
    rw [← integral_mul_const]
    congr 1
    funext x
    dsimp [f]
    ring
  · apply integral_congr_ae
    filter_upwards with t
    rw [← integral_mul_const]
    congr 1
    funext x
    dsimp [g]
    rw [inner_smul_right]
    ring

private theorem dual_eq_zero_of_smooth_tests {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (ho : IsOpen D) (K : StrongDual ℝ (SobolevZero p ho))
    (hK : ∀ φ : SobolevZero p ho,
      φ.val ∈ FunctionSpaces.Internal.supportedSmoothPairs p D → K φ = 0) : K = 0 := by
  let S : Set (SobolevZero p ho) :=
    {φ | φ.val ∈ FunctionSpaces.Internal.supportedSmoothPairs p D}
  have himage : Subtype.val '' S = FunctionSpaces.Internal.supportedSmoothPairs p D := by
    apply Set.Subset.antisymm
    · rintro _ ⟨φ, hφ, rfl⟩
      exact hφ
    · intro z hz
      exact ⟨⟨z, FunctionSpaces.Internal.supportedSmoothPairs_subset_zeroTraceGraph p ho hz⟩,
        hz, rfl⟩
  have hclosure : closure S = Set.univ := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, himage,
      ← PParabolic.FunctionSpaces.Internal.zeroTraceGraph_eq_closure_supportedSmoothPairs p ho]
    ext φ
    exact iff_of_true φ.property (mem_univ φ)
  have hz : closure S ⊆ {φ | K φ = 0} :=
    closure_minimal hK (isClosed_eq K.continuous continuous_const)
  ext φ
  exact hz (by rw [hclosure]; exact mem_univ φ)

private theorem ae_eq_zero_of_integral_smooth_smul_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {b T : ℝ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (f : Time b T → X) (hf : MemLp f q (timeMeasure b T))
    (hzero : ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
      tsupport ρ ⊆ Ioo b T → ∫ t, ρ t.val • f t ∂timeMeasure b T = 0) :
    ∀ᵐ t ∂timeMeasure b T, f t = 0 := by
  classical
  let fExt : ℝ → X := fun x => if hx : x ∈ Ioo b T then f ⟨x,hx⟩ else 0
  have hcoe (t : Time b T) : fExt t.val = f t := by
    simp only [fExt, dif_pos t.property]
  have hi : IntegrableOn fExt (Ioo b T) := by
    rw [IntegrableOn, ← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, hcoe, timeMeasure] using hf.integrable hq
  have hlocal : LocallyIntegrableOn fExt (Ioo b T) := hi.locallyIntegrableOn
  have htest : ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
      tsupport ρ ⊆ Ioo b T → ∫ x, ρ x • fExt x = 0 := by
    intro ρ hρ hcρ hsρ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioo b T) (fun x hx => by simp only [fExt, dif_neg hx, smul_zero])]
    rw [← integral_subtype_comap measurableSet_Ioo]
    have he : (fun t : Time b T => ρ t.val • fExt t.val) =
        fun t => ρ t.val • f t := by funext t; rw [hcoe]
    rw [he]
    exact hzero ρ hρ hcρ hsρ
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal htest
  have hzI : ∀ᵐ x ∂volume.restrict (Ioo b T), fExt x = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hz
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hzI
  have hzt := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hzI
  filter_upwards [hzt] with t ht
  exact (hcoe t).symm.trans ht

private theorem eval_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b T : ℝ} {f : Time b T → StrongDual ℝ V}
    (hf : Integrable f (timeMeasure b T)) (φ : V) :
    Integrable (fun t => f t φ) (timeMeasure b T) := by
  exact (hf.norm.mul_const ‖φ‖).mono'
    (hf.1.apply_continuousLinearMap φ)
    (Eventually.of_forall fun t => (f t).le_opNorm φ)

private theorem integral_residual_eq_zero_of_smooth_tests {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ}
    (U : HPath D b T) (u : Time b T → Sobolev p ho)
    (d : Time b T → StrongDual ℝ (SobolevZero p ho))
    (hd : MemLp d p.dual.q (timeMeasure b T))
    (huU : ∀ᵐ t ∂timeMeasure b T,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ρ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ → tsupport ρ ⊆ Ioo b T →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ρ t.val
        ∂timeMeasure b T) = -(∫ t, d t φ * ρ t.val ∂timeMeasure b T))
    (v : Space n × Time b T → ℝ) (G : Space n × Time b T → HilbertVec n)
    (hv : MemLp v p.q (spaceTimeMeasure D b T))
    (hG : MemLp G p.q (spaceTimeMeasure D b T))
    (hvu : ∀ᵐ t ∂timeMeasure b T, (fun x => v (x,t)) =ᵐ[spatialMeasure D]
      ((u t).val.fst : Space n → ℝ))
    (heq : ∀ Φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ →
      HasCompactSupport Φ → tsupport Φ ⊆ D ×ˢ Ioo b T →
      (∫ z, -v z * deriv (fun s => Φ (z.1,s)) z.2.val +
        inner ℝ (Equation.pFlux p (G z))
          (smoothSpatialGradient (fun x => Φ (x,z.2.val)) z.1)
        ∂spaceTimeMeasure D b T) = 0)
    (F : Time b T → Lp (HilbertVec n) p.dual.q (spatialMeasure D))
    (hF : MemLp F p.dual.q (timeMeasure b T))
    (hFsec : ∀ᵐ t ∂timeMeasure b T,
      (F t : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        fun x => Equation.pFlux p (G (x,t)))
    (R : Time b T → StrongDual ℝ (SobolevZero p ho))
    (hR : MemLp R p.dual.q (timeMeasure b T))
    (hRdef : ∀ᵐ t ∂timeMeasure b T,
      R t = d t + PParabolic.SobolevZero.fluxDensityToDual p ho (F t))
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hcρ : HasCompactSupport ρ) (hsρ : tsupport ρ ⊆ Ioo b T) :
    (∫ t, ρ t.val • R t ∂timeMeasure b T) = 0 := by
  have hRint := hR.integrable p.dual.q_one_lt.le
  have hsmul := PParabolic.FunctionSpaces.Internal.Evolution.integrable_time_smul
    (E := StrongDual ℝ (SobolevZero p ho)) hRint hρ.continuous
  apply dual_eq_zero_of_smooth_tests p ho
  intro φ hφ
  obtain ⟨ψ, hψ, hcψ, hsψ, hpair⟩ := hφ
  have hval : (φ.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D] ψ := by
    rw [hpair]
    exact ((hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D).coeFn_toLp
  have hgrad : (φ.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      smoothSpatialGradient ψ := by
    rw [hpair]
    exact (FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).coeFn_toLp
  have hvpair : ∀ᵐ t ∂timeMeasure b T,
      (∫ x, v (x,t) * ψ x ∂spatialMeasure D) =
        ∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D := by
    filter_upwards [hvu, huU] with t ht hu
    apply integral_congr_ae
    filter_upwards [ht, hu, hval] with x hx hux hφx
    rw [hx, hux, hφx]
  have hfluxpair : ∀ᵐ t ∂timeMeasure b T,
      PParabolic.SobolevZero.fluxDensityToDual p ho (F t) φ =
        ∫ x, inner ℝ (Equation.pFlux p (G (x,t)))
          (smoothSpatialGradient ψ x) ∂spatialMeasure D := by
    filter_upwards [hFsec] with t ht
    rw [PParabolic.SobolevZero.fluxDensityToDual_apply]
    apply integral_congr_ae
    filter_upwards [ht, hgrad] with x hx hφx
    rw [hx, hφx]
  have hsep := integral_equation_for_separated_test p hb v G hv hG heq ψ hψ hcψ hsψ ρ hρ hcρ hsρ
  have hder := hderiv φ ρ hρ hcρ hsρ
  have hleft : (∫ t, (∫ x, v (x,t) * ψ x ∂spatialMeasure D) * deriv ρ t.val
      ∂timeMeasure b T) =
      ∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ρ t.val
        ∂timeMeasure b T :=
    integral_congr_ae (hvpair.mono fun t ht => congrArg (fun z => z * deriv ρ t.val) ht)
  have hright : (∫ t, (∫ x, inner ℝ (Equation.pFlux p (G (x,t)))
      (smoothSpatialGradient ψ x) ∂spatialMeasure D) * ρ t.val ∂timeMeasure b T) =
      ∫ t, PParabolic.SobolevZero.fluxDensityToDual p ho (F t) φ * ρ t.val
        ∂timeMeasure b T :=
    integral_congr_ae (hfluxpair.mono fun t ht => congrArg (fun z => z * ρ t.val) ht.symm)
  rw [hleft, hright, hder] at hsep
  have hdint := eval_integrable (hd.integrable p.dual.q_one_lt.le) φ
  have hfluxint := eval_integrable
    ((memLp_fluxDensityToDual p ho F hF).integrable p.dual.q_one_lt.le) φ
  have hdtest : Integrable (fun t => d t φ * ρ t.val) (timeMeasure b T) := by
    simpa only [smul_eq_mul, mul_comm] using PParabolic.FunctionSpaces.Internal.Evolution.integrable_time_smul hdint hρ.continuous
  have hfluxtest : Integrable
      (fun t => PParabolic.SobolevZero.fluxDensityToDual p ho (F t) φ * ρ t.val)
      (timeMeasure b T) := by
    simpa only [smul_eq_mul, mul_comm] using PParabolic.FunctionSpaces.Internal.Evolution.integrable_time_smul hfluxint hρ.continuous
  rw [ContinuousLinearMap.integral_apply hsmul φ]
  have hrewrite : (∫ t, (ρ t.val • R t) φ ∂timeMeasure b T) =
      ∫ t, d t φ * ρ t.val + PParabolic.SobolevZero.fluxDensityToDual p ho (F t) φ * ρ t.val
        ∂timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hRdef] with t ht
    rw [ht]
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  rw [hrewrite, integral_add hdtest hfluxtest]
  linarith only [hsep]

/-- The original smooth equation and scalar derivative identity give a strongly
measurable conjugate-`Lp` canonical residual, zero Banach test integrals, and the
equation for every Sobolev-zero test on one common full-measure set of times, in
every positive dimension. -/
theorem ae_homogeneous_sobolevZero_dual_equation (p : Exponent) (_hp2 : 2 < p.val) {n : ℕ} (_hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (_hbt : b < T)
    (U : HPath D b T) (u : Time b T → Sobolev p ho)
    (d : Time b T → StrongDual ℝ (SobolevZero p ho))
    (hu : MemLp u p.q (timeMeasure b T))
    (hd : MemLp d p.dual.q (timeMeasure b T))
    (huU : ∀ᵐ t ∂timeMeasure b T,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ρ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ → tsupport ρ ⊆ Ioo b T →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ρ t.val
        ∂timeMeasure b T) = -(∫ t, d t φ * ρ t.val ∂timeMeasure b T))
    (v : Space n × Time b T → ℝ) (G : Space n × Time b T → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D b T))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D b T))
    (hvu : ∀ᵐ t ∂timeMeasure b T, (fun x => v (x,t)) =ᵐ[spatialMeasure D]
      ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure b T, (fun x => G (x,t)) =ᵐ[spatialMeasure D]
      ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ Φ : Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ →
      HasCompactSupport Φ → tsupport Φ ⊆ D ×ˢ Ioo b T →
      (∫ z, -v z * deriv (fun s => Φ (z.1,s)) z.2.val +
        inner ℝ (Equation.pFlux p (G z))
          (smoothSpatialGradient (fun x => Φ (x,z.2.val)) z.1)
        ∂spaceTimeMeasure D b T) = 0) :
    ∃ (F : Time b T → Lp (HilbertVec n) p.dual.q (spatialMeasure D))
      (R : Time b T → StrongDual ℝ (SobolevZero p ho)),
      MemLp F p.dual.q (timeMeasure b T) ∧
      (∀ᵐ t ∂timeMeasure b T,
        (F t : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
          fun x => Equation.pFlux p (G (x,t))) ∧
      StronglyMeasurable R ∧ MemLp R p.dual.q (timeMeasure b T) ∧
      (∀ᵐ t ∂timeMeasure b T,
        R t = d t + PParabolic.SobolevZero.fluxDensityToDual p ho (F t)) ∧
      (∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
        tsupport ρ ⊆ Ioo b T → ∫ t, ρ t.val • R t ∂timeMeasure b T = 0) ∧
      (∀ᵐ t ∂timeMeasure b T, R t = 0 ∧ ∀ φ : SobolevZero p ho,
        Integrable (fun x => inner ℝ (Equation.pFlux p ((u t).val.snd x))
          (φ.val.snd x)) (spatialMeasure D) ∧
        d t φ + (∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
          (φ.val.snd x) ∂spatialMeasure D) = 0) := by
  obtain ⟨hvLp, hGLp⟩ := memLp_raw_gradient_of_profile p ho hb u hu v G hv hG hvu hGu
  obtain ⟨F, hFLp, hFsec⟩ := exists_conjugateLp_flux_profile p G hGLp
  let raw : Time b T → StrongDual ℝ (SobolevZero p ho) :=
    fun t => d t + PParabolic.SobolevZero.fluxDensityToDual p ho (F t)
  have hraw : MemLp raw p.dual.q (timeMeasure b T) :=
    hd.add (ε := StrongDual ℝ (SobolevZero p ho))
      (memLp_fluxDensityToDual p ho F hFLp)
  let R := hraw.aestronglyMeasurable.mk raw
  have hRmeas : StronglyMeasurable R := hraw.aestronglyMeasurable.stronglyMeasurable_mk
  have hRLp : MemLp R p.dual.q (timeMeasure b T) := hraw.ae_eq hraw.aestronglyMeasurable.ae_eq_mk
  have hRdef : ∀ᵐ t ∂timeMeasure b T,
      R t = d t + PParabolic.SobolevZero.fluxDensityToDual p ho (F t) :=
    hraw.aestronglyMeasurable.ae_eq_mk.symm
  have hzero : ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
      tsupport ρ ⊆ Ioo b T → ∫ t, ρ t.val • R t ∂timeMeasure b T = 0 :=
    integral_residual_eq_zero_of_smooth_tests p ho hb U u d hd huU hderiv v G hvLp hGLp hvu heq
      F hFLp hFsec R hRLp hRdef
  have hae : ∀ᵐ t ∂timeMeasure b T, R t = 0 :=
    ae_eq_zero_of_integral_smooth_smul_eq_zero (X := StrongDual ℝ (SobolevZero p ho))
      p.dual.q_one_lt.le R hRLp hzero
  refine ⟨F, R, hFLp, hFsec, hRmeas, hRLp, hRdef, hzero, ?_⟩
  filter_upwards [hae, hRdef, hFsec, hGu] with t hRt hRd hFt hGt
  refine ⟨hRt, ?_⟩
  intro φ
  have hFactual : (F t : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      fun x => Equation.pFlux p ((u t).val.snd x) :=
    hFt.trans (hGt.fun_comp (Equation.pFlux p))
  have hpair : PParabolic.SobolevZero.fluxDensityToDual p ho (F t) φ =
      ∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
        (φ.val.snd x) ∂spatialMeasure D := by
    rw [PParabolic.SobolevZero.fluxDensityToDual_apply]
    exact integral_congr_ae (hFactual.mono fun x hx =>
      congrArg (fun z => inner ℝ z (φ.val.snd x)) hx)
  have hint : Integrable (fun x => inner ℝ (Equation.pFlux p ((u t).val.snd x))
      (φ.val.snd x)) (spatialMeasure D) :=
    Analysis.Internal.integrable_dual_inner p
      ((Lp.memLp (F t)).ae_eq hFactual) (Lp.memLp φ.val.snd)
  refine ⟨hint, ?_⟩
  have heval := congrArg (fun z : StrongDual ℝ (SobolevZero p ho) => z φ) hRd
  rw [hRt] at heval
  change 0 = d t φ + PParabolic.SobolevZero.fluxDensityToDual p ho (F t) φ at heval
  rw [hpair] at heval
  exact heval.symm

end PParabolic.Equation.Internal.Evolution
end
