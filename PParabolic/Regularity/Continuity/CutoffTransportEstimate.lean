/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.LowerTruncationEnergy
public import PParabolic.Regularity.Continuity.PiecewiseRawEnergyCarrier
public import PParabolic.Regularity.Continuity.TranslatedLowerTruncationEnergy
public import PParabolic.Equation.Weak.WeakTruncation
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Equation.Scaling.EssSup
public import PParabolic.Equation.Scaling.Tests
public import PParabolic.Equation.Scaling.Integrals
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal ContDiff

namespace Wiener.Resolutivity.Regularity

private theorem dr89_test_terms_integrable {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (c : ℝ) :
    Integrable (fun z => v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
        (volume.restrict U) ∧
      Integrable (fun z => c * v z * φ.val z) (volume.restrict U) := by
  let K := tsupport (φ : PParabolic.Space n × ℝ → ℝ)
  have hK : IsCompact K := φ.property.2.1
  have hKU : K ⊆ U := φ.property.2.2
  obtain ⟨hv, _hflux⟩ := hraw.integrableOn_compact hU hK hKU
  have hφcont : Continuous (φ : PParabolic.Space n × ℝ → ℝ) := φ.property.1.continuous
  have hφaem : AEStronglyMeasurable (φ : PParabolic.Space n × ℝ → ℝ)
      (volume.restrict K) := hφcont.aestronglyMeasurable
  obtain ⟨Bφ, hBφ⟩ := hK.exists_bound_of_continuousOn hφcont.continuousOn
  have hdtcont : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
      (φ : PParabolic.Space n × ℝ → ℝ)) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdtAem : AEStronglyMeasurable
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ))
      (volume.restrict K) := hdtcont.aestronglyMeasurable
  obtain ⟨Bdt, hBdt⟩ := hK.exists_bound_of_continuousOn hdtcont.continuousOn
  have hdtBound : ∀ᵐ z ∂(volume.restrict K),
      ‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z‖ ≤ Bdt := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hBdt z hz
  have hφBound : ∀ᵐ z ∂(volume.restrict K), ‖φ.val z‖ ≤ Bφ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hBφ z hz
  have hdtOn : IntegrableOn
      (fun z => v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) K volume :=
    hv.mul_bdd hdtAem hdtBound
  have hφOn : IntegrableOn (fun z => v z * φ.val z) K volume :=
    hv.mul_bdd hφaem hφBound
  have hdtZero (z : PParabolic.Space n × ℝ) (hz : z ∉ K) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z = 0 := by
    rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,
      fderiv_of_notMem_tsupport ℝ hz, zero_apply]
  have hφZero (z : PParabolic.Space n × ℝ) (hz : z ∉ K) : φ.val z = 0 := by
    have hs : z ∉ Function.support (φ.val : PParabolic.Space n × ℝ → ℝ) :=
      fun hs => hz (subset_closure hs)
    simpa only [Function.mem_support, not_not] using hs
  have hdtSupp : Function.support
      (fun z => v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) ⊆ K := by
    intro z hz
    by_contra hnot
    have hz0 := hdtZero z hnot
    exact hz (by simp [hz0])
  have hφSupp : Function.support (fun z => v z * φ.val z) ⊆ K := by
    intro z hz
    by_contra hnot
    have hz0 := hφZero z hnot
    exact hz (by simp [hz0])
  have hdtGlobal : Integrable
      (fun z => v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume :=
    (integrableOn_iff_integrable_of_support_subset hdtSupp).mp hdtOn
  have hφGlobal : Integrable (fun z => v z * φ.val z) volume :=
    (integrableOn_iff_integrable_of_support_subset hφSupp).mp hφOn
  refine ⟨hdtGlobal.mono_measure Measure.restrict_le_self, ?_⟩
  have hc := hφGlobal.const_mul c
  have hcmul : Integrable (fun z => c * v z * φ.val z) volume := by
    simpa only [mul_assoc] using hc
  exact hcmul.mono_measure Measure.restrict_le_self

private theorem dr89_step1_claim1 {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n)
    (R : ℝ) (y : PParabolic.Space n) (a b δ c : ℝ) (hR : 0 < R) (_hab : a < b)
    (_hδ : 0 < δ) (hc : 0 ≤ c)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) v G)
    (hnonneg : ∀ᵐ z ∂(volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)), 0 ≤ v z)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
          c * v z * φ.val z)
        ∂(volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b))) :
    let U : Set (PParabolic.Space n × ℝ) :=
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      Integrable (fun z => c * v z * φ.val z) (volume.restrict U) ∧
      0 ≤ ∫ z, c * v z * φ.val z ∂(volume.restrict U) ∧
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
        ∂(volume.restrict U) ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G := by
  dsimp only
  intro φ hφ
  have hU : IsOpen ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) := by
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    have hD : IsOpen D := (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) hR).1
    have heq : {x : PParabolic.Space n | ∀ i, |x i-y i| < R} =
        (fun x : PParabolic.Space n => x-y) ⁻¹' D := by
      ext x
      simp [D]
    rw [heq]
    exact (hD.preimage (continuous_id.sub continuous_const)).prod isOpen_Ioo
  have hterms := dr89_test_terms_integrable hU hraw φ c
  rcases hterms with ⟨hdt, hreaction⟩
  have hcanonical : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ)
      (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)) :=
    hraw.integrable_weakIntegrand hU φ
  have hflux : Integrable
      (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
      (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)) := by
    have heq : (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
        fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z +
          v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      funext z
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    rw [heq]
    exact hcanonical.add hdt
  have hhom : Integrable
      (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
      (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)) := by
    have heq : (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
        fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z +
          (δ - 1) * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) := by
      funext z
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      ring
    rw [heq]
    exact hcanonical.add (hflux.const_mul (δ - 1))
  have hreactNonneg : ∀ᵐ z ∂(volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)),
      0 ≤ c * v z * φ.val z := by
    filter_upwards [hnonneg] with z hz
    exact mul_nonneg (mul_nonneg hc hz) (hφ z)
  have hreactIntegral : 0 ≤ ∫ z, c * v z * φ.val z ∂(volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)) :=
    integral_nonneg_of_ae hreactNonneg
  have hsourceφ := hsource φ hφ
  have hsplit :
      (∫ z, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) - c * v z * φ.val z
        ∂(volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b))) =
      (∫ z, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
        ∂(volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b))) -
      (∫ z, c * v z * φ.val z
        ∂(volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b))) := by
    rw [integral_sub hhom hreaction]
  rw [hsplit] at hsourceφ
  refine ⟨hreaction,hreactIntegral,?_,hraw⟩
  linarith

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr89_step1 {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (R : ℝ) (y : PParabolic.Space n) (a b δ c : ℝ) (hR : 0 < R) (hab : a < b)
    (hδ : 0 < δ) (hc : 0 ≤ c)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) v G)
    (hnonneg : ∀ᵐ z ∂(volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)), 0 ≤ v z)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂(volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b))) :
    let U : Set (PParabolic.Space n × ℝ) :=
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      Integrable (fun z => c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z) (volume.restrict U) ∧
      0 ≤ ∫ z, c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict U) ∧
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z))
        ∂(volume.restrict U) ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G := by
  exact Wiener.Resolutivity.Regularity.dr89_step1_claim1 p hn R y a b δ c hR hab hδ hc v G hraw hnonneg hsource

private theorem dr89_cutoff_transport {n : ℕ} {a b δ : ℝ}
    (hδ : 0 < δ) {Ω : Set (PParabolic.Space n)}
    {ζ : PParabolic.Space n × ℝ → ℝ} {L : ℝ≥0}
    (hζ : LipschitzWith L ζ)
    (hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hζsupport : ∀ t ∈ Icc a b,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆ closure Ω)
    (hζbottom : ∀ x, ζ (x,a) = 0) :
    LipschitzWith (L * max 1 ‖δ⁻¹‖₊)
      (fun z : PParabolic.Space n × ℝ => ζ (z.1,z.2/δ)) ∧
    (∀ z : PParabolic.Space n × ℝ, 0 ≤ ζ (z.1,z.2/δ) ∧ ζ (z.1,z.2/δ) ≤ 1) ∧
    (∀ r ∈ Icc (δ*a) (δ*b),
      tsupport (fun x : PParabolic.Space n => ζ (x,r/δ)) ⊆ closure Ω) ∧
    (∀ x : PParabolic.Space n, ζ (x,(δ*a)/δ) = 0) := by
  have htime : LipschitzWith ‖δ⁻¹‖₊ (fun t : ℝ => δ⁻¹ • t) :=
    lipschitzWith_smul (δ⁻¹ : ℝ)
  have htime' : LipschitzWith ‖δ⁻¹‖₊
      (fun z : PParabolic.Space n × ℝ => δ⁻¹ • z.2) :=
    by simpa only [Function.comp_def, mul_one] using
      htime.comp (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : PParabolic.Space n × ℝ → ℝ))
  have hmap : LipschitzWith (max 1 ‖δ⁻¹‖₊)
      (fun z : PParabolic.Space n × ℝ => (z.1, δ⁻¹ • z.2)) :=
    LipschitzWith.prodMk LipschitzWith.prod_fst htime'
  have hZL : LipschitzWith (L * max 1 ‖δ⁻¹‖₊)
      (fun z : PParabolic.Space n × ℝ => ζ (z.1,z.2/δ)) := by
    have hcomp := hζ.comp hmap
    simpa [Function.comp_def, div_eq_mul_inv, smul_eq_mul, mul_comm] using hcomp
  refine ⟨hZL, ?_, ?_, ?_⟩
  · intro z
    exact hζ01 (z.1,z.2/δ)
  · intro r hr
    have htime : r/δ ∈ Icc a b := by
      constructor
      · rw [le_div_iff₀ hδ]
        nlinarith [hr.1]
      · rw [div_le_iff₀ hδ]
        nlinarith [hr.2]
    exact hζsupport (r/δ) htime
  · intro x
    have hdiv : (δ*a)/δ = a := by field_simp [hδ.ne']
    rw [hdiv]
    exact hζbottom x

private theorem dr89_step2_claim1 {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (_hp2 : p.val < 2) (R : ℝ) (y : PParabolic.Space n) (a b δ c : ℝ)
    (hR : 0 < R) (hab : a < b) (hδ : 0 < δ) (hc : 0 ≤ c)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) v G)
    (hnonneg : ∀ᵐ z ∂(volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)), 0 ≤ v z)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂(volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)))
    (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0)
    (hζ : LipschitzWith L ζ)
    (hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hζsupport : ∀ t ∈ Icc a b,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R})
    (hζbottom : ∀ x, ζ (x,a) = 0) :
    let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
    let U : Set (PParabolic.Space n × ℝ) := Ω ×ˢ Ioo a b
    let I : Set ℝ := Ioo (δ*a) (δ*b)
    let Vdom : Set (PParabolic.Space n × ℝ) := Ω ×ˢ I
    let tmap : ℝ → ℝ := fun r => r/δ
    let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,tmap z.2)
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (z.1,tmap z.2)
    let Z : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,tmap z.2)
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Vdom V H ∧
    (∀ z, V z = v (z.1,z.2/δ) ∧ H z = G (z.1,z.2/δ)) ∧
    (∀ᵐ z ∂(volume.restrict Vdom), 0 ≤ V z) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (fun z => c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z) (volume.restrict U)) ∧
    (∀ Φ : PParabolic.Analysis.smoothTestSubmodule Vdom, (∀ z, 0 ≤ (Φ : PParabolic.Space n × ℝ → ℝ) z) →
      ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∀ z, (ψ : PParabolic.Space n × ℝ → ℝ)
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 δ⁻¹ z) = (Φ : PParabolic.Space n × ℝ → ℝ) z) ∧
        (∀ z,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ)
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 δ⁻¹ z) =
            δ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (Φ : PParabolic.Space n × ℝ → ℝ) z ∧
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ)
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 δ⁻¹ z) =
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (Φ : PParabolic.Space n × ℝ → ℝ) z) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H (Φ : PParabolic.Space n × ℝ → ℝ) z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (δ*a) (δ*b) =
          ∫ z,
            (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) z +
              δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) z))
            ∂(volume.restrict U)) ∧
        0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H (Φ : PParabolic.Space n × ℝ → ℝ) z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (δ*a) (δ*b)) ∧
    PParabolic.IsWeakSupersolutionWith p Vdom V H ∧
    PParabolic.IsWeakSupersolution p Vdom V ∧
    (LipschitzWith (L * max 1 ‖δ⁻¹‖₊) Z ∧
      (∀ z, 0 ≤ Z z ∧ Z z ≤ 1) ∧
      (∀ r ∈ Icc (δ*a) (δ*b),
        tsupport (fun x : PParabolic.Space n => Z (x,r)) ⊆ closure Ω) ∧
      (∀ x, Z (x,δ*a) = 0)) := by
  dsimp only
  let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
  let U : Set (PParabolic.Space n × ℝ) := Ω ×ˢ Ioo a b
  let I : Set ℝ := Ioo (δ*a) (δ*b)
  let Vdom : Set (PParabolic.Space n × ℝ) := Ω ×ˢ I
  let T : ℝ := δ⁻¹
  let tmap : ℝ → ℝ := fun r => r/δ
  let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,tmap z.2)
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (z.1,tmap z.2)
  have hΩ : IsOpen Ω := by
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    have hD : IsOpen D := (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact
      (n := n) hR).1
    have heq : Ω = (fun x : PParabolic.Space n => x-y) ⁻¹' D := by
      ext x
      simp [Ω,D]
    rw [heq]
    exact hD.preimage (continuous_id.sub continuous_const)
  have hJbetween : ∀ x z y' : ℝ, x ∈ Ioo a b → y' ∈ Ioo a b →
      x ≤ z → z ≤ y' → z ∈ Ioo a b := by
    intro x z y' hx hy hxz hzy
    exact ⟨lt_of_lt_of_le hx.1 hxz, lt_of_le_of_lt hzy hy.2⟩
  have hIopen : IsOpen I := isOpen_Ioo
  have hIbetween : ∀ x z y' : ℝ, x ∈ I → y' ∈ I →
      x ≤ z → z ≤ y' → z ∈ I := by
    intro x z y' hx hy hxz hzy
    exact ⟨lt_of_lt_of_le hx.1 hxz, lt_of_le_of_lt hzy hy.2⟩
  have htimeImage : tmap '' I = Ioo a b := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      dsimp [tmap, I] at *
      constructor
      · exact (lt_div_iff₀ hδ).2 (by nlinarith [hr.1])
      · exact (div_lt_iff₀ hδ).2 (by nlinarith [hr.2])
    · intro hs
      refine ⟨δ*s, ?_, ?_⟩
      · dsimp [I]
        constructor <;> nlinarith [hs.1,hs.2,hδ]
      · simp [tmap, hδ.ne']
  have himage : (fun z : PParabolic.Space n × ℝ =>
      ((0 : PParabolic.Space n) + (1:ℝ) • z.1, tmap z.2)) '' Vdom = U := by
    ext z
    rcases z with ⟨x,s⟩
    change (∃ w, w ∈ Vdom ∧
        ((0 : PParabolic.Space n) + (1:ℝ) • w.1, tmap w.2) = (x,s)) ↔
      x ∈ Ω ∧ s ∈ Ioo a b
    constructor
    · rintro ⟨⟨x',r⟩, ⟨hx,hr⟩, hEq⟩
      have heq : x' = x ∧ tmap r = s := by simpa using hEq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨hx, htimeImage ▸ Set.mem_image_of_mem tmap hr⟩
    · rintro ⟨hx,hs⟩
      have hs' : s ∈ tmap '' I := by rw [htimeImage]; exact hs
      rcases hs' with ⟨r,hr,hrs⟩
      refine ⟨(x,r), ⟨hx,hr⟩, ?_⟩
      simp [hrs]
  have htC1 : ContDiffOn ℝ 1 tmap I := by
    dsimp [tmap]
    fun_prop
  have hgC1 : ContDiffOn ℝ 1 (fun s : ℝ => δ*s) (Ioo a b) := by
    fun_prop
  have hgt : ∀ r ∈ I, (fun s : ℝ => δ*s) (tmap r) = r := by
    intro r hr
    dsimp [tmap]
    field_simp [hδ.ne']
  have htg : ∀ s ∈ Ioo a b, tmap (δ*s) = s := by
    intro s hs
    simp [tmap, hδ.ne']
  have hgder : ∀ s ∈ Ioo a b, HasDerivAt (fun r : ℝ => δ*r) δ s := by
    intro s hs
    simpa [mul_comm] using (hasDerivAt_id s).const_mul δ
  have hdgcont : ContinuousOn (fun _ : ℝ => δ) (Ioo a b) := continuousOn_const
  have hdtcont : ContinuousOn (fun _ : ℝ => δ⁻¹) I := continuousOn_const
  have hAcont : ContinuousOn (fun _ : ℝ => (1:ℝ)) I := continuousOn_const
  have htmono : StrictMonoOn tmap I := by
    intro x hx y' hy hxy
    dsimp [tmap]
    exact div_lt_div_of_pos_right hxy hδ
  have htder : ∀ r ∈ I, HasDerivAt tmap δ⁻¹ r := by
    intro r hr
    dsimp [tmap]
    simpa using (hasDerivAt_id r).div_const δ
  have hdtpos : ∀ r ∈ I, 0 < δ⁻¹ := fun _ _ => inv_pos.mpr hδ
  have hApos : ∀ r ∈ I, 0 < (1:ℝ) := fun _ _ => by norm_num
  have himageSource : U =
      (fun z : PParabolic.Space n × ℝ => ((0:PParabolic.Space n)+(1:ℝ) • z.1,tmap z.2)) '' Vdom :=
    himage.symm
  have htransport := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr813_raw_carrier p Ω U hΩ 0 (by norm_num : 0 < (1:ℝ))
    I (Ioo a b) hIopen hJbetween tmap (fun _ => δ⁻¹) (fun _ => 1)
    (fun s => δ*s) (fun _ => δ) htC1 hgC1 hgt htg hgder hdgcont isOpen_Ioo
    hdtcont hAcont htmono htimeImage htder hdtpos hApos himageSource v G hraw hn hIbetween
  rcases htransport with ⟨_hpiece, hrawV, hnonnegV⟩
  have hrawV' : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Vdom V H := by
    simpa [V,H,tmap] using hrawV
  have hnonnegV' : ∀ᵐ z ∂(volume.restrict Vdom), 0 ≤ V z := by
    simpa [V,H,tmap] using hnonnegV hnonneg
  have hsourceStep := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr89_step1 p hn R y a b δ c hR hab hδ hc v G hraw hnonneg hsource
  have hhomSource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z)) ∂(volume.restrict U) := by
    intro φ hφ
    exact (hsourceStep φ hφ).2.2.1
  have htimePos : 0 < T := by dsimp [T]; exact inv_pos.mpr hδ
  have hspacePre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0:PParabolic.Space n) 1 ⁻¹' Ω = Ω := by
    ext x
    simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have hleft : a/T = δ*a := by
    dsimp [T]
    field_simp [hδ.ne']
  have hright : b/T = δ*b := by
    dsimp [T]
    field_simp [hδ.ne']
  have htimePre : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 T ⁻¹' Ioo a b = I := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv 0 htimePos a b]
    simp only [sub_zero]
    rw [hleft, hright]
  have hdomain : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T ⁻¹' U = Vdom := by
    change PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T ⁻¹'
      PParabolic.spaceTimeCylinder Ω a b = Vdom
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affine_cylinder_preimage (0:PParabolic.Space n) 0 htimePos Ω a b]
    simp only [sub_zero]
    rw [hspacePre, hleft, hright]
    rfl
  have hsourceMeasure : volume.restrict U =
      (volume.restrict Ω).prod (volume.restrict (Ioo a b)) := by
    change volume.restrict (Ω ×ˢ Ioo a b) = _
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have htargetOpen : IsOpen Vdom := hΩ.prod hIopen
  have hUopen : IsOpen U := hΩ.prod isOpen_Ioo
  have hreaction : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (fun z => c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z) (volume.restrict U) := by
    intro φ
    exact (dr89_test_terms_integrable hUopen hraw φ c).2
  have htestTransport : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule Vdom,
      (∀ z, 0 ≤ (Φ : PParabolic.Space n × ℝ → ℝ) z) →
      ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∀ z, (ψ : PParabolic.Space n × ℝ → ℝ)
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 T z) = (Φ : PParabolic.Space n × ℝ → ℝ) z) ∧
        (∀ z,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ)
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 T z) =
            δ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (Φ : PParabolic.Space n × ℝ → ℝ) z ∧
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ)
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 T z) =
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (Φ : PParabolic.Space n × ℝ → ℝ) z) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H (Φ : PParabolic.Space n × ℝ → ℝ) z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (δ*a) (δ*b) =
          ∫ z,
            (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) z +
              δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) z))
            ∂(volume.restrict U)) ∧
        0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H (Φ : PParabolic.Space n × ℝ → ℝ) z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (δ*a) (δ*b) := by
    intro Φ hΦ
    have htestDomain : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T ⁻¹' U =
        PParabolic.spaceTimeCylinder
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0:PParabolic.Space n) 1 ⁻¹' Ω)
          ((a-0)/T) ((b-0)/T) := by
      change PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T ⁻¹'
        PParabolic.spaceTimeCylinder Ω a b = _
      exact PParabolic.Equation.Internal.LocalEnergy.Scaling.affine_cylinder_preimage (0:PParabolic.Space n) 0 htimePos Ω a b
    have hΦsupport : tsupport (Φ : PParabolic.Space n × ℝ → ℝ) ⊆
        PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T ⁻¹' U := by
      simpa only [← hdomain] using Φ.property.2.2
    let Φ' : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0:PParabolic.Space n) 1 ⁻¹' Ω)
          ((a-0)/T) ((b-0)/T)) :=
      ⟨Φ.val, Φ.property.1, Φ.property.2.1, by
        simpa only [← htestDomain] using hΦsupport⟩
    let ψf := PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0:PParabolic.Space n) 0 1 T Φ'
    have hψmem : ψf ∈ PParabolic.Analysis.smoothTestSubmodule U := by
      have hm := PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedTest_mem (0:PParabolic.Space n) 0 one_pos htimePos Ω a b Φ'
      simpa [U, PParabolic.spaceTimeCylinder] using hm
    let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨ψf,hψmem⟩
    have hψnonneg : ∀ z, 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) z := by
      intro z
      simpa [ψ, ψf, PParabolic.Equation.LocalEnergy.Scaling.pushedTest] using
        hΦ (z.1, z.2 / T)
    have htestval : ∀ z,
        (ψ : PParabolic.Space n × ℝ → ℝ)
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z) = (Φ : PParabolic.Space n × ℝ → ℝ) z := by
      intro z
      simp [ψ,ψf,PParabolic.Equation.LocalEnergy.Scaling.pushedTest,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,T]
      change Φ.val (z.1, δ⁻¹ * z.2 * δ) = Φ.val z
      have hp : (z.1, δ⁻¹ * z.2 * δ) = z := by
        apply Prod.ext
        · rfl
        · field_simp [hδ.ne']
      exact congrArg (fun q => Φ.val q) hp
    have hdt : ∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (ψ : PParabolic.Space n × ℝ → ℝ)
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z) =
        δ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (Φ : PParabolic.Space n × ℝ → ℝ) z := by
      intro z
      have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest (0:PParabolic.Space n) 0 1 T
        Φ'.property.1 (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z)
      rw [PParabolic.Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply (0:PParabolic.Space n) 0 one_pos htimePos z] at h
      simpa [ψ,ψf,T] using h
    have hgrad : ∀ z, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (ψ : PParabolic.Space n × ℝ → ℝ)
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (Φ : PParabolic.Space n × ℝ → ℝ) z := by
      intro z
      have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest (0:PParabolic.Space n) 0 1 T
        Φ'.property.1 (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z)
      rw [PParabolic.Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply (0:PParabolic.Space n) 0 one_pos htimePos z] at h
      simpa [ψ,ψf] using h
    have hpoint : ∀ z,
        (-v (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ)
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z) +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ)
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z)) =
          δ * PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H (Φ : PParabolic.Space n × ℝ → ℝ) z) := by
      intro z
      rw [hdt z,hgrad z]
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,V,H,T,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,
        tmap, div_eq_mul_inv, mul_comm, mul_assoc]
      ring
    have hchange := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpaceTime (0:PParabolic.Space n) 0
      one_pos htimePos Ω (Ioo a b)
      (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) z +
        δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) z))
    rw [hspacePre,htimePre] at hchange
    rw [← hsourceMeasure] at hchange
    have htargetMeasure :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (δ*a) (δ*b) =
          (volume.restrict Ω).prod (volume.restrict I) := rfl
    have hleftInt :
        (∫ z, -v (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z) +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z))
          ∂((volume.restrict Ω).prod (volume.restrict I))) =
        δ * ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H (Φ : PParabolic.Space n × ℝ → ℝ) z
          ∂((volume.restrict Ω).prod (volume.restrict I)) := by
      rw [show (fun z => -v (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z) +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T z))) =
          (fun z => δ * PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H (Φ : PParabolic.Space n × ℝ → ℝ) z) from funext hpoint]
      rw [integral_const_mul]
    rw [hleftInt] at hchange
    have hJac : (1 ^ n * T)⁻¹ = δ := by simp [T]
    rw [hJac] at hchange
    have hintEq :
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H (Φ : PParabolic.Space n × ℝ → ℝ) z
          ∂((volume.restrict Ω).prod (volume.restrict I))) =
        ∫ z, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) z)
          ∂(volume.restrict U) := by
      exact (mul_left_cancel₀ hδ.ne' hchange)
    have hhom := hhomSource ψ hψnonneg
    have hnonnegTarget : 0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H (Φ : PParabolic.Space n × ℝ → ℝ) z
        ∂((volume.restrict Ω).prod (volume.restrict I)) := by
      rw [hintEq]
      exact hhom
    refine ⟨ψ,?_,?_,?_,?_⟩
    · exact htestval
    · intro z
      exact ⟨hdt z, hgrad z⟩
    · simpa only [htargetMeasure] using hintEq
    · simpa only [htargetMeasure] using hnonnegTarget
  have hweakV : PParabolic.IsWeakSupersolutionWith p Vdom V H := by
    refine ⟨hrawV', ?_⟩
    intro Φ hΦ
    obtain ⟨ψ,hval, hder,hint,hnonnegT⟩ := htestTransport Φ hΦ
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, PParabolic.spaceTimeCylinder,
      Vdom, I, Measure.volume_eq_prod, Measure.prod_restrict] using hnonnegT
  have hnonrawV : PParabolic.IsWeakSupersolution p Vdom V := by
    exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Vdom htargetOpen V).mpr
      ⟨H,hweakV⟩
  have hcutoffTransport := dr89_cutoff_transport
    (n := n) (a := a) (b := b) (δ := δ) hδ (Ω := Ω)
    (ζ := ζ) (L := L) hζ hζ01 hζsupport hζbottom
  refine ⟨hrawV', ?_, hnonnegV', hreaction, htestTransport, hweakV,
    hnonrawV, ?_⟩
  · intro z
    exact ⟨rfl,rfl⟩
  · exact hcutoffTransport

private theorem dr89_step2 {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (hp2 : p.val < 2) (R : ℝ) (y : PParabolic.Space n) (a b δ c : ℝ)
    (hR : 0 < R) (hab : a < b) (hδ : 0 < δ) (hc : 0 ≤ c)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) v G)
    (hnonneg : ∀ᵐ z ∂(volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)), 0 ≤ v z)
    (hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂(volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)))
    (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0)
    (hζ : LipschitzWith L ζ)
    (hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hζsupport : ∀ t ∈ Icc a b,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R})
    (hζbottom : ∀ x, ζ (x,a) = 0) :
    let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
    let U : Set (PParabolic.Space n × ℝ) := Ω ×ˢ Ioo a b
    let I : Set ℝ := Ioo (δ*a) (δ*b)
    let Vdom : Set (PParabolic.Space n × ℝ) := Ω ×ˢ I
    let tmap : ℝ → ℝ := fun r => r/δ
    let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,tmap z.2)
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (z.1,tmap z.2)
    let Z : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,tmap z.2)
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Vdom V H ∧
    (∀ z, V z = v (z.1,z.2/δ) ∧ H z = G (z.1,z.2/δ)) ∧
    (∀ᵐ z ∂(volume.restrict Vdom), 0 ≤ V z) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (fun z => c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z) (volume.restrict U)) ∧
    (∀ Φ : PParabolic.Analysis.smoothTestSubmodule Vdom, (∀ z, 0 ≤ (Φ : PParabolic.Space n × ℝ → ℝ) z) →
      ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∀ z, (ψ : PParabolic.Space n × ℝ → ℝ)
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 δ⁻¹ z) = (Φ : PParabolic.Space n × ℝ → ℝ) z) ∧
        (∀ z,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ)
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 δ⁻¹ z) =
            δ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (Φ : PParabolic.Space n × ℝ → ℝ) z ∧
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ)
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 δ⁻¹ z) =
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (Φ : PParabolic.Space n × ℝ → ℝ) z) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H (Φ : PParabolic.Space n × ℝ → ℝ) z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (δ*a) (δ*b) =
          ∫ z,
            (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ : PParabolic.Space n × ℝ → ℝ) z +
              δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ : PParabolic.Space n × ℝ → ℝ) z))
            ∂(volume.restrict U)) ∧
        0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H (Φ : PParabolic.Space n × ℝ → ℝ) z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω (δ*a) (δ*b)) ∧
    PParabolic.IsWeakSupersolutionWith p Vdom V H ∧
    PParabolic.IsWeakSupersolution p Vdom V ∧
    (LipschitzWith (L * max 1 ‖δ⁻¹‖₊) Z ∧
      (∀ z, 0 ≤ Z z ∧ Z z ≤ 1) ∧
      (∀ r ∈ Icc (δ*a) (δ*b),
        tsupport (fun x : PParabolic.Space n => Z (x,r)) ⊆ closure Ω) ∧
      (∀ x, Z (x,δ*a) = 0)) := by
  exact dr89_step2_claim1 p hn hp2 R y a b δ c hR hab hδ hc v G hraw hnonneg hsource
    ζ L hζ hζ01 hζsupport hζbottom


private theorem dr89_dilated_cutoff_lipschitz {n : ℕ} {δ : ℝ}
    {L : ℝ≥0} {ζ : PParabolic.Space n × ℝ → ℝ} (hζ : LipschitzWith L ζ) :
    LipschitzWith (L * max 1 ‖δ⁻¹‖₊)
      (fun z : PParabolic.Space n × ℝ => ζ (z.1, z.2 / δ)) := by
  have htime : LipschitzWith ‖δ⁻¹‖₊ (fun t : ℝ => δ⁻¹ • t) :=
    lipschitzWith_smul (δ⁻¹ : ℝ)
  have htime' : LipschitzWith ‖δ⁻¹‖₊
      (fun z : PParabolic.Space n × ℝ => δ⁻¹ • z.2) :=
    by simpa only [Function.comp_def, mul_one] using
      htime.comp (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : PParabolic.Space n × ℝ → ℝ))
  have hmap : LipschitzWith (max 1 ‖δ⁻¹‖₊)
      (fun z : PParabolic.Space n × ℝ => (z.1, δ⁻¹ • z.2)) :=
    LipschitzWith.prodMk LipschitzWith.prod_fst htime'
  have hcomp := hζ.comp hmap
  simpa [Function.comp_def, div_eq_mul_inv, smul_eq_mul, mul_comm] using hcomp


private theorem dr89_cutoff_derivatives_at {n : ℕ} {δ : ℝ}
    {ζ : PParabolic.Space n × ℝ → ℝ}
    (z : PParabolic.Space n × ℝ) (hz : DifferentiableAt ℝ ζ (z.1, z.2 / δ)) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (fun z : PParabolic.Space n × ℝ => ζ (z.1, z.2 / δ)) z =
        δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (z.1, z.2 / δ) ∧
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun z : PParabolic.Space n × ℝ => ζ (z.1, z.2 / δ)) z =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (z.1, z.2 / δ) := by
  let m : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1, z.2 / δ)
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_smul (δ⁻¹)
  have hm := h1.prodMk h2
  have hmc : HasFDerivAt m
      ((ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ).prod
        (δ⁻¹ • ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ)) z := by
    simpa only [m, div_eq_mul_inv, mul_comm, Function.comp_def,
      Pi.smul_apply, smul_eq_mul] using hm
  have hc := hz.hasFDerivAt.comp z hmc
  have hfd : fderiv ℝ (fun z : PParabolic.Space n × ℝ => ζ (m z)) z =
      (fderiv ℝ ζ (m z)).comp
        ((ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ).prod
          (δ⁻¹ • ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ)) := by
    simpa only [m, div_eq_mul_inv, mul_comm, Function.comp_def,
      Pi.smul_apply, smul_eq_mul] using hc.fderiv
  constructor
  · rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hfd]
    change (fderiv ℝ ζ (m z))
        ((ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ).prod
          (δ⁻¹ • ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) (0, 1)) = _
    have he : ((ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ).prod
        (δ⁻¹ • ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) (0, 1)) =
        δ⁻¹ • ((0 : PParabolic.Space n), (1 : ℝ)) := by
      simp [ContinuousLinearMap.prod_apply, smul_eq_mul]
    rw [he, map_smul]
    rfl
  · unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
    rw [hfd]
    apply PiLp.ext
    intro i
    change (fderiv ℝ ζ (m z))
        (((ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ).prod
          (δ⁻¹ • ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ)) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) = _
    rw [show ((ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ).prod
        (δ⁻¹ • ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) =
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) by simp [ContinuousLinearMap.prod_apply]]

private theorem dr89_cutoff_derivatives {n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) {L : ℝ≥0} {ζ : PParabolic.Space n × ℝ → ℝ}
    (hζ : LipschitzWith L ζ) :
    (∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (fun z : PParabolic.Space n × ℝ => ζ (z.1, z.2 / δ)) z =
        δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (z.1, z.2 / δ)) ∧
    (∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun z : PParabolic.Space n × ℝ => ζ (z.1, z.2 / δ)) z =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (z.1, z.2 / δ)) := by
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hdiff : ∀ᵐ z : PParabolic.Space n × ℝ ∂(volume : Measure (PParabolic.Space n × ℝ)),
      DifferentiableAt ℝ ζ (z.1, z.2 / δ) := by
    have ha := hζ.ae_differentiableAt (μ := (volume : Measure (PParabolic.Space n × ℝ)))
    have ha' : ∀ᵐ z ∂((volume.restrict (Set.univ : Set (PParabolic.Space n))).prod
        (volume.restrict (Set.univ : Set ℝ))), DifferentiableAt ℝ ζ z := by
      simpa only [Measure.restrict_univ, Measure.volume_eq_prod] using ha
    have hm := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff
      (0 : PParabolic.Space n) 0 (show 0 < (1:ℝ) by norm_num) (inv_pos.mpr hδ)
      Set.univ Set.univ (fun z => DifferentiableAt ℝ ζ z)).2 ha'
    have hm' : ∀ᵐ z : PParabolic.Space n × ℝ ∂((volume : Measure (PParabolic.Space n)).prod
        (volume : Measure ℝ)), DifferentiableAt ℝ ζ (z.1, δ⁻¹ * z.2) := by
      simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime, Measure.volume_eq_prod] using hm
    simpa [Measure.volume_eq_prod, ← div_eq_mul_inv, mul_comm] using hm'
  constructor
  · filter_upwards [hdiff] with z hz
    exact (dr89_cutoff_derivatives_at (δ := δ) z hz).1
  · filter_upwards [hdiff] with z hz
    exact (dr89_cutoff_derivatives_at (δ := δ) z hz).2

private theorem dr89_cutoff_derivatives_pullback {n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) {L : ℝ≥0} {ζ : PParabolic.Space n × ℝ → ℝ}
    (hζ : LipschitzWith L ζ) :
    ∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          (fun y : PParabolic.Space n × ℝ => ζ (y.1, y.2 / δ))
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ z) =
        δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z ∧
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (fun y : PParabolic.Space n × ℝ => ζ (y.1, y.2 / δ))
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ z) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z := by
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  filter_upwards [hζ.ae_differentiableAt
      (μ := (volume : Measure (PParabolic.Space n × ℝ)))] with z hz
  have hmap : ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ z).1,
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ z).2 / δ) = z := by
    ext
    · simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
    · simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineTime,
        zero_add]
      field_simp [hδ.ne']
  have hz' : DifferentiableAt ℝ ζ
      ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ z).1,
       (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ z).2 / δ) := by
    rw [hmap]
    exact hz
  have h := dr89_cutoff_derivatives_at
      (δ := δ) (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ z) hz'
  rcases h with ⟨ht, hs⟩
  constructor
  · simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime, hδ.ne'] using ht
  · simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime, hδ.ne'] using hs


private theorem dr89_lintegral_rescale {n : ℕ} {δ a b : ℝ}
    (hδ : 0 < δ) (_hab : a < b) (Ω : Set (PParabolic.Space n))
    (f : PParabolic.Space n × ℝ → ℝ≥0∞) :
    (∫⁻ z, f z ∂((volume.restrict Ω).prod
      (volume.restrict (Ioo (δ*a) (δ*b))))) =
      ENNReal.ofReal δ *
        (∫⁻ z, f (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ z)
          ∂((volume.restrict Ω).prod (volume.restrict (Ioo a b)))) := by
  let T : ℝ := δ⁻¹
  have hT : 0 < T := by dsimp [T]; exact inv_pos.mpr hδ
  have hspace : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0:PParabolic.Space n) 1 ⁻¹' Ω = Ω := by
    ext x
    simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have hleft : a / T = δ*a := by
    dsimp [T]
    field_simp [hδ.ne']
  have hright : b / T = δ*b := by
    dsimp [T]
    field_simp [hδ.ne']
  have htime : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 T ⁻¹' Ioo a b = Ioo (δ*a) (δ*b) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv 0 hT a b]
    simp only [sub_zero]
    rw [hleft, hright]
  have hjac : (1 ^ n * T)⁻¹ = δ := by simp [T]
  have hTinv : T⁻¹ = δ := by
    dsimp [T]
    field_simp [hδ.ne']
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0:PParabolic.Space n) 0
    (show 0 < (1:ℝ) by norm_num) hT
  let μN := (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0:PParabolic.Space n) 1 ⁻¹' Ω)).prod
    (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 T ⁻¹' Ioo a b))
  have hmap : Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T) μN =
      ENNReal.ofReal δ • ((volume.restrict Ω).prod (volume.restrict (Ioo a b))) := by
    have hm := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict
      (0:PParabolic.Space n) 0 (show 0 < (1:ℝ) by norm_num) hT Ω (Ioo a b)
    have hm' : Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 T) μN =
        ENNReal.ofReal (T⁻¹) • ((volume.restrict Ω).prod (volume.restrict (Ioo a b))) := by
      simpa [μN, e, hspace, htime, hjac] using hm
    rw [hTinv] at hm'
    exact hm'
  let A : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ
  let g : PParabolic.Space n × ℝ → ℝ≥0∞ := fun z => f (A z)
  have hm := MeasureTheory.lintegral_map_equiv (μ := μN) g e
  have hmapE : Measure.map (⇑e) μN =
      ENNReal.ofReal δ • ((volume.restrict Ω).prod (volume.restrict (Ioo a b))) := by
    simpa only [e, PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv] using hmap
  rw [hmapE, MeasureTheory.lintegral_smul_measure] at hm
  simpa [μN, hspace, htime, e, T, A, g,
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
    PParabolic.Equation.LocalEnergy.Scaling.affineTime, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hδ.ne'] using hm.symm

private def dr89_scaled_truncation_gradient (n : ℕ) (R : ℝ) (y : PParabolic.Space n)
    (a b δ k : ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
  let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,z.2/δ)
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (z.1,z.2/δ)
  ∀ (D' : Set (PParabolic.Space n)), IsOpen D' → IsCompact (closure D') →
    ∀ c d : ℝ, c < d → closure D' ×ˢ Icc c d ⊆ D ×ˢ Ioo (δ*a) (δ*b) →
    ∀ᵐ t ∂volume.restrict (Ioo c d),
      PParabolic.FunctionSpaces.HasWeakGradientOn D' (fun x => max (k-V (x,t)) 0)
        (fun x i => if V (x,t) < k then -H (x,t) i else 0)

private theorem dr89_unscale_truncation_gradient {n : ℕ}
    (R : ℝ) (y : PParabolic.Space n) (a b δ k : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hδ : 0 < δ)
    (hgradient : dr89_scaled_truncation_gradient n R y a b δ k v G) :
    ∀ (D' : Set (PParabolic.Space n)), IsOpen D' → IsCompact (closure D') →
      ∀ c d : ℝ, c < d →
      closure D' ×ˢ Icc c d ⊆
        {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b →
      ∀ᵐ t ∂volume.restrict (Ioo c d),
        PParabolic.FunctionSpaces.HasWeakGradientOn D' (fun x => max (k-v (x,t)) 0)
          (fun x i => if v (x,t) < k then -G (x,t) i else 0) := by
  intro D' hD' hcompact c d hcd hsubset
  have hscaledSubset : closure D' ×ˢ Icc (δ*c) (δ*d) ⊆
      {x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo (δ*a) (δ*b) := by
    intro z hz
    rcases hz with ⟨hx, ht⟩
    have hdiv : z.2/δ ∈ Icc c d := by
      constructor
      · apply (le_div_iff₀ hδ).2
        nlinarith [ht.1]
      · apply (div_le_iff₀ hδ).2
        nlinarith [ht.2]
    have hs : (z.1,z.2/δ) ∈ closure D' ×ˢ Icc c d := ⟨hx,hdiv⟩
    have hs' := hsubset hs
    rcases hs' with ⟨hxD, htI⟩
    have htime : δ * (z.2/δ) = z.2 := by field_simp [hδ.ne']
    refine ⟨hxD, ?_⟩
    constructor
    · calc
        δ*a < δ*(z.2/δ) := mul_lt_mul_of_pos_left htI.1 hδ
        _ = z.2 := htime
    · calc
        z.2 = δ*(z.2/δ) := htime.symm
        _ < δ*b := mul_lt_mul_of_pos_left htI.2 hδ
  have hscaled := hgradient D' hD' hcompact (δ*c) (δ*d)
    (mul_lt_mul_of_pos_left hcd hδ) hscaledSubset
  let P : ℝ → Prop := fun r =>
    PParabolic.FunctionSpaces.HasWeakGradientOn D' (fun x => max (k-v (x,r/δ)) 0)
      (fun x i => if v (x,r/δ) < k then -G (x,r/δ) i else 0)
  have hscaledAE : ∀ᵐ r ∂volume.restrict (Ioo (δ*c) (δ*d)), P r := by
    simpa [P, dr89_scaled_truncation_gradient] using hscaled
  have hpre := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff 0 hδ
    (Ioo (δ*c) (δ*d)) P).mpr hscaledAE
  have hpreimage : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 δ ⁻¹'
      Ioo (δ*c) (δ*d) = Ioo c d := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv 0 hδ (δ*c) (δ*d)]
    simp only [sub_zero]
    have hc' : (δ*c)/δ = c := by field_simp [hδ.ne']
    have hd' : (δ*d)/δ = d := by field_simp [hδ.ne']
    rw [hc',hd']
  rw [hpreimage] at hpre
  filter_upwards [hpre] with t ht
  have htime : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 δ t / δ = t := by
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add]
    field_simp [hδ.ne']
  simpa [P, htime] using ht

private def dr89_normalized_estimate (p : PParabolic.Exponent) (n : ℕ)
    (R : ℝ) (y : PParabolic.Space n) (a b δ k : ℝ)
    (ζ : PParabolic.Space n × ℝ → ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Cp : ℝ) : Prop :=
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
    let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,z.2/δ)
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (z.1,z.2/δ)
    let Z : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,z.2/δ)
    (essSup (fun r => ∫⁻ x in D,
        ENNReal.ofReal (Z (x,r)^2 * (max (k-V (x,r)) 0)^2))
        (volume.restrict (Ioo (δ*a) (δ*b))) +
      ∫⁻ z, ENNReal.ofReal
        (Z z^2 * ‖if V z < k then -H z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b) ≤
      ENNReal.ofReal Cp *
        ∫⁻ z, ENNReal.ofReal
          ((max (k-V z) 0)^p.val * Z z^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
            (max (k-V z) 0)^2 * Z z^(2-1) *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b))

private theorem dr89_dr1_application (p : PParabolic.Exponent) (hp2 : p.val < 2) :
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ (n : ℕ) (_hn : 1 ≤ n)
      (R : ℝ) (y : PParabolic.Space n) (a b δ c : ℝ)
      (_hR : 0 < R) (_hab : a < b) (_hδ : 0 < δ) (_hc : 0 ≤ c)
      (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (_hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
        ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) v G)
      (_hnonneg : ∀ᵐ z ∂(volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)), 0 ≤ v z)
      (_hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
        (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
        0 ≤ ∫ z,
          (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
            δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
            c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z)
          ∂(volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)))
      (k : ℝ) (_hk : 0 < k) (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0)
      (_hζ : LipschitzWith L ζ) (_hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
      (_hζsupport : ∀ t ∈ Icc a b,
        tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R})
      (_hζbottom : ∀ x, ζ (x,a) = 0),
    dr89_scaled_truncation_gradient n R y a b δ k v G ∧
      dr89_normalized_estimate p n R y a b δ k ζ v G Cp := by
  obtain ⟨Cp,hCp,hDR1⟩ := PParabolic.Regularity.Internal.dr1_lower_truncation_energy p 2
    (max_le_iff.mpr ⟨hp2.le,le_rfl⟩)
  refine ⟨Cp,hCp,?_⟩
  intro n hn R y a b δ c hR hab hδ hc v G hraw hnonneg hsource
    k hk ζ L hζ hζ01 hζsupport hζbottom
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
  let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,z.2/δ)
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (z.1,z.2/δ)
  let Z : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,z.2/δ)
  have hDopen : IsOpen D := by
    let D0 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    have hD0 := (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) hR).1
    have hEq : D = (fun x : PParabolic.Space n => x-y) ⁻¹' D0 := by
      ext x
      simp [D,D0]
    rw [hEq]
    exact hD0.preimage (continuous_id.sub continuous_const)
  have hrawV : PParabolic.IsWeakSupersolutionWith p
      (D ×ˢ Ioo (δ*a) (δ*b)) V H := by
    have hstep := dr89_step2_claim1 p hn hp2 R y a b δ c hR hab hδ hc
      v G hraw hnonneg hsource ζ L hζ hζ01 hζsupport hζbottom
    rcases hstep with ⟨_henergy, _hdefs, _hnonnegV, _hreaction,
      _htests, hweakV, _hweakNonraw, _hcutoffTransport⟩
    exact hweakV
  have hZlip : LipschitzWith (L * max 1 ‖δ⁻¹‖₊) Z := by
    dsimp [Z]
    exact dr89_dilated_cutoff_lipschitz hζ
  have hZ01 : ∀ z, 0 ≤ Z z ∧ Z z ≤ 1 := by
    intro z
    exact hζ01 (z.1,z.2/δ)
  have hZsupport : ∀ r ∈ Icc (δ*a) (δ*b),
      tsupport (fun x : PParabolic.Space n => Z (x,r)) ⊆ closure D := by
    intro r hr
    have hlow : a ≤ r/δ := (le_div_iff₀ hδ).2 (by nlinarith [hr.1])
    have hhigh : r/δ ≤ b := (div_le_iff₀ hδ).2 (by nlinarith [hr.2])
    simpa only [Z] using hζsupport (r/δ) ⟨hlow,hhigh⟩
  have hZbottom : ∀ x, Z (x,δ*a) = 0 := by
    intro x
    change ζ (x, (δ*a)/δ) = 0
    rw [show (δ*a)/δ = a by field_simp [hδ.ne']]
    exact hζbottom x
  have hUopen : IsOpen (D ×ˢ Ioo (δ*a) (δ*b)) := hDopen.prod isOpen_Ioo
  have htime : δ*a < δ*b := mul_lt_mul_of_pos_left hab hδ
  have hsubset : D ×ˢ Ioo (δ*a) (δ*b) ⊆ D ×ˢ Ioo (δ*a) (δ*b) := Set.Subset.rfl
  have hestimate := hDR1 n hn (D ×ˢ Ioo (δ*a) (δ*b)) hUopen V H hrawV
    y R (δ*a) (δ*b) k hR htime hsubset Z (L * max 1 ‖δ⁻¹‖₊)
    hZlip hZ01 hZsupport hZbottom
  have hpow : (2 : ℝ) - 1 = 1 := by norm_num
  refine ⟨?_, ?_⟩
  · simpa [dr89_scaled_truncation_gradient,D,V,H] using hestimate.1
  · simpa [dr89_normalized_estimate,D,V,H,Z,hpow] using hestimate.2


private theorem dr89_step3_core {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n)
    (hp2 : p.val < 2) (R : ℝ) (y : PParabolic.Space n) (a b δ c : ℝ)
    (_hR : 0 < R) (hab : a < b) (hδ : 0 < δ) (_hc : 0 ≤ c)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) v G)
    (_hnonneg : ∀ᵐ z ∂(volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)), 0 ≤ v z)
    (_hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂(volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)))
    (k : ℝ) (_hk : 0 < k) (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0)
    (hζ : LipschitzWith L ζ) (hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (hζsupport : ∀ t ∈ Icc a b,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R})
    (hζbottom : ∀ x, ζ (x,a) = 0)
    (Cp : ℝ)
    (_hgradient : dr89_scaled_truncation_gradient n R y a b δ k v G)
    (hnormal : dr89_normalized_estimate p n R y a b δ k ζ v G Cp) :
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
    let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,z.2/δ)
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (z.1,z.2/δ)
    let Z : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,z.2/δ)
    let A : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ
    let W : PParabolic.Space n × ℝ → ℝ := fun z => max (k-v z) 0
    let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      fun z => if v z < k then -G z else 0
    (max p.val 2 ≤ 2) ∧
    LipschitzWith (L * max 1 ‖δ⁻¹‖₊) Z ∧
    (∀ z, 0 ≤ Z z ∧ Z z ≤ 1) ∧
    (∀ r ∈ Icc (δ*a) (δ*b),
      tsupport (fun x : PParabolic.Space n => Z (x,r)) ⊆ closure D) ∧
    (∀ x, Z (x,δ*a) = 0) ∧
    (∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z =
        δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (z.1,z.2/δ)) ∧
    (∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (z.1,z.2/δ)) ∧
    (∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z (A z) =
        δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z ∧
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z (A z) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) ∧
    (∀ z, max (k-V (A z)) 0 = W z ∧
      (if V (A z) < k then -H (A z) else 0) = GW z) ∧
    (∀ (D' : Set (PParabolic.Space n)), IsOpen D' → IsCompact (closure D') →
      ∀ c d : ℝ, c < d → closure D' ×ˢ Icc c d ⊆ D ×ˢ Ioo (δ*a) (δ*b) →
      ∀ᵐ t ∂volume.restrict (Ioo c d),
        PParabolic.FunctionSpaces.HasWeakGradientOn D' (fun x => max (k-V (x,t)) 0)
          (fun x i => if V (x,t) < k then -H (x,t) i else 0)) ∧
    ((∫⁻ z, ENNReal.ofReal
        (Z z^2 * ‖if V z < k then -H z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b)) =
      ENNReal.ofReal δ *
        (∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖if v z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
    ((∫⁻ z, ENNReal.ofReal
        ((max (k-V z) 0)^p.val * Z z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
          (max (k-V z) 0)^2 * Z z^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b)) =
      (∫⁻ z, ENNReal.ofReal
        (δ * (max (k-v z) 0)^p.val * ζ z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
          (max (k-v z) 0)^2 * ζ z *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
    (essSup (fun r => ∫⁻ x in D,
        ENNReal.ofReal (Z (x,r)^2 * (max (k-V (x,r)) 0)^2))
        (volume.restrict (Ioo (δ*a) (δ*b))) =
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ (x,t)^2 * W (x,t)^2))
        (volume.restrict (Ioo a b))) ∧
    (essSup (fun r => ∫⁻ x in D,
        ENNReal.ofReal (Z (x,r)^2 * (max (k-V (x,r)) 0)^2))
        (volume.restrict (Ioo (δ*a) (δ*b))) +
      ∫⁻ z, ENNReal.ofReal
        (Z z^2 * ‖if V z < k then -H z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b) ≤
      ENNReal.ofReal Cp *
        ∫⁻ z, ENNReal.ofReal
          ((max (k-V z) 0)^p.val * Z z^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
            (max (k-V z) 0)^2 * Z z^(2-1) *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b)) ∧
    (essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ (x,t)^2 * W (x,t)^2))
        (volume.restrict (Ioo a b)) +
      ENNReal.ofReal δ *
        (∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖GW z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
      ENNReal.ofReal Cp *
        (∫⁻ z, ENNReal.ofReal
          (δ * W z^p.val * ζ z^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
            W z^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  dsimp only
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
  let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,z.2/δ)
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (z.1,z.2/δ)
  let Z : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,z.2/δ)
  let A : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ
  let W : PParabolic.Space n × ℝ → ℝ := fun z => max (k-v z) 0
  let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if v z < k then -G z else 0
  have hq : max p.val 2 ≤ 2 := max_le_iff.mpr ⟨hp2.le,le_rfl⟩
  have hL := dr89_dilated_cutoff_lipschitz (δ := δ) hζ
  have hderivs := dr89_cutoff_derivatives hδ hζ
  have hderivPull := dr89_cutoff_derivatives_pullback hδ hζ
  have hZ01 : ∀ z, 0 ≤ Z z ∧ Z z ≤ 1 := by
    intro z
    exact hζ01 (z.1,z.2/δ)
  have hZsupport : ∀ r ∈ Icc (δ*a) (δ*b),
      tsupport (fun x : PParabolic.Space n => Z (x,r)) ⊆ closure D := by
    intro r hr
    have hlow : a ≤ r/δ := (le_div_iff₀ hδ).2 (by nlinarith [hr.1])
    have hhigh : r/δ ≤ b := (div_le_iff₀ hδ).2 (by nlinarith [hr.2])
    simpa only [Z] using hζsupport (r/δ) ⟨hlow,hhigh⟩
  have hZbottom : ∀ x, Z (x,δ*a) = 0 := by
    intro x
    change ζ (x,(δ*a)/δ) = 0
    rw [show (δ*a)/δ = a by field_simp [hδ.ne']]
    exact hζbottom x
  have htrunc : ∀ z, max (k-V (A z)) 0 = W z ∧
      (if V (A z) < k then -H (A z) else 0) = GW z := by
    intro z
    have hcoord : ((A z).1,(A z).2/δ) = z := by
      apply Prod.ext
      · simp [A,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
      · dsimp [A,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineTime]
        field_simp [hδ.ne']
        ring
    have hV : V (A z) = v z := by dsimp [V]; rw [hcoord]
    have hH : H (A z) = G z := by dsimp [H]; rw [hcoord]
    constructor
    · simp [W,hV]
    · simp [GW,hV,hH]
  have hgradRescale :
      (∫⁻ z, ENNReal.ofReal (Z z^2 * ‖if V z < k then -H z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b)) =
      ENNReal.ofReal δ *
        (∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖if v z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    have hres := dr89_lintegral_rescale hδ hab D (fun z =>
      ENNReal.ofReal (Z z^2 * ‖if V z < k then -H z else 0‖^p.val))
    have hpull : ∀ z, (Z (A z))^2 * ‖if V (A z) < k then -H (A z) else 0‖^p.val =
        ζ z^2 * ‖if v z < k then -G z else 0‖^p.val := by
      intro z
      have hcoord : ((A z).1,(A z).2/δ) = z := by
        apply Prod.ext
        · simp [A,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
        · dsimp [A,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineTime]
          field_simp [hδ.ne']
          ring
      have hV : V (A z) = v z := by dsimp [V]; rw [hcoord]
      have hH : H (A z) = G z := by dsimp [H]; rw [hcoord]
      have hZ : Z (A z) = ζ z := by dsimp [Z]; rw [hcoord]
      rw [hV,hH,hZ]
    calc
      _ = ENNReal.ofReal δ *
          (∫⁻ z, ENNReal.ofReal
            (Z (A z)^2 * ‖if V (A z) < k then -H (A z) else 0‖^p.val)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
        simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hres
      _ = _ := by
        congr 1
        apply lintegral_congr
        intro z
        rw [hpull z]
  have hderivSrc : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z (A z) =
        δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z ∧
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z (A z) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z := by
    have hU : ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) =
        D ×ˢ Ioo a b := by rfl
    have hmeasure : volume.restrict (D ×ˢ Ioo a b) =
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
      change volume.restrict (D ×ˢ Ioo a b) =
        (volume.restrict D).prod (volume.restrict (Ioo a b))
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hrestrict : ∀ᵐ z ∂(volume.restrict (D ×ˢ Ioo a b)),
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z (A z) =
          δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z ∧
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z (A z) =
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z := by
      exact ae_restrict_of_ae hderivPull
    simpa only [hU,hmeasure] using hrestrict
  have hgradPoint : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z (A z) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z := hderivSrc.mono fun z hz => hz.2
  have htimePoint : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z (A z) =
        δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z := hderivSrc.mono fun z hz => hz.1
  have hrhsRescale :
      (∫⁻ z, ENNReal.ofReal
        ((max (k-V z) 0)^p.val * Z z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
          (max (k-V z) 0)^2 * Z z^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b)) =
      (∫⁻ z, ENNReal.ofReal
        (δ * W z^p.val * ζ z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
          W z^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    have hres := dr89_lintegral_rescale hδ hab D (fun z =>
      ENNReal.ofReal
        ((max (k-V z) 0)^p.val * Z z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
          (max (k-V z) 0)^2 * Z z^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|))
    have hpoint : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
      ENNReal.ofReal δ * ENNReal.ofReal
        ((max (k-V (A z)) 0)^p.val * Z (A z)^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z (A z)‖^p.val +
          (max (k-V (A z)) 0)^2 * Z (A z)^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z (A z)|) =
      ENNReal.ofReal
        (δ * W z^p.val * ζ z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
          W z^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) := by
      filter_upwards [hderivSrc] with z hz
      rcases htrunc z with ⟨hW,hGW⟩
      have hcoord : ((A z).1,(A z).2/δ) = z := by
        apply Prod.ext
        · simp [A,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
        · dsimp [A,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineTime]
          field_simp [hδ.ne']
          ring
      have hvalues : V (A z) = v z ∧ Z (A z) = ζ z ∧ H (A z) = G z := by
        exact ⟨by dsimp [V]; exact congrArg v hcoord,
          by dsimp [Z]; exact congrArg ζ hcoord,
          by dsimp [H]; exact congrArg G hcoord⟩
      rcases hvalues with ⟨hV,hZ,hH⟩
      have hXnonneg : 0 ≤ W z^p.val * ζ z^(2-p.val) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val := by
        have hW0 : 0 ≤ W z := le_max_right _ _
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hW0 _) 
          (Real.rpow_nonneg (hζ01 z).1 _)) (Real.rpow_nonneg (norm_nonneg _) _)
      have hYnonneg : 0 ≤ W z^2 * ζ z *
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| := by
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (hζ01 z).1) (abs_nonneg _)
      have hreal : δ *
          (W z^p.val * ζ z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
           W z^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| / δ) =
          δ * W z^p.val * ζ z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
          W z^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z| := by
        field_simp [hδ.ne']
      simp only [hV,hZ,hz.2,hz.1]
      have hmul : ENNReal.ofReal δ * ENNReal.ofReal
          ((max (k-v z) 0)^p.val * ζ z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
           (max (k-v z) 0)^2 * ζ z^(2-1) *
            |δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|) =
          ENNReal.ofReal (δ *
          ((max (k-v z) 0)^p.val * ζ z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
           (max (k-v z) 0)^2 * ζ z^(2-1) *
            |δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)) :=
        (ENNReal.ofReal_mul hδ.le).symm
      rw [hmul]
      congr 1
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
      convert hreal using 1;
        simp [W, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    calc
      _ = ENNReal.ofReal δ *
          (∫⁻ z, ENNReal.ofReal
            ((max (k-V (A z)) 0)^p.val * Z (A z)^(2-p.val) *
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z (A z)‖^p.val +
              (max (k-V (A z)) 0)^2 * Z (A z)^(2-1) *
                |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z (A z)|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
        simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hres
      _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr_ae hpoint
  have hsup :
      essSup (fun r => ∫⁻ x in D,
        ENNReal.ofReal (Z (x,r)^2 * (max (k-V (x,r)) 0)^2))
        (volume.restrict (Ioo (δ*a) (δ*b))) =
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ (x,t)^2 * W (x,t)^2))
        (volume.restrict (Ioo a b)) := by
    let f : ℝ → ℝ≥0∞ := fun r => ∫⁻ x in D,
      ENNReal.ofReal (Z (x,r)^2 * (max (k-V (x,r)) 0)^2)
    have hscale := PParabolic.Equation.Internal.LocalEnergy.Scaling.essSup_affineTime (E := ℝ≥0∞)
      0 (T := δ) hδ (Ioo (δ*a) (δ*b)) f
    have hpre := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo 0 hδ a b
    have hslice : (fun t => f (PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 δ t)) =
        (fun t => ∫⁻ x in D, ENNReal.ofReal (ζ (x,t)^2 * W (x,t)^2)) := by
      funext t
      apply lintegral_congr
      intro x
      have ht : δ * t / δ = t := by
        field_simp [hδ.ne']
      simp only [Z,V,PParabolic.Equation.LocalEnergy.Scaling.affineTime,zero_add]
      rw [ht]
    have hpre' : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 δ ⁻¹' Ioo (δ*a) (δ*b) =
        Ioo a b := by simpa only [zero_add] using hpre
    have hcomp : (fun t => f (PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 δ t)) =
        (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 δ) := by rfl
    rw [hpre'] at hscale
    rw [← hcomp, hslice] at hscale
    simpa only [f] using hscale.symm
  have hnormal' := hnormal
  have hfinal :
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ (x,t)^2 * W (x,t)^2))
        (volume.restrict (Ioo a b)) +
      ENNReal.ofReal δ *
        (∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖GW z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
      ENNReal.ofReal Cp *
        (∫⁻ z, ENNReal.ofReal
          (δ * W z^p.val * ζ z^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
            W z^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    rw [← hsup, ← hgradRescale, ← hrhsRescale]
    simpa [dr89_normalized_estimate,D,V,H,Z] using hnormal'
  exact ⟨hq,hL,hZ01,hZsupport,hZbottom,hderivs.1,hderivs.2,
    hderivPull,htrunc,by simpa only [dr89_scaled_truncation_gradient,D,V,H] using _hgradient,
    hgradRescale,hrhsRescale,hsup,hnormal,hfinal⟩

private theorem dr89_step3_claim1 (p : PParabolic.Exponent) (hp2 : p.val < 2) :
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ (n : ℕ) (_hn : 1 ≤ n) (R : ℝ) (y : PParabolic.Space n) (a b δ c : ℝ)
    (_hR : 0 < R) (_hab : a < b) (_hδ : 0 < δ) (_hc : 0 ≤ c)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) v G)
    (_hnonneg : ∀ᵐ z ∂(volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)), 0 ≤ v z)
    (_hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂(volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)))
    (k : ℝ) (_hk : 0 < k) (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0)
    (_hζ : LipschitzWith L ζ) (_hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (_hζsupport : ∀ t ∈ Icc a b,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R})
    (_hζbottom : ∀ x, ζ (x,a) = 0),
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
    let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,z.2/δ)
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (z.1,z.2/δ)
    let Z : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,z.2/δ)
    let A : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ
    let W : PParabolic.Space n × ℝ → ℝ := fun z => max (k-v z) 0
    let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      fun z => if v z < k then -G z else 0
    (max p.val 2 ≤ 2) ∧
    LipschitzWith (L * max 1 ‖δ⁻¹‖₊) Z ∧
    (∀ z, 0 ≤ Z z ∧ Z z ≤ 1) ∧
    (∀ r ∈ Icc (δ*a) (δ*b),
      tsupport (fun x : PParabolic.Space n => Z (x,r)) ⊆ closure D) ∧
    (∀ x, Z (x,δ*a) = 0) ∧
    (∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z =
        δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (z.1,z.2/δ)) ∧
    (∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (z.1,z.2/δ)) ∧
    (∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z (A z) =
        δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z ∧
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z (A z) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) ∧
    (∀ z, max (k-V (A z)) 0 = W z ∧
      (if V (A z) < k then -H (A z) else 0) = GW z) ∧
    (∀ (D' : Set (PParabolic.Space n)), IsOpen D' → IsCompact (closure D') →
      ∀ c d : ℝ, c < d → closure D' ×ˢ Icc c d ⊆ D ×ˢ Ioo (δ*a) (δ*b) →
      ∀ᵐ t ∂volume.restrict (Ioo c d),
        PParabolic.FunctionSpaces.HasWeakGradientOn D' (fun x => max (k-V (x,t)) 0)
          (fun x i => if V (x,t) < k then -H (x,t) i else 0)) ∧
    ((∫⁻ z, ENNReal.ofReal
        (Z z^2 * ‖if V z < k then -H z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b)) =
      ENNReal.ofReal δ *
        (∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖if v z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
    ((∫⁻ z, ENNReal.ofReal
        ((max (k-V z) 0)^p.val * Z z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
          (max (k-V z) 0)^2 * Z z^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b)) =
      (∫⁻ z, ENNReal.ofReal
        (δ * (max (k-v z) 0)^p.val * ζ z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
          (max (k-v z) 0)^2 * ζ z *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
    (essSup (fun r => ∫⁻ x in D,
        ENNReal.ofReal (Z (x,r)^2 * (max (k-V (x,r)) 0)^2))
        (volume.restrict (Ioo (δ*a) (δ*b))) =
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ (x,t)^2 * W (x,t)^2))
        (volume.restrict (Ioo a b))) ∧
    (essSup (fun r => ∫⁻ x in D,
        ENNReal.ofReal (Z (x,r)^2 * (max (k-V (x,r)) 0)^2))
        (volume.restrict (Ioo (δ*a) (δ*b))) +
      ∫⁻ z, ENNReal.ofReal
        (Z z^2 * ‖if V z < k then -H z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b) ≤
      ENNReal.ofReal Cp *
        ∫⁻ z, ENNReal.ofReal
          ((max (k-V z) 0)^p.val * Z z^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
            (max (k-V z) 0)^2 * Z z^(2-1) *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b)) ∧
    (essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ (x,t)^2 * W (x,t)^2))
        (volume.restrict (Ioo a b)) +
      ENNReal.ofReal δ *
        (∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖GW z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
      ENNReal.ofReal Cp *
        (∫⁻ z, ENNReal.ofReal
          (δ * W z^p.val * ζ z^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
            W z^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  obtain ⟨Cp,hCp,hDR1⟩ := dr89_dr1_application p hp2
  refine ⟨Cp,hCp,?_⟩
  intro n hn R y a b δ c hR hab hδ hc v G hraw hnonneg hsource k hk ζ L hζ hζ01 hζsupport hζbottom
  have hDR1data := hDR1 n hn R y a b δ c hR hab hδ hc v G hraw hnonneg hsource
    k hk ζ L hζ hζ01 hζsupport hζbottom
  exact dr89_step3_core p hn hp2 R y a b δ c hR hab hδ hc v G hraw hnonneg hsource
    k hk ζ L hζ hζ01 hζsupport hζbottom Cp hDR1data.1 hDR1data.2


theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr89_step3 (p : PParabolic.Exponent) (hp2 : p.val < 2) :
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ (n : ℕ) (_hn : 1 ≤ n) (R : ℝ) (y : PParabolic.Space n) (a b δ c : ℝ)
    (_hR : 0 < R) (_hab : a < b) (_hδ : 0 < δ) (_hc : 0 ≤ c)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) v G)
    (_hnonneg : ∀ᵐ z ∂(volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)), 0 ≤ v z)
    (_hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂(volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)))
    (k : ℝ) (_hk : 0 < k) (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0)
    (_hζ : LipschitzWith L ζ) (_hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (_hζsupport : ∀ t ∈ Icc a b,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R})
    (_hζbottom : ∀ x, ζ (x,a) = 0),
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
    let V : PParabolic.Space n × ℝ → ℝ := fun z => v (z.1,z.2/δ)
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (z.1,z.2/δ)
    let Z : PParabolic.Space n × ℝ → ℝ := fun z => ζ (z.1,z.2/δ)
    let A : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0:PParabolic.Space n) 0 1 δ
    let W : PParabolic.Space n × ℝ → ℝ := fun z => max (k-v z) 0
    let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      fun z => if v z < k then -G z else 0
    (max p.val 2 ≤ 2) ∧
    LipschitzWith (L * max 1 ‖δ⁻¹‖₊) Z ∧
    (∀ z, 0 ≤ Z z ∧ Z z ≤ 1) ∧
    (∀ r ∈ Icc (δ*a) (δ*b),
      tsupport (fun x : PParabolic.Space n => Z (x,r)) ⊆ closure D) ∧
    (∀ x, Z (x,δ*a) = 0) ∧
    (∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z =
        δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (z.1,z.2/δ)) ∧
    (∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (z.1,z.2/δ)) ∧
    (∀ᵐ z ∂volume,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z (A z) =
        δ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z ∧
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z (A z) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) ∧
    (∀ z, max (k-V (A z)) 0 = W z ∧
      (if V (A z) < k then -H (A z) else 0) = GW z) ∧
    (∀ (D' : Set (PParabolic.Space n)), IsOpen D' → IsCompact (closure D') →
      ∀ c d : ℝ, c < d → closure D' ×ˢ Icc c d ⊆ D ×ˢ Ioo (δ*a) (δ*b) →
      ∀ᵐ t ∂volume.restrict (Ioo c d),
        PParabolic.FunctionSpaces.HasWeakGradientOn D' (fun x => max (k-V (x,t)) 0)
          (fun x i => if V (x,t) < k then -H (x,t) i else 0)) ∧
    ((∫⁻ z, ENNReal.ofReal
        (Z z^2 * ‖if V z < k then -H z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b)) =
      ENNReal.ofReal δ *
        (∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖if v z < k then -G z else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
    ((∫⁻ z, ENNReal.ofReal
        ((max (k-V z) 0)^p.val * Z z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
          (max (k-V z) 0)^2 * Z z^(2-1) *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b)) =
      (∫⁻ z, ENNReal.ofReal
        (δ * (max (k-v z) 0)^p.val * ζ z^(2-p.val) *
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
          (max (k-v z) 0)^2 * ζ z *
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ∧
    (essSup (fun r => ∫⁻ x in D,
        ENNReal.ofReal (Z (x,r)^2 * (max (k-V (x,r)) 0)^2))
        (volume.restrict (Ioo (δ*a) (δ*b))) =
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ (x,t)^2 * W (x,t)^2))
        (volume.restrict (Ioo a b))) ∧
    (essSup (fun r => ∫⁻ x in D,
        ENNReal.ofReal (Z (x,r)^2 * (max (k-V (x,r)) 0)^2))
        (volume.restrict (Ioo (δ*a) (δ*b))) +
      ∫⁻ z, ENNReal.ofReal
        (Z z^2 * ‖if V z < k then -H z else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b) ≤
      ENNReal.ofReal Cp *
        ∫⁻ z, ENNReal.ofReal
          ((max (k-V z) 0)^p.val * Z z^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Z z‖^p.val +
            (max (k-V z) 0)^2 * Z z^(2-1) *
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Z z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (δ*a) (δ*b)) ∧
    (essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ (x,t)^2 * W (x,t)^2))
        (volume.restrict (Ioo a b)) +
      ENNReal.ofReal δ *
        (∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖GW z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
      ENNReal.ofReal Cp *
        (∫⁻ z, ENNReal.ofReal
          (δ * W z^p.val * ζ z^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
            W z^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  exact Wiener.Resolutivity.Regularity.dr89_step3_claim1 p hp2


theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr89_parent (p : PParabolic.Exponent) (hp2 : p.val < 2) :
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ (n : ℕ) (_hn : 1 ≤ n) (R : ℝ) (y : PParabolic.Space n) (a b δ c : ℝ)
    (_hR : 0 < R) (_hab : a < b) (_hδ : 0 < δ) (_hc : 0 ≤ c)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b) v G)
    (_hnonneg : ∀ᵐ z ∂(volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)), 0 ≤ v z)
    (_hsource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b),
      (∀ z, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) z) →
      0 ≤ ∫ z,
        (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z +
          δ * inner ℝ (PParabolic.Equation.pFlux p (G z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z) -
          c * v z * (φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂(volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i-y i| < R} ×ˢ Ioo a b)))
    (k : ℝ) (_hk : 0 < k) (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0)
    (_hζ : LipschitzWith L ζ) (_hζ01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1)
    (_hζsupport : ∀ t ∈ Icc a b,
      tsupport (fun x : PParabolic.Space n => ζ (x,t)) ⊆
        closure {x : PParabolic.Space n | ∀ i, |x i-y i| < R})
    (_hζbottom : ∀ x, ζ (x,a) = 0),
    let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-y i| < R}
    let W : PParabolic.Space n × ℝ → ℝ := fun z => max (k-v z) 0
    let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if v z < k then -G z else 0
    (∀ (D' : Set (PParabolic.Space n)), IsOpen D' → IsCompact (closure D') →
      ∀ c d : ℝ, c < d → closure D' ×ˢ Icc c d ⊆ D ×ˢ Ioo a b →
      ∀ᵐ t ∂volume.restrict (Ioo c d),
        PParabolic.FunctionSpaces.HasWeakGradientOn D' (fun x => W (x,t))
          (fun x i => GW (x,t) i)) ∧
    (essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ (x,t)^2 * W (x,t)^2))
        (volume.restrict (Ioo a b)) +
      ENNReal.ofReal δ *
        (∫⁻ z, ENNReal.ofReal
          (ζ z^2 * ‖GW z‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
      ENNReal.ofReal Cp *
        (∫⁻ z, ENNReal.ofReal
          (δ * W z^p.val * ζ z^(2-p.val) *
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
            W z^2 * ζ z * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  obtain ⟨Cp,hCp,hforall⟩ := Wiener.Resolutivity.Regularity.dr89_step3_claim1 p hp2
  refine ⟨Cp,hCp,?_⟩
  intro n hn R y a b δ c hR hab hδ hc v G hraw hnonneg hsource k hk ζ L hζ hζ01 hζsupport hζbottom
  let W : PParabolic.Space n × ℝ → ℝ := fun z => max (k-v z) 0
  let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if v z < k then -G z else 0
  have h := hforall n hn R y a b δ c hR hab hδ hc v G hraw hnonneg hsource
    k hk ζ L hζ hζ01 hζsupport hζbottom
  rcases h with ⟨_,_,_,_,_,_,_,_,_,hgradient,_,_,_,_,hfinal⟩
  have hgradientSource := Wiener.Resolutivity.Regularity.dr89_unscale_truncation_gradient R y a b δ k v G hδ
    (by simpa [Wiener.Resolutivity.Regularity.dr89_scaled_truncation_gradient] using hgradient)
  dsimp only
  refine ⟨?_,hfinal⟩
  intro D' hD' hcompact c d hcd hsubset
  have hsrc := hgradientSource D' hD' hcompact c d hcd hsubset
  filter_upwards [hsrc] with t hsrc_t
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hsrc_t) (Filter.Eventually.of_forall fun _ => rfl))
  intro i
  filter_upwards with x
  by_cases hx : v (x,t) < k <;> simp [hx]


end Wiener.Resolutivity.Regularity
