/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Reference
public import PParabolic.Coefficient.Wiener.SourceObjects
public import PParabolic.Coefficient.Foundations.ShiftedField
import PParabolic.Equation.Weak.Testing.GradientProductDuality
import PParabolic.FunctionSpaces.ParabolicSobolev.Reflexive
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.TimeDependent.IntervalTransport
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Equation.Weak.EnergyPassage.LocalGradientStability
import PParabolic.Regularity.Continuity.Argument.CompactExhaustion
import PParabolic.Regularity.Resolutivity.Argument.MollifierLimit
import all PParabolic.Perron.Perron.EnvelopeTranslation
import all PParabolic.Regularity.Resolutivity.Argument.MollifiedProductTest

/-!
Constructs signed correction competitors, passes to limits in the shifted fluxes,
and proves a monotone energy limit with zero lateral trace.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology
open PParabolic.Equation.LocalEnergy.Weak (HasCoherentSpatialGradient testSpatialGradient testTimeDerivative)

namespace PParabolic.Coefficient.Internal

theorem _root_.PParabolic.Coefficient.Internal.energy_test_density
    {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (v : Space n × ℝ → ℝ) (G J : Space n × ℝ → HilbertVec n)
    (dv : Space n × ℝ → ℝ) (hv : HasCoherentSpatialGradient p U v G)
    (hv2 : MemLp v 2 (volume.restrict U)) (hdv : MemLp dv 2 (volume.restrict U))
    (hJ : MemLp J p.dual.q (volume.restrict U))
    (heq : ∀ φ : Analysis.smoothTestSubmodule U,
      (∫ z in U, dv z * φ.val z + inner ℝ (J z) (testSpatialGradient φ.val z)) = 0)
    (η : Analysis.smoothTestSubmodule U) :
    let vh := v
    let gh := G
    let Jh := J
    let ψ := fun z => η.val z ^ 2 * vh z
    let K := fun z => η.val z ^ 2 • gh z +
      vh z • testSpatialGradient (fun z => η.val z ^ 2) z
    ∃ φ : ℕ → Analysis.smoothTestSubmodule U,
      Tendsto (fun m => eLpNorm ((φ m).val - ψ) 2 (volume.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun m => eLpNorm (testSpatialGradient (φ m).val - K) p.q (volume.restrict U))
        atTop (𝓝 0) ∧
      (∫ z in U, dv z * ψ z + inner ℝ (Jh z) (K z)) = 0 := by
  dsimp only
  let ζ : Space n × ℝ → ℝ := fun z => η.val z ^ 2
  let f : Space n × ℝ → ℝ := fun z => ζ z * v z
  let g : Space n × ℝ → HilbertVec n := fun z => ζ z • G z + v z • testSpatialGradient ζ z
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := η.property.1.pow 2
  have hcζ : HasCompactSupport ζ := by
    rw [show ζ = η.val * η.val from funext fun z => pow_two _]
    exact η.property.2.1.mul_left
  have he : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G := by
    refine ⟨hv2.aestronglyMeasurable, hv.1, ?_⟩
    intro D hD hc b t hbt hsub
    have hcyl : closure (spaceTimeCylinder D b t) = closure D ×ˢ Icc b t := by
      rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hbt.ne]
    exact hv.2 D hD b t hbt (hcyl.symm ▸ hc.prod isCompact_Icc) (hcyl.symm ▸ hsub)
  have hprod := he.smooth_mul ζ hζ hcζ
  have hsf : Function.support f ⊆ tsupport η.val := by
    intro z hz
    by_contra h
    have hz0 := image_eq_zero_of_notMem_tsupport h
    exact hz (by simp [f, ζ, hz0])
  have hsg : Function.support g ⊆ tsupport η.val := by
    intro z hz
    by_contra h
    have hz0 := image_eq_zero_of_notMem_tsupport h
    have hgζ : testSpatialGradient ζ z = 0 := by
      rw [show ζ = fun y => η.val y * η.val y by funext y; exact pow_two _]
      rw [Wiener.Resolutivity.testSpatialGradient_square η.val η.property.1 z, hz0]
      simp
    exact hz (by simp [g, ζ, hz0, hgζ])
  have hζTop : MemLp ζ ∞ (volume.restrict U) :=
    hζ.continuous.memLp_of_hasCompactSupport hcζ
  have hfR : MemLp f 2 (volume.restrict U) := by
    change MemLp (ζ * v) 2 (volume.restrict U)
    exact MemLp.mul (p := ∞) (q := 2) (r := 2) hζTop hv2
  have hf : MemLp f 2 volume :=
    Wiener.Resolutivity.memLp_of_compact_support η.property.2.1
      (hfR.mono_measure (Measure.restrict_mono η.property.2.2 le_rfl)) hsf
  obtain ⟨φ, hφf, hφg⟩ := Wiener.Resolutivity.exists_signed_spatial_test_approximation
    p hU η.property.2.1 η.property.2.2 (f := f) (g := g) hprod hsf hsg hf
  have hrestrict {ι : Type} [NormedAddCommGroup ι] {r : ℝ≥0∞} {F : ℕ → (Space n × ℝ) → ι}
      (h : Tendsto (fun j => eLpNorm (F j) r volume) atTop (𝓝 0)) :
      Tendsto (fun j => eLpNorm (F j) r (volume.restrict U)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hφfR : Tendsto (fun m => eLpNorm (fun z => (φ m).val z - f z) 2
      (volume.restrict U)) atTop (𝓝 0) := by
    exact hrestrict (ι := ℝ) (r := 2) (F := fun m z => (φ m).val z - f z) hφf
  have hφgR : Tendsto (fun m => eLpNorm (fun z => testSpatialGradient (φ m).val z - g z) p.q
      (volume.restrict U)) atTop (𝓝 0) := by
    exact hrestrict (ι := HilbertVec n) (r := p.q)
      (F := fun m z => testSpatialGradient (φ m).val z - g z) hφg
  have htest : (∫ z in U, dv z * f z + inner ℝ (J z) (g z)) = 0 :=
    Wiener.Resolutivity.compact_weak_test_ext p hU η.property.2.1 η.property.2.2
      hprod hsf hsg hf hdv hJ heq
  refine ⟨φ, ?_, ?_, htest⟩
  · exact hφfR
  · exact hφgR

theorem _root_.PParabolic.Coefficient.Internal.background_grouping
    {n : ℕ} (A : StructureOperator n) (z : Space n × ℝ) (a b ξ : HilbertVec n) :
    (A z (b+ξ) - A z b) - (A z (a+ξ) - A z a) =
      (A z (b+ξ) - A z (a+ξ)) - (A z b - A z a) := by
  abel

theorem _root_.PParabolic.Coefficient.Internal.increment_grouping
    {n : ℕ} (A : StructureOperator n) (a b ξ : Space n × ℝ → HilbertVec n)
    (z : Space n × ℝ) :
    Internal.shiftedFluxError A b a z (ξ z) =
      (A z (b z + ξ z) - A z (b z)) - (A z (a z + ξ z) - A z (a z)) := rfl

theorem _root_.PParabolic.Coefficient.Internal.vitali_finite_measure_lp
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) [IsFiniteMeasure μ] (r : ℝ≥0∞) (hr : 1 < r) (hrf : r ≠ ∞)
    (g : ℕ → α → E) (gLimit : α → E) (hui : UniformIntegrable g r μ)
    (hae : ∀ᵐ z ∂μ, Tendsto (fun j => g j z) atTop (𝓝 (gLimit z))) :
    MemLp gLimit r μ ∧ Tendsto (fun j : ℕ => eLpNorm (g j - gLimit) r μ) atTop (𝓝 0) := by
  have hg := hui.memLp_of_ae_tendsto hae (zero_lt_one.trans hr).ne'
  exact ⟨hg, tendsto_Lp_finite_of_tendsto_ae hr.le hrf hui.aestronglyMeasurable hg hui.unifIntegrable hae⟩

theorem _root_.PParabolic.Coefficient.Internal.signed_correction_sources
    {n : ℕ} (Q : Set (Space n × ℝ)) (S : Space n × ℝ → ℝ)
    (hS : MemLp S ∞ (volume.restrict Q)) :
    let h := 1 + (eLpNorm S ∞ (volume.restrict Q)).toReal
    let q := fun z => - S z - h
    (∀ᵐ z ∂(volume.restrict Q), q z ≤ -1) ∧ (∀ z, S z + h + q z = 0) := by
  dsimp only
  constructor
  · filter_upwards [enorm_ae_le_eLpNormEssSup S (volume.restrict Q)] with z hz
    rw [← eLpNorm_exponent_top hS.aestronglyMeasurable] at hz
    have hz' := ENNReal.toReal_mono hS.eLpNorm_ne_top hz
    rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hz'
    linarith only [neg_abs_le (S z), hz']
  · intro z
    ring

theorem _root_.PParabolic.Coefficient.Internal.signed_positive_correction
    {n : ℕ} (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (b : Space n × ℝ → HilbertVec n) (h : ℝ) (unext : Space n × ℝ → ℝ)
    (hneg : ∀ᵐ z ∂(volume.restrict U), -h*z.2 ≤ u z ∧ u z ≤ 0 ∧ unext z ≤ u z)
    (hsub : PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A (-b)) U u G
      (fun _ => -h)) :
    (∀ᵐ z ∂(volume.restrict U), 0 ≤ -u z ∧ -u z ≤ h*z.2 ∧ -u z ≤ -unext z) ∧
    PParabolic.Coefficient.IsWeakSubsolutionWith p (shiftedField A b) U (-u) (-G)
      (fun _ => h) ∧
    (PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A (-b)) U u G (fun _ => -h) →
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A b) U (-u) (-G) (fun _ => h)) := by
  have hpair (φ : Space n × ℝ → ℝ) :
      weakIntegrand (shiftedField A b) (-u) (-G) φ =ᵐ[volume.restrict U]
        -(weakIntegrand (shiftedField A (-b)) u G φ) := by
    filter_upwards [ae_mono (Measure.restrict_le_self (s := U))
      (IsPStructure.odd (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
    have hflux : shiftedField A b z (-G z) = -shiftedField A (-b) z (G z) := by
      change A z (b z + -G z) - A z (b z) = -(A z (-b z + G z) - A z (-b z))
      rw [show b z + -G z = -(-b z + G z) by abel, hz, hz]
      abel
    simp only [weakIntegrand, hflux, Pi.neg_apply, neg_neg, inner_neg_left]
    ring
  have hdata (hd : WeakData p (shiftedField A (-b)) U u G (fun _ => -h)) :
      WeakData p (shiftedField A b) U (-u) (-G) (fun _ => h) :=
    ⟨hd.isOpen, Equation.Internal.Comparison.localBochnerSobolev_neg hd.localBochnerSobolev,
      Equation.Internal.Comparison.coherentSpatialGradient_neg hd.coherent,
      fun φ => (hd.integrableTests φ).neg.congr (hpair φ.val).symm,
      by
        convert hd.source_memLp.neg using 1
        ext z
        exact (neg_neg h).symm⟩
  refine ⟨?_, ⟨hdata hsub.1, ?_⟩, ?_⟩
  · filter_upwards [hneg] with z hz
    exact ⟨neg_nonneg.mpr hz.2.1, (neg_le_neg hz.1).trans_eq (by ring), neg_le_neg hz.2.2⟩
  · intro φ hφ
    rw [integral_congr_ae (hpair φ.val)]
    simp only [Pi.neg_apply, integral_neg]
    simpa only [neg_mul, integral_neg, neg_neg] using neg_le_neg (hsub.2 φ hφ)
  · intro hsol
    refine ⟨hdata hsol.1, ?_⟩
    intro φ
    rw [integral_congr_ae (hpair φ.val)]
    simp only [Pi.neg_apply, integral_neg]
    simpa only [neg_mul, integral_neg, neg_neg] using congrArg Neg.neg (hsol.2 φ)

private theorem raw_energy_add
    {n : ℕ} {p : Exponent} {U : Set (Space n × ℝ)}
    {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (hu : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u Gu)
    (hv : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v Gv) :
    Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (u + v) (Gu + Gv) := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, ?_⟩
  intro D hD hc b t hbt hsub
  exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_raw hD
    (hc.isBounded.subset subset_closure)
    (hu.2.2 D hD hc b t hbt hsub) (hv.2.2 D hD hc b t hbt hsub)

private theorem signed_competitor_test
    {n : ℕ} {p : Exponent} {A : StructureOperator n} {U : Set (Space n × ℝ)}
    {F H w : Space n × ℝ → ℝ} {GF GH Gw : Space n × ℝ → HilbertVec n}
    {S q : Space n × ℝ → ℝ} {h : ℝ}
    (hbal : ∀ᵐ z ∂(volume.restrict U), S z + h + q z = 0)
    (hF : WeakData p A U F GF S)
    (hH : WeakData p (shiftedField A GF) U H GH (fun _ => h))
    (hw : WeakData p (shiftedField A (GF + GH)) U w Gw q)
    (φ : Analysis.smoothTestSubmodule U) :
    (∫ z in U, weakIntegrand A (F + H + w) (GF + GH + Gw) φ z) =
      ((∫ z in U, weakIntegrand A F GF φ z) - (∫ z in U, S z * φ.val z)) +
      ((∫ z in U, weakIntegrand (shiftedField A GF) H GH φ z) - (∫ z in U, h * φ.val z)) +
      ((∫ z in U, weakIntegrand (shiftedField A (GF + GH)) w Gw φ z) -
        (∫ z in U, q z * φ.val z)) := by
  have hflux : weakIntegrand A (F + H + w) (GF + GH + Gw) φ =
      weakIntegrand A F GF φ + weakIntegrand (shiftedField A GF) H GH φ +
        weakIntegrand (shiftedField A (GF + GH)) w Gw φ := by
    funext z
    simp only [weakIntegrand, shiftedField, Pi.add_apply, inner_sub_left]
    ring
  have htest :
      (∫ z in U, weakIntegrand A (F + H + w) (GF + GH + Gw) φ z) =
        (∫ z in U, weakIntegrand A F GF φ z) +
        (∫ z in U, weakIntegrand (shiftedField A GF) H GH φ z) +
        (∫ z in U, weakIntegrand (shiftedField A (GF + GH)) w Gw φ z) := by
    rw [hflux]
    exact (integral_add ((hF.integrableTests φ).add (hH.integrableTests φ))
      (hw.integrableTests φ)).trans (congrArg (· + _) (integral_add
      (hF.integrableTests φ) (hH.integrableTests φ)))
  have hSi := integrable_source_mul_test hF.source_memLp φ
  have hhi := integrable_source_mul_test hH.source_memLp φ
  have hqi := integrable_source_mul_test hw.source_memLp φ
  have hsource : (∫ z in U, S z * φ.val z) + (∫ z in U, h * φ.val z) +
      (∫ z in U, q z * φ.val z) = 0 := by
    rw [← integral_add hSi hhi,
      ← integral_add (f := fun z => S z * φ.val z + h * φ.val z) (hSi.add hhi) hqi]
    calc
      _ = ∫ z in U, (S z + h + q z) * φ.val z := by
        simp only [add_mul]
      _ = ∫ _ in U, (0 : ℝ) :=
        integral_congr_ae (hbal.mono fun z hz => (congrArg (· * φ.val z) hz).trans (zero_mul _))
      _ = 0 := integral_zero _ _
  rw [htest]
  linarith only [hsource]

/-- The upper competitor has nonnegative residual after cancellation of the sources. -/
theorem _root_.PParabolic.Coefficient.Internal.signed_competitor_super
    {n : ℕ} (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] (U : Set (Space n × ℝ))
    (F H w : Space n × ℝ → ℝ) (GF GH Gw : Space n × ℝ → HilbertVec n)
    (S q : Space n × ℝ → ℝ) (h : ℝ) (hbal : ∀ᵐ z ∂(volume.restrict U), S z + h + q z = 0)
    (hF : PParabolic.Coefficient.IsWeakSolutionWith p A U F GF S)
    (hH : PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A GF) U H GH (fun _ => h))
    (hw : PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A (GF + GH)) U w Gw q) :
    PParabolic.Coefficient.IsWeakSupersolutionWith p A U (F + H + w) (GF + GH + Gw) := by
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hF.1.isOpen
    (raw_energy_add (raw_energy_add hF.1.rawEnergy hH.1.rawEnergy) hw.1.rawEnergy) MemLp.zero, ?_⟩
  intro φ hφ
  rw [signed_competitor_test hbal hF.1 hH.1 hw.1 φ, hF.2 φ, hH.2 φ]
  simpa only [Pi.zero_apply, zero_mul, integral_zero, sub_self, zero_add] using
    sub_nonneg.mpr (hw.2 φ hφ)

/-- The lower competitor has nonpositive residual after cancellation of the sources. -/
theorem _root_.PParabolic.Coefficient.Internal.signed_competitor_sub
    {n : ℕ} (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] (U : Set (Space n × ℝ))
    (F H w : Space n × ℝ → ℝ) (GF GH Gw : Space n × ℝ → HilbertVec n)
    (S q : Space n × ℝ → ℝ) (h : ℝ) (hbal : ∀ᵐ z ∂(volume.restrict U), S z + h + q z = 0)
    (hF : PParabolic.Coefficient.IsWeakSolutionWith p A U F GF S)
    (hH : PParabolic.Coefficient.IsWeakSubsolutionWith p (shiftedField A GF) U H GH (fun _ => h))
    (hw : PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A (GF + GH)) U w Gw q) :
    PParabolic.Coefficient.IsWeakSubsolutionWith p A U (F + H + w) (GF + GH + Gw) := by
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hF.1.isOpen
    (raw_energy_add (raw_energy_add hF.1.rawEnergy hH.1.rawEnergy) hw.1.rawEnergy) MemLp.zero, ?_⟩
  intro φ hφ
  rw [signed_competitor_test hbal hF.1 hH.1 hw.1 φ, hF.2 φ, hw.2 φ]
  simpa only [Pi.zero_apply, zero_mul, integral_zero, sub_self, zero_add, add_zero] using
    sub_nonpos.mpr (hH.2 φ hφ)

theorem _root_.PParabolic.Coefficient.Internal.sobolev_gradient_on_zero_set
    {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hG : HasCoherentSpatialGradient p U u G) :
    ∀ᵐ z ∂(volume.restrict U), u z = 0 → G z = 0 := Equation.LocalEnergy.Weak.ae_coherent_gradient_eq_zero_on_level hU hG 0

set_option linter.unusedVariables false in
/-- Compact-local gradient convergence yields a single ambient a.e. subsequence by the zero-set and
diagonal argument in the proof of `thm:coefficient-resolutivity` (forthcoming revision of
arXiv:2610.26466). -/
theorem _root_.PParabolic.Coefficient.Internal.global_gradient_upgrade
    {n : ℕ} (p : Exponent) (Q : Set (Space n × ℝ)) (Θ : PerronDomain n)
    (hsub : Θ.carrier ⊆ Q) (hQ : IsOpen Q)
    (u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n)
    (v : Space n × ℝ → ℝ) (Gv : Space n × ℝ → HilbertVec n)
    (hu : ∀ j, HasCoherentSpatialGradient p Q (u j) (G j))
    (hv : HasCoherentSpatialGradient p Q v Gv)
    (hzero : ∀ j, ∀ᵐ z ∂volume.restrict (Q \ Θ.carrier), (u j) z = 0)
    (hvzero : ∀ᵐ z ∂volume.restrict (Q \ Θ.carrier), v z = 0)
    (hb : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict Q) ≤ C)
    (hloc : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
      TendstoInMeasure (volume.restrict K) G atTop Gv) :
    (∀ j, ∀ᵐ z ∂volume.restrict (Q \ Θ.carrier), (G j) z = 0) ∧
    (∀ᵐ z ∂volume.restrict (Q \ Θ.carrier), Gv z = 0) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ z ∂(volume.restrict Q), Tendsto (fun j => G (σ j) z) atTop (𝓝 (Gv z)) := by
  have zeroGradient (w : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n)
      (hw : HasCoherentSpatialGradient p Q w J)
      (h0 : ∀ᵐ z ∂volume.restrict (Q \ Θ.carrier), w z = 0) :
      ∀ᵐ z ∂volume.restrict (Q \ Θ.carrier), J z = 0 := by
    have h := ae_restrict_of_ae_restrict_of_subset (s := Q \ Θ.carrier) sdiff_subset
      (sobolev_gradient_on_zero_set p Q hQ w J hw)
    filter_upwards [h, h0] with z hz hz0 using hz hz0
  have hGzero := fun j => zeroGradient (u j) (G j) (hu j) (hzero j)
  have hGvzero := zeroGradient v Gv hv hvzero
  refine ⟨hGzero, hGvzero, ?_⟩
  obtain ⟨K, hKcompact, hKsub, hKmono, hKexhaust⟩ :=
    Regularity.Internal.Resolutivity.exists_compact_exhaustion Θ.carrier Θ.isOpen
  let δ (j : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ j
  let B (j i : ℕ) := {z | δ j ≤ edist (G i z) (Gv z)} ∩ K j
  have hsmall (j : ℕ) : ∃ N, ∀ i ≥ N, volume (B j i) ≤ δ j := by
    obtain ⟨N, hN⟩ := ExistsSeqTendstoAe.exists_nat_measure_lt_two_inv
      (hloc (K j) (hKcompact j) (hKsub j)) j
    refine ⟨N, fun i hi => ?_⟩
    simpa only [Measure.restrict_apply' (hKcompact j).measurableSet, B, δ] using hN i hi
  obtain ⟨σ, hσ, hσsmall⟩ := extraction_forall_of_eventually' hsmall
  have hsum : (∑' j, volume (B j (σ j))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hσsmall)
    simpa only [δ, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      using ENNReal.ofNat_ne_top (n := 2)
  have hδ : Tendsto δ atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  have hinside : ∀ᵐ z ∂volume.restrict Θ.carrier,
      Tendsto (fun j => G (σ j) z) atTop (𝓝 (Gv z)) := by
    filter_upwards [ae_restrict_of_ae (ae_eventually_notMem hsum),
      ae_restrict_mem Θ.isOpen.measurableSet] with z havoid hz
    have hsingleton : {z} ⊆ Θ.carrier := singleton_subset_iff.mpr hz
    obtain ⟨m, hm⟩ := hKexhaust {z} isCompact_singleton hsingleton
    have hmem : ∀ᶠ j in atTop, z ∈ K j := (eventually_ge_atTop m).mono
      fun _ hj => hKmono hj (interior_subset (hm (mem_singleton z)))
    refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [havoid, hmem, hδ.eventually_lt_const hε] with j hj hjK hjδ
    exact (lt_of_not_ge fun h => hj ⟨h, hjK⟩).trans hjδ
  have houtside : ∀ᵐ z ∂volume.restrict (Q \ Θ.carrier),
      Tendsto (fun j => G (σ j) z) atTop (𝓝 (Gv z)) := by
    filter_upwards [ae_all_iff.mpr hGzero, hGvzero] with z hz hzv
    simpa only [hz, hzv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : HilbertVec n)) atTop (𝓝 0))
  refine ⟨σ, hσ, ?_⟩
  rw [← union_sdiff_cancel hsub]
  exact (ae_restrict_union_iff _ _ _).mpr ⟨hinside, houtside⟩

/-- Adding a fixed `Lᵖ` field preserves the ambient a.e. subsequence and gives a uniform
`Lᵖ` bound for the backgrounds, as in `eq:r-background-ae`. -/
theorem _root_.PParabolic.Coefficient.Internal.background_gradient_ae
    {n : ℕ} (p : Exponent) (Q : Set (Space n × ℝ)) (Θ : PerronDomain n)
    (hsub : Θ.carrier ⊆ Q) (hQ : IsOpen Q)
    (u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n)
    (v : Space n × ℝ → ℝ) (Gv F : Space n × ℝ → HilbertVec n)
    (hF : MemLp F p.q (volume.restrict Q))
    (hu : ∀ j, HasCoherentSpatialGradient p Q (u j) (G j))
    (hv : HasCoherentSpatialGradient p Q v Gv)
    (hzero : ∀ j, ∀ᵐ z ∂volume.restrict (Q \ Θ.carrier), (u j) z = 0)
    (hvzero : ∀ᵐ z ∂volume.restrict (Q \ Θ.carrier), v z = 0)
    (hb : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict Q) ≤ C)
    (hloc : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
      TendstoInMeasure (volume.restrict K) G atTop Gv) :
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm ((fun j => F + G j) j) p.q (volume.restrict Q) ≤ C) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ z ∂(volume.restrict Q),
        Tendsto (fun j => (fun j => F + G j) (σ j) z) atTop (𝓝 ((F + Gv) z)) := by
  obtain ⟨_, _, σ, hσ, hσae⟩ :=
    global_gradient_upgrade p Q Θ hsub hQ u G v Gv hu hv hzero hvzero hb hloc
  obtain ⟨C, hC, hGC⟩ := hb
  refine ⟨⟨eLpNorm F p.q (volume.restrict Q) + C, ENNReal.add_lt_top.mpr ⟨hF.eLpNorm_lt_top, hC⟩, ?_⟩,
    σ, hσ, ?_⟩
  · intro j
    exact (eLpNorm_add_le p.q_one_lt.le).trans
      (add_le_add le_rfl (hGC j))
  · filter_upwards [hσae] with z hz
    exact tendsto_const_nhds.add hz

/-- The fixed-background increments retain their uniform bound and have an ambient a.e.
subsequence, as in `eq:r-w-ae`. -/
theorem _root_.PParabolic.Coefficient.Internal.increment_gradient_ae
    {n : ℕ} (p : Exponent) (Q : Set (Space n × ℝ)) (Θ : PerronDomain n)
    (hsub : Θ.carrier ⊆ Q) (hQ : IsOpen Q)
    (u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n)
    (v : Space n × ℝ → ℝ) (Gv : Space n × ℝ → HilbertVec n)
    (hu : ∀ j, HasCoherentSpatialGradient p Q (u j) (G j))
    (hv : HasCoherentSpatialGradient p Q v Gv)
    (hzero : ∀ j, ∀ᵐ z ∂volume.restrict (Q \ Θ.carrier), (u j) z = 0)
    (hvzero : ∀ᵐ z ∂volume.restrict (Q \ Θ.carrier), v z = 0)
    (hb : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict Q) ≤ C)
    (hloc : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
      TendstoInMeasure (volume.restrict K) G atTop Gv) :
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict Q) ≤ C) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ z ∂(volume.restrict Q), Tendsto (fun j => G (σ j) z) atTop (𝓝 (Gv z)) :=
  ⟨hb, (global_gradient_upgrade p Q Θ hsub hQ u G v Gv hu hv hzero hvzero hb hloc).2.2⟩

theorem _root_.PParabolic.Coefficient.Internal.competitor_collar
    {n : ℕ} (Θ : PerronDomain n) (F H w Hj wj : Space n × ℝ → ℝ)
    (hF : ∃ O : Set (Space n × ℝ), IsOpen O ∧ frontier Θ.carrier ⊆ O ∧ ContinuousOn F O)
    (hH : ∀ᵐ z ∂(volume.restrict Θ.carrier), 0 ≤ H z)
    (hwj : ∀ᵐ z ∂(volume.restrict Θ.carrier), wj z ≤ 0)
    (K₁ K₂ : Set (Space n × ℝ)) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsub₁ : K₁ ⊆ Θ.carrier) (hsub₂ : K₂ ⊆ Θ.carrier)
    (hw : ∀ᵐ z ∂(volume.restrict (Θ.carrier \ K₁)), w z = 0)
    (hHj : ∀ᵐ z ∂(volume.restrict (Θ.carrier \ K₂)), Hj z = 0) :
    ∃ O : Set (Space n × ℝ), IsOpen O ∧ frontier Θ.carrier ⊆ O ∧
      ∀ᵐ z ∂(volume.restrict (O ∩ Θ.carrier)), F z ≤ (F+H+w) z ∧ (F+Hj+wj) z ≤ F z := by
  obtain ⟨V, hVo, hfront, _⟩ := hF
  let O := V \ (K₁ ∪ K₂)
  have hO₁ : O ∩ Θ.carrier ⊆ Θ.carrier \ K₁ :=
    fun z hz => ⟨hz.2, fun hk => hz.1.2 (Or.inl hk)⟩
  have hO₂ : O ∩ Θ.carrier ⊆ Θ.carrier \ K₂ :=
    fun z hz => ⟨hz.2, fun hk => hz.1.2 (Or.inr hk)⟩
  refine ⟨O, hVo.sdiff (hK₁.union hK₂).isClosed, ?_, ?_⟩
  · intro z hz
    refine ⟨hfront hz, fun hk => ?_⟩
    have hz' := hz
    rw [Θ.isOpen.frontier_eq] at hz'
    exact hz'.2 (hk.elim (fun h => hsub₁ h) (fun h => hsub₂ h))
  · have hμ : volume.restrict (O ∩ Θ.carrier) ≤ volume.restrict Θ.carrier :=
      Measure.restrict_mono inter_subset_right le_rfl
    filter_upwards [ae_mono hμ hH, ae_mono hμ hwj,
      ae_mono (Measure.restrict_mono hO₁ le_rfl) hw,
      ae_mono (Measure.restrict_mono hO₂ le_rfl) hHj] with z hHz hwjz hwz hHjz
    simp only [Pi.add_apply, hwz, hHjz, add_zero]
    exact ⟨le_add_of_nonneg_right hHz, add_le_of_nonpos_right hwjz⟩

theorem _root_.PParabolic.Coefficient.Internal.common_ae_competitor_limit
    {n : ℕ} (Q : Set (Space n × ℝ)) (Θ : PerronDomain n) (hsub : Θ.carrier ⊆ Q)
    (F H w : Space n × ℝ → ℝ) (Hj wm wj : ℕ → Space n × ℝ → ℝ)
    (U V : ℕ → Space n × ℝ → EReal)
    (hH : ∀ᵐ z ∂(volume.restrict Q), Tendsto (fun j => Hj j z) atTop (𝓝 (H z)))
    (hw : ∀ᵐ z ∂(volume.restrict Q), Tendsto (fun j => wm j z) atTop (𝓝 (w z)))
    (hwLp : MemLp w 2 (volume.restrict Q)) (hwjLp : ∀ j, MemLp (wj j) 2 (volume.restrict Q))
    (hwj : Tendsto (fun j : ℕ => eLpNorm (wj j - w) 2 (volume.restrict Q)) atTop (𝓝 0))
    (hU : ∀ m, ∀ᵐ z ∂(volume.restrict Θ.carrier), U m z = ((F+H+wm m) z : EReal))
    (hV : ∀ j, ∀ᵐ z ∂(volume.restrict Θ.carrier), V j z = ((F+Hj j+wj j) z : EReal)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ z ∂(volume.restrict Θ.carrier),
      Tendsto (fun m => U m z) atTop (𝓝 (((F+H+w) z : ℝ) : EReal)) ∧
      Tendsto (fun j => V (σ j) z) atTop (𝓝 (((F+H+w) z : ℝ) : EReal)) := by
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hwj
  obtain ⟨σ, hσ, hσw⟩ := hmeasure.exists_seq_tendsto_ae
  have hμ : volume.restrict Θ.carrier ≤ volume.restrict Q :=
    Measure.restrict_mono hsub le_rfl
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [ae_mono hμ hH, ae_mono hμ hw, ae_mono hμ hσw,
    ae_all_iff.mpr hU, ae_all_iff.mpr hV] with z hHz hwz hσwz hUz hVz
  have hFz : Tendsto (fun _ : ℕ => F z) atTop (𝓝 (F z)) := tendsto_const_nhds
  constructor
  · simp_rw [hUz, Pi.add_apply]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp
      (tendsto_const_nhds.add hwz)
  · simp_rw [hVz, Pi.add_apply]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp
      ((hFz.add (hHz.comp hσ.tendsto_atTop)).add hσwz)

private theorem time_convolution_real {n : ℕ} (U : Set (Space n × ℝ)) (κ : ℝ → ℝ)
    (d : Space n × ℝ → ℝ) (h : ℝ) :
    timeConvolution U κ d h = fun z =>
      ∫ s : ℝ, (h⁻¹ * κ (s/h)) * (U.indicator d) (z.1,z.2-s) := by
  funext z
  simp only [timeConvolution, smul_eq_mul]

private theorem zero_dimensional_time_test
    (p : Exponent) {U C C' : Set (Space 0 × ℝ)} (hC : IsCompact C)
    (hC' : IsCompact C') (hC'U : C' ⊆ U) {h₀ h : ℝ} (hh : h ∈ Ioo 0 h₀)
    (hroom : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h₀ → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hκc : HasCompactSupport κ)
    (hκs : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ x, 0 ≤ κ x) (hκi : ∫ t, κ t = 1)
    {d : Space 0 × ℝ → ℝ} {J : Space 0 × ℝ → HilbertVec 0}
    (hd₂ : MemLp d 2 (volume.restrict C')) (hdp : MemLp d p.q (volume.restrict C'))
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (heq : ∀ φ : Analysis.smoothTestSubmodule U,
      (∫ z in U, -d z * testTimeDerivative φ.val z + inner ℝ (J z) (testSpatialGradient φ.val z)) = 0)
    (η : Analysis.smoothTestSubmodule (interior C))
    (hvh : MemLp (timeConvolution U κ d h) 2 (volume.restrict C))
    (hJh : MemLp (timeConvolution U κ J h) p.dual.q (volume.restrict C)) :
    let dh := fun z : Space 0 × ℝ =>
      ∫ s : ℝ, (h⁻¹)^2 * deriv κ (s/h) * (U.indicator d) (z.1,z.2-s)
    MemLp dh 2 (volume.restrict C) →
      (∫ z in C, dh z * (η.val z ^ 2 * timeConvolution U κ d h z)) = 0 ∧
      (∫ z in C, η.val z * testTimeDerivative η.val z * (timeConvolution U κ d h z)^2) = 0 := by
  intro dh hdh
  have hvec (x : HilbertVec 0) : x = 0 := Subsingleton.elim _ _
  have htests (φ : Analysis.smoothTestSubmodule (interior C)) :
      (∫ z in C, φ.val z * dh z) = 0 := by
    have htest := Wiener.Resolutivity.local_convolved_test_derivative_form p hC hC' hC'U
      hroom hκ hκc hκs hκn hκi hd₂ hdp hJ heq hh φ
      (by simpa only [time_convolution_real] using hvh) hJh hdh
    simpa only [hvec (testSpatialGradient φ.val _), inner_zero_right, add_zero, dh,
      mul_comm (φ.val _)] using htest
  let _ : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hdh0 : ∀ᵐ z ∂volume.restrict C, z ∈ interior C → dh z = 0 := by
    apply isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hdh.integrable (by norm_num)).locallyIntegrable.locallyIntegrableOn _)
    intro φ hφ hcφ hsφ
    simpa only [smul_eq_mul] using htests ⟨φ, hφ, hcφ, hsφ⟩
  have hη0 {z : Space 0 × ℝ} (hz : z ∉ interior C) : η.val z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hz (η.property.2.2 hm))
  have hprod : (∫ z in C, dh z * (η.val z ^ 2 * timeConvolution U κ d h z)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hdh0] with z hz
    by_cases hm : z ∈ interior C
    · simp [hz hm]
    · simp [hη0 hm]
  refine ⟨hprod, ?_⟩
  let v := timeConvolution C' κ d h
  let D := fun z : Space 0 × ℝ =>
    ∫ s : ℝ, (h⁻¹)^2 * deriv κ (s/h) * (C'.indicator d) (z.1,z.2-s)
  have hvC {z} (hz : z ∈ C) : v z = timeConvolution U κ d h z :=
    Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hroom
      (Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hκs) d hz
  have hDC {z} (hz : z ∈ C) : D z = dh z := by
    simpa only [D, dh, smul_eq_mul] using
      Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hroom
        (Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hκs hh.1) d hz
  have htime := Wiener.Resolutivity.global_l2_time_convolution_square_by_parts
    ((memLp_indicator_iff_restrict hC'.measurableSet.nullMeasurableSet).mpr hd₂)
    hκ hκc hh.1 hκn hκi η.val η.property.1 η.property.2.1
  change (∫ z, η.val z ^ 2 * v z * D z) = -∫ z, η.val z * testTimeDerivative η.val z * (v z)^2 at htime
  have hleft : (∫ z, η.val z ^ 2 * v z * D z) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) (by
      intro z hz
      simp [hη0 (fun hm => hz (interior_subset hm))])]
    calc
      _ = ∫ z in C, dh z * (η.val z ^ 2 * timeConvolution U κ d h z) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
        rw [hvC hz, hDC hz, mul_comm]
      _ = 0 := hprod
  rw [hleft, eq_comm, neg_eq_zero] at htime
  calc
    _ = ∫ z in C, η.val z * testTimeDerivative η.val z * (v z)^2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
      rw [hvC hz]
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) (by
      intro z hz
      simp [hη0 (fun hm => hz (interior_subset hm))])).trans htime

private theorem shifted_solution_difference_test
    {n : ℕ} {p : Exponent} {A : StructureOperator n} {U : Set (Space n × ℝ)}
    {v w : Space n × ℝ → ℝ} {Gv Gw b : Space n × ℝ → HilbertVec n}
    {q : Space n × ℝ → ℝ}
    (hv : Coefficient.IsWeakSolutionWith p (shiftedField A b) U v Gv q)
    (hw : Coefficient.IsWeakSolutionWith p (shiftedField A b) U w Gw q)
    (φ : Analysis.smoothTestSubmodule U) :
    (∫ z in U, -(v - w) z * testTimeDerivative φ.val z +
      inner ℝ (A z (b z + Gv z) - A z (b z + Gw z)) (testSpatialGradient φ.val z)) = 0 := by
  have hsub := integral_sub (hv.1.integrableTests φ) (hw.1.integrableTests φ)
  rw [hv.2 φ, hw.2 φ, sub_self] at hsub
  refine (integral_congr_ae (g := fun z => weakIntegrand (shiftedField A b) v Gv φ.val z -
    weakIntegrand (shiftedField A b) w Gw φ.val z) ?_).trans hsub
  filter_upwards [] with z
  simp only [weakIntegrand, shiftedField, Pi.sub_apply, inner_sub_left]
  ring

theorem _root_.PParabolic.Coefficient.Internal.structural_time_test
    {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (C C' : Set (Space n × ℝ)) (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) (h₀ : ℝ) (hpos : 0 < h₀)
    (hroom : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h₀ → (z.1,z.2-t) ∈ C')
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hκc : HasCompactSupport κ)
    (hκs : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ x, 0 ≤ κ x) (hκi : ∫ t, κ t = 1)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (v w : Space n × ℝ → ℝ) (Gv Gw b : Space n × ℝ → HilbertVec n)
    (q : Space n × ℝ → ℝ)
    (hv : Coefficient.IsWeakSolutionWith p (shiftedField A b) U v Gv q)
    (hw : Coefficient.IsWeakSolutionWith p (shiftedField A b) U w Gw q)
    (hd₂ : MemLp (v - w) 2 (volume.restrict C'))
    (hJ : MemLp (fun z => A z (b z + Gv z) - A z (b z + Gw z))
      p.dual.q (volume.restrict C')) (η : Analysis.smoothTestSubmodule (interior C)) :
    let d := v - w
    let g := Gv - Gw
    let J := fun z => A z (b z + Gv z) - A z (b z + Gw z)
    (∀ h ∈ Ioo 0 h₀,
      let vh := timeConvolution U κ d h
      let gh := timeConvolution U κ g h
      let Jh := timeConvolution U κ J h
      let dh := fun z : Space n × ℝ =>
        ∫ s : ℝ, (h⁻¹)^2 * deriv κ (s/h) * (U.indicator d) (z.1,z.2-s)
      (∫ z in C, dh z * (fun z => η.val z ^ 2 * vh z) z + inner ℝ (Jh z)
        ((fun z => η.val z ^ 2 • gh z +
          vh z • testSpatialGradient (fun z => η.val z ^ 2) z) z)) = 0 ∧
      (∫ z in C, η.val z^2 * inner ℝ (Jh z) (gh z)) =
        (∫ z in C, η.val z * testTimeDerivative η.val z * (vh z)^2) -
          2 * ∫ z in C, η.val z * vh z * inner ℝ (Jh z) (testSpatialGradient η.val z)) ∧
    Tendsto (fun h => eLpNorm (timeConvolution U κ d h - d) 2 (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (timeConvolution U κ d h - d) p.q (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (timeConvolution U κ g h - g) p.q (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (timeConvolution U κ J h - J) p.dual.q (volume.restrict C)) (𝓝[>] 0) (𝓝 0) := by
  intro d g J
  have hE : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U d g :=
    hv.1.rawEnergy.sub hw.1.rawEnergy
  obtain ⟨hdp, hgp⟩ := hE.memLp_compact hU hC' hC'U
  have heq : ∀ φ : Analysis.smoothTestSubmodule U,
      (∫ z in U, -d z * testTimeDerivative φ.val z +
        inner ℝ (J z) (testSpatialGradient φ.val z)) = 0 :=
    shifted_solution_difference_test hv hw
  have hconv := Regularity.Internal.Resolutivity.local_mollifier_convergence p hC hC' hCC'
    hC'U hpos hroom hκ hκc hκs hκn hκi hd₂ hdp hgp (show MemLp J p.dual.q _ from hJ)
  rcases hconv with ⟨hper, hL2, hLp, hgLp, hJLp⟩
  refine ⟨?_, ?_, ?_, hgLp, hJLp⟩
  · intro h hh
    by_cases hn : 1 ≤ n
    · have hstep := Regularity.Internal.Resolutivity.mollified_product_test_step p hn hU
        hC hC' hCC' hC'U hpos hroom hκ hκc hκs hκn hκi hE hd₂ hJ heq η hh
      rcases hstep with ⟨_, _, _, _, _, _, _, _, _, hproduct, _, hformula⟩
      exact ⟨by simpa only [timeConvolution, smul_eq_mul, pow_two] using hproduct,
        by simpa only [timeConvolution, smul_eq_mul, pow_two] using hformula⟩
    · have hn₀ : n = 0 := by omega
      subst n
      obtain ⟨hvh, _, _, hJh, hdh, _⟩ := hper h hh
      obtain ⟨hprod, htime⟩ := zero_dimensional_time_test p hC hC' hC'U hh hroom hκ hκc
        hκs hκn hκi hd₂ hdp hJ heq η
        (by simpa only [time_convolution_real] using hvh) hJh hdh
      dsimp only
      have hJh0 (z : Space 0 × ℝ) : timeConvolution U κ J h z = 0 := Subsingleton.elim _ _
      simp only [hJh0, inner_zero_left, add_zero, mul_zero, integral_zero, sub_zero]
      exact ⟨hprod, htime.symm⟩
  · change Tendsto (fun h => eLpNorm (fun z => timeConvolution U κ d h z - d z)
      2 (volume.restrict C)) (𝓝[>] 0) (𝓝 0)
    simpa only [time_convolution_real] using hL2
  · change Tendsto (fun h => eLpNorm (fun z => timeConvolution U κ d h z - d z)
      p.q (volume.restrict C)) (𝓝[>] 0) (𝓝 0)
    simpa only [time_convolution_real] using hLp

theorem _root_.PParabolic.Coefficient.Internal.structural_local_test
    {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] (U : Set (Space n × ℝ)) (v w : Space n × ℝ → ℝ)
    (Gv Gw b : Space n × ℝ → HilbertVec n) (q : Space n × ℝ → ℝ)
    (hv : Coefficient.IsWeakSolutionWith p (shiftedField A b) U v Gv q)
    (hw : Coefficient.IsWeakSolutionWith p (shiftedField A b) U w Gw q)
    (hd₂ : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
      MemLp (v - w) 2 (volume.restrict K))
    (hJ : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
      MemLp (fun z => A z (b z + Gv z) - A z (b z + Gw z)) p.dual.q (volume.restrict K))
    (η : Analysis.smoothTestSubmodule U) :
    let d := v - w
    let G := Gv - Gw
    let J := fun z => A z (b z + Gv z) - A z (b z + Gw z)
    (∫ z in U, η.val z ^ 2 * inner ℝ (J z) (G z)) =
      (∫ z in U, η.val z * testTimeDerivative η.val z * (d z) ^ 2) -
        2 * ∫ z in U, η.val z * d z * inner ℝ (J z) (testSpatialGradient η.val z) := by
  intro d G J
  obtain ⟨_, _, C, C', κ, h₀, _, _, _, _, _, _, hηC, hC, hCC', hC', hC'U,
    hκ, hκc, hκs, hκn, hκi, hpos, hroom, _⟩ :=
    Regularity.Internal.LocalEnergy.Weak.exists_difference_convolution_geometry
      hv.1.isOpen η.property.2.1 η.property.2.2
  let ηC : Analysis.smoothTestSubmodule (interior C) :=
    ⟨η.val, η.property.1, η.property.2.1, hηC⟩
  have hE : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U d G :=
    hv.1.rawEnergy.sub hw.1.rawEnergy
  have hJC' : MemLp J p.dual.q (volume.restrict C') := hJ C' hC' hC'U
  have hlocal := (Regularity.Internal.Resolutivity.mollifier_limit_product_identity p hn
    hv.1.isOpen hC hC' (hCC'.trans interior_subset) hC'U hpos hroom hκ hκc hκs hκn hκi
    hE (hd₂ C' hC' hC'U) hJC' (shifted_solution_difference_test hv hw) ηC).2
  have hrestrict (F : Space n × ℝ → ℝ) (hF : ∀ z, η.val z = 0 → F z = 0) :
      (∫ z in C, F z) = ∫ z in U, F z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      hF z (image_eq_zero_of_notMem_tsupport fun hs => hz (interior_subset (hηC hs)))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
        hF z (image_eq_zero_of_notMem_tsupport fun hs => hz (η.property.2.2 hs)))]
  rw [← hrestrict (fun z => η.val z ^ 2 * inner ℝ (J z) (G z))
        (fun z hz => by simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]),
      ← hrestrict (fun z => η.val z * testTimeDerivative η.val z * (d z) ^ 2)
        (fun z hz => by simp only [hz, zero_mul]),
      ← hrestrict (fun z => η.val z * d z * inner ℝ (J z) (testSpatialGradient η.val z))
        (fun z hz => by simp only [hz, zero_mul])]
  exact hlocal

theorem _root_.PParabolic.Coefficient.Internal.fixed_background_limit
    {n : ℕ} (p : Exponent) (A : StructureOperator n) (Q : Set (Space n × ℝ))
    [IsFiniteMeasure (volume.restrict Q)] (a : Space n × ℝ → HilbertVec n)
    (b : ℕ → Space n × ℝ → HilbertVec n) (ξ : Space n × ℝ → HilbertVec n)
    (ξm : ℕ → Space n × ℝ → HilbertVec n) (j : ℕ)
    (hui : UniformIntegrable (fun m z => Internal.shiftedFluxError A (b j) a z (ξm m z))
      p.dual.q (volume.restrict Q))
    (hae : ∀ᵐ z ∂(volume.restrict Q),
      Tendsto (fun m => Internal.shiftedFluxError A (b j) a z (ξm m z)) atTop
        (𝓝 (Internal.shiftedFluxError A (b j) a z (ξ z)))) :
    Tendsto (fun m : ℕ => eLpNorm ((fun z => Internal.shiftedFluxError A (b j) a z (ξm m z)) -
      (fun z => Internal.shiftedFluxError A (b j) a z (ξ z))) p.dual.q (volume.restrict Q))
      atTop (𝓝 0) :=
  (vitali_finite_measure_lp (volume.restrict Q) p.dual.q p.dual.q_one_lt
    p.dual.q_lt_top.ne _ _ hui hae).2

theorem _root_.PParabolic.Coefficient.Internal.fixed_increment_limit
    {n : ℕ} (p : Exponent) (A : StructureOperator n) (Q : Set (Space n × ℝ))
    [IsFiniteMeasure (volume.restrict Q)] (a : Space n × ℝ → HilbertVec n)
    (b : ℕ → Space n × ℝ → HilbertVec n) (ξ : Space n × ℝ → HilbertVec n)
    (hui : UniformIntegrable (fun j z => Internal.shiftedFluxError A (b j) a z (ξ z))
      p.dual.q (volume.restrict Q))
    (hae : ∀ᵐ z ∂(volume.restrict Q),
      Tendsto (fun j => Internal.shiftedFluxError A (b j) a z (ξ z)) atTop
        (𝓝 ((0 : Space n × ℝ → HilbertVec n) z))) :
    Tendsto (fun j : ℕ => eLpNorm ((fun z => Internal.shiftedFluxError A (b j) a z (ξ z)) -
      (0 : Space n × ℝ → HilbertVec n)) p.dual.q (volume.restrict Q)) atTop (𝓝 0) :=
  (vitali_finite_measure_lp (volume.restrict Q) p.dual.q p.dual.q_one_lt
    p.dual.q_lt_top.ne _ _ hui hae).2

theorem _root_.PParabolic.Coefficient.Internal.successive_shifted_flux_limits
    {n : ℕ} (p : Exponent) (A : StructureOperator n) (Q : Set (Space n × ℝ))
    [IsFiniteMeasure (volume.restrict Q)] (a : Space n × ℝ → HilbertVec n)
    (b : ℕ → Space n × ℝ → HilbertVec n) (ξ : Space n × ℝ → HilbertVec n)
    (ξm : ℕ → Space n × ℝ → HilbertVec n)
    (h1 : ∀ j : ℕ, UniformIntegrable (fun m z => Internal.shiftedFluxError A (b j) a z (ξm m z))
      p.dual.q (volume.restrict Q) ∧ ∀ᵐ z ∂(volume.restrict Q),
        Tendsto (fun m => Internal.shiftedFluxError A (b j) a z (ξm m z)) atTop
          (𝓝 (Internal.shiftedFluxError A (b j) a z (ξ z))))
    (h2 : UniformIntegrable (fun j z => Internal.shiftedFluxError A (b j) a z (ξ z))
      p.dual.q (volume.restrict Q) ∧ ∀ᵐ z ∂(volume.restrict Q),
        Tendsto (fun j => Internal.shiftedFluxError A (b j) a z (ξ z)) atTop (𝓝 0)) :
    (∀ j : ℕ, Tendsto (fun m : ℕ =>
      eLpNorm ((fun z => Internal.shiftedFluxError A (b j) a z (ξm m z)) -
        (fun z => Internal.shiftedFluxError A (b j) a z (ξ z))) p.dual.q (volume.restrict Q))
      atTop (𝓝 0)) ∧
    Tendsto (fun j : ℕ =>
      eLpNorm (fun z => Internal.shiftedFluxError A (b j) a z (ξ z)) p.dual.q (volume.restrict Q))
      atTop (𝓝 0) := by
  refine ⟨fun j => fixed_background_limit p A Q a b ξ ξm j (h1 j).1 (h1 j).2, ?_⟩
  simpa only [sub_zero] using fixed_increment_limit p A Q a b ξ h2.1 h2.2

private theorem upper_shifted_member {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (Θ : PerronDomain n) (f : C(frontier Θ.carrier, ℝ)) (c : ℝ)
    (v : Space n × ℝ → EReal) (hv : v ∈ Coefficient.upperPerronClass p A Θ f) :
    (fun z => v z + (c : EReal)) ∈
      Coefficient.upperPerronClass p A Θ (f + ContinuousMap.const _ c) := by
  obtain ⟨hs, ⟨b, hb⟩, hlim⟩ := hv
  refine ⟨(Internal.constantShift p A Θ.carrier Θ.isOpen 0 v c).2.2.2.1.mp
    ⟨Θ.isOpen, hs⟩ |>.2, ⟨b+c, ?_⟩, ?_⟩
  · intro z hz
    rw [EReal.coe_add]
    exact add_le_add_left (hb z hz) _
  · intro ζ
    let _ : NeBot (𝓝[Θ.carrier] ζ.val) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
    rw [ContinuousMap.add_apply, ContinuousMap.const_apply, EReal.coe_add]
    exact (add_le_add_left (hlim ζ) _).trans (Wiener.PotentialTheory.liminf_shift _ v c)

private theorem lower_shifted_member {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (Θ : PerronDomain n) (f : C(frontier Θ.carrier, ℝ)) (c : ℝ)
    (v : Space n × ℝ → EReal) (hv : v ∈ Coefficient.lowerPerronClass p A Θ f) :
    (fun z => v z + (c : EReal)) ∈
      Coefficient.lowerPerronClass p A Θ (f + ContinuousMap.const _ c) := by
  obtain ⟨hs, ⟨b, hb⟩, hlim⟩ := hv
  refine ⟨(Internal.constantShift p A Θ.carrier Θ.isOpen 0 v c).2.2.2.2.mp
    ⟨Θ.isOpen, hs⟩ |>.2, ⟨b+c, ?_⟩, ?_⟩
  · intro z hz
    rw [EReal.coe_add]
    exact add_le_add_left (hb z hz) _
  · intro ζ
    let _ : NeBot (𝓝[Θ.carrier] ζ.val) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
    rw [ContinuousMap.add_apply, ContinuousMap.const_apply, EReal.coe_add]
    exact (Wiener.PotentialTheory.limsup_shift _ v c).trans (add_le_add_left (hlim ζ) _)

theorem _root_.PParabolic.Coefficient.Internal.perron_order_and_shifts
    {n : ℕ} (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n)
    (f g : C(frontier Θ.carrier, ℝ)) (c : ℝ) :
    (f ≤ g → ∀ z : Θ.carrier,
      Coefficient.upperPerronEnvelope p A Θ f z ≤ Coefficient.upperPerronEnvelope p A Θ g z ∧
      Coefficient.lowerPerronEnvelope p A Θ f z ≤ Coefficient.lowerPerronEnvelope p A Θ g z) ∧
    ∀ z : Θ.carrier,
      Coefficient.upperPerronEnvelope p A Θ (f + ContinuousMap.const _ c) z =
        Coefficient.upperPerronEnvelope p A Θ f z + (c : EReal) ∧
      Coefficient.lowerPerronEnvelope p A Θ (f + ContinuousMap.const _ c) z =
        Coefficient.lowerPerronEnvelope p A Θ f z + (c : EReal) := by
  constructor
  · intro hfg z
    constructor
    · apply le_iInf
      intro v
      obtain ⟨hs, hb, hlim⟩ := v.property
      exact iInf_le (fun w : Coefficient.upperPerronClass p A Θ f => w.val z.val)
        ⟨v.val, hs, hb, fun ζ => (EReal.coe_le_coe_iff.mpr (hfg ζ)).trans (hlim ζ)⟩
    · apply iSup_le
      intro v
      obtain ⟨hs, hb, hlim⟩ := v.property
      exact le_iSup (fun w : Coefficient.lowerPerronClass p A Θ g => w.val z.val)
        ⟨v.val, hs, hb, fun ζ => (hlim ζ).trans (EReal.coe_le_coe_iff.mpr (hfg ζ))⟩
  · intro z
    let fc := f + ContinuousMap.const (frontier Θ.carrier) c
    have hfc : fc + ContinuousMap.const _ (-c) = f := by
      ext ζ
      simp only [fc, ContinuousMap.add_apply, ContinuousMap.const_apply, add_neg_cancel_right]
    have hu := Wiener.PotentialTheory.inf_sup_shift
      (Coefficient.upperPerronClass p A Θ f) (Coefficient.upperPerronClass p A Θ fc)
      c (upper_shifted_member p A Θ f c) (fun v hv => by
        simpa only [hfc] using upper_shifted_member p A Θ fc (-c) v hv) z.val
    have hl := Wiener.PotentialTheory.inf_sup_shift
      (Coefficient.lowerPerronClass p A Θ f) (Coefficient.lowerPerronClass p A Θ fc)
      c (lower_shifted_member p A Θ f c) (fun v hv => by
        simpa only [hfc] using lower_shifted_member p A Θ fc (-c) v hv) z.val
    exact ⟨hu.1, hl.2⟩

theorem _root_.PParabolic.Coefficient.Internal.perron_pointwise_stability
    {n : ℕ} (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n) (f g : C(frontier Θ.carrier, ℝ)) :
    let δ := frontierDistance Θ f g
    ∀ z : Θ.carrier,
      (Coefficient.upperPerronEnvelope p A Θ g z - (δ : EReal) ≤
        Coefficient.upperPerronEnvelope p A Θ f z ∧
        Coefficient.upperPerronEnvelope p A Θ f z ≤
          Coefficient.upperPerronEnvelope p A Θ g z + (δ : EReal)) ∧
      (Coefficient.lowerPerronEnvelope p A Θ g z - (δ : EReal) ≤
        Coefficient.lowerPerronEnvelope p A Θ f z ∧
        Coefficient.lowerPerronEnvelope p A Θ f z ≤
          Coefficient.lowerPerronEnvelope p A Θ g z + (δ : EReal)) := by
  intro δ
  have hc : IsCompact (frontier Θ.carrier) :=
    Θ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : CompactSpace (frontier Θ.carrier) := isCompact_iff_compactSpace.mp hc
  have hcont : Continuous (fun ζ : frontier Θ.carrier => |f ζ - g ζ|) :=
    (f.continuous.sub g.continuous).abs
  have hbound (ζ : frontier Θ.carrier) : |f ζ - g ζ| ≤ δ :=
    le_csSup (isCompact_range hcont).bddAbove ⟨ζ, rfl⟩
  let gLower := g + ContinuousMap.const (frontier Θ.carrier) (-δ)
  let gUpper := g + ContinuousMap.const (frontier Θ.carrier) δ
  have hlo : gLower ≤ f := by
    intro ζ
    change g ζ + -δ ≤ f ζ
    linarith only [(abs_le.mp (hbound ζ)).1]
  have hhi : f ≤ gUpper := by
    intro ζ
    change f ζ ≤ g ζ + δ
    linarith only [(abs_le.mp (hbound ζ)).2]
  intro z
  have hlo' := (perron_order_and_shifts p ν Λ A Θ gLower f 0).1 hlo z
  have hhi' := (perron_order_and_shifts p ν Λ A Θ f gUpper 0).1 hhi z
  obtain ⟨huLower, hlLower⟩ := (perron_order_and_shifts p ν Λ A Θ g f (-δ)).2 z
  obtain ⟨huUpper, hlUpper⟩ := (perron_order_and_shifts p ν Λ A Θ g f δ).2 z
  simpa only [gLower, gUpper, huLower, hlLower, huUpper, hlUpper, EReal.coe_neg,
    ← sub_eq_add_neg] using
    (And.intro (And.intro hlo'.1 hhi'.1) (And.intro hlo'.2 hhi'.2))

private theorem liminf_ge_of_collar {n : ℕ} {U O : Set (Space n × ℝ)}
    (hO : IsOpen O) {z : Space n × ℝ} (hz : z ∈ O) {F : Space n × ℝ → ℝ}
    (hF : ContinuousAt F z) {v : Space n × ℝ → EReal}
    (horder : ∀ y ∈ O ∩ U, (F y : EReal) ≤ v y) :
    (F z : EReal) ≤ liminf v (𝓝[U] z) := by
  apply le_of_forall_lt
  intro b hb
  obtain ⟨r, hbr, hrF⟩ := EReal.exists_between_coe_real hb
  have hnear := hF (lt_mem_nhds (EReal.coe_lt_coe_iff.mp hrF))
  have hevent : ∀ᶠ y in 𝓝[U] z, (r : EReal) ≤ v y := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hz),
      nhdsWithin_le_nhds hnear] with y hyU hyO hyF
    exact (EReal.coe_le_coe_iff.mpr hyF.le).trans (horder y ⟨hyO, hyU⟩)
  exact hbr.trans_le (le_liminf_of_le ⟨⊤, fun _ _ => le_top⟩ hevent)

open scoped Classical in
theorem _root_.PParabolic.Coefficient.Internal.canonical_perron_competitors
    {n : ℕ} (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n) (F H w Hj wj : Space n × ℝ → ℝ)
    (hF : ∃ O : Set (Space n × ℝ), IsOpen O ∧ frontier Θ.carrier ⊆ O ∧ ContinuousOn F O)
    (hH : ∀ᵐ z ∂(volume.restrict Θ.carrier), 0 ≤ H z)
    (hwj : ∀ᵐ z ∂(volume.restrict Θ.carrier), wj z ≤ 0)
    (K₁ K₂ : Set (Space n × ℝ)) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsub₁ : K₁ ⊆ Θ.carrier) (hsub₂ : K₂ ⊆ Θ.carrier)
    (hw : ∀ᵐ z ∂(volume.restrict (Θ.carrier \ K₁)), w z = 0)
    (hHj : ∀ᵐ z ∂(volume.restrict (Θ.carrier \ K₂)), Hj z = 0)
    (f : C(frontier Θ.carrier, ℝ)) (hboundary : ∀ z : frontier Θ.carrier, f z = F z.val)
    (hbound : ∃ M : ℝ, ∀ᵐ z ∂(volume.restrict Θ.carrier),
      |(F + H + w) z| ≤ M ∧ |(F + Hj + wj) z| ≤ M) :
    let ul := (fun z : Space n × ℝ => if hz : z ∈ Θ.carrier then
      essLiminf Θ.carrier (F + H + w) ⟨z,hz⟩ else 0)
    let vu := (fun z : Space n × ℝ => if hz : z ∈ Θ.carrier then
      upperRepresentative Θ.carrier (F + Hj + wj) ⟨z,hz⟩ else 0)
    Coefficient.IsSuperparabolic p A Θ.carrier ul → Coefficient.IsSubparabolic p A Θ.carrier vu →
    ∃ O : Set (Space n × ℝ), IsOpen O ∧ frontier Θ.carrier ⊆ O ∧
      (∀ z ∈ O ∩ Θ.carrier, (F z : EReal) ≤ ul z ∧ vu z ≤ (F z : EReal)) ∧
      (∀ ζ : frontier Θ.carrier, (f ζ : EReal) ≤ Filter.liminf ul (𝓝[Θ.carrier] ζ.val) ∧
        Filter.limsup vu (𝓝[Θ.carrier] ζ.val) ≤ (f ζ : EReal)) ∧
      ul ∈ Coefficient.upperPerronClass p A Θ f ∧ vu ∈ Coefficient.lowerPerronClass p A Θ f := by
  intro ul vu hsup hsub
  obtain ⟨V, hVo, hVfront, hFV⟩ := hF
  obtain ⟨W, hWo, hWfront, hWorder⟩ :=
    competitor_collar Θ F H w Hj wj ⟨V, hVo, hVfront, hFV⟩ hH hwj K₁ K₂
      hK₁ hK₂ hsub₁ hsub₂ hw hHj
  let O := V ∩ W
  have hOo : IsOpen O := hVo.inter hWo
  have hOfront : frontier Θ.carrier ⊆ O := fun _ hz => ⟨hVfront hz, hWfront hz⟩
  have hFAt {z : Space n × ℝ} (hz : z ∈ O) : ContinuousAt F z :=
    hFV.continuousAt (hVo.mem_nhds hz.1)
  have ul_eq {z : Space n × ℝ} (hz : z ∈ Θ.carrier) :
      ul z = essLiminf Θ.carrier (F + H + w) ⟨z,hz⟩ := dif_pos hz
  have vu_eq {z : Space n × ℝ} (hz : z ∈ Θ.carrier) :
      vu z = -essLiminf Θ.carrier (-(F + Hj + wj)) ⟨z,hz⟩ := dif_pos hz
  have horder : ∀ z ∈ O ∩ Θ.carrier, (F z : EReal) ≤ ul z ∧ vu z ≤ (F z : EReal) := by
    intro z hz
    rw [ul_eq hz.2, vu_eq hz.2]
    have hWae : ∀ᵐ y ∂(volume.restrict Θ.carrier).restrict W,
        F y ≤ (F + H + w) y ∧ (F + Hj + wj) y ≤ F y := by
      rwa [Measure.restrict_restrict hWo.measurableSet]
    refine ⟨Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf Θ.carrier
      _ F ⟨z,hz.2⟩ W (hWo.mem_nhds hz.1.2) (hFAt hz.1) (hWae.mono fun _ hy => hy.1), ?_⟩
    have hn := Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf Θ.carrier
      (-(F + Hj + wj)) (-F) ⟨z,hz.2⟩ W (hWo.mem_nhds hz.1.2) (hFAt hz.1).neg
      (hWae.mono fun _ hy => neg_le_neg hy.2)
    simpa only [Pi.neg_apply, EReal.coe_neg, neg_neg] using EReal.neg_le_neg_iff.mpr hn
  have hlim (ζ : frontier Θ.carrier) :
      (f ζ : EReal) ≤ liminf ul (𝓝[Θ.carrier] ζ.val) ∧
        limsup vu (𝓝[Θ.carrier] ζ.val) ≤ (f ζ : EReal) := by
    rw [hboundary ζ]
    have hz := hOfront ζ.property
    refine ⟨liminf_ge_of_collar hOo hz (hFAt hz) (fun y hy => (horder y hy).1), ?_⟩
    have hn := liminf_ge_of_collar (U := Θ.carrier) (F := -F) (v := -vu) hOo hz
      (hFAt hz).neg (fun y hy => by
        simpa only [Pi.neg_apply, EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (horder y hy).2)
    rw [EReal.liminf_neg, Pi.neg_apply, EReal.coe_neg, EReal.neg_le_neg_iff] at hn
    exact hn
  obtain ⟨M, hM⟩ := hbound
  have hlower : ∀ (u : Space n × ℝ → ℝ), (∀ᵐ y ∂volume.restrict Θ.carrier, -M ≤ u y) →
      ∀ z : Θ.carrier, ((-M : ℝ) : EReal) ≤ essLiminf Θ.carrier u z := by
    intro u hu z
    exact Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds
      Θ.carrier u z (-M) univ univ_mem (by simpa only [Measure.restrict_univ] using hu)
  refine ⟨O, hOo, hOfront, horder, hlim, ⟨hsup.2, ⟨-M, ?_⟩, fun ζ => (hlim ζ).1⟩,
    ⟨hsub.2, ⟨M, ?_⟩, fun ζ => (hlim ζ).2⟩⟩
  · intro z hz
    rw [ul_eq hz]
    exact hlower _ (hM.mono fun _ hy => (abs_le.mp hy.1).1) ⟨z,hz⟩
  · intro z hz
    rw [vu_eq hz]
    have hn := hlower (-(F + Hj + wj))
      (hM.mono fun _ hy => neg_le_neg (abs_le.mp hy.2).2) ⟨z,hz⟩
    simpa only [EReal.coe_neg, neg_neg] using EReal.neg_le_neg_iff.mpr hn

section MonotoneEnergy

open FunctionSpaces (spatialMeasure ZeroTraceClass zeroTraceGraph)
open FunctionSpaces.Internal.LocalEnergy.Caccioppoli
  (ae_spatial_sections ae_eq_of_spatial_sections)

/-- The lower Lebesgue integral of a raw representative is bounded by the
integral of a measurable representative with the same spatial sections. -/
private theorem eLpNorm_le_of_spatial_sections {n : ℕ} {D : Set (Space n)}
    {T : ℝ} {r : ℝ≥0∞} (hr : r ≠ 0) (hrTop : r ≠ ∞)
    {f g : Space n × ℝ → ℝ}
    (hf : AEStronglyMeasurable f ((spatialMeasure D).prod (volume.restrict (Ioo 0 T))))
    (hg : AEStronglyMeasurable g ((spatialMeasure D).prod (volume.restrict (Ioo 0 T))))
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂spatialMeasure D, f (x,t) = g (x,t)) :
    eLpNorm f r ((spatialMeasure D).prod (volume.restrict (Ioo 0 T))) ≤
      eLpNorm g r ((spatialMeasure D).prod (volume.restrict (Ioo 0 T))) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr hrTop hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr hrTop hg]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  rw [← lintegral_prod_swap, lintegral_prod_symm _ (hg.enorm.pow_const _)]
  refine (lintegral_prod_le _).trans (lintegral_mono_ae ?_)
  filter_upwards [h] with t ht
  exact le_of_eq (lintegral_congr_ae (ht.mono fun x hx => by simp only [Prod.swap_prod_mk, hx]))

private theorem eLpNorm_le_add_proj {α X Y Z : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Y) (G : X →L[ℝ] Z)
    (h : ∀ x, ‖x‖ ≤ ‖F x‖ + ‖G x‖) (w : Lp X q μ) :
    eLpNorm w q μ ≤ eLpNorm (F.compLpL q μ w) q μ + eLpNorm (G.compLpL q μ w) q μ := by
  let a := fun t => ‖(F.compLpL q μ w) t‖
  let b := fun t => ‖(G.compLpL q μ w) t‖
  have hab : ∀ᵐ t ∂μ, ‖w t‖ ≤ ‖(a + b) t‖ := by
    filter_upwards [F.coeFn_compLpL w, G.coeFn_compLpL w] with t ht ht'
    change (F.compLpL q μ w) t = F (w t) at ht
    change (G.compLpL q μ w) t = G (w t) at ht'
    simpa only [Pi.add_apply, a, b, ht, ht', Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using h (w t)
  calc
    eLpNorm w q μ ≤ eLpNorm (a + b) q μ := eLpNorm_mono_ae (Lp.aestronglyMeasurable w) hab
    _ ≤ eLpNorm a q μ + eLpNorm b q μ := eLpNorm_add_le Fact.out
    _ = _ := by
      simp only [a, b,
        eLpNorm_norm _ (Lp.aestronglyMeasurable (F.compLpL q μ w)),
        eLpNorm_norm _ (Lp.aestronglyMeasurable (G.compLpL q μ w))]

private theorem withLp_norm_le_fst_add_snd {Y Z : Type*} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z] (x : WithLp q (Y × Z)) :
    ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  let a := WithLp.toLp q (x.fst, (0 : Z))
  let b := WithLp.toLp q ((0 : Y), x.snd)
  have hx : x = a + b := by
    change _ = WithLp.toLp q (x.fst, (0 : Z)) + WithLp.toLp q ((0 : Y), x.snd)
    rw [← WithLp.toLp_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
    rfl
  calc
    ‖x‖ = ‖a + b‖ := congrArg norm hx
    _ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
    _ = _ := by rw [show ‖a‖ = ‖x.fst‖ from WithLp.norm_toLp_fst q Y Z x.fst,
      show ‖b‖ = ‖x.snd‖ from WithLp.norm_toLp_snd q Y Z x.snd]

private theorem exists_restrict_time_weak_subseq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : Exponent) {T : ℝ} (hT : 0 < T)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (s : ℕ → Lp X p.q (volume.restrict (Ioo 0 T)))
    (hbound : ∃ B : ℝ, ∀ j, ‖s j‖ ≤ B) :
    ∃ (w : Lp X p.q (volume.restrict (Ioo 0 T))) (σ : ℕ → ℕ),
      StrictMono σ ∧
      ∀ L : StrongDual ℝ (Lp X p.q (volume.restrict (Ioo 0 T))),
        Tendsto (fun j => L (s (σ j))) atTop (𝓝 (L w)) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  let I := FunctionSpaces.Evolution.Time 0 T
  let νI := FunctionSpaces.Evolution.timeMeasure 0 T
  let incl : I → ℝ := Subtype.val
  let inv : ℝ → I := Equation.Internal.timeSubtypeRepresentative hT
  have hi : MeasurePreserving incl νI ν := measurePreserving_subtype_coe measurableSet_Ioo
  have hr : MeasurePreserving inv ν νI :=
    Equation.Internal.measurePreserving_timeSubtypeRepresentative hT
  let R := Lp.compMeasurePreservingₗᵢ ℝ incl hi (E := X) (p := p.q)
  let A := (Lp.compMeasurePreservingₗᵢ ℝ inv hr (E := X) (p := p.q)).toContinuousLinearMap
  have hAR (g : Lp X p.q ν) : A (R g) = g := by
    change Lp.compMeasurePreserving inv hr (Lp.compMeasurePreserving incl hi g) = g
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving g (hi.comp hr),
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := T))] with t ht htI
    have ht' : incl (inv t) = t := by simp [incl, inv, Equation.Internal.timeSubtypeRepresentative, htI]
    exact ht.trans (congrArg (fun t : ℝ => g t) ht')
  obtain ⟨B, hB⟩ := hbound
  obtain ⟨w, σ, hσ, _, hw, _⟩ :=
    FunctionSpaces.Internal.BochnerFoundations.exists_time_bochner_weak_subsequence
      hT p hX
      (fun j => R (s j)) ⟨B, fun j => by rw [R.norm_map]; exact hB j⟩
  refine ⟨A w, σ, hσ, fun L => ?_⟩
  have ht := hw (L.comp A)
  exact ht.congr (fun j => congrArg L (hAR (s (σ j))))

private theorem bounded_monotone_section_limits {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : ℝ≥0∞}
    (u : ℕ → α × β → ℝ) (U : ℕ → Lp ℝ p (μ.prod ν)) (M : ℝ)
    (hM : ∀ᵐ z ∂μ.prod ν, ∀ j, |u j z| ≤ M)
    (horder : (∀ᵐ z ∂μ.prod ν, Monotone (fun j => u j z)) ∨
      (∀ᵐ z ∂μ.prod ν, Antitone (fun j => u j z)))
    (husec : ∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, U j (x,t) = u j (x,t)) :
    ∃ v f : α × β → ℝ,
      (∀ᵐ z ∂μ.prod ν, Tendsto (fun j => u j z) atTop (𝓝 (v z))) ∧
      (∀ᵐ t ∂ν, ∀ᵐ x ∂μ, v (x,t) = f (x,t)) ∧
      (∀ j, ∀ᵐ z ∂μ.prod ν, ‖U j z‖ ≤ M) ∧
      (∀ r : ℝ≥0∞, MemLp f r (μ.prod ν)) ∧
      ∀ r : ℝ≥0∞, 1 ≤ r → r < ∞ →
        Tendsto (fun j => eLpNorm ((U j : α × β → ℝ) - f) r (μ.prod ν)) atTop (𝓝 0) := by
  classical
  let m := μ.prod ν
  have hex (z : α × β) (hz : ∀ j, |u j z| ≤ M)
      (ho : Monotone (fun j => u j z) ∨ Antitone (fun j => u j z)) :
      ∃ l : ℝ, Tendsto (fun j => u j z) atTop (𝓝 l) := by
    rcases ho with ho | ho
    · exact ⟨_, tendsto_atTop_ciSup ho ⟨M, by rintro _ ⟨j, rfl⟩; exact (abs_le.mp (hz j)).2⟩⟩
    · exact ⟨_, tendsto_atTop_ciInf ho ⟨-M, by rintro _ ⟨j, rfl⟩; exact (abs_le.mp (hz j)).1⟩⟩
  let v (z : α × β) : ℝ :=
    if h : ∃ l : ℝ, Tendsto (fun j => u j z) atTop (𝓝 l) then h.choose else 0
  have hv : ∀ᵐ z ∂m, Tendsto (fun j => u j z) atTop (𝓝 (v z)) := by
    have ho := horder.elim (fun h => h.mono fun _ hz => Or.inl hz)
      (fun h => h.mono fun _ hz => Or.inr hz)
    filter_upwards [hM, ho] with z hz hzo
    have h := hex z hz hzo
    simpa only [v, dif_pos h] using h.choose_spec
  have hboundV (j : ℕ) : ∀ᵐ z ∂m, ‖U j z‖ ≤ M := by
    have hset : MeasurableSet {z | ‖U j z‖ ≤ M} :=
      measurableSet_le (Lp.stronglyMeasurable _).norm.measurable measurable_const
    refine (Measure.ae_prod_iff_ae_ae hset).mpr ((Measure.ae_ae_comm hset).mpr ?_)
    filter_upwards [husec j, ae_spatial_sections hM] with t ht hMt
    filter_upwards [ht, hMt] with x hx hMx
    simpa only [mem_ofPred_eq, hx, Real.norm_eq_abs] using hMx j
  have hconvV : ∀ᵐ z ∂m, ∃ l : ℝ, Tendsto (fun j => U j z) atTop (𝓝 l) := by
    have hset : MeasurableSet {z | ∃ l : ℝ, Tendsto (fun j => U j z) atTop (𝓝 l)} := by
      exact measurableSet_exists_tendsto (fun j => (Lp.stronglyMeasurable (U j)).measurable)
    refine (Measure.ae_prod_iff_ae_ae hset).mpr ((Measure.ae_ae_comm hset).mpr ?_)
    have hsall := ae_all_iff.mpr husec
    filter_upwards [hsall, ae_spatial_sections hv] with t ht hvt
    filter_upwards [ae_all_iff.mpr ht, hvt] with x hx hxt
    exact ⟨v (x,t), by simpa only [hx] using hxt⟩
  let f (z : α × β) : ℝ :=
    if h : ∃ l : ℝ, Tendsto (fun j => U j z) atTop (𝓝 l) then h.choose else 0
  have hf : ∀ᵐ z ∂m, Tendsto (fun j => U j z) atTop (𝓝 (f z)) := by
    filter_upwards [hconvV] with z hz
    simpa only [f, dif_pos hz] using hz.choose_spec
  have hfsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, v (x,t) = f (x,t) := by
    filter_upwards [ae_all_iff.mpr husec, ae_spatial_sections hv, ae_spatial_sections hf] with t ht hvt hft
    filter_upwards [ae_all_iff.mpr ht, hvt, hft] with x hx hxu hxf
    exact tendsto_nhds_unique hxu (by simpa only [hx] using hxf)
  have hfm : AEStronglyMeasurable f m :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => Lp.aestronglyMeasurable (U j)) hf
  have hfb : ∀ᵐ z ∂m, ‖f z‖ ≤ M := by
    filter_upwards [ae_all_iff.mpr hboundV, hf] with z hz hzf
    exact le_of_tendsto hzf.norm (Eventually.of_forall hz)
  have hfmem (r : ℝ≥0∞) : MemLp f r m := MemLp.of_bound hfm M hfb
  have hstrong (r : ℝ≥0∞) (hr : 1 ≤ r) (hrTop : r < ∞) :
      Tendsto (fun j => eLpNorm ((U j : α × β → ℝ) - f) r m) atTop (𝓝 0) := by
    apply FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ne_of_gt (zero_lt_one.trans_le hr)) hrTop.ne
      (fun j => Lp.aestronglyMeasurable (U j)) (hfmem r)
      (memLp_const M)
    · exact fun j => (hboundV j).mono fun _ hz => hz.trans (le_abs_self M)
    · exact hf
  exact ⟨v, f, hv, hfsec, hboundV, hfmem, hstrong⟩

private theorem exists_zero_trace_joint_projections {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {ν : Measure ℝ}
    [IsFiniteMeasure ν] :
    ∃ (V : Lp (ZeroTraceClass p hD) p.q ν →L[ℝ] Lp ℝ p.q ((spatialMeasure D).prod ν))
      (J : Lp (ZeroTraceClass p hD) p.q ν →L[ℝ] Lp (HilbertVec n) p.q ((spatialMeasure D).prod ν)),
      (∀ w : Lp (ZeroTraceClass p hD) p.q ν, ∀ᵐ t ∂ν, ∀ᵐ x ∂spatialMeasure D, V w (x,t) = (w t).val.fst x) ∧
      (∀ w : Lp (ZeroTraceClass p hD) p.q ν, ∀ᵐ t ∂ν, ∀ᵐ x ∂spatialMeasure D, J w (x,t) = (w t).val.snd x) ∧
      Function.Injective V ∧
      ∀ w : Lp (ZeroTraceClass p hD) p.q ν, eLpNorm w p.q ν ≤ eLpNorm (V w) p.q ((spatialMeasure D).prod ν) + eLpNorm (J w) p.q ((spatialMeasure D).prod ν) := by
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsSeparable μ := inferInstance
  let m := μ.prod ν
  let X := ZeroTraceClass p hD
  let value := FunctionSpaces.Internal.ParabolicSobolev.zeroTraceToValueLp p hD
  let grad : X →L[ℝ] Lp (HilbertVec n) p.q μ :=
    (WithLp.sndL p.q ℝ _ _).comp (zeroTraceGraph p hD).subtypeL
  have hevExists :=
    FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (μ := μ) (ν := ν) (E := ℝ) p
  have hegExists :=
    FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (μ := μ) (ν := ν) (E := HilbertVec n) p
  obtain ⟨ev, _, hev⟩ := hevExists
  obtain ⟨eg, _, heg⟩ := hegExists
  let V : Lp X p.q ν →L[ℝ] Lp ℝ p.q m :=
    ev.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (value.compLpL p.q ν)
  let J : Lp X p.q ν →L[ℝ] Lp (HilbertVec n) p.q m :=
    eg.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (grad.compLpL p.q ν)
  have hVsec (w : Lp X p.q ν) : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, (V w) (x,t) = (w t).val.fst x := by
    filter_upwards [hev (value.compLpL p.q ν w), value.coeFn_compLpL w] with t ht htv
    change (value.compLpL p.q ν w) t = (w t).val.fst at htv
    change ∀ᵐ x ∂μ, (ev.symm (value.compLpL p.q ν w)) (x,t) = (w t).val.fst x
    filter_upwards [ht] with x hx
    exact hx.symm.trans (congrArg (fun a : Lp ℝ p.q μ => a x) htv)
  have hJsec (w : Lp X p.q ν) : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, (J w) (x,t) = (w t).val.snd x := by
    filter_upwards [heg (grad.compLpL p.q ν w), grad.coeFn_compLpL w] with t ht htg
    change (grad.compLpL p.q ν w) t = (w t).val.snd at htg
    change ∀ᵐ x ∂μ, (eg.symm (grad.compLpL p.q ν w)) (x,t) = (w t).val.snd x
    filter_upwards [ht] with x hx
    exact hx.symm.trans (congrArg (fun a : Lp (HilbertVec n) p.q μ => a x) htg)
  have hVinj : Function.Injective V := by
    intro x y heq
    have hc : value.compLpL p.q ν x = value.compLpL p.q ν y := ev.symm.injective heq
    apply Lp.ext
    filter_upwards [value.coeFn_compLpL x, value.coeFn_compLpL y] with t hx hy
    apply ZeroTraceClass.value_injective p hD
    change value (x t) = value (y t)
    exact hx.symm.trans ((congrArg (fun w : Lp (Lp ℝ p.q μ) p.q ν => w t) hc).trans hy)
  refine ⟨V, J, hVsec, hJsec, hVinj, fun w => ?_⟩
  have ha : eLpNorm (value.compLpL p.q ν w) p.q ν = eLpNorm (V w) p.q m := by
    simp only [← Lp.enorm_def]
    exact (ev.symm.enorm_map _).symm
  have hb : eLpNorm (grad.compLpL p.q ν w) p.q ν = eLpNorm (J w) p.q m := by
    simp only [← Lp.enorm_def]
    exact (eg.symm.enorm_map _).symm
  have hw := eLpNorm_le_add_proj value grad
    (fun x => withLp_norm_le_fst_add_snd x.val) w
  exact hw.trans_eq (congrArg₂ (· + ·) ha hb)

/-- Joint value and gradient projections of the time-dependent zero-trace class. -/
theorem _root_.PParabolic.Coefficient.Internal.exists_zeroTrace_joint_projections
    {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {ν : Measure ℝ}
    [IsFiniteMeasure ν] :
    ∃ (V : Lp (ZeroTraceClass p hD) p.q ν →L[ℝ] Lp ℝ p.q ((spatialMeasure D).prod ν))
      (J : Lp (ZeroTraceClass p hD) p.q ν →L[ℝ] Lp (HilbertVec n) p.q ((spatialMeasure D).prod ν)),
      (∀ w : Lp (ZeroTraceClass p hD) p.q ν, ∀ᵐ t ∂ν, ∀ᵐ x ∂spatialMeasure D,
        V w (x,t) = (w t).val.fst x) ∧
      (∀ w : Lp (ZeroTraceClass p hD) p.q ν, ∀ᵐ t ∂ν, ∀ᵐ x ∂spatialMeasure D,
        J w (x,t) = (w t).val.snd x) ∧
      Function.Injective V ∧
      ∀ w : Lp (ZeroTraceClass p hD) p.q ν,
        eLpNorm w p.q ν ≤ eLpNorm (V w) p.q ((spatialMeasure D).prod ν) +
          eLpNorm (J w) p.q ((spatialMeasure D).prod ν) :=
  exists_zero_trace_joint_projections p hD hDb

private theorem weak_limit_of_strong_injective_projection {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (V : X →L[ℝ] Y) (hinj : Function.Injective V) (s : ℕ → X) (f : Y)
    (hstrong : Tendsto (fun j => V (s j)) atTop (𝓝 f))
    (hsub : ∀ ns : ℕ → ℕ, ∃ (w : X) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ L : StrongDual ℝ X, Tendsto (fun j => L (s (ns (σ j)))) atTop (𝓝 (L w))) :
    ∃ w : X, V w = f ∧
      ∀ L : StrongDual ℝ X, Tendsto (fun j => L (s j)) atTop (𝓝 (L w)) := by
  have identify {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
      {w : X} {σ : ℕ → ℕ} (hσ : StrictMono σ)
      (hw : ∀ L : StrongDual ℝ X, Tendsto (fun j => L (s (ns (σ j)))) atTop (𝓝 (L w))) :
      V w = f := by
    apply (NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)).injective
    ext L
    exact tendsto_nhds_unique (hw (L.comp V))
      ((L.continuous.tendsto f).comp (hstrong.comp (hns.comp hσ.tendsto_atTop)))
  obtain ⟨w, σ, hσ, hw⟩ := hsub id
  have hwf := identify (ns := id) tendsto_id hσ hw
  refine ⟨w, hwf, fun L => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨w', σ', hσ', hw'⟩ := hsub ns
  have heq : w' = w := hinj ((identify hns hσ' hw').trans hwf.symm)
  exact ⟨σ', heq ▸ hw' L⟩

private theorem flux_pairing_toLp {n : ℕ} (p : Exponent) {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → HilbertVec n}
    (hf : MemLp f p.dual.q μ) (g : Lp (HilbertVec n) p.q μ) :
    Analysis.Internal.fluxLpPairing p (hf.toLp f) g =
      ∫ z, inner ℝ (g z) (f z) ∂μ := by
  refine (Analysis.Internal.fluxLpPairing_apply p (hf.toLp f) g).trans (integral_congr_ae ?_)
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz, real_inner_comm]

theorem _root_.PParabolic.Coefficient.Internal.monotone_zero_lateral_energy_limit
    {n : ℕ} (p : Exponent) (D₀ : Set (Space n)) (hD : IsOpen D₀)
    (hDb : Bornology.IsBounded D₀) (T : ℝ) (hT : 0 < T)
    (u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n) :
    let Q := spaceTimeCylinder D₀ 0 T
    (∀ j, HasZeroLateralProfileOn p hD (Ioo 0 T) (u j) (G j)) →
    (∀ j, AEStronglyMeasurable (u j) (volume.restrict Q)) →
    (∀ j, AEStronglyMeasurable (G j) (volume.restrict Q)) →
    (∃ M : ℝ, ∀ᵐ z ∂(volume.restrict Q), ∀ j, |u j z| ≤ M) →
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict Q) ≤ C) →
    ((∀ᵐ z ∂(volume.restrict Q), Monotone (fun j => u j z)) ∨
      (∀ᵐ z ∂(volume.restrict Q), Antitone (fun j => u j z))) →
    ∃ (v : Space n × ℝ → ℝ) (Gv : Space n × ℝ → HilbertVec n),
      HasZeroLateralProfileOn p hD (Ioo 0 T) v Gv ∧
      (∀ᵐ z ∂(volume.restrict Q), Tendsto (fun j => u j z) atTop (𝓝 (v z))) ∧
      (∀ r : ℝ≥0∞, 1 ≤ r → r < ∞ →
        Tendsto (fun j : ℕ => eLpNorm (u j - v) r (volume.restrict Q)) atTop (𝓝 0)) ∧
      (∀ v : Space n × ℝ → HilbertVec n, MemLp v p.dual.q (volume.restrict Q) →
        Tendsto (fun j => ∫ z in Q, inner ℝ (G j z) (v z)) atTop
          (𝓝 (∫ z in Q, inner ℝ (Gv z) (v z)))) := by
  classical
  intro Q hprofile humeas hGmeas hvalue hgradient horder
  let μ := spatialMeasure D₀
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  let m := μ.prod ν
  let X := ZeroTraceClass p hD
  have hm : m = volume.restrict Q := by
    change (volume.restrict D₀).prod (volume.restrict (Ioo 0 T)) =
      volume.restrict (D₀ ×ˢ Ioo 0 T)
    exact Measure.prod_restrict _ _
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨M, hM⟩ := hvalue
  obtain ⟨C, hC, hCG⟩ := hgradient
  rw [← hm] at hM hCG humeas hGmeas horder
  choose profile hmem hsections using hprofile
  let s (j : ℕ) : Lp X p.q ν := (hmem j).toLp (profile j)
  obtain ⟨V, J, hVsec, hJsec, hVinj, hProjBound⟩ :=
    exists_zero_trace_joint_projections p hD hDb (ν := ν)
  have husec (j : ℕ) : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, (V (s j)) (x,t) = u j (x,t) := by
    filter_upwards [hVsec (s j), (hmem j).coeFn_toLp, hsections j] with t hv hs ht
    filter_upwards [hv, ht.1] with x hx hx'
    exact hx.trans ((congrArg (fun w : X => w.val.fst x) hs).trans hx')
  have hGae (j : ℕ) : (J (s j) : Space n × ℝ → HilbertVec n) =ᵐ[m] G j := by
    apply ae_eq_of_spatial_sections (Lp.aestronglyMeasurable _) (hGmeas j)
    filter_upwards [hJsec (s j), (hmem j).coeFn_toLp, hsections j] with t hg hs ht
    filter_upwards [hg, ht.2] with x hx hx'
    exact hx.trans ((congrArg (fun w : X => w.val.snd x) hs).trans hx')
  obtain ⟨v, f, hv, hfsec, hboundV, hfmem, hstrong⟩ :=
    bounded_monotone_section_limits u (V ∘ s) M hM horder husec
  have hvmeas : AEStronglyMeasurable v m :=
    aestronglyMeasurable_of_tendsto_ae atTop humeas hv
  have hsStrong : Tendsto (fun j => V (s j)) atTop (𝓝 ((hfmem p.q).toLp f)) :=
    Lp.tendsto_Lp_of_tendsto_eLpNorm f (hfmem p.q) (hstrong p.q (Fact.out : 1 ≤ p.q) p.q_lt_top)
  have hsBound : ∃ B : ℝ, ∀ j, ‖s j‖ ≤ B := by
    let B := eLpNorm (fun _ : Space n × ℝ => M) p.q m
    have hB : B ≠ ∞ := (memLp_const M).eLpNorm_ne_top
    refine ⟨(B + C).toReal, fun j => ?_⟩
    rw [Lp.norm_def]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB, hC.ne⟩)
    have hvB : eLpNorm (V (s j)) p.q m ≤ B :=
      eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ((hboundV j).mono fun _ hz => hz.trans (le_abs_self M))
    have hgC : eLpNorm (J (s j)) p.q m ≤ C :=
      (eLpNorm_congr_ae (hGae j)).le.trans (hCG j)
    exact (hProjBound (s j)).trans (add_le_add hvB hgC)
  have hweakSubseq (ns : ℕ → ℕ) :=
    exists_restrict_time_weak_subseq p hT
      (FunctionSpaces.Evolution.zero_trace_bidual_surjective p hD) (s ∘ ns)
      (let ⟨B, hB⟩ := hsBound; ⟨B, fun j => hB (ns j)⟩)
  obtain ⟨w, hwV, hw⟩ := weak_limit_of_strong_injective_projection V hVinj
    s ((hfmem p.q).toLp f) hsStrong hweakSubseq
  refine ⟨v, J w, ⟨w, Lp.memLp w, ?_⟩, ?_, ?_, ?_⟩
  · have hwf : (V w : Space n × ℝ → ℝ) =ᵐ[m] f := by
      rw [hwV]
      exact (hfmem p.q).coeFn_toLp
    filter_upwards [hfsec, ae_spatial_sections hwf, hVsec w, hJsec w] with t ht hft hvt hjt
    constructor
    · filter_upwards [hvt, hft, ht] with x hx hx' hx''
      exact hx.symm.trans (hx'.trans hx''.symm)
    · filter_upwards [hjt] with x hx
      exact hx.symm
  · rwa [← hm]
  · intro r hr hrTop
    rw [← hm]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hstrong r hr hrTop)
      (fun _ => zero_le) fun j => ?_
    apply eLpNorm_le_of_spatial_sections (ne_of_gt (zero_lt_one.trans_le hr)) hrTop.ne
      ((humeas j).sub hvmeas)
      ((Lp.aestronglyMeasurable (V (s j))).sub (hfmem r).aestronglyMeasurable)
    filter_upwards [husec j, hfsec] with t ht hft
    filter_upwards [ht, hft] with x hx hfx
    simp only [Pi.sub_apply, hx, hfx]
  · intro test htest
    simp only [← hm] at htest ⊢
    let L : StrongDual ℝ (Lp X p.q ν) :=
      (Analysis.Internal.fluxLpPairing p (htest.toLp test)).comp J
    have hL (s' : Lp X p.q ν) :
        L s' = ∫ z, inner ℝ (J s' z) (test z) ∂m :=
      flux_pairing_toLp p htest (J s')
    refine (hL w) ▸ (hw L).congr (fun j => (hL (s j)).trans ?_)
    apply integral_congr_ae
    filter_upwards [hGae j] with z hz
    rw [hz]

end MonotoneEnergy

end PParabolic.Coefficient.Internal
