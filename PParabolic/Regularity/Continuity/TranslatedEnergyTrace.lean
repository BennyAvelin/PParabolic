/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Predicate
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Regularity.Continuity.BackgroundBochnerTrace
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Equation.Weak.PrimitiveDifference.Constant
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Regularity

private theorem integral_add_zero_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hg : Integrable g μ)
    (hzero : (∫ x, g x ∂μ) = 0) :
    (∫ x, f x + g x ∂μ) = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_add hf hg, hzero, add_zero]
  · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf),
      integral_undef hf]

private theorem integral_const_timeDerivative_open {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {φ : PParabolic.Analysis.smoothTestSubmodule U} (k : ℝ) :
    (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) = 0 := by
  have hglobal : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) = 0 := by
    rw [Measure.volume_eq_prod]
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ k
  have hrestrict : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) =
      ∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ
      (fun hm => hz (φ.property.2.2 hm))
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd, zero_apply, mul_zero]
  rw [hrestrict]
  exact hglobal

private theorem integral_weakIntegrand_add_const_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (φ : PParabolic.Analysis.smoothTestSubmodule U) (k : ℝ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => u y+k) G φ.val z ∂volume.restrict U) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U := by
  have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) volume := by
    rw [Measure.volume_eq_prod]
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ
  have hi : Integrable (fun z => (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      (volume.restrict U) := hglobal.mono_measure Measure.restrict_le_self |>.const_mul (-k)
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => u y+k) G φ.val =ᵐ[volume.restrict U]
      fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z + (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    filter_upwards [] with z
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    ring
  rw [integral_congr_ae heq]
  exact integral_add_zero_local _ _ hi
    (integral_const_timeDerivative_open (φ := φ) (-k))

private theorem rawEnergy_add_const_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (k : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z+k) G := by
  refine ⟨h.1.add aestronglyMeasurable_const, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := (h.2.2 D hD hDc a b hab hDU))
    (hDc.isBounded.subset subset_closure) k)

private theorem rawEnergy_neg_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => -u z) (fun z => -G z) := by
  refine ⟨h.1.neg, h.2.1.neg, ?_⟩
  intro D hD hDc a b hab hDU
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := (h.2.2 D hD hDc a b hab hDU)))

private theorem weak_solution_raw_homogeneous_with_gradient {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U) = 0 := by
  rcases hu with ⟨hLocal, G₀, hG₀, hEq₀⟩
  have hRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
    refine ⟨hLocal.1, hG.1, ?_⟩
    intro D hD hDc a b hab hDU
    have hclosure : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    have hcyl : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) := by
      rw [hclosure]
      exact hDc.prod isCompact_Icc
    have hsub : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U := by
      rw [hclosure]
      exact hDU
    exact hG.2 D hD a b hab hcyl hsub
  obtain ⟨_, _, _, _, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hLocal
  have hmatch := huniq G hG.1 (fun D hD a b hab hc hs =>
    hG.2 D hD a b hab hc hs)
  have hmatch₀ := huniq G₀ hG₀.1 (fun D hD a b hab hc hs =>
    hG₀.2 D hD a b hab hc hs)
  refine ⟨hRaw, ?_⟩
  intro φ
  have hφ := hmatch.2 φ.val (φ.property.1.of_le (by simp))
    φ.property.2.1 φ.property.2.2
  have hφ₀ := hmatch₀.2 φ.val (φ.property.1.of_le (by simp))
    φ.property.2.1 φ.property.2.2
  calc
    _ = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G₀ φ z := hφ.2.2.symm.trans hφ₀.2.2
    _ = 0 := hEq₀ φ

/-- For the given weak solution and gradient, the two shifts have raw energy,
opposite fluxes, the same time identity, and the stated weak integral
rearrangements. -/
private theorem dr92_signs_step {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) (c : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z-c) G ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => c-u z) (fun z => -G z) ∧
    (∀ z, PParabolic.Equation.pFlux p (-G z) = -PParabolic.Equation.pFlux p (G z)) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z, c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) = 0) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z-c) G φ.val z ∂volume.restrict U) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U) ∧
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => c-u z) (fun z => -G z) φ.val z
        ∂volume.restrict U) =
        -(∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U) := by
  obtain ⟨hRaw, hEq⟩ := weak_solution_raw_homogeneous_with_gradient p U hU u hu G hG
  have hRawShift : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z-c) G := by
    simpa only [sub_eq_add_neg] using rawEnergy_add_const_open hRaw (-c)
  have hRawNeg : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => c-u z) (fun z => -G z) := by
    have hneg := rawEnergy_neg_open (rawEnergy_add_const_open hRaw (-c))
    convert hneg using 1
    · ext z
      ring
  have hflux (z : PParabolic.Space n × ℝ) : PParabolic.Equation.pFlux p (-G z) = -PParabolic.Equation.pFlux p (G z) := by
    simp [PParabolic.Equation.pFlux]
  have htime (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      (∫ z, c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) = 0 :=
    integral_const_timeDerivative_open (φ := φ) c
  have hshift (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z-c) G φ.val z ∂volume.restrict U) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U := by
    simpa only [sub_eq_add_neg] using
      integral_weakIntegrand_add_const_open u G φ (-c)
  have hneg (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => c-u z) (fun z => -G z) φ.val z
        ∂volume.restrict U) =
        -(∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U) := by
    have hpoint : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => c-u z) (fun z => -G z) φ.val =ᵐ[
        volume.restrict U] fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z-c) G φ.val z := by
      filter_upwards [] with z
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hflux z, inner_neg_left]
      ring
    rw [integral_congr_ae hpoint, integral_neg, hshift]
  exact ⟨hRawShift, hRawNeg, hflux, htime, hshift, hneg⟩

/-- Both constant transforms are literal raw weak supersolutions with their
source gradients. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr92_signs_claim {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) (c : ℝ) :
    PParabolic.IsWeakSupersolutionWith p U (fun z => u z-c) G ∧
      PParabolic.IsWeakSupersolutionWith p U (fun z => c-u z) (fun z => -G z) := by
  obtain ⟨hRaw₁, hRaw₂, _, _, hshift, hneg⟩ :=
    Wiener.Resolutivity.Regularity.dr92_signs_step p U hU u hu G hG c
  constructor
  · refine ⟨hRaw₁, ?_⟩
    intro φ _hφ
    have hEq := (Wiener.Resolutivity.Regularity.weak_solution_raw_homogeneous_with_gradient p U hU u hu G hG).2 φ
    simpa only [hshift φ, hEq] using (le_rfl : 0 ≤ (0 : ℝ))
  · refine ⟨hRaw₂, ?_⟩
    intro φ _hφ
    have hEq := (Wiener.Resolutivity.Regularity.weak_solution_raw_homogeneous_with_gradient p U hU u hu G hG).2 φ
    simpa only [hneg φ, hEq, neg_zero] using (le_rfl : 0 ≤ (0 : ℝ))

/-- The weak equation gives the shifted equations and supersolution inequalities
for nonnegative test functions. -/
private theorem dr92_equation_claim {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) (c : ℝ) :
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z-c) G φ.val z ∂volume.restrict U) = 0 ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => c-u z) (fun z => -G z) φ.val z
        ∂volume.restrict U) = 0) ∧
    PParabolic.IsWeakSupersolutionWith p U (fun z => u z-c) G ∧
      PParabolic.IsWeakSupersolutionWith p U (fun z => c-u z) (fun z => -G z) := by
  obtain ⟨_, _, _, _, hshift, hneg⟩ := dr92_signs_step p U hU u hu G hG c
  have hEq := (weak_solution_raw_homogeneous_with_gradient p U hU u hu G hG).2
  refine ⟨?_, (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr92_signs_claim p U hU u hu G hG c)⟩
  intro φ
  exact ⟨by rw [hshift φ, hEq φ], by rw [hneg φ, hEq φ]; simp⟩

/-- The raw energy, flux, time-derivative, and shifted-equation identities,
together with the resulting supersolution inequalities. -/
private theorem dr92_signs_full_step {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) (c : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z-c) G ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => c-u z) (fun z => -G z) ∧
    (∀ z, PParabolic.Equation.pFlux p (-G z) = -PParabolic.Equation.pFlux p (G z)) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z, c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) = 0) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z-c) G φ.val z ∂volume.restrict U) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => c-u z) (fun z => -G z) φ.val z
        ∂volume.restrict U) =
        -(∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U)) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z-c) G φ.val z ∂volume.restrict U) = 0 ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => c-u z) (fun z => -G z) φ.val z
        ∂volume.restrict U) = 0) ∧
    PParabolic.IsWeakSupersolutionWith p U (fun z => u z-c) G ∧
      PParabolic.IsWeakSupersolutionWith p U (fun z => c-u z) (fun z => -G z) := by
  obtain ⟨hraw1,hraw2,hflux,htime,hshift,hneg⟩ :=
    dr92_signs_step p U hU u hu G hG c
  obtain ⟨hsuper1,hsuper2⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr92_signs_claim p U hU u hu G hG c
  have hEq := (weak_solution_raw_homogeneous_with_gradient p U hU u hu G hG).2
  refine ⟨hraw1,hraw2,hflux,htime,hshift,hneg,?_,hsuper1,hsuper2⟩
  intro φ
  exact ⟨by rw [hshift φ, hEq φ], by rw [hneg φ, hEq φ]; simp⟩

/-- Bochner Lebesgue traces on the coordinate cube agree with the Fubini
sections and retain their almost-everywhere bounds. -/
private theorem dr92_trace_open_step {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hDU : closure D ×ˢ Icc a b ⊆ U) :
    ∃ F : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure D),
      IntegrableOn F (Ioo a b) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a b),
        (F s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => u (x,s)) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a b),
        Tendsto (fun ρ : ℝ => ⨍ t in Metric.closedBall s ρ,
          ‖(Ioo a b).indicator F t - F s‖) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ m M : ℝ,
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
          m ≤ u z ∧ u z ≤ M) →
        ∀ᵐ s ∂volume.restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            m ≤ (F s : PParabolic.Space n → ℝ) x ∧ (F s : PParabolic.Space n → ℝ) x ≤ M) ∧
      (∀ F' : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure D),
        (∀ᵐ s ∂volume.restrict (Ioo a b),
          (F' s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => u (x,s)) →
        F' =ᵐ[volume.restrict (Ioo a b)] F) := by
  obtain ⟨F, hF, hsec, hLeb, hbound, huniq⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.weak_solution_bochner_trace p U u hu
      D hD hDc a b hab hDU
  refine ⟨F, hF, hsec, ?_, hbound, huniq⟩
  filter_upwards [hLeb] with s hs
  exact hs.1

/-- The trace and bound-transfer assertion for the source's finite cube. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr92_trace_step {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (y : PParabolic.Space n) (R : ℝ) (_hR : 0 < R)
    (a b : ℝ) (hab : a < b)
    (hDU : closure (Metric.ball y R) ×ˢ Icc a b ⊆ U) :
    ∃ F : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)),
      IntegrableOn F (Ioo a b) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a b),
        (F s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)]
          fun x => u (x,s)) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a b),
        Tendsto (fun ρ : ℝ => ⨍ t in Metric.closedBall s ρ,
          ‖(Ioo a b).indicator F t - F s‖) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ m M : ℝ,
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Metric.ball y R) a b,
          m ≤ u z ∧ u z ≤ M) →
        ∀ᵐ s ∂volume.restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R),
            m ≤ (F s : PParabolic.Space n → ℝ) x ∧ (F s : PParabolic.Space n → ℝ) x ≤ M) ∧
      (∀ F' : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)),
        (∀ᵐ s ∂volume.restrict (Ioo a b),
          (F' s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)]
            fun x => u (x,s)) →
        F' =ᵐ[volume.restrict (Ioo a b)] F) := by
  let D := Metric.ball y R
  have hD : IsOpen D := Metric.isOpen_ball
  have hDc : IsCompact (closure D) := Metric.isBounded_ball.isCompact_closure
  exact Wiener.Resolutivity.Regularity.dr92_trace_open_step p U u hu D hD hDc a b hab hDU

/-- The finite-cylinder trace assertion for the sign-change estimate. -/
private theorem dr92_trace_full_step {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (y : PParabolic.Space n) (R : ℝ) (_hR : 0 < R)
    (a b : ℝ) (hab : a < b)
    (hDU : closure (Metric.ball y R) ×ˢ Icc a b ⊆ U) :
    ∃ F : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)),
      IntegrableOn F (Ioo a b) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a b),
        (F s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)]
          fun x => u (x,s)) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a b),
        Tendsto (fun ρ : ℝ => ⨍ t in Metric.closedBall s ρ,
          ‖(Ioo a b).indicator F t - F s‖) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ m M : ℝ,
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Metric.ball y R) a b,
          m ≤ u z ∧ u z ≤ M) →
        ∀ᵐ s ∂volume.restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R),
            m ≤ (F s : PParabolic.Space n → ℝ) x ∧ (F s : PParabolic.Space n → ℝ) x ≤ M) ∧
      (∀ F' : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)),
        (∀ᵐ s ∂volume.restrict (Ioo a b),
          (F' s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)]
            fun x => u (x,s)) →
        F' =ᵐ[volume.restrict (Ioo a b)] F) := by
  exact PParabolic.Regularity.Internal.Resolutivity.Regularity.dr92_trace_step p U u hu y R _hR a b hab hDU

/-- Sign changes for every constant and almost-everywhere bounded `L¹`
Lebesgue traces on a finite cube. -/
private theorem dr92_complete {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (y : PParabolic.Space n) (R : ℝ) (hR : 0 < R)
    (a b : ℝ) (hab : a < b)
    (hDU : closure (Metric.ball y R) ×ˢ Icc a b ⊆ U) :
    (∀ c : ℝ,
      PParabolic.IsWeakSupersolutionWith p U (fun z => u z-c) G ∧
        PParabolic.IsWeakSupersolutionWith p U (fun z => c-u z) (fun z => -G z)) ∧
    ∃ F : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)),
      IntegrableOn F (Ioo a b) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a b),
        (F s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)]
          fun x => u (x,s)) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a b),
        Tendsto (fun ρ : ℝ => ⨍ t in Metric.closedBall s ρ,
          ‖(Ioo a b).indicator F t - F s‖) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ m M : ℝ,
        (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Metric.ball y R) a b,
          m ≤ u z ∧ u z ≤ M) →
        ∀ᵐ s ∂volume.restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R),
            m ≤ (F s : PParabolic.Space n → ℝ) x ∧ (F s : PParabolic.Space n → ℝ) x ≤ M) ∧
      (∀ F' : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)),
        (∀ᵐ s ∂volume.restrict (Ioo a b),
          (F' s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (Metric.ball y R)]
            fun x => u (x,s)) →
        F' =ᵐ[volume.restrict (Ioo a b)] F) := by
  refine ⟨?_, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr92_trace_step p U u hu y R hR a b hab hDU⟩
  intro c
  exact PParabolic.Regularity.Internal.Resolutivity.Regularity.dr92_signs_claim p U hU u hu G hG c

end Wiener.Resolutivity.Regularity
