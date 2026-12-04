/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Dirichlet.BoxUnion.UseRawSupersolution
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Regularity.Singular.GoodBottomComparisonSource
public import PParabolic.Equation.Weak.PrimitiveDifference.Constant
public import PParabolic.Regularity.Continuity.LowerTruncationEnergy
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Supersolutions.LocalRestriction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped NNReal

namespace Wiener.Resolutivity.Dirichlet

private theorem integral_add_zero_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hg : Integrable g μ)
    (hzero : (∫ x, g x ∂μ) = 0) :
    (∫ x, f x + g x ∂μ) = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_add hf hg, hzero, add_zero]
  · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf),
      integral_undef hf]

private theorem integral_const_mul_testTimeDerivative_open {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {φ : PParabolic.Analysis.smoothTestSubmodule U} (k : ℝ) :
    (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) = 0 := by
  have hglobalProd : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
      ∂(volume : Measure (PParabolic.Space n)).prod volume) = 0 := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ k
  have hglobal : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) = 0 := by
    rw [Measure.volume_eq_prod]
    exact hglobalProd
  have hrestrict : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) =
      ∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun hm => hz (φ.property.2.2 hm))
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd, zero_apply, mul_zero]
  rw [hrestrict]
  exact hglobal

private theorem integral_weakIntegrand_add_const_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (k : ℝ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => v y + k) G φ.val z ∂volume.restrict U) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z ∂volume.restrict U := by
  have hprod : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
      ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ
  have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) volume := by
    rw [Measure.volume_eq_prod]
    exact hprod
  have hi : Integrable (fun z => (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      (volume.restrict U) :=
    (hglobal.mono_measure Measure.restrict_le_self).const_mul (-k)
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => v y + k) G φ.val =ᵐ[volume.restrict U]
      fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z + (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    filter_upwards [] with z
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    ring
  rw [integral_congr_ae heq]
  exact integral_add_zero_local _ _ hi
    (integral_const_mul_testTimeDerivative_open (φ := φ) (-k))

private theorem rawEnergy_add_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (k : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z + k) G := by
  refine ⟨h.1.add aestronglyMeasurable_const, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := (h.2.2 D hD hDc a b hab hDU))
    (hDc.isBounded.subset subset_closure) k)

private theorem raw_super_add_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G) (k : ℝ) :
    PParabolic.IsWeakSupersolutionWith p U (fun z => u z + k) G := by
  refine ⟨rawEnergy_add_const h.1 k, ?_⟩
  intro φ hφ
  rw [integral_weakIntegrand_add_const_open]
  exact h.2 φ hφ

/-- A bounded family of weak solutions admits raw gradients satisfying the
cutoff estimate and uniform local gradient and flux bounds. The constant is
chosen before the dimension and solution data. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_local_energy (p : PParabolic.Exponent) :
    ∃ CDR : ℝ, 0 < CDR ∧
      ∀ {n : ℕ} (_hn : 1 ≤ n)
        (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (M : ℝ) (_hM : 0 ≤ M)
        (u : ℕ → PParabolic.Space n × ℝ → ℝ)
        (_hu : ∀ j, PParabolic.IsWeakSolution p U (u j))
        (_hbound : ∀ j, ∀ᵐ z ∂volume.restrict U, |u j z| ≤ M)
        (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K) (_hKU : K ⊆ U),
      ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j) ∧
          PParabolic.IsWeakSupersolutionWith p U (u j) (G j)) ∧
        ∃ C : ℝ, 0 ≤ C ∧
          (∀ j,
            Integrable (fun z => ‖G j z‖ ^ p.val) (volume.restrict K) ∧
            (∫ z in K, ‖G j z‖ ^ p.val) ≤ C ∧
            Integrable (fun z => ‖PParabolic.Equation.pFlux p (G j z)‖ ^ (p.val / (p.val - 1)))
              (volume.restrict K) ∧
            (∫ z in K, ‖PParabolic.Equation.pFlux p (G j z)‖ ^ (p.val / (p.val - 1))) ≤ C) ∧
          (∀ (j : ℕ) (x₀ : PParabolic.Space n) (R a b k : ℝ),
            0 < R → a < b →
            {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} ×ˢ Ioo a b ⊆ U →
            ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0),
            LipschitzWith L ζ →
            (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
            (∀ t ∈ Icc a b,
              tsupport (fun x : PParabolic.Space n => ζ (x, t)) ⊆
                closure {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R}) →
            (∀ x, ζ (x, a) = 0) →
            (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
              ∀ c d : ℝ, c < d → closure D ×ˢ Icc c d ⊆ U →
                ∀ᵐ t ∂volume.restrict (Ioo c d),
                  PParabolic.FunctionSpaces.HasWeakGradientOn D
                    (fun x => max (k - u j (x, t)) 0)
                    (fun x i => if u j (x, t) < k then -G j (x, t) i else 0)) ∧
            (let D : Set (PParabolic.Space n) :=
              {x | ∀ i, |x i - x₀ i| < R};
              (essSup (fun t => ∫⁻ x in D,
                ENNReal.ofReal (ζ (x, t)^(max p.val 2) *
                  (max (k - u j (x, t)) 0)^2))
                (volume.restrict (Ioo a b)) +
              ∫⁻ z, ENNReal.ofReal
                (ζ z^(max p.val 2) *
                  ‖if u j z < k then -G j z else 0‖^p.val)
                ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤
              ENNReal.ofReal CDR *
                ∫⁻ z, ENNReal.ofReal
                  ((max (k - u j z) 0)^p.val * ζ z^((max p.val 2) - p.val) *
                      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z‖^p.val +
                    (max (k - u j z) 0)^2 * ζ z^((max p.val 2) - 1) *
                      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ z|)
                  ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))) := by
  obtain ⟨CDR, hCDR, hDR1⟩ :=
    PParabolic.Regularity.Internal.dr1_lower_truncation_energy p (max p.val 2) le_rfl
  refine ⟨CDR, hCDR, ?_⟩
  intro n _hn U _hU M _hM u _hu _hbound K _hK _hKU
  obtain ⟨G, hG⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.solution_raw_gradients p U u _hu
  obtain ⟨C, hC, henergy⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_gradient_power_compact p U _hU (2 * M) K _hK _hKU
  refine ⟨G, (fun j => ⟨(hG j).1, (hG j).2.1⟩), C, hC, ?_, ?_⟩
  · intro j
    have hraw : PParabolic.IsWeakSupersolutionWith p U (fun z => u j z + M) (G j) :=
      Wiener.Resolutivity.Dirichlet.raw_super_add_const (hG j).2.1 M
    have hshiftBound : ∀ᵐ z ∂volume.restrict U,
        0 ≤ u j z + M ∧ u j z + M ≤ 2 * M := by
      filter_upwards [_hbound j] with z hz
      have hz' := abs_le.mp hz
      constructor
      · linarith only [_hM, hz'.1]
      · linarith only [_hM, hz'.2]
    obtain ⟨hi, hInt⟩ := henergy (fun z => u j z + M) (G j) hraw hshiftBound
    have hpoint (z : PParabolic.Space n × ℝ) :
        ‖PParabolic.Equation.pFlux p (G j z)‖ ^ (p.val / (p.val - 1)) = ‖G j z‖ ^ p.val := by
      rw [PParabolic.Equation.Internal.norm_pFlux, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      exact p.real_holder_conjugate.sub_one_mul_conj
    have hfluxIntegrable : Integrable
        (fun z => ‖PParabolic.Equation.pFlux p (G j z)‖ ^ (p.val / (p.val - 1)))
        (volume.restrict K) := by
      apply hi.congr
      exact Filter.Eventually.of_forall fun z => (hpoint z).symm
    refine ⟨hi, hInt, hfluxIntegrable, ?_⟩
    calc
      (∫ z in K, ‖PParabolic.Equation.pFlux p (G j z)‖ ^ (p.val / (p.val - 1)))
          = ∫ z in K, ‖G j z‖ ^ p.val := by
              apply setIntegral_congr_ae _hK.measurableSet
              exact Filter.Eventually.of_forall fun z _hz => hpoint z
      _ ≤ C := hInt
  · intro j x₀ R a b k hR hab hQ ζ L hζ hζ01 hζsupp hζbottom
    exact hDR1 n _hn U _hU (u j) (G j) (hG j).2.1 x₀ R a b k hR hab hQ
      ζ L hζ hζ01 hζsupp hζbottom

end Wiener.Resolutivity.Dirichlet
