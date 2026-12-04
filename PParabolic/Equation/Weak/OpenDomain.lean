/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.LocalSobolevCoherence
public import PParabolic.Equation.Scaling.Equation
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.IsWeakSupersolutionOn
end Wiener.LocalEnergy.Weak.IsWeakSupersolutionOn

public section
noncomputable section
open Set MeasureTheory
namespace Wiener.LocalEnergy.Weak

@[expose] def _root_.PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  AEStronglyMeasurable G (volume.restrict U) ∧
  ∀ (D : Set (PParabolic.Space n)), IsOpen D → ∀ b c : ℝ, b < c →
    IsCompact (closure (PParabolic.spaceTimeCylinder D b c)) → closure (PParabolic.spaceTimeCylinder D b c) ⊆ U →
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u G

@[expose] def _root_.PParabolic.IsWeakSupersolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) : Prop :=
  PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u ∧
  ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ φ.val y) →
      0 ≤ ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y

@[expose] def _root_.PParabolic.IsWeakSubsolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) : Prop :=
  PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u ∧
  ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ φ.val y) →
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) ≤ 0

@[expose] def _root_.PParabolic.IsWeakSolution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) : Prop :=
  PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u ∧
  ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0

@[expose] def _root_.PParabolic.IsPParabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) : Prop :=
  ContinuousOn u U ∧ PParabolic.IsWeakSolution p U u

/-- Assuming `hu` states that `u` is a weak supersolution on the open set `U`,
there is a coherent gradient for which every weak integrand is integrable and
represented by a positive linear functional on smooth tests. -/
theorem _root_.PParabolic.IsWeakSupersolution.Internal.exists_positive_residual {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U)) ∧
      ∃ L : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ,
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, L φ = ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ φ.val y) → 0 ≤ L φ) := by
  obtain ⟨H, hHm, hHE, _, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu.1
  obtain ⟨G, hG, hpos⟩ := hu.2
  have hint (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) :=
    (huniq G hG.1 hG.2).2 φ φ.property.1 φ.property.2.1 φ.property.2.2 |>.1
  have hadd (φ ψ : PParabolic.Analysis.smoothTestSubmodule U) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (φ + ψ) = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ + PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ := by
    funext y
    have hφ := φ.property.1.differentiable (by simp)
    have hψ := ψ.property.1.differentiable (by simp)
    have ht : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ.val + ψ.val) y =
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y + PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y := by
      change fderiv ℝ (φ.val + ψ.val) y (0, 1) = _
      rw [fderiv_add (hφ y) (hψ y)]
      rfl
    have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ.val + ψ.val) y =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y + PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y := by
      apply PiLp.ext
      intro i
      change fderiv ℝ (φ.val + ψ.val) y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
      rw [fderiv_add (hφ y) (hψ y)]
      rfl
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, ht, hg, inner_add_right, Pi.add_apply]
    ring_nf
  have hsmul (c : ℝ) (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (c • φ) = c • PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ := by
    funext y
    have ht : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (c • φ.val) y =
        c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y := by
      change fderiv ℝ (c • φ.val) y (0, 1) = _
      rw [fderiv_const_smul (φ.property.1.differentiable (by simp) y)]
      rfl
    have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (c • φ.val) y =
        c • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y := by
      apply PiLp.ext
      intro i
      change fderiv ℝ (c • φ.val) y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
      rw [fderiv_const_smul (φ.property.1.differentiable (by simp) y)]
      rfl
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, ht, hg, inner_smul_right, Pi.smul_apply, smul_eq_mul]
    ring_nf
  let L : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ := {
    toFun := fun φ => ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y
    map_add' := fun φ ψ => by
      change (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (φ.val + ψ.val) y) = _
      rw [hadd]
      exact integral_add (hint φ) (hint ψ)
    map_smul' := fun c φ => by
      change (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (c • φ.val) y) = c • _
      rw [hsmul]
      exact integral_smul c _ }
  exact ⟨G, hG, hint, L, fun _ => rfl, hpos⟩

private theorem map_affine_open {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (r s b : ℝ) (hr : 0 < r) (hs : 0 < s) :
    Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s)
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s ⁻¹' U)) =
      ENNReal.ofReal ((r ^ n * s)⁻¹) • volume.restrict U := by
  have hglobal := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict (0 : PParabolic.Space n) b hr hs univ univ
  simp only [preimage_univ, Measure.restrict_univ] at hglobal
  change Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s) volume = _ at hglobal
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) b hr hs).restrict_map volume U
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv] at hm
  rw [← hm, hglobal, Measure.restrict_smul, ← Measure.volume_eq_prod]

private theorem affine_open_energy {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (q r s b : ℝ) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s ⁻¹' U)
        (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b r s q u) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s ⁻¹' U)
        (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b r s q u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b r s q G) := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b hr hs
  let ex := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph (0 : PParabolic.Space n) hr
  have hm := map_affine_open U r s b hr hs
  have hv : AEStronglyMeasurable (u ∘ e)
      (volume.restrict (e ⁻¹' U)) := by
    apply (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) b hr hs).measurableEmbedding.aestronglyMeasurable_map_iff.mp
    change AEStronglyMeasurable _ (Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s)
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s ⁻¹' U)))
    rw [hm]
    exact hu.smul_measure _
  have hg : AEStronglyMeasurable (G ∘ e)
      (volume.restrict (e ⁻¹' U)) := by
    apply (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) b hr hs).measurableEmbedding.aestronglyMeasurable_map_iff.mp
    change AEStronglyMeasurable _ (Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s)
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s ⁻¹' U)))
    rw [hm]
    exact hG.1.smul_measure _
  have henergy (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a c : ℝ) (hac : a < c)
      (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D a c)))
      (hsub : closure (PParabolic.spaceTimeCylinder D a c) ⊆ e ⁻¹' U) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b r s q u)
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b r s q G) := by
    have hpre : e ⁻¹' PParabolic.spaceTimeCylinder (ex '' D) (b+s*a) (b+s*c) = PParabolic.spaceTimeCylinder D a c := by
      change PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s ⁻¹' _ = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affine_cylinder_preimage 0 b hs]
      have hD' : PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 r ⁻¹' (ex '' D) = D := ex.injective.preimage_image D
      rw [hD']
      congr 1 <;> field_simp <;> ring
    have him : e '' PParabolic.spaceTimeCylinder D a c = PParabolic.spaceTimeCylinder (ex '' D) (b+s*a) (b+s*c) := by
      rw [← hpre, e.image_preimage]
    have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder (ex '' D) (b+s*a) (b+s*c))) := by
      rw [← him, ← e.image_closure]
      exact hc.image e.continuous
    have hsubset : closure (PParabolic.spaceTimeCylinder (ex '' D) (b+s*a) (b+s*c)) ⊆ U := by
      rw [← him, ← e.image_closure]
      rintro _ ⟨y, hy, rfl⟩
      exact hsub hy
    have he := hG.2 (ex '' D) (ex.isOpenMap D hD) (b+s*a) (b+s*c)
      (by linarith only [mul_lt_mul_of_pos_left hac hs]) hcompact hsubset
    have ht := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled he (0 : PParabolic.Space n) b hr hs hq
    have hD' : PParabolic.Equation.LocalEnergy.Scaling.affineSpace 0 r ⁻¹' (ex '' D) = D := ex.injective.preimage_image D
    have ha : (b+s*a-b)/s = a := by field_simp; ring
    have hc' : (b+s*c-b)/s = c := by field_simp; ring
    rw [hD', ha, hc'] at ht
    exact ht
  refine ⟨⟨hv.const_smul q⁻¹, ?_⟩, hg.const_smul (r/q), henergy⟩
  intro D hD a c hac hc hsub
  have hb : Bornology.IsBounded D :=
    (hc.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hac)
  obtain ⟨z, hz, hzu⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (henergy D hD a c hac hc hsub)) hD hb)
  exact ⟨z, hz, by filter_upwards [hzu] with t ht; exact ht.1⟩

private theorem pushedTest_open_mem {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (r s b : ℝ) (hr : 0 < r) (hs : 0 < s)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s ⁻¹' U)) :
    PParabolic.Equation.LocalEnergy.Scaling.pushedTest 0 b r s φ ∈ PParabolic.Analysis.smoothTestSubmodule U := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b hr hs
  have he : PParabolic.Equation.LocalEnergy.Scaling.pushedTest 0 b r s φ = φ.val ∘ e.symm := by
    funext z
    rw [Function.comp_apply, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
    rfl
  refine ⟨φ.property.1.comp ?_, ?_, ?_⟩
  · fun_prop
  · rw [he]
    exact φ.property.2.1.comp_homeomorph e.symm
  · rw [he, tsupport_comp_eq_preimage]
    intro z hz
    have hm := φ.property.2.2 hz
    change e (e.symm z) ∈ U at hm
    simpa only [e.apply_symm_apply] using hm

private theorem integral_affine_open_residual {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (q r s b : ℝ) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hscale : s * q ^ (p.val - 2) / r ^ p.val = 1)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s ⁻¹' U)) :
    (∫ y in PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s ⁻¹' U,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 b r s q u)
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b r s q G) φ y) =
    (q * r ^ n)⁻¹ * ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.LocalEnergy.Scaling.pushedTest 0 b r s φ) y := by
  simp_rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p (0 : PParabolic.Space n) b hr hs hq hscale u G φ.property.1]
  rw [integral_const_mul]
  have hi := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv (0 : PParabolic.Space n) b hr hs).measurableEmbedding.integral_map
    (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s ⁻¹' U))
    (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.LocalEnergy.Scaling.pushedTest 0 b r s φ))
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv] at hi
  rw [map_affine_open U r s b hr hs, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr (mul_pos (pow_pos hr n) hs)).le] at hi
  simp only [smul_eq_mul] at hi
  rw [← hi]
  field_simp

/-- Assuming `hu` gives a weak supersolution, `hG` its coherent spatial
gradient, and `hμu` a locally finite measure representing the weak integrand,
intrinsic scaling constructs a representing measure on the transformed open
domain with the exact scaling formula. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.intrinsic_scaling_open_measure {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (μu : Measure U) [IsLocallyFiniteMeasure μu]
    (hμu : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = ∫ y : U, φ.val y.val ∂μu)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime 0 b r s
    let V := T ⁻¹' U
    let v : PParabolic.Space n × ℝ → ℝ := fun y => q⁻¹ * u (T y)
    PParabolic.IsWeakSupersolution p V v ∧
    (PParabolic.IsWeakSolution p U u → PParabolic.IsWeakSolution p V v) ∧
    ∃ μv : Measure V, IsLocallyFiniteMeasure μv ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V v G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
          (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y) = ∫ y : V, φ.val y.val ∂μv) ∧
      ∀ F : Set (PParabolic.Space n × ℝ), MeasurableSet F → F ⊆ V →
        μv (Subtype.val ⁻¹' F) = ENNReal.ofReal ((q * r ^ n)⁻¹) *
          μu (Subtype.val ⁻¹' (T '' F)) := by
  let s := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hscale : s * q ^ (p.val - 2) / r ^ p.val = 1 := by
    have he : q ^ (2 - p.val) * q ^ (p.val - 2) = 1 := by
      rw [← Real.rpow_add hq]
      have hz : 2 - p.val + (p.val - 2) = 0 := by ring
      rw [hz, Real.rpow_zero]
    dsimp only [s]
    rw [mul_right_comm, he, one_mul, div_self (Real.rpow_pos_of_pos hr _).ne']
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  let V := T ⁻¹' U
  let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) b r s q u
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) b hr hs
  let eu : V ≃ₜ U := e.sets rfl
  have hV : IsOpen V := hU.preimage e.continuous
  have hc : 0 < (q * r ^ n)⁻¹ := inv_pos.mpr (mul_pos hq (pow_pos hr n))
  have hψ (φ : PParabolic.Analysis.smoothTestSubmodule V) : PParabolic.Equation.LocalEnergy.Scaling.pushedTest 0 b r s φ ∈ PParabolic.Analysis.smoothTestSubmodule U :=
    Wiener.LocalEnergy.Weak.pushedTest_open_mem U r s b hr hs φ
  let ψ (φ : PParabolic.Analysis.smoothTestSubmodule V) : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest 0 b r s φ, hψ φ⟩
  have hres (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (φ : PParabolic.Analysis.smoothTestSubmodule V) :
      (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b r s q H) φ y) =
      (q * r ^ n)⁻¹ * ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H (ψ φ) y :=
    Wiener.LocalEnergy.Weak.integral_affine_open_residual p U u H q r s b hq hr hs hscale φ
  have hv : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V v :=
    (Wiener.LocalEnergy.Weak.affine_open_energy p U u G hu.1.1 hG q r s b hq hr hs).1
  refine ⟨⟨hv, ?_⟩, ?_, ?_⟩
  · obtain ⟨H, hH, hpos⟩ := hu.2
    refine ⟨PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b r s q H,
      (Wiener.LocalEnergy.Weak.affine_open_energy p U u H hu.1.1 hH q r s b hq hr hs).2, ?_⟩
    intro φ hφ
    change 0 ≤ ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b r s q H) φ y
    rw [hres]
    exact mul_nonneg hc.le (hpos (ψ φ) (fun y => hφ _))
  · intro hsol
    obtain ⟨H, hH, heq⟩ := hsol.2
    refine ⟨hv, PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b r s q H,
      (Wiener.LocalEnergy.Weak.affine_open_energy p U u H hu.1.1 hH q r s b hq hr hs).2, ?_⟩
    intro φ
    change (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b r s q H) φ y) = 0
    rw [hres, heq, mul_zero]
  · let μ0 : Measure V := μu.map eu.symm
    let : LocallyCompactSpace V := hV.locallyCompactSpace
    let : IsFiniteMeasureOnCompacts μ0 := Measure.IsFiniteMeasureOnCompacts.map μu eu.symm
    let μv : Measure V := ENNReal.ofReal ((q * r ^ n)⁻¹) • μ0
    have hloc : IsLocallyFiniteMeasure μv := by
      refine ⟨fun x => ?_⟩
      obtain ⟨S, hS, hmS⟩ := μ0.finiteAt_nhds x
      refine ⟨S, hS, ?_⟩
      change ENNReal.ofReal ((q * r ^ n)⁻¹) * μ0 S < ⊤
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmS
    refine ⟨μv, hloc, ⟨PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b r s q G,
      (Wiener.LocalEnergy.Weak.affine_open_energy p U u G hu.1.1 hG q r s b hq hr hs).2, ?_⟩, ?_⟩
    · intro φ
      change (∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 b r s q G) φ y) =
        ∫ y : V, φ.val y.val ∂μv
      rw [hres, hμu]
      change _ = ∫ y : V, φ.val y.val ∂(ENNReal.ofReal ((q * r ^ n)⁻¹) • μu.map eu.symm)
      rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le,
        eu.symm.measurableEmbedding.integral_map]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with y
      change PParabolic.Equation.LocalEnergy.Scaling.pushedTest 0 b r s φ y.val = φ.val (e.symm y.val)
      rw [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
      rfl
    · intro F _hF _hFV
      change ENNReal.ofReal ((q * r ^ n)⁻¹) *
        (μu.map eu.symm) (Subtype.val ⁻¹' F) = _
      rw [← eu.symm.toMeasurableEquiv_coe, MeasurableEquiv.map_apply]
      congr 1
      apply congrArg μu
      ext y
      change (e.symm y.val ∈ F) ↔ y.val ∈ T '' F
      constructor
      · intro hy
        exact ⟨e.symm y.val, hy, e.apply_symm_apply y.val⟩
      · rintro ⟨x, hx, hxy⟩
        have hexy : e x = y.val := hxy
        rw [← hexy, e.symm_apply_apply]
        exact hx

end Wiener.LocalEnergy.Weak


-- A weak supersolution determines a positive linear functional on smooth tests.
example {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ∃ L : PParabolic.Analysis.smoothTestSubmodule U →ₗ[ℝ] ℝ,
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U, (∀ y, 0 ≤ φ.val y) → 0 ≤ L φ := by
  obtain ⟨_, _, _, L, _, hpos⟩ := (PParabolic.IsWeakSupersolution.Internal.exists_positive_residual (hu := hu) p U hU u)
  exact ⟨L, hpos⟩

-- Intrinsic scaling preserves the weak supersolution on the transformed open set.
example {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (μu : Measure U) [IsLocallyFiniteMeasure μu]
    (hμu : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = ∫ y : U, φ.val y.val ∂μu)
    (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    PParabolic.IsWeakSupersolution p (T ⁻¹' U) (fun y => q⁻¹ * u (T y)) :=
  (PParabolic.Equation.Internal.LocalEnergy.Weak.intrinsic_scaling_open_measure p U hU u hu G hG μu hμu q r b hq hr).1
