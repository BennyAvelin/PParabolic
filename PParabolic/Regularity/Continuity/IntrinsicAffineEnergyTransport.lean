/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Equation.Scaling.Integrals
import PParabolic.Equation.Scaling.Norms
import PParabolic.Regularity.Continuity.LocalSourceBounds
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_jacobian {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (y : PParabolic.Space n) (r s b : ℝ) (hr : 0 < r) (hs : 0 < s) :
    Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s)
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s ⁻¹' U)) =
      ENNReal.ofReal ((r ^ n * s)⁻¹) • volume.restrict U := by
  have hglobal := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict y b hr hs univ univ
  simp only [preimage_univ, Measure.restrict_univ] at hglobal
  change Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s) volume = _ at hglobal
  have hm := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv y b hr hs).restrict_map volume U
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv] at hm
  rw [← hm, hglobal, Measure.restrict_smul, ← Measure.volume_eq_prod]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.affineSpace_volume_image {n : ℕ} (y : PParabolic.Space n) (r : ℝ)
    (hr : 0 < r) (D : Set (PParabolic.Space n)) :
    volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D) = ENNReal.ofReal (r ^ n) * volume D := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr
  have hpre := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace y hr (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D)
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D) = D :=
    e.injective.preimage_image D
  rw [he] at hpre
  have hfac : ENNReal.ofReal (r ^ n) * ENNReal.ofReal ((r ^ n)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (le_of_lt (pow_pos hr n)), mul_inv_cancel₀ (pow_pos hr n).ne',
      ENNReal.ofReal_one]
  calc
    volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D) =
        1 * volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D) := by simp
    _ = (ENNReal.ofReal (r ^ n) * ENNReal.ofReal ((r ^ n)⁻¹)) *
          volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D) := by rw [hfac]
    _ = ENNReal.ofReal (r ^ n) *
          (ENNReal.ofReal ((r ^ n)⁻¹) * volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D)) := by ac_rfl
    _ = ENNReal.ofReal (r ^ n) * volume D := by rw [← hpre]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.affineSpaceTime_volume_image {n : ℕ} (y : PParabolic.Space n) (s r τ : ℝ)
    (hr : 0 < r) (hτ : 0 < τ) (E : Set (PParabolic.Space n × ℝ)) :
    volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' E) =
      ENNReal.ofReal (r ^ n * τ) * volume E := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hr hτ
  have hglobal := PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_jacobian (Set.univ : Set (PParabolic.Space n × ℝ))
    y r τ s hr hτ
  simp only [preimage_univ, Measure.restrict_univ] at hglobal
  have hmap := e.toMeasurableEquiv.map_apply (μ := volume)
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' E)
  change Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ) volume
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' E) =
    volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ ⁻¹'
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' E)) at hmap
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ ⁻¹'
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' E) = E := e.injective.preimage_image E
  rw [hglobal, he] at hmap
  change ENNReal.ofReal ((r ^ n * τ)⁻¹) *
      volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' E) = volume E at hmap
  have hfac : ENNReal.ofReal (r ^ n * τ) * ENNReal.ofReal ((r ^ n * τ)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (le_of_lt (mul_pos (pow_pos hr n) hτ)),
      mul_inv_cancel₀ (mul_pos (pow_pos hr n) hτ).ne', ENNReal.ofReal_one]
  calc
    volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' E) =
        1 * volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' E) := by simp
    _ = (ENNReal.ofReal (r ^ n * τ) * ENNReal.ofReal ((r ^ n * τ)⁻¹)) *
          volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' E) := by rw [hfac]
    _ = ENNReal.ofReal (r ^ n * τ) *
          (ENNReal.ofReal ((r ^ n * τ)⁻¹) *
            volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' E)) := by ac_rfl
    _ = ENNReal.ofReal (r ^ n * τ) * volume E := by rw [← hmap]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_cylinder_image {n : ℕ} (y : PParabolic.Space n) (s r τ : ℝ)
    (hr : 0 < r) (hτ : 0 < τ) (D : Set (PParabolic.Space n)) (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' PParabolic.spaceTimeCylinder D a b =
      PParabolic.spaceTimeCylinder (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D) (s + τ*a) (s + τ*b) := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hr hτ
  let es := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ ⁻¹'
      PParabolic.spaceTimeCylinder (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D) (s + τ*a) (s + τ*b) = PParabolic.spaceTimeCylinder D a b := by
    have hsp : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D) = D := by
      change es ⁻¹' es '' D = D
      exact es.injective.preimage_image D
    change (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D)) ×ˢ
      (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' Ioo (s + τ*a) (s + τ*b)) = _
    rw [hsp, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s hτ a b]
    rfl
  calc
    _ = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ ''
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ ⁻¹'
          PParabolic.spaceTimeCylinder (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D) (s + τ*a) (s + τ*b)) := by rw [hpre]
    _ = _ := e.image_preimage _

private theorem affine_compact_cylinder_image {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (y : PParabolic.Space n) (s r τ : ℝ) (hr : 0 < r) (hτ : 0 < τ)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)))
    (hsub : closure (PParabolic.spaceTimeCylinder D a b) ⊆
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ ⁻¹' U) :
    let D' := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' PParabolic.spaceTimeCylinder D a b =
        PParabolic.spaceTimeCylinder D' (s + τ*a) (s + τ*b) ∧
      IsOpen D' ∧ s + τ*a < s + τ*b ∧
      IsCompact (closure (PParabolic.spaceTimeCylinder D' (s + τ*a) (s + τ*b))) ∧
      closure (PParabolic.spaceTimeCylinder D' (s + τ*a) (s + τ*b)) ⊆ U := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hr hτ
  let D' := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D
  have him := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_cylinder_image y s r τ hr hτ D a b
  have hc' : IsCompact (closure (PParabolic.spaceTimeCylinder D' (s + τ*a) (s + τ*b))) := by
    rw [← him]
    change IsCompact (closure (e '' PParabolic.spaceTimeCylinder D a b))
    rw [← e.image_closure]
    exact hc.image e.continuous
  have hs' : closure (PParabolic.spaceTimeCylinder D' (s + τ*a) (s + τ*b)) ⊆ U := by
    rw [← him]
    change closure (e '' PParabolic.spaceTimeCylinder D a b) ⊆ U
    rw [← e.image_closure]
    rintro _ ⟨z, hz, rfl⟩
    exact hsub hz
  refine ⟨him, (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr).isOpenMap D hD,
    ?_, hc', hs'⟩
  nlinarith [mul_lt_mul_of_pos_left hab hτ]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_open_integral_change {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (y : PParabolic.Space n) (s r τ : ℝ) (hr : 0 < r) (hτ : 0 < τ)
    (f : PParabolic.Space n × ℝ → ℝ) :
    (∫ z in PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ ⁻¹' U,
      f (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ z)) =
      (r^n*τ)⁻¹ * ∫ z in U, f z := by
  have hm := integral_map_equiv
    (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ ⁻¹' U))
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv y s hr hτ) f
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv] at hm
  rw [← hm, PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_jacobian U y r τ s hr hτ, integral_smul_measure,
    ENNReal.toReal_ofReal (le_of_lt (inv_pos.mpr (mul_pos (pow_pos hr n) hτ))),
    smul_eq_mul]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_open_energy_translated {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (y : PParabolic.Space n) (q r s b : ℝ) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s ⁻¹' U)
        (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y b r s q u) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s ⁻¹' U)
        (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y b r s q u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y b r s q G) := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y b hr hs
  let ex := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr
  have hm := PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_jacobian U y r s b hr hs
  have hv : AEStronglyMeasurable (u ∘ e)
      (volume.restrict (e ⁻¹' U)) := by
    apply (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv y b hr hs).measurableEmbedding.aestronglyMeasurable_map_iff.mp
    change AEStronglyMeasurable _ (Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s)
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s ⁻¹' U)))
    rw [hm]
    exact hu.smul_measure _
  have hg : AEStronglyMeasurable (G ∘ e)
      (volume.restrict (e ⁻¹' U)) := by
    apply (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv y b hr hs).measurableEmbedding.aestronglyMeasurable_map_iff.mp
    change AEStronglyMeasurable _ (Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s)
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s ⁻¹' U)))
    rw [hm]
    exact hG.1.smul_measure _
  have henergy (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a c : ℝ) (hac : a < c)
      (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D a c)))
      (hsub : closure (PParabolic.spaceTimeCylinder D a c) ⊆ e ⁻¹' U) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y b r s q u)
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y b r s q G) := by
    have hpre : e ⁻¹' PParabolic.spaceTimeCylinder (ex '' D) (b+s*a) (b+s*c) = PParabolic.spaceTimeCylinder D a c := by
      change PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s ⁻¹' _ = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affine_cylinder_preimage y b hs]
      have hD' : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' (ex '' D) = D := ex.injective.preimage_image D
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
    have ht := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled he y b hr hs hq
    have hD' : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' (ex '' D) = D := ex.injective.preimage_image D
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


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.translated_pushedTest_open_mem {n : ℕ} (U : Set (PParabolic.Space n × ℝ))
    (y : PParabolic.Space n) (r s b : ℝ) (hr : 0 < r) (hs : 0 < s)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s ⁻¹' U)) :
    PParabolic.Equation.LocalEnergy.Scaling.pushedTest y b r s φ ∈ PParabolic.Analysis.smoothTestSubmodule U := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y b hr hs
  have he : PParabolic.Equation.LocalEnergy.Scaling.pushedTest y b r s φ = φ.val ∘ e.symm := by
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

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_translated_affine_open_residual {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (y : PParabolic.Space n) (q r s b : ℝ) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hscale : s * q ^ (p.val - 2) / r ^ p.val = 1)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s ⁻¹' U)) :
    (∫ z in PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s ⁻¹' U,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y b r s q u)
        (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y b r s q G) φ z) =
    (q * r ^ n)⁻¹ * ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.LocalEnergy.Scaling.pushedTest y b r s φ) z := by
  simp_rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p y b hr hs hq hscale u G φ.property.1]
  rw [integral_const_mul]
  have hi := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeEquiv y b hr hs).measurableEmbedding.integral_map
    (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s ⁻¹' U))
    (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.LocalEnergy.Scaling.pushedTest y b r s φ))
  simp only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceTimeEquiv] at hi
  rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_jacobian U y r s b hr hs, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr (mul_pos (pow_pos hr n) hs)).le] at hi
  simp only [smul_eq_mul] at hi
  rw [← hi]
  field_simp


/-- Intrinsic scaling of the weak supersolution, including the literal pullback gradient. -/
private theorem intrinsic_scaling_translated {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (y : PParabolic.Space n) (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s
    PParabolic.IsWeakSupersolution p (T ⁻¹' U) (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y b r s q u) := by
  let s := q ^ (2 - p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hscale : s * q ^ (p.val - 2) / r ^ p.val = 1 := by
    have he : q ^ (2 - p.val) * q ^ (p.val - 2) = 1 := by
      rw [← Real.rpow_add hq]
      have hz : 2 - p.val + (p.val - 2) = 0 := by ring
      rw [hz, Real.rpow_zero]
    dsimp only [s]
    rw [mul_right_comm, he, one_mul, div_self (Real.rpow_pos_of_pos hr _).ne']
  obtain ⟨G, hG, hpos⟩ := hu.2
  have he := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_open_energy_translated p U u G hu.1.1 hG y q r s b hq hr hs
  refine ⟨he.1, PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y b r s q G, he.2, ?_⟩
  intro φ hφ
  let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest y b r s φ,
    PParabolic.Regularity.Internal.LocalEnergy.Weak.translated_pushedTest_open_mem U y r s b hr hs φ⟩
  change 0 ≤ ∫ z in PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y b r s ⁻¹' U,
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y b r s q u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y b r s q G) φ z
  rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_translated_affine_open_residual p U u G y q r s b hq hr hs hscale φ]
  exact mul_nonneg (inv_pos.mpr (mul_pos hq (pow_pos hr n))).le (hpos ψ (fun z => hφ _))

/-- The exact L1 trace average under translated intrinsic affine scaling. -/
private theorem affine_l1_trace_average {n : ℕ} (y : PParabolic.Space n) (s : ℝ)
    (r τ M : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hM : 0 < M)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (h : ℝ) (hh : 0 < h) :
    (1/h) * (∫ t in Ioo 0 h, ∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D,
      |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t) - M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) =
    ((r^n)⁻¹/M) * (1/(τ*h)) *
      (∫ t in Ioo s (s+τ*h), ∫ x in D, |u (x,t)-u0 x|) := by
  have hspace (t : ℝ) :
      (∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D,
        |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t) - M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) =
      (M⁻¹ * (r^n)⁻¹) * (∫ x in D, |u (x,s+τ*t)-u0 x|) := by
    have hf : (fun x => |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t) -
        M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) =
        fun x => M⁻¹*|u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x,s+τ*t) -
          u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)| := by
      funext x
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hM)]
    rw [hf, integral_const_mul]
    have hz := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace y hr D (fun z => |u (z,s+τ*t)-u0 z|)
    rw [hz]
    ring
  simp_rw [hspace]
  rw [integral_const_mul]
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' Ioo s (s+τ*h) = Ioo 0 h := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv s hτ]
    simp [hτ.ne']
  have htime := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineTime s hτ (Ioo s (s+τ*h))
    (fun t => ∫ x in D, |u (x,t)-u0 x|)
  rw [hpre] at htime
  simp only [PParabolic.Equation.LocalEnergy.Scaling.affineTime] at htime
  rw [htime]
  field_simp

/-- The literal L1 trace is preserved under the positive affine change. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_l1_trace_limit {n : ℕ} (y : PParabolic.Space n) (s : ℝ)
    (r τ M : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hM : 0 < M)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (ht : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-u0 x|) < ε*h) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo 0 h, ∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D,
        |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t) - M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) < ε*h := by
  let C := (r^n)⁻¹/M
  have hC : 0 < C := div_pos (inv_pos.mpr (pow_pos hr n)) hM
  intro ε hε
  obtain ⟨δ,hδ,havg⟩ := ht (ε/C) (div_pos hε hC)
  refine ⟨δ/τ, div_pos hδ hτ, ?_⟩
  intro h hh hhδ
  have hτh : 0 < τ*h := mul_pos hτ hh
  have hτhδ : τ*h < δ := by
    have hz := (lt_div_iff₀ hτ).mp hhδ
    nlinarith
  have hbound := havg (τ*h) hτh hτhδ
  have hdiv : (1/(τ*h))*(∫ t in Ioo s (s+τ*h), ∫ x in D, |u (x,t)-u0 x|) < ε/C := by
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ hτh]
    exact hbound
  have hscaled := mul_lt_mul_of_pos_left hdiv hC
  have hcancel : C*(ε/C) = ε := by field_simp
  rw [hcancel] at hscaled
  have heq := Wiener.LocalEnergy.Weak.affine_l1_trace_average y s r τ M hr hτ hM D u u0 h hh
  change (1/h) * _ = C * (1/(τ*h)) * _ at heq
  have hleft : (1/h) * (∫ t in Ioo 0 h, ∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D,
      |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t) - M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) < ε := by
    rw [heq]
    simpa only [mul_assoc] using hscaled
  rw [one_div, inv_mul_eq_div, div_lt_iff₀ hh] at hleft
  exact hleft

/-- Every almost-everywhere assertion transports across corresponding affine cylinders. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_ae_cylinder {n : ℕ} (y : PParabolic.Space n) (s : ℝ)
    (r τ : ℝ) (hr : 0 < r) (hτ : 0 < τ)
    (D : Set (PParabolic.Space n)) (I : Set ℝ) (P : PParabolic.Space n × ℝ → Prop) :
    (∀ᵐ z ∂volume.restrict ((PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D) ×ˢ
      (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' I)), P (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ z)) ↔
    (∀ᵐ z ∂volume.restrict (D ×ˢ I), P z) := by
  have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff y s hr hτ D I P
  simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using h

/-- The source fraction of the initial region above the level survives a positive affine map and height normalization. -/
private theorem affine_donor_fraction {n : ℕ} (y : PParabolic.Space n) (r M α : ℝ)
    (hr : 0 < r) (hM : 0 < M) (D : Set (PParabolic.Space n)) (u0 : PParabolic.Space n → ℝ)
    (hseed : ENNReal.ofReal α * volume D ≤ volume {x | x ∈ D ∧ M ≤ u0 x}) :
    ENNReal.ofReal α * volume (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D) ≤
      volume {x | x ∈ PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D ∧ 1 ≤ M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)} := by
  have hs : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' {x | x ∈ D ∧ M ≤ u0 x} =
      {x | x ∈ PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D ∧ 1 ≤ M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, inv_mul_eq_div, le_div_iff₀ hM, one_mul]
  have hvol := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace y hr D
  calc
    _ = ENNReal.ofReal ((r^n)⁻¹) * (ENNReal.ofReal α*volume D) := by rw [hvol]; ring
    _ ≤ ENNReal.ofReal ((r^n)⁻¹)*volume {x | x∈D ∧ M ≤ u0 x} :=
      mul_le_mul_of_nonneg_left hseed bot_le
    _ = _ := by rw [← PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace y hr, hs]

private theorem affine_donor_exact_scaling {n : ℕ} (y : PParabolic.Space n) (r M : ℝ)
    (hr : 0 < r) (hM : 0 < M) (D : Set (PParabolic.Space n)) (u0 : PParabolic.Space n → ℝ) :
    let A := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r
    let D₀ := {x | x ∈ A ⁻¹' D ∧ 1 ≤ M⁻¹*u0 (A x)}
    let D₁ := {z | z ∈ D ∧ M ≤ u0 z}
    A '' D₀ = D₁ ∧ volume D₁ = ENNReal.ofReal (r^n) * volume D₀ := by
  let A := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r
  let D₀ := {x | x ∈ A ⁻¹' D ∧ 1 ≤ M⁻¹*u0 (A x)}
  let D₁ := {z | z ∈ D ∧ M ≤ u0 z}
  have hpre : A ⁻¹' D₁ = D₀ := by
    ext x
    simp only [D₁, D₀, mem_preimage, mem_ofPred_eq, inv_mul_eq_div,
      le_div_iff₀ hM, one_mul]
  have himage : A '' D₀ = D₁ := by
    have h := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr).image_preimage D₁
    simpa only [A, PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph, hpre] using h
  have hvol := PParabolic.Regularity.Internal.LocalEnergy.Weak.affineSpace_volume_image y r hr D₀
  rw [himage] at hvol
  exact ⟨himage, by simpa [D₀, D₁] using hvol⟩

/-- Exact affine transport of the L1 trace integral on an arbitrary time interval. -/
private theorem affine_l1_trace_integral {n : ℕ} (y : PParabolic.Space n) (s : ℝ)
    (r τ M : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hM : 0 < M)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (a b : ℝ) :
    (∫ t in Ioo a b, ∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D,
      |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t) - M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) =
    ((r^n)⁻¹/M) * τ⁻¹ *
      (∫ t in Ioo (s+τ*a) (s+τ*b), ∫ x in D, |u (x,t)-u0 x|) := by
  have hspace (t : ℝ) :
      (∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D,
        |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t) - M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) =
      (M⁻¹ * (r^n)⁻¹) * (∫ x in D, |u (x,s+τ*t)-u0 x|) := by
    have hf : (fun x => |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t) -
        M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) =
        fun x => M⁻¹*|u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x,s+τ*t) -
          u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)| := by
      funext x
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hM)]
    rw [hf, integral_const_mul]
    have hz := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace y hr D (fun z => |u (z,s+τ*t)-u0 z|)
    rw [hz]
    ring
  simp_rw [hspace]
  rw [integral_const_mul]
  have htime := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineTime s hτ (Ioo (s+τ*a) (s+τ*b))
    (fun t => ∫ x in D, |u (x,t)-u0 x|)
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s hτ] at htime
  simp only [PParabolic.Equation.LocalEnergy.Scaling.affineTime] at htime
  rw [htime]
  ring

/-- Two-sided L1 Lebesgue traces scale to the literal pulled-back trace. -/
private theorem affine_l1_trace_two_sided {n : ℕ} (y : PParabolic.Space n) (s : ℝ)
    (r τ M : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hM : 0 < M)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (ht : ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (s-h) (s+h), ∫ x in D, |u (x,t)-u0 x|) < ε*(2*h)) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      (∫ t in Ioo (-h) h, ∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D,
        |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t) - M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) < ε*(2*h) := by
  let C := (r^n)⁻¹/M
  have hC : 0 < C := div_pos (inv_pos.mpr (pow_pos hr n)) hM
  intro ε hε
  obtain ⟨δ,hδ,havg⟩ := ht (ε/C) (div_pos hε hC)
  refine ⟨δ/τ, div_pos hδ hτ, ?_⟩
  intro h hh hhδ
  have hτhδ : τ*h < δ := by
    have hz := (lt_div_iff₀ hτ).mp hhδ
    nlinarith
  have hbound := havg (τ*h) (mul_pos hτ hh) hτhδ
  have hscaled := mul_lt_mul_of_pos_left hbound (mul_pos hC (inv_pos.mpr hτ))
  have hcancel : (C*τ⁻¹)*((ε/C)*(2*(τ*h))) = ε*(2*h) := by
    field_simp
  rw [hcancel] at hscaled
  have heq := affine_l1_trace_integral y s r τ M hr hτ hM D u u0 (-h) h
  have hs : s+τ*(-h) = s-τ*h := by ring
  rw [hs] at heq
  rw [heq]
  change C*τ⁻¹*_ < ε*(2*h)
  exact hscaled

/-- A translated open coordinate cube pulls back to the unit cube. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_preimage_coordinate_cube {n : ℕ} (y : PParabolic.Space n) (r : ℝ) (hr : 0 < r) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' {z : PParabolic.Space n | ∀ i, |z i - y i| < r} =
      {x : PParabolic.Space n | ∀ i, |x i| < 1} := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  constructor <;> intro hx i
  · have h := hx i
    have he : y i + r*x i - y i = r*x i := by ring
    rw [he, abs_mul, abs_of_pos hr] at h
    nlinarith [abs_nonneg (x i)]
  · have h := hx i
    have he : y i + r*x i - y i = r*x i := by ring
    rw [he, abs_mul, abs_of_pos hr]
    nlinarith [abs_nonneg (x i)]

/-- L1 profiles remain L1 under the literal affine pullback and amplitude. -/
private theorem affine_integrable_profile {n : ℕ} (y : PParabolic.Space n) (r M : ℝ)
    (hr : 0 < r) (D : Set (PParabolic.Space n)) (f : PParabolic.Space n → ℝ)
    (hf : IntegrableOn f D) :
    IntegrableOn (fun x => M⁻¹*f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x))
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D) := by
  have hp := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff y hr D f 1).2
    (memLp_one_iff_integrable.mpr hf)
  exact (memLp_one_iff_integrable.mp hp).const_mul M⁻¹

/-- Almost every L1 slice remains an L1 slice after positive affine scaling. -/
private theorem affine_ae_integrable_profiles {n : ℕ} (y : PParabolic.Space n) (s r τ M : ℝ)
    (hr : 0 < r) (hτ : 0 < τ) (D : Set (PParabolic.Space n)) (I : Set ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ᵐ t ∂volume.restrict I, IntegrableOn (fun x => u (x,t)) D) :
    ∀ᵐ t ∂volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' I),
      IntegrableOn (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t))
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D) := by
  let Q : ℝ → Prop := fun t => IntegrableOn (fun x : PParabolic.Space n => u (x,t)) D
    (volume : Measure (PParabolic.Space n))
  have hp : ∀ᵐ t ∂volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' I), Q (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ t) :=
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff s hτ I Q).mpr hu
  filter_upwards [hp] with t ht
  exact affine_integrable_profile y r M hr D (fun x => u (x,s+τ*t)) ht

/-- Scalar L1 time integrability survives an affine time change. -/
private theorem affine_time_integrable (s τ : ℝ) (hτ : 0 < τ) (I : Set ℝ) (f : ℝ → ℝ)
    (hf : IntegrableOn f I) : IntegrableOn (f ∘ PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ)
      (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' I) := by
  have hm := (PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeEquiv s hτ).memLp_map_measure_iff
    (μ := volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' I)) (g := f) (p := 1)
  simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.coe_affineTimeEquiv, PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict s hτ] at hm
  apply memLp_one_iff_integrable.mp
  apply hm.mp
  exact memLp_one_iff_integrable.mpr (hf.smul_measure ENNReal.ofReal_ne_top)

/-- The L1 error path retains time integrability after the literal pullback. -/
private theorem affine_l1_error_time_integrable {n : ℕ} (y : PParabolic.Space n) (s r τ M : ℝ)
    (hr : 0 < r) (hτ : 0 < τ) (hM : 0 < M) (D : Set (PParabolic.Space n)) (I : Set ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (hi : IntegrableOn (fun t => ∫ x in D, |u (x,t)-u0 x|) I) :
    IntegrableOn (fun t => ∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D,
      |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t)-M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|)
      (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' I) := by
  have hspace (t : ℝ) :
      (∫ x in PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D,
        |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t) - M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) =
      (M⁻¹ * (r^n)⁻¹) * (∫ x in D, |u (x,s+τ*t)-u0 x|) := by
    have hf : (fun x => |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u (x,t) -
        M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) =
        fun x => M⁻¹*|u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x,s+τ*t) -
          u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)| := by
      funext x
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hM)]
    rw [hf, integral_const_mul]
    have hz := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace y hr D (fun z => |u (z,s+τ*t)-u0 z|)
    rw [hz]
    ring
  have hh := (affine_time_integrable s τ hτ I
    (fun t => ∫ x in D, |u (x,t)-u0 x|) hi).const_mul (M⁻¹*(r^n)⁻¹)
  apply hh.congr
  filter_upwards [] with t
  exact (hspace t).symm

/-- Intrinsic scaling, literal coordinate-cube traces, fraction of the initial region above the levels and a.e. transport. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_carrier_trace {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) (y : PParabolic.Space n) (s M r : ℝ)
    (hM : 0 < M) (hr : 0 < r) :
    let τ := M^(2-p.val)*r^p.val
    let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ
    let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u
    let K : Set (PParabolic.Space n) := {z | ∀ i, |z i-y i| < r}
    let K1 : Set (PParabolic.Space n) := {z | ∀ i, |z i| < 1}
    PParabolic.IsWeakSupersolution p (F ⁻¹' U) v ∧
    (∀ u0 : PParabolic.Space n → ℝ, IntegrableOn u0 K →
      IntegrableOn (fun x => M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)) K1) ∧
    (∀ t : ℝ, IntegrableOn (fun x => u (x,s+τ*t)) K →
      IntegrableOn (fun x => v (x,t)) K1) ∧
    (∀ I : Set ℝ,
      (∀ᵐ t ∂volume.restrict I, IntegrableOn (fun x => u (x,t)) K) →
      (∀ᵐ t ∂volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' I),
        IntegrableOn (fun x => v (x,t)) K1)) ∧
    (∀ (u0 : PParabolic.Space n → ℝ) (I : Set ℝ),
      IntegrableOn (fun t => ∫ x in K, |u (x,t)-u0 x|) I →
      IntegrableOn (fun t => ∫ x in K1,
        |v (x,t)-M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|)
        (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' I)) ∧
    (∀ (u0 : PParabolic.Space n → ℝ) (h : ℝ), 0 < h →
      (1/h) * (∫ t in Ioo 0 h, ∫ x in K1,
        |v (x,t) - M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) =
      ((r^n)⁻¹/M) * (1/(τ*h)) *
        (∫ t in Ioo s (s+τ*h), ∫ x in K, |u (x,t)-u0 x|)) ∧
    (∀ (u0 : PParabolic.Space n → ℝ) (a b : ℝ),
      (∫ t in Ioo a b, ∫ x in K1,
        |v (x,t) - M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) =
      ((r^n)⁻¹/M) * τ⁻¹ *
        (∫ t in Ioo (s+τ*a) (s+τ*b), ∫ x in K, |u (x,t)-u0 x|)) ∧
    (∀ u0 : PParabolic.Space n → ℝ,
      (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
        (∫ t in Ioo s (s+h), ∫ x in K, |u (x,t)-u0 x|) < ε*h) →
      (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
        (∫ t in Ioo 0 h, ∫ x in K1,
          |v (x,t)-M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) < ε*h)) ∧
    (∀ u0 : PParabolic.Space n → ℝ,
      (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
        (∫ t in Ioo (s-h) (s+h), ∫ x in K, |u (x,t)-u0 x|) < ε*(2*h)) →
      (∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
        (∫ t in Ioo (-h) h, ∫ x in K1,
          |v (x,t)-M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)|) < ε*(2*h))) ∧
    (∀ (u0 : PParabolic.Space n → ℝ) (α : ℝ),
      ENNReal.ofReal α*volume K ≤ volume {x | x ∈ K ∧ M ≤ u0 x} →
      ENNReal.ofReal α*volume K1 ≤
        volume {x | x ∈ K1 ∧ 1 ≤ M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)}) ∧
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' K1 = K ∧
    volume K = ENNReal.ofReal (r^n) * volume K1 ∧
    (∀ (u0 : PParabolic.Space n → ℝ),
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ''
          {x | x ∈ K1 ∧ 1 ≤ M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)} =
        {z | z ∈ K ∧ M ≤ u0 z} ∧
      volume {z | z ∈ K ∧ M ≤ u0 z} = ENNReal.ofReal (r^n) *
          volume {x | x ∈ K1 ∧ 1 ≤ M⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r x)}) ∧
    (∀ E : Set (PParabolic.Space n × ℝ),
      volume (F '' E) = ENNReal.ofReal (r^n*τ) * volume E) ∧
    (∀ E : Set (PParabolic.Space n × ℝ), volume E = 0 → volume (F '' E) = 0) ∧
    (∀ (D : Set (PParabolic.Space n)) (I : Set ℝ) (P : PParabolic.Space n × ℝ → Prop),
      (∀ᵐ z ∂volume.restrict ((PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' D) ×ˢ
        (PParabolic.Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' I)), P (F z)) ↔
      (∀ᵐ z ∂volume.restrict (D ×ˢ I), P z)) := by
  let τ := M^(2-p.val)*r^p.val
  let K : Set (PParabolic.Space n) := {z | ∀ i, |z i-y i| < r}
  let K1 : Set (PParabolic.Space n) := {z | ∀ i, |z i| < 1}
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hr _)
  have hK : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r ⁻¹' K = K1 := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_preimage_coordinate_cube y r hr
  have hcube : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' K1 = K := by
    have hh := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hr).image_preimage K
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph, hK] using hh
  have hcubeVol := PParabolic.Regularity.Internal.LocalEnergy.Weak.affineSpace_volume_image y r hr K1
  rw [hcube] at hcubeVol
  refine ⟨Wiener.LocalEnergy.Weak.intrinsic_scaling_translated p U u hu y M r s hM hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u0 hu0
    have hh := Wiener.LocalEnergy.Weak.affine_integrable_profile y r M hr K u0 hu0
    rw [hK] at hh
    exact hh
  · intro t ht
    have hh := Wiener.LocalEnergy.Weak.affine_integrable_profile y r M hr K (fun x => u (x,s+τ*t)) ht
    rw [hK] at hh
    exact hh
  · intro I hI
    have hh := Wiener.LocalEnergy.Weak.affine_ae_integrable_profiles y s r τ M hr hτ K I u hI
    rw [hK] at hh
    exact hh
  · intro u0 I hi
    have hh := Wiener.LocalEnergy.Weak.affine_l1_error_time_integrable y s r τ M hr hτ hM K I u u0 hi
    rw [hK] at hh
    exact hh
  · intro u0 h hh
    have h' := Wiener.LocalEnergy.Weak.affine_l1_trace_average y s r τ M hr hτ hM K u u0 h hh
    rw [hK] at h'
    exact h'
  · intro u0 a b
    have h' := Wiener.LocalEnergy.Weak.affine_l1_trace_integral y s r τ M hr hτ hM K u u0 a b
    rw [hK] at h'
    exact h'
  · intro u0 ht
    have h := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_l1_trace_limit y s r τ M hr hτ hM K u u0 ht
    rw [hK] at h
    exact h
  · intro u0 ht
    have h := Wiener.LocalEnergy.Weak.affine_l1_trace_two_sided y s r τ M hr hτ hM K u u0 ht
    rw [hK] at h
    exact h
  · intro u0 α hseed
    have h := Wiener.LocalEnergy.Weak.affine_donor_fraction y r M α hr hM K u0 hseed
    rw [hK] at h
    exact h
  · exact hcube
  · exact hcubeVol
  · intro u0
    obtain ⟨himage,hvol⟩ := Wiener.LocalEnergy.Weak.affine_donor_exact_scaling y r M hr hM K u0
    rw [hK] at himage hvol
    exact ⟨himage,hvol⟩
  · intro E
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.affineSpaceTime_volume_image y s r τ hr hτ E
  · intro E hE
    rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.affineSpaceTime_volume_image y s r τ hr hτ E, hE]
    simp
  · intro D I P
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_ae_cylinder y s r τ hr hτ D I P

/-- Source coherent energy and weak tests under the intrinsic translated scaling. -/
private theorem intrinsic_affine_energy_and_tests {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) (y : PParabolic.Space n) (s M r : ℝ)
    (hM : 0 < M) (hr : 0 < r) :
    let τ := M^(2-p.val)*r^p.val
    let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ
    let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u
    let hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hr _)
    r^p.val/(M^(p.val-1)*τ) = M⁻¹ ∧
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (F ⁻¹' U) v ∧
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (F ⁻¹' U) v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (F ⁻¹' U),
        (∀ z, PParabolic.Equation.LocalEnergy.Scaling.pushedTest y s r τ φ z =
          φ.val ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hr hτ).symm z)) ∧
        PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' tsupport φ.val ⊆ U ∧
        (∀ z : PParabolic.Space n × ℝ,
          τ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.LocalEnergy.Scaling.pushedTest y s r τ φ) (F z) =
              PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∧
            r • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.LocalEnergy.Scaling.pushedTest y s r τ φ) (F z) =
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z ∧
            PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G z) =
              (r/M)^(p.val-1) • PParabolic.Equation.pFlux p (G (F z))) ∧
        PParabolic.Equation.LocalEnergy.Scaling.pushedTest y s r τ φ ∈ PParabolic.Analysis.smoothTestSubmodule U ∧
        ((∀ z, 0 ≤ φ.val z) → (∀ z, 0 ≤ PParabolic.Equation.LocalEnergy.Scaling.pushedTest y s r τ φ z)) ∧
        (∫ z in F ⁻¹' U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G) φ z) =
          (M*r^n)⁻¹ * ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.LocalEnergy.Scaling.pushedTest y s r τ φ) z ∧
        ((∀ z, 0 ≤ φ.val z) →
          0 ≤ ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.LocalEnergy.Scaling.pushedTest y s r τ φ) z) ∧
        ((∀ z, 0 ≤ φ.val z) →
          0 ≤ ∫ z in F ⁻¹' U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G) φ z) := by
  let τ := M^(2-p.val)*r^p.val
  let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hr _)
  have hMpow : M^(p.val-1) * M^(2-p.val) = M := by
    rw [← Real.rpow_add hM]
    have he : p.val-1+(2-p.val) = 1 := by ring
    rw [he, Real.rpow_one]
  have hclock : r^p.val/(M^(p.val-1)*τ) = M⁻¹ := by
    dsimp only [τ]
    rw [← mul_assoc, hMpow]
    field_simp [ne_of_gt hM, (Real.rpow_pos_of_pos hr p.val).ne']
  have hscale : τ * M ^ (p.val - 2) / r ^ p.val = 1 := by
    have he : M ^ (2-p.val) * M ^ (p.val-2) = 1 := by
      rw [← Real.rpow_add hM]
      have hz : 2-p.val+(p.val-2)=0 := by ring
      rw [hz, Real.rpow_zero]
    dsimp only [τ]
    rw [mul_right_comm, he, one_mul, div_self (Real.rpow_pos_of_pos hr _).ne']
  obtain ⟨G,hG,hpos⟩ := hu.2
  have he := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_open_energy_translated p U u G hu.1.1 hG y M r τ s hM hr hτ
  refine ⟨hclock,he.1,G,hG,he.2,?_⟩
  intro φ
  have hm := PParabolic.Regularity.Internal.LocalEnergy.Weak.translated_pushedTest_open_mem U y r τ s hr hτ φ
  let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest y s r τ φ,hm⟩
  have hi := PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_translated_affine_open_residual p U u G y M r τ s hM hr hτ hscale φ
  refine ⟨?_, ?_, ?_, hm, ?_, hi, ?_, ?_⟩
  · intro z
    simp [PParabolic.Equation.LocalEnergy.Scaling.pushedTest, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply]
  · rintro z ⟨w, hw, rfl⟩
    exact φ.property.2.2 hw
  · intro z
    have hcoords :
        (r⁻¹ • ((F z).1-y), ((F z).2-s)/τ) = z := by
      simpa only [F] using PParabolic.Equation.LocalEnergy.Scaling.inverse_affineSpaceTime_apply y s hr hτ z
    have htime := PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest y s r τ
      (φ := φ.val) φ.property.1 (F z)
    rw [hcoords] at htime
    have htime' :
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.LocalEnergy.Scaling.pushedTest y s r τ φ) (F z) =
          τ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := htime
    have hspace := PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest y s r τ
      (φ := φ.val) φ.property.1 (F z)
    rw [hcoords] at hspace
    have hspace' :
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.LocalEnergy.Scaling.pushedTest y s r τ φ) (F z) =
          r⁻¹ • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z := hspace
    have hflux := PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p (div_pos hr hM) (G (F z))
    have hflux' :
        PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G z) =
          (r/M)^(p.val-1) • PParabolic.Equation.pFlux p (G (F z)) := by
      simpa only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient, F, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hflux
    refine ⟨?_, ?_, hflux'⟩
    · calc
        τ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.LocalEnergy.Scaling.pushedTest y s r τ φ) (F z) =
            τ * (τ⁻¹ * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) := by rw [htime']
        _ = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by field_simp [ne_of_gt hτ]
    · rw [hspace']
      simp only [smul_smul]
      rw [mul_inv_cancel₀ hr.ne']
      simp
  · intro hφ z
    exact hφ _
  · intro hφ
    exact hpos ψ (fun z => hφ _)
  · intro hφ
    rw [hi]
    exact mul_nonneg (inv_pos.mpr (mul_pos hM (pow_pos hr n))).le (hpos ψ (fun z => hφ _))

/-- Transport the actual raw local energy carrier with its prescribed gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_raw_energy_translated {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (y : PParabolic.Space n) (q r τ s : ℝ) (hq : 0 < q) (hr : 0 < r) (hτ : 0 < τ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ ⁻¹' U)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ q u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ q G) := by
  have hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G := by
    refine ⟨hu.2.1, ?_⟩
    intro D hD a b hab hc hs
    have he : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    rw [he] at hc hs
    have hDc : IsCompact (closure D) := by
      have hi := hc.image continuous_fst
      simpa only [fst_image_prod _ (nonempty_Icc.mpr hab.le)] using hi
    exact hu.2.2 D hD hDc a b hab hs
  have he := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_open_energy_translated p U u G hu.1 hG y q r τ s hq hr hτ
  refine ⟨he.1.1,he.2.1,?_⟩
  intro D hD hDc a b hab hsub
  have hclosure : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  apply he.2.2 D hD a b hab
  · rw [hclosure]
    exact hDc.prod isCompact_Icc
  · simpa only [hclosure] using hsub

/-- Raw and coherent energy transport together for the literal pulled-back gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_raw_and_coherent_energy {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (y : PParabolic.Space n) (q r τ s : ℝ) (hq : 0 < q) (hr : 0 < r) (hτ : 0 < τ) :
    let V := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ ⁻¹' U
    let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ q u
    let H := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ q G
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V v H ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V v H ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V v := by
  have hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G := by
    refine ⟨hu.2.1, ?_⟩
    intro D hD a b hab hc hs
    have he : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    rw [he] at hc hs
    have hDc : IsCompact (closure D) := by
      have hi := hc.image continuous_fst
      simpa only [fst_image_prod _ (nonempty_Icc.mpr hab.le)] using hi
    exact hu.2.2 D hD hDc a b hab hs
  have he := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_open_energy_translated p U u G hu.1 hG y q r τ s hq hr hτ
  exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_raw_energy_translated p U u G hu y q r τ s hq hr hτ, he.2, he.1⟩

/-- Transport the raw and coherent carriers derived from the original supersolution. -/
private theorem intrinsic_source_raw_energy {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) (y : PParabolic.Space n) (s M r : ℝ)
    (hM : 0 < M) (hr : 0 < r) :
    let τ := M^(2-p.val)*r^p.val
    let V := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ ⁻¹' U
    let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V v ∧
      (∀ z, PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G z =
        (r/M) • G (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ z)) ∧
      (0 < τ ∧
        ∃ e : (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × ℝ),
          (∀ z, e z = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ z) ∧
          ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ) ∧
          ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (a b : ℝ) (_hab : a < b),
            IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) →
            closure (PParabolic.spaceTimeCylinder D a b) ⊆ V →
            let D' := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y r '' D
            PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ '' PParabolic.spaceTimeCylinder D a b =
                PParabolic.spaceTimeCylinder D' (s + τ*a) (s + τ*b) ∧
              IsOpen D' ∧ s + τ*a < s + τ*b ∧
              IsCompact (closure (PParabolic.spaceTimeCylinder D' (s + τ*a) (s + τ*b))) ∧
              closure (PParabolic.spaceTimeCylinder D' (s + τ*a) (s + τ*b)) ⊆ U) ∧
      (∃ e0 : (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × ℝ),
        (∀ z, e0 z = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) s r τ z) ∧
        ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) s r τ)) ∧
      (0 < r^n*τ ∧ ENNReal.ofReal (r^n*τ) < ⊤) ∧
      Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ) (volume.restrict V) =
        ENNReal.ofReal ((r^n*τ)⁻¹) • volume.restrict U ∧
      (∀ f : PParabolic.Space n × ℝ → ℝ,
        (∫ z in V, f (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ z)) =
          (r^n*τ)⁻¹ * ∫ z in U, f z) ∧
      (let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y,0)+z
       let Ut := T ⁻¹' U
       let uT := fun z => u (T z)
       let GT := fun z => G (T z)
       let F0 := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) s r τ
       PParabolic.IsWeakSupersolutionWith p Ut uT GT ∧
       PParabolic.IsWeakSupersolution p Ut uT ∧
       PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ut uT GT ∧
       PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ut uT GT ∧
       PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ut uT ∧
       PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (F0 ⁻¹' Ut)
         (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 s r τ M uT)
         (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 s r τ M GT) ∧
       PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (F0 ⁻¹' Ut)
         (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 s r τ M uT)
         (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 s r τ M GT) ∧
       PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (F0 ⁻¹' Ut)
         (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 s r τ M uT) ∧
       F0 ⁻¹' Ut = V ∧
       (∀ z, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 s r τ M uT z = v z) ∧
       (∀ z, PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 s r τ M GT z =
         PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G z)) := by
  let τ := M^(2-p.val)*r^p.val
  let F := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ
  let V := F ⁻¹' U
  let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hr _)
  obtain ⟨G,hG,hpos⟩ := hu.2
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
    refine ⟨hu.1.1,hG.1,?_⟩
    intro D hD hDc a b hab hsub
    have hc : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    apply hG.2 D hD a b hab
    · rw [hc]
      exact hDc.prod isCompact_Icc
    · simpa only [hc] using hsub
  obtain ⟨hR,hC,hS⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_raw_and_coherent_energy p U u G hraw y M r τ s hM hr hτ
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y,0)+z
  let Ut := T ⁻¹' U
  let uT := fun z => u (T z)
  let GT := fun z => G (T z)
  let F0 := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) s r τ
  have hrawsup : PParabolic.IsWeakSupersolutionWith p U u G := ⟨hraw,hpos⟩
  have htranslatedSup := PParabolic.IsWeakSupersolutionWith.Internal.translate hrawsup (y,0)
  have htranslatedOpen := PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution htranslatedSup
  obtain ⟨hzeroRaw,hzeroCoherent,hzeroLocal⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_raw_and_coherent_energy p Ut uT GT htranslatedSup.1 0 M r τ s hM hr hτ
  have hcomp : (fun z => T (F0 z)) = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime y s r τ := by
    funext z
    ext <;> simp [T, F0, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  have hdomain : F0 ⁻¹' Ut = V := by
    ext z
    change T (F0 z) ∈ U ↔ F z ∈ U
    rw [congrFun hcomp z]
  have hvalue : ∀ z, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue 0 s r τ M uT z = v z := by
    intro z
    change M⁻¹ * u (T (F0 z)) = PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y s r τ M u z
    simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue]
    rw [congrFun hcomp z]
    rfl
  have hgradient : ∀ z, PParabolic.Equation.LocalEnergy.Scaling.scaledGradient 0 s r τ M GT z =
      PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G z := by
    intro z
    change (r/M) • G (T (F0 z)) = (r/M) • G (F z)
    rw [congrFun hcomp z]
  refine ⟨G,hG,hraw,hR,hC,hS,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    rfl
  · refine ⟨hτ, ?_⟩
    refine ⟨PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph y s hr hτ, ?_, ?_, ?_⟩
    · intro z
      rfl
    · change ContDiff ℝ (⊤ : ℕ∞)
        (fun (z : PParabolic.Space n × ℝ) => (y + r • z.1, s + τ*z.2))
      fun_prop
    · intro D hD a b hab hc hsub
      exact affine_compact_cylinder_image U y s r τ hr hτ D hD a b hab hc hsub
  · refine ⟨PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) s hr hτ, ?_, ?_⟩
    · intro z
      rfl
    · change ContDiff ℝ (⊤ : ℕ∞)
        (fun (z : PParabolic.Space n × ℝ) => ((0 : PParabolic.Space n) + r • z.1, s + τ*z.2))
      fun_prop
  · constructor
    · exact mul_pos (pow_pos hr n) hτ
    · exact ENNReal.ofReal_lt_top
  · exact PParabolic.Regularity.Internal.LocalEnergy.Weak.intrinsic_affine_jacobian U y r τ s hr hτ
  · intro f
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.affine_open_integral_change U y s r τ hr hτ f
  · exact ⟨htranslatedSup, htranslatedOpen, htranslatedSup.1,
      htranslatedSup.1.hasCoherentSpatialGradient,
      htranslatedSup.1.hasLocalBochnerSobolev, hzeroRaw, hzeroCoherent, hzeroLocal,
      hdomain, hvalue, hgradient⟩

end Wiener.LocalEnergy.Weak
