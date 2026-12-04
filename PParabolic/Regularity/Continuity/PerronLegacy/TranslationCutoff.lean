/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.LocalSourceBounds
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
namespace Wiener.LocalEnergy.Weak
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal

/-- Translation of the original raw pair and cutoff to the centered cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.perron_translate_cutoff {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (x₀ : PParabolic.Space n) (R a b : ℝ)
    (hQ : {x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} ×ˢ Ioo a b ⊆ U)
    (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0) (hζ : LipschitzWith L ζ)
    (hζ01 : ∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1)
    (hs : ∀ t ∈ Icc a b, tsupport (fun x => ζ (x,t)) ⊆
      closure {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R})
    (hbottom : ∀ x, ζ (x,a) = 0) :
    let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀,0)+z
    let D₀ : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
    IsOpen (T ⁻¹' U) ∧
    PParabolic.IsWeakSupersolutionWith p (T ⁻¹' U) (u ∘ T) (G ∘ T) ∧
    T ⁻¹' ({x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} ×ˢ Ioo a b) = D₀ ×ˢ Ioo a b ∧
    D₀ ×ˢ Ioo a b ⊆ T ⁻¹' U ∧
    LipschitzWith L (ζ ∘ T) ∧
    (∀ y, 0 ≤ (ζ ∘ T) y ∧ (ζ ∘ T) y ≤ 1) ∧
    (∀ t, tsupport (fun x => (ζ ∘ T) (x,t)) =
      (Homeomorph.addLeft x₀) ⁻¹' tsupport (fun x => ζ (x,t))) ∧
    (∀ t ∈ Icc a b, tsupport (fun x => (ζ ∘ T) (x,t)) ⊆ closure D₀) ∧
    (∀ x, (ζ ∘ T) (x,a) = 0) ∧
    (∀ᵐ y ∂(volume : Measure (PParabolic.Space n × ℝ)),
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ζ ∘ T) y = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (T y) ∧
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ζ ∘ T) y = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (T y)) := by
  let z₀ : PParabolic.Space n × ℝ := (x₀,0)
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => z₀+z
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
  let D₀ : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  have hpre : (Homeomorph.addLeft x₀) ⁻¹' D = D₀ := by
    ext x
    change (∀ i, |(x₀+x) i-x₀ i| < R) ↔ ∀ i, |x i| < R
    simp only [Pi.add_apply,add_sub_cancel_left]
  have hcl : (Homeomorph.addLeft x₀) ⁻¹' closure D = closure D₀ := by
    rw [(Homeomorph.addLeft x₀).preimage_closure, hpre]
  have hLip : LipschitzWith L (ζ ∘ T) := by
    simpa only [mul_one] using hζ.comp (isometry_add_left z₀).lipschitz
  have hsEq (t : ℝ) : tsupport (fun x => (ζ ∘ T) (x,t)) =
      (Homeomorph.addLeft x₀) ⁻¹' tsupport (fun x => ζ (x,t)) := by
    have he : (fun x => (ζ ∘ T) (x,t)) = (fun x => ζ (x,t)) ∘ (Homeomorph.addLeft x₀) := by
      funext x
      change ζ (x₀+x,0+t) = ζ (x₀+x,t)
      rw [zero_add]
    rw [he,tsupport_comp_eq_preimage]
  have hderiv : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n × ℝ)),
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ζ ∘ T) y = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (T y) ∧
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ζ ∘ T) y = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (T y) := by
    let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have hdiff := (measurePreserving_add_left (volume : Measure (PParabolic.Space n × ℝ)) z₀).quasiMeasurePreserving.ae
      (hζ.ae_differentiableAt (μ := (volume : Measure (PParabolic.Space n × ℝ))))
    filter_upwards [hdiff] with y hy
    have hT : HasFDerivAt T (ContinuousLinearMap.id ℝ (PParabolic.Space n × ℝ)) y :=
      (hasFDerivAt_id y).const_add z₀
    have hchain : HasFDerivAt (ζ ∘ T) (fderiv ℝ ζ (T y)) y := by
      simpa only [ContinuousLinearMap.comp_id] using hy.hasFDerivAt.comp y hT
    constructor
    · apply PiLp.ext
      intro i
      change fderiv ℝ (ζ ∘ T) y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = fderiv ℝ ζ (T y) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
      rw [hchain.fderiv]
    · change fderiv ℝ (ζ ∘ T) y (0,1) = fderiv ℝ ζ (T y) (0,1)
      rw [hchain.fderiv]
  refine ⟨hU.preimage (continuous_const.add continuous_id),(PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hu) z₀),?_,?_,hLip,
    fun y => hζ01 (T y),hsEq,?_,?_,hderiv⟩
  · ext ⟨x,t⟩
    change ((x₀+x,0+t) ∈ D ×ˢ Ioo a b) ↔ (x,t) ∈ D₀ ×ˢ Ioo a b
    simp only [zero_add,mem_prod]
    have hx : x₀+x ∈ D ↔ x ∈ D₀ := by
      change x ∈ (Homeomorph.addLeft x₀) ⁻¹' D ↔ x ∈ D₀
      rw [hpre]
    rw [hx]
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hxpre : x ∈ (Homeomorph.addLeft x₀) ⁻¹' D := hpre.symm ▸ hx
    have hxD : x₀+x ∈ D := hxpre
    have h := hQ (show (x₀+x,t) ∈ D ×ˢ Ioo a b from ⟨hxD,ht⟩)
    simpa only [mem_preimage, Prod.mk_add_mk, zero_add] using h
  · intro t ht
    rw [hsEq,← hcl]
    exact preimage_mono (hs t ht)
  · intro x
    change ζ (x₀+x, 0+a) = 0
    simpa only [zero_add] using hbottom (x₀+x)
end Wiener.LocalEnergy.Weak
