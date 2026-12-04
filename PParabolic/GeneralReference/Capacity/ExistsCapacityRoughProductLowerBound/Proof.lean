/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Capacity.TimeChange
public import PParabolic.Equation.Scaling.AmplitudeTime
public import PParabolic.GeneralReference.EllipticCapacity
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.ReferenceCylinder
public import PParabolic.Capacity.Variational.ProductLowerBound
public import PParabolic.Capacity.Product.HeightTimeMeasureScaling

/-! The unit-height sliced estimate and height/time scaling give the arbitrary-height rough-product estimate with one coefficient fixed before the product datum. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- The unit-height sliced lower bound and height/time scaling give the arbitrary-height rough-product estimate with one coefficient fixed before the product datum. (manuscript, `lem:g-rough-product`) -/
theorem exists_capacity_rough_product_lower_bound {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (Q : GeneralReference.ReferenceCylinder n)
      (H : Set (Space n)) (hH : IsCompact H) (hHG : H ⊆ Q.domain.carrier)
      (a : ℝ) (ha : 0 < a) (s t : ℝ) (hJ : Icc s t ⊆ Ioo Q.bottom Q.top),
      let d : GeneralReference.CapacityDatum n :=
        { Q with
          height := a
          height_pos := ha
          compactSet := H ×ˢ Icc s t
          isCompact := hH.prod isCompact_Icc
          subset := by
            rintro ⟨x, τ⟩ ⟨hx, hτ⟩
            exact ⟨hHG hx, hJ hτ⟩ }
      ENNReal.ofReal c0 * ENNReal.ofReal a ^ (p.val-1) * volume (Icc s t) *
        GeneralReference.ellipticCapacity p hp Q.domain.carrier Q.domain.geometry.1 H hH hHG ≤
          GeneralReference.parabolicCapacity hn p (Or.inr hp) d := by
  obtain ⟨c0, hc0, hunit⟩ := PParabolic.GeneralReference.exists_mul_ellipticCapacity_le_parabolicCapacity_product_unitHeight hn p hp hpn
  refine ⟨c0, hc0, ?_⟩
  intro Q H hH hHQ a ha s t hJ
  let K : Set (Space n × ℝ) := H ×ˢ Icc s t
  let d₀ : GeneralReference.CapacityDatum n :=
    { Q with
      height := 1
      height_pos := by norm_num
      compactSet := K
      isCompact := hH.prod isCompact_Icc
      subset := by
        rintro ⟨x, τ⟩ ⟨hx, hτ⟩
        exact ⟨hHQ hx, hJ hτ⟩ }
  let dₐ : GeneralReference.CapacityDatum n := {d₀ with height := a, height_pos := ha}
  let d₁ := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d₀ (a / a) ha (div_pos ha ha)
  let α := PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a
  let s₁ := α * (s - Q.bottom)
  let t₁ := α * (t - Q.bottom)
  let J₁ : Set ℝ := Icc s₁ t₁
  change ENNReal.ofReal c0 * ENNReal.ofReal a ^ (p.val - 1) * volume (Icc s t) *
      GeneralReference.ellipticCapacity p hp Q.domain.carrier Q.domain.geometry.1 H hH hHQ ≤
    GeneralReference.parabolicCapacity hn p (Or.inr hp) dₐ
  have hpW : IsWienerExponent n p := Or.inr hp
  have hscaling :=
    PParabolic.GeneralReference.product_height_time_transport hn p hpW Q H hH hHQ a ha s t hJ
  dsimp only at hscaling
  rcases hscaling with
    ⟨hgeometry, _, _, _, _, _, _, hcapacity, _, _, _, hfactor⟩
  rcases hgeometry with ⟨hdomain, hheight, hbottom, htop, hcompact, _, _⟩
  have hα : 0 < α := PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale_pos p a ha
  let Q₁ : GeneralReference.ReferenceCylinder n := d₁.toReferenceCylinder
  have hHQ₁ : H ⊆ Q₁.domain.carrier := by
    intro x hx
    change x ∈ d₁.domain.carrier
    rw [hdomain]
    exact hHQ hx
  have hJ₁ : J₁ ⊆ Ioo Q₁.bottom Q₁.top := by
    intro τ hτ
    have hleft : α * (s - Q.bottom) ≤ τ := by
      simpa [J₁, s₁] using hτ.1
    have hright : τ ≤ α * (t - Q.bottom) := by
      simpa [J₁, t₁] using hτ.2
    have hleft' : s - Q.bottom ≤ τ / α :=
      (le_div_iff₀ hα).2 (by nlinarith [hleft])
    have hright' : τ / α ≤ t - Q.bottom :=
      (div_le_iff₀ hα).2 (by nlinarith [hright])
    let u := τ / α + Q.bottom
    have hu : u ∈ Icc s t := by
      constructor <;> dsimp [u] <;> linarith
    have huQ := hJ hu
    have hτeq : τ = α * (u - Q.bottom) := by
      dsimp [u]
      field_simp [ne_of_gt hα]
      ring
    have hτpos : 0 < τ := by
      rw [hτeq]
      exact mul_pos hα (by linarith [huQ.1])
    have hτtop : τ < α * (Q.top - Q.bottom) := by
      rw [hτeq]
      exact mul_lt_mul_of_pos_left (by linarith [huQ.2]) hα
    change d₁.bottom < τ ∧ τ < d₁.top
    rw [hbottom, htop]
    exact ⟨hτpos, hτtop⟩
  have hdomain₁ : d₁.domain = Q.domain := hdomain
  have hheight₁ : d₁.height = 1 := hheight
  have hcompact₁ : d₁.compactSet = H ×ˢ J₁ := by
    simpa [J₁, s₁, t₁] using hcompact
  let dₛ : GeneralReference.CapacityDatum n :=
    { Q₁ with
      height := 1
      height_pos := by norm_num
      compactSet := H ×ˢ J₁
      isCompact := hH.prod isCompact_Icc
      subset := by
        intro z hz
        change z ∈ H ×ˢ J₁ at hz
        have hz' : z ∈ d₁.compactSet := by
          rw [hcompact₁]
          exact hz
        exact d₁.subset hz' }
  have hds : dₛ = d₁ := by
    exact Eq.mpr
      (GeneralReference.CapacityDatum.mk.injEq
        dₛ.toReferenceCylinder dₛ.height dₛ.compactSet dₛ.height_pos dₛ.isCompact dₛ.subset
        d₁.toReferenceCylinder d₁.height d₁.compactSet d₁.height_pos d₁.isCompact d₁.subset)
      ⟨rfl, hheight₁.symm, hcompact₁.symm⟩
  have hslice := hunit Q₁ H hH hHQ₁ s₁ t₁ hJ₁
  dsimp only at hslice
  change ENNReal.ofReal c0 * volume J₁ *
      GeneralReference.ellipticCapacity p hp Q₁.domain.carrier
        Q₁.domain.geometry.1 H hH hHQ₁ ≤
    GeneralReference.parabolicCapacity hn p (Or.inr hp) dₛ at hslice
  rw [hds] at hslice
  have hslice' :
      ENNReal.ofReal c0 * volume J₁ *
          GeneralReference.ellipticCapacity p hp Q.domain.carrier Q.domain.geometry.1 H hH hHQ ≤
        GeneralReference.parabolicCapacity hn p (Or.inr hp) d₁ := by
    simpa only [Q₁, hdomain₁] using hslice
  have hpower : ENNReal.ofReal a ^ (p.val - 1) =
      ENNReal.ofReal (a ^ (p.val - 1)) := ENNReal.ofReal_rpow_of_pos ha
  calc
    ENNReal.ofReal c0 * ENNReal.ofReal a ^ (p.val - 1) * volume (Icc s t) *
        GeneralReference.ellipticCapacity p hp Q.domain.carrier Q.domain.geometry.1 H hH hHQ =
      ENNReal.ofReal c0 * (ENNReal.ofReal a * volume J₁) *
        GeneralReference.ellipticCapacity p hp Q.domain.carrier Q.domain.geometry.1 H hH hHQ := by
          rw [hpower]
          calc
            _ = ENNReal.ofReal c0 *
                (ENNReal.ofReal (a ^ (p.val - 1)) * volume (Icc s t)) *
                  GeneralReference.ellipticCapacity p hp Q.domain.carrier Q.domain.geometry.1 H hH hHQ := by ac_rfl
            _ = _ := by rw [← hfactor]
    _ = ENNReal.ofReal a *
        (ENNReal.ofReal c0 * volume J₁ *
          GeneralReference.ellipticCapacity p hp Q.domain.carrier Q.domain.geometry.1 H hH hHQ) := by ac_rfl
    _ ≤ ENNReal.ofReal a * GeneralReference.parabolicCapacity hn p (Or.inr hp) d₁ := by
      exact mul_le_mul_of_nonneg_left hslice' zero_le
    _ = GeneralReference.parabolicCapacity hn p (Or.inr hp) dₐ := hcapacity.symm

end PParabolic.Internal.TierC
