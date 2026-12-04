/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.AdmissibleSources
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.Capacity.TimeChange
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.ParabolicCapacity
import PParabolic.GeneralReference.Capacity.TimeScaling
import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization

/-! Height and affine time transport for compact product capacity data. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.GeneralReference

/-- The affine time change maps a closed interval to its scaled interval. -/
private theorem amplitudeTimeHomeomorph_image_Icc {p : Exponent} (a b s t : ℝ)
    (ha : 0 < a) :
    PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeHomeomorph p a b ha '' Icc s t =
      Icc (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (s - b))
        (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (t - b)) := by
  have hs : 0 < PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a := PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale_pos p a ha
  ext τ
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases hu with ⟨hus, hut⟩
    constructor
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right hus b) hs.le
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right hut b) hs.le
  · intro hτ
    let u := τ / PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a + b
    have hu₁ : s - b ≤ τ / PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a :=
      (le_div_iff₀ hs).2 (by simpa [mul_comm] using hτ.1)
    have hu₂ : τ / PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a ≤ t - b :=
      (div_le_iff₀ hs).2 (by simpa [mul_comm] using hτ.2)
    refine ⟨u, ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩, ?_⟩
    change PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (u - b) = τ
    dsimp [u]
    field_simp [ne_of_gt hs]
    ring

/-- The affine time change preserves the spatial factor of a product set. -/
private theorem amplitudeSpaceTimeHomeomorph_image_prod_Icc {n : ℕ} (p : Exponent)
    (a b s t : ℝ) (ha : 0 < a) (H : Set (Space n)) :
    PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a b ha '' (H ×ˢ Icc s t) =
      H ×ˢ Icc (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (s - b))
        (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (t - b)) := by
  have htime := amplitudeTimeHomeomorph_image_Icc (p := p) a b s t ha
  ext z
  rcases z with ⟨x, τ⟩
  constructor
  · rintro ⟨⟨x', u⟩, ⟨hx, hu⟩, heq⟩
    have heq' : (x', PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (u - b)) = (x, τ) := by
      simpa only [PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph_apply] using heq
    have hx' : x' = x := congrArg Prod.fst heq'
    have hτ : PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeHomeomorph p a b ha u = τ := by
      exact congrArg Prod.snd heq'
    subst x'
    subst τ
    refine ⟨hx, ?_⟩
    rw [← htime]
    exact ⟨u, hu, rfl⟩
  · rintro ⟨hx, hτ⟩
    have hτ' : τ ∈ PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeHomeomorph p a b ha '' Icc s t := by
      rw [htime]
      exact hτ
    rcases hτ' with ⟨u, hu, hτu⟩
    refine ⟨(x, u), ⟨hx, hu⟩, ?_⟩
    apply Prod.ext
    · rfl
    · simpa [PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeHomeomorph] using hτu

/-- Multiplying the time scale by the height gives the parabolic height factor. -/
private theorem mul_amplitudeTimeScale_eq_rpow_sub_one {p : Exponent} {a : ℝ}
    (ha : 0 < a) :
    a * PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a = a ^ (p.val - 1) := by
  rw [show p.val - 1 = 1 + (p.val - 2) by ring,
    PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale, Real.rpow_add ha, Real.rpow_one]

/-- (manuscript, `sec:g-rough-sec`):
specialize the fixed time change to `H × [s,t]`, retaining its canonical
unit-height datum, potential and measures, and record the factor
`a · a^(p-2) = a^(p-1)`. -/
theorem product_height_time_transport {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (Q : GeneralReference.ReferenceCylinder n)
    (H : Set (Space n)) (hH : IsCompact H) (hHQ : H ⊆ Q.domain.carrier)
    (a : ℝ) (ha : 0 < a) (s t : ℝ)
    (hJ : Icc s t ⊆ Ioo Q.bottom Q.top) :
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
    let dₐ : GeneralReference.CapacityDatum n :=
      { d₀ with height := a, height_pos := ha }
    let S := PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a Q.bottom ha
    let d₁ := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d₀ (a / a) ha (div_pos ha ha)
    let J₁ := Icc (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (s - Q.bottom))
      (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (t - Q.bottom))
    (
      (d₁.domain = Q.domain ∧ d₁.height = 1 ∧ d₁.bottom = 0 ∧
        d₁.top = PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (Q.top - Q.bottom) ∧
        d₁.compactSet = H ×ˢ J₁ ∧
        S '' GeneralReference.cylinder dₐ.toReferenceCylinder =
          GeneralReference.cylinder d₁.toReferenceCylinder ∧
        S '' GeneralReference.continuation dₐ.domain dₐ.bottom =
          GeneralReference.continuation d₁.domain d₁.bottom) ∧
      (∀ z : Space n × ℝ,
        (GeneralReference.compactObstacle dₐ).function z =
          a * (GeneralReference.compactObstacle d₁).function (S z)) ∧
      (∀ z : GeneralReference.cylinder dₐ.toReferenceCylinder,
        (GeneralReference.capacitaryPotential hn p hp dₐ z : EReal) =
          (a : EReal) *
            (GeneralReference.capacitaryPotential hn p hp d₁
              ⟨S z.val, by
                have hgeo := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_spec
                  p d₀ a a ha ha le_rfl
                dsimp only at hgeo
                rcases hgeo with ⟨_, _, _, _, _, _, _, _, _, _, himageη⟩
                rw [← himageη.1]
                exact ⟨z.val, z.property, rfl⟩⟩ : ℝ)) ∧
      (∀ z : GeneralReference.cylinder dₐ.toReferenceCylinder,
        GeneralReference.continuationPotential hn p hp dₐ
            ⟨z.val, z.property.1, z.property.2.1⟩ =
          a * GeneralReference.continuationPotential hn p hp d₁
            ⟨S z.val, by
              have hgeo := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_spec
                p d₀ a a ha ha le_rfl
              dsimp only at hgeo
              rcases hgeo with ⟨_, _, _, _, _, _, _, _, _, _, himageη⟩
              rw [← himageη.2]
              exact ⟨z.val, ⟨z.property.1, z.property.2.1⟩, rfl⟩⟩) ∧
      (∀ z : GeneralReference.continuation dₐ.domain dₐ.bottom,
        GeneralReference.continuationPotential hn p hp dₐ z =
          a * GeneralReference.continuationPotential hn p hp d₁
            ⟨S z.val, by
              have hgeo := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_spec
                p d₀ a a ha ha le_rfl
              dsimp only at hgeo
              rcases hgeo with ⟨_, _, _, _, _, _, _, _, _, _, himageη⟩
              rw [← himageη.2]
              exact ⟨z.val, z.property, rfl⟩⟩) ∧
      (∀ F : Set (Space n × ℝ), MeasurableSet F →
        F ⊆ GeneralReference.cylinder d₁.toReferenceCylinder →
        ENNReal.ofReal a * GeneralReference.capacitaryMeasure hn p hp d₁
          (Subtype.val ⁻¹' F) =
        GeneralReference.capacitaryMeasure hn p hp dₐ
          (Subtype.val ⁻¹' ((S.symm : Space n × ℝ → Space n × ℝ) '' F))) ∧
      GeneralReference.continuationMeasure hn p hp dₐ univ =
        ENNReal.ofReal a * GeneralReference.continuationMeasure hn p hp d₁ univ ∧
      GeneralReference.parabolicCapacity hn p hp dₐ =
        ENNReal.ofReal a * GeneralReference.parabolicCapacity hn p hp d₁ ∧
      (GeneralReference.parabolicCapacity hn p hp dₐ =
          sSup {m : ℝ≥0∞ | ∃ ν ∈ GeneralReference.admissibleSources p dₐ,
            m = ν (Subtype.val ⁻¹' dₐ.compactSet)} ∧
        GeneralReference.parabolicCapacity hn p hp d₁ =
          sSup {m : ℝ≥0∞ | ∃ ν ∈ GeneralReference.admissibleSources p d₁,
            m = ν (Subtype.val ⁻¹' d₁.compactSet)}) ∧
      (GeneralReference.IsPotentialRieszMeasure p
          (GeneralReference.continuation dₐ.domain dₐ.bottom)
          (fun z => GeneralReference.balayage p dₐ.domain dₐ.bottom
            (GeneralReference.compactObstacle dₐ) z)
          (GeneralReference.continuationMeasure hn p hp dₐ) ∧
        GeneralReference.IsPotentialRieszMeasure p
          (GeneralReference.continuation d₁.domain d₁.bottom)
          (fun z => GeneralReference.balayage p d₁.domain d₁.bottom
            (GeneralReference.compactObstacle d₁) z)
          (GeneralReference.continuationMeasure hn p hp d₁)) ∧
      volume J₁ = ENNReal.ofReal (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a) * volume (Icc s t) ∧
      ENNReal.ofReal a * volume J₁ =
        ENNReal.ofReal (a ^ (p.val - 1)) * volume (Icc s t)) := by
  classical
  dsimp only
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
  let dₐ : GeneralReference.CapacityDatum n :=
    { d₀ with height := a, height_pos := ha }
  let S : (Space n × ℝ) ≃ₜ (Space n × ℝ) :=
    PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph p a Q.bottom ha
  let d₁ := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p a d₀ (a / a) ha (div_pos ha ha)
  let J₁ := Icc (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (s - Q.bottom))
    (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (t - Q.bottom))
  have hgeo := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange_spec p d₀ a a ha ha le_rfl
  dsimp only at hgeo
  rcases hgeo with ⟨hscale, _, hdomains, hheights, hbott, htops, hsets,
    _, _, himage₁, himageₐ⟩
  have hd₁Domain : d₁.domain = Q.domain := hdomains.2
  have hd₁Height : d₁.height = 1 := by
    change a / a = 1
    field_simp [ha.ne']
  have hd₁Bottom : d₁.bottom = 0 := hbott.2
  have hd₁Top : d₁.top = PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a * (Q.top - Q.bottom) := by
    simpa [d₀] using htops.2
  have hset₁ : d₁.compactSet = S '' dₐ.compactSet := by
    simpa [d₀, dₐ, S] using hsets.2
  have himageCyl : S '' GeneralReference.cylinder dₐ.toReferenceCylinder =
      GeneralReference.cylinder d₁.toReferenceCylinder := by
    simpa [dₐ, S] using himageₐ.1
  have himageCont : S '' GeneralReference.continuation dₐ.domain dₐ.bottom =
      GeneralReference.continuation d₁.domain d₁.bottom := by
    simpa [dₐ, S] using himageₐ.2
  have htime := amplitudeTimeHomeomorph_image_Icc (p := p) a Q.bottom s t ha
  have hsetProduct : S '' K = H ×ˢ J₁ := by
    simpa [S, J₁] using
      amplitudeSpaceTimeHomeomorph_image_prod_Icc p a Q.bottom s t ha H
  have hset₁Product : d₁.compactSet = H ×ˢ J₁ := by
    calc
      d₁.compactSet = S '' dₐ.compactSet := hset₁
      _ = S '' K := by rfl
      _ = H ×ˢ J₁ := hsetProduct
  have hObMem (z : Space n × ℝ) :
      z ∈ dₐ.compactSet ↔ S z ∈ d₁.compactSet := by
    rw [hset₁]
    constructor
    · intro hz
      exact ⟨z, hz, rfl⟩
    · rintro ⟨w, hw, hsw⟩
      have hEq : w = z := S.injective hsw
      simpa [hEq] using hw
  have hObstacle : ∀ z : Space n × ℝ,
      (GeneralReference.compactObstacle dₐ).function z =
        a * (GeneralReference.compactObstacle d₁).function (S z) := by
    intro z
    simp only [GeneralReference.compactObstacle, Set.indicator_apply]
    by_cases hz : z ∈ dₐ.compactSet
    · have hsz : S z ∈ d₁.compactSet := (hObMem z).mp hz
      simp [hz, hsz, dₐ, hd₁Height]
    · have hsz : S z ∉ d₁.compactSet := fun hs => hz ((hObMem z).mpr hs)
      simp [hz, hsz, dₐ]
  have hpot := PParabolic.GeneralReference.capacitaryPotential_time_change hn p hp d₀ a a ha ha le_rfl
  dsimp only at hpot
  rcases hpot with ⟨_, hpot⟩
  have hpotA :=
    PParabolic.GeneralReference.capacitaryPotential_restriction_and_continuation
      hn p hp dₐ
  have hpot₁ :=
    PParabolic.GeneralReference.capacitaryPotential_restriction_and_continuation
      hn p hp d₁
  have hpotFinite : ∀ z : GeneralReference.cylinder dₐ.toReferenceCylinder,
      (GeneralReference.capacitaryPotential hn p hp dₐ z : EReal) =
        (a : EReal) *
          (GeneralReference.capacitaryPotential hn p hp d₁
            ⟨S z.val, by
              rw [← himageCyl]
              exact ⟨z.val, z.property, rfl⟩⟩ : ℝ) := by
    intro z
    exact hpot z
  have hcontFinite : ∀ z : GeneralReference.cylinder dₐ.toReferenceCylinder,
      GeneralReference.continuationPotential hn p hp dₐ
          ⟨z.val, z.property.1, z.property.2.1⟩ =
        a * GeneralReference.continuationPotential hn p hp d₁
          ⟨S z.val, by
            rw [← himageCont]
            exact ⟨z.val, ⟨z.property.1, z.property.2.1⟩, rfl⟩⟩ := by
    intro z
    let z₁ : GeneralReference.continuation d₁.domain d₁.bottom :=
      ⟨S z.val, by
        rw [← himageCont]
        exact ⟨z.val, ⟨z.property.1, z.property.2.1⟩, rfl⟩⟩
    let z₁c : GeneralReference.cylinder d₁.toReferenceCylinder :=
      ⟨S z.val, by
        rw [← himageCyl]
        exact ⟨z.val, z.property, rfl⟩⟩
    have h := hpotFinite z
    rw [hpotA.1 z, hpot₁.1 z₁c] at h
    exact EReal.coe_injective (by simpa only [← EReal.coe_mul] using h)
  have hmass := PParabolic.GeneralReference.capacitaryMeasure_mass_time_change hn p hp d₀ a a ha ha le_rfl
  dsimp only at hmass
  rcases hmass with ⟨_, _, _, hmeasure, _, hcapacity, _, _, _, hrepresentatives⟩
  have hcontinuationScale : ∀ z : GeneralReference.continuation dₐ.domain dₐ.bottom,
      GeneralReference.continuationPotential hn p hp dₐ z =
        a * GeneralReference.continuationPotential hn p hp d₁
          ⟨S z.val, by
            rw [← himageCont]
            exact ⟨z.val, z.property, rfl⟩⟩ := by
    obtain ⟨uₐ, u₁, huₐ, _, hu₁, _, hscaleU⟩ := hrepresentatives
    have huₐchar : (fun z : GeneralReference.continuation dₐ.domain dₐ.bottom => uₐ z.val) =
        GeneralReference.continuationPotential hn p hp dₐ :=
      (GeneralReference.continuationPotential_characterization
        hn p hp dₐ (fun z => uₐ z.val)).mp huₐ
    have hu₁char : (fun z : GeneralReference.continuation d₁.domain d₁.bottom => u₁ z.val) =
        GeneralReference.continuationPotential hn p hp d₁ :=
      (GeneralReference.continuationPotential_characterization
        hn p hp d₁ (fun z => u₁ z.val)).mp hu₁
    intro z
    let z₁ : GeneralReference.continuation d₁.domain d₁.bottom :=
      ⟨S z.val, by
        rw [← himageCont]
        exact ⟨z.val, z.property, rfl⟩⟩
    have hscaleU' : u₁ z₁.val = a⁻¹ * uₐ z.val := by
      have h := hscaleU z₁
      change u₁ (S z.val) = a⁻¹ * uₐ (S.symm (S z.val)) at h
      rw [S.symm_apply_apply] at h
      exact h
    calc
      GeneralReference.continuationPotential hn p hp dₐ z = uₐ z.val := by
        symm
        exact congrFun huₐchar z
      _ = a * (a⁻¹ * uₐ z.val) := by
        field_simp [ha.ne']
      _ = a * u₁ z₁.val := by rw [hscaleU']
      _ = a * GeneralReference.continuationPotential hn p hp d₁ z₁ := by
        rw [congrFun hu₁char z₁]
  have htotalₐ :
      GeneralReference.continuationMeasure hn p hp dₐ univ =
        GeneralReference.parabolicCapacity hn p hp dₐ := by
    simpa [GeneralReference.parabolicCapacity] using
      (PParabolic.GeneralReference.capacitaryMeasure_continuation hn p hp dₐ).2.2.1
  have htotal₁ :
      GeneralReference.continuationMeasure hn p hp d₁ univ =
        GeneralReference.parabolicCapacity hn p hp d₁ := by
    simpa [GeneralReference.parabolicCapacity] using
      (PParabolic.GeneralReference.capacitaryMeasure_continuation hn p hp d₁).2.2.1
  have htotal :
      GeneralReference.continuationMeasure hn p hp dₐ univ =
        ENNReal.ofReal a * GeneralReference.continuationMeasure hn p hp d₁ univ := by
    calc
      GeneralReference.continuationMeasure hn p hp dₐ univ =
          GeneralReference.parabolicCapacity hn p hp dₐ := htotalₐ
      _ = ENNReal.ofReal a * GeneralReference.parabolicCapacity hn p hp d₁ := hcapacity
      _ = ENNReal.ofReal a * GeneralReference.continuationMeasure hn p hp d₁ univ := by
        rw [← htotal₁]
  have hsupₐ := PParabolic.GeneralReference.parabolicCapacity_eq_sup hn p hp dₐ
  have hsup₁ := PParabolic.GeneralReference.parabolicCapacity_eq_sup hn p hp d₁
  have hrieszₐ :=
    (GeneralReference.continuationMeasure_characterization hn p hp dₐ
      (GeneralReference.continuationMeasure hn p hp dₐ)).mpr rfl
  have hriesz₁ :=
    (GeneralReference.continuationMeasure_characterization hn p hp d₁
      (GeneralReference.continuationMeasure hn p hp d₁)).mpr rfl
  have hvolume : volume J₁ =
      ENNReal.ofReal (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a) * volume (Icc s t) := by
    rw [Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul hscale.le]
    congr 1
    ring
  have hfactor : ENNReal.ofReal a * volume J₁ =
      ENNReal.ofReal (a ^ (p.val - 1)) * volume (Icc s t) := by
    calc
      ENNReal.ofReal a * volume J₁ =
          (ENNReal.ofReal a * ENNReal.ofReal (PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a)) *
            volume (Icc s t) := by rw [hvolume]; ac_rfl
      _ = ENNReal.ofReal (a * PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale p a) * volume (Icc s t) := by
        rw [ENNReal.ofReal_mul ha.le]
      _ = ENNReal.ofReal (a ^ (p.val - 1)) * volume (Icc s t) := by
        rw [mul_amplitudeTimeScale_eq_rpow_sub_one ha]
  exact ⟨⟨hd₁Domain, hd₁Height, hd₁Bottom, hd₁Top, hset₁Product,
      himageCyl, himageCont⟩,
    hObstacle, hpotFinite, hcontFinite, hcontinuationScale, hmeasure,
    htotal, hcapacity, ⟨hsupₐ.2.2, hsup₁.2.2⟩, ⟨hrieszₐ, hriesz₁⟩,
    hvolume, hfactor⟩

end PParabolic.GeneralReference

end
