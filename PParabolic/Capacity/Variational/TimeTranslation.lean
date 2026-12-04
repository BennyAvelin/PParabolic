/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.TimeChange
public import PParabolic.GeneralReference.VariationalCapacity

import PParabolic.Equation.Scaling.Tests
import PParabolic.Equation.Weak.AveragedResidual.Pairing
import PParabolic.Equation.Scaling.AmplitudeTime

/-! Translation of variational capacity along the time axis. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

private def shift {n : ℕ} (b : ℝ) (f : Space n × ℝ → ℝ) : Space n × ℝ → ℝ :=
  PParabolic.Equation.LocalEnergy.Scaling.pushedTest 0 b 1 1 f

private def shiftMap {n : ℕ} (b : ℝ) (z : Space n × ℝ) : Space n × ℝ :=
  (z.1, z.2 - b)

private def shiftHomeomorph {n : ℕ} (b : ℝ) :
    (Space n × ℝ) ≃ₜ (Space n × ℝ) :=
  (Homeomorph.refl (Space n)).prodCongr (Homeomorph.addRight (-b))

private theorem shift_eq_comp {n : ℕ} (b : ℝ) (f : Space n × ℝ → ℝ) :
    shift b f = f ∘ shiftMap b := by
  funext z
  simp [shift, shiftMap, PParabolic.Equation.LocalEnergy.Scaling.pushedTest]

private theorem shift_homeomorph_apply {n : ℕ} (b : ℝ) (z : Space n × ℝ) :
    shiftHomeomorph b z = shiftMap b z := by
  rfl

private theorem shift_map_eq_homeomorph {n : ℕ} (b : ℝ) :
    shiftMap (n := n) b = shiftHomeomorph (n := n) b := by
  funext z
  exact (shift_homeomorph_apply b z).symm

private theorem shift_cont_diff {n : ℕ} (b : ℝ) {f : Space n × ℝ → ℝ}
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) : ContDiff ℝ (∞ : ℕ∞ω) (shift b f) := by
  rw [shift_eq_comp]
  apply hf.comp
  change ContDiff ℝ (∞ : ℕ∞ω) (fun z : Space n × ℝ => (z.1, z.2 - b))
  fun_prop

private theorem shift_has_compact_support {n : ℕ} (b : ℝ) {f : Space n × ℝ → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (shift b f) := by
  rw [shift_eq_comp]
  exact hf.comp_homeomorph (shiftHomeomorph b)

private theorem shift_tsupport {n : ℕ} (b : ℝ) (f : Space n × ℝ → ℝ) :
    tsupport (shift b f) = shiftHomeomorph (n := n) b ⁻¹' tsupport f := by
  rw [shift_eq_comp, shift_map_eq_homeomorph]
  exact tsupport_comp_eq_preimage f (shiftHomeomorph (n := n) b)

private theorem shift_domain_support {n : ℕ} (D : GeneralReference.ReferenceDomain n)
    (b : ℝ) {f : Space n × ℝ → ℝ}
    (hf : tsupport f ⊆ D.carrier ×ˢ (univ : Set ℝ)) :
    tsupport (shift b f) ⊆ D.carrier ×ˢ (univ : Set ℝ) := by
  intro z hz
  rw [shift_tsupport] at hz
  have hz' := hf hz
  rcases hz' with ⟨hx, _⟩
  exact ⟨by simpa [shiftHomeomorph] using hx, mem_univ _⟩

private theorem shift_ray_support {n : ℕ} (D : GeneralReference.ReferenceDomain n)
    (b c : ℝ) {f : Space n × ℝ → ℝ}
    (hf : tsupport f ⊆ GeneralReference.continuation D c) :
    tsupport (shift b f) ⊆ GeneralReference.continuation D (c + b) := by
  intro z hz
  rw [shift_tsupport] at hz
  have hz' := hf hz
  rcases hz' with ⟨hx, ht⟩
  refine ⟨by simpa [shiftHomeomorph] using hx, ?_⟩
  change c < z.2 - b at ht
  change c + b < z.2
  linarith

private theorem shift_measure_preserving {n : ℕ} (b : ℝ) :
    MeasurePreserving (shiftMap b) (volume : Measure (Space n × ℝ)) volume := by
  change MeasurePreserving (fun z : Space n × ℝ => (z.1, z.2 + -b))
    ((volume : Measure (Space n)).prod volume) ((volume : Measure (Space n)).prod volume)
  exact (MeasurePreserving.id (volume : Measure (Space n))).prod
    (measurePreserving_add_right (μ := (volume : Measure ℝ)) (-b))

private theorem shift_measurable_embedding {n : ℕ} (b : ℝ) :
    MeasurableEmbedding (shiftMap (n := n) b) := by
  let e : (Space n × ℝ) ≃ᵐ (Space n × ℝ) := MeasurableEquiv.addRight (0, -b)
  have he : shiftMap (n := n) b = e := by
    funext z
    rcases z with ⟨x, t⟩
    change (x, t - b) = (x + 0, t + -b)
    simp [sub_eq_add_neg]
  rw [he]
  exact e.measurableEmbedding

private theorem shift_ray_measure_preserving {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b c : ℝ) :
    MeasurePreserving (shiftMap b)
      (volume.restrict (GeneralReference.continuation D (c + b)))
      (volume.restrict (GeneralReference.continuation D c)) := by
  have hpre : shiftMap b ⁻¹' GeneralReference.continuation D c =
      GeneralReference.continuation D (c + b) := by
    ext z
    rcases z with ⟨x, t⟩
    simp [shiftMap, GeneralReference.continuation]
    intro _
    constructor <;> intro ht <;> linarith
  have hs' : MeasurableSet (GeneralReference.continuation D c) :=
    D.geometry.1.measurableSet.prod measurableSet_Ioi
  simpa only [hpre] using (shift_measure_preserving b).restrict_preimage hs'

private theorem shift_gradient {n : ℕ} (b : ℝ) {f : Space n × ℝ → ℝ}
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (z : Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (shift b f) z =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (shiftMap b z) := by
  rw [shift]
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest
    0 b 1 1 hf z]
  simp [shiftMap]

private theorem shift_time_derivative {n : ℕ} (b : ℝ) {f : Space n × ℝ → ℝ}
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (z : Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (shift b f) z =
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f (shiftMap b z) := by
  rw [shift]
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest
    0 b 1 1 hf z]
  simp [shiftMap]

private theorem shift_cancel {n : ℕ} (b : ℝ) (f : Space n × ℝ → ℝ) :
    shift b (shift (-b) f) = f := by
  funext z
  simp [shift, PParabolic.Equation.LocalEnergy.Scaling.pushedTest]

private abbrev variationalCompetitor {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b : ℝ) (K : Set (Space n × ℝ)) :=
  {f : Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
    tsupport f ⊆ D.carrier ×ˢ (univ : Set ℝ) ∧
    ∀ z ∈ GeneralReference.continuation D b,
      K.indicator (fun _ => (1 : ℝ)) z ≤ f z}

private abbrev variationalTest {n : ℕ} (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ) :=
  {f : Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
    tsupport f ⊆ GeneralReference.continuation D b ∧
    (∫⁻ z in GeneralReference.continuation D b,
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) ≤ 1}

private noncomputable def variationalObjective {n : ℕ} (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (K : Set (Space n × ℝ)) (φ : variationalCompetitor D b K) : ℝ≥0∞ :=
  (∫⁻ z in GeneralReference.continuation D b,
    ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) +
  (⨆ ψ : variationalTest p D b,
    ENNReal.ofReal |∫ z in GeneralReference.continuation D b,
      φ.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^ p.dual.val

private theorem shift_gradient_energy_eq {n : ℕ} (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b c : ℝ) {f : Space n × ℝ → ℝ}
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) :
    (∫⁻ z in GeneralReference.continuation D (c + b),
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (shift b f) z‖ ^ p.val) =
    (∫⁻ z in GeneralReference.continuation D c,
      ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val) := by
  let F : Space n × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z‖ ^ p.val
  have hmp := shift_ray_measure_preserving D b c
  have hemb := shift_measurable_embedding (n := n) b
  calc
    (∫⁻ z in GeneralReference.continuation D (c + b),
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          (shift b f) z‖ ^ p.val) =
      ∫⁻ z in GeneralReference.continuation D (c + b), F (shiftMap b z) := by
        apply lintegral_congr_ae
        filter_upwards [] with z
        simp only [F, shift_gradient b hf z]
    _ = ∫⁻ z in GeneralReference.continuation D c, F z :=
      hmp.lintegral_comp_emb hemb F

private theorem shift_pairing_eq {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b c : ℝ)
    (f g : Space n × ℝ → ℝ)
    (hg : ContDiff ℝ (∞ : ℕ∞ω) g) :
    (∫ z in GeneralReference.continuation D (c + b),
      shift b f z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (shift b g) z) =
    (∫ z in GeneralReference.continuation D c,
      f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g z) := by
  let F : Space n × ℝ → ℝ := fun z =>
    f z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g z
  have hmp := shift_ray_measure_preserving D b c
  have hemb := shift_measurable_embedding (n := n) b
  calc
    (∫ z in GeneralReference.continuation D (c + b),
        shift b f z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (shift b g) z) =
      ∫ z in GeneralReference.continuation D (c + b), F (shiftMap b z) := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp only [F]
        rw [shift_eq_comp b f, Function.comp_apply,
          shift_time_derivative b hg z]
    _ = ∫ z in GeneralReference.continuation D c, F z :=
      hmp.integral_comp hemb F

private theorem variational_objective_shift_le {n : ℕ} (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (K K₀ : Set (Space n × ℝ))
    (φ₀ : variationalCompetitor D 0 K₀)
    (φ : variationalCompetitor D b K)
    (hφ : φ.val = shift b φ₀.val) :
    variationalObjective p D b K φ ≤
      variationalObjective p D 0 K₀ φ₀ := by
  have hgradient :
      (∫⁻ z in GeneralReference.continuation D b,
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val) =
      (∫⁻ z in GeneralReference.continuation D 0,
        ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ₀.val z‖ ^ p.val) := by
    rw [hφ]
    simpa only [zero_add] using
      shift_gradient_energy_eq p D b 0 (f := φ₀.val) φ₀.property.1
  have hdual :
      (⨆ ψ : variationalTest p D b,
        ENNReal.ofReal |∫ z in GeneralReference.continuation D b,
          φ.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ≤
      (⨆ ψ : variationalTest p D 0,
        ENNReal.ofReal |∫ z in GeneralReference.continuation D 0,
          φ₀.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) := by
    apply iSup_le
    intro ψ
    let ψ₀ : variationalTest p D 0 := by
      refine ⟨shift (-b) ψ.val, ?_⟩
      refine ⟨shift_cont_diff (-b) ψ.property.1,
        shift_has_compact_support (-b) ψ.property.2.1,
        (by
          have hcancel : b + -b = 0 := by ring
          simpa only [hcancel] using
            shift_ray_support D (-b) b ψ.property.2.2.1), ?_⟩
      calc
        (∫⁻ z in GeneralReference.continuation D 0,
          ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (shift (-b) ψ.val) z‖ ^ p.val) =
            ∫⁻ z in GeneralReference.continuation D b,
              ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z‖ ^ p.val :=
          (by
            have hcancel : b + -b = 0 := by ring
            simpa only [hcancel] using
              shift_gradient_energy_eq p D (-b) b (f := ψ.val) ψ.property.1)
        _ ≤ 1 := ψ.property.2.2.2
    have hback : shift b ψ₀.val = ψ.val := by
      simpa [ψ₀] using shift_cancel b ψ.val
    have hpair :
        (∫ z in GeneralReference.continuation D b,
          φ.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z) =
        (∫ z in GeneralReference.continuation D 0,
          φ₀.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ₀.val z) := by
      calc
        _ = ∫ z in GeneralReference.continuation D b,
            shift b φ₀.val z *
              PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (shift b ψ₀.val) z := by
          rw [hφ, ← hback]
        _ = _ := by
          simpa only [zero_add] using shift_pairing_eq D b 0 φ₀.val ψ₀.val
            ψ₀.property.1
    rw [hpair]
    exact le_iSup_of_le ψ₀ le_rfl
  unfold variationalObjective
  exact add_le_add hgradient.le
    (ENNReal.rpow_le_rpow hdual (le_of_lt p.dual.pos))

/-- 
The infinite-horizon variational capacity of a reference datum is at most that of its unit-amplitude translate to bottom zero. -/
theorem variationalCapacity_le_of_translate_bottom {n : ℕ} (p : Exponent)
    (hp : 2 < p.val) (d : GeneralReference.CapacityDatum n) :
    let d₀ := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p 1 d 1 (by norm_num) (by norm_num)
    GeneralReference.variationalCapacity p hp d.domain d.bottom d.compactSet
        d.isCompact (fun _ hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩) ≤
      GeneralReference.variationalCapacity p hp d₀.domain d₀.bottom d₀.compactSet
        d₀.isCompact (fun _ hz => ⟨(d₀.subset hz).1, (d₀.subset hz).2.1⟩) := by
  classical
  let d₀ := PParabolic.GeneralReference.CapacityDatum.amplitudeTimeChange p 1 d 1 (by norm_num) (by norm_num)
  let S := PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph (n := n) p 1 d.bottom (by norm_num)
  have hS (z : Space n × ℝ) : S z = shiftMap d.bottom z := by
    dsimp only [S]
    rw [PParabolic.Equation.LocalEnergy.Scaling.amplitudeSpaceTimeHomeomorph_apply]
    simp [PParabolic.Equation.LocalEnergy.Scaling.amplitudeTimeScale, shiftMap]
  have hK₀ : d₀.compactSet = shiftMap d.bottom '' d.compactSet := by
    change S '' d.compactSet = shiftMap d.bottom '' d.compactSet
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, hzw⟩
      exact ⟨w, hw, (hS w).symm.trans hzw⟩
    · rintro ⟨w, hw, hzw⟩
      exact ⟨w, hw, (hS w).trans hzw⟩
  change
    (⨅ φ : variationalCompetitor d.domain d.bottom d.compactSet,
      variationalObjective p d.domain d.bottom d.compactSet φ) ≤
    (⨅ φ : variationalCompetitor d₀.domain d₀.bottom d₀.compactSet,
      variationalObjective p d₀.domain d₀.bottom d₀.compactSet φ)
  apply le_iInf
  intro φ₀
  let φ : variationalCompetitor d.domain d.bottom d.compactSet := by
    refine ⟨shift d.bottom φ₀.val, ?_⟩
    refine ⟨shift_cont_diff d.bottom φ₀.property.1,
      shift_has_compact_support d.bottom φ₀.property.2.1,
      shift_domain_support d.domain d.bottom φ₀.property.2.2.1, ?_⟩
    intro z hz
    have hshift : shiftMap d.bottom z ∈ GeneralReference.continuation d.domain 0 := by
      rcases hz with ⟨hx, ht⟩
      refine ⟨hx, ?_⟩
      change 0 < z.2 - d.bottom
      change d.bottom < z.2 at ht
      linarith
    have hmajor := φ₀.property.2.2.2 (shiftMap d.bottom z) hshift
    have hmem : z ∈ d.compactSet ↔
        shiftMap d.bottom z ∈ shiftMap d.bottom '' d.compactSet := by
      constructor
      · intro hzK
        exact ⟨z, hzK, rfl⟩
      · rintro ⟨w, hw, hEq⟩
        have hinj : Function.Injective (shiftMap (n := n) d.bottom) := by
          simpa only [shift_map_eq_homeomorph] using
            (shiftHomeomorph (n := n) d.bottom).injective
        have : w = z := hinj hEq
        simpa [this] using hw
    have hindicator : d.compactSet.indicator (fun _ => (1 : ℝ)) z =
        d₀.compactSet.indicator (fun _ => (1 : ℝ)) (shiftMap d.bottom z) := by
      rw [hK₀]
      change (if z ∈ d.compactSet then (1 : ℝ) else 0) =
        (if shiftMap d.bottom z ∈ shiftMap d.bottom '' d.compactSet then
          (1 : ℝ) else 0)
      rw [hmem]
    rw [shift_eq_comp, Function.comp_apply, hindicator]
    exact hmajor
  have hφ : φ.val = shift d.bottom φ₀.val := rfl
  have hcost := variational_objective_shift_le p d.domain d.bottom
    d.compactSet d₀.compactSet φ₀ φ hφ
  exact (iInf_le _ φ).trans hcost

end PParabolic.GeneralReference
