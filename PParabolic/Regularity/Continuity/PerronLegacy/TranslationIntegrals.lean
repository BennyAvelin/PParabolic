/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.PerronLegacy.TranslationCutoff
public import PParabolic.Regularity.Continuity.PerronLegacy.EnergyInput
public import PParabolic.Regularity.Continuity.BackgroundTranslationIntegrals
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section
namespace Wiener.Resolutivity.Perron
open Set MeasureTheory Wiener LocalEnergy.Weak
open scoped ENNReal NNReal

/-- Transport the centered lower-truncation estimate to the source cube,
including the measure identities used in that transport. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Perron.perron_translation_integrals (p : PParabolic.Exponent) (q : ℝ)
    (hq : max p.val 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (x₀ : PParabolic.Space n) (R a b k : ℝ), 0 < R → a < b →
      ({x : PParabolic.Space n | ∀ i, |x i - x₀ i| < R} ×ˢ Ioo a b ⊆ U) →
      ∀ (ζ : PParabolic.Space n × ℝ → ℝ) (L : ℝ≥0), LipschitzWith L ζ →
      (∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) →
      (∀ t ∈ Icc a b,
        tsupport (fun x => ζ (x,t)) ⊆
          closure {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < R}) →
      (∀ x, ζ (x,a) = 0) →
      let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
      let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀,0)+z
      let ζ' := ζ ∘ T
      IsOpen (T ⁻¹' U) ∧
      (PParabolic.IsWeakSupersolutionWith p (T ⁻¹' U) (u ∘ T) (G ∘ T)) ∧
      MeasurePreserving (fun z : PParabolic.Space n × ℝ => (x₀+z.1,z.2))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x => x₀+x) ⁻¹' D) a b) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
        (∫⁻ z, f (x₀+z.1,z.2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x => x₀+x) ⁻¹' D) a b) =
          ∫⁻ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (∀ f : PParabolic.Space n × ℝ → ℝ≥0∞,
        essSup (fun t => ∫⁻ x in ((fun x => x₀+x) ⁻¹' D), f (x₀+x,t))
          (volume.restrict (Ioo a b)) =
        essSup (fun t => ∫⁻ x in D, f (x,t)) (volume.restrict (Ioo a b))) ∧
      (∀ z, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (T z) ∧
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' z = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (T z) ∧
        (if (u ∘ T) z < k then -(G ∘ T) z else 0) =
          (fun y => if u y < k then -G y else 0) (T z)) ∧
      let rhs : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal
        ((max (k-u y) 0)^p.val*ζ y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖^p.val +
          (max (k-u y) 0)^2*ζ y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y|)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
      essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (ζ (x,t)^q*(max (k-u (x,t)) 0)^2))
          (volume.restrict (Ioo a b)) +
        (∫⁻ y, ENNReal.ofReal
          (ζ y^q*‖if u y < k then -G y else 0‖^p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ ENNReal.ofReal C*rhs := by
  obtain ⟨C,hC,hcenter⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.perron_centered_lower_truncated_energy p q hq
  refine ⟨C,hC,?_⟩
  intro n U _hU u G hu x₀ R a b k hR hab hQ ζ L hζ hζ01 hs hbottom
  let D : Set (PParabolic.Space n) := {x | ∀ i, |x i-x₀ i| < R}
  let D₀ : Set (PParabolic.Space n) := {x | ∀ i, |x i| < R}
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x₀,0)+z
  let ζ' : PParabolic.Space n × ℝ → ℝ := ζ ∘ T
  have hDopen : IsOpen D := by
    have heq : D = ⋂ i : Fin n, {x : PParabolic.Space n | |x i-x₀ i| < R} := by
      ext x
      simp only [D, mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isOpen_iInter_of_finite (fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const)
  have hDmeas : MeasurableSet D := hDopen.measurableSet
  have hD0 : (fun x => x₀+x) ⁻¹' D = D₀ := by
    ext x
    simp [D, D₀, Pi.add_apply]
  have htranslate := PParabolic.Regularity.Internal.LocalEnergy.Weak.perron_translate_cutoff p U _hU u G hu x₀ R a b hQ ζ L hζ hζ01 hs hbottom
  rcases htranslate with ⟨hU',hu',hpre,hinc,hζ'lip,hζ'01,hζ'support,hζ's,hζ'bottom,hder⟩
  have hcentQ : D₀ ×ˢ Ioo a b ⊆ T ⁻¹' U := hinc
  have hcenter := hcenter n (T ⁻¹' U) hU' (u ∘ T) (G ∘ T) hu'
    R a b k hR hab hcentQ ζ' L hζ'lip hζ'01 hζ's hζ'bottom
  have hids := PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_translation_energy_identities
    x₀ D hDmeas a b ζ u G k
  have hmp := hids.1
  have hlintegral := hids.2.1
  have hesssup := hids.2.2.1
  have hrawgrad := hids.2.2.2
  have hT (z : PParabolic.Space n × ℝ) : T z = (x₀+z.1,z.2) := by
    change (x₀+z.1, (0:ℝ)+z.2) = _
    rw [zero_add]
  have hζ'eq : ζ' = (fun z : PParabolic.Space n × ℝ => ζ (x₀+z.1,z.2)) := by
    funext z
    change ζ (T z) = ζ (x₀+z.1,z.2)
    rw [hT]
  have hderiv (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (T z) ∧
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' z = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (T z) := by
    have hh := hrawgrad z
    constructor
    · rw [hζ'eq, hT]
      exact hh.2.1
    · rw [hζ'eq, hT]
      exact hh.1
  have hgradient (z : PParabolic.Space n × ℝ) :
      (if (u ∘ T) z < k then -(G ∘ T) z else 0) =
        (fun y => if u y < k then -G y else 0) (T z) := by
    change (if u (T z) < k then -G (T z) else 0) = _
    rw [hT]
  let fSup : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal
    (ζ y ^ q * (max (k-u y) 0)^2)
  have hSupEq :
      essSup (fun t => ∫⁻ x in D₀, ENNReal.ofReal
        (ζ' (x,t)^q*(max (k-(u∘T) (x,t)) 0)^2)) (volume.restrict (Ioo a b)) =
      essSup (fun t => ∫⁻ x in D, fSup (x,t)) (volume.restrict (Ioo a b)) := by
    calc
      _ = essSup (fun t => ∫⁻ x in D₀, fSup (x₀+x,t))
          (volume.restrict (Ioo a b)) := by
        apply essSup_congr_ae
        filter_upwards [] with t
        apply lintegral_congr_ae
        filter_upwards [] with x
        simp [fSup,ζ',T]
      _ = essSup (fun t => ∫⁻ x in ((fun x => x₀+x) ⁻¹' D), fSup (x₀+x,t))
          (volume.restrict (Ioo a b)) := by rw [← hD0]
      _ = _ := hesssup fSup
  let fSource : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal
    (ζ y^q*‖if u y<k then -G y else 0‖^p.val)
  have hSourceEq :
      (∫⁻ y, ENNReal.ofReal (ζ' y^q*
        ‖if (u∘T) y<k then -(G∘T) y else 0‖^p.val) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) =
      (∫⁻ y, fSource y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    calc
      _ = ∫⁻ y, fSource (x₀+y.1,y.2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b := by
        apply lintegral_congr_ae
        filter_upwards [] with y
        change fSource (T y) = fSource (x₀+y.1,y.2)
        rw [hT]
      _ = ∫⁻ y, fSource (x₀+y.1,y.2)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x => x₀+x) ⁻¹' D) a b := by rw [hD0]
      _ = _ := hlintegral fSource
  let fRhs : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal
    ((max (k-u y) 0)^p.val*ζ y^(q-p.val)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖^p.val +
      (max (k-u y) 0)^2*ζ y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y|)
  have hRhsEq :
      (∫⁻ y, ENNReal.ofReal
        ((max (k-(u∘T) y) 0)^p.val*ζ' y^(q-p.val)*
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ' y‖^p.val +
         (max (k-(u∘T) y) 0)^2*ζ' y^(q-1)*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ' y|)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b) = ∫⁻ y, fRhs y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    calc
      _ = ∫⁻ y, fRhs (x₀+y.1,y.2) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D₀ a b := by
        apply lintegral_congr_ae
        filter_upwards [] with y
        rw [(hderiv y).1, (hderiv y).2]
        change fRhs (T y) = fRhs (x₀+y.1,y.2)
        rw [hT]
      _ = ∫⁻ y, fRhs (x₀+y.1,y.2)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x => x₀+x) ⁻¹' D) a b := by rw [hD0]
      _ = _ := hlintegral fRhs
  refine ⟨hU', hu', hmp, hlintegral, hesssup, ?_, ?_⟩
  · intro z
    exact ⟨(hderiv z).1, (hderiv z).2, hgradient z⟩
  · change
      essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
        (ζ (x,t)^q*(max (k-u (x,t)) 0)^2)) (volume.restrict (Ioo a b)) +
      (∫⁻ y, fSource y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
      ENNReal.ofReal C * (∫⁻ y, fRhs y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)
    rw [← hSupEq, ← hSourceEq, ← hRhsEq]
    exact hcenter
end Wiener.Resolutivity.Perron
end
