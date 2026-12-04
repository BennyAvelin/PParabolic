/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.Equation.Weak.OpenDomain

import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Equation.Weak.AveragedResidual.FluxLimit

/-! Signed boundary pasting for the capacity added-time-slice argument. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

private theorem signed_paste_boundary_integrable {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b c T : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (D.carrier ×ˢ Set.Ioo b c))
    (f g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    Integrable (fun x => g x * φ.val (x,T))
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
    Integrable (fun x => f x * φ.val (x,T))
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let s : PParabolic.Space n → ℝ := fun x => φ.val (x,T)
  have hs : Continuous s := by
    exact φ.property.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hclosure : IsCompact (closure D.carrier) := D.geometry.2.2.1.isCompact_closure
  obtain ⟨C, hC⟩ := hclosure.bddAbove_image
    (continuous_norm.comp hs).continuousOn
  let C' := max C 0
  have hbound : ∀ᵐ x ∂μ, ‖s x‖ ≤ C' := by
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    exact (hC (mem_image_of_mem (fun y => ‖s y‖) (subset_closure hx))).trans
      (le_max_left C 0)
  have hsTop : MemLp s (⊤ : ℝ≥0∞) μ :=
    memLp_top_of_bound hs.aestronglyMeasurable C' hbound
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  have hs2 : MemLp s 2 μ := hsTop.mono_exponent (by norm_num)
  constructor
  · exact (Lp.memLp g).integrable_mul hs2
  · exact (Lp.memLp f).integrable_mul hs2

private theorem signed_paste_boundary_split {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b c T : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (D.carrier ×ˢ Set.Ioo b c))
    (f g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    (∫ x, (g x - f x) * φ.val (x,T)
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
    (∫ x, g x * φ.val (x,T)
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) -
    (∫ x, f x * φ.val (x,T)
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
  obtain ⟨hg, hf⟩ := signed_paste_boundary_integrable D φ f g
  calc
    ∫ x, (g x - f x) * φ.val (x,T)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier =
      ∫ x, (g x * φ.val (x,T) - f x * φ.val (x,T))
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
          congr 1
          funext x
          ring
    _ = (∫ x, g x * φ.val (x,T)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) -
        ∫ x, f x * φ.val (x,T)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier :=
      integral_sub hg hf

/-- Paste the old
supersolution to the raised homogeneous ray, align the old and unraised ray
gradients on the future slab, and retain the exact signed jump identity. -/
theorem canonical_glue_signed_paste {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T c : ℝ}
    (hbT : b < T) (_hc : T < c)
    (v Vf Vg : PParabolic.Space n × ℝ → ℝ)
    (G0 Kf Kg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hfg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, f x ≤ g x)
    (hEold : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier b c v G0)
    (hErawf : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier T c Vf Kf)
    (hvf : v =ᵐ[volume.restrict (D.carrier ×ˢ Set.Ioo T c)] Vf)
    (hOldTest : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (D.carrier ×ˢ Set.Ioo b c),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val)
        (volume.restrict (D.carrier ×ˢ Set.Ioo b c)) ∧
      ((∀ z, 0 ≤ φ.val z) →
        0 ≤ ∫ z in D.carrier ×ˢ Set.Ioo b c,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z))
    (hF : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c
        ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Vf)
        ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Kf) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (D.carrier ×ˢ Set.Ioo b c),
        Integrable
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Vf)
            ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Kf) φ.val)
          (volume.restrict (D.carrier ×ˢ Set.Ioo b c)) ∧
        (∫ z in D.carrier ×ˢ Set.Ioo b c,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Vf)
            ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Kf) φ.val z) =
          ∫ x, f x * φ.val (x,T)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c
        ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Vg)
        ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Kg) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (D.carrier ×ˢ Set.Ioo b c),
        Integrable
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Vg)
            ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Kg) φ.val)
          (volume.restrict (D.carrier ×ˢ Set.Ioo b c)) ∧
        (∫ z in D.carrier ×ˢ Set.Ioo b c,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Vg)
            ({z : PParabolic.Space n × ℝ | T < z.2}.indicator Kg) φ.val z) =
          ∫ x, g x * φ.val (x,T)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) :
    let W : PParabolic.Space n × ℝ → ℝ := fun z => if T < z.2 then Vg z else v z
    let HW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      fun z => if T < z.2 then Kg z else G0 z
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c W HW ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (D.carrier ×ˢ Set.Ioo b c) W HW ∧
      PParabolic.IsWeakSupersolution p (D.carrier ×ˢ Set.Ioo b c) W ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (D.carrier ×ˢ Set.Ioo b c),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val)
          (volume.restrict (D.carrier ×ˢ Set.Ioo b c)) ∧
        (∫ z in D.carrier ×ˢ Set.Ioo b c,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val z) =
          (∫ z in D.carrier ×ˢ Set.Ioo b c,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) +
          ∫ x, (g x - f x) * φ.val (x,T)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
  classical
  let Bc := D.carrier ×ˢ Set.Ioo b c
  let Ac := D.carrier ×ˢ Set.Ioo T c
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  have hBcmeas : MeasurableSet (D.carrier ×ˢ Set.Ioo b c) :=
    D.geometry.1.measurableSet.prod measurableSet_Ioo
  let Jf : PParabolic.Space n × ℝ → ℝ := {z | T < z.2}.indicator Vf
  let Lf : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := {z | T < z.2}.indicator Kf
  let Jg : PParabolic.Space n × ℝ → ℝ := {z | T < z.2}.indicator Vg
  let Lg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := {z | T < z.2}.indicator Kg
  let W : PParabolic.Space n × ℝ → ℝ := fun z => if T < z.2 then Vg z else v z
  let HW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun z => if T < z.2 then Kg z else G0 z
  have hD : IsOpen D.carrier := D.geometry.1
  have hbD : Bornology.IsBounded D.carrier := D.geometry.2.2.1
  have hμB : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b c =
      volume.restrict Bc := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hμA : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier T c =
      volume.restrict Ac := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hvfA : ∀ᵐ z ∂volume, z ∈ Ac → v z = Vf z :=
    (ae_restrict_iff' (D.geometry.1.measurableSet.prod measurableSet_Ioo)).mp hvf
  have hvfB : ∀ᵐ z ∂volume.restrict Bc, z ∈ Ac → v z = Vf z := by
    exact ae_mono Measure.restrict_le_self hvfA
  have hvfAμ : v =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier T c] Vf :=
    hμA.symm ▸ hvf
  have hrawf : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier T c v Kf := by
    apply PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hErawf) hvfAμ.symm
    exact EventuallyEq.rfl
  have hgrad0Kf' :=
    PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique
      p hD hD v G0 Kf hEold hrawf
  have hgrad0Kf : G0 =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier T c] Kf := by
    simpa only [Set.inter_self, max_eq_right hbT.le, min_self] using hgrad0Kf'.1
  have hgrad0KfA : G0 =ᵐ[volume.restrict Ac] Kf := hμA ▸ hgrad0Kf
  have hgrad0KfAmbient : ∀ᵐ z ∂volume, z ∈ Ac → G0 z = Kf z :=
    (ae_restrict_iff' (D.geometry.1.measurableSet.prod measurableSet_Ioo)).mp
      hgrad0KfA
  have hgrad0KfB : ∀ᵐ z ∂volume.restrict Bc, z ∈ Ac → G0 z = Kf z :=
    ae_mono Measure.restrict_le_self hgrad0KfAmbient
  have hvalue : (fun z => v z + (Jg z - Jf z)) =ᵐ[volume.restrict Bc] W := by
    filter_upwards [hvfB, ae_restrict_mem hBcmeas] with z hz hmem
    by_cases ht : T < z.2
    · have hzAc : z ∈ Ac := ⟨hmem.1, ht, hmem.2.2⟩
      have hsame := hz hzAc
      simp [W, Jg, Jf, ht, hsame]
    · simp [W, Jg, Jf, ht]
  have hgradient : (fun z => G0 z + (Lg z - Lf z)) =ᵐ[volume.restrict Bc] HW := by
    filter_upwards [hgrad0KfB, ae_restrict_mem hBcmeas] with z hz hmem
    by_cases ht : T < z.2
    · have hzAc : z ∈ Ac := ⟨hmem.1, ht, hmem.2.2⟩
      have hsame := hz hzAc
      simp [HW, Lg, Lf, ht, hsame]
    · simp [HW, Lg, Lf, ht]
  have hsum := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_raw
    hD hbD hEold
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient
      hD hbD hG.1 hF.1)
  have hEW : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c W HW := by
    apply PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hsum)
    · exact hμB.symm ▸ hvalue
    · exact hμB.symm ▸ hgradient
  have hlocal :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy hEW
  obtain ⟨hB, hcoh⟩ := hlocal.open_carriers
  have hIntegrand : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Bc,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val =ᵐ[
        volume.restrict Bc]
      (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val +
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jg Lg φ.val -
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jf Lf φ.val) := by
    intro φ
    filter_upwards [hvfB, hgrad0KfB, ae_restrict_mem hBcmeas] with z hvz hGz hmem
    by_cases ht : T < z.2
    · have hzAc : z ∈ Ac := ⟨hmem.1, ht, hmem.2.2⟩
      have hvsame := hvz hzAc
      have hGsame := hGz hzAc
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
        W, HW, Jg, Lg, Jf, Lf, ht, hvsame, hGsame]
    · simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
        W, HW, Jg, Lg, Jf, Lf, ht]
  have hResidual : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Bc,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val)
        (volume.restrict Bc) ∧
      (∫ z in Bc,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val z) =
        (∫ z in Bc,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) +
        ∫ x, (g x - f x) * φ.val (x,T) ∂μ := by
    intro φ
    have hIold := (hOldTest φ).1
    have hIf := (hF.2 φ).1
    have hIg := (hG.2 φ).1
    have hIf' : Integrable
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jf Lf φ.val)
        (volume.restrict Bc) := by simpa [Jf, Lf] using hIf
    have hIg' : Integrable
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jg Lg φ.val)
        (volume.restrict Bc) := by simpa [Jg, Lg] using hIg
    have hIW : Integrable
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val)
        (volume.restrict Bc) := by
      have hi := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
        (h := hEW) hbD φ.property.1 φ.property.2.1
      rw [hμB] at hi
      exact hi
    refine ⟨hIW, ?_⟩
    calc
      (∫ z in Bc,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val z) =
        ∫ z in Bc,
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z +
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jg Lg φ.val z -
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jf Lf φ.val z) := by
          apply integral_congr_ae
          exact hIntegrand φ
      _ = (∫ z in Bc,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) +
          (∫ z in Bc,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jg Lg φ.val z) -
          ∫ z in Bc,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jf Lf φ.val z := by
          calc
            ∫ z in Bc,
                (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z +
                  PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jg Lg φ.val z -
                  PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jf Lf φ.val z) =
              (∫ z in Bc,
                (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z +
                  PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jg Lg φ.val z)) -
                (∫ z in Bc,
                  PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jf Lf φ.val z) :=
              integral_sub (hIold.add hIg') hIf'
            _ = ((∫ z in Bc,
                    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) +
                  (∫ z in Bc,
                    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jg Lg φ.val z)) -
                ∫ z in Bc,
                  PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jf Lf φ.val z := by
              rw [integral_add hIold hIg']
      _ = (∫ z in Bc,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) +
          ∫ x, (g x - f x) * φ.val (x,T) ∂μ := by
          rw [show (∫ z in Bc,
                PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jg Lg φ.val z) =
                ∫ x, g x * φ.val (x,T) ∂μ from by simpa [Jg, Lg] using (hG.2 φ).2,
              show (∫ z in Bc,
                PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jf Lf φ.val z) =
                ∫ x, f x * φ.val (x,T) ∂μ from by simpa [Jf, Lf] using (hF.2 φ).2,
            signed_paste_boundary_split D φ f g]
          ring
  have hsign (φ : PParabolic.Analysis.smoothTestSubmodule Bc)
      (hφ : ∀ z, 0 ≤ φ.val z) :
      0 ≤ ∫ z in Bc,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val z := by
    rw [(hResidual φ).2]
    apply add_nonneg ((hOldTest φ).2 hφ)
    apply integral_nonneg_of_ae
    filter_upwards [hfg] with x hfgx
    exact mul_nonneg (sub_nonneg.mpr hfgx) (hφ (x,T))
  refine ⟨hEW, hcoh, ⟨hB, HW, hcoh, ?_⟩, hResidual⟩
  intro φ hφ
  simpa [Bc] using hsign φ hφ

end PParabolic.Internal.TierC.CapacityAddedTimeSlice
