/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.ContractionCoherence
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OldOrbit
import PParabolic.Supersolutions.Continuation.HomogeneousRay
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives

/-! Proof-specific comparison of the old and homogeneous future profiles. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter Set
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

private theorem future_finite_path_eq_semigroup {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {T c : ℝ}
    (hc : T < c) (d : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (t : PParabolic.FunctionSpaces.Evolution.Time T c) :
    (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T d c hc).interior t =
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
        ⟨t.val - T, sub_nonneg.mpr t.property.1.le⟩ d := by
  obtain ⟨V, _hinit, _hcont, hsemigroup, hfinite⟩ :=
    PParabolic.Supersolutions.Internal.Continuation.exists_homogeneous_ray_path
      hn p hp D T d
  have hpath : V ⟨t.val, t.property.1.le⟩ =
      (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T d c hc).interior t := by
    obtain ⟨_z, _dual, _U, _G, _hw, _hrep, _henergy, hpath⟩ := hfinite c hc
    simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hpath t
  have hsem := hsemigroup ⟨t.val, t.property.1.le⟩
  exact hpath.symm.trans hsem

/-- Identify finite-path sections with the fixed semigroup orbit and transfer its
order to the literal open future slab. -/
theorem canonical_glue_future_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {T c : ℝ} (hc : T < c)
    (v Vf Vg : PParabolic.Space n × ℝ → ℝ)
    (f g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hfg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, f x ≤ g x)
    (hv : AEStronglyMeasurable v (volume.restrict (D.carrier ×ˢ Ioo T c)))
    (hVf : AEStronglyMeasurable Vf (volume.restrict (D.carrier ×ˢ Ioo T c)))
    (hVg : AEStronglyMeasurable Vg (volume.restrict (D.carrier ×ˢ Ioo T c)))
    (hold : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime T c,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨t.val - T, sub_nonneg.mpr t.property.1⟩ f)
    (hsf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure T c,
      (fun x => Vf (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T f c hc).interior t)
    (hsg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure T c,
      (fun x => Vg (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g c hc).interior t) :
    v =ᵐ[volume.restrict (D.carrier ×ˢ Ioo T c)] Vf ∧
      ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo T c), v z ≤ Vg z := by
  let μ : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioo T c)
  have hprod : μ.prod ν =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict
        (D.carrier ×ˢ Ioo T c) := by
    change (volume.restrict D.carrier).prod (volume.restrict (Ioo T c)) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hvProd : AEStronglyMeasurable v (μ.prod ν) := by
    rw [hprod]
    exact hv
  have hVfProd : AEStronglyMeasurable Vf (μ.prod ν) := by
    rw [hprod]
    exact hVf
  have hVgProd : AEStronglyMeasurable Vg (μ.prod ν) := by
    rw [hprod]
    exact hVg

  have hholdTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure T c,
      (fun x => v (x,t.val)) =ᵐ[μ]
        (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨max (t.val - T) 0, le_max_right (t.val - T) 0⟩ f : PParabolic.Space n → ℝ) := by
    filter_upwards with t
    have ht := hold (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have harg : max (t.val - T) 0 = t.val - T :=
      max_eq_left (sub_nonneg.mpr t.property.1.le)
    simpa [harg] using ht
  have hsfTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure T c,
      (fun x => Vf (x,t.val)) =ᵐ[μ]
        (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨max (t.val - T) 0, le_max_right (t.val - T) 0⟩ f : PParabolic.Space n → ℝ) := by
    filter_upwards [hsf] with t hsection
    have hpath := future_finite_path_eq_semigroup hn p hp D hc f t
    have hpathAE := Lp.ext_iff.mp hpath
    have h := hsection.trans hpathAE
    have harg : max (t.val - T) 0 = t.val - T :=
      max_eq_left (sub_nonneg.mpr t.property.1.le)
    simpa [harg] using h
  have hsgTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure T c,
      (fun x => Vg (x,t.val)) =ᵐ[μ]
        (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨max (t.val - T) 0, le_max_right (t.val - T) 0⟩ g : PParabolic.Space n → ℝ) := by
    filter_upwards [hsg] with t hsection
    have hpath := future_finite_path_eq_semigroup hn p hp D hc g t
    have hpathAE := Lp.ext_iff.mp hpath
    have h := hsection.trans hpathAE
    have harg : max (t.val - T) 0 = t.val - T :=
      max_eq_left (sub_nonneg.mpr t.property.1.le)
    simpa [harg] using h

  have hholdReal : ∀ᵐ t ∂ν,
      (fun x => v (x,t)) =ᵐ[μ]
        (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨max (t - T) 0, le_max_right (t - T) 0⟩ f : PParabolic.Space n → ℝ) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := T) (T := c) (P := fun t =>
        (fun x => v (x,t)) =ᵐ[μ]
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
            ⟨max (t - T) 0, le_max_right (t - T) 0⟩ f : PParabolic.Space n → ℝ))).mp hholdTime
  have hsfReal : ∀ᵐ t ∂ν,
      (fun x => Vf (x,t)) =ᵐ[μ]
        (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨max (t - T) 0, le_max_right (t - T) 0⟩ f : PParabolic.Space n → ℝ) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := T) (T := c) (P := fun t =>
        (fun x => Vf (x,t)) =ᵐ[μ]
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
            ⟨max (t - T) 0, le_max_right (t - T) 0⟩ f : PParabolic.Space n → ℝ))).mp hsfTime
  have hsgReal : ∀ᵐ t ∂ν,
      (fun x => Vg (x,t)) =ᵐ[μ]
        (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨max (t - T) 0, le_max_right (t - T) 0⟩ g : PParabolic.Space n → ℝ) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
      (b := T) (T := c) (P := fun t =>
        (fun x => Vg (x,t)) =ᵐ[μ]
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
            ⟨max (t - T) 0, le_max_right (t - T) 0⟩ g : PParabolic.Space n → ℝ))).mp hsgTime

  have hEqSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, v (x,t) = Vf (x,t) := by
    filter_upwards [hholdReal, hsfReal] with t hvt hvf
    filter_upwards [hvt, hvf] with x hvx hvfx
    exact hvx.trans hvfx.symm
  have hEqProd :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hvProd hVfProd hEqSections
  have hEq : v =ᵐ[volume.restrict (D.carrier ×ˢ Ioo T c)] Vf := by
    rw [← hprod]
    exact hEqProd

  have horderSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, v (x,t) ≤ Vg (x,t) := by
    filter_upwards [hholdReal, hsgReal] with t hvt hvg
    let τ : Set.Ici (0 : ℝ) := ⟨max (t - T) 0, le_max_right (t - T) 0⟩
    have hmono := PParabolic.Equation.Evolution.homogeneousSemigroup_mono
      hn p hp D T f g hfg τ
    filter_upwards [hvt, hvg, hmono] with x hvx hvgx hmx
    exact hvx ▸ hvgx ▸ hmx

  let q : PParabolic.Space n × ℝ → ℝ := fun z => max (v z - Vg z) 0
  have hqProd : AEStronglyMeasurable q (μ.prod ν) := by
    have hsub : AEStronglyMeasurable (fun z => v z - Vg z) (μ.prod ν) :=
      hvProd.sub hVgProd
    exact continuous_max.comp_aestronglyMeasurable
      (hsub.prodMk aestronglyMeasurable_const)
  have hqSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, q (x,t) = 0 := by
    filter_upwards [horderSections] with t ht
    filter_upwards [ht] with x hx
    simp only [q]
    exact max_eq_right (sub_nonpos.mpr hx)
  have hqZeroProd :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hqProd aestronglyMeasurable_const hqSections
  have hqZero : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo T c),
      max (v z - Vg z) 0 = 0 := by
    rw [← hprod]
    change ∀ᵐ z ∂μ.prod ν, q z = 0
    exact hqZeroProd
  have horder : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo T c), v z ≤ Vg z := by
    filter_upwards [hqZero] with z hz
    exact sub_nonpos.mp (max_eq_right_iff.mp hz)
  exact ⟨hEq, horder⟩

end PParabolic.Internal.TierC.CapacityAddedTimeSlice
