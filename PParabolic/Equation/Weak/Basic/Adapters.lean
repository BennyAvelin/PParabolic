/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Integrability
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Evolution.Equation
import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn
namespace Wiener.LocalEnergy.Weak.HasLocalEnergy
end Wiener.LocalEnergy.Weak.HasLocalEnergy


/-! Measure transport for interior-time profiles and conversion between full
Sobolev profiles and raw energy data. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Weak
open Evolution

/-- The existing actual-time measure maps to restricted Lebesgue measure. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.map_timeMeasure (b T : ℝ) :
    Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      volume.restrict (Ioo b T) :=
  map_comap_subtype_coe measurableSet_Ioo volume

/-- Bochner membership on real interior times is exactly membership on the
existing actual-time subtype. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {q : ℝ≥0∞} {b T : ℝ} {f : ℝ → E} :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ↔
      MemLp f q (volume.restrict (Ioo b T)) := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_timeMeasure b T]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff.symm

/-- AE real-time statements transport to actual interior-time subtypes. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff {b T : ℝ} {P : ℝ → Prop} :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val) ↔ ∀ᵐ t ∂volume.restrict (Ioo b T), P t := by
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_timeMeasure b T]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.symm

/-- Local energy data produce the corresponding Sobolev profiles indexed by
actual interior times, for use in nonlinear spatial and localized-dual results. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy.exists_time_profile {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hc : IsCompact (closure U))
    (hUD : closure U ⊆ D) (a c : ℝ) (hba : b < a) (hac : a < c) (hcT : c < T) :
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p hU,
      MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
          (fun x => V (x,t.val)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
          (fun x => G (x,t.val)) := by
  obtain ⟨z, hz, hs⟩ := h.exists_profile U hU hc hUD a c hba hac hcT
  exact ⟨fun t => z t.val, PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hz, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hs⟩

/-- Full raw energy supplies genuine local source energy, with no H path. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G where
  value_aestronglyMeasurable := h.value_memLp.aestronglyMeasurable
  gradient_aestronglyMeasurable := h.gradient_memLp.aestronglyMeasurable
  localEnergy := fun _U _ _ hUD _a _c hba _ hcT => (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := h)
    (subset_closure.trans hUD) (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩))

/-- Conversely, actual full Sobolev Bochner profiles and joint measurable raw
representatives give full raw energy. The weak gradient is produced from the
graph property, not supplied as an additional identity. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (z : ℝ → PParabolic.Sobolev p hD) (hz : MemLp z p.q (volume.restrict (Ioo b T)))
    (hV : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hG : AEStronglyMeasurable G (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hshare : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => V (x,t)) ∧
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        (fun x => G (x,t))) : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hv : MemLp (fun t => (z t).val.fst) p.q ν :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.fullValueContinuousLinearMap p hD).comp_memLp' hz
  have hg : MemLp (fun t => (z t).val.snd) p.q ν :=
    (PParabolic.Sobolev.gradientContinuousLinearMap (p := p) (ho := hD)).comp_memLp' hz
  obtain ⟨ev, _, hev⟩ := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
    (μ := μ) (ν := ν) (E := ℝ) p
  obtain ⟨eg, _, heg⟩ := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
    (μ := μ) (ν := ν) (E := PParabolic.HilbertVec n) p
  let v := ev.symm (hv.toLp _)
  let g := eg.symm (hg.toLp _)
  have hvs : ∀ᵐ t ∂ν, (fun x => v (x,t)) =ᵐ[μ] fun x => V (x,t) := by
    filter_upwards [hev (hv.toLp _), hv.coeFn_toLp, hshare] with t ht hvt hs
    rw [hvt] at ht
    exact ht.symm.trans hs.1
  have hgs : ∀ᵐ t ∂ν, (fun x => g (x,t)) =ᵐ[μ] fun x => G (x,t) := by
    filter_upwards [heg (hg.toLp _), hg.coeFn_toLp, hshare] with t ht hgt hs
    rw [hgt] at ht
    exact ht.symm.trans hs.2
  have hvp : (v : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ.prod ν] V :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections (Lp.aestronglyMeasurable v) hV hvs
  have hgp : (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[μ.prod ν] G :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections (Lp.aestronglyMeasurable g) hG hgs
  refine ⟨MemLp.ae_eq hvp (Lp.memLp v), MemLp.ae_eq hgp (Lp.memLp g), ?_⟩
  filter_upwards [hshare] with t ht
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (z t).property) ht.1)
  intro i
  filter_upwards [ht.2] with x hx
  exact congrArg (fun w : PParabolic.HilbertVec n => w i) hx

end Wiener.LocalEnergy.Weak
