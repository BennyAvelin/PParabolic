/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullGradient
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Caccioppoli
end Wiener.LocalEnergy.Caccioppoli


/-! Actual product representatives produced from the original full Sobolev profile. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Caccioppoli
open Evolution

/-- Spatial-first section projection preserves the common full-measure time set. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α × β → Prop} (h : ∀ᵐ y ∂μ.prod ν, P y) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, P (x,t) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

/-- Measurable raw representatives with equal sections agree on the product.
Sectionwise equality alone, without joint measurability, would not suffice. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f g : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = g (x,t)) :
    f =ᵐ[μ.prod ν] g := by
  have hm : MeasurableSet {y : α × β | hf.mk f y = hg.mk g y} :=
    measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable
      hg.stronglyMeasurable_mk.measurable
  have hmk : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, hf.mk f (x,t) = hg.mk g (x,t) := by
    filter_upwards [hsec, PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hf.ae_eq_mk,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hg.ae_eq_mk] with t ht hf_t hg_t
    filter_upwards [ht, hf_t, hg_t] with x hx hfx hgx
    exact hfx.symm.trans (hx.trans hgx)
  have hmkprod : hf.mk f =ᵐ[μ.prod ν] hg.mk g :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hmk)
  exact hf.ae_eq_mk.trans (hmkprod.trans hg.ae_eq_mk.symm)

/-- The literal scalar projection on full Sobolev classes. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.fullValueContinuousLinearMap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) :
    PParabolic.Sobolev p ho →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
  LinearMap.mkContinuous
    { toFun z := z.val.fst
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 (fun z => by
      change ‖z.val.fst‖ ≤ 1 * ‖z.val‖
      rw [one_mul]
      exact WithLp.norm_fst_le _ z.val)

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}
  {hb : Bornology.IsBounded D} {hn : 2 ≤ n} {b T : ℝ}

/-- The actual full profile produces both joint classes; no gradient witness or
bound is an input. Both sections use one common full-measure time set. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.exists_full_joint_value_gradient (hb : Bornology.IsBounded D)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ v : Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
    ∃ a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.fst) ∧
        ((fun x => a (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd) := by
  have hv : MemLp (fun t => (z t).val.fst) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.fullValueContinuousLinearMap p ho).comp_memLp' hz
  obtain ⟨e, _, he⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := ℝ) p
  obtain ⟨a, ha⟩ := PParabolic.FunctionSpaces.Internal.Replacement.exists_full_joint_gradient hb z hz
  let v := e.symm (hv.toLp (fun t => (z t).val.fst))
  refine ⟨v, a, ?_⟩
  filter_upwards [he (hv.toLp (fun t => (z t).val.fst)), hv.coeFn_toLp, ha]
    with t ht hvt hat
  rw [hvt] at ht
  exact ⟨ht.symm, hat⟩

/-- A source raw value representative inherits its actual full-profile Lp
membership. The original path identifies the values, with no bound needed. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.full_raw_value_memLp
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d)
    {U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hU : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.interior t) :
    MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨v, _, hv⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.exists_full_joint_value_gradient hb z hu.1
  have heq : U =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] v := by
    apply PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hU (Lp.aestronglyMeasurable v)
    filter_upwards [hshare, hu.2.2.1, hv] with t hUt hzt hvt
    exact hUt.trans (hzt.symm.trans hvt.1.symm)
  exact (memLp_congr_ae heq).2 (Lp.memLp v)

end Wiener.LocalEnergy.Caccioppoli
