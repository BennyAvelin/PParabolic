/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Analysis.MovingTimeAverages
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.AveragedResidual

/-- Extend an actual representative by zero outside its source time interval. -/
noncomputable def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension {α : Type*} [MeasurableSpace α]
    (a b : ℝ) (f : α × ℝ → ℝ) : α × ℝ → ℝ :=
  (Set.univ ×ˢ Ioo a b).indicator f

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {q : ℝ≥0∞} {a b : ℝ}
    (f : α × ℝ → ℝ)
    (hf : MemLp f q (μ.prod (volume.restrict (Ioo a b)))) :
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b f) q (μ.prod volume) := by
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, MeasureTheory.memLp_indicator_iff_restrict
    (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet]
  have hmeasure : (μ.prod volume).restrict (Set.univ ×ˢ Ioo a b) =
      μ.prod (volume.restrict (Ioo a b)) := by
    rw [← Measure.prod_restrict (μ := μ) (ν := volume)
      (s := Set.univ) (t := Ioo a b)]
    simp
  rw [hmeasure]
  exact hf

/-- A zero-extended source pairing on the full time line is exactly its original
restricted-cylinder pairing. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_pairing_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {a b : ℝ}
    (f q : α × ℝ → ℝ) :
    (∫ z, f z * q z ∂(μ.prod (volume.restrict (Ioo a b)))) =
      ∫ z, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b f z * q z ∂(μ.prod volume) := by
  let s : Set (α × ℝ) := Set.univ ×ˢ Ioo a b
  have hs : MeasurableSet s := MeasurableSet.univ.prod measurableSet_Ioo
  have hpoint (z : α × ℝ) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b f z * q z = s.indicator (fun w => f w * q w) z := by
    by_cases hz : z ∈ s <;> simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, s, hz]
  have hmeasure : μ.prod (volume.restrict (Ioo a b)) =
      (μ.prod volume).restrict s := by
    dsimp [s]
    simpa using Measure.prod_restrict (μ := μ) (ν := volume)
      (s := Set.univ) (t := Ioo a b)
  calc
    (∫ z, f z * q z ∂(μ.prod (volume.restrict (Ioo a b)))) =
        ∫ z, f z * q z ∂(μ.prod volume).restrict s := by rw [hmeasure]
    _ = ∫ z in s, f z * q z ∂(μ.prod volume) := rfl
    _ = ∫ z, s.indicator (fun w => f w * q w) z ∂(μ.prod volume) :=
      (integral_indicator hs).symm
    _ = ∫ z, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b f z * q z ∂(μ.prod volume) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => (hpoint z).symm

private theorem timeShiftMeasurable {α : Type*} [MeasurableSpace α] :
    Measurable (fun z : (α × ℝ) × ℝ => (z.1.1, z.1.2 + z.2)) := by
  let f : (α × ℝ) × ℝ → α × ℝ := fun z => (z.1.1, z.1.2 + z.2)
  have hfirst : Measurable (fun z : (α × ℝ) × ℝ => z.1.1) :=
    measurable_fst.comp measurable_fst
  have hsecond : Measurable (fun z : (α × ℝ) × ℝ => z.1.2 + z.2) :=
    (measurable_snd.comp measurable_fst).add measurable_snd
  exact Measurable.prod (f := f) hfirst hsecond

/-- Fixed time translation preserves the product of an arbitrary spatial measure
and Lebesgue time measure. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (r : ℝ) :
    MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
      (μ.prod volume) (μ.prod volume) := by
  have h := MeasureTheory.MeasurePreserving.prod
    (MeasureTheory.MeasurePreserving.id μ)
    (measurePreserving_add_right (μ := (volume : Measure ℝ)) r)
  change MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
    (μ.prod volume) (μ.prod volume) at h
  exact h

/-- A shifted source coefficient and a shifted test coefficient have an integrable
product for every fixed translation, by the literal Holder classes. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (pf pq : PParabolic.Exponent)
    (hpq : pq.q.HolderConjugate pf.q) (r : ℝ)
    (f q : α × ℝ → ℝ)
    (hf : MemLp f pf.q (μ.prod volume))
    (hq : MemLp q pq.q (μ.prod volume)) :
    Integrable (fun z => f z * q (z.1, z.2 - r)) (μ.prod volume) := by
  have hshift : MeasurePreserving (fun z : α × ℝ => (z.1, z.2 - r))
      (μ.prod volume) (μ.prod volume) := by
    simpa [sub_eq_add_neg] using PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ (-r)
  have hqshift : MemLp (fun z => q (z.1, z.2 - r)) pq.q (μ.prod volume) :=
    hq.comp_measurePreserving hshift
  have hp : MemLp (fun z => f z * q (z.1, z.2 - r)) 1 (μ.prod volume) := by
    have h := hqshift.fun_mul (r := 1) hf (hpqr := hpq)
    simpa [mul_comm] using h
  exact memLp_one_iff_integrable.mp hp

/-- Change variables in a fixed translated pairing using the actual product
measure-preserving translation. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integral_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (pf pq : PParabolic.Exponent)
    (hpq : pq.q.HolderConjugate pf.q) (r : ℝ)
    (f q : α × ℝ → ℝ)
    (hf : MemLp f pf.q (μ.prod volume))
    (hq : MemLp q pq.q (μ.prod volume)) :
    (∫ z, f (z.1, z.2 + r) * q z ∂(μ.prod volume)) =
      ∫ z, f z * q (z.1, z.2 - r) ∂(μ.prod volume) := by
  let T : α × ℝ → α × ℝ := fun z => (z.1, z.2 + r)
  let w : α × ℝ → ℝ := fun z => f z * q (z.1, z.2 - r)
  have hT := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ r
  have hTemb : MeasurableEmbedding T := by
    exact (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α)
      (MeasurableEquiv.addRight r)).measurableEmbedding
  have hw : Integrable w (μ.prod volume) := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShiftedPairing_integrable μ pf pq hpq r f q hf hq
  calc
    (∫ z, f (z.1, z.2 + r) * q z ∂(μ.prod volume)) =
        ∫ z, w (T z) ∂(μ.prod volume) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun z => by
            simp [w, T]
    _ = ∫ z, w z ∂(μ.prod volume) := hT.integral_comp hTemb w
    _ = ∫ z, f z * q (z.1, z.2 - r) ∂(μ.prod volume) := rfl

/-- Joint strong measurability of the literal time-shifted representative. The
null-hull step is essential: separate section measurability alone is not used. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShift_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    (f : α × ℝ → ℝ) (hf : AEStronglyMeasurable f (μ.prod volume)) :
    AEStronglyMeasurable
      (fun z : (α × ℝ) × ℝ => f (z.1.1, z.1.2 + z.2))
      ((μ.prod volume).prod ν) := by
  let f₀ : α × ℝ → ℝ := AEStronglyMeasurable.mk f hf
  have hEq : f =ᵐ[μ.prod volume] f₀ := hf.ae_eq_mk
  have hbad : (μ.prod volume) {z : α × ℝ | f z ≠ f₀ z} = 0 := by
    simpa [ne_eq] using (ae_iff.mp hEq)
  obtain ⟨N, hbadN, hNm, hN0⟩ := exists_measurable_superset_of_null hbad
  have hnotN : ∀ᵐ z ∂μ.prod volume, z ∉ N := by
    apply ae_iff.mpr
    simpa using hN0
  let shear : (α × ℝ) × ℝ → α × ℝ := fun z => (z.1.1, z.1.2 + z.2)
  have hshearMeas : Measurable shear := Wiener.LocalEnergy.Weak.AveragedResidual.timeShiftMeasurable
  have hpreSwap : MeasurableSet {w : ℝ × (α × ℝ) | shear (w.2, w.1) ∉ N} := by
    exact hNm.compl.preimage (hshearMeas.comp measurable_swap)
  have hnotPreSwap : ∀ᵐ w ∂ν.prod (μ.prod volume), shear (w.2, w.1) ∉ N := by
    apply (Measure.ae_prod_iff_ae_ae hpreSwap).2
    filter_upwards [] with r
    have htr : MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) := by
      have h := MeasureTheory.MeasurePreserving.prod
        (MeasureTheory.MeasurePreserving.id μ)
        (measurePreserving_add_right (μ := (volume : Measure ℝ)) r)
      change MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) at h
      exact h
    exact htr.quasiMeasurePreserving.ae hnotN
  have hnotPre : ∀ᵐ z ∂(μ.prod volume).prod ν, shear z ∉ N := by
    have hswapBack : MeasurePreserving Prod.swap
        ((μ.prod volume).prod ν) (ν.prod (μ.prod volume)) :=
      MeasureTheory.Measure.measurePreserving_swap
        (μ := μ.prod (volume : Measure ℝ)) (ν := ν)
    simpa [Function.comp_def, Prod.swap] using
      hswapBack.quasiMeasurePreserving.ae hnotPreSwap
  have hEqShift :
      (fun z : (α × ℝ) × ℝ => f (shear z)) =ᵐ[(μ.prod volume).prod ν]
        fun z => f₀ (shear z) := by
    filter_upwards [hnotPre] with z hz
    by_contra hneq
    exact hz (hbadN hneq)
  have hf₀strong : StronglyMeasurable f₀ := hf.stronglyMeasurable_mk
  have hcomp : StronglyMeasurable (fun z : (α × ℝ) × ℝ => f₀ (shear z)) :=
    hf₀strong.comp_measurable hshearMeas
  exact hcomp.aestronglyMeasurable.congr hEqShift.symm

/-- A source `Lᵖ` representative remains in `Lᵖ` jointly with its time shift.
The section energies are equal by the actual measure-preserving translations. -/
private theorem timeShift_memLp_product {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    [IsFiniteMeasure ν]
    (p : PParabolic.Exponent) (f : α × ℝ → ℝ)
    (hf : MemLp f p.q (μ.prod volume)) :
    MemLp (fun z : (α × ℝ) × ℝ => f (z.1.1, z.1.2 + z.2))
      p.q ((μ.prod volume).prod ν) := by
  let g : (α × ℝ) × ℝ → ℝ := fun z => f (z.1.1, z.1.2 + z.2)
  have hgaesm : AEStronglyMeasurable g ((μ.prod volume).prod ν) := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.timeShift_aestronglyMeasurable μ ν f hf.aestronglyMeasurable
  have hp0 : 0 ≤ p.val := le_of_lt (lt_trans zero_lt_one p.one_lt)
  have hfenergy : Integrable (fun z : α × ℝ => ‖f z‖ ^ p.val) (μ.prod volume) := by
    simpa only [p.q_toReal] using
      hf.integrable_norm_rpow (p.q_ne_zero) (p.q_lt_top.ne)
  have hpowerAesm : AEStronglyMeasurable (fun z => ‖g z‖ ^ p.val)
      ((μ.prod volume).prod ν) := by
    have hc : Continuous (fun x : ℝ => |x| ^ p.val) :=
      (Continuous.abs continuous_id).rpow_const fun _ => Or.inr hp0
    exact hc.comp_aestronglyMeasurable (by simpa [g, Real.norm_eq_abs] using hgaesm)
  have hsection : ∀ r : ℝ, Integrable (fun z : α × ℝ => ‖g (z, r)‖ ^ p.val)
      (μ.prod volume) := by
    intro r
    have htr : MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) := by
      have h := MeasureTheory.MeasurePreserving.prod
        (MeasureTheory.MeasurePreserving.id μ)
        (measurePreserving_add_right (μ := (volume : Measure ℝ)) r)
      change MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) at h
      exact h
    have hmem : MemLp (fun z : α × ℝ => f (z.1, z.2 + r)) p.q (μ.prod volume) :=
      hf.comp_measurePreserving htr
    change Integrable (fun z : α × ℝ => ‖f (z.1, z.2 + r)‖ ^ p.val) (μ.prod volume)
    simpa [p.q_toReal] using
      hmem.integrable_norm_rpow (p.q_ne_zero) (p.q_lt_top.ne)
  have hsectionEnergy : ∀ r : ℝ,
      (∫ z : α × ℝ, ‖g (z, r)‖ ^ p.val ∂(μ.prod volume)) =
        ∫ z : α × ℝ, ‖f z‖ ^ p.val ∂(μ.prod volume) := by
    intro r
    have htr : MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) := by
      have h := MeasureTheory.MeasurePreserving.prod
        (MeasureTheory.MeasurePreserving.id μ)
        (measurePreserving_add_right (μ := (volume : Measure ℝ)) r)
      change MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) at h
      exact h
    have hem : MeasurableEmbedding (fun z : α × ℝ => (z.1, z.2 + r)) := by
      exact (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α)
        (MeasurableEquiv.addRight r)).measurableEmbedding
    change (∫ z : α × ℝ, ‖f (z.1, z.2 + r)‖ ^ p.val ∂(μ.prod volume)) = _
    exact htr.integral_comp hem (fun z : α × ℝ => ‖f z‖ ^ p.val)
  have hparam : Integrable
      (fun r : ℝ => ∫ z : α × ℝ, ‖g (z, r)‖ ^ p.val ∂(μ.prod volume)) ν := by
    have hc : Integrable (fun _ : ℝ => ∫ z : α × ℝ, ‖f z‖ ^ p.val ∂(μ.prod volume)) ν :=
      integrable_const _
    exact hc.congr (Filter.Eventually.of_forall fun r => (hsectionEnergy r).symm)
  have hparam' : Integrable
      (fun r : ℝ => ∫ z : α × ℝ, ‖‖g (z, r)‖ ^ p.val‖ ∂(μ.prod volume)) ν := by
    convert hparam using 1
    ext r
    apply integral_congr_ae
    filter_upwards [] with z
    exact (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))
  have henergy : Integrable (fun z : (α × ℝ) × ℝ => ‖g z‖ ^ p.val)
      ((μ.prod volume).prod ν) := by
    exact (integrable_prod_iff' hpowerAesm).2
      ⟨Filter.Eventually.of_forall hsection, hparam'⟩
  have hqenergy : Integrable (fun z : (α × ℝ) × ℝ => ‖g z‖ ^ p.q.toReal)
      ((μ.prod volume).prod ν) := by
    simpa only [p.q_toReal] using henergy
  exact (integrable_norm_rpow_iff hgaesm (p.q_ne_zero)
    (p.q_lt_top.ne)).mp hqenergy


/-- Genuine Fubini for the forward average paired against a dual coefficient.
Joint integrability is proved from the original Holder classes. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (pf pq : PParabolic.Exponent)
    (hpq : pq.q.HolderConjugate pf.q) (h : ℝ)
    (f q : α × ℝ → ℝ)
    (hf : MemLp f pf.q (μ.prod volume))
    (hq : MemLp q pq.q (μ.prod volume)) :
    Integrable (fun r => ∫ z, f (z.1,z.2+r)*q z ∂μ.prod volume)
      (volume.restrict (Ioc 0 h)) ∧
    Integrable (fun z => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (z.1,t)) z.2 * q z)
      (μ.prod volume) ∧
    (∫ z, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (z.1,t)) z.2 * q z ∂μ.prod volume) =
      h⁻¹ * ∫ r in Ioc 0 h, ∫ z, f (z.1,z.2+r)*q z ∂μ.prod volume := by
  let ν := volume.restrict (Ioc 0 h)
  let raw : (α × ℝ) × ℝ → ℝ := fun w => f (w.1.1,w.1.2+w.2)*q w.1
  have hshift := Wiener.LocalEnergy.Weak.AveragedResidual.timeShift_memLp_product μ ν pf f hf
  have hqLift := hq.comp_fst ν
  have hrawLp : MemLp raw 1 ((μ.prod volume).prod ν) := by
    simpa only [raw, mul_comm] using hqLift.fun_mul (r := 1) hshift (hpqr := hpq)
  have hraw : Integrable raw ((μ.prod volume).prod ν) :=
    memLp_one_iff_integrable.mp hrawLp
  have heq (z : α × ℝ) :
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (z.1,t)) z.2 * q z =
        h⁻¹ * ∫ r, raw (z,r) ∂ν := by
    simp only [PParabolic.Analysis.Internal.movingTimeAverage, smul_eq_mul, raw, integral_mul_const]
    ring
  have hi := hraw.integral_prod_left.const_mul h⁻¹
  refine ⟨hraw.integral_prod_right, hi.congr (Eventually.of_forall fun z => (heq z).symm), ?_⟩
  simp_rw [heq]
  rw [integral_const_mul]
  congr 1
  exact (integral_prod raw hraw).symm.trans (integral_prod_symm raw hraw)

end Wiener.LocalEnergy.Weak.AveragedResidual
