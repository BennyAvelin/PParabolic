/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Equation.SlabEnergy
public import PParabolic.Coefficient.WholeSpace.Geometry
public import PParabolic.Coefficient.WholeSpace.Growth
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
public import PParabolic.Coefficient.Foundations.Representatives
public import PParabolic.Coefficient.WholeSpace.Identification
public import PParabolic.Coefficient.WholeSpace.ExhaustionProofs
public import PParabolic.Coefficient.WholeSpace.Neighborhoods
public import PParabolic.Coefficient.Obstacle.Removal
import PParabolic.Coefficient.Penalty.Limit

/-!
Constructs whole-space outer penalties and bounds restricted source mass by capacity.
The telescoping restoration bound is assembled in `exists_upperMainDegenerateRestoration`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.FunctionSpaces.Internal (sourceMixedInclusion sourceMixedPositivePart
  sourceMixedPositivePart_spec)
open PParabolic.FunctionSpaces.Internal.Evolution (closedTime_path_eq_of_ae_eq integrable_timeMeasure_of_continuous_closed)
open PParabolic.Analysis.Internal.Analysis (positivePartEnergy positivePartEnergy_nonneg
  positivePartEnergy_eq_zero_iff)

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

private theorem slab_cylinder_measure (D : Set (Space n)) (b c : ℝ) :
    (spatialMeasure D).prod (volume.restrict (Ioo b c)) =
      volume.restrict (spaceTimeCylinder D b c) := by
  rw [spatialMeasure, Measure.prod_restrict]
  rfl

private theorem slab_sections {D : Set (Space n)} {b c : ℝ}
    {P : Space n × ℝ → Prop}
    (h : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), P z) :
    ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, P (x, t.val) := by
  rw [← slab_cylinder_measure] at h
  exact Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections h)

private theorem slab_measurable_sections {E : Type*} [TopologicalSpace E]
    {D : Set (Space n)} {b c : ℝ} {F : Space n × ℝ → E}
    (hF : AEStronglyMeasurable F (volume.restrict (spaceTimeCylinder D b c))) :
    ∀ᵐ t ∂timeMeasure b c, AEStronglyMeasurable (fun x => F (x, t.val)) (spatialMeasure D) := by
  rw [← slab_cylinder_measure] at hF
  exact Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hF.prodMk_right

private theorem slab_bounded_source_sections {D : Set (Space n)} {b c : ℝ}
    {f : Space n × ℝ → ℝ} (hf : MemLp f ∞ (volume.restrict (spaceTimeCylinder D b c))) :
    ∀ᵐ t ∂timeMeasure b c, MemLp (fun x => f (x, t.val)) ∞ (spatialMeasure D) := by
  have hb := hf.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup_lt_top_iff_isBoundedUnder] at hb
  obtain ⟨K, hK⟩ := hb
  have hbound : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), ‖f z‖ ≤ (K : ℝ) :=
    hK.mono fun _ hz => hz
  filter_upwards [slab_measurable_sections hf.aestronglyMeasurable, slab_sections hbound] with t ht ht'
  exact memLp_top_of_bound ht K ht'

private theorem slab_flux_sections {p : Exponent} {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    {G : Space n × ℝ → HilbertVec n} {Z : Time b c → MixedGraph p hD}
    (hG : AEStronglyMeasurable G (volume.restrict (spaceTimeCylinder D b c)))
    (hZ : ∀ᵐ t ∂timeMeasure b c, (Z t).val.fst.val.snd =ᵐ[spatialMeasure D]
      (fun x => G (x, t.val))) :
    ∀ᵐ t ∂timeMeasure b c, MemLp (fun x => A (x, t.val) (G (x, t.val)))
      p.dual.q (spatialMeasure D) := by
  have hF := aestronglyMeasurable_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self hG
  have hgrowth := slab_sections (D := D) (b := b) (c := c)
    (ae_mono Measure.restrict_le_self (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)))
  filter_upwards [slab_measurable_sections hF, hgrowth, hZ] with t ht hbound hrep
  rw [Exponent.dual_q]
  apply ((Equation.Internal.memLp_pFlux p (Lp.memLp (Z t).val.fst.val.snd)).const_smul Λ).mono ht
  filter_upwards [hbound, hrep] with x hx hx'
  simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (IsPStructure.Λ_pos (p := p) (ν := ν) (𝒜 := A)),
    Equation.Internal.norm_pFlux, hx'] using hx (G (x, t.val))

private def slabTimeTranslation (b c : ℝ) : Time 0 (c - b) ≃ᵐ Time b c where
  toFun t := ⟨t.val + b, by constructor <;> linarith [t.property.1, t.property.2]⟩
  invFun t := ⟨t.val - b, by constructor <;> linarith [t.property.1, t.property.2]⟩
  left_inv t := by apply Subtype.ext; simp
  right_inv t := by apply Subtype.ext; simp
  measurable_toFun := (measurable_subtype_coe.add_const b).subtype_mk
  measurable_invFun := (measurable_subtype_coe.sub_const b).subtype_mk

private theorem measurePreserving_slab_time_translation (b c : ℝ) :
    MeasurePreserving (slabTimeTranslation b c) (timeMeasure 0 (c - b)) (timeMeasure b c) := by
  let e := slabTimeTranslation b c
  refine ⟨e.measurable, ?_⟩
  change Measure.map e (timeMeasure 0 (c - b)) = timeMeasure b c
  apply (MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := b) (b := c))).map_injective
  rw [Measure.map_map measurable_subtype_coe e.measurable]
  change Measure.map ((fun t : ℝ => t + b) ∘ (Subtype.val : Time 0 (c - b) → ℝ)) _ = _
  have hmeas : Measurable (fun t : ℝ => t + b) := measurable_id.add_const b
  rw [← Measure.map_map hmeas measurable_subtype_coe]
  simp only [Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
  have h := Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict b
    (show (0 : ℝ) < 1 by norm_num) (Ioo b c)
  have hpre : Equation.LocalEnergy.Scaling.affineTime b 1 ⁻¹' Ioo b c = Ioo 0 (c - b) := by
    ext t
    change (b < b + 1 * t ∧ b + 1 * t < c) ↔ (0 < t ∧ t < c - b)
    constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmap : Equation.LocalEnergy.Scaling.affineTime b 1 = fun t => t + b := by
    funext t
    change b + 1 * t = t + b
    rw [one_mul, add_comm]
  rw [hpre, hmap] at h
  simpa only [inv_one, ENNReal.ofReal_one, one_smul] using h

set_option maxHeartbeats 850000 in
private theorem slab_order_from_dual {p : Exponent} (hn : 1 ≤ n) {D : Set (Space n)}
    (hD : IsOpen D) {b c : ℝ} (hbc : b < c) (W : HPath D b c)
    (Z : Time b c → MixedGraph p hD) (d : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hZ : MemLp Z p.q (timeMeasure b c)) (hd : MemLp d p.dual.q (timeMeasure b c))
    (hshared : ∀ᵐ t ∂timeMeasure b c, sourceMixedInclusion p hD (Z t) = W.interior t)
    (hweak : ∀ (ψ : MixedGraph p hD) (η : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) η →
      HasCompactSupport η → tsupport η ⊆ Ioo b c →
      (∫ t, inner ℝ (W.interior t) (sourceMixedInclusion p hD ψ) * deriv η t.val
        ∂timeMeasure b c) = -(∫ t, d t ψ * η t.val ∂timeMeasure b c))
    (hstart : W (initialTime hbc) = 0)
    (hsign : ∀ᵐ t ∂timeMeasure b c, d t (sourceMixedPositivePart hn p hD (Z t)) ≤ 0) :
    ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, W.interior t x ≤ 0 := by
  let e := slabTimeTranslation b c
  have he := measurePreserving_slab_time_translation b c
  have hT : 0 < c - b := sub_pos.mpr hbc
  let j₀ : C(ClosedTime 0 (c - b), ClosedTime b c) :=
    ⟨fun t => ⟨t.val + b, by constructor <;> linarith [t.property.1, t.property.2]⟩,
      (continuous_subtype_val.add_const b).subtype_mk (by
        intro t
        exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩)⟩
  let W₀ : HPath D 0 (c - b) := W.comp j₀
  have hW₀ (t : Time 0 (c - b)) : W₀.interior t = W.interior (e t) := rfl
  have hweak₀ (ψ : MixedGraph p hD) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Ioo 0 (c - b)) :
      (∫ t : Time 0 (c - b), d (e t) ψ * φ t.val ∂timeMeasure 0 (c - b)) =
        -(∫ t : Time 0 (c - b), inner ℝ (sourceMixedInclusion p hD (Z (e t)))
          (sourceMixedInclusion p hD ψ) * deriv φ t.val ∂timeMeasure 0 (c - b)) := by
    let j : ℝ ≃ₜ ℝ := Homeomorph.addRight (-b)
    let η : ℝ → ℝ := fun s => φ (s + -b)
    have hη : ContDiff ℝ (⊤ : ℕ∞) η := hφ.comp (contDiff_id.add contDiff_const)
    have hcη : HasCompactSupport η := hcφ.comp_homeomorph j
    have hsη : tsupport η ⊆ Ioo b c := by
      change tsupport (φ ∘ j) ⊆ Ioo b c
      rw [tsupport_comp_eq_preimage φ j]
      intro t ht
      have ht' := hsφ ht
      change 0 < t + -b ∧ t + -b < c - b at ht'
      exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have hηval (t : Time 0 (c - b)) : η (e t).val = φ t.val := by
      change φ (t.val + b + -b) = φ t.val
      rw [add_neg_cancel_right]
    have hηderiv (t : Time 0 (c - b)) : deriv η (e t).val = deriv φ t.val := by
      change deriv (fun s => φ (s + -b)) (t.val + b) = deriv φ t.val
      rw [deriv_comp_add_const, add_neg_cancel_right]
    have hV := hweak ψ η hη hcη hsη
    have hdint := he.integral_comp e.measurableEmbedding (fun t => d t ψ * η t.val)
    have hWint := he.integral_comp e.measurableEmbedding
      (fun t => inner ℝ (W.interior t) (sourceMixedInclusion p hD ψ) * deriv η t.val)
    change (∫ t, d (e t) ψ * η (e t).val ∂timeMeasure 0 (c - b)) = _ at hdint
    change (∫ t, inner ℝ (W.interior (e t)) (sourceMixedInclusion p hD ψ) *
      deriv η (e t).val ∂timeMeasure 0 (c - b)) = _ at hWint
    simp only [hηval] at hdint
    simp only [hηderiv] at hWint
    have hZint : (∫ t : Time 0 (c - b), inner ℝ (sourceMixedInclusion p hD (Z (e t)))
          (sourceMixedInclusion p hD ψ) * deriv φ t.val ∂timeMeasure 0 (c - b)) =
        ∫ t : Time 0 (c - b), inner ℝ (W.interior (e t))
          (sourceMixedInclusion p hD ψ) * deriv φ t.val ∂timeMeasure 0 (c - b) := by
      apply integral_congr_ae
      filter_upwards [he.quasiMeasurePreserving.ae hshared] with t ht
      rw [ht]
    rw [hdint, hZint, hWint, hV, neg_neg]
  obtain ⟨V, hV, _, henergy⟩ :=
    FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA4_parent hn p hD hT
      (hZ.comp_measurePreserving he) (hd.comp_measurePreserving he) hweak₀
  have hVW : V = W₀ := by
    apply closedTime_path_eq_of_ae_eq hT
    filter_upwards [hV, he.quasiMeasurePreserving.ae hshared] with t ht ht'
    exact ht.symm.trans (ht'.trans (hW₀ t).symm)
  subst V
  have hstart₀ : W₀ (initialTime hT) = 0 := by
    exact (congrArg (fun t : ClosedTime b c => W t) (Subtype.ext (zero_add b))).trans hstart
  have hsign₀ := he.quasiMeasurePreserving.ae hsign
  have horder (s : Time 0 (c - b)) :
      ∀ᵐ x ∂spatialMeasure D, W.interior (e s) x ≤ 0 := by
    have h := henergy (initialTime hT) (Time.toClosed s) s.property.1.le
    have hi : (∫ τ, d (e τ) (sourceMixedPositivePart hn p hD (Z (e τ)))
        ∂timeSliceMeasure (initialTime hT) (Time.toClosed s)) ≤ 0 :=
      integral_nonpos_of_ae (ae_mono Measure.restrict_le_self hsign₀)
    rw [hstart₀] at h
    have hzero : positivePartEnergy (0 : ValueLp D) 0 = 0 :=
      (positivePartEnergy_eq_zero_iff _ _).mpr (Eventually.of_forall fun _ => le_rfl)
    rw [hzero, sub_zero] at h
    have hz := le_antisymm (h.trans_le hi) (positivePartEnergy_nonneg _ _)
    have hh := (positivePartEnergy_eq_zero_iff _ _).mp hz
    rw [← hW₀ s]
    filter_upwards [hh, Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hzero
    exact hx.trans hzero.le
  rw [← he.map_eq]
  exact e.measurableEmbedding.ae_map_iff.mpr (Eventually.of_forall horder)

set_option maxHeartbeats 850000 in
private theorem slab_derivative_sub {p : Exponent} {D : Set (Space n)} (hD : IsOpen D)
    {b c : ℝ} {U V : HPath D b c}
    {dU dV : Time b c → StrongDual ℝ (MixedGraph p hD)}
    (hU : HasEnergyDerivative (sourceMixedInclusion p hD) U.interior dU)
    (hV : HasEnergyDerivative (sourceMixedInclusion p hD) V.interior dV)
    (hdU : MemLp dU p.dual.q (timeMeasure b c))
    (hdV : MemLp dV p.dual.q (timeMeasure b c)) :
    HasEnergyDerivative (sourceMixedInclusion p hD) (U - V).interior (dU - dV) := by
  intro ψ η hη hc hs
  have hleft (W : HPath D b c) : Integrable
      (fun t => inner ℝ (W.interior t) (sourceMixedInclusion p hD ψ) * deriv η t.val)
      (timeMeasure b c) :=
    integrable_timeMeasure_of_continuous_closed
      (fun t => inner ℝ (W t) (sourceMixedInclusion p hD ψ) * deriv η t.val)
      ((W.continuous.inner continuous_const).mul
        ((hη.continuous_deriv (by simp)).comp continuous_subtype_val))
  have hright {d : Time b c → StrongDual ℝ (MixedGraph p hD)}
      (hd : MemLp d p.dual.q (timeMeasure b c)) :
      Integrable (fun t => d t ψ * η t.val) (timeMeasure b c) := by
    have hi : Integrable (fun t => d t ψ) (timeMeasure b c) :=
      ((ContinuousLinearMap.apply ℝ ℝ ψ).comp_memLp' hd).integrable p.dual.q_one_lt.le
    have hcont : Continuous (fun t : ClosedTime b c => η t.val) :=
      hη.continuous.comp continuous_subtype_val
    obtain ⟨C, hC⟩ := (isCompact_range hcont).isBounded.exists_norm_le
    exact hi.mul_bdd (hη.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun t => hC _ (mem_range_self (Time.toClosed t)))
  change (∫ t, inner ℝ (U.interior t - V.interior t) (sourceMixedInclusion p hD ψ) *
    deriv η t.val ∂timeMeasure b c) =
    -(∫ t, (dU t ψ - dV t ψ) * η t.val ∂timeMeasure b c)
  simp only [inner_sub_left, sub_mul]
  rw [integral_sub (hleft U) (hleft V), integral_sub (hright hdU) (hright hdV),
    hU ψ η hη hc hs, hV ψ η hη hc hs]
  ring

private theorem zero_weak_on_slab {p : Exponent} {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : Set (Space n)} (hD : IsOpen D) (b c : ℝ) :
    @PParabolic.Coefficient.IsWeakSolutionWith n p A (spaceTimeCylinder D b c) 0 0 0 := by
  have hA := ae_flux_zero p (ν := ν) (Λ := Λ) A
  have hraw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (spaceTimeCylinder D b c) 0 0 := by
    refine ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ?_⟩
    intro E _ hE a t _ _
    exact Equation.Internal.Comparison.constant_energy p
      (hE.isBounded.subset subset_closure) a t 0
  apply (isWeakSolutionWith_iff_raw (ν := ν) (Λ := Λ) (hD.prod isOpen_Ioo)).mpr
  refine ⟨hraw, MemLp.zero, ?_⟩
  intro φ
  have hz : weakIntegrand A 0 0 φ =ᵐ[volume.restrict (spaceTimeCylinder D b c)] 0 := by
    filter_upwards [ae_mono (Measure.restrict_le_self (s := spaceTimeCylinder D b c)) hA]
      with z hz
    simp [weakIntegrand, hz]
  change (∫ z in spaceTimeCylinder D b c, weakIntegrand A 0 0 φ z) =
    ∫ z in spaceTimeCylinder D b c, 0 * φ.val z
  rw [integral_congr_ae hz]
  simp only [Pi.zero_apply, integral_zero, zero_mul]

set_option maxHeartbeats 500000 in
private theorem zero_slab_correction {p : Exponent} {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} (hbc : b < c) :
    IsZeroSlabCorrection p hD hbc A 0 0 0 0 0 0 := by
  have hA := ae_flux_zero p (ν := ν) (Λ := Λ) A
  unfold IsZeroSlabCorrection
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact zero_weak_on_slab (p := p) (ν := ν) (Λ := Λ) A hD b c
  · rfl
  · exact MemLp.zero (p := p.q) (μ := timeMeasure b c) (ε := MixedGraph p hD)
  · exact MemLp.zero (p := p.dual.q) (μ := timeMeasure b c)
      (ε := StrongDual ℝ (MixedGraph p hD))
  · intro ψ η _ _ _
    change (∫ t : Time b c, inner ℝ (0 : ValueLp D) (sourceMixedInclusion p hD ψ) *
      deriv η t.val ∂timeMeasure b c) = -(∫ t : Time b c, 0 * η t.val ∂timeMeasure b c)
    simp
  · apply Eventually.of_forall
    intro t
    refine ⟨map_zero _, ?_, ?_⟩
    · exact (Lp.coeFn_zero ℝ 2 (spatialMeasure D)).symm
    · exact Lp.coeFn_zero (HilbertVec n) p.q (spatialMeasure D)
  · filter_upwards [slab_sections (D := D) (b := b) (c := c)
        (ae_mono Measure.restrict_le_self hA)] with t ht ψ
    change 0 + (∫ x in D, inner ℝ (A (x, t.val) 0) (ψ.val.fst.val.snd x)) =
      ∫ x in D, 0 * ψ.val.snd x
    simp only [zero_add, zero_mul, integral_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [ht] with x hx
    simp [hx]

set_option maxHeartbeats 850000 in
private theorem slab_comparison {p : Exponent} {ν Λ κ : ℝ} (A : StructureOperator n)
    [IsWienerStructure p ν Λ κ A] (hn : 1 ≤ n) (hp : 2 < p.val)
    {D : Set (Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    {u v g f : Space n × ℝ → ℝ} {G H : Space n × ℝ → HilbertVec n}
    {U V : HPath D b c} {Zu Zv : Time b c → MixedGraph p hD}
    {du dv : Time b c → StrongDual ℝ (MixedGraph p hD)}
    (hu : IsZeroSlabCorrection p hD hbc A u g G U Zu du)
    (hv : IsZeroSlabCorrection p hD hbc A v f H V Zv dv)
    (hgf : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), g z ≤ f z) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), u z ≤ v z := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  rcases hu with ⟨hu, hu₀, hZu, hdu, hU, hrepU, hvarU⟩
  rcases hv with ⟨hv, hv₀, hZv, hdv, hV, hrepV, hvarV⟩
  have hshared : ∀ᵐ t ∂timeMeasure b c,
      sourceMixedInclusion p hD ((Zu - Zv) t) = (U - V).interior t := by
    filter_upwards [hrepU, hrepV] with t hut hvt
    change sourceMixedInclusion p hD (Zu t - Zv t) = U.interior t - V.interior t
    rw [map_sub, hut.1, hvt.1]
  have hstart : (U - V) (initialTime hbc) = 0 := by
    change U (initialTime hbc) - V (initialTime hbc) = 0
    exact sub_eq_zero.mpr (hu₀.trans hv₀.symm)
  have hfluxU := slab_flux_sections (p := p) (ν := ν) (Λ := Λ) A hD hu.1.coherent.1
    (hrepU.mono fun _ h => h.2.2)
  have hfluxV := slab_flux_sections (p := p) (ν := ν) (Λ := Λ) A hD hv.1.coherent.1
    (hrepV.mono fun _ h => h.2.2)
  have hmono := slab_sections (D := D) (b := b) (c := c)
    (ae_mono Measure.restrict_le_self (IsWienerStructure.uniformMono (p := p) (ν := ν)
      (Λ := Λ) (ν₁ := κ) (𝒜 := A) hp))
  have hsign : ∀ᵐ t ∂timeMeasure b c,
      (du - dv) t (sourceMixedPositivePart hn p hD ((Zu - Zv) t)) ≤ 0 := by
    filter_upwards [hfluxU, hfluxV, hmono, hrepU, hrepV, hvarU, hvarV, slab_sections hgf,
      slab_bounded_source_sections hu.1.source_memLp, slab_bounded_source_sections hv.1.source_memLp]
      with t hAU hAV hAt hUt hVt heU heV ht hg hf
    let w := sourceMixedPositivePart hn p hD (Zu t - Zv t)
    have hw := sourceMixedPositivePart_spec hn p hD (Zu t - Zv t)
    have hwi : Integrable (w.val.snd : Space n → ℝ) (spatialMeasure D) :=
      (Lp.memLp w.val.snd).integrable (by norm_num)
    have hload : (∫ x in D, g (x, t.val) * w.val.snd x) ≤
        ∫ x in D, f (x, t.val) * w.val.snd x := by
      change (∫ x, g (x, t.val) * w.val.snd x ∂spatialMeasure D) ≤
        ∫ x, f (x, t.val) * w.val.snd x ∂spatialMeasure D
      apply integral_mono_ae (hwi.mul_of_top_right hg) (hwi.mul_of_top_right hf)
      filter_upwards [ht, hw.1] with x hx hx'
      exact mul_le_mul_of_nonneg_right hx (hx'.symm ▸ le_max_right _ _)
    have hgradw := Lp.memLp w.val.fst.val.snd
    have hflux : (∫ x in D, inner ℝ (A (x, t.val) (H (x, t.val))) (w.val.fst.val.snd x)) ≤
        ∫ x in D, inner ℝ (A (x, t.val) (G (x, t.val))) (w.val.fst.val.snd x) := by
      change (∫ x, inner ℝ (A (x, t.val) (H (x, t.val))) (w.val.fst.val.snd x)
          ∂spatialMeasure D) ≤ ∫ x, inner ℝ (A (x, t.val) (G (x, t.val)))
            (w.val.fst.val.snd x) ∂spatialMeasure D
      apply integral_mono_ae (Analysis.Internal.integrable_dual_inner p hAV hgradw)
        (Analysis.Internal.integrable_dual_inner p hAU hgradw)
      have hdif : ∀ᵐ x ∂spatialMeasure D, (Zu t - Zv t).val.fst.val.snd x =
          G (x, t.val) - H (x, t.val) := by
        change ∀ᵐ x ∂spatialMeasure D, ((Zu t).val.fst.val.snd - (Zv t).val.fst.val.snd) x = _
        filter_upwards [Lp.coeFn_sub (Zu t).val.fst.val.snd (Zv t).val.fst.val.snd,
          hUt.2.2, hVt.2.2] with x hx h1 h2
        rw [hx, Pi.sub_apply, h1, h2]
      filter_upwards [hAt, hw.2.2.1, hdif] with x hx hmask hdiff
      change w.val.fst.val.snd x = _ at hmask
      rw [hmask, SobolevTruncation.levelGradient]
      by_cases hpos : x ∈ {y : Space n | 0 < (Zu t - Zv t).val.fst.val.fst y}
      · rw [indicator_of_mem hpos, hdiff, ← sub_nonneg, ← inner_sub_left]
        have hκ : 0 ≤ κ :=
          (IsWienerStructure.ν₁_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le
        exact (mul_nonneg hκ (Real.rpow_nonneg (norm_nonneg _) _)).trans (hx _ _)
      · rw [indicator_of_notMem hpos, inner_zero_right, inner_zero_right]
    change du t w - dv t w ≤ 0
    linarith only [heU w, heV w, hload, hflux]
  have horder := slab_order_from_dual hn hD hbc (U - V) (Zu - Zv) (du - dv)
    (hZu.sub hZv) (hdu.sub hdv) hshared (slab_derivative_sub hD hU hV hdu hdv) hstart hsign
  have hslice : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, u (x, t.val) ≤ v (x, t.val) := by
    filter_upwards [horder, hrepU, hrepV] with t ht hu' hv'
    filter_upwards [ht, hu'.2.1, hv'.2.1, Lp.coeFn_sub (U.interior t) (V.interior t)]
      with x hx hux hvx hsub
    change (U.interior t - V.interior t) x ≤ 0 at hx
    rw [hsub, Pi.sub_apply] at hx
    change u (x, t.val) = U.interior t x at hux
    change v (x, t.val) = V.interior t x at hvx
    rw [← hux, ← hvx] at hx
    exact sub_nonpos.mp hx
  rw [← slab_cylinder_measure]
  refine Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections ?_ ?_
    (Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hslice)
  · rw [slab_cylinder_measure]
    exact hu.1.localBochnerSobolev.1
  · rw [slab_cylinder_measure]
    exact hv.1.localBochnerSobolev.1

/-- Bounded ordered sources give ordered zero-data corrections on the same reference cylinder. -/
theorem boundedSourceComparison {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Q : ReferenceCylinder n)
    (u v f g : Space n × ℝ → ℝ) (G H : Space n × ℝ → HilbertVec n) :
    (∃ (U : HPath Q.domain.carrier Q.bottom Q.top)
      (Z : Time Q.bottom Q.top → MixedGraph p Q.domain.isOpen)
      (d : Time Q.bottom Q.top → StrongDual ℝ (MixedGraph p Q.domain.isOpen)),
      IsZeroSlabCorrection p Q.domain.isOpen Q.bottom_lt_top A u g G U Z d) →
    (∃ (U : HPath Q.domain.carrier Q.bottom Q.top)
      (Z : Time Q.bottom Q.top → MixedGraph p Q.domain.isOpen)
      (d : Time Q.bottom Q.top → StrongDual ℝ (MixedGraph p Q.domain.isOpen)),
      IsZeroSlabCorrection p Q.domain.isOpen Q.bottom_lt_top A v f H U Z d) →
    (∀ᵐ z ∂(volume.restrict (cylinder Q)), 0 ≤ g z ∧ g z ≤ f z) →
    ∀ᵐ z ∂(volume.restrict (cylinder Q)), 0 ≤ u z ∧ u z ≤ v z := by
  rintro ⟨U, Zu, du, hu⟩ ⟨V, Zv, dv, hv⟩ hgf
  have hn' : 1 ≤ n := by omega
  have hnonneg := slab_comparison (ν := ν) (Λ := Λ) (κ := wienerMonotonicityConstant p ν₁)
    A hn' h₂ Q.domain.isOpen Q.domain.isBounded
    Q.bottom_lt_top (zero_slab_correction (ν := ν) (Λ := Λ) A Q.domain.isOpen Q.bottom_lt_top)
    hu (hgf.mono fun _ hz => hz.1)
  have hle := slab_comparison (ν := ν) (Λ := Λ) (κ := wienerMonotonicityConstant p ν₁)
    A hn' h₂ Q.domain.isOpen Q.domain.isBounded
    Q.bottom_lt_top hu hv (hgf.mono fun _ hz => hz.2)
  exact hnonneg.and hle

private theorem compact_exhaustion_le_height {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b : ℝ)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2})
    (h : ℝ) (hh : 0 < h) (z : {z : Space n × ℝ // b < z.2}) :
    wholeSpaceCompactBalayage p A b K hK hKb h hh z ≤ (h : EReal) := by
  unfold wholeSpaceCompactBalayage wholeSpaceBalayage
  refine iSup_le fun R => ?_
  let D := ReferenceDomain.ofBall (n := n) R.val.val R.val.property
  let U := continuation D b
  have hU : IsOpen U := isOpen_continuation D b
  have hmajorant : (fun _ => (h : EReal)) ∈
      pointwiseMajorants p A U (K.indicator fun _ => h) :=
    ⟨(Internal.realConstants hn p hp ν Λ ν₁ A U hU h).2.1.2, fun y _ =>
      ⟨EReal.coe_nonneg.mpr hh.le,
        EReal.coe_le_coe_iff.mpr (Set.indicator_le_self' (fun _ _ => hh.le) y)⟩⟩
  exact ((Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU _).2.1
    z.val R.property.2).trans
      (iInf_le (fun w : pointwiseMajorants p A U (K.indicator fun _ => h) => w.val z.val)
        ⟨_, hmajorant⟩)

set_option linter.unusedVariables false in
/-- A saturated intrinsic term makes the height bound sufficient for the finite tail. -/
theorem upperMainSaturated {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (N : {j : ℕ // 0 < j}) (m : ℕ)
    (hNm : N.val ≤ m) (b : ℝ) (hb : b < 0) (A₀ C : ℝ) (hA₀ : 1 < A₀) (hCmin : 1 ≤ C) :
    let h := a / A₀;
    (∃ j ∈ (positiveInterval N m),
      intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j = a) →
    ∀ (hK : IsCompact (finiteComplementTail Θ R₀ N.val m))
      (hKb : (finiteComplementTail Θ R₀ N.val m) ⊆ {z | b < z.2}),
      wholeSpaceCompactBalayage p A b (finiteComplementTail Θ R₀ N.val m) hK hKb h
        (div_pos ha (zero_lt_one.trans hA₀)) ⟨0,hb⟩ ≤
      ((min h (C * ∑ j ∈ (positiveInterval N m),
        intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j)) : EReal) := by
  dsimp only
  rintro ⟨j, hj, hja⟩ hK hKb
  let ω := intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha
  have hω (i : {j : ℕ // 0 < j}) : 0 ≤ ω i := by
    unfold ω intrinsicWienerTerm
    apply le_csSup
    · refine ⟨a, ?_⟩
      rintro q (⟨_, hqa, _⟩ | hq)
      · exact hqa
      · exact (Set.mem_singleton_iff.mp hq).le.trans ha.le
    · exact Or.inr (Set.mem_singleton 0)
  have hsum : a ≤ ∑ i ∈ positiveInterval N m, ω i := calc
    a = ω j := hja.symm
    _ ≤ ∑ i ∈ positiveInterval N m, ω i := Finset.single_le_sum (fun i _ => hω i) hj
  have hmin : a / A₀ ≤ C * ∑ i ∈ positiveInterval N m, ω i := calc
    a / A₀ ≤ a := div_le_self ha.le hA₀.le
    _ ≤ 1 * ∑ i ∈ positiveInterval N m, ω i := by simpa only [one_mul] using hsum
    _ ≤ C * ∑ i ∈ positiveInterval N m, ω i :=
      mul_le_mul_of_nonneg_right hCmin (ha.le.trans hsum)
  have hmin' : ((a / A₀ : ℝ) : EReal) ≤
      (C : EReal) * ((∑ i ∈ positiveInterval N m, ω i : ℝ) : EReal) := by
    rw [← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hmin
  have hheight := compact_exhaustion_le_height hn p (Or.inr h₂) ν Λ ν₁ A b _ hK hKb
    (a / A₀) (div_pos ha (zero_lt_one.trans hA₀)) ⟨0, hb⟩
  exact le_min hheight (hheight.trans hmin')

set_option linter.unusedVariables false in
/-- Choose strict increments on the finite interval with total excess at most `η`. -/
theorem exists_finiteExcessIncrements {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (N : {j : ℕ // 0 < j}) (m : ℕ) (hNm : N.val ≤ m)
    (hnonsat : (∀ j ∈ (positiveInterval N m),
      intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < a))
    (η : ℝ) (hη : 0 < η) :
    ∃ b : {j : ℕ // 0 < j} → ℝ, (∀ j ∈ (positiveInterval N m),
      intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < b j ∧
        b j < a) ∧ (∑ j ∈ (positiveInterval N m), b j) ≤
      (∑ j ∈ (positiveInterval N m),
        intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j) + η := by
  let J := positiveInterval N m
  let ω := intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha
  let δ : ℝ := η / ((J.card : ℝ) + 1)
  have hden : 0 < (J.card : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hη hden
  let b := fun j => ω j + min ((a - ω j) / 2) δ
  refine ⟨b, ?_, ?_⟩
  · intro j hj
    have hgap : 0 < a - ω j := sub_pos.mpr (hnonsat j hj)
    change ω j < b j ∧ b j < a
    refine ⟨lt_add_of_pos_right _ (lt_min (half_pos hgap) hδ), ?_⟩
    calc
      b j ≤ ω j + (a - ω j) / 2 := add_le_add_right (min_le_left _ _) _
      _ < ω j + (a - ω j) := add_lt_add_right (half_lt_self hgap) _
      _ = a := by rw [add_comm, sub_add_cancel]
  · change (∑ j ∈ J, b j) ≤ (∑ j ∈ J, ω j) + η
    have hbudget : (J.card : ℝ) * δ ≤ η := calc
      (J.card : ℝ) * δ ≤ ((J.card : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = η := by
        rw [mul_comm]
        exact div_mul_cancel₀ η hden.ne'
    calc
      (∑ j ∈ J, b j) ≤ ∑ j ∈ J, (ω j + δ) :=
        Finset.sum_le_sum fun j _ => add_le_add_right (min_le_right _ _) _
      _ = (∑ j ∈ J, ω j) + (J.card : ℝ) * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ j ∈ J, ω j) + η := add_le_add_right hbudget _

private theorem obstacle_maximum_data {ι : Type*} (J : Finset ι)
    (Fplus : ι → Set (Space n × ℝ)) (ψ : ι → Space n × ℝ → ℝ)
    {h : ℝ} (hh : 0 ≤ h)
    (hψ : ∀ j ∈ J, Continuous (ψ j) ∧ (∀ z, ψ j z ∈ Icc 0 h) ∧ tsupport (ψ j) ⊆ Fplus j) :
    Continuous (obstacleMaximum J ψ) ∧ (∀ z, obstacleMaximum J ψ z ∈ Icc 0 h) ∧
      tsupport (obstacleMaximum J ψ) ⊆ ⋃ j ∈ J, Fplus j := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have he : obstacleMaximum (∅ : Finset ι) ψ = 0 := by
      funext z
      exact Finset.fold_empty
    rw [he]
    exact ⟨continuous_const, fun _ => ⟨le_rfl, hh⟩, by simp⟩
  | @insert j J hj ih =>
    obtain ⟨hc, hbound, hsup⟩ := ih (fun i hi => hψ i (Finset.mem_insert_of_mem hi))
    obtain ⟨hcj, hbj, hsj⟩ := hψ j (Finset.mem_insert_self j J)
    have heq : obstacleMaximum (insert j J) ψ = fun z =>
        max (ψ j z) (obstacleMaximum J ψ z) := by
      funext z
      exact Finset.fold_insert hj
    rw [heq]
    refine ⟨hcj.max hc, fun z => ⟨(hbj z).1.trans (le_max_left _ _),
      max_le (hbj z).2 (hbound z).2⟩, ?_⟩
    have hs : Function.support (fun z => max (ψ j z) (obstacleMaximum J ψ z)) ⊆
        tsupport (ψ j) ∪ tsupport (obstacleMaximum J ψ) := by
      intro z hz
      by_contra hn
      have hz₁ := image_eq_zero_of_notMem_tsupport (fun hjz => hn (Or.inl hjz))
      have hz₂ := image_eq_zero_of_notMem_tsupport (fun hJz => hn (Or.inr hJz))
      exact hz (show max (ψ j z) (obstacleMaximum J ψ z) = 0 by rw [hz₁, hz₂, max_self])
    exact ((closure_minimal hs (isClosed_closure.union isClosed_closure)).trans
      (union_subset_union hsj hsup)).trans (by simp)

private theorem outer_penalty_glue {p : Exponent} {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {u f : Space n × ℝ → ℝ} {a M : ℝ}
    (hu : ∀ z, |u z| ≤ M) (huz : ∀ z, z.2 < a → u z = 0)
    (hf : MemLp f ∞ volume) (hfz : ∀ z, z.2 < a → f z = 0)
    (Q : ℕ → ReferenceCylinder n) (G : ℕ → Space n × ℝ → HilbertVec n)
    (hw : ∀ i, Coefficient.IsWeakSolutionWith p A (cylinder (Q i)) u (G i) f)
    (hc : ∀ K : Set (Space n × ℝ), IsCompact K →
      K ⊆ {z | a ≤ z.2} → ∃ i, K ⊆ cylinder (Q i)) :
    ∃ H, Coefficient.IsWeakSolutionWith p A univ u H f ∧
      ∀ i, H =ᵐ[volume.restrict (cylinder (Q i))] G i := by
  let V : Option ℕ → Set (Space n × ℝ) :=
    fun i => i.elim {z | z.2 < a} (fun j => cylinder (Q j))
  let J : Option ℕ → Space n × ℝ → HilbertVec n := fun i => i.elim 0 G
  have hV : ∀ i, IsOpen (V i)
    | none => isOpen_lt continuous_snd continuous_const
    | some j => (hw j).1.isOpen
  have hcover : (univ : Set (Space n × ℝ)) ⊆ ⋃ i, V i := by
    intro z _
    by_cases hz : z.2 < a
    · exact mem_iUnion.mpr ⟨none, hz⟩
    · obtain ⟨i, hi⟩ := hc {z} isCompact_singleton (singleton_subset_iff.mpr (le_of_not_gt hz))
      exact mem_iUnion.mpr ⟨some i, hi (mem_singleton z)⟩
  have hlocal : ∀ i, Coefficient.IsWeakSolutionWith p A (V i) u (J i) f := by
    intro i
    cases i with
    | some j => exact hw j
    | none =>
      apply Internal.penalty_weak_congr (ν := ν) (Λ := Λ) (Internal.weak_zero_solution p (ν := ν) (Λ := Λ) A (hV none))
      · filter_upwards [ae_restrict_mem (hV none).measurableSet] with z hz using (huz z hz).symm
      · exact Filter.EventuallyEq.rfl
      · filter_upwards [ae_restrict_mem (hV none).measurableSet] with z hz using (hfz z hz).symm
  obtain ⟨H, hH, heq, _⟩ :=
    Obstacle.Internal.LocalEnergy.Weak.locally_bounded_energy_and_profiles_of_cover_source
      p isOpen_univ u (fun _ _ => ⟨univ, univ_mem, M, fun y _ => hu y⟩)
      V hV (fun _ => subset_univ _) hcover J (fun i => (hlocal i).1.rawEnergy)
  have hHpast : ∀ᵐ z ∂volume, z.2 < a → H z = 0 :=
    (ae_restrict_iff' (hV none).measurableSet).mp (heq none)
  refine ⟨H, ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) isOpen_univ hH
    (by simpa only [Measure.restrict_univ] using hf), ?_⟩, fun i => heq (some i)⟩
  intro φ
  let K := tsupport φ.val ∩ {z | a ≤ z.2}
  have hK : IsCompact K :=
    φ.property.2.1.inter_right (isClosed_le continuous_const continuous_snd)
  obtain ⟨i, hi⟩ := hc K hK inter_subset_right
  obtain ⟨χ, hχ, _, hsχ, _, hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hK (hw i).1.isOpen hi
  let θ : Analysis.smoothTestSubmodule (cylinder (Q i)) :=
    ⟨fun z => χ z * φ.val z, hχ.mul φ.property.1, φ.property.2.1.mul_left,
      tsupport_mul_subset_left.trans hsχ⟩
  have hnear (z : Space n × ℝ) (hz : z ∈ K) : θ.val =ᶠ[𝓝 z] φ.val := by
    filter_upwards [eventually_nhdsSet_iff_forall.mp hχone z hz] with y hy
    simp [θ, hy]
  have hpair : weakIntegrand A u H φ.val =ᵐ[volume.restrict univ]
      weakIntegrand A u H θ.val := by
    rw [Measure.restrict_univ]
    filter_upwards [hHpast, Coefficient.ae_flux_zero (p := p) (ν := ν) (Λ := Λ) (A := A)]
      with z hG hA
    by_cases hz : z ∈ tsupport φ.val
    · by_cases ht : a ≤ z.2
      · have hd := (hnear z ⟨hz, ht⟩).fderiv_eq (𝕜 := ℝ)
        simp only [weakIntegrand, Equation.LocalEnergy.Weak.testTimeDerivative,
          Equation.LocalEnergy.Weak.testSpatialGradient, hd]
      · have hlt := lt_of_not_ge ht
        simp [weakIntegrand, huz z hlt, hG hlt, hA]
    · have hθ : z ∉ tsupport θ.val := fun h => hz (tsupport_mul_subset_right h)
      rw [weakIntegrand_eq_zero_of_notMem_tsupport hz, weakIntegrand_eq_zero_of_notMem_tsupport hθ]
  have hsource : (fun z => f z * φ.val z) =ᵐ[volume.restrict univ] (fun z => f z * θ.val z) := by
    apply Eventually.of_forall
    intro z
    change f z * φ.val z = f z * θ.val z
    by_cases hz : z ∈ tsupport φ.val
    · by_cases ht : a ≤ z.2
      · rw [(hnear z ⟨hz, ht⟩).eq_of_nhds]
      · simp [hfz z (lt_of_not_ge ht)]
    · simp [θ, image_eq_zero_of_notMem_tsupport hz]
  have hpairDomain : (∫ z in cylinder (Q i), weakIntegrand A u H θ.val z) =
      ∫ z in univ, weakIntegrand A u H θ.val z :=
    integral_weakIntegrand_of_subset (subset_univ _) θ
  have hsourceDomain : (∫ z in cylinder (Q i), f z * θ.val z) =
      ∫ z in univ, f z * θ.val z :=
    integral_source_of_subset (subset_univ _) θ
  rw [integral_congr_ae hpair, integral_congr_ae hsource, ← hpairDomain, ← hsourceDomain]
  exact ((integral_congr_ae ((heq (some i)).mono fun z hz => by
    change H z = G i z at hz
    simp only [weakIntegrand, hz])).trans ((hw i).2 θ))

set_option linter.unusedVariables false in
/-- Exhaust the bounded penalties together with their continuous balayage. -/
theorem obstaclePenaltiesWithLimit {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (ξ : Space n × ℝ → ℝ) (K : Set (Space n × ℝ))
    (b : ℝ) (hb : b < 0) (h : ℝ) (hh : 0 < h)
    (hK : IsCompact K) (hKb : K ⊆ {z | b < z.2})
    (hξc : Continuous ξ) (hξB : ∀ z, ξ z ∈ Icc 0 h) (hξK : tsupport ξ ⊆ K) :
    ∃ (u f : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n),
      (∀ (k : ℕ), 0 < k → Continuous (u k) ∧ (∀ z, (u k) z ∈ Icc 0 h) ∧
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (Set.univ : Set (Space n × ℝ)) (u k) (G k) (f k)) ∧
        (f k) = obstacleReaction k ξ (u k) ∧
        tsupport (f k) ⊆ K ∧ (∀ z, z.2 ≤ b → (u k) z = 0)) ∧
      (∀ (T : ℝ) (hT : b < T), ∃ (R : ℝ) (hR : 0 < R),
        let Q := exhaustionCylinder n R b T hR hT;
        K ⊆ continuation Q.domain b ∧
        ∀ (k : ℕ), 0 < k →
          (∀ z : Space n × ℝ, z.2 ∈ Icc b T → z.1 ∉ Q.domain.carrier → u k z = 0) ∧
          (@PParabolic.Coefficient.IsWeakSolutionWith n p A (cylinder Q) (u k) (G k) (f k)) ∧
          HasZeroLateralProfileOn p Q.domain.isOpen (Ioo b T) (u k) (G k)) ∧
      ∃ V : Space n × ℝ → ℝ,
        IsWholeSpaceObstaclePotential p A b ξ V ∧
        ContinuousOn V {z | b < z.2} ∧ (∀ z, ξ z ≤ V z) ∧
        (∀ z, b < z.2 → Tendsto (fun k : Internal.PositiveIndex => u k.val z) atTop (𝓝 (V z))) ∧
        Coefficient.IsSuperparabolic p A {z | b < z.2} (fun z => (V z : EReal)) := by
  classical
  have hξcs : HasCompactSupport ξ := hK.of_isClosed_subset isClosed_closure hξK
  -- The compact support leaves room for an open zero-past strip overlapping the references.
  obtain ⟨d, hbd, hKd⟩ : ∃ d : ℝ, b < d ∧ K ⊆ {z | d < z.2} := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨b + 1, lt_add_one _, h ▸ empty_subset _⟩
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn h continuous_snd.continuousOn
      have hzb : b < z.2 := hKb hz
      refine ⟨(b + z.2) / 2, by linarith only [hzb], fun y hy => ?_⟩
      exact (show (b + z.2) / 2 < z.2 by linarith only [hzb]).trans_le (hmin hy)
  have hξpast : tsupport ξ ⊆ {z | b < z.2} := hξK.trans hKb
  have hξzero (z : Space n × ℝ) (hz : z.2 ≤ d) : ξ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hzξ => hz.not_gt (hKd (hξK hzξ)))
  obtain ⟨r₀, hr₀⟩ := hK.bddAbove_image
    (Analysis.continuous_spatialLength.comp continuous_fst).continuousOn
  let r := max r₀ 0 + 1
  have hr : 0 < r := (le_max_right r₀ 0).trans_lt (lt_add_one _)
  have hKr : ∀ z ∈ K, spatialLength z.1 < r := fun z hz =>
    (hr₀ ⟨z, hz, rfl⟩).trans_lt ((le_max_left r₀ 0).trans_lt (lt_add_one _))
  have hξr : tsupport ξ ⊆ euclideanBall r ×ˢ Ioi b :=
    fun z hz => ⟨hKr z (hξK hz), hξpast hz⟩
  let T (i : ℕ) := b + (i : ℝ) + 1
  have hbT (i : ℕ) : b < T i := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) i]
  choose c _ hstable using fun i : ℕ =>
    exists_penaltyFiniteHorizonStabilization hn p (Or.inr h₂) h₂ ν Λ ν₁ b (T i) (hbT i) h hh r hr
  let R : ℕ → ℝ := Nat.rec (max (c 0) r + 1) fun i Rprev =>
    max Rprev (max (c (i + 1)) (r + (↑(i + 1) : ℝ))) + 1
  have hcR (i : ℕ) : c i < R i := by
    cases i with
    | zero => exact (le_max_left _ _).trans_lt (lt_add_one _)
    | succ j => exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have hRg (i : ℕ) : r + (i : ℝ) < R i := by
    cases i with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact (le_max_right (c 0) r).trans_lt (lt_add_one _)
    | succ j => exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have hRmono : Monotone R := monotone_nat_of_le_succ fun i =>
    (le_max_left (R i) _).trans (le_add_of_nonneg_right zero_le_one)
  have hrR (i : ℕ) : r < R i := (le_add_of_nonneg_right (Nat.cast_nonneg i)).trans_lt (hRg i)
  have hR (i : ℕ) : 0 < R i := hr.trans (hrR i)
  have hfit (i : ℕ) : K ⊆ continuation (ReferenceDomain.ofBall (R i) (hR i)) b :=
    fun z hz => ⟨(hKr z hz).trans (hrR i), hKb hz⟩
  obtain ⟨s, hs⟩ := hK.bddAbove_image continuous_snd.continuousOn
  let S := max b s + 1
  have hbS : b < S := (le_max_left b s).trans_lt (lt_add_one _)
  let Q₀ (i : ℕ) := exhaustionCylinder n (R i) b S (hR i) hbS
  let Q (i : ℕ) := exhaustionCylinder n (R i) b (T i) (hR i) (hbT i)
  let χ (i : ℕ) : ObstacleDatum (Q₀ i).domain b :=
    ⟨ξ, fun z => (hξB z).1, ⟨h, by rintro _ ⟨z, rfl⟩; exact (hξB z).2⟩, hξcs,
      fun z hz => ⟨(hfit i (hξK hz)).1, hξpast hz⟩⟩
  have hχS (i : ℕ) : tsupport (χ i).function ⊆ cylinder (Q₀ i) :=
    fun z hz => ⟨(hfit i (hξK hz)).1, hξpast hz,
      (hs ⟨z, hξK hz, rfl⟩).trans_lt ((le_max_right b s).trans_lt (lt_add_one _))⟩
  choose v L hv horder hclosed vlim _ hval _ hlim _ using fun i : ℕ =>
    Internal.penaltyApproximation hn p (Or.inr h₂) ν Λ ν₁ A (Q₀ i) h hh.le (χ i) hξc
      (fun z => (hξB z).2) (hχS i)
  have hvcont (i : ℕ) (k : Internal.PositiveIndex) (d : ℝ) (hd : b < d) :
      ContinuousOn (v i k) (euclideanBall (R i) ×ˢ Icc b d) :=
    (hclosed i k d hd).1.mono (prod_mono subset_closure subset_rfl)
  have hvbound (i : ℕ) (k : Internal.PositiveIndex) (d : ℝ) (hd : b < d) :
      ∀ z ∈ euclideanBall (R i) ×ˢ Icc b d, v i k z ∈ Icc 0 h := by
    intro z hz
    rcases hz.2.1.eq_or_lt with he | ht
    · have hzero : v i k (z.1, b) = 0 := (hclosed i k d hd).2.1 z.1 (subset_closure hz.1)
      have hp : z = (z.1, b) := Prod.ext rfl he.symm
      rw [hp, hzero]
      exact ⟨le_rfl, hh.le⟩
    · obtain ⟨hlo, hle, hhi⟩ := horder i k z ⟨hz.1, ht⟩
      exact ⟨hlo, hle.trans hhi⟩
  have href (i : ℕ) (k : Internal.PositiveIndex) (d : ℝ) (hd : b < d) :
      ∃ P, IsReferencePenalty p A (exhaustionCylinder n (R i) b d (hR i) hd)
        k.val ξ (v i k) (L i k) P := by
    obtain ⟨w, hw, hwclosed, _, hwSlice⟩ :=
      Internal.penaltyClosedHorizonContinuity hn p (Or.inr h₂) ν Λ ν₁ A (Q₀ i) h hh.le (χ i) hξc
        (fun z => (hξB z).2) (hχS i) k (v i k) (L i k) (hv i k) d hd
    have heq := Internal.eqOn_closedSlab_of_ae_eq (Q₀ i).domain.isOpen hd hw
      (hwclosed.1.mono (prod_mono subset_closure subset_rfl)) (hvcont i k d hd)
    obtain ⟨he, hlat, P, hP₀, hP⟩ := hv i k d hd
    refine ⟨P, ⟨he, ?_, hlat, hP₀, ?_⟩⟩
    · apply Internal.energy_of_zero_lateral p (Q₀ i).domain (ν := ν) (Λ := Λ) he hlat h
      filter_upwards [ae_restrict_mem ((Q₀ i).domain.isOpen.prod isOpen_Ioo).measurableSet]
        with z hz
      have hz' := hvbound i k d hd z ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
      exact (abs_of_nonneg hz'.1).trans_le hz'.2
    · intro t
      filter_upwards [hwSlice P hP t, ae_restrict_mem (Q₀ i).domain.isOpen.measurableSet]
        with x hx hxD
      exact (heq (show (x, t.val) ∈ euclideanBall (R i) ×ˢ Icc b d from ⟨hxD, t.property⟩)).symm.trans hx
  have hvzero (i : ℕ) (k : Internal.PositiveIndex) :
      EqOn (v i k) 0 (euclideanBall (R i) ×ˢ Icc b d) := by
    have hzero := Internal.penalty_slab_zero (ν := ν) (Λ := Λ) (hv i k d hbd) (by
      filter_upwards [ae_restrict_mem ((Q₀ i).domain.isOpen.prod isOpen_Ioo).measurableSet]
        with z hz
      have hnon := (hvbound i k d hbd z ⟨hz.1, Ioo_subset_Icc_self hz.2⟩).1
      simp only [Internal.penaltySource, χ, hξzero z hz.2.2.le, zero_sub, max_eq_right (neg_nonpos.mpr hnon),
        mul_zero, Pi.zero_apply])
    exact Internal.eqOn_closedSlab_of_ae_eq (Q₀ i).domain.isOpen hbd hzero
      (hvcont i k d hbd) continuousOn_const
  let w (i : ℕ) (k : Internal.PositiveIndex) :=
    (Prod.fst ⁻¹' (euclideanBall (R i) : Set (Space n))).indicator (v i k)
  have hagree (i j : ℕ) (hij : i ≤ j) (k : Internal.PositiveIndex) (z : Space n × ℝ)
      (hz : z.2 ∈ Icc b (T i)) : w j k z = w i k z := by
    by_cases hzj : z.1 ∈ euclideanBall (R j)
    · obtain ⟨P, hP⟩ := href i k (T i) (hbT i)
      obtain ⟨P', hP'⟩ := href j k (T i) (hbT i)
      have hcomp := (hstable i A ξ hξB hξcs hξpast hξr hξc (R i) (hR i) (hcR i)).2.2
        (R j) (hRmono hij) k.val (v i k) (v j k) (L i k) (L j k) P P' hP hP'
        (hvcont i k (T i) (hbT i)) (hvcont j k (T i) (hbT i)) z ⟨hzj, hz⟩
      exact (indicator_of_mem (show z ∈ Prod.fst ⁻¹' euclideanBall (R j) from hzj) _).trans hcomp
    · have hzi : z.1 ∉ euclideanBall (R i) :=
        fun hx => hzj (lt_of_lt_of_le hx (hRmono hij))
      exact (indicator_of_notMem (show z ∉ Prod.fst ⁻¹' euclideanBall (R j) from hzj) _).trans
        (indicator_of_notMem (show z ∉ Prod.fst ⁻¹' euclideanBall (R i) from hzi) _).symm
  have hidx (t : ℝ) : ∃ i : ℕ, t < T i := by
    obtain ⟨i, hi⟩ := exists_nat_gt (t - b)
    exact ⟨i, by dsimp [T]; linarith⟩
  let u (k : Internal.PositiveIndex) (z : Space n × ℝ) :=
    if d < z.2 then w (Nat.find (hidx z.2)) k z else 0
  have huz (k : Internal.PositiveIndex) (z : Space n × ℝ) (hz : z.2 ≤ d) : u k z = 0 := if_neg hz.not_gt
  have hun (i : ℕ) (k : Internal.PositiveIndex) (z : Space n × ℝ)
      (haz : b ≤ z.2) (hzT : z.2 < T i) : u k z = w i k z := by
    by_cases hdz : d < z.2
    · change (if d < z.2 then w (Nat.find (hidx z.2)) k z else 0) = w i k z
      rw [if_pos hdz]
      exact (hagree _ _ (Nat.find_min' (hidx z.2) hzT) k z
        ⟨haz, (Nat.find_spec (hidx z.2)).le⟩).symm
    · rw [huz k z (le_of_not_gt hdz)]
      by_cases hzi : z.1 ∈ euclideanBall (R i)
      · exact ((indicator_of_mem (show z ∈ Prod.fst ⁻¹' euclideanBall (R i) from hzi) _).trans
          (hvzero i k ⟨hzi, haz, le_of_not_gt hdz⟩)).symm
      · exact (indicator_of_notMem (show z ∉ Prod.fst ⁻¹' euclideanBall (R i) from hzi) _).symm
  have huv (i : ℕ) (k : Internal.PositiveIndex) : EqOn (u k) (v i k) (cylinder (Q i)) :=
    fun z hz => (hun i k z hz.2.1.le hz.2.2).trans
      (indicator_of_mem (show z ∈ Prod.fst ⁻¹' euclideanBall (R i) from hz.1) _)
  have hcompact (K' : Set (Space n × ℝ)) (hcK' : IsCompact K')
      (hbK' : K' ⊆ {z | b < z.2}) : ∃ i, K' ⊆ cylinder (Q i) := by
    obtain ⟨m, hm⟩ := hcK'.bddAbove_image
      (Analysis.continuous_spatialLength.comp continuous_fst).continuousOn
    obtain ⟨t, ht⟩ := hcK'.bddAbove_image continuous_snd.continuousOn
    obtain ⟨i, hi⟩ := exists_nat_gt (max (m - r) (t - b))
    refine ⟨i, fun z hz => ⟨?_, hbK' hz, ?_⟩⟩
    · exact (hm ⟨z, hz, rfl⟩).trans_lt
        ((by linarith [((le_max_left (m - r) (t - b)).trans_lt hi)] : m < r + (i : ℝ)).trans (hRg i))
    · exact (ht ⟨z, hz, rfl⟩).trans_lt (show t < b + (i : ℝ) + 1 by linarith [(le_max_right (m - r) (t - b)).trans_lt hi])
  have hub (k : Internal.PositiveIndex) (z : Space n × ℝ) : u k z ∈ Icc 0 h := by
    by_cases hz : b < z.2
    · obtain ⟨i, hi⟩ := hcompact {z} isCompact_singleton (singleton_subset_iff.mpr hz)
      have hz' := hi (mem_singleton z)
      rw [huv i k hz']
      exact hvbound i k (T i) (hbT i) z ⟨hz'.1, Ioo_subset_Icc_self hz'.2⟩
    · rw [huz k z ((le_of_not_gt hz).trans hbd.le)]
      exact ⟨le_rfl, hh.le⟩
  have huc (k : Internal.PositiveIndex) : Continuous (u k) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z.2 < d
    · have hzero : ContinuousAt (fun _ : Space n × ℝ => (0 : ℝ)) z := continuousAt_const
      refine hzero.congr ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hz] with y hy
      exact (huz k y hy.le).symm
    · obtain ⟨i, hi⟩ := hcompact {z} isCompact_singleton (singleton_subset_iff.mpr (hbd.trans_le (le_of_not_gt hz)))
      have hz' := hi (mem_singleton z)
      have hQ : IsOpen (cylinder (Q i)) := (Q i).domain.isOpen.prod isOpen_Ioo
      exact (((hvcont i k (T i) (hbT i)).mono
        (prod_mono subset_rfl Ioo_subset_Icc_self)).congr (huv i k)).continuousAt (hQ.mem_nhds hz')
  let f (k : Internal.PositiveIndex) := obstacleReaction k.val ξ (u k)
  have hfzero (k : Internal.PositiveIndex) (z : Space n × ℝ) (hz : z ∉ tsupport ξ) : f k z = 0 := by
    simp only [f, obstacleReaction, image_eq_zero_of_notMem_tsupport hz, zero_sub,
      max_eq_right (neg_nonpos.mpr (hub k z).1), mul_zero]
  have hfPast (k : Internal.PositiveIndex) (z : Space n × ℝ) (hz : z.2 < d) : f k z = 0 :=
    hfzero k z (fun h => hz.not_gt (hKd (hξK h)))
  have hfLp (k : Internal.PositiveIndex) : MemLp (f k) ∞ volume := by
    have hfcont : Continuous (f k) :=
      continuous_const.mul ((hξc.sub (huc k)).max continuous_const)
    apply memLp_top_of_bound hfcont.aestronglyMeasurable ((k.val : ℝ) * h)
    apply Eventually.of_forall
    intro z
    change ‖(k.val : ℝ) * max (ξ z - u k z) 0‖ ≤ (k.val : ℝ) * h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left (max_le
      ((sub_le_self _ (hub k z).1).trans (hξB z).2) hh.le) (Nat.cast_nonneg _)
  have huvAE (i : ℕ) (k : Internal.PositiveIndex) :
      v i k =ᵐ[volume.restrict (cylinder (Q i))] u k :=
    (huv i k).symm.eventuallyEq_of_mem
      (ae_restrict_mem ((Q i).domain.isOpen.prod isOpen_Ioo).measurableSet)
  have hweak (i : ℕ) (k : Internal.PositiveIndex) :
      Coefficient.IsWeakSolutionWith p A (cylinder (Q i)) (u k) (L i k) (f k) := by
    exact Internal.penalty_weak_congr (ν := ν) (Λ := Λ) (hv i k (T i) (hbT i)).1 (huvAE i k)
      Filter.EventuallyEq.rfl ((huvAE i k).mono fun z hz => by
        change obstacleReaction k.val ξ (v i k) z = obstacleReaction k.val ξ (u k) z
        simp only [obstacleReaction, hz])
  choose G hG hGeq using fun k : Internal.PositiveIndex =>
    outer_penalty_glue (ν := ν) (Λ := Λ) A (fun z => (abs_of_nonneg (hub k z).1).trans_le (hub k z).2)
      (fun z hz => huz k z hz.le) (hfLp k) (hfPast k) Q (fun i => L i k) (fun i => hweak i k)
      (fun K hK htime => hcompact K hK (fun _ hz => hbd.trans_le (htime hz)))
  have hlat (i : ℕ) (k : Internal.PositiveIndex) :
      HasZeroLateralProfile p (Q i).domain (Ioo b (T i)) (u k) (G k) := by
    obtain ⟨W, hW, hrep⟩ := (hv i k (T i) (hbT i)).2.1
    have hsections {E : Type} {g g' : Space n × ℝ → E}
        (he : g =ᵐ[volume.restrict (cylinder (Q i))] g') :
        ∀ᵐ t ∂volume.restrict (Ioo b (T i)),
          (fun x => g (x,t)) =ᵐ[spatialMeasure (Q i).domain.carrier] (fun x => g' (x,t)) := by
      change ∀ᵐ t ∂volume.restrict (Ioo b (T i)), ∀ᵐ x ∂spatialMeasure (Q i).domain.carrier,
        g (x,t) = g' (x,t)
      refine Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
        (P := fun z : Space n × ℝ => g z = g' z) ?_
      rw [spatialMeasure, Measure.prod_restrict]
      exact he
    refine ⟨W, hW, ?_⟩
    filter_upwards [hrep, hsections (huvAE i k), hsections (hGeq k i).symm] with t ht htV htG
    exact ⟨ht.1.trans htV, ht.2.trans htG⟩
  let W := wholeSpaceBalayage p A b ξ (fun z => (hξB z).1)
    ⟨h, by rintro _ ⟨z, rfl⟩; exact (hξB z).2⟩ hξcs hξpast
  let V (z : Space n × ℝ) : ℝ := if hz : b < z.2 then (W ⟨z, hz⟩).toReal else 0
  have hrepr (i : ℕ) {z : Space n × ℝ} (hz : z ∈ cylinder (Q i)) :
      (vlim i z : EReal) = W ⟨z, hz.2.1⟩ :=
    (hval i ⟨z, hz.1, hz.2.1⟩).trans
      ((hstable i A ξ hξB hξcs hξpast hξr hξc (R i) (hR i) (hcR i)).1
        (χ i).support_subset z ⟨hz.1, hz.2.1⟩ hz.2.2.le)
  have heq (i : ℕ) : EqOn (vlim i) V (cylinder (Q i)) := by
    intro z hz
    have hbz : b < z.2 := hz.2.1
    simp only [V, dif_pos hbz, ← hrepr i hz, EReal.toReal_coe]
  have hlocal (i : ℕ) : TendstoLocallyUniformlyOn u V atTop (cylinder (Q i)) := by
    have hsub : cylinder (Q i) ⊆ continuation (Q₀ i).domain b := fun _ hz => ⟨hz.1, hz.2.1⟩
    exact (((hlim i).mono hsub).congr fun k => (huv i k).symm).congr_right (heq i)
  have hcover (z : Space n × ℝ) (hz : b < z.2) : ∃ i, z ∈ cylinder (Q i) := by
    obtain ⟨i, hi⟩ := hcompact {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    exact ⟨i, hi (mem_singleton z)⟩
  have hpotential : IsWholeSpaceObstaclePotential p A b ξ V := by
    refine ⟨fun z hz => dif_neg hz.not_gt, fun z => (hξB z).1,
      ⟨h, by rintro _ ⟨z, rfl⟩; exact (hξB z).2⟩, hξcs, hξpast, ?_⟩
    intro z
    obtain ⟨i, hi⟩ := hcover z.val z.property
    exact (congrArg (fun x : ℝ => (x : EReal)) (heq i hi).symm).trans (hrepr i hi)
  have hVcont : ContinuousOn V {z | b < z.2} := by
    intro z hz
    obtain ⟨i, hi⟩ := hcover z hz
    have hcyl := (hlocal i).continuousOn (Frequently.of_forall fun k => (huc k).continuousOn)
    exact ((hcyl z hi).continuousAt ((isOpen_cylinder (Q i)).mem_nhds hi)).continuousWithinAt
  have hmajor (z : Space n × ℝ) : ξ z ≤ V z := by
    by_cases hz : b < z.2
    · obtain ⟨i, hi⟩ := hcover z hz
      have hbal := le_balayage_of_continuousOn p A (χ i) hξc.continuousOn
        ⟨z, hi.1, hi.2.1⟩
      have hvalue := hval i ⟨z, hi.1, hi.2.1⟩
      have hle : ξ z ≤ vlim i z := EReal.coe_le_coe_iff.mp (hbal.trans_eq hvalue.symm)
      exact hle.trans_eq (heq i hi)
    · rw [show V z = 0 from dif_neg hz, hξzero z ((le_of_not_gt hz).trans hbd.le)]
  have hvC (i : ℕ) (k : Internal.PositiveIndex) :
      ContinuousOn (v i k) (continuation (Q₀ i).domain b) := by
    intro z hz
    have hz' : z ∈ euclideanBall (R i) ×ˢ Ioo b (z.2 + 1) :=
      ⟨hz.1, hz.2, lt_add_one _⟩
    have hopen := (Analysis.isOpen_euclideanBall (n := n) (R i)).prod
      (isOpen_Ioo : IsOpen (Ioo b (z.2 + 1)))
    exact (((hvcont i k (z.2 + 1) (hz.2.trans (lt_add_one _))).mono
      (prod_mono subset_rfl Ioo_subset_Icc_self) z hz').continuousAt
      (hopen.mem_nhds hz')).continuousWithinAt
  have hcomparison (i : ℕ) := (Internal.penaltyMonotoneSuperparabolicLimit hn p (Or.inr h₂)
    ν Λ ν₁ A (Q₀ i) h hh.le (χ i) hξc (fun z => (hξB z).2) (hχS i)
    (v i) (L i) (hv i) (hvC i)).2
  have hsup (i : ℕ) {z : Space n × ℝ} (hz : z ∈ cylinder (Q i)) :
      (⨆ k, v i k z) = V z := by
    have hz' : z ∈ continuation (Q₀ i).domain b := ⟨hz.1, hz.2.1⟩
    have hvalue := Internal.penaltyIdentifyLimit hn p (Or.inr h₂) ν Λ ν₁ A (Q₀ i) h hh.le
      (χ i) hξc (fun z => (hξB z).2) (hχS i) hh (v i) (L i) (hv i) (hclosed i) ⟨z, hz'⟩
    exact (EReal.coe_injective (hvalue.trans (hval i ⟨z, hz'⟩).symm)).trans (heq i hz)
  -- Each comparison box fits inside one cylinder on which the limit is identified.
  have hVsuper : Coefficient.IsSuperparabolic p A {z | b < z.2} (fun z => (V z : EReal)) := by
    refine ⟨isOpen_Ioi.preimage continuous_snd,
      (continuous_coe_real_ereal.comp_continuousOn hVcont).lowerSemicontinuousOn,
      fun z _ => EReal.coe_ne_bot (V z), fun z hz => subset_closure ⟨hz, EReal.coe_ne_top _⟩,
      ?_⟩
    intro lo hi s t hbox hst hB q hqc hqp hbd z hz
    let B := closure (Analysis.Comparison.comparisonBox lo hi s t)
    have hcB : IsCompact B := by
      dsimp only [B]
      rw [Equation.Internal.Comparison.comparisonBox_closure lo hi hst]
      exact (Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
    obtain ⟨i, hfitB⟩ := hcompact B hcB hB
    have hi' : B ⊆ continuation (Q₀ i).domain b :=
      fun x hx => ⟨(hfitB hx).1, (hfitB hx).2.1⟩
    change (q z : EReal) ≤ (V z : EReal)
    rw [← hsup i (hfitB (subset_closure hz))]
    refine (hcomparison i).2.2.2.2 lo hi s t hbox hst hi' q hqc hqp ?_ z hz
    intro x hx
    change (q x : EReal) ≤ ((⨆ k, v i k x : ℝ) : EReal)
    rw [hsup i (hfitB (Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      lo hi s t hst hx))]
    exact hbd x hx
  let extend (g : Internal.PositiveIndex → Space n × ℝ → ℝ) (k : ℕ) :=
    if hk : 0 < k then g ⟨k, hk⟩ else 0
  refine ⟨extend u, extend f, fun k => if hk : 0 < k then G ⟨k, hk⟩ else 0, ?_, ?_, V, hpotential, hVcont, hmajor, ?_, hVsuper⟩
  · intro k hk
    simp only [extend, dif_pos hk]
    let j : Internal.PositiveIndex := ⟨k, hk⟩
    exact ⟨huc j, hub j, hG j, rfl,
      (closure_minimal (fun z hz => by
        by_contra hnz
        exact hz (hfzero j z hnz)) isClosed_closure).trans hξK,
      fun z hz => huz j z (hz.trans hbd.le)⟩
  · intro d hd
    obtain ⟨i, hi⟩ := hidx d
    refine ⟨R i, hR i, hfit i, ?_⟩
    intro k hk
    simp only [extend, dif_pos hk]
    let j : Internal.PositiveIndex := ⟨k, hk⟩
    refine ⟨?_, (hG j).restrict ((Q i).domain.isOpen.prod isOpen_Ioo) (subset_univ _),
      (hlat i j).restrict (fun _ hz => ⟨hz.1, hz.2.trans hi⟩)⟩
    intro z hz hzR
    rw [hun i j z hz.1 (hz.2.trans_lt hi)]
    exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' euclideanBall (R i) from hzR) _
  · intro z hz
    obtain ⟨i, hi⟩ := hcover z hz
    exact ((hlocal i).tendsto_at hi).congr fun k => by simp only [extend, dif_pos k.property]

set_option linter.unusedVariables false in
/-- Lift the bounded penalty rays for the finite maximum to the exhausted reference. -/
theorem exists_wholeSpaceOuterPenalties {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (J : Finset {j : ℕ // 0 < j})
    (F Fplus : {j : ℕ // 0 < j} → Set (Space n × ℝ))
    (ψ : {j : ℕ // 0 < j} → Space n × ℝ → ℝ)
    (b : ℝ) (hb : b < 0) (h : ℝ) (hh : 0 < h)
    (hFplus : ∀ j ∈ J, IsCompact (Fplus j)) (hpast : (∀ j ∈ J, Fplus j ⊆ {z | b < z.2})) :
    (∀ j ∈ J, IsObstacleCutoff h (F j) (Fplus j) (ψ j)) →
    ∃ (u f : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n),
      (∀ (k : ℕ), 0 < k → Continuous (u k) ∧ (∀ z, (u k) z ∈ Icc 0 h) ∧
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (Set.univ : Set (Space n × ℝ)) (u k) (G k) (f k)) ∧
        (f k) = obstacleReaction k (obstacleMaximum J ψ) (u k) ∧
        tsupport (f k) ⊆ (⋃ j ∈ J, Fplus j) ∧ (∀ z, z.2 ≤ b → (u k) z = 0)) ∧
      ∀ (T : ℝ) (hT : b < T), ∃ (R : ℝ) (hR : 0 < R),
        let Q := exhaustionCylinder n R b T hR hT;
        (⋃ j ∈ J, Fplus j) ⊆ continuation Q.domain b ∧
        ∀ (k : ℕ), 0 < k →
          (∀ z : Space n × ℝ, z.2 ∈ Icc b T → z.1 ∉ Q.domain.carrier → u k z = 0) ∧
          (@PParabolic.Coefficient.IsWeakSolutionWith n p A (cylinder Q) (u k) (G k) (f k)) ∧
          HasZeroLateralProfileOn p Q.domain.isOpen (Ioo b T) (u k) (G k) := by
  intro hcutoff
  obtain ⟨hc, hbound, hsupp⟩ := obstacle_maximum_data J Fplus ψ hh.le fun j hj =>
    ⟨(hcutoff j hj).1.continuous, (hcutoff j hj).2.1, (hcutoff j hj).2.2.1⟩
  obtain ⟨u, f, G, hsol, hfinite, _⟩ :=
    obstaclePenaltiesWithLimit hn p h₂ ν Λ ν₁ A (obstacleMaximum J ψ) (⋃ j ∈ J, Fplus j)
      b hb h hh (Finset.isCompact_biUnion J hFplus) (iUnion₂_subset hpast) hc hbound hsupp
  exact ⟨u, f, G, hsol, hfinite⟩

private theorem exists_core_thickening_sequence {n : ℕ} (K U : Set (Space n × ℝ))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧
      (∀ i, IsCompact (obstacleNeighborhood (ε i) K)) ∧
      (∀ i, obstacleNeighborhood (ε i) K ⊆ U) ∧
      (∀ i, K ⊆ interior (obstacleNeighborhood (ε i) K)) ∧
      Antitone (fun i => obstacleNeighborhood (ε i) K) ∧
      K = ⋂ i, obstacleNeighborhood (ε i) K := by
  let H := Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n
  let F := H '' K
  have hF : IsCompact F := hK.image H.continuous
  obtain ⟨δ, hδ, hδU⟩ := hF.exists_cthickening_subset_open
    (H.isOpenMap U hU) (image_mono hKU)
  let ε (i : ℕ) := δ * (1 / 2 : ℝ) ^ i
  have hε (i : ℕ) : 0 < ε i := mul_pos hδ (pow_pos (by norm_num) _)
  have heanti : Antitone ε := fun i j hij =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) hij) hδ.le
  have hezero : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul δ
  have hdef (ρ : ℝ) : obstacleNeighborhood ρ K = H ⁻¹' Metric.cthickening ρ F := rfl
  have hsmall (i : ℕ) : ε i ≤ δ := by
    simpa only [ε, pow_zero, mul_one] using heanti (Nat.zero_le i)
  have hin (i : ℕ) : K ⊆ interior (obstacleNeighborhood (ε i) K) := by
    intro z hz
    have hopen : IsOpen (H ⁻¹' Metric.thickening (ε i) F) :=
      Metric.isOpen_thickening.preimage H.continuous
    have hzopen : z ∈ H ⁻¹' Metric.thickening (ε i) F :=
      Metric.self_subset_thickening (hε i) F ⟨z, hz, rfl⟩
    rw [hdef]
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (hopen.mem_nhds hzopen)
        (preimage_mono (Metric.thickening_subset_cthickening _ _)))
  refine ⟨ε, hε, fun i => H.isCompact_preimage.mpr hF.cthickening, ?_, hin, ?_, ?_⟩
  · intro i z hz
    obtain ⟨y, hy, heq⟩ := hδU (Metric.cthickening_mono (hsmall i) F hz)
    exact H.injective heq ▸ hy
  · exact fun i j hij => preimage_mono (Metric.cthickening_mono (heanti hij) F)
  · refine subset_antisymm (subset_iInter fun i => (hin i).trans interior_subset) ?_
    intro z hz
    have hzF : H z ∈ closure F := by
      rw [Metric.closure_eq_iInter_cthickening]
      refine mem_iInter₂.mpr fun ρ hρ => ?_
      obtain ⟨i, hi⟩ := (hezero.eventually (gt_mem_nhds hρ)).exists
      exact Metric.cthickening_mono hi.le F (mem_iInter.mp hz i)
    rw [hF.isClosed.closure_eq] at hzF
    obtain ⟨y, hy, heq⟩ := hzF
    exact H.injective heq ▸ hy

open PParabolic.Capacity.Necessity (dyadicTime) in
set_option linter.unusedVariables false in
/-- Fix one compact core neighborhood for both the cutoff and the capacity bound. -/
private theorem core_capacity_neighborhood_in {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (j : {j : ℕ // 0 < j})
    (bⱼ : ℝ) (hb : 0 < bⱼ)
    (hbω : intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < bⱼ)
    (hba : bⱼ < a) (h : ℝ) (hh : 0 < h) (hha : h ≤ a)
    (S : Set (Space n × ℝ)) (hS : IsOpen S)
    (hKS : innerPiece (finiteComplementPiece Θ R₀ j) (intrinsicRadius p j.val bⱼ hb) ⊆ S) :
    let r := intrinsicRadius p j.val bⱼ hb;
    let K := innerPiece (finiteComplementPiece Θ R₀ j) (intrinsicRadius p j.val bⱼ hb);
    let d := (CapacityDatum.ofBall (intrinsicCapacityData p Θ hΘ L hL a ha j bⱼ hb hba.le));
    ∃ ε : ℝ, 0 < ε ∧
      let Kplus := obstacleNeighborhood ε K;
      ∃ (hKplus : IsCompact Kplus) (hsub : Kplus ⊆ cylinder d.toReferenceCylinder),
        K ⊆ interior Kplus ∧
        Kplus ⊆ euclideanBall (2 * r) ×ˢ enlargedBand (j.val : ℤ) ∧
        let dplus : CapacityDatum n := ⟨d.toReferenceCylinder, a, Kplus, ha, hKplus, hsub⟩;
        (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A d.bottom (Kplus) h mass ∧
          mass ≤ parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A dplus) ∧
        parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A dplus ≤ 2 * Cstar * bⱼ * r ^ n ∧ Kplus ⊆ S := by
  intro r K d
  let s := intrinsicTime j.val
  obtain ⟨hs, hr, _⟩ := Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val bⱼ hb
  change 0 < s at hs
  change 0 < r at hr
  have hsdyadic : dyadicTime (j.val : ℤ) = s := by
    rw [dyadicTime, Int.cast_natCast, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
    rfl
  have hE : IsCompact (finiteComplementPiece Θ R₀ j) :=
    (pastStrip_isCompact n R₀ s).of_isClosed_subset (hΘ.isClosed_compl.inter
      (isClosed_closure.prod isClosed_Icc)) inter_subset_right
  have hK := (coreRemainderCover _ hE r).1
  have hKd : K ⊆ d.compactSet := by
    rintro z ⟨⟨hzΘ, _, hztime⟩, hzr⟩
    have hx : z.1 ∈ closure (euclideanBall r) := by
      rw [Capacity.Internal.Capacity.closure_euclideanBall_source r hr]
      exact hzr
    exact ⟨hzΘ, hx, hztime⟩
  let V : Set (Space n × ℝ) := euclideanBall (2 * r) ×ˢ Ioo (-9 * s / 2) (-3 * s / 2)
  have hV : IsOpen V := (Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
  have hKV : K ⊆ V := by
    rintro z ⟨⟨_, _, htime⟩, hspace⟩
    have hlength : spatialLength z.1 ≤ r := hspace
    have htime' : z.2 ∈ Icc (-4 * s) (-2 * s) := htime
    exact ⟨hlength.trans_lt (by linarith), by linarith [htime'.1], by linarith [htime'.2]⟩
  obtain ⟨ε, hε, hcomp, hfit, hinterior, hanti, hlimit⟩ :=
    exists_core_thickening_sequence K ((cylinder d.toReferenceCylinder ∩ V) ∩ S) hK
      (((isOpen_cylinder _).inter hV).inter hS) (subset_inter (subset_inter (hKd.trans d.subset) hKV) hKS)
  let dcore : CapacityDatum n := ⟨d.toReferenceCylinder, a, K, ha, hK, hKd.trans d.subset⟩
  let ds (i : ℕ) : CapacityDatum n :=
    ⟨d.toReferenceCylinder, a, obstacleNeighborhood (ε i) K, ha, hcomp i,
      (hfit i).trans (inter_subset_left.trans inter_subset_left)⟩
  let cap := parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A
  let budget := Cstar * bⱼ * r ^ n
  have hcap : cap dcore ≤ budget :=
    (Internal.capacityMonoSet hn p (Or.inr h₂) ν Λ ν₁ A dcore d rfl rfl hKd).trans
      (intrinsicTrialFailsAboveSupremum hn p h₂ ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j bⱼ
        hbω hba bⱼ hb le_rfl hba.le)
  have hbudget : 0 < budget := mul_pos (mul_pos hC hb) (pow_pos hr n)
  have hlt : cap dcore < 2 * Cstar * bⱼ * r ^ n := by
    have heq : 2 * Cstar * bⱼ * r ^ n = budget + budget := by dsimp [budget]; ring
    rw [heq]
    exact hcap.trans_lt (lt_add_of_pos_right _ hbudget)
  have hconv := (Internal.decreasingCompactCapacity hn p (Or.inr h₂) ν Λ ν₁ A ds dcore
    (fun _ => ⟨rfl, rfl⟩) hanti hlimit).2
  obtain ⟨i, hi⟩ := (hconv.eventually (gt_mem_nhds hlt)).exists
  have hband : V ⊆ euclideanBall (2 * r) ×ˢ enlargedBand (j.val : ℤ) := by
    rw [enlargedBand_eq, hsdyadic]
    exact prod_mono subset_rfl Ioo_subset_Icc_self
  refine ⟨ε i, hε i, hcomp i, (hfit i).trans (inter_subset_left.trans inter_subset_left), hinterior i,
    (hfit i).trans (inter_subset_left.trans (inter_subset_right.trans hband)), ?_, hi.le,
    (hfit i).trans inter_subset_right⟩
  let e := ds i
  let ρ := 8 * L * r
  have hρ : 0 < ρ := mul_pos (by linarith) hr
  have hefit : e.compactSet ⊆ euclideanBall ρ ×ˢ Ioo e.bottom e.top := e.subset
  obtain ⟨_, Rmass, _, hρmass, hstable⟩ :=
    exists_compactFiniteHorizonStabilization hn p (Or.inr h₂) h₂ ν Λ ν₁
      h hh e.bottom e.top e.top e.bottom_lt_top le_rfl ρ hρ
  obtain ⟨mass, hm, hmass⟩ := (hstable A e.compactSet e.isCompact hefit).2
  let R := Rmass + 1
  have hlarge : Rmass < R := lt_add_one _
  have hρR := hρmass.trans hlarge
  have hR := hρ.trans hρR
  let Q := exhaustionCylinder n R e.bottom e.top hR e.bottom_lt_top
  have hQ : cylinder e.toReferenceCylinder ⊆ cylinder Q :=
    fun z hz => ⟨(show spatialLength z.1 < ρ from hz.1).trans hρR, hz.2⟩
  let elow : CapacityDatum n := { e with height := h, height_pos := hh }
  let ebig : CapacityDatum n := ⟨Q, h, e.compactSet, hh, e.isCompact, e.subset.trans hQ⟩
  refine ⟨mass, hm, ?_⟩
  calc
    mass = cap ebig := (hmass R hR hlarge ebig rfl rfl le_rfl rfl rfl).1.symm
    _ ≤ cap elow := Internal.capacityAntitoneReference hn p (Or.inr h₂) ν Λ ν₁ A
      elow ebig hQ rfl rfl
    _ ≤ cap e := Internal.capacityMonoHeight hn p (Or.inr h₂) ν Λ ν₁ A elow e rfl rfl hha

open PParabolic.Capacity.Necessity (dyadicTime) in
set_option linter.unusedVariables false in
/-- Fix one compact core neighborhood for both the cutoff and the capacity bound. -/
theorem exists_coreCapacityNeighborhood {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀) (j : {j : ℕ // 0 < j})
    (bⱼ : ℝ) (hb : 0 < bⱼ)
    (hbω : intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < bⱼ)
    (hba : bⱼ < a) (h : ℝ) (hh : 0 < h) (hha : h ≤ a) :
    let r := intrinsicRadius p j.val bⱼ hb;
    let K := innerPiece (finiteComplementPiece Θ R₀ j) (intrinsicRadius p j.val bⱼ hb);
    let d := (CapacityDatum.ofBall (intrinsicCapacityData p Θ hΘ L hL a ha j bⱼ hb hba.le));
    ∃ ε : ℝ, 0 < ε ∧
      let Kplus := obstacleNeighborhood ε K;
      ∃ (hKplus : IsCompact Kplus) (hsub : Kplus ⊆ cylinder d.toReferenceCylinder),
        K ⊆ interior Kplus ∧
        Kplus ⊆ euclideanBall (2 * r) ×ˢ enlargedBand (j.val : ℤ) ∧
        let dplus : CapacityDatum n := ⟨d.toReferenceCylinder, a, Kplus, ha, hKplus, hsub⟩;
        (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A d.bottom (Kplus) h mass ∧
          mass ≤ parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A dplus) ∧
        parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A dplus ≤ 2 * Cstar * bⱼ * r ^ n := by
  obtain ⟨ε, hε, hKplus, hsub, hinterior, hband, hmass, hcap, _⟩ :=
    core_capacity_neighborhood_in hn p h₂ ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha R₀ hR₀ j bⱼ
      hb hbω hba h hh hha univ isOpen_univ (subset_univ _)
  exact ⟨ε, hε, hKplus, hsub, hinterior, hband, hmass, hcap⟩

/-- Choose a common finite reference for the source carrier and its restricted compact. -/
theorem exists_restrictionReference {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (h : ℝ) (hh : 0 < h)
    (K K₀ : Set (Space n × ℝ)) (hK : IsCompact K) (hK₀ : IsCompact K₀) (hsub : K ⊆ K₀)
    (b T : ℝ) (hbt : b < T) (hWindow : K₀ ⊆ Set.univ ×ˢ Ioo b T) :
    ∃ (mass R₀ : ℝ), IsWholeSpaceCompactCapacity p A b K h mass ∧
      mass = (sInf {m : ℝ | ∃ (d : PParabolic.Coefficient.CapacityDatum n) (R : ℝ) (hR : 0 < R),
        d.domain = ReferenceDomain.ofBall R hR ∧ d.height = h ∧ d.compactSet = K ∧
          m = parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A d}) ∧
      0 < R₀ ∧ ∀ (R : ℝ) (hR : 0 < R), R₀ ≤ R → ∃ (d : CapacityDatum n),
        d.toReferenceCylinder = exhaustionCylinder n R b T hR hbt ∧ d.height = h ∧
          d.compactSet = K ∧ parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A d = mass ∧
          K₀ ⊆ cylinder d.toReferenceCylinder := by
  obtain ⟨r₀, hr₀⟩ := hK₀.bddAbove_image
    (Analysis.continuous_spatialLength.comp continuous_fst).continuousOn
  let r := max r₀ 0 + 1
  have hr : 0 < r := (le_max_right r₀ 0).trans_lt (lt_add_one _)
  have hfit : K₀ ⊆ euclideanBall r ×ˢ Ioo b T := by
    intro z hz
    exact ⟨(hr₀ ⟨z, hz, rfl⟩).trans_lt ((le_max_left r₀ 0).trans_lt (lt_add_one _)),
      (hWindow hz).2⟩
  obtain ⟨_, Rmass, _, hrmass, hstable⟩ :=
    exists_compactFiniteHorizonStabilization hn p (Or.inr h₂) h₂ ν Λ ν₁
      h hh b T T hbt le_rfl r hr
  obtain ⟨mass, hm, hmass⟩ := (hstable A K hK (hsub.trans hfit)).2
  have hpast : K ⊆ {z | b < z.2} := fun _ hz => (hfit (hsub hz)).2.1
  have hinf := (wholeSpaceCompactCapacityInfimum hn p (Or.inr h₂) ν Λ ν₁ A h₂
    K hK h hh b hpast mass hm).2
  let R₀ := Rmass + 1
  have hlarge : Rmass < R₀ := lt_add_one _
  refine ⟨mass, R₀, hm, hinf, hr.trans (hrmass.trans hlarge), ?_⟩
  intro R hR hR₀
  let Q := exhaustionCylinder n R b T hR hbt
  have hMR := hlarge.trans_le hR₀
  have hQ : K₀ ⊆ cylinder Q :=
    hfit.trans (prod_mono (fun _ hz => hz.trans (hrmass.trans hMR)) subset_rfl)
  let d : CapacityDatum n := ⟨Q, h, K, hh, hK, hsub.trans hQ⟩
  exact ⟨d, rfl, rfl, rfl, (hmass R hR hMR d rfl rfl le_rfl rfl rfl).1, hQ⟩

private theorem whole_space_source_riesz {p : Exponent} {A : StructureOperator n}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : @PParabolic.Coefficient.IsWeakSolutionWith n p A (univ : Set (Space n × ℝ)) u G f)
    (hf : Integrable f volume) (hf₀ : 0 ≤ᵐ[volume] f) :
    ∃ μ : Measure (univ : Set (Space n × ℝ)),
      IsRieszMeasureWith p A univ u G μ ∧
        ∀ K : Set (Space n × ℝ), MeasurableSet K → sourceMass K f = μ (Subtype.val ⁻¹' K) := by
  let ρ := volume.withDensity (fun z => ENNReal.ofReal (f z))
  let μ : Measure (univ : Set (Space n × ℝ)) := ρ.comap Subtype.val
  let : IsFiniteMeasure ρ := isFiniteMeasure_withDensity
    (by rw [← ofReal_integral_eq_lintegral_ofReal hf hf₀]; exact ENNReal.ofReal_ne_top)
  let : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  let : LocallyCompactSpace (univ : Set (Space n × ℝ)) := isOpen_univ.locallyCompactSpace
  refine ⟨μ, ⟨⟨hu.1.isOpen, hu.1.localBochnerSobolev, hu.1.coherent, hu.1.integrableTests,
    MemLp.zero⟩, inferInstance, inferInstance, ?_⟩, ?_⟩
  · intro φ
    rw [hu.2 φ]
    dsimp only [μ, ρ]
    rw [integral_subtype_comap MeasurableSet.univ φ.val, Measure.restrict_univ, Measure.restrict_univ]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hf₀] with z hz
    change f z * φ.val z = (ENNReal.ofReal (f z)).toReal • φ.val z
    rw [smul_eq_mul, ENNReal.toReal_ofReal hz]
  · intro K hK
    dsimp only [μ, ρ]
    rw [comap_subtype_coe_apply MeasurableSet.univ, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_univ, withDensity_apply _ hK]
    rfl

/-- The density of a bounded solution, restricted to a compact set, is bounded by the stabilized capacity. -/
theorem boundedSourceRestrictionCapacity {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b : ℝ)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (h : ℝ) (hh : 0 < h)
    (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    (@PParabolic.Coefficient.IsWeakSolutionWith n p A (Set.univ : Set (Space n × ℝ)) u G f) →
    (∀ᵐ z ∂volume, u z ∈ Icc 0 h ∧ 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Iio b), u z = 0 ∧ f z = 0) →
    HasCompactSupport f → K ⊆ tsupport f → ∀ (b₀ : ℝ), b₀ ≤ b → K ⊆ {z | b₀ < z.2} →
    ∃ μ : Measure (Set.univ : Set (Space n × ℝ)),
      IsRieszMeasureWith p A (Set.univ : Set (Space n × ℝ)) u G μ ∧
        sourceMass K f = μ (Subtype.val ⁻¹' K) ∧
        ∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b₀ K h mass ∧
          sourceMass K f ≤ ENNReal.ofReal mass := by
  intro hu hBounds _hPast hSupport hKSupport b₀ hb₀ hKb₀
  have hf₀ : 0 ≤ᵐ[volume] f := hBounds.mono fun _ hz => hz.2
  have hfBound : MemLp f ∞ volume := by simpa only [Measure.restrict_univ] using hu.1.source_memLp
  have hf : Integrable f volume := by
    let : IsFiniteMeasure (volume.restrict (tsupport f)) :=
      isFiniteMeasure_restrict.mpr hSupport.measure_lt_top.ne
    exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
      ((hfBound.mono_measure Measure.restrict_le_self).integrable le_top)
  obtain ⟨μ, hμ, hmassμ⟩ := whole_space_source_riesz hu hf hf₀
  refine ⟨μ, hμ, hmassμ K hK.measurableSet, ?_⟩
  obtain ⟨l, hl⟩ := hSupport.bddBelow_image continuous_snd.continuousOn
  obtain ⟨s, hs⟩ := hSupport.bddAbove_image continuous_snd.continuousOn
  -- Enclose the full topological source support with a bottom earlier than b₀.
  let a := min b₀ l - 1
  let T := max b s + 1
  have hab₀ : a < b₀ := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have haT : a < T := (hab₀.trans_le (hb₀.trans (le_max_left _ _))).trans (lt_add_one _)
  have hWindow : tsupport f ⊆ Set.univ ×ˢ Ioo a T := fun z hz =>
    ⟨mem_univ _, (sub_lt_self _ zero_lt_one).trans_le ((min_le_right _ _).trans (hl ⟨z, hz, rfl⟩)),
      (hs ⟨z, hz, rfl⟩).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))⟩
  obtain ⟨mass, R, hm, _, hR, hreference⟩ :=
    exists_restrictionReference hn p h₂ ν Λ ν₁ A h hh K (tsupport f)
      hK hSupport hKSupport a T haT hWindow
  obtain ⟨d, hd, hdh, hdK, hdm, _⟩ := hreference R hR le_rfl
  have haK : K ⊆ {z | a < z.2} := fun z hz => hab₀.trans (hKb₀ hz)
  have hm₀ :=
    ((wholeSpaceCompactCapacityInfimum hn p (Or.inr h₂) ν Λ ν₁ A h₂ K hK h hh a haK mass hm).1
      b₀ hKb₀).1
  refine ⟨mass, hm₀, ?_⟩
  -- The whole-space solution supplies comparison data on a larger finite cylinder.
  have hR' : 0 < R + 1 := hR.trans (lt_add_one _)
  have haT' : a - 1 < T + 1 :=
    ((sub_lt_self _ zero_lt_one).trans haT).trans (lt_add_one _)
  let Q := exhaustionCylinder n (R + 1) (a - 1) (T + 1) hR' haT'
  have hsub : cylinder d.toReferenceCylinder ⊆ cylinder Q := by
    rw [hd]
    change euclideanBall R ×ˢ Ioo a T ⊆ euclideanBall (R + 1) ×ˢ Ioo (a - 1) (T + 1)
    refine prod_mono ?_ (Ioo_subset_Ioo (sub_le_self _ zero_le_one) (le_add_of_nonneg_right zero_le_one))
    intro x hx
    exact (show spatialLength x < R from hx).trans (lt_add_one _)
  have henergy := hu.1.rawEnergy.2.2 Q.domain.carrier Q.domain.isOpen
    Q.domain.isBounded.isCompact_closure Q.bottom Q.top Q.bottom_lt_top (subset_univ _)
  have hBoundsQ : ∀ᵐ z ∂volume.restrict (cylinder Q), u z ∈ Icc 0 h ∧ 0 ≤ f z :=
    ae_mono Measure.restrict_le_self hBounds
  have hcap := Internal.bounded_source_restriction hn p (Or.inr h₂) ν Λ ν₁ A h hh Q u f G
    (hu.restrict (isOpen_cylinder Q) (subset_univ _)) (hBoundsQ.mono fun _ hz => hz.1)
    (hBoundsQ.mono fun _ hz => hz.2) d hdh hsub henergy
  rw [hdK, hdm] at hcap
  have hidentity : sourceMass K f = ENNReal.ofReal (∫ z in K, f z) :=
    (ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_mono Measure.restrict_le_self hf₀)).symm
  exact hidentity.trans_le (ENNReal.ofReal_le_ofReal hcap)

open PParabolic.Capacity.Necessity (dyadicTime) in
open PParabolic.Capacity.Internal.Necessity
  (growthNu growthDelta dyadicTime_pos dyadicTime_predecessor) in
set_option linter.unusedVariables false in
/-- The nonnegative penalty source on a waiting strip is controlled by its three
neighboring aperture capacities, with the uniform height comparison factor. -/
theorem exists_penaltyStripGrowth {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (B₀ : ℝ) (hB₀ : 0 < B₀) (J : Finset {j : ℕ // 0 < j})
        (F Fplus : {j : ℕ // 0 < j} → Set (Space n × ℝ))
        (ψ : {j : ℕ // 0 < j} → Space n × ℝ → ℝ)
        (b : ℝ) (hb : b < 0) (hFplus : ∀ j ∈ J, IsCompact (Fplus j))
        (hpast : (∀ j ∈ J, Fplus j ⊆ {z | b < z.2}))
        (a : ℝ) (ha : 0 < a) (h : ℝ) (hh : 0 < h) (hha : h ≤ a)
        (k : ℕ) (hk : 0 < k) (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
        (∀ j ∈ J, IsCompact (Fplus j) ∧ Fplus j ⊆ Set.univ ×ˢ enlargedBand (j.val : ℤ) ∧
          ∀ R : ℝ, 0 < R →
            (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b (((Fplus j) ∩ closedAperture R)) a mass ∧
              mass ≤ B₀ * R ^ (growthNu n p.val) * (intrinsicTime j.val) ^ (-(growthDelta p.val)))) →
        (∀ j ∈ J, IsObstacleCutoff h (F j) (Fplus j) (ψ j)) →
        (Continuous u ∧ (∀ z, u z ∈ Icc 0 h) ∧
          (@PParabolic.Coefficient.IsWeakSolutionWith n p A
            (Set.univ : Set (Space n × ℝ)) u G f) ∧
          f = obstacleReaction k (obstacleMaximum J ψ) u ∧
          tsupport f ⊆ (⋃ j ∈ J, Fplus j) ∧ (∀ z, z.2 ≤ b → u z = 0)) →
        ∀ (i : ℤ) (R : ℝ), 0 < R → ∃ mass : {j : ℕ // 0 < j} → ℝ,
          (∀ j ∈ (J.filter (fun j => (j.val : ℤ) ∈ ((Finset.Icc (i - 1) (i + 1))))),
            IsWholeSpaceCompactCapacity p A b (Fplus j ∩ closedAperture R) h (mass j)) ∧
          (sourceMass (euclideanBall R ×ˢ waitingStrip i) f ≤ ENNReal.ofReal
            (∑ j ∈ J.filter (fun j => (j.val : ℤ) ∈ ((Finset.Icc (i - 1) (i + 1)))), mass j)) ∧
          (∑ j ∈ J.filter (fun j => (j.val : ℤ) ∈ ((Finset.Icc (i - 1) (i + 1)))), mass j) ≤
            C * B₀ * (h / a) ^ (1 / (p.val - 1)) * R ^ (growthNu n p.val) *
              (dyadicTime (i)) ^ (-(growthDelta p.val)) := by
  classical
  obtain ⟨C₁, C₂, _, hC₂, hheight⟩ := Internal.heightCapacity hn p h₂ ν Λ ν₁
  let δ := growthDelta p.val
  have hδ : 0 ≤ δ := one_div_nonneg.mpr (sub_nonneg.mpr h₂.le)
  refine ⟨3 * (C₂ * (2 : ℝ) ^ δ), by positivity, ?_⟩
  intro A hA B₀ hB₀ J F Fplus ψ b hb hFplus hpast a ha h hh hha k hk u f G
    hgrowth _hcutoff hsolution i R hR
  obtain ⟨_, hu, hw, hf, hsupp, hub⟩ := hsolution
  let I := J.filter (fun j => (j.val : ℤ) ∈ Finset.Icc (i - 1) (i + 1))
  let K (j : {j : ℕ // 0 < j}) := Fplus j ∩ closedAperture R
  let Kf (j : {j : ℕ // 0 < j}) := K j ∩ tsupport f
  let U := ⋃ j ∈ J, Fplus j
  have hU : IsCompact U := J.finite_toSet.isCompact_biUnion hFplus
  have hKU {j} (hj : j ∈ J) : K j ⊆ U :=
    fun _ hz => mem_iUnion₂.mpr ⟨j, hj, hz.1⟩
  have hK {j} (hj : j ∈ J) : IsCompact (K j) :=
    (hFplus j hj).inter_right (isClosed_closure.prod isClosed_univ)
  have hclosed : IsClosed (tsupport f) := isClosed_closure
  have hSupport : HasCompactSupport f := hU.of_isClosed_subset hclosed hsupp
  have hUb : U ⊆ {z | b < z.2} := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz
    exact hpast j hj hzj
  have hnonneg : ∀ z, 0 ≤ f z := by
    rw [hf]
    intro z
    exact mul_nonneg (Nat.cast_nonneg k) (le_max_right _ _)
  have hpre : ∀ᵐ z ∂volume.restrict (univ ×ˢ Iio b), u z = 0 ∧ f z = 0 := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Iio)] with z hz
    have hzb : z.2 ≤ b := (mem_Iio.mp hz.2).le
    exact ⟨hub z hzb, image_eq_zero_of_notMem_tsupport
      (fun hzs => not_lt_of_ge hzb (hUb (hsupp hzs)))⟩
  obtain ⟨t, ht⟩ := hU.bddAbove_image continuous_snd.continuousOn
  let T := max b t + 1
  have hbT : b < T := (le_max_left _ _).trans_lt (lt_add_one _)
  have hwindow : U ⊆ univ ×ˢ Ioo b T := fun z hz =>
    ⟨mem_univ _, hUb hz, (ht ⟨z, hz, rfl⟩).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))⟩
  -- Enlarge each restricted source cut to the full aperture cut in the same ball.
  have hpiece (j : {j : ℕ // 0 < j}) (hj : j ∈ I) :
      ∃ m : ℝ, IsWholeSpaceCompactCapacity p A b (K j) h m ∧ 0 ≤ m ∧
        sourceMass (Kf j) f ≤ ENNReal.ofReal m ∧
        m ≤ C₂ * (h / a) ^ (1 / (p.val - 1)) *
          (B₀ * R ^ growthNu n p.val * intrinsicTime j.val ^ (-δ)) := by
    have hjJ := (Finset.mem_filter.mp hj).1
    have hKf : IsCompact (Kf j) := (hK hjJ).inter_right hclosed
    obtain ⟨_, _, _, m', hm', hsource⟩ :=
      boundedSourceRestrictionCapacity hn p h₂ ν Λ ν₁ A b (Kf j) hKf h hh u f G hw
        (ae_of_all _ fun z => ⟨hu z, hnonneg z⟩) hpre hSupport inter_subset_right b le_rfl
        (inter_subset_left.trans ((hKU hjJ).trans hUb))
    obtain ⟨m, ρ, hm, _, hρ, href⟩ :=
      exists_restrictionReference hn p h₂ ν Λ ν₁ A h hh (K j) U
        (hK hjJ) hU (hKU hjJ) b T hbT hwindow
    obtain ⟨d, hd, hdh, hdK, hdm, _⟩ := href ρ hρ le_rfl
    have hD : d.domain = ReferenceDomain.ofBall ρ hρ := by
      rw [hd]
      rfl
    have heK : Kf j ⊆ d.compactSet := hdK ▸ inter_subset_left
    let e : CapacityDatum n :=
      { d with compactSet := Kf j, isCompact := hKf, subset := heK.trans d.subset }
    have hinf := (wholeSpaceCompactCapacityInfimum hn p (Or.inr h₂) ν Λ ν₁ A h₂
      (Kf j) hKf h hh b (inter_subset_left.trans ((hKU hjJ).trans hUb)) m' hm').2
    have hfinite_nonneg (d' : CapacityDatum n) :
        0 ≤ parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A d' :=
      ((parabolicCapacity_characterization hn p (Or.inr h₂) ν Λ ν₁ A d' _).mpr rfl).1.1
    have hle : m' ≤ m := calc
      m' ≤ parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A e := by
        rw [hinf]
        refine csInf_le ⟨0, ?_⟩ ⟨e, ρ, hρ, hD, hdh, rfl, rfl⟩
        rintro _ ⟨d', _, _, _, _, _, rfl⟩
        exact hfinite_nonneg d'
      _ ≤ parabolicCapacity hn p (Or.inr h₂) ν Λ ν₁ A d :=
        Internal.capacityMonoSet hn p (Or.inr h₂) ν Λ ν₁ A e d rfl rfl heK
      _ = m := hdm
    obtain ⟨ma, hma, hbound⟩ := (hgrowth j hjJ).2.2 R hR
    obtain ⟨hheight₁, hheight₂⟩ := (hheight A).2 b (K j) h a m ma hh hha hm hma
    refine ⟨m, hm, hdm ▸ hfinite_nonneg d, le_trans hsource (ENNReal.ofReal_le_ofReal hle), ?_⟩
    exact hheight₁.trans (hheight₂.trans (mul_le_mul_of_nonneg_left hbound (by positivity)))
  choose mass hm hm₀ hsource hbound using hpiece
  let m (j : {j : ℕ // 0 < j}) := if hj : j ∈ I then mass j hj else 0
  have hm_eq {j} (hj : j ∈ I) : m j = mass j hj := dif_pos hj
  refine ⟨m, fun j hj => (hm_eq hj).symm ▸ hm j hj, ?_, ?_⟩
  · let S : Set (Space n × ℝ) := euclideanBall R ×ˢ waitingStrip i
    let μ := volume.withDensity (fun z => ENNReal.ofReal (f z))
    have hμ {E : Set (Space n × ℝ)} (hE : MeasurableSet E) : μ E = sourceMass E f :=
      withDensity_apply _ hE
    have hnull : μ (tsupport f)ᶜ = 0 := by
      rw [hμ hclosed.measurableSet.compl]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem (μ := volume) hclosed.measurableSet.compl] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    have hcover : S ∩ tsupport f ⊆ ⋃ j ∈ I, Kf j := by
      intro z hz
      obtain ⟨j, hj, hjz⟩ := mem_iUnion₂.mp (hsupp hz.2)
      have hband := (hgrowth j hj).2.1 hjz
      have hnear := overlappingBandsNeighboring i (j.val : ℤ) ⟨z.2, hz.1.2, hband.2⟩
      have hjI : j ∈ I := Finset.mem_filter.mpr ⟨hj, Finset.mem_Icc.mpr hnear⟩
      exact mem_iUnion₂.mpr ⟨j, hjI, ⟨⟨hjz, subset_closure hz.1.1, mem_univ _⟩, hz.2⟩⟩
    have hS : MeasurableSet S := (Analysis.isOpen_euclideanBall R).measurableSet.prod
      measurableSet_Icc
    rw [← hμ hS, ← measure_sdiff_null (s := S) hnull, Set.sdiff_compl,
      ENNReal.ofReal_sum_of_nonneg (fun j hj => (hm_eq hj).symm ▸ hm₀ j hj)]
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le I Kf).trans ?_)
    exact Finset.sum_le_sum fun j hj => (hμ ((hK (Finset.mem_filter.mp hj).1).inter_right
      hclosed).measurableSet).trans_le ((hm_eq hj).symm ▸ hsource j hj)
  · have hcard : I.card ≤ 3 := by
      calc
        I.card ≤ (Finset.Icc (i - 1) (i + 1)).card :=
          Finset.card_le_card_of_injOn (fun j : {j : ℕ // 0 < j} => (j.val : ℤ))
            (fun _ hj => (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ heq => Subtype.ext (Int.ofNat.inj heq))
        _ = 3 := by rw [Int.card_Icc]; omega
    let L := C₂ * (h / a) ^ (1 / (p.val - 1)) * (B₀ * R ^ growthNu n p.val)
    let M := L * ((2 : ℝ) ^ δ * dyadicTime i ^ (-δ))
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hM : 0 ≤ M := by
      have hi := dyadicTime_pos i
      dsimp only [M]
      positivity
    have hjtime (j : {j : ℕ // 0 < j}) (hj : j ∈ I) :
        intrinsicTime j.val ^ (-δ) ≤ (2 : ℝ) ^ δ * dyadicTime i ^ (-δ) := by
      have htime : intrinsicTime j.val = dyadicTime (j.val : ℤ) := by
        simp [intrinsicTime, dyadicTime]
      have hstep := dyadicTime_predecessor (i + 1)
      rw [add_sub_cancel_right] at hstep
      have hbase : dyadicTime (i + 1) ≤ dyadicTime (j.val : ℤ) := by
        unfold dyadicTime
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact_mod_cast (neg_le_neg (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).2).2)
      calc
        intrinsicTime j.val ^ (-δ) ≤ dyadicTime (i + 1) ^ (-δ) := by
          rw [htime]
          exact Real.rpow_le_rpow_of_nonpos (dyadicTime_pos _) hbase (neg_nonpos.mpr hδ)
        _ = (2 : ℝ) ^ δ * dyadicTime i ^ (-δ) := by
          rw [show dyadicTime (i + 1) = dyadicTime i / 2 by linarith only [hstep]]
          rw [Real.div_rpow (dyadicTime_pos _).le (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    calc
      ∑ j ∈ I, m j ≤ ∑ _j ∈ I, M := by
        apply Finset.sum_le_sum
        intro j hj
        rw [hm_eq hj]
        refine (hbound j hj).trans ?_
        change _ ≤ L * ((2 : ℝ) ^ δ * dyadicTime i ^ (-δ))
        simpa only [L, mul_assoc] using mul_le_mul_of_nonneg_left (hjtime j hj) hL
      _ = (I.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM
      _ = _ := by dsimp [M, L]; ring

set_option linter.unusedVariables false in
/-- One structural height reduction makes the strip coefficient small enough for waiting. -/
theorem exists_waitingHeightRatio {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (C B₀ ε₀ : ℝ) (hC : 0 < C) (hB₀ : 0 < B₀) (hε₀ : 0 < ε₀) :
    ∃ A₀ : ℝ, 1 < A₀ ∧ C * B₀ * (1 / A₀) ^ (1 / (p.val - 1)) ≤ ε₀ ∧
      ∀ (A₁ a : ℝ), A₀ ≤ A₁ → 0 < a →
        let h := a / A₁; 0 < h ∧ h ≤ a ∧ C * B₀ * (h / a) ^ (1 / (p.val - 1)) ≤ ε₀ := by
  let γ : ℝ := 1 / (p.val - 1)
  have hγ : 0 < γ := one_div_pos.mpr (sub_pos.mpr ((by norm_num : (1 : ℝ) < 2).trans h₂))
  have hlim : Tendsto (fun x : ℝ => C * B₀ * x ^ (-γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hγ).const_mul (C * B₀)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε₀))
  let A₀ := max L 2
  have hA₀ : 1 < A₀ := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_right L 2)
  have hA₀pos : 0 < A₀ := zero_lt_one.trans hA₀
  have hsmall : C * B₀ * (1 / A₀) ^ γ ≤ ε₀ := by
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow]
    exact le_of_lt (hL A₀ (le_max_left L 2))
  refine ⟨A₀, hA₀, hsmall, ?_⟩
  intro A₁ a hA₁ ha
  have hA₁pos : 0 < A₁ := hA₀pos.trans_le hA₁
  dsimp only
  refine ⟨div_pos ha hA₁pos, div_le_self ha.le (hA₀.le.trans hA₁), ?_⟩
  rw [div_div_cancel_left' ha.ne', ← one_div]
  have hpow : (1 / A₁) ^ γ ≤ (1 / A₀) ^ γ :=
    Real.rpow_le_rpow (one_div_pos.mpr hA₁pos).le (one_div_le_one_div_of_le hA₀pos hA₁) hγ.le
  exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le hB₀.le)).trans hsmall

open PParabolic.Capacity.Necessity (dyadicTime) in
open PParabolic.Capacity.Internal.Necessity (growthNu growthDelta dyadicTime_pos) in
set_option linter.unusedVariables false in
/-- A single height ratio triggers waiting for every finite family of outer penalties. -/
theorem exists_outerPenaltyVanishing {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ (A₁ : ℝ), A₀ ≤ A₁ → ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (J : Finset {j : ℕ // 0 < j})
      (F Fplus : {j : ℕ // 0 < j} → Set (Space n × ℝ))
      (ψ : {j : ℕ // 0 < j} → Space n × ℝ → ℝ)
      (b : ℝ) (hb : b < 0) (a : ℝ) (ha : 0 < a),
      let h := a / A₁;
      (∀ j ∈ J, IsCompact (Fplus j) ∧ Fplus j ⊆ Set.univ ×ˢ enlargedBand (j.val : ℤ) ∧
        ∀ R : ℝ, 0 < R →
          (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b (((Fplus j) ∩ closedAperture R)) a mass ∧
            mass ≤ B₀ * R ^ (growthNu n p.val) * (intrinsicTime j.val) ^ (-(growthDelta p.val)))) →
      (∀ j ∈ J, Fplus j ⊆ {z | b < z.2}) →
      (∀ j ∈ J, IsObstacleCutoff h (F j) (Fplus j) (ψ j)) →
      ∀ (k : ℕ), 0 < k → ∀ (u f : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      (Continuous u ∧ (∀ z, u z ∈ Icc 0 h) ∧
        (@PParabolic.Coefficient.IsWeakSolutionWith n p A
          (Set.univ : Set (Space n × ℝ)) u G f) ∧
        f = obstacleReaction k (obstacleMaximum J ψ) u ∧
        tsupport f ⊆ (⋃ j ∈ J, Fplus j) ∧ (∀ z, z.2 ≤ b → u z = 0)) →
      u (0,0) = 0 ∧ ∃ s : ℝ, s < 0 ∧ tsupport f ⊆ Set.univ ×ˢ Iic s := by
  obtain ⟨C, hC, hstripGrowth⟩ := exists_penaltyStripGrowth hn p h₂ ν Λ ν₁
  obtain ⟨ε₀, _, hε₀, _, hwaiting⟩ := exists_forcedWaiting hn p h₂ ν Λ ν₁
  obtain ⟨A₀, hA₀, _, hratio⟩ := exists_waitingHeightRatio hn p h₂ C B₀ ε₀ hC hB₀ hε₀
  refine ⟨A₀, hA₀, ?_⟩
  intro A₁ hA₁ A hA J F Fplus ψ b hb a ha h hgrowth hpast hcutoff k hk u f G hsolution
  obtain ⟨hh, hha, hsmall⟩ := hratio A₁ a hA₁ ha
  have hFplus : ∀ j ∈ J, IsCompact (Fplus j) := fun j hj => (hgrowth j hj).1
  let ε := C * B₀ * (h / a) ^ (1 / (p.val - 1))
  have hε : 0 < ε :=
    mul_pos (mul_pos hC hB₀) (Real.rpow_pos_of_pos (div_pos hh ha) _)
  have hstrip (R : ℝ) (hR : 0 < R) (i : ℤ) :
      sourceMass (euclideanBall R ×ˢ waitingStrip i) f ≤
        ENNReal.ofReal (ε * R ^ (growthNu n p.val) * dyadicTime i ^ (-(growthDelta p.val))) := by
    obtain ⟨_, _, hmass, htotal⟩ := @hstripGrowth A hA B₀ hB₀ J F Fplus ψ b hb hFplus
      hpast a ha h hh hha k hk u f G hgrowth hcutoff hsolution i R hR
    exact hmass.trans (ENNReal.ofReal_le_ofReal htotal)
  obtain ⟨huc, hu, hw, hf, hsupp, hub⟩ := hsolution
  let U := ⋃ j ∈ J, Fplus j
  have hU : IsCompact U := J.finite_toSet.isCompact_biUnion hFplus
  have hcompact : HasCompactSupport f := hU.of_isClosed_subset isClosed_closure hsupp
  have hgap : ∃ s : ℝ, s < 0 ∧ tsupport f ⊆ univ ×ˢ Iic s := by
    rcases U.eq_empty_or_nonempty with hUempty | hUne
    · have hsempty : tsupport f ⊆ ∅ := hsupp.trans hUempty.le
      exact ⟨b, hb, hsempty.trans (empty_subset _)⟩
    · obtain ⟨zmax, hzmax, hmax⟩ := hU.exists_isMaxOn hUne continuous_snd.continuousOn
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hzmax
      have hband := ((hgrowth j hj).2.1 hzj).2
      rw [enlargedBand_eq] at hband
      have hneg : zmax.2 < 0 :=
        hband.2.trans_lt (by linarith only [dyadicTime_pos (j.val : ℤ)])
      exact ⟨zmax.2, hneg, fun z hz => ⟨mem_univ _, hmax (hsupp hz)⟩⟩
  have hpre : ∀ᵐ z ∂volume.restrict (univ ×ˢ Iio b), u z = 0 ∧ f z = 0 := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Iio)] with z hz
    have hzb : z.2 ≤ b := (mem_Iio.mp hz.2).le
    refine ⟨hub z hzb, image_eq_zero_of_notMem_tsupport ?_⟩
    intro hzf
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (hsupp hzf)
    exact (not_lt_of_ge hzb) (hpast j hj hzj)
  have hunonneg : ∀ᵐ z ∂volume.restrict (univ : Set (Space n × ℝ)), 0 ≤ u z :=
    Eventually.of_forall fun z => (hu z).1
  have hubound : MemLp u ∞ (volume.restrict (univ : Set (Space n × ℝ))) :=
    memLp_top_of_bound huc.aestronglyMeasurable h
      (Eventually.of_forall fun z => (Real.norm_of_nonneg (hu z).1).trans_le (hu z).2)
  have hfnonneg : ∀ᵐ z ∂volume.restrict (univ : Set (Space n × ℝ)), 0 ≤ f z := by
    rw [hf]
    exact Eventually.of_forall fun z => mul_nonneg (Nat.cast_nonneg k) (le_max_right _ _)
  obtain ⟨v, hvrep, hvc, _, _, hterminal⟩ :=
    @hwaiting A hA u f G b ε hε hw hunonneg hubound hfnonneg hcompact hpre hstrip hsmall
  have hae : u =ᵐ[volume.restrict (univ : Set (Space n × ℝ))] v := by
    rw [Measure.restrict_univ]
    exact hvrep.1.symm
  have hsame : EqOn u v univ :=
    Measure.eqOn_open_of_ae_eq hae isOpen_univ huc.continuousOn hvc.continuousOn
  exact ⟨(hsame (mem_univ (0, 0))).trans (hterminal hgap), hgap⟩

open PParabolic.Capacity.Internal.Necessity (growthNu growthDelta) in
set_option linter.unusedVariables false in
/-- The exhausted outer potential vanishes at the origin and reaches the cutoff height on each plateau. -/
theorem exists_outerBalayageZero {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ (A₁ : ℝ), A₀ ≤ A₁ → ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (J : Finset {j : ℕ // 0 < j})
      (F Fplus : {j : ℕ // 0 < j} → Set (Space n × ℝ))
      (ψ : {j : ℕ // 0 < j} → Space n × ℝ → ℝ)
      (b : ℝ) (hb : b < 0) (a : ℝ) (ha : 0 < a),
      let h := a / A₁;
      (∀ j ∈ J, IsCompact (Fplus j) ∧ Fplus j ⊆ Set.univ ×ˢ enlargedBand (j.val : ℤ) ∧
        ∀ R : ℝ, 0 < R →
          (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b (((Fplus j) ∩ closedAperture R)) a mass ∧
            mass ≤ B₀ * R ^ (growthNu n p.val) * (intrinsicTime j.val) ^ (-(growthDelta p.val)))) →
      (∀ j ∈ J, Fplus j ⊆ {z | b < z.2}) →
      (∀ j ∈ J, IsObstacleCutoff h (F j) (Fplus j) (ψ j)) →
      ∃ V : Space n × ℝ → ℝ, IsWholeSpaceObstaclePotential p A b (obstacleMaximum J ψ) V ∧
        ContinuousOn V {z | b < z.2} ∧ V (0,0) = 0 ∧ (∀ z, V z ∈ Icc 0 h) ∧
        (∀ j ∈ J, ∀ z, ψ j z = h → V z = h) ∧ ∀ j ∈ J, ∃ U : Set (Space n × ℝ), IsOpen U ∧ F j ⊆ U ∧ ∀ z ∈ U, V z = h := by
  obtain ⟨A₀, hA₀, hvanishing⟩ := exists_outerPenaltyVanishing hn p h₂ ν Λ ν₁ B₀ hB₀
  refine ⟨A₀, hA₀, ?_⟩
  intro A₁ hA₁ A hA J F Fplus ψ b hb a ha h hgrowth hpast hcutoff
  have hh : 0 < h := div_pos ha (zero_lt_one.trans (hA₀.trans_le hA₁))
  obtain ⟨hc, hB, hsupp⟩ := obstacle_maximum_data J Fplus ψ hh.le fun j hj =>
    ⟨(hcutoff j hj).1.continuous, (hcutoff j hj).2.1, (hcutoff j hj).2.2.1⟩
  have hcompact : IsCompact (⋃ j ∈ J, Fplus j) :=
    Finset.isCompact_biUnion J (fun j hj => (hgrowth j hj).1)
  obtain ⟨u, f, G, hsol, _, V, hpotential, hcont, hmajor, hlim, _⟩ :=
    obstaclePenaltiesWithLimit hn p h₂ ν Λ ν₁ A (obstacleMaximum J ψ) (⋃ j ∈ J, Fplus j)
      b hb h hh hcompact (iUnion₂_subset hpast) hc hB hsupp
  have hzero (k : Internal.PositiveIndex) : u k.val (0, 0) = 0 :=
    (@hvanishing A₁ hA₁ A hA J F Fplus ψ b hb a ha hgrowth hpast hcutoff
      k.val k.property (u k.val) (f k.val) (G k.val) (hsol k.val k.property)).1
  have horigin : V (0, 0) = 0 :=
    tendsto_nhds_unique (hlim (0, 0) hb)
      (tendsto_const_nhds.congr fun k => (hzero k).symm)
  have hbound (z : Space n × ℝ) : V z ∈ Icc 0 h := by
    by_cases hz : b < z.2
    · exact isClosed_Icc.mem_of_tendsto (hlim z hz)
        (Eventually.of_forall fun k => (hsol k.val k.property).2.1 z)
    · rw [hpotential.1 z (le_of_not_gt hz)]
      exact ⟨le_rfl, hh.le⟩
  have hcontact (j) (hj : j ∈ J) (z) (hz : ψ j z = h) : V z = h := by
    have hle : ψ j z ≤ obstacleMaximum J ψ z :=
      (Finset.le_fold_max (s := J) (b := 0) (f := fun i => ψ i z) (ψ j z)).2
        (Or.inr ⟨j, hj, le_rfl⟩)
    exact le_antisymm (hbound z).2 (hz ▸ hle.trans (hmajor z))
  refine ⟨V, hpotential, hcont, horigin, hbound, hcontact, ?_⟩
  intro j hj
  obtain ⟨U, hU, hFU, hψU⟩ := (hcutoff j hj).2.2.2
  exact ⟨U, hU, hFU, fun z hz => hcontact j hj z (hψU z hz)⟩

open PParabolic.Capacity.Internal.Necessity (growthNu growthDelta) in
set_option linter.unusedVariables false in
/-- One height ratio gives vanishing at the origin and contact near every selected remainder. -/
theorem exists_remainderWaiting {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ (A₁ : ℝ), A₀ ≤ A₁ → ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (J : Finset {j : ℕ // 0 < j})
      (F Fplus : {j : ℕ // 0 < j} → Set (Space n × ℝ))
      (ψ : {j : ℕ // 0 < j} → Space n × ℝ → ℝ)
      (b : ℝ) (hb : b < 0) (a : ℝ) (ha : 0 < a),
      let h := a / A₁;
      (∀ j ∈ J, IsCompact (Fplus j) ∧ Fplus j ⊆ Set.univ ×ˢ enlargedBand (j.val : ℤ) ∧
        ∀ R : ℝ, 0 < R →
          (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b (((Fplus j) ∩ closedAperture R)) a mass ∧
            mass ≤ B₀ * R ^ (growthNu n p.val) * (intrinsicTime j.val) ^ (-(growthDelta p.val)))) →
      (∀ j ∈ J, Fplus j ⊆ {z | b < z.2}) →
      (∀ j ∈ J, IsObstacleCutoff h (F j) (Fplus j) (ψ j)) →
      ∃ V : Space n × ℝ → ℝ, IsWholeSpaceObstaclePotential p A b (obstacleMaximum J ψ) V ∧
        V (0,0) = 0 ∧ (∀ z, V z ∈ Icc 0 h) ∧
        ∀ j ∈ J, ∃ U : Set (Space n × ℝ), IsOpen U ∧ F j ⊆ U ∧ ∀ z ∈ U, V z = h := by
  obtain ⟨A₀, hA₀, hbalayage⟩ := exists_outerBalayageZero hn p h₂ ν Λ ν₁ B₀ hB₀
  refine ⟨A₀, hA₀, ?_⟩
  intro A₁ hA₁ A hA J F Fplus ψ b hb a ha h hgrowth hpast hcutoff
  obtain ⟨V, hpotential, _, hzero, hbound, _, hcontact⟩ :=
    @hbalayage A₁ hA₁ A hA J F Fplus ψ b hb a ha hgrowth hpast hcutoff
  exact ⟨V, hpotential, hzero, hbound, hcontact⟩

private theorem exists_obstacle_cutoff {K Kplus : Set (Space n × ℝ)} {h : ℝ}
    (hh : 0 ≤ h) (hK : IsCompact K) (hsub : K ⊆ interior Kplus) :
    ∃ ψ, IsObstacleCutoff h K Kplus ψ := by
  obtain ⟨χ, hχ, _, hs, hbound, hone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff hK isOpen_interior hsub
  obtain ⟨U, hU, hKU, hUone⟩ := mem_nhdsSet_iff_exists.mp hone
  refine ⟨fun z => h * χ z, contDiff_const.mul hχ, fun z => ⟨?_, ?_⟩,
    tsupport_mul_subset_right.trans (hs.trans interior_subset), U, hU, hKU, ?_⟩
  · exact mul_nonneg hh (hbound z).1
  · exact (mul_le_mul_of_nonneg_left (hbound z).2 hh).trans_eq (mul_one h)
  · intro z hz
    change h * χ z = h
    rw [hUone hz, mul_one]

open PParabolic.Capacity.Internal.Necessity (growthNu growthDelta) in
set_option linter.unusedVariables false in
/-- Fix both cutoff families at the common height before choosing any finite maximum. -/
theorem exists_fixedUpperObstacles {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ (A₁ : ℝ), A₀ ≤ A₁ → ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : b < 0) (I : Set {j : ℕ // 0 < j})
      (F Fplus K Kplus : {j : ℕ // 0 < j} → Set (Space n × ℝ)),
      let h := a / A₁;
      (∀ j ∈ I, IsCompact (F j) ∧ IsCompact (K j) ∧ IsCompact (Fplus j) ∧
        IsCompact (Kplus j) ∧ F j ⊆ interior (Fplus j) ∧ K j ⊆ interior (Kplus j) ∧
        Fplus j ∪ Kplus j ⊆ {z | b < z.2} ∧ Fplus j ⊆ Set.univ ×ˢ enlargedBand (j.val : ℤ) ∧
        ∀ R : ℝ, 0 < R →
          (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b (((Fplus j) ∩ closedAperture R)) a mass ∧
            mass ≤ B₀ * R ^ (growthNu n p.val) * (intrinsicTime j.val) ^ (-(growthDelta p.val)))) →
      ∃ (ψ θ : {j : ℕ // 0 < j} → Space n × ℝ → ℝ),
        (∀ j ∈ I, IsObstacleCutoff h (F j) (Fplus j) (ψ j) ∧
          IsObstacleCutoff h (K j) (Kplus j) (θ j)) ∧
        ∀ (J : Finset {j : ℕ // 0 < j}), (↑J : Set {j : ℕ // 0 < j}) ⊆ I →
          ∃ (V U : Space n × ℝ → ℝ),
            IsWholeSpaceObstaclePotential p A b (obstacleMaximum J ψ) V ∧
            IsWholeSpaceObstaclePotential p A b (obstacleMaximum J (fun j z => max (ψ j z) (θ j z))) U ∧
            V (0,0) = 0 := by
  classical
  obtain ⟨A₀, hA₀, hwaiting⟩ := exists_remainderWaiting hn p h₂ ν Λ ν₁ B₀ hB₀
  refine ⟨A₀, hA₀, ?_⟩
  intro A₁ hA₁ A hA a ha b hb I F Fplus K Kplus h hfamily
  have hh : 0 < h := div_pos ha (zero_lt_one.trans (hA₀.trans_le hA₁))
  have hcutoffs (j : {j : ℕ // 0 < j}) :
      ∃ ψ θ : Space n × ℝ → ℝ, j ∈ I →
        IsObstacleCutoff h (F j) (Fplus j) ψ ∧ IsObstacleCutoff h (K j) (Kplus j) θ := by
    by_cases hj : j ∈ I
    · obtain ⟨hF, hK, _, _, hFsub, hKsub, _⟩ := hfamily j hj
      obtain ⟨ψ, hψ⟩ := exists_obstacle_cutoff hh.le hF hFsub
      obtain ⟨θ, hθ⟩ := exists_obstacle_cutoff hh.le hK hKsub
      exact ⟨ψ, θ, fun _ => ⟨hψ, hθ⟩⟩
    · exact ⟨0, 0, fun hmem => (hj hmem).elim⟩
  choose ψ θ hcutoffs using hcutoffs
  refine ⟨ψ, θ, hcutoffs, ?_⟩
  intro J hJI
  have hpast (j) (hj : j ∈ J) : Fplus j ∪ Kplus j ⊆ {z | b < z.2} := by
    obtain ⟨_, _, _, _, _, _, ht, _, _⟩ := hfamily j (hJI hj)
    exact ht
  obtain ⟨V, hV, hVzero, _, _⟩ :=
    @hwaiting A₁ hA₁ A hA J F Fplus ψ b hb a ha
      (fun j hj => by
        obtain ⟨_, _, hc, _, _, _, _, hband, hmass⟩ := hfamily j (hJI hj)
        exact ⟨hc, hband, hmass⟩)
      (fun j hj => subset_union_left.trans (hpast j hj))
      (fun j hj => (hcutoffs j (hJI hj)).1)
  let ξ (j : {j : ℕ // 0 < j}) (z : Space n × ℝ) := max (ψ j z) (θ j z)
  let S (j : {j : ℕ // 0 < j}) := Fplus j ∪ Kplus j
  have hS (j) (hj : j ∈ J) : IsCompact (S j) := by
    obtain ⟨_, _, hF, hK, _⟩ := hfamily j (hJI hj)
    exact hF.union hK
  have hξ (j) (hj : j ∈ J) :
      Continuous (ξ j) ∧ (∀ z, ξ j z ∈ Icc 0 h) ∧ tsupport (ξ j) ⊆ S j := by
    obtain ⟨⟨hcψ, hbψ, hsψ, _⟩, ⟨hcθ, hbθ, hsθ, _⟩⟩ := hcutoffs j (hJI hj)
    refine ⟨hcψ.continuous.max hcθ.continuous, fun z =>
      ⟨(hbψ z).1.trans (le_max_left _ _), max_le (hbψ z).2 (hbθ z).2⟩, ?_⟩
    exact (closure_minimal
      ((Function.support_max (ψ j) (θ j)).trans (union_subset_union subset_closure subset_closure))
      (isClosed_closure.union isClosed_closure)).trans (union_subset_union hsψ hsθ)
  obtain ⟨hc, hbound, hsupp⟩ := obstacle_maximum_data J S ξ hh.le hξ
  obtain ⟨_, _, _, _, _, U, hU, _⟩ :=
    obstaclePenaltiesWithLimit hn p h₂ ν Λ ν₁ A (obstacleMaximum J ξ) (⋃ j ∈ J, S j)
      b hb h hh (Finset.isCompact_biUnion J hS) (iUnion₂_subset hpast) hc hbound hsupp
  exact ⟨V, U, hV, hU, hVzero⟩

open PParabolic.Capacity.Necessity (dyadicTime) in
set_option linter.unusedVariables false in
/-- Bound the cost of restoring one inner cutoff in the fixed background of
`thm:upper-main`, including every outer cutoff. -/
theorem exists_singleInnerAdditionBound {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (Cstar : ℝ) (hCstar : 0 < Cstar) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b : ℝ) (hb : b < 0)
      (h : ℝ) (hh : 0 < h) (J : Finset {j : ℕ // 0 < j}) (bInc : {j : ℕ // 0 < j} → ℝ)
      (F Fplus K Kplus : {j : ℕ // 0 < j} → Set (Space n × ℝ))
      (ψ θ : {j : ℕ // 0 < j} → Space n × ℝ → ℝ),
      (∀ j ∈ J, IsCompact (Fplus j) ∧ IsCompact (Kplus j) ∧
        Fplus j ∪ Kplus j ⊆ {z | b < z.2} ∧ IsObstacleCutoff h (F j) (Fplus j) (ψ j) ∧
        IsObstacleCutoff h (K j) (Kplus j) (θ j)) →
      (∀ j ∈ J, ∃ (hb : 0 < bInc j),
        (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b ((Kplus j)) h mass ∧
          mass ≤ 2 * Cstar * bInc j * intrinsicRadius p j.val (bInc j) hb ^ n) ∧
        Kplus j ⊆ euclideanBall (2 * intrinsicRadius p j.val (bInc j) hb) ×ˢ
          enlargedBand (j.val : ℤ)) →
      ∀ j ∈ J, ∃ (U₀ U₁ : Space n × ℝ → ℝ),
        IsWholeSpaceObstaclePotential p A b (fun z =>
          max (obstacleMaximum J ψ z) (obstacleMaximum (J.filter (fun i => i.val < j.val)) θ z)) U₀ ∧
        IsWholeSpaceObstaclePotential p A b (fun z =>
          max (obstacleMaximum J ψ z) (obstacleMaximum (J.filter (fun i => i.val ≤ j.val)) θ z)) U₁ ∧
        0 ≤ U₁ (0,0) - U₀ (0,0) ∧ U₁ (0,0) - U₀ (0,0) ≤ C * bInc j := by
  classical
  obtain ⟨Crem, hCrem, hrem⟩ := removal hn p (Or.inr h₂) h₂ ν Λ ν₁
  let ell : ℝ := (n : ℝ) * (p.val - 2) + p.val
  have hp : 0 < p.val := p.pos
  have hell : 0 < ell := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h₂.le)) hp
  let q := p.val / ell
  let η := -(n : ℝ) / ell
  have hq : 0 < q := div_pos hp hell
  have hbudget : 0 < 2 * Cstar := mul_pos (by norm_num) hCstar
  refine ⟨Crem * (2 * Cstar) ^ q, mul_pos hCrem (Real.rpow_pos_of_pos hbudget q), ?_⟩
  intro A hA b hb h hh J bInc F Fplus K Kplus ψ θ hfamily hmassFamily j hj
  obtain ⟨hbj, ⟨m, hm, hm_le⟩, hband⟩ := hmassFamily j hj
  let r := intrinsicRadius p j.val (bInc j) hbj
  let s := intrinsicTime j.val
  obtain ⟨hs, hr, _⟩ := Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val (bInc j) hbj
  change 0 < s at hs
  change 0 < r at hr
  have hstop : Kplus j ⊆ {z | z.2 ≤ -s} := by
    have htime : intrinsicTime j.val = dyadicTime (j.val : ℤ) := by
      simp [intrinsicTime, dyadicTime]
    intro z hz
    have hz' := (hband hz).2
    rw [enlargedBand_eq, ← htime] at hz'
    change z.2 ≤ -s
    have hend : z.2 ≤ -3 * s / 2 := hz'.2
    linarith only [hend, hs]
  let I := J.filter (fun i => i.val < j.val)
  let ξ (z : Space n × ℝ) := max (obstacleMaximum J ψ z) (obstacleMaximum I θ z)
  let S := (⋃ i ∈ J, Fplus i) ∪ ⋃ i ∈ J, Kplus i
  have hS : IsCompact S := (Finset.isCompact_biUnion J (fun i hi => (hfamily i hi).1)).union
    (Finset.isCompact_biUnion J (fun i hi => (hfamily i hi).2.1))
  have hSb : S ⊆ {z | b < z.2} := union_subset
    (iUnion₂_subset fun i hi => subset_union_left.trans (hfamily i hi).2.2.1)
    (iUnion₂_subset fun i hi => subset_union_right.trans (hfamily i hi).2.2.1)
  have hKS : Kplus j ⊆ S := fun _ hz => Or.inr (mem_iUnion₂.mpr ⟨j, hj, hz⟩)
  obtain ⟨_, hK, _, _, hθc, hθB, hθK, _⟩ := hfamily j hj
  obtain ⟨hc₁, hB₁, hs₁⟩ := obstacle_maximum_data J Fplus ψ hh.le (fun i hi => by
    obtain ⟨hc, hB, hs, _⟩ := (hfamily i hi).2.2.2.1
    exact ⟨hc.continuous, hB, hs⟩)
  obtain ⟨hc₂, hB₂, hs₂⟩ := obstacle_maximum_data I Kplus θ hh.le (fun i hi => by
    obtain ⟨hc, hB, hs, _⟩ := (hfamily i (Finset.mem_filter.mp hi).1).2.2.2.2
    exact ⟨hc.continuous, hB, hs⟩)
  have hξc : Continuous ξ := hc₁.max hc₂
  have hξB (z) : ξ z ∈ Icc 0 h :=
    ⟨(hB₁ z).1.trans (le_max_left _ _), max_le (hB₁ z).2 (hB₂ z).2⟩
  have hinner : (⋃ i ∈ I, Kplus i) ⊆ ⋃ i ∈ J, Kplus i := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨i, (Finset.mem_filter.mp hi).1, hzi⟩
  have hξS : tsupport ξ ⊆ S :=
    (closure_minimal
      ((Function.support_max (obstacleMaximum J ψ) (obstacleMaximum I θ)).trans
        (union_subset_union subset_closure subset_closure))
      (isClosed_closure.union isClosed_closure)).trans (union_subset_union hs₁ (hs₂.trans hinner))
  -- Use one reference whose continuation contains the full background and the new cutoff.
  obtain ⟨R₀, hR₀⟩ := hS.bddAbove_image
    (Analysis.continuous_spatialLength.comp continuous_fst).continuousOn
  obtain ⟨T₀, hT₀⟩ := hS.bddAbove_image continuous_snd.continuousOn
  let R := max R₀ 0 + 1
  let T := max T₀ 0 + 1
  have hR : 0 < R := (le_max_right R₀ 0).trans_lt (lt_add_one _)
  have hT : b < T := hb.trans ((le_max_right T₀ 0).trans_lt (lt_add_one _))
  let Q := exhaustionCylinder n R b T hR hT
  have hSQ : S ⊆ cylinder Q := fun z hz =>
    ⟨(hR₀ ⟨z, hz, rfl⟩).trans_lt ((le_max_left R₀ 0).trans_lt (lt_add_one _)),
      hSb hz, (hT₀ ⟨z, hz, rfl⟩).trans_lt ((le_max_left T₀ 0).trans_lt (lt_add_one _))⟩
  let d : CapacityDatum n := ⟨Q, h, Kplus j, hh, hK, hKS.trans hSQ⟩
  have hScont : S ⊆ continuation d.domain d.bottom :=
    fun z hz => ⟨(hSQ hz).1, (hSQ hz).2.1⟩
  let old : ObstacleDatum d.domain d.bottom :=
    ⟨ξ, fun z => (hξB z).1, ⟨h, by rintro _ ⟨z, rfl⟩; exact (hξB z).2⟩,
      hS.of_isClosed_subset isClosed_closure hξS, hξS.trans hScont⟩
  let added : ObstacleDatum d.domain d.bottom :=
    ⟨θ j, fun z => (hθB z).1, ⟨h, by rintro _ ⟨z, rfl⟩; exact (hθB z).2⟩,
      hK.of_isClosed_subset isClosed_closure hθK, hθK.trans (hKS.trans hScont)⟩
  let new := maxReferenceObstacle old added
  obtain ⟨_, _, _, _, _, U₀, hU₀, _⟩ :=
    obstaclePenaltiesWithLimit hn p h₂ ν Λ ν₁ A ξ S b hb h hh hS hSb hξc hξB hξS
  have hnewB (z) : new.function z ∈ Icc 0 h :=
    ⟨new.nonneg z, max_le (hξB z).2 (hθB z).2⟩
  have hnewPast : tsupport new.function ⊆ {z | b < z.2} :=
    fun _ hz => (new.support_subset hz).2
  obtain ⟨_, _, _, _, _, U₁, hU₁, _⟩ :=
    obstaclePenaltiesWithLimit hn p h₂ ν Λ ν₁ A new.function (tsupport new.function)
      b hb h hh new.compactSupport hnewPast (hξc.max hθc.continuous) hnewB subset_rfl
  have hnew : new.function = fun z =>
      max (obstacleMaximum J ψ z) (obstacleMaximum (J.filter (fun i => i.val ≤ j.val)) θ z) := by
    have hfilter : J.filter (fun i => i.val ≤ j.val) = insert j I := by
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hij⟩
        rcases lt_or_eq_of_le hij with hlt | heq
        · exact Or.inr ⟨hi, hlt⟩
        · exact Or.inl (Subtype.ext heq)
      · rintro (rfl | ⟨hi, hij⟩)
        · exact ⟨hj, le_rfl⟩
        · exact ⟨hi, hij.le⟩
    have hjI : j ∉ I := fun hi => (lt_irrefl _) (Finset.mem_filter.mp hi).2
    funext z
    rw [hfilter]
    have hfold : obstacleMaximum (insert j I) θ z = max (θ j z) (obstacleMaximum I θ z) :=
      Finset.fold_insert hjI
    rw [hfold]
    change max (max (obstacleMaximum J ψ z) (obstacleMaximum I θ z)) (θ j z) = _
    ac_rfl
  have hU₁' := hU₁
  rw [hnew] at hU₁'
  refine ⟨U₀, U₁, hU₀, hU₁', ?_⟩
  -- The whole-space clause of removal uses the given stabilized mass at bottom b.
  let origin : {z : Space n × ℝ // b < z.2} := ⟨(0,0), hb⟩
  have hwait := (((@hrem A hA).2 d old added hξc hθc.continuous
    (fun z => (hξB z).2) (fun z => (hθB z).2) hθK (-s) hstop).2 m hm).1
      origin (neg_lt_zero.mpr hs)
  obtain ⟨_, _, _, _, _, hval₀⟩ := hU₀
  obtain ⟨_, _, _, _, _, hval₁⟩ := hU₁
  have heq₀ := congrArg EReal.toReal (hval₀ origin)
  have heq₁ := congrArg EReal.toReal (hval₁ origin)
  rw [EReal.toReal_coe] at heq₀ heq₁
  change U₀ (0,0) = _ at heq₀
  change U₁ (0,0) = _ at heq₁
  rw [heq₀, heq₁]
  refine ⟨hwait.1, ?_⟩
  have hwait_le := hwait.2.trans (min_le_right _ _)
  change _ ≤ Crem * m ^ q * ((0 : ℝ) - -s) ^ η at hwait_le
  rw [zero_sub, neg_neg] at hwait_le
  obtain ⟨_, e, _, _, _, _, he⟩ := hm.exists
  have hm_nonneg : 0 ≤ m := he.1
  have hscale : (bInc j * r ^ n) ^ q * s ^ η = bInc j :=
    (Boundary.Internal.Necessity.restoration_source_radius_power_identities n j.val p h₂
      (bInc j) hbj).2
  refine hwait_le.trans ?_
  calc
    Crem * m ^ q * s ^ η ≤ Crem * ((2 * Cstar) * (bInc j * r ^ n)) ^ q * s ^ η :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_nonneg
          (by simpa only [mul_assoc] using hm_le) hq.le) hCrem.le)
        (Real.rpow_nonneg hs.le _)
    _ = (Crem * (2 * Cstar) ^ q) * ((bInc j * r ^ n) ^ q * s ^ η) := by
      rw [Real.mul_rpow hbudget.le (mul_nonneg hbj.le (pow_nonneg hr.le _))]
      ring
    _ = Crem * (2 * Cstar) ^ q * bInc j := by rw [hscale]

/-- Membership in the interval of positive indices is equivalent to the two endpoint inequalities. -/
theorem mem_positiveInterval_iff {N j : {i : ℕ // 0 < i}} {m : ℕ} :
    j ∈ positiveInterval N m ↔ N.val ≤ j.val ∧ j.val ≤ m := by
  classical
  constructor
  · intro hj
    unfold positiveInterval at hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Icc.mp i.property
  · intro hj
    unfold positiveInterval
    let i : Finset.Icc N.val m := ⟨j.val, Finset.mem_Icc.mpr hj⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_attach _ i, Subtype.ext rfl⟩

/-- A whole-space obstacle has at most one potential with the prescribed initial time. -/
theorem wholeSpaceObstaclePotential_unique {p : Exponent} {A : StructureOperator n}
    {b : ℝ} {ξ V W : Space n × ℝ → ℝ}
    (hV : IsWholeSpaceObstaclePotential p A b ξ V)
    (hW : IsWholeSpaceObstaclePotential p A b ξ W) : V = W := by
  funext z
  by_cases hz : b < z.2
  · obtain ⟨_, _, _, _, hVvalue⟩ := hV.2
    obtain ⟨_, _, _, _, hWvalue⟩ := hW.2
    simpa only [EReal.toReal_coe] using
      congrArg EReal.toReal ((hVvalue ⟨z, hz⟩).trans (hWvalue ⟨z, hz⟩).symm)
  · exact (hV.1 z (le_of_not_gt hz)).trans (hW.1 z (le_of_not_gt hz)).symm

private theorem obstacle_maximum_pairwise_max {ι : Type*} (J : Finset ι)
    (ψ θ : ι → Space n × ℝ → ℝ) :
    (fun z => max (obstacleMaximum J ψ z) (obstacleMaximum J θ z)) =
      obstacleMaximum J (fun j z => max (ψ j z) (θ j z)) := by
  funext z
  have hfold (ξ : ι → Space n × ℝ → ℝ) (c : ℝ) :
      obstacleMaximum J ξ z ≤ c ↔ 0 ≤ c ∧ ∀ j ∈ J, ξ j z ≤ c :=
    Finset.fold_max_le c
  have hupper (c : ℝ) :
      max (obstacleMaximum J ψ z) (obstacleMaximum J θ z) ≤ c ↔
        obstacleMaximum J (fun j z => max (ψ j z) (θ j z)) z ≤ c := by
    simp only [max_le_iff, hfold]
    constructor
    · rintro ⟨⟨h0, hψ⟩, _, hθ⟩
      exact ⟨h0, fun j hj => ⟨hψ j hj, hθ j hj⟩⟩
    · rintro ⟨h0, hboth⟩
      exact ⟨⟨h0, fun j hj => (hboth j hj).1⟩, h0, fun j hj => (hboth j hj).2⟩
  exact le_antisymm ((hupper _).2 le_rfl) ((hupper _).1 le_rfl)

open PParabolic.Capacity.Internal.Necessity (growthNu growthDelta) in
set_option linter.unusedVariables false in
/-- Restore the fixed inner cutoffs in order, starting with the vanishing outer potential. -/
theorem exists_restoreCoreTelescope {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (h₂ : 2 < p.val)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (B₀ : ℝ) (hB₀ : 0 < B₀)
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) :
    ∃ (A₀ : ℝ) (C : ℝ), 1 < A₀ ∧ 0 < C ∧ ∀ (A₁ : ℝ), A₀ ≤ A₁ →
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (b : ℝ) (hb : b < 0) (a : ℝ) (ha : 0 < a) (N : {j : ℕ // 0 < j})
      (m : ℕ) (hNm : N.val ≤ m) (bInc : {j : ℕ // 0 < j} → ℝ)
      (F Fplus K Kplus : {j : ℕ // 0 < j} → Set (Space n × ℝ))
      (ψ θ : {j : ℕ // 0 < j} → Space n × ℝ → ℝ) (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ),
      let h := a / A₁;
      let J := positiveInterval N m;
      (∀ j ∈ J, intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j <
        bInc j ∧ bInc j < a) →
      (∀ j ∈ J, IsCompact (Fplus j) ∧ Fplus j ⊆ Set.univ ×ˢ enlargedBand (j.val : ℤ) ∧
        ∀ R : ℝ, 0 < R →
          (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b (((Fplus j) ∩ closedAperture R)) a mass ∧
            mass ≤ B₀ * R ^ (growthNu n p.val) * (intrinsicTime j.val) ^ (-(growthDelta p.val)))) →
      (∀ j ∈ J, IsCompact (Fplus j) ∧ IsCompact (Kplus j) ∧
        Fplus j ∪ Kplus j ⊆ {z | b < z.2} ∧ IsObstacleCutoff h (F j) (Fplus j) (ψ j) ∧
        IsObstacleCutoff h (K j) (Kplus j) (θ j)) →
      (∀ j ∈ J, ∃ (hb : 0 < bInc j),
        (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b ((Kplus j)) h mass ∧
          mass ≤ 2 * Cstar * bInc j * intrinsicRadius p j.val (bInc j) hb ^ n) ∧
        Kplus j ⊆ euclideanBall (2 * intrinsicRadius p j.val (bInc j) hb) ×ˢ
          enlargedBand (j.val : ℤ)) →
      ∃ (V U : Space n × ℝ → ℝ) (Uprev Unext : {j : ℕ // 0 < j} → Space n × ℝ → ℝ),
        IsWholeSpaceObstaclePotential p A b (obstacleMaximum J ψ) V ∧ V (0,0) = 0 ∧
        IsWholeSpaceObstaclePotential p A b (obstacleMaximum J (fun j z => max (ψ j z) (θ j z))) U ∧
        (∀ j ∈ J, IsWholeSpaceObstaclePotential p A b (fun z =>
          max (obstacleMaximum J ψ z) (obstacleMaximum (J.filter (fun i => i.val < j.val)) θ z)) (Uprev j) ∧
          IsWholeSpaceObstaclePotential p A b (fun z =>
            max (obstacleMaximum J ψ z) (obstacleMaximum (J.filter (fun i => i.val ≤ j.val)) θ z)) (Unext j)) ∧
        Uprev N = V ∧ Unext ⟨m, N.property.trans_le hNm⟩ = U ∧
        U (0,0) = V (0,0) + (∑ j ∈ J, (Unext j (0,0) - Uprev j (0,0))) ∧
        U (0,0) ≤ C * (∑ j ∈ J, bInc j) := by
  classical
  obtain ⟨A₀, hA₀, hwaiting⟩ := exists_remainderWaiting hn p h₂ ν Λ ν₁ B₀ hB₀
  obtain ⟨C, hCpos, haddition⟩ := exists_singleInnerAdditionBound hn p h₂ ν Λ ν₁ Cstar hC
  refine ⟨A₀, C, hA₀, hCpos, ?_⟩
  intro A₁ hA₁ A hA b hb a ha N m hNm bInc F Fplus K Kplus ψ θ Θ hΘ h J
    _ hgrowth hcutoffs hmass
  have hh : 0 < h := div_pos ha (zero_lt_one.trans (hA₀.trans_le hA₁))
  obtain ⟨V, hV, hVzero, _, _⟩ :=
    @hwaiting A₁ hA₁ A hA J F Fplus ψ b hb a ha hgrowth
      (fun j hj => subset_union_left.trans (hcutoffs j hj).2.2.1)
      (fun j hj => (hcutoffs j hj).2.2.2.1)
  choose! Uprev Unext hsteps using
    (@haddition A hA b hb h hh J bInc F Fplus K Kplus ψ θ hcutoffs hmass)
  have hmem {j : {i : ℕ // 0 < i}} : j ∈ J ↔ N.val ≤ j.val ∧ j.val ≤ m :=
    mem_positiveInterval_iff
  let M : {i : ℕ // 0 < i} := ⟨m, N.property.trans_le hNm⟩
  have hN : N ∈ J := hmem.mpr ⟨le_rfl, hNm⟩
  have hM : M ∈ J := hmem.mpr ⟨hNm, le_rfl⟩
  have hfirstFilter : J.filter (fun i => i.val < N.val) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hiJ, hiN⟩ := Finset.mem_filter.mp hi
    exact (not_lt_of_ge (hmem.mp hiJ).1) hiN
  have hfirstObstacle :
      (fun z => max (obstacleMaximum J ψ z)
        (obstacleMaximum (J.filter (fun i => i.val < N.val)) θ z)) =
        obstacleMaximum J ψ := by
    funext z
    rw [hfirstFilter]
    have hnonneg : 0 ≤ obstacleMaximum J ψ z :=
      (Finset.le_fold_max 0).2 (Or.inl le_rfl)
    rw [show obstacleMaximum ∅ θ z = 0 from Finset.fold_empty]
    exact max_eq_left hnonneg
  have hfirst : Uprev N = V :=
    wholeSpaceObstaclePotential_unique (hfirstObstacle ▸ (hsteps N hN).1) hV
  have hlastFilter : J.filter (fun i => i.val ≤ M.val) = J :=
    Finset.filter_eq_self.mpr fun i hi => (hmem.mp hi).2
  have hU : IsWholeSpaceObstaclePotential p A b
      (obstacleMaximum J (fun j z => max (ψ j z) (θ j z))) (Unext M) := by
    have hlast := (hsteps M hM).2.1
    rw [hlastFilter, obstacle_maximum_pairwise_max] at hlast
    exact hlast
  have hadjacent (j : {i : ℕ // 0 < i}) (hj : j ∈ J) (hjm : j.val + 1 ≤ m) :
      Unext j = Uprev ⟨j.val + 1, Nat.zero_lt_succ _⟩ := by
    let k : {i : ℕ // 0 < i} := ⟨j.val + 1, Nat.zero_lt_succ _⟩
    have hk : k ∈ J := hmem.mpr ⟨(hmem.mp hj).1.trans (Nat.le_succ _), hjm⟩
    have hfilter : J.filter (fun i => i.val < k.val) = J.filter (fun i => i.val ≤ j.val) := by
      ext i
      simp only [Finset.mem_filter, k, Nat.lt_succ_iff]
    have hprev := (hsteps k hk).1
    rw [hfilter] at hprev
    exact wholeSpaceObstaclePotential_unique (hsteps j hj).2.1 hprev
  -- Index the origin values by the next cutoff, with the full potential at m + 1.
  let u (k : ℕ) : ℝ :=
    if hk : 0 < k ∧ k ≤ m then Uprev ⟨k, hk.1⟩ (0,0) else Unext M (0,0)
  have huPrev (j : {i : ℕ // 0 < i}) (hj : j ∈ J) :
      u j.val = Uprev j (0,0) :=
    dif_pos ⟨j.property, (hmem.mp hj).2⟩
  have huNext (j : {i : ℕ // 0 < i}) (hj : j ∈ J) :
      u (j.val + 1) = Unext j (0,0) := by
    by_cases hjm : j.val + 1 ≤ m
    · calc
        u (j.val + 1) = Uprev ⟨j.val + 1, Nat.zero_lt_succ _⟩ (0,0) :=
          dif_pos ⟨Nat.zero_lt_succ _, hjm⟩
        _ = Unext j (0,0) := congrFun (hadjacent j hj hjm).symm (0,0)
    · have hje : j = M := Subtype.ext (le_antisymm (hmem.mp hj).2 (Nat.le_of_not_gt hjm))
      calc
        u (j.val + 1) = Unext M (0,0) := dif_neg (fun hk => hjm hk.2)
        _ = Unext j (0,0) := congrArg (fun i => Unext i (0,0)) hje.symm
  have hsum : (∑ j ∈ J, (Unext j (0,0) - Uprev j (0,0))) =
      Unext M (0,0) - V (0,0) := calc
    _ = ∑ k ∈ Finset.Icc N.val m, (u (k + 1) - u k) := by
      refine Finset.sum_nbij Subtype.val
        (fun j hj => Finset.mem_Icc.mpr (hmem.mp hj)) Subtype.val_injective.injOn ?_ ?_
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        exact ⟨⟨k, N.property.trans_le hk'.1⟩, hmem.mpr hk', rfl⟩
      · intro j hj
        rw [huNext j hj, huPrev j hj]
    _ = u (m + 1) - u N.val := Finset.sum_Icc_sub hNm u
    _ = Unext M (0,0) - V (0,0) := by
      rw [show u (m + 1) = Unext M (0,0) from
        dif_neg (fun hk => Nat.not_succ_le_self m hk.2), huPrev N hN, hfirst]
  have htel : Unext M (0,0) = V (0,0) + (∑ j ∈ J, (Unext j (0,0) - Uprev j (0,0))) := by
    rw [hsum]
    abel
  refine ⟨V, Unext M, Uprev, Unext, hV, hVzero, hU,
    fun j hj => ⟨(hsteps j hj).1, (hsteps j hj).2.1⟩, hfirst, rfl, htel, ?_⟩
  rw [htel, hVzero, zero_add, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => (hsteps j hj).2.2.2

private theorem ambient_compact_balayage_le_majorant {p : Exponent} {A : StructureOperator n}
    {K : Set (Space n × ℝ)} {h : ℝ} {w : Space n × ℝ → EReal}
    (hw : Coefficient.IsSuperparabolic p A univ w) (hw₀ : ∀ z, 0 ≤ w z)
    (hwK : ∀ z ∈ K, (h : EReal) ≤ w z) (z : Space n × ℝ) :
    ambientCompactBalayage p A K h z ≤ w z := by
  classical
  have hmajorant : w ∈ pointwiseMajorants p A univ (K.indicator fun _ => h) := by
    refine ⟨hw.2, fun y _ => ⟨hw₀ y, ?_⟩⟩
    by_cases hy : y ∈ K
    · simpa only [indicator_of_mem hy] using hwK y hy
    · simpa only [indicator_of_notMem hy, EReal.coe_zero] using hw₀ y
  exact ((Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope univ isOpen_univ
    _).2.1 z (mem_univ _)).trans (iInf_le
      (fun v : pointwiseMajorants p A univ (K.indicator fun _ => h) => v.val z) ⟨w, hmajorant⟩)

private theorem ambient_compact_balayage_le_restoration {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (b : ℝ) (hb : b < 0)
    (h : ℝ) (hh : 0 < h) (K : Set (Space n × ℝ)) (hK : IsCompact K)
    (hKb : K ⊆ {z | b < z.2}) (ξ U : Space n × ℝ → ℝ)
    (hξc : Continuous ξ) (hξB : ∀ z, ξ z ∈ Icc 0 h) (hξK : ∀ z ∈ K, h ≤ ξ z)
    (hU : IsWholeSpaceObstaclePotential p A b ξ U) :
    ambientCompactBalayage p A K h (0, 0) ≤ (U (0, 0) : EReal) := by
  obtain ⟨_, _, hcs, hpast, _⟩ := hU.2
  obtain ⟨_, _, _, hsol, _, V, hV, _, hmajor, hlim, hsuper⟩ :=
    obstaclePenaltiesWithLimit hn p h₂ ν Λ ν₁ A ξ (tsupport ξ) b hb h hh
      hcs hpast hξc hξB subset_rfl
  have hbound (z : Space n × ℝ) (hz : b < z.2) : V z ∈ Icc 0 h :=
    isClosed_Icc.mem_of_tendsto (hlim z hz)
      (Eventually.of_forall fun k => (hsol k.val k.property).2.1 z)
  obtain ⟨t, ht⟩ := hK.bddAbove_image continuous_snd.continuousOn
  let T := max t 0 + 1
  have h0T : 0 < T := (le_max_right t 0).trans_lt (lt_add_one _)
  have hKT : ∀ z ∈ K, z.2 < T := fun z hz =>
    (ht ⟨z, hz, rfl⟩).trans_lt ((le_max_left t 0).trans_lt (lt_add_one _))
  have hzero := (Internal.realConstants hn p (Or.inr h₂) ν Λ ν₁ A univ isOpen_univ 0).2.1.2
  have hconst := (Internal.realConstants hn p (Or.inr h₂) ν Λ ν₁ A univ isOpen_univ h).2.1.2
  let v (z : Space n × ℝ) : EReal := if b < z.2 then (V z : EReal) else 0
  have hv : IsSuperparabolic p A {z | z.2 < T} v := by
    have hsub : (univ ×ˢ (Iio T ∩ Ioi b) : Set (Space n × ℝ)) ⊆ {z | b < z.2} :=
      fun z hz => hz.2.2
    have hs := isSuperparabolic_zero_extend_past (D := univ) (I := Iio T) hzero b
      (hsuper.restrict (isOpen_univ.prod (isOpen_Iio.inter isOpen_Ioi)) hsub).2
      (fun z hz => EReal.coe_nonneg.mpr (hbound z (hsub hz)).1)
    rw [show {z : Space n × ℝ | z.2 < T} = univ ×ˢ Iio T by ext z; simp]
    exact hs
  have hvB (z : Space n × ℝ) : 0 ≤ v z ∧ v z ≤ h := by
    by_cases hz : b < z.2
    · exact ⟨by simpa only [v, if_pos hz] using EReal.coe_nonneg.mpr (hbound z hz).1,
        by simpa only [v, if_pos hz] using EReal.coe_le_coe_iff.mpr (hbound z hz).2⟩
    · simp only [v, if_neg hz, le_rfl, true_and, EReal.coe_nonneg, hh.le]
  obtain ⟨w, hw, hw₀, heq⟩ := superparabolic_extend_at_top hh.le hconst hv
    (fun z _ => (hvB z).1) (fun z _ => (hvB z).2)
  have hwK (z : Space n × ℝ) (hz : z ∈ K) : (h : EReal) ≤ w z := by
    rw [heq (hKT z hz), show v z = (V z : EReal) from if_pos (hKb hz)]
    exact EReal.coe_le_coe_iff.mpr ((hξK z hz).trans (hmajor z))
  have horigin : w (0, 0) = (U (0, 0) : EReal) := by
    rw [heq h0T, show v (0, 0) = (V (0, 0) : EReal) from if_pos hb,
      wholeSpaceObstaclePotential_unique hV hU]
  exact (ambient_compact_balayage_le_majorant ⟨isOpen_univ, hw⟩ hw₀ hwK (0, 0)).trans_eq horigin

open PParabolic.Capacity.Internal.Necessity (growthNu growthDelta) in
set_option linter.unusedVariables false in
/-- Restore the compact complementary tail at a single height, then remove the strict-test excess. -/
theorem exists_upperMainDegenerateRestoration {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (h₂ : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) :
    ∃ (A₀ : {A₀ : ℝ // 1 < A₀}) (C : ℝ), 0 < C ∧
    ∀ (A₁ : ℝ) (hA₁ : A₀.val ≤ A₁), ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (R₀ : ℝ) (hR₀ : 0 < R₀)
      (N : {j : ℕ // 0 < j}) (m : ℕ) (hNm : N.val ≤ m) (b : ℝ) (hb : b < 0),
      let h := a / A₁;
      (∀ j ∈ (positiveInterval N m),
        intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j < a) →
      ∀ (hK : IsCompact (finiteComplementTail Θ R₀ N.val m))
        (hKb : (finiteComplementTail Θ R₀ N.val m) ⊆ {z | b < z.2}),
        wholeSpaceCompactBalayage p A b (finiteComplementTail Θ R₀ N.val m) hK hKb h
          (div_pos ha (zero_lt_one.trans (lt_of_lt_of_le A₀.property hA₁))) ⟨0,hb⟩ ≤
          ((min h (C * ∑ j ∈ (positiveInterval N m),
            intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j)) : EReal) ∧
        ambientCompactBalayage p A (finiteComplementTail Θ R₀ N.val m) h (0,0) ≤
          ((min h (C * ∑ j ∈ (positiveInterval N m),
            intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha j)) : EReal) := by
  classical
  obtain ⟨B₀, D, hB₀, hD, houter⟩ := exists_outerGrowthNeighborhood hn p h₂ ν Λ ν₁ L Cstar hL hC
  let B := D * B₀
  have hB : 0 < B := mul_pos hD hB₀
  obtain ⟨Af, hAf, hfixed⟩ := exists_fixedUpperObstacles hn p h₂ ν Λ ν₁ B hB
  obtain ⟨At, C, hAt, hCpos, hrestore⟩ :=
    exists_restoreCoreTelescope hn p h₂ ν Λ ν₁ B hB L Cstar hL hC
  refine ⟨⟨max Af At, hAf.trans_le (le_max_left _ _)⟩, C, hCpos, ?_⟩
  intro A₁ hA₁ A hA Θ hΘ a ha R₀ hR₀ N m hNm b hb h hstrict hK hKb
  have hf₁ := (le_max_left Af At).trans hA₁
  have ht₁ := (le_max_right Af At).trans hA₁
  have hh : 0 < h := div_pos ha (zero_lt_one.trans (hAf.trans_le hf₁))
  have hha : h ≤ a := div_le_self ha.le (hAf.trans_le hf₁).le
  let E := finiteComplementTail Θ R₀ N.val m
  let J := positiveInterval N m
  let ω := intrinsicWienerTerm hn p (Or.inr h₂) ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha
  have hpiece (j : {i : ℕ // 0 < i}) (hj : j ∈ J) : finiteComplementPiece Θ R₀ j ⊆ E := by
    obtain ⟨hNj, hjm⟩ := mem_positiveInterval_iff.mp hj
    exact subset_iUnion (fun i : {i : ℕ // 0 < i ∧ N.val ≤ i ∧ i ≤ m} =>
      finiteComplementPiece Θ R₀ ⟨i.val, i.property.1⟩) ⟨j.val, j.property, hNj, hjm⟩
  have hexcess (η : ℝ) (hη : 0 < η) :
      ambientCompactBalayage p A E h (0, 0) ≤ ((C * (∑ j ∈ J, ω j) + C * η : ℝ) : EReal) := by
    obtain ⟨bInc, hInc, hsum⟩ :=
      exists_finiteExcessIncrements hn p h₂ ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha N m hNm hstrict η hη
    have hpos (j : {i : ℕ // 0 < i}) (hj : j ∈ J) : 0 < bInc j := by
      refine lt_of_le_of_lt ?_ (hInc j hj).1
      unfold intrinsicWienerTerm
      apply le_csSup
      · refine ⟨a, ?_⟩
        rintro q (⟨_, hqa, _⟩ | hq)
        · exact hqa
        · exact (mem_singleton_iff.mp hq).le.trans ha.le
      · exact Or.inr (mem_singleton 0)
    let r (j : {i : ℕ // 0 < i}) : ℝ := if hj : j ∈ J then intrinsicRadius p j.val (bInc j) (hpos j hj) else 0
    let F (j : {i : ℕ // 0 < i}) := outerPiece (finiteComplementPiece Θ R₀ j) (r j)
    let K (j : {i : ℕ // 0 < i}) := innerPiece (finiteComplementPiece Θ R₀ j) (r j)
    have hcuts (j : {i : ℕ // 0 < i}) :
        IsCompact (K j) ∧ IsCompact (F j) ∧ K j ∪ F j = finiteComplementPiece Θ R₀ j := by
      apply coreRemainderCover
      exact (pastStrip_isCompact n R₀ (intrinsicTime j.val)).of_isClosed_subset
        (hΘ.isClosed_compl.inter (isClosed_closure.prod isClosed_Icc)) inter_subset_right
    have hafter (j : {i : ℕ // 0 < i}) (hj : j ∈ J) :
        K j ∪ F j ⊆ {z | b < z.2} := by
      rw [(hcuts j).2.2]
      exact (hpiece j hj).trans hKb
    have hOuter (j : {i : ℕ // 0 < i}) (hj : j ∈ J) :
        ∃ Fplus : Set (Space n × ℝ), IsCompact Fplus ∧ Fplus ⊆ {z | b < z.2} ∧
          F j ⊆ interior Fplus ∧ Fplus ⊆ univ ×ˢ enlargedBand (j.val : ℤ) ∧
          ∀ R : ℝ, 0 < R → ∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b
            (Fplus ∩ closedAperture R) a mass ∧
            mass ≤ B * R ^ (growthNu n p.val) * (intrinsicTime j.val) ^ (-(growthDelta p.val)) := by
      have hp : F j ⊆ {z | b < z.2} := subset_union_right.trans (hafter j hj)
      obtain ⟨ε, _, hc, ht, hInt, hband, hgrowth⟩ := houter A Θ hΘ a ha R₀ hR₀ b j
        (bInc j) (hpos j hj) (hInc j hj).1 (hInc j hj).2
        (by simpa only [F, r, dif_pos hj] using hp)
      refine ⟨obstacleNeighborhood ε (F j), ?_⟩
      simpa only [F, r, dif_pos hj, B] using
        And.intro hc (And.intro ht (And.intro hInt
          (And.intro (hband.trans (prod_mono (subset_univ _) subset_rfl)) hgrowth)))
    have hInner (j : {i : ℕ // 0 < i}) (hj : j ∈ J) :
        ∃ Kplus : Set (Space n × ℝ), IsCompact Kplus ∧ Kplus ⊆ {z | b < z.2} ∧
          K j ⊆ interior Kplus ∧ Kplus ⊆ euclideanBall (2 * r j) ×ˢ enlargedBand (j.val : ℤ) ∧
          ∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b Kplus h mass ∧
            mass ≤ 2 * Cstar * bInc j * r j ^ n := by
      have hp : K j ⊆ {z | b < z.2} := subset_union_left.trans (hafter j hj)
      obtain ⟨ε, _, hc, hsub, hInt, hband, ⟨mass, hm, hle⟩, hcap, hpast⟩ :=
        core_capacity_neighborhood_in hn p h₂ ν Λ ν₁ A Θ hΘ L Cstar hL hC a ha R₀ hR₀ j
          (bInc j) (hpos j hj) (hInc j hj).1 (hInc j hj).2 h hh hha
          {z | b < z.2} (isOpen_Ioi.preimage continuous_snd)
          (by simpa only [K, r, dif_pos hj] using hp)
      have hm' := ((wholeSpaceCompactCapacityInfimum hn p (Or.inr h₂) ν Λ ν₁ A h₂
        _ hc h hh _ (fun z hz => (hsub hz).2.1) mass hm).1 b hpast).1
      refine ⟨obstacleNeighborhood ε (K j), ?_⟩
      simpa only [K, r, dif_pos hj] using
        And.intro hc (And.intro hpast (And.intro hInt (And.intro hband
          (Exists.intro mass (And.intro hm' (hle.trans hcap))))))
    choose! Fplus hFplus using hOuter
    choose! Kplus hKplus using hInner
    have hfamily (j : {i : ℕ // 0 < i}) (hj : j ∈ J) :
        IsCompact (F j) ∧ IsCompact (K j) ∧ IsCompact (Fplus j) ∧ IsCompact (Kplus j) ∧
        F j ⊆ interior (Fplus j) ∧ K j ⊆ interior (Kplus j) ∧
        Fplus j ∪ Kplus j ⊆ {z | b < z.2} ∧ Fplus j ⊆ univ ×ˢ enlargedBand (j.val : ℤ) ∧
        ∀ R : ℝ, 0 < R → ∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b
          (Fplus j ∩ closedAperture R) a mass ∧
          mass ≤ B * R ^ (growthNu n p.val) * (intrinsicTime j.val) ^ (-(growthDelta p.val)) := by
      obtain ⟨hFc, hFb, hFi, hFbnd, hFg⟩ := hFplus j hj
      obtain ⟨hKc, hKb', hKi, _, _⟩ := hKplus j hj
      exact ⟨(hcuts j).2.1, (hcuts j).1, hFc, hKc, hFi, hKi, union_subset hFb hKb', hFbnd, hFg⟩
    obtain ⟨ψ, θ, hcutoffs, _⟩ :=
      @hfixed A₁ hf₁ A hA a ha b hb (↑J : Set {j : ℕ // 0 < j}) F Fplus K Kplus hfamily
    have hmass (j : {i : ℕ // 0 < i}) (hj : j ∈ J) :
        ∃ (hp : 0 < bInc j),
          (∃ mass : ℝ, IsWholeSpaceCompactCapacity p A b (Kplus j) h mass ∧
            mass ≤ 2 * Cstar * bInc j * intrinsicRadius p j.val (bInc j) hp ^ n) ∧
          Kplus j ⊆ euclideanBall (2 * intrinsicRadius p j.val (bInc j) hp) ×ˢ
            enlargedBand (j.val : ℤ) := by
      obtain ⟨_, _, _, hband, hmass⟩ := hKplus j hj
      exact ⟨hpos j hj, by simpa only [r, dif_pos hj] using hmass,
        by simpa only [r, dif_pos hj] using hband⟩
    obtain ⟨_, U, _, _, _, _, hU, _, _, _, _, hUbound⟩ :=
      @hrestore A₁ ht₁ A hA b hb a ha N m hNm bInc F Fplus K Kplus ψ θ Θ hΘ hInc
        (fun j hj => ⟨(hFplus j hj).1, (hFplus j hj).2.2.2.1, (hFplus j hj).2.2.2.2⟩)
        (fun j hj => ⟨(hFplus j hj).1, (hKplus j hj).1,
          union_subset (hFplus j hj).2.1 (hKplus j hj).2.1, hcutoffs j hj⟩)
        hmass
    let ξ := obstacleMaximum J (fun j z => max (ψ j z) (θ j z))
    obtain ⟨hξc, hξB, _⟩ := obstacle_maximum_data J (fun _ => univ)
      (fun j z => max (ψ j z) (θ j z)) hh.le fun j hj => by
        obtain ⟨⟨hcψ, hbψ, _, _⟩, ⟨hcθ, hbθ, _, _⟩⟩ := hcutoffs j hj
        exact ⟨hcψ.continuous.max hcθ.continuous, fun z =>
          ⟨(hbψ z).1.trans (le_max_left _ _), max_le (hbψ z).2 (hbθ z).2⟩, subset_univ _⟩
    have hplateau (z : Space n × ℝ) (hz : z ∈ E) : h ≤ ξ z := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      let j : {i : ℕ // 0 < i} := ⟨i.val, i.property.1⟩
      have hj : j ∈ J := mem_positiveInterval_iff.mpr ⟨i.property.2.1, i.property.2.2⟩
      have hcover : z ∈ K j ∪ F j := (hcuts j).2.2.symm ▸ hi
      have hmax : max (ψ j z) (θ j z) ≤ ξ z :=
        (Finset.le_fold_max (max (ψ j z) (θ j z))).mpr (Or.inr ⟨j, hj, le_rfl⟩)
      obtain ⟨⟨_, _, _, V, _, hFV, hV⟩, ⟨_, _, _, W, _, hKW, hW⟩⟩ := hcutoffs j hj
      rcases hcover with hk | hf
      · exact ((hW z (hKW hk)).ge.trans (le_max_right _ _)).trans hmax
      · exact ((hV z (hFV hf)).ge.trans (le_max_left _ _)).trans hmax
    apply (ambient_compact_balayage_le_restoration hn p h₂ ν Λ ν₁ A b hb h hh E hK hKb
      ξ U hξc hξB hplateau hU).trans
    apply EReal.coe_le_coe_iff.mpr
    rw [← mul_add]
    exact hUbound.trans (mul_le_mul_of_nonneg_left hsum hCpos.le)
  have hconst := (Internal.realConstants hn p (Or.inr h₂) ν Λ ν₁ A univ isOpen_univ h).2.1.2
  have hheight : ambientCompactBalayage p A E h (0, 0) ≤ (h : EReal) :=
    ambient_compact_balayage_le_majorant ⟨isOpen_univ, hconst⟩
      (fun _ => EReal.coe_nonneg.mpr hh.le) (fun _ _ => le_rfl) (0, 0)
  have hsum : ambientCompactBalayage p A E h (0, 0) ≤ ((C * ∑ j ∈ J, ω j : ℝ) : EReal) := by
    by_contra! hbad
    obtain ⟨q, hq, hq'⟩ := EReal.exists_between_coe_real hbad
    let η := (q - C * ∑ j ∈ J, ω j) / C
    have hη : 0 < η := div_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hq)) hCpos
    have heq : C * (∑ j ∈ J, ω j) + C * η = q := by
      dsimp only [η]
      rw [mul_comm C (_ / C), div_mul_cancel₀ _ hCpos.ne']
      ring
    exact hq'.not_ge (heq ▸ hexcess η hη)
  have hambient : ambientCompactBalayage p A E h (0, 0) ≤ ((min h (C * ∑ j ∈ J, ω j)) : EReal) := by
    rw [← EReal.coe_mul]
    exact le_min hheight hsum
  exact ⟨(Internal.wholeSpaceCompactBalayage_le_ambientCompactBalayage p A b E hK hKb h hh
    ⟨0, hb⟩).trans hambient, hambient⟩

end PParabolic.Coefficient.Internal
