/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Mathlib's integration and translation APIs are used under Apache-2.0. -/
module

public import PParabolic.FunctionSpaces.TimeDependent.StepProfiles

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Literal time shifts and Bochner means on the original source time cells.
The results concern time translations and cell averages of a given function. The module also constructs time-subtype Lᵖ classes from uniformly bounded profiles on an open interval. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {b T : ℝ}

/-- A uniformly bounded sequence of interval-restricted `Lᵖ` profiles can be
realized as `Lᵖ` classes on the corresponding time subtype, with the original
profiles as almost everywhere representatives. -/
theorem _root_.PParabolic.FunctionSpaces.Evolution.exists_timeLp_of_memLp_restrict_Ioo
    {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ}
    (w : ℕ → ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hw : ∀ k, MemLp (w k) p.q (volume.restrict (Ioo b T)))
    (C : ℝ≥0∞)
    (hCfinite : C < ⊤)
    (hC : ∀ k, eLpNorm (w k) p.q (volume.restrict (Ioo b T)) ≤ C) :
    ∃ s : ℕ → Lp (PParabolic.FunctionSpaces.ZeroTraceClass p hD) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (∀ k, (s k : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.ZeroTraceClass p hD) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
          fun t => w k t.val) ∧
      ∃ C' : ℝ, ∀ k, ‖s k‖ ≤ C' := by
  let emb := MeasurableEmbedding.subtype_coe (s := Ioo b T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).map
      (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) =
      volume.restrict (Ioc b T) := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure,
      map_comap_subtype_coe measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc]
  have hmemMap (f : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
      MemLp f p.q (volume.restrict (Ioc b T)) ↔
        MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val)
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    rw [← hmap]
    exact emb.memLp_map_measure_iff
  have hnormMap (f : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      eLpNorm f p.q (volume.restrict (Ioc b T)) := by
    rw [← hmap]
    exact emb.eLpNorm_map_measure.symm
  have hmem (k : ℕ) :
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w k t.val)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hk : MemLp (w k) p.q (volume.restrict (Ioc b T)) := by
      simpa only [restrict_Ioo_eq_restrict_Ioc] using hw k
    exact (hmemMap (w k)).mp hk
  let s : ℕ → Lp (PParabolic.FunctionSpaces.ZeroTraceClass p hD) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := fun k =>
        (hmem k).toLp
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w k t.val)
  have hsSections (k : ℕ) :
      (s k : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.ZeroTraceClass p hD) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
          fun t => w k t.val :=
    (hmem k).coeFn_toLp
  have hsBound (k : ℕ) : ‖s k‖ ≤ C.toReal := by
    have hLp : eLpNorm (s k) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ C := by
      calc
        _ = eLpNorm
              (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w k t.val)
              p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
            eLpNorm_congr_ae (hsSections k)
        _ = eLpNorm (w k) p.q (volume.restrict (Ioo b T)) := by
          calc
            _ = eLpNorm (w k) p.q (volume.restrict (Ioc b T)) := hnormMap (w k)
            _ = eLpNorm (w k) p.q (volume.restrict (Ioo b T)) := by
              rw [← restrict_Ioo_eq_restrict_Ioc]
        _ ≤ C := hC k
    calc
      ‖s k‖ = (eLpNorm (s k) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := rfl
      _ ≤ C.toReal := ENNReal.toReal_mono hCfinite.ne hLp
  exact ⟨s, hsSections, C.toReal, hsBound⟩

/-- Inclusion of the shortened interval in the source interval. -/
def _root_.PParabolic.FunctionSpaces.Evolution.timeRestrict {ρ : ℝ} (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) : PParabolic.FunctionSpaces.Evolution.Time b T :=
  ⟨t.val, t.property.1, lt_of_lt_of_le t.property.2 (sub_le_self T hρ)⟩

/-- Positive time translation, formed only on its literal shortened carrier. -/
def _root_.PParabolic.FunctionSpaces.Evolution.timeShift {ρ : ℝ} (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) : PParabolic.FunctionSpaces.Evolution.Time b T :=
  ⟨t.val + ρ, lt_of_lt_of_le t.property.1 (le_add_of_nonneg_right hρ),
    by linarith only [t.property.2]⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeRestrict_val {ρ : ℝ} (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) :
    (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ t).val = t.val := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeShift_val {ρ : ℝ} (hρ : 0 ≤ ρ) (t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ)) :
    (PParabolic.FunctionSpaces.Evolution.timeShift hρ t).val = t.val + ρ := rfl

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Membership on the finite source time measure is a consequence of bounded
measurability, for every exponent, rather than an additional input. -/
theorem _root_.PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} {K : ℝ}
    (hm : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hb : ∀ t, ‖f t‖ ≤ K)
    (r : ℝ≥0∞) : MemLp f r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  MemLp.of_bound hm K (Eventually.of_forall hb)

/-- Literal Bochner mean of the original function on each actual uniform cell. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) (k : Fin N) : E :=
  (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ • ∫ t,
    f t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)

/-- The time average profile uses the existing exact source cell index. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile (hbt : b < T) {N : ℕ} (hN : 0 < N)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) : PParabolic.FunctionSpaces.Evolution.Time b T → E :=
  PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hN (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN f)

omit [CompleteSpace E] in
/-- Every literal cell mean inherits the original uniform norm bound. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.norm_uniformTimeAverage_le (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} {K : ℝ} (hb : ∀ t, ‖f t‖ ≤ K) (k : Fin N) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN f k‖ ≤ K := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) := by
    dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN
  have hmass := PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hN k).le
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub] at hmass
  calc
    _ = (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ * ‖∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)‖ := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    _ ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ * (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N * K) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
      simpa only [hmass, mul_comm K] using norm_integral_le_of_norm_le_const
        (μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)) (Eventually.of_forall hb)
    _ = K := inv_mul_cancel_left₀ hh.ne' K

omit [CompleteSpace E] in
/-- The whole average profile has the same all-time norm bound. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.norm_uniformTimeAverageProfile_le (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} {K : ℝ} (hb : ∀ t, ‖f t‖ ≤ K) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t‖ ≤ K :=
  PParabolic.FunctionSpaces.Internal.Evolution.norm_uniformTimeAverage_le hbt hN hb _

omit [CompleteSpace E] in
/-- Transport of a real test function across an actual source cell. Endpoint
singletons have zero Lebesgue measure, including at the final time. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSlice_real (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (g : ℝ → E) :
    (∫ τ, g τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = ∫ x in Ioc s.val t.val, g x := by
  change (∫ τ in (Subtype.val ⁻¹' Ioc s.val t.val), g τ.val
    ∂(volume.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ))) = _
  rw [← (MeasurableEmbedding.subtype_coe measurableSet_Ioo).setIntegral_map,
    map_comap_subtype_coe measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioc]
  calc
    _ = ∫ x in Ioo s.val t.val ∩ Ioo b T, g x :=
      setIntegral_congr_set (by
        filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := s.val) (b := t.val)] with x hx
        exact and_congr hx.symm Iff.rfl)
    _ = ∫ x in Ioo s.val t.val, g x := by
      rw [inter_eq_left.mpr (Ioo_subset_Ioo s.property.1 t.property.2)]
    _ = _ := integral_Ioc_eq_integral_Ioo.symm


omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Joint integrability for the actual shear `(x,r) ↦ (x+r,r)` on a finite
shift window. This supplies all Fubini uses in the cell-error estimate. -/
private theorem integrable_time_translation_difference {g : ℝ → E} (hg : Integrable g)
    (h : ℝ) : Integrable (fun z : ℝ × ℝ => ‖g (z.1 + z.2) - g z.1‖)
      (volume.prod (volume.restrict (Ioo (-h) h))) := by
  have hi := hg.comp_fst (volume.restrict (Ioo (-h) h))
  have ht := (measurePreserving_add_prod volume (volume.restrict (Ioo (-h) h))).integrable_comp_of_integrable hi
  exact (ht.sub hi).norm

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integral_pair_le_shift {g : ℝ → E} (hg : Integrable g)
    {a c h x : ℝ} (hh : c - a = h) (hx : x ∈ Ioc a c) :
    (∫ y in Ioc a c, ‖g x - g y‖) ≤
      ∫ r in Ioo (-h) h, ‖g (x + r) - g x‖ := by
  have hi : IntegrableOn (fun r => ‖g (x + r) - g x‖) (Ioo (-h) h) :=
    ((hg.comp_add_left x).integrableOn.sub (integrable_const _)).norm
  have hs : (fun r => x + r) ⁻¹' Ioc a c ⊆ Ioo (-h) h := by
    intro r hr
    change a < x + r ∧ x + r ≤ c at hr
    exact ⟨by linarith only [hr.1, hx.2, hh], by linarith only [hr.2, hx.1, hh]⟩
  calc
    _ = ∫ r in (fun r => x + r) ⁻¹' Ioc a c, ‖g (x + r) - g x‖ := by
      simpa only [norm_sub_rev] using
        ((measurePreserving_add_left volume x).setIntegral_preimage_emb
          (MeasurableEquiv.addLeft x).measurableEmbedding
          (fun y => ‖g y - g x‖) (Ioc a c)).symm
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall hs)

/-- Normalized integral triangle inequality for each literal source cell. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.norm_sub_uniformTimeAverage_le (hbt : b < T) {N : ℕ} (hN : 0 < N)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (k : Fin N) (x : PParabolic.FunctionSpaces.Evolution.Time b T) :
    ‖f x - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN f k‖ ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ *
      ∫ y, ‖f x - f y‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) := by
  let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ)
  let : IsFiniteMeasure ν := by dsimp [ν, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN
  have hmass : ν.real univ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ _ _ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hN k).le,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]
  have hfi : Integrable f ν := hf.integrableOn
  have heq : f x - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hN f k =
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ • ∫ y, (f x - f y) ∂ν := by
    rw [integral_sub (integrable_const _) hfi, integral_const, hmass, smul_sub,
      smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    rfl
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.mpr hh.le)

/-- The genuine cell-average L¹ error is bounded by a common shift integral.
`g` is any integrable real-coordinate representation agreeing with `f` on
its exact carrier; its values elsewhere are used only in the upper bound. -/
private theorem integral_sub_uniformTimeAverageProfile_le_shift (hbt : b < T)
    {N : ℕ} (hN : 0 < N) {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {g : ℝ → E} (hg : Integrable g)
    (hgf : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, g t.val = f t) :
    (∫ t, ‖f t - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)⁻¹ * ∫ r in Ioo (-(PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N)) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N),
        ∫ x, ‖g (x + r) - g x‖ := by
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N
  have hh : 0 < h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN
  have hj := integrable_time_translation_difference hg h
  have hq := hj.integral_prod_left
  have hqt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ r in Ioo (-h) h,
      ‖g (t.val + r) - g t.val‖) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hi : Integrable (fun x : ℝ => ∫ r in Ioo (-h) h, ‖g (x + r) - g x‖)
        (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
      rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
      exact hq.integrableOn
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mp hi
  have hpoint (x : PParabolic.FunctionSpaces.Evolution.Time b T) :
      ‖f x - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f x‖ ≤
        h⁻¹ * ∫ r in Ioo (-h) h, ‖g (x.val + r) - g x.val‖ := by
    let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hN x
    have hx := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex_mem hbt hN x
    change x ∈ PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) at hx
    calc
      _ ≤ h⁻¹ * ∫ y, ‖f x - f y‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ) :=
        PParabolic.FunctionSpaces.Internal.Evolution.norm_sub_uniformTimeAverage_le hbt hN hf k x
      _ = h⁻¹ * ∫ y in Ioc (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.castSucc).val
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hN k.succ).val, ‖g x.val - g y‖ := by
        congr 1
        rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeSlice_real]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by dsimp only; rw [hgf x, hgf y]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_pair_le_shift hg (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub hbt hN k) hx)
        (inv_nonneg.mpr hh.le)
  calc
    _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, h⁻¹ * (∫ r in Ioo (-h) h, ‖g (t.val + r) - g t.val‖) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
      integral_mono (hf.sub (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hN _)).norm
        (hqt.const_mul _) hpoint
    _ = h⁻¹ * ∫ x in Ioo b T, ∫ r in Ioo (-h) h, ‖g (x + r) - g x‖ := by
      rw [integral_const_mul]
      congr 1
      exact integral_subtype_comap (μ := (volume : Measure ℝ))
        (measurableSet_Ioo (a := b) (b := T))
        (fun x : ℝ => ∫ r in Ioo (-h) h, ‖g (x + r) - g x‖)
    _ ≤ h⁻¹ * ∫ x, ∫ r in Ioo (-h) h, ‖g (x + r) - g x‖ :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hq
        (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _))
        (inv_nonneg.mpr hh.le)
    _ = _ := by rw [integral_integral_swap hj]


  -- The zero extension permits real-coordinate measure transport; profiles
  -- and shifts remain on their source carriers.
private def timeZeroExtension (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) (x : ℝ) : E :=
  if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem timeZeroExtension_val (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    timeZeroExtension f t.val = f t := by
  simp only [timeZeroExtension, dif_pos t.property]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem timeZeroExtension_of_not_mem (f : PParabolic.FunctionSpaces.Evolution.Time b T → E) {x : ℝ}
    (hx : x ∉ Ioo b T) : timeZeroExtension f x = 0 := dif_neg hx

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integrable_timeZeroExtension {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : Integrable (timeZeroExtension f) := by
  have hi : IntegrableOn (timeZeroExtension f) (Ioo b T) := by
    unfold IntegrableOn
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, timeZeroExtension_val, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have heq : (Ioo b T).indicator (timeZeroExtension f) = timeZeroExtension f := by
    ext x
    by_cases hx : x ∈ Ioo b T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, timeZeroExtension_of_not_mem f hx]
  rw [← heq]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hi

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The actual shortened-interval translation difference is integrable.
The proof transports the original integrable function through real coordinates;
no extra measurability or integrability premise is imposed on the shift. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeShift_sub_timeRestrict {f : PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) => f (PParabolic.FunctionSpaces.Evolution.timeShift hρ t) - f (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) := by
  let g := Wiener.Evolution.timeZeroExtension f
  have hg : Integrable g := Wiener.Evolution.integrable_timeZeroExtension hf
  have hd : Integrable (fun x => g (x + ρ) - g x) := (hg.comp_add_right ρ).sub hg
  have hi : Integrable (fun x => g (x + ρ) - g x)
      (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ) → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ))) := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure, map_comap_subtype_coe measurableSet_Ioo]
    exact hd.integrableOn
  have ht := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mp hi
  apply ht.congr
  exact Eventually.of_forall fun t => by
    dsimp only [Function.comp_def]
    rw [show g (t.val + ρ) = f (PParabolic.FunctionSpaces.Evolution.timeShift hρ t) from Wiener.Evolution.timeZeroExtension_val f (PParabolic.FunctionSpaces.Evolution.timeShift hρ t),
      show g t.val = f (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ t) from Wiener.Evolution.timeZeroExtension_val f (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ t)]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem norm_timeZeroExtension_le {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ t, ‖f t‖ ≤ K) (x : ℝ) : ‖timeZeroExtension f x‖ ≤ K := by
  by_cases hx : x ∈ Ioo b T
  · simpa only [timeZeroExtension, dif_pos hx] using hb ⟨x, hx⟩
  · rw [timeZeroExtension_of_not_mem f hx, norm_zero]
    exact hK

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integral_translation_even {g : ℝ → E} (r : ℝ) :
    (∫ x, ‖g (x + -r) - g x‖) = ∫ x, ‖g (x + r) - g x‖ := by
  calc
    _ = ∫ x, ‖g ((x + r) + -r) - g (x + r)‖ :=
      (integral_add_right_eq_self (fun x => ‖g (x + -r) - g x‖) r).symm
    _ = _ := by simp only [add_neg_cancel_right, norm_sub_rev]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integral_positive_translation_le {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} {K ρ : ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hK : 0 ≤ K) (hb : ∀ t, ‖f t‖ ≤ K)
    (hρ : 0 ≤ ρ) :
    (∫ x, ‖timeZeroExtension f (x + ρ) - timeZeroExtension f x‖) ≤
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖f (PParabolic.FunctionSpaces.Evolution.timeShift hρ t) - f (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ t)‖
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) + 2 * K * ρ := by
  classical
  let g := timeZeroExtension f
  let D := fun x : ℝ => ‖g (x + ρ) - g x‖
  let A := Ioo b (T - ρ)
  let L := Ioc (b - ρ) b
  let R := Ico (T - ρ) T
  have hg : Integrable g := integrable_timeZeroExtension hf
  have hD : Integrable D := ((hg.comp_add_right ρ).sub hg).norm
  have hL : Integrable (L.indicator (fun _ : ℝ => K)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (C := K) (by exact (measure_Ioc_lt_top : volume (Ioc (b - ρ) b) < ∞).ne))
  have hR : Integrable (R.indicator (fun _ : ℝ => K)) :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (C := K) (by exact (measure_Ico_lt_top : volume (Ico (T - ρ) T) < ∞).ne))
  have hnonneg (x : ℝ) : 0 ≤ A.indicator D x := indicator_nonneg (fun _ _ => norm_nonneg _) x
  have hpoint (x : ℝ) : D x ≤ A.indicator D x + L.indicator (fun _ => K) x +
      R.indicator (fun _ => K) x := by
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      have h0L : 0 ≤ L.indicator (fun _ : ℝ => K) x := indicator_nonneg (fun _ _ => hK) x
      have h0R : 0 ≤ R.indicator (fun _ : ℝ => K) x := indicator_nonneg (fun _ _ => hK) x
      linarith only [h0L, h0R]
    · have hx : x ≤ b ∨ T - ρ ≤ x := by
        simpa only [A, mem_Ioo, not_and_or, not_lt] using hxA
      rcases hx with hx | hx
      · have hgx : g x = 0 := timeZeroExtension_of_not_mem f (by
          intro hx'; exact (not_lt_of_ge hx) hx'.1)
        by_cases hxL : x ∈ L
        · have hnorm : D x ≤ K := by
            dsimp [D]; rw [hgx, sub_zero]; exact norm_timeZeroExtension_le hK hb _
          have h0R : 0 ≤ R.indicator (fun _ : ℝ => K) x := indicator_nonneg (fun _ _ => hK) x
          rw [indicator_of_mem hxL]
          linarith only [hnorm, hnonneg x, h0R]
        · have hxlo : x ≤ b - ρ := by
            by_contra h; exact hxL ⟨lt_of_not_ge h, hx⟩
          have hgshift : g (x + ρ) = 0 := timeZeroExtension_of_not_mem f (by
            intro hx'; linarith only [hxlo, hx'.1])
          have hzero : D x = 0 := by dsimp [D]; rw [hgshift, hgx, sub_self, norm_zero]
          rw [hzero]
          exact add_nonneg (add_nonneg (hnonneg x)
            (indicator_nonneg (fun _ _ => hK) x)) (indicator_nonneg (fun _ _ => hK) x)
      · have hgshift : g (x + ρ) = 0 := timeZeroExtension_of_not_mem f (by
          intro hx'; linarith only [hx, hx'.2])
        by_cases hxR : x ∈ R
        · have hnorm : D x ≤ K := by
            dsimp [D]; rw [hgshift, zero_sub, norm_neg]; exact norm_timeZeroExtension_le hK hb _
          have h0L : 0 ≤ L.indicator (fun _ : ℝ => K) x := indicator_nonneg (fun _ _ => hK) x
          rw [indicator_of_mem hxR]
          linarith only [hnorm, hnonneg x, h0L]
        · have hxhi : T ≤ x := by
            by_contra h; exact hxR ⟨hx, lt_of_not_ge h⟩
          have hgx : g x = 0 := timeZeroExtension_of_not_mem f (by
            intro hx'; exact (not_lt_of_ge hxhi) hx'.2)
          have hzero : D x = 0 := by dsimp [D]; rw [hgshift, hgx, sub_self, norm_zero]
          rw [hzero]
          exact add_nonneg (add_nonneg (hnonneg x)
            (indicator_nonneg (fun _ _ => hK) x)) (indicator_nonneg (fun _ _ => hK) x)
  have htransport : (∫ x in A, D x) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖f (PParabolic.FunctionSpaces.Evolution.timeShift hρ t) - f (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ t)‖
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ) := by
    rw [← integral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioo D]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    dsimp only [D]
    rw [show g (t.val + ρ) = f (PParabolic.FunctionSpaces.Evolution.timeShift hρ t) from timeZeroExtension_val f (PParabolic.FunctionSpaces.Evolution.timeShift hρ t),
      show g t.val = f (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ t) from timeZeroExtension_val f (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ t)]
  calc
    _ ≤ ∫ x, A.indicator D x + L.indicator (fun _ => K) x + R.indicator (fun _ => K) x :=
      integral_mono hD (((hD.indicator measurableSet_Ioo).add hL).add hR) hpoint
    _ = (∫ x in A, D x) + ρ * K + ρ * K := by
      have hAi : Integrable (A.indicator D) := hD.indicator measurableSet_Ioo
      rw [integral_add (f := fun x => A.indicator D x + L.indicator (fun _ => K) x)
          (g := R.indicator (fun _ => K)) (hAi.add hL) hR,
        integral_add hAi hL,
        integral_indicator measurableSet_Ioo, integral_indicator_const K measurableSet_Ioc,
        integral_indicator_const K measurableSet_Ico]
      simp only [A, Measure.real, Real.volume_Ioc, Real.volume_Ico,
        sub_sub_cancel, ENNReal.toReal_ofReal hρ, smul_eq_mul]
    _ = _ := by rw [htransport]; ring


private theorem integral_average_error_le_of_translation_bound
    (hbt : b < T) {N : ℕ} (hN : 0 < N) {f : PParabolic.FunctionSpaces.Evolution.Time b T → E} {K η δ : ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hb : ∀ t, ‖f t‖ ≤ K) (hδ : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N < δ)
    (hmesh : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N < T - b)
    (htrans : ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ < min δ (T - b) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖f (PParabolic.FunctionSpaces.Evolution.timeShift hρ.le t) - f (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ.le t)‖
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η) :
    (∫ t, ‖f t - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN f t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      2 * η + 4 * K * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N := by
  let h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N
  have hh : 0 < h := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hN
  let g := timeZeroExtension f
  have hg : Integrable g := integrable_timeZeroExtension hf
  have hpos (ρ : ℝ) (hρ : 0 < ρ) (hρh : ρ < h) :
      (∫ x, ‖g (x + ρ) - g x‖) ≤ η + 2 * K * h := by
    have hρT : ρ < T - b := hρh.trans hmesh
    have htr := htrans ρ hρ (lt_min (hρh.trans hδ) hρT)
    have hp := integral_positive_translation_le hf hK hb hρ.le
    have hm : 2 * K * ρ ≤ 2 * K * h :=
      mul_le_mul_of_nonneg_left hρh.le (mul_nonneg (by norm_num) hK)
    exact hp.trans (add_le_add htr hm)
  have hall (r : ℝ) (hr : r ∈ Ioo (-h) h) :
      (∫ x, ‖g (x + r) - g x‖) ≤ η + 2 * K * h := by
    rcases lt_trichotomy r 0 with hr0 | hr0 | hr0
    · rw [show r = -(-r) by ring, integral_translation_even]
      exact hpos (-r) (neg_pos.mpr hr0) (by linarith only [hr.1])
    · subst r
      simp only [add_zero, sub_self, norm_zero, integral_zero]
      exact add_nonneg hη (mul_nonneg (mul_nonneg (by norm_num) hK) hh.le)
    · exact hpos r hr0 hr.2
  have hj := (integrable_time_translation_difference hg h).integral_prod_right
  calc
    _ ≤ h⁻¹ * ∫ r in Ioo (-h) h, ∫ x, ‖g (x + r) - g x‖ :=
      integral_sub_uniformTimeAverageProfile_le_shift hbt hN hf hg (timeZeroExtension_val f)
    _ ≤ h⁻¹ * ∫ _r in Ioo (-h) h, (η + 2 * K * h) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
      apply integral_mono_ae hj (integrable_const _)
      exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr => hall r hr
    _ = _ := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (show 0 ≤ h - -h by linarith only [hh]), smul_eq_mul]
      change h⁻¹ * ((h - -h) * (η + 2 * K * h)) = 2 * η + 4 * K * h
      field_simp
      ring

/-- A uniform positive interior L¹ translation modulus produces uniform
approximation by the actual interval means. All membership, integrability,
measure transport, joint integrability, and endpoint terms are proved here. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_uniformTimeAverageProfile_integral_error_lt
    {J : Type*} (hbt : b < T) (f : J → PParabolic.FunctionSpaces.Evolution.Time b T → E) {K : ℝ}
    (hm : ∀ j, AEStronglyMeasurable (f j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hb : ∀ j t, ‖f j t‖ ≤ K)
    (htrans : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ρ < min δ (T - b) → ∀ j,
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T - ρ), ‖f j (PParabolic.FunctionSpaces.Evolution.timeShift hρ.le t) - f j (PParabolic.FunctionSpaces.Evolution.timeRestrict hρ.le t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T - ρ)) ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ hN : 0 < N, ∀ j,
      (∫ t, ‖f j t - PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hN (f j) t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) < ε := by
  let B := max K 0
  have hB : 0 ≤ B := le_max_right K 0
  have hb' (j : J) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖f j t‖ ≤ B := (hb j t).trans (le_max_left K 0)
  obtain ⟨δ, hδ, htr⟩ := htrans (ε / 4) (by positivity)
  let d := min δ (min (T - b) (ε / (8 * (B + 1))))
  have hd : 0 < d := lt_min hδ (lt_min (sub_pos.mpr hbt) (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((T - b) / d))
  have hN1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hNpos : 0 < N := by exact_mod_cast zero_lt_one.trans hN1
  have hstep : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N < d := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mpr
    have h := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hN)
    simpa only [mul_comm d] using h
  have hstepδ : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N < δ := hstep.trans_le (min_le_left _ _)
  have hstepT : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N < T - b :=
    hstep.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hstepε : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N < ε / (8 * (B + 1)) :=
    hstep.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨N, hNpos, fun j => ?_⟩
  have hfi := (PParabolic.FunctionSpaces.Evolution.memLp_time_of_bound (hm j) (hb' j) 1).integrable (by norm_num)
  have herr := Wiener.Evolution.integral_average_error_le_of_translation_bound hbt hNpos hfi hB
    (by positivity : 0 ≤ ε / 4) (hb' j) hstepδ hstepT (fun ρ hρ hr => htr ρ hρ hr j)
  have hh := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hbt hNpos
  have hlast : 2 * (ε / 4) + 4 * B * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T N < ε := by
    have hc := (lt_div_iff₀ (show 0 < 8 * (B + 1) by positivity)).mp hstepε
    nlinarith only [hc, hh]
  exact herr.trans_lt hlast

end Wiener.Evolution
end
