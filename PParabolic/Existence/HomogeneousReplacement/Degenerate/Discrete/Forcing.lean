/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.CellAverages
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.StepEstimates
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Original bounded scalar forcing as one Bochner V-star field, and literal
cell-load identification by Fubini. All spatial tests share one AE time set. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Wiener.Replacement

variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
  {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
  {b T M : ℝ} {f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
  (hf : AEStronglyMeasurable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
  (hbound : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f xt.1 xt.2| ≤ M)

include hb hf hbound in
/-- The original bounded density belongs to the required conjugate space. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.givenForcing_memLp :
    MemLp (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    dsimp [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]; infer_instance
  exact MemLp.of_bound hf M hbound

/-- Assuming the physical-pairing identity `hF`, Fubini identifies the scalar
load with the Bochner mean in `StrongDual`. -/
private theorem givenForcing_cell_average
    (F : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F τ v = ∫ x, f x τ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val) :
    PParabolic.Existence.Internal.Replacement.stepLoad (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst) =
      (t.val - s.val)⁻¹ • ∫ τ, F τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  let := p.holder_conjugate.symm
  have hi (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      Integrable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2 * v.scalarLp xt.1)
        ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) :=
    ((PParabolic.Existence.Internal.Replacement.givenForcing_memLp p hb hf hbound).integrable_mul
      ((Lp.memLp v.scalarLp).comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hFi : Integrable (fun τ => F τ) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
    ((Lp.memLp F).integrable (show 1 ≤ p.dual.q from Fact.out)).mono_measure Measure.restrict_le_self
  ext v
  rw [PParabolic.Existence.Internal.Replacement.stepLoad_apply, smul_apply, ContinuousLinearMap.integral_apply hFi]
  change inner ℝ (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst)
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) = _
  rw [L2.inner_def]
  calc
    _ = ∫ x, PParabolic.Existence.Internal.Replacement.cellForcing s t f x * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [PParabolic.Existence.Internal.Replacement.cellForcingLp_ae hb hf hbound s t hst,
        v.toValueLp_ae (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)] with x hx hv
      rw [hx, hv, Real.inner_apply, mul_comm]
    _ = (t.val - s.val)⁻¹ *
        ∫ x, (∫ τ, f x τ * v.scalarLp x ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        dsimp only [PParabolic.Existence.Internal.Replacement.cellForcing]
        rw [integral_mul_const]
        ring
    _ = (t.val - s.val)⁻¹ *
        ∫ τ, (∫ x, f x τ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      rw [← integral_prod _ (hi v), integral_prod_symm _ (hi v)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact (hF.mono fun τ hτ => (hτ v).symm).filter_mono (ae_mono Measure.restrict_le_self)

/-- One actual full-time V-star field from the original forcing, with all-V
common AE pairings and exact Bochner cell-load identities. No solution or
average identity is an input. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_givenForcingDual :
    ∃ F : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ‖F‖ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb *
        ‖(PParabolic.Existence.Internal.Replacement.givenForcing_memLp p hb hf hbound).toLp
          (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)‖ ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x => f x τ * v.scalarLp x) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        F τ v = ∫ x, f x τ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val),
        PParabolic.Existence.Internal.Replacement.stepLoad (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
          (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst) =
          (t.val - s.val)⁻¹ • ∫ τ, F τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let R := (PParabolic.Existence.Internal.Replacement.givenForcing_memLp p hb hf hbound).toLp
    (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
  obtain ⟨AF, AR, _, hAR, hphys⟩ :=
    PParabolic.Equation.Internal.Evolution.exists_spaceTimeDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
      (b := b) (T := T)
  have hR : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      R (x, τ) = f x τ := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap).quasiMeasurePreserving.ae
        (PParabolic.Existence.Internal.Replacement.givenForcing_memLp p hb hf hbound).coeFn_toLp)
  have hF : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x => f x τ * v.scalarLp x) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      AR R τ v = ∫ x, f x τ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [(hphys 0 R).2, hR] with τ hτ hRτ
    intro v
    have he : (fun x => R (x, τ) * v.scalarLp x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => f x τ * v.scalarLp x) := hRτ.mono fun x hx => by
          dsimp only
          rw [hx]
    exact ⟨((hτ v).2.1).congr he, (hτ v).2.2.2.1.trans (integral_congr_ae he)⟩
  exact ⟨AR R, AR.le_of_opNorm_le hAR R, hF,
    Wiener.Replacement.givenForcing_cell_average hn p hp ho hb hf hbound (AR R)
      (hF.mono fun _ hτ v => (hτ v).2)⟩

/-- The same common AE set also works for the actual H inclusion, for every
Sobolev threshold at once. No time set is selected separately for a V test. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.givenForcingDual_toValueLp
    (F : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x => f x τ * v.scalarLp x) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        F τ v = ∫ x, f x τ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      ∀ hpSob : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        Integrable (fun x => f x τ * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hpSob x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        F τ v = ∫ x, f x τ * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hpSob x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  filter_upwards [hF] with τ hτ
  intro v hpSob
  have he : (fun x => f x τ * v.scalarLp x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => f x τ * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hpSob x)) := by
    filter_upwards [v.toValueLp_ae hpSob] with x hx
    rw [hx]
  exact ⟨((hτ v).1).congr he, (hτ v).2.trans (integral_congr_ae he)⟩

/-- The produced force energy is bounded directly by the original L-infinity
bound and cylinder volume. This includes the empty-domain case. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.givenForcingDual_energy_le
    (F : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : ‖F‖ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb *
      ‖(PParabolic.Existence.Internal.Replacement.givenForcing_memLp p hb hf hbound).toLp
        (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)‖) :
    (∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb) ^ p.conjugate *
        |M| ^ p.conjugate * (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).real Set.univ := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    dsimp [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]; infer_instance
  let R := (PParabolic.Existence.Internal.Replacement.givenForcing_memLp p hb hf hbound).toLp
    (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
  let : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  have hc : 0 ≤ p.conjugate := p.dual.pos.le
  have hFn : (∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ‖F‖ ^ p.conjugate := by
    simpa only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] using
      PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp (q := p.dual.q) ENNReal.ofReal_ne_top F
  have hRn : ‖R‖ ^ p.conjugate =
      ∫ xt, |f xt.1 xt.2| ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    rw [← show (∫ xt, ‖R xt‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ‖R‖ ^ p.conjugate from by
      simpa only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val] using
        PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp (q := p.dual.q) ENNReal.ofReal_ne_top R]
    apply integral_congr_ae
    filter_upwards [(PParabolic.Existence.Internal.Replacement.givenForcing_memLp p hb hf hbound).coeFn_toLp] with xt hxt
    rw [show R xt = f xt.1 xt.2 from hxt, Real.norm_eq_abs]
  have hi : Integrable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => |f xt.1 xt.2| ^ p.conjugate)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val, Real.norm_eq_abs] using
      (PParabolic.Existence.Internal.Replacement.givenForcing_memLp p hb hf hbound).integrable_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.mpr p.dual.pos) ENNReal.ofReal_ne_top
  have hr := integral_mono_ae hi (integrable_const (|M| ^ p.conjugate))
    (hbound.mono fun xt hxt => Real.rpow_le_rpow (abs_nonneg _) (hxt.trans (le_abs_self M)) hc)
  rw [integral_const, smul_eq_mul] at hr
  rw [hFn]
  calc
    _ ≤ (PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb * ‖R‖) ^ p.conjugate :=
      Real.rpow_le_rpow (norm_nonneg _) hF hc
    _ = (PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb) ^ p.conjugate *
        (∫ xt, |f xt.1 xt.2| ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      rw [Real.mul_rpow PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant_nonneg (norm_nonneg R), hRn]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hr
        (Real.rpow_nonneg (PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant_nonneg
          (hn := hn) (p := p) (ho := ho) (hb := hb)) p.conjugate)
      exact h.trans_eq (by ring)

/-- Assuming the StrongDual load identity `hF`, the literal loads satisfy a
coefficient-one contraction. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.sum_givenForcing_load_rpow_le
    (F : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : ∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val),
      PParabolic.Existence.Internal.Replacement.stepLoad (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst) =
        (t.val - s.val)⁻¹ • ∫ τ, F τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hbt : b < T) {K : ℕ} (hK : 0 < K) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K * (∑ k : Fin K,
      ‖PParabolic.Existence.Internal.Replacement.stepLoad (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb)
        (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))
        (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k))‖ ^ p.conjugate) ≤
      ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  simp_rw [hF, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]
  exact PParabolic.Existence.Internal.Replacement.sum_uniformTimeAverage_rpow_le hbt hK p.dual (Lp.memLp F)

end Wiener.Replacement
end
