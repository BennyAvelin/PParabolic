/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.CanonicalDual
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.AbstractEnergy
end Wiener.Evolution.AbstractEnergy


/-! Internal smooth-path ingredients for the abstract energy proof at
profiles; they do not assert the existence of approximations or the raw
energy-path theorem. The map below is the literal canonical dual inclusion. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution.AbstractEnergy
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b T : ℝ} {p : PParabolic.Exponent}

/-- Ordinary differentiation in H gives the exact canonical dual pairing for
an actual smooth V-valued path, with no assumed chain rule. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hasDerivAt_smooth_gelfand_energy
    (j : V →L[ℝ] H)
    {f : ℝ → V} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    HasDerivAt (fun t => (1 / 2 : ℝ) * ‖j (f t)‖ ^ 2)
      (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv f x)) (f x)) x := by
  let J := j
  have hJ : HasDerivAt (fun t => J (f t)) (J (deriv f x)) x :=
    J.hasFDerivAt.comp_hasDerivAt x ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)
  have hN := hJ.norm_sq.const_mul (1 / 2 : ℝ)
  have he : (1 / 2 : ℝ) * (2 * inner ℝ (J (f x)) (J (deriv f x))) =
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (j (deriv f x)) (f x) := by
    change (1 / 2 : ℝ) * (2 * inner ℝ (J (f x)) (J (deriv f x))) =
      inner ℝ (J (deriv f x)) (J (f x))
    rw [real_inner_comm (J (deriv f x))]
    ring
  rw [he] at hN
  exact hN

/-- The smooth energy identity uses the actual source measures and canonical
pairing, at every ordered pair of closed times. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smooth_gelfand_energy_identity
    (j : V →L[ℝ] H)
    {f : ℝ → V} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    (1 / 2 : ℝ) * ‖j (f t.val)‖ ^ 2 -
      (1 / 2 : ℝ) * ‖j (f s.val)‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (j (deriv f τ.val)) (f τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice_integral_eq_intervalIntegral s t hst (fun x =>
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
      (j (deriv f x)) (f x))]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hasDerivAt_smooth_gelfand_energy j hf x)
  let J := j
  have hc : Continuous (fun x => inner ℝ (J (deriv f x)) (J (f x))) :=
    (J.continuous.comp (hf.continuous_deriv (by norm_num))).inner
      (J.continuous.comp hf.continuous)
  exact hc.intervalIntegrable _ _

/-- A smooth energy difference is bounded by the full source-time integral of
the actual canonical derivative norm times the original V norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smooth_gelfand_norm_sq_sub_le
    (j : V →L[ℝ] H)
    {f : ℝ → V} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    ‖j (f t.val)‖ ^ 2 -
      ‖j (f s.val)‖ ^ 2 ≤
      2 * ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (j (deriv f τ.val))‖ * ‖f τ.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let J := j
  let I := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
  let d : ℝ → StrongDual ℝ (V) := fun r => I (J (deriv f r))
  have hd : Continuous d := I.continuous.comp (J.continuous.comp (hf.continuous_deriv (by norm_num)))
  have hprod : Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ‖d τ.val‖ * ‖f τ.val‖) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) (hd.norm.mul hf.continuous.norm) 1).integrable le_rfl
  have hpair : Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => d τ.val (f τ.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hprod.mono' ((hd.clm_apply hf.continuous).comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun τ => (d τ.val).le_opNorm (f τ.val))
  have hslice (a c : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      |∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, d τ.val (f τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure a c| ≤
        ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖d τ.val‖ * ‖f τ.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    calc
      _ ≤ ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖d τ.val (f τ.val)‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure a c :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖d τ.val‖ * ‖f τ.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure a c :=
        integral_mono_ae hpair.integrableOn.norm hprod.integrableOn
          (Eventually.of_forall fun τ => (d τ.val).le_opNorm (f τ.val))
      _ ≤ ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖d τ.val‖ * ‖f τ.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
        setIntegral_le_integral hprod (Eventually.of_forall fun _ => by positivity)
  rcases le_total s.val t.val with hst | hts
  · have he := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smooth_gelfand_energy_identity j hf s t hst
    have hbnd := (le_abs_self _).trans (hslice s t)
    change (1 / 2 : ℝ) * ‖J (f t.val)‖ ^ 2 - (1 / 2 : ℝ) * ‖J (f s.val)‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, d τ.val (f τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t at he
    change ‖J (f t.val)‖ ^ 2 - ‖J (f s.val)‖ ^ 2 ≤
      2 * ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖d τ.val‖ * ‖f τ.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
    linarith only [he, hbnd]
  · have he := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smooth_gelfand_energy_identity j hf t s hts
    have hbnd := (neg_le_abs _).trans (hslice t s)
    change (1 / 2 : ℝ) * ‖J (f s.val)‖ ^ 2 - (1 / 2 : ℝ) * ‖J (f t.val)‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, d τ.val (f τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t s at he
    change ‖J (f t.val)‖ ^ 2 - ‖J (f s.val)‖ ^ 2 ≤
      2 * ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖d τ.val‖ * ‖f τ.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
    linarith only [he, hbnd]

/-- The average-point Cauchy estimate from the source proof, derived from the
ordinary smooth energy identity and actual Hölder inequality. It holds at every
closed time, hence bounds the supremum, without assuming any Cauchy estimate. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smooth_gelfand_norm_sq_le_average_add_Lp
    (j : V →L[ℝ] H) (hbt : b < T)
    {f : ℝ → V} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    ‖j (f t.val)‖ ^ 2 ≤
      (T - b)⁻¹ * (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖j (f τ.val)‖ ^ 2
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      2 * (eLpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
          (j (deriv f τ.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
        (eLpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => f τ.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
  let J := j
  let I := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
  have hμ : PParabolic.FunctionSpaces.Evolution.timeMeasure b T ≠ 0 := by
    intro he
    have hu : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) univ ≠ 0 := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hbt)).ne'
    exact hu (by rw [he]; rfl)
  have hsq := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) ((J.continuous.comp hf.continuous).norm.pow 2) 1).integrable le_rfl
  obtain ⟨s, hs⟩ := exists_le_average hμ hsq
  rw [average_eq, smul_eq_mul] at hs
  have hm : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real univ = T - b := by
    rw [Measure.real, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hbt).le]
  rw [hm] at hs
  change ‖J (f s.val)‖ ^ 2 ≤ (T - b)⁻¹ *
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖J (f τ.val)‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) at hs
  have he := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.smooth_gelfand_norm_sq_sub_le j hf (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) t
  have hd := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T)
    (I.continuous.comp (J.continuous.comp (hf.continuous_deriv (by norm_num)))) p.dual.q
  have hz := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) hf.continuous p.q
  have hH := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_mul_norm_le_time_Lp p hd hz
  dsimp only [Function.comp_def] at hH
  change ‖J (f t.val)‖ ^ 2 - ‖J (f s.val)‖ ^ 2 ≤
    2 * ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖I (J (deriv f τ.val))‖ * ‖f τ.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T at he
  change ‖J (f t.val)‖ ^ 2 ≤ (T - b)⁻¹ * (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖J (f τ.val)‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
    2 * (eLpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => I (J (deriv f τ.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
      (eLpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => f τ.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal
  linarith only [hs, he, hH]

end Wiener.Evolution.AbstractEnergy
end
