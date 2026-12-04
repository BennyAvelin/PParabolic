/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Analysis.ConjugateExponent
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.OpenPos
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandCore
public import PParabolic.Analysis.EuclideanMidpointCauchy
public import PParabolic.Analysis.LipschitzBoundary
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import PParabolic.Analysis.QuadraticMidpointCauchy
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletL1
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceOperations
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Smooth-path ingredients of the source energy-path proof. These theorems
prove the ordinary smooth energy identity and the source average-point estimate
on the actual closed source times, and uniqueness of continuous representatives.
They do not produce an H representative of a raw profile. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution
variable {b T : ℝ}

/-- Transport of the literal source slice integral to the real interval integral,
including closed endpoints and an interval of zero length. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.timeSlice_integral_eq_intervalIntegral
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) (f : ℝ → X) :
    (∫ τ, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = ∫ x in s.val..t.val, f x := by
  change (∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  rw [← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)]
  have hi : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun τ => f τ.val) τ) =
      fun τ => (Ioc s.val t.val).indicator f τ.val := by
    funext τ
    exact Set.indicator_comp_right (s := Ioc s.val t.val)
      (g := f) (x := τ) (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
  rw [hi]
  change (∫ τ : Ioo b T, (Ioc s.val t.val).indicator f τ.val
    ∂volume.comap (Subtype.val : Ioo b T → ℝ)) = _
  rw [integral_subtype_comap measurableSet_Ioo, setIntegral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hst]
  apply setIntegral_congr_set
  filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := s.val) (b := t.val)] with x hx
  apply propext
  change (x ∈ Ioo b T ∩ Ioc s.val t.val) ↔ x ∈ Ioc s.val t.val
  constructor
  · exact And.right
  · intro h
    have h' := (Iff.of_eq hx).mpr h
    exact ⟨⟨lt_of_le_of_lt s.property.1 h'.1,
      lt_of_lt_of_le h'.2 t.property.2⟩, h⟩

/-- A continuous profile on the closed source interval belongs to every time Lq. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction {X : Type*} [NormedAddCommGroup X]
    {f : ℝ → X} (hf : Continuous f) (q : ℝ≥0∞) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc b T) hf.continuousOn
  exact MemLp.of_bound (hf.comp continuous_subtype_val).aestronglyMeasurable C
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

/-- Actual Hölder estimate for the product of two possibly different Banach norms. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_mul_norm_le_time_Lp
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] (p : PParabolic.Exponent)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → X} {z : PParabolic.FunctionSpaces.Evolution.Time b T → Y}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (∫ τ, ‖d τ‖ * ‖z τ‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      (eLpNorm d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
        (eLpNorm z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg p.real_holder_conjugate.symm
    (Eventually.of_forall fun t => norm_nonneg (d t))
    (Eventually.of_forall fun t => norm_nonneg (z t)) hd.norm hz.norm
  rw [hd.eLpNorm_eq_integral_rpow_norm p.dual.q_ne_zero p.dual.q_lt_top.ne,
    hz.eLpNorm_eq_integral_rpow_norm p.q_ne_zero p.q_lt_top.ne,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  simpa only [PParabolic.Exponent.q_toReal, PParabolic.Exponent.dual_val, one_div] using hH

/-- Continuous closed paths with equal AE interior values agree at all times,
including both endpoints. The actual time measure has full support on the open
interval, and that interval is dense in the closed interval. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    (hbt : b < T) (u v : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X))
    (huv : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) : u = v := by
  let : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  have he := Measure.eq_of_ae_eq huv
    (u.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T))
    (v.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T))
  have hdense : DenseRange (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    change DenseRange (Set.inclusion (Ioo_subset_Icc_self : Ioo b T ⊆ Icc b T))
    rw [denseRange_inclusion_iff, closure_Ioo hbt.ne]
  exact DFunLike.ext' (hdense.equalizer u.continuous v.continuous he)

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Ordinary differentiation in H gives the exact canonical dual pairing for
an actual smooth V-valued path, with no assumed chain rule. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_smooth_gelfand_energy
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {f : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    HasDerivAt (fun t => (1 / 2 : ℝ) * ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f t)‖ ^ 2)
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (deriv f x)) (f x)) x := by
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  have hJ : HasDerivAt (fun t => J (f t)) (J (deriv f x)) x :=
    J.hasFDerivAt.comp_hasDerivAt x ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)
  have hN := hJ.norm_sq.const_mul (1 / 2 : ℝ)
  have he : (1 / 2 : ℝ) * (2 * inner ℝ (J (f x)) (J (deriv f x))) =
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (deriv f x)) (f x) := by
    change (1 / 2 : ℝ) * (2 * inner ℝ (J (f x)) (J (deriv f x))) =
      inner ℝ (J (deriv f x)) (J (f x))
    rw [real_inner_comm (J (deriv f x))]
    ring
  rw [he] at hN
  exact hN

/-- The smooth energy identity uses the actual source measures and canonical
pairing, at every ordered pair of closed times. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.smooth_gelfand_energy_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {f : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    (1 / 2 : ℝ) * ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f t.val)‖ ^ 2 -
      (1 / 2 : ℝ) * ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f s.val)‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (deriv f τ.val)) (f τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice_integral_eq_intervalIntegral s t hst (fun x =>
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (deriv f x)) (f x))]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => PParabolic.FunctionSpaces.Internal.Evolution.hasDerivAt_smooth_gelfand_energy hp hf x)
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  have hc : Continuous (fun x => inner ℝ (J (deriv f x)) (J (f x))) :=
    (J.continuous.comp (hf.continuous_deriv (by norm_num))).inner
      (J.continuous.comp hf.continuous)
  exact hc.intervalIntegrable _ _

/-- A smooth energy difference is bounded by the full source-time integral of
the actual canonical derivative norm times the original V norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.smooth_gelfand_norm_sq_sub_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {f : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f t.val)‖ ^ 2 -
      ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f s.val)‖ ^ 2 ≤
      2 * ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (deriv f τ.val))‖ * ‖f τ.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  let I := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
  let d : ℝ → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) := fun r => I (J (deriv f r))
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
  · have he := PParabolic.FunctionSpaces.Internal.Evolution.smooth_gelfand_energy_identity hp hf s t hst
    have hbnd := (le_abs_self _).trans (hslice s t)
    change (1 / 2 : ℝ) * ‖J (f t.val)‖ ^ 2 - (1 / 2 : ℝ) * ‖J (f s.val)‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, d τ.val (f τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t at he
    change ‖J (f t.val)‖ ^ 2 - ‖J (f s.val)‖ ^ 2 ≤
      2 * ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖d τ.val‖ * ‖f τ.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
    linarith only [he, hbnd]
  · have he := PParabolic.FunctionSpaces.Internal.Evolution.smooth_gelfand_energy_identity hp hf t s hts
    have hbnd := (neg_le_abs _).trans (hslice t s)
    change (1 / 2 : ℝ) * ‖J (f s.val)‖ ^ 2 - (1 / 2 : ℝ) * ‖J (f t.val)‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, d τ.val (f τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t s at he
    change ‖J (f t.val)‖ ^ 2 - ‖J (f s.val)‖ ^ 2 ≤
      2 * ∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖d τ.val‖ * ‖f τ.val‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
    linarith only [he, hbnd]

/-- The average-point Cauchy estimate from the source proof, derived from the
ordinary smooth energy identity and actual Hölder inequality. It holds at every
closed time, hence bounds the supremum, without assuming any Cauchy estimate. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.smooth_gelfand_norm_sq_le_average_add_Lp
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {f : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f t.val)‖ ^ 2 ≤
      (T - b)⁻¹ * (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (f τ.val)‖ ^ 2
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      2 * (eLpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (deriv f τ.val))) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal *
        (eLpNorm (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => f τ.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal := by
  let J := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp
  let I := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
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
  have he := PParabolic.FunctionSpaces.Internal.Evolution.smooth_gelfand_norm_sq_sub_le hp hf (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) t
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

end Wiener.Evolution
end
