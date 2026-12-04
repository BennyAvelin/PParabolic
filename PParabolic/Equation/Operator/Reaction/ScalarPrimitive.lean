/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod


/-! The literal signed scalar primitive used in the Euler-step reaction energy.-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace Wiener

/-- The signed primitive from zero, including negative upper endpoints. -/
noncomputable def _root_.PParabolic.Equation.Internal.scalarPrimitive (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, f r

@[simp] theorem _root_.PParabolic.Equation.Internal.scalarPrimitive_zero (f : ℝ → ℝ) : PParabolic.Equation.Internal.scalarPrimitive f 0 = 0 :=
  intervalIntegral.integral_same

/-- FTC for every scalar endpoint of a continuous section. -/
private theorem scalarPrimitive_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (PParabolic.Equation.Internal.scalarPrimitive f) (f s) s :=
  (hf.integral_hasStrictDerivAt 0 s).hasDerivAt

/-- A continuous section has a continuous signed primitive. -/
private theorem scalarPrimitive_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (PParabolic.Equation.Internal.scalarPrimitive f) := by
  have hd : Differentiable ℝ (PParabolic.Equation.Internal.scalarPrimitive f) :=
    fun s => (scalarPrimitive_hasDerivAt hf s).differentiableAt
  exact hd.continuous

/-- Subtracting primitive values gives the signed interval integral. -/
private theorem scalarPrimitive_sub {f : ℝ → ℝ} (hf : Continuous f) (s t : ℝ) :
    PParabolic.Equation.Internal.scalarPrimitive f s - PParabolic.Equation.Internal.scalarPrimitive f t = ∫ r in t..s, f r :=
  intervalIntegral.integral_interval_sub_left
    (hf.intervalIntegrable 0 s) (hf.intervalIntegrable 0 t)

/-- The source affine substitution holds for every signed endpoint. -/
theorem _root_.PParabolic.Equation.Internal.scalarPrimitive_eq_mul_integral_unit (f : ℝ → ℝ) (s : ℝ) :
    PParabolic.Equation.Internal.scalarPrimitive f s = s * ∫ θ in (0 : ℝ)..1, f (θ * s) := by
  simpa only [PParabolic.Equation.Internal.scalarPrimitive, smul_eq_mul, zero_mul, one_mul] using
    (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) f s).symm

/-- An actual uniform bound on the section controls every primitive increment. -/
theorem _root_.PParabolic.Equation.Internal.scalarPrimitive_abs_sub_le {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hbound : ∀ r, |f r| ≤ M) (s t : ℝ) :
    |PParabolic.Equation.Internal.scalarPrimitive f s - PParabolic.Equation.Internal.scalarPrimitive f t| ≤ M * |s - t| := by
  rw [Wiener.scalarPrimitive_sub hf]
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s) (f := f)
      (C := M) (fun r _ => by simpa only [Real.norm_eq_abs] using hbound r)

/-- The primitive vanishes at zero and has the same uniform linear bound. -/
theorem _root_.PParabolic.Equation.Internal.scalarPrimitive_abs_le {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hbound : ∀ r, |f r| ≤ M) (s : ℝ) :
    |PParabolic.Equation.Internal.scalarPrimitive f s| ≤ M * |s| := by
  simpa only [PParabolic.Equation.Internal.scalarPrimitive_zero, sub_zero] using
    PParabolic.Equation.Internal.scalarPrimitive_abs_sub_le hf hbound s 0

/-- Uniform domination for every nonzero directional difference quotient. -/
theorem _root_.PParabolic.Equation.Internal.scalarPrimitive_abs_directional_quotient_le {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hbound : ∀ r, |f r| ≤ M) (s v : ℝ) {t : ℝ} (ht : t ≠ 0) :
    |(PParabolic.Equation.Internal.scalarPrimitive f (s + t * v) - PParabolic.Equation.Internal.scalarPrimitive f s) / t| ≤ M * |v| := by
  rw [abs_div, div_le_iff₀ (abs_pos.mpr ht)]
  calc
    |PParabolic.Equation.Internal.scalarPrimitive f (s + t * v) - PParabolic.Equation.Internal.scalarPrimitive f s| ≤ M * |s + t * v - s| :=
      PParabolic.Equation.Internal.scalarPrimitive_abs_sub_le hf hbound (s + t * v) s
    _ = M * |v| * |t| := by
      rw [add_sub_cancel_left, abs_mul]
      ring

/-- Antitone continuous sections give genuinely concave primitives. -/
theorem _root_.PParabolic.Equation.Internal.scalarPrimitive_concaveOn {f : ℝ → ℝ} (hf : Continuous f)
    (hanti : Antitone f) : ConcaveOn ℝ Set.univ (PParabolic.Equation.Internal.scalarPrimitive f) := by
  apply Antitone.concaveOn_univ_of_deriv
    (fun s => (Wiener.scalarPrimitive_hasDerivAt hf s).differentiableAt)
  intro s t hst
  rw [(Wiener.scalarPrimitive_hasDerivAt hf s).deriv,
    (Wiener.scalarPrimitive_hasDerivAt hf t).deriv]
  exact hanti hst

/-- (manuscript, `supp:lem:reaction-repair`): For the same set and repaired reaction,
construct the measurable signed primitive and prove its all-graph identity, global
bounds, and concavity.
-/
theorem _root_.PParabolic.Equation.Internal.measurable_scalarPrimitive_and_ae_eq_of_repair
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g gtilde : X → ℝ → ℝ) (M : ℝ) (E : Set X)
    (hEfull : μ Eᶜ = 0)
    (hrepair : ∀ x ∈ E, ∀ r, gtilde x r = g x r ∧ |gtilde x r| ≤ M)
    (hregular : ∀ x, Continuous (gtilde x) ∧ Antitone (gtilde x) ∧
      ∀ r, |gtilde x r| ≤ max M 0)
    (hjoint : Measurable (fun z : X × ℝ => gtilde z.1 z.2)) :
    Measurable (fun xs : X × ℝ => ∫ r in (0 : ℝ)..xs.2, gtilde xs.1 r) ∧
      (∀ x ∈ E, ∀ s, (∫ r in (0 : ℝ)..s, gtilde x r) =
        ∫ r in (0 : ℝ)..s, g x r) ∧
      (∀ w : X → ℝ,
        (fun x => gtilde x (w x)) =ᵐ[μ] (fun x => g x (w x)) ∧
        (fun x => ∫ r in (0 : ℝ)..w x, gtilde x r) =ᵐ[μ]
          (fun x => ∫ r in (0 : ℝ)..w x, g x r)) ∧
      (∀ x s r, |(∫ a in (0 : ℝ)..s, gtilde x a) -
          (∫ a in (0 : ℝ)..r, gtilde x a)| ≤ max M 0 * |s-r|) ∧
      (∀ x s, |∫ a in (0 : ℝ)..s, gtilde x a| ≤ max M 0 * |s|) ∧
      (∀ x, ConcaveOn ℝ univ (fun s => ∫ r in (0 : ℝ)..s, gtilde x r)) := by
  have hparam : Measurable (fun z : (X × ℝ) × ℝ =>
      gtilde z.1.1 (z.2 * z.1.2)) :=
    hjoint.comp ((measurable_fst.fst).prodMk (measurable_snd.mul measurable_fst.snd))
  have hint : Measurable (fun z : X × ℝ =>
      ∫ θ, gtilde z.1 (θ * z.2)
        ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    (hparam.stronglyMeasurable.integral_prod_right').measurable
  have hprimitive : Measurable (fun z : X × ℝ =>
      PParabolic.Equation.Internal.scalarPrimitive (gtilde z.1) z.2) := by
    convert measurable_snd.mul hint using 1
    funext z
    exact (PParabolic.Equation.Internal.scalarPrimitive_eq_mul_integral_unit
      (gtilde z.1) z.2).trans
        (congrArg (fun r : ℝ => z.2 * r)
          (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [PParabolic.Equation.Internal.scalarPrimitive] using hprimitive
  · intro x hx s
    have hfun : gtilde x = g x := funext fun r => (hrepair x hx r).1
    exact congrArg (fun f : ℝ → ℝ => ∫ r in (0 : ℝ)..s, f r) hfun
  · intro w
    constructor
    · filter_upwards [ae_iff.mpr hEfull] with x hx
      exact (hrepair x hx (w x)).1
    · filter_upwards [ae_iff.mpr hEfull] with x hx
      exact congrArg (fun f : ℝ → ℝ => ∫ r in (0 : ℝ)..w x, f r)
        (funext fun r => (hrepair x hx r).1)
  · intro x s r
    exact PParabolic.Equation.Internal.scalarPrimitive_abs_sub_le
      (hregular x).1 (hregular x).2.2 s r
  · intro x s
    exact PParabolic.Equation.Internal.scalarPrimitive_abs_le
      (hregular x).1 (hregular x).2.2 s
  · intro x
    exact PParabolic.Equation.Internal.scalarPrimitive_concaveOn
      (hregular x).1 (hregular x).2.1

/-- The negative primitive is convex on the entire scalar line. -/
private theorem scalarPrimitive_neg_convexOn {f : ℝ → ℝ} (hf : Continuous f)
    (hanti : Antitone f) :
    ConvexOn ℝ Set.univ (fun s => -PParabolic.Equation.Internal.scalarPrimitive f s) :=
  (PParabolic.Equation.Internal.scalarPrimitive_concaveOn hf hanti).neg

/-- Directional scalar differentiation for the affine variations. -/
theorem _root_.PParabolic.Equation.Internal.scalarPrimitive_hasDerivAt_affine {f : ℝ → ℝ} (hf : Continuous f)
    (s v t : ℝ) :
    HasDerivAt (fun τ => PParabolic.Equation.Internal.scalarPrimitive f (s + τ * v)) (f (s + t * v) * v) t := by
  simpa only [Function.comp_apply, id_eq, one_mul] using!
    (Wiener.scalarPrimitive_hasDerivAt hf (s + t * v)).comp t
      (((hasDerivAt_id t).mul_const v).const_add s)

/-- The directional difference quotient converges through both signs of the parameter. -/
theorem _root_.PParabolic.Equation.Internal.scalarPrimitive_directional_quotient_tendsto {f : ℝ → ℝ} (hf : Continuous f)
    (s v : ℝ) :
    Filter.Tendsto
      (fun t => (PParabolic.Equation.Internal.scalarPrimitive f (s + t * v) - PParabolic.Equation.Internal.scalarPrimitive f s) / t)
      (𝓝[≠] 0) (𝓝 (f s * v)) := by
  have ht := (PParabolic.Equation.Internal.scalarPrimitive_hasDerivAt_affine hf s v 0).tendsto_slope
  have heq : slope (fun τ => PParabolic.Equation.Internal.scalarPrimitive f (s + τ * v)) 0 =
      (fun t => (PParabolic.Equation.Internal.scalarPrimitive f (s + t * v) - PParabolic.Equation.Internal.scalarPrimitive f s) / t) := by
    funext t
    simp only [slope_def_field, zero_mul, add_zero, sub_zero]
  rw [heq] at ht
  simpa only [zero_mul, add_zero] using ht

/-- FTC along an arbitrary affine scalar variation, with signed endpoints. -/
private theorem scalarPrimitive_affine_sub_eq_integral {f : ℝ → ℝ} (hf : Continuous f)
    (s v a b : ℝ) :
    PParabolic.Equation.Internal.scalarPrimitive f (s + b * v) - PParabolic.Equation.Internal.scalarPrimitive f (s + a * v) =
      ∫ t in a..b, f (s + t * v) * v := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => PParabolic.Equation.Internal.scalarPrimitive_hasDerivAt_affine hf s v t)
  exact ((hf.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
    continuous_const).intervalIntegrable a b

end Wiener
