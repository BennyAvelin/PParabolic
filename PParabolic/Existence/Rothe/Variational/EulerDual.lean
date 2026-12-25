/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Exact flux and Euler time-difference functionals on the source Dirichlet space. -/
module

public import PParabolic.Existence.Rothe.Variational.EulerEnergy
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletL1
public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Equation.Operator.Euler.ReactionPairing
import Mathlib.MeasureTheory.Function.Holder
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace
namespace Wiener.DirichletSpace.Internal
end Wiener.DirichletSpace.Internal


/-! The flux coefficient is exactly one. Some forcing estimates are stated
with an L¹ bound; the final estimates derive it from domain-dependent bounds. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Wiener

/-- The conjugate flux seminorm is exactly the gradient seminorm to power p-1. -/
theorem _root_.PParabolic.Existence.Internal.eLpNorm_pFlux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {n : ℕ} (p : PParabolic.Exponent) (F : α → PParabolic.HilbertVec n) :
    eLpNorm (fun x => PParabolic.Equation.pFlux p (F x)) (ENNReal.ofReal p.conjugate) μ =
      eLpNorm F p.q μ ^ (p.val - 1) := by
  have hr : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have he : ENNReal.ofReal p.conjugate * ENNReal.ofReal (p.val - 1) = p.q := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ p.conjugate from (Real.HolderConjugate.conjExponent p.one_lt).symm.nonneg)]
    congr 1
    change p.val / (p.val - 1) * (p.val - 1) = p.val
    exact div_mul_cancel₀ _ hr.ne'
  have hflux : Continuous (PParabolic.Equation.pFlux (n := n) p) :=
    PParabolic.Equation.Internal.continuous_pFlux p
  by_cases hF : AEStronglyMeasurable F μ
  swap
  · let p' : PParabolic.Exponent :=
      ⟨p.conjugate, (Real.HolderConjugate.conjExponent p.one_lt).symm.lt⟩
    have hinv (z : PParabolic.HilbertVec n) :
        PParabolic.Equation.pFlux p' (PParabolic.Equation.pFlux p z) = z := by
      by_cases hz : z = 0
      · simp [hz]
      have hnorm := norm_pos_iff.mpr hz
      change ‖PParabolic.Equation.pFlux p z‖ ^ (p'.val - 2) •
        PParabolic.Equation.pFlux p z = z
      rw [PParabolic.Equation.Internal.norm_pFlux, ← Real.rpow_mul hnorm.le]
      change ‖z‖ ^ ((p.val - 1) * (p'.val - 2)) • (‖z‖ ^ (p.val - 2) • z) = z
      rw [smul_smul, ← Real.rpow_add hnorm]
      have hexp : (p.val - 1) * (p'.val - 2) + (p.val - 2) = 0 := by
        change (p.val - 1) * (p.val / (p.val - 1) - 2) + (p.val - 2) = 0
        field_simp [hr.ne']
        <;> ring
      rw [hexp, Real.rpow_zero, one_smul]
    have hn : ¬ AEStronglyMeasurable (fun x => PParabolic.Equation.pFlux p (F x)) μ := fun h =>
      hF (by
        have hm := (PParabolic.Equation.Internal.continuous_pFlux (n := n) p').comp_aestronglyMeasurable h
        simpa only [Function.comp_def, hinv] using hm)
    rw [eLpNorm_of_not_aestronglyMeasurable hn, eLpNorm_of_not_aestronglyMeasurable hF,
      ENNReal.top_rpow_of_pos hr]
  calc
    _ = eLpNorm (fun x => ‖F x‖ ^ (p.val - 1)) (ENNReal.ofReal p.conjugate) μ := by
      apply eLpNorm_congr_norm_ae (hflux.comp_aestronglyMeasurable hF)
        (hF.norm.aemeasurable.pow_const (p.val - 1)).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x => by
        rw [PParabolic.Equation.Internal.norm_pFlux, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    _ = _ := by rw [eLpNorm_norm_rpow F hF hr, he]

/-- The actual conjugate Lp flux class has the exact expected norm. -/
theorem _root_.PParabolic.Existence.Internal.norm_pFlux_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (p : PParabolic.Exponent) (F : Lp (PParabolic.HilbertVec n) p.q μ) :
    ‖(PParabolic.Equation.Internal.memLp_pFlux p (Lp.memLp F)).toLp (fun x => PParabolic.Equation.pFlux p (F x))‖ =
      ‖F‖ ^ (p.val - 1) := by
  rw [Lp.norm_toLp, PParabolic.Existence.Internal.eLpNorm_pFlux, ← ENNReal.toReal_rpow, Lp.norm_def]

/-- Hölder's inequality with coefficient one for the literal flux pairing. -/
theorem _root_.PParabolic.Existence.Internal.abs_integral_pFlux_inner_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (p : PParabolic.Exponent) (F G : Lp (PParabolic.HilbertVec n) p.q μ) :
    |∫ x, inner ℝ (PParabolic.Equation.pFlux p (F x)) (G x) ∂μ| ≤ ‖F‖ ^ (p.val - 1) * ‖G‖ := by
  have hc : Real.HolderConjugate p.val p.conjugate :=
    Real.HolderConjugate.conjExponent p.one_lt
  let : ENNReal.HolderConjugate (ENNReal.ofReal p.conjugate) p.q := hc.ennrealOfReal.symm
  have hF := PParabolic.Equation.Internal.memLp_pFlux p (Lp.memLp F)
  have hG := Lp.memLp G
  have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (p := ENNReal.ofReal p.conjugate) (q := p.q) (r := 1) (inner ℝ) 1
    continuous_inner hF.aestronglyMeasurable hG.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simpa only [NNReal.coe_one, one_mul] using (norm_inner_le_norm (PParabolic.Equation.pFlux p (F x)) (G x)))
  simp only [ENNReal.coe_one, one_mul] at hh
  calc
    _ ≤ ∫ x, ‖inner ℝ (PParabolic.Equation.pFlux p (F x)) (G x)‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun x => inner ℝ (PParabolic.Equation.pFlux p (F x)) (G x))
    _ = (eLpNorm (fun x => inner ℝ (PParabolic.Equation.pFlux p (F x)) (G x)) 1 μ).toReal := by
      have hm := hF.aestronglyMeasurable.inner (𝕜 := ℝ) hG.aestronglyMeasurable
      rw [integral_norm_eq_lintegral_enorm hm, eLpNorm_one_eq_lintegral_eNorm hm]
    _ ≤ (eLpNorm (fun x => PParabolic.Equation.pFlux p (F x)) (ENNReal.ofReal p.conjugate) μ *
        eLpNorm G p.q μ).toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hG.eLpNorm_ne_top) hh
    _ = _ := by rw [ENNReal.toReal_mul, PParabolic.Existence.Internal.eLpNorm_pFlux, ← ENNReal.toReal_rpow,
      ← Lp.norm_def, ← Lp.norm_def]

namespace DirichletSpace
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Exact flux bound in the gradient norm of V. -/
private theorem abs_flux_pairing_le (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    |∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D| ≤
      ‖u‖ ^ (p.val - 1) * ‖v‖ :=
  PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p u.gradientLp v.gradientLp

/-- The flux pairing is linear in the entire V test. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.fluxLinear (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ] ℝ where
  toFun v := ∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  map_add' v w := by
    calc
      _ = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.gradientLp x)) (v.gradientLp x) +
          inner ℝ (PParabolic.Equation.pFlux p (u.gradientLp x)) (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add v.gradientLp w.gradientLp] with x hx
        rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_add, hx, Pi.add_apply, inner_add_right]
      _ = _ := integral_add (PParabolic.FunctionSpaces.DirichletSpace.integrable_flux_pairing hn ho hb p u v) (PParabolic.FunctionSpaces.DirichletSpace.integrable_flux_pairing hn ho hb p u w)
  map_smul' c v := by
    calc
      _ = ∫ x, c * inner ℝ (PParabolic.Equation.pFlux p (u.gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c v.gradientLp] with x hx
        rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_smul, hx, Pi.smul_apply, inner_smul_right]
      _ = _ := integral_const_mul c _

/-- The actual continuous dual flux functional, with no choice of representatives. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.fluxDual (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :=
  (PParabolic.FunctionSpaces.DirichletSpace.fluxLinear u).mkContinuous (‖u‖ ^ (p.val - 1)) fun v => by
    exact (Wiener.DirichletSpace.abs_flux_pairing_le u v : |PParabolic.FunctionSpaces.DirichletSpace.fluxLinear u v| ≤ _)

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.fluxDual_apply (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.fluxDual u v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.gradientLp x)) (v.gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D := rfl

/-- The operator norm retains the leading coefficient one. -/
private theorem norm_fluxDual_le (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    ‖PParabolic.FunctionSpaces.DirichletSpace.fluxDual u‖ ≤ ‖u‖ ^ (p.val - 1) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (norm_nonneg _) _) _

/-- Literal scalar L2 pairing with arbitrary previous L2 data, as a linear map. -/
def _root_.PParabolic.Existence.Internal.Legacy.DirichletSpace.timeDifferenceLinear (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ] ℝ where
  toFun v := h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))
  map_add' v w := by rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_add, inner_add_right, mul_add]
  map_smul' c v := by
    simp only [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.timeDifferenceLinear_apply
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Existence.Internal.Legacy.DirichletSpace.timeDifferenceLinear hp h q u v = h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) := rfl

/-! Some estimates below are stated for a supplied L¹ constant. -/
namespace Internal

/-- The original evaluated reaction is integrable against every V test. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.Internal.Internal.integrable_reaction_pairing
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (fun x => f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.integrable_mul_value (hf := hf) (Lp.aestronglyMeasurable _) (Lp.memLp _))

/-- Bound the original reaction using a supplied genuine L1 embedding estimate. -/
private theorem abs_reaction_pairing_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {C1 M : ℝ} (hM : 0 ≤ M)
    (hL1 : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∫ x, |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ C1 * ‖v‖)
    {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f)
    (u v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    |∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D| ≤ C1 * M * ‖v‖ := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hv : Integrable (fun x => |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)|) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))).integrable (by norm_num)).abs
  calc
    _ ≤ ∫ x, |f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, M * |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_mono_ae (PParabolic.FunctionSpaces.DirichletSpace.Internal.Internal.integrable_reaction_pairing hp hf u v).abs (hv.const_mul M)
      filter_upwards [hf.2] with x hx
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hx.1 _) (abs_nonneg _)
    _ = M * (∫ x, |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D) := integral_const_mul M _
    _ ≤ M * (C1 * ‖v‖) := mul_le_mul_of_nonneg_left (hL1 v) hM
    _ = _ := by ring

/-- The equation itself bounds this particular L2 datum on every V test. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.Internal.Internal.abs_timeDifferenceLinear_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {C1 M : ℝ} (hM : 0 ≤ M)
    (hL1 : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∫ x, |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ C1 * ‖v‖)
    {h : ℝ} {q : PParabolic.FunctionSpaces.ValueLp D} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hu : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) + PParabolic.FunctionSpaces.DirichletSpace.fluxDual u v =
        ∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    |PParabolic.Existence.Internal.Legacy.DirichletSpace.timeDifferenceLinear hp h q u v| ≤ (‖u‖ ^ (p.val - 1) + C1 * M) * ‖v‖ := by
  have he : PParabolic.Existence.Internal.Legacy.DirichletSpace.timeDifferenceLinear hp h q u v =
      (∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) - PParabolic.FunctionSpaces.DirichletSpace.fluxDual u v :=
    eq_sub_of_add_eq (hu v)
  rw [he]
  calc
    _ ≤ |∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D| +
        |PParabolic.FunctionSpaces.DirichletSpace.fluxDual u v| := abs_sub _ _
    _ ≤ C1 * M * ‖v‖ + ‖u‖ ^ (p.val - 1) * ‖v‖ :=
      add_le_add (Wiener.DirichletSpace.Internal.abs_reaction_pairing_le hp hM hL1 hf u v) (Wiener.DirichletSpace.abs_flux_pairing_le u v)
    _ = _ := by ring

/-- The literal L2 difference/h becomes a continuous dual element using its
actual Euler equation. No general H-to-dual embedding is assumed. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.Internal.Internal.timeDifferenceDual
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {C1 M : ℝ} (hM : 0 ≤ M)
    (hL1 : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∫ x, |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ C1 * ‖v‖)
    {h : ℝ} {q : PParabolic.FunctionSpaces.ValueLp D} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hu : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) + PParabolic.FunctionSpaces.DirichletSpace.fluxDual u v =
        ∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :=
  (PParabolic.Existence.Internal.Legacy.DirichletSpace.timeDifferenceLinear hp h q u).mkContinuous (‖u‖ ^ (p.val - 1) + C1 * M)
    (PParabolic.FunctionSpaces.DirichletSpace.Internal.Internal.abs_timeDifferenceLinear_le hp hM hL1 hf u hu)

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.Internal.Internal.timeDifferenceDual_apply
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {C1 M : ℝ} (hM : 0 ≤ M)
    (hL1 : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∫ x, |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ C1 * ‖v‖)
    {h : ℝ} {q : PParabolic.FunctionSpaces.ValueLp D} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hu : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) + PParabolic.FunctionSpaces.DirichletSpace.fluxDual u v =
        ∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.DirichletSpace.Internal.Internal.timeDifferenceDual hp hM hL1 hf u hu v =
      h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) := rfl

/-- Exact dual norm estimate, assuming the displayed L¹ bound. -/
private theorem norm_timeDifferenceDual_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {C1 M : ℝ} (hC1 : 0 ≤ C1) (hM : 0 ≤ M)
    (hL1 : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∫ x, |(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)| ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ C1 * ‖v‖)
    {h : ℝ} {q : PParabolic.FunctionSpaces.ValueLp D} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hu : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) + PParabolic.FunctionSpaces.DirichletSpace.fluxDual u v =
        ∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    ‖PParabolic.FunctionSpaces.DirichletSpace.Internal.Internal.timeDifferenceDual hp hM hL1 hf u hu‖ ≤ ‖u‖ ^ (p.val - 1) + C1 * M :=
  LinearMap.mkContinuous_norm_le _
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hC1 hM)) _

end Internal

end DirichletSpace
variable {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (p : PParabolic.Exponent)

/-- One domain-dependent constant supplies the unique literal dual time difference.
The actual L1 estimate is produced internally, before every mesh and datum. -/
theorem _root_.PParabolic.Existence.Internal.exists_euler_time_difference_dual_constant :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (h M : ℝ), 0 ≤ M → ∀ (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ → ℝ)
      (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb), PParabolic.Equation.IsBoundedNonincreasingReaction D M f →
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h q f u →
      ∃! d : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
        (∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
          d v = h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
        ‖d‖ ≤ ‖u‖ ^ (p.val - 1) + C₁ * M := by
  obtain ⟨C₁, hC₁, hL⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_integral_abs_toValueLp_le hn p ho hb
  refine ⟨C₁, hC₁, ?_⟩
  intro hp h M hM q f u hf hu
  have he : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) + u.fluxDual v =
        ∫ x, f x ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp x)) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    intro v
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.fluxDual_apply] using hu v
  let d := PParabolic.FunctionSpaces.DirichletSpace.Internal.Internal.timeDifferenceDual hp hM (hL hp) hf u he
  refine ⟨d, ⟨fun _ => rfl,
    Wiener.DirichletSpace.Internal.norm_timeDifferenceDual_le hp hC₁ hM (hL hp) hf u he⟩, ?_⟩
  intro d' hd'
  ext v
  exact (hd'.1 v).trans (PParabolic.FunctionSpaces.DirichletSpace.Internal.Internal.timeDifferenceDual_apply hp hM (hL hp) hf u he v).symm

/-- The original real bound also gives a dual time difference on null domains;
no sign condition is imposed on the reaction data. -/
theorem _root_.PParabolic.Existence.Internal.exists_euler_time_difference_dual_constant_real :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
      (h M : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ → ℝ)
      (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb), PParabolic.Equation.IsBoundedNonincreasingReaction D M f →
      PParabolic.Existence.Internal.SatisfiesDirichletEulerEquation hn ho hb p hp h q f u →
      ∃! d : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
        (∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
          d v = h⁻¹ * inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := u) hp) - q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))) ∧
        ‖d‖ ≤ ‖u‖ ^ (p.val - 1) + C₁ * |M| := by
  obtain ⟨C₁, hC₁, hE⟩ := PParabolic.Existence.Internal.exists_euler_time_difference_dual_constant hn ho hb p
  refine ⟨C₁, hC₁, ?_⟩
  intro hp h M q f u hf hu
  have hf' : PParabolic.Equation.IsBoundedNonincreasingReaction D |M| f :=
    ⟨hf.1, hf.2.mono fun _ hx => ⟨fun r => (hx.1 r).trans (le_abs_self M), hx.2⟩⟩
  exact hE hp h |M| (abs_nonneg M) q f u hf' hu

end Wiener
end
