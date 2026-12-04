/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.Analysis.LpDuality.RadonNikodym
public import PParabolic.Analysis.LpDuality.ConjugateIntegrability
namespace Wiener
end Wiener
namespace Wiener.LpDuality
end Wiener.LpDuality


/-! Actual finite-measure real Lp dual representation for every finite exponent greater than one. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Classical

namespace Wiener.LpDuality

/-- The canonical continuous linear functional given by the integral of a product.
This definition is the ordinary Mathlib bilinear integral pairing. -/
noncomputable def _root_.PParabolic.Analysis.Internal.LpDuality.integralPairing {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (p : PParabolic.Exponent) (g : Lp ℝ p.dual.q μ) : Lp ℝ p.q μ →L[ℝ] ℝ :=
  letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q g

/-- The value of the canonical pairing is exactly the integral of the product. -/
theorem _root_.PParabolic.Analysis.Internal.LpDuality.integralPairing_apply {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (p : PParabolic.Exponent) (g : Lp ℝ p.dual.q μ) (h : Lp ℝ p.q μ) :
    PParabolic.Analysis.Internal.LpDuality.integralPairing p g h = ∫ x, g x * h x ∂μ := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  exact ContinuousLinearMap.lpPairing_eq_integral (ContinuousLinearMap.mul ℝ ℝ) g h

/-- Every continuous real linear functional on finite-measure scalar `Lp`,
for any finite real exponent strictly greater than one, is integration against
an actual conjugate-`Lp` member. The sharp bound has coefficient exactly one.
The proof constructs a signed measure from `T`, takes its RN derivative,
proves conjugate integrability by bounded radial tests, and uses simple-function density. -/
theorem _root_.PParabolic.Analysis.Internal.LpDuality.exists_integral_representation {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (T : Lp ℝ p.q μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ (ENNReal.ofReal p.conjugate) μ,
      (∀ h : Lp ℝ p.q μ, T h = ∫ x, g x * h x ∂μ) ∧ ‖g‖ ≤ ‖T‖ := by
  obtain ⟨g, hgMeas, hg, hset⟩ :=
    PParabolic.Analysis.Internal.LpDuality.exists_integrable_indicator_representation p.q_ne_zero p.q_lt_top.ne T
  have hconj := PParabolic.Analysis.Internal.LpDuality.conjugate_memLp_of_indicator_pairing p T g hgMeas hg hset
  let gLp : Lp ℝ p.dual.q μ := hconj.1.toLp g
  let pairing : Lp ℝ p.q μ →L[ℝ] ℝ := PParabolic.Analysis.Internal.LpDuality.integralPairing p gLp
  have hEq : T = pairing := by
    apply ContinuousLinearMap.ext
    intro u
    refine (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) p.q_lt_top.ne).induction_on
      u (isClosed_eq T.continuous pairing.continuous) ?_
    intro f
    have hsimple := PParabolic.Analysis.Internal.LpDuality.pairing_simple p.q_ne_zero p.q_lt_top.ne T g hg hset f
    rw [hsimple, PParabolic.Analysis.Internal.LpDuality.integralPairing_apply]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hconj.1,
      Lp.simpleFunc.toSimpleFunc_eq_toFun f] with x hgx hfx
    rw [hgx, hfx]
  refine ⟨gLp, ?_, ?_⟩
  · intro h
    calc
      T h = pairing h := congrArg (fun S : Lp ℝ p.q μ →L[ℝ] ℝ => S h) hEq
      _ = ∫ x, gLp x * h x ∂μ := PParabolic.Analysis.Internal.LpDuality.integralPairing_apply p gLp h
  · have hnormae : (gLp : α → ℝ) =ᵐ[μ] g := MemLp.coeFn_toLp hconj.1
    have hnormbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hconj.2
    calc
      ‖gLp‖ = (eLpNorm g p.dual.q μ).toReal := by
        rw [Lp.norm_def]
        exact congrArg ENNReal.toReal (eLpNorm_congr_ae hnormae)
      _ ≤ (ENNReal.ofReal ‖T‖).toReal := hnormbound
      _ = ‖T‖ := ENNReal.toReal_ofReal (norm_nonneg T)

/-- Surjectivity of the canonical integral pairing, with its sharp representing bound. -/
private theorem exists_eq_integralPairing {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (T : Lp ℝ p.q μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ p.dual.q μ, T = PParabolic.Analysis.Internal.LpDuality.integralPairing p g ∧ ‖g‖ ≤ ‖T‖ := by
  obtain ⟨g, hpair, hnorm⟩ := PParabolic.Analysis.Internal.LpDuality.exists_integral_representation p T
  refine ⟨g, ?_, hnorm⟩
  apply ContinuousLinearMap.ext
  intro h
  exact (hpair h).trans (PParabolic.Analysis.Internal.LpDuality.integralPairing_apply p g h).symm

end Wiener.LpDuality
