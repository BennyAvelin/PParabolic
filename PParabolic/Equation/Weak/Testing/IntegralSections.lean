/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.ConjugateExponent
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Bochner integration of actual spatial Lp sections agrees with pointwise
integration of their jointly integrable representative. No evaluation map on
all of Lp is assumed to be measurable or continuous. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Testing

/-- Bochner and pointwise integrals of a genuine spatial-section profile agree.
The proof uses all measurable spatial-set observations and Fubini, rather than
an invalid point evaluation of an Lp equivalence class. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_Lp_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [SFinite ν]
    (p : PParabolic.Exponent) {f : α × β → E} {F : β → Lp E p.q μ}
    (hf : Integrable f (μ.prod ν)) (hF : Integrable F ν)
    (hsections : ∀ᵐ t ∂ν, (F t : α → E) =ᵐ[μ] fun x => f (x,t)) :
    ((∫ t, F t ∂ν : Lp E p.q μ) : α → E) =ᵐ[μ] fun x => ∫ t, f (x,t) ∂ν := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hleft : Integrable ((∫ t, F t ∂ν : Lp E p.q μ) : α → E) μ :=
    (Lp.memLp (∫ t, F t ∂ν)).integrable (show 1 ≤ p.q from Fact.out)
  have hright : Integrable (fun x => ∫ t, f (x,t) ∂ν) μ := hf.integral_prod_left
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hleft.integrableOn) (fun _ _ _ => hright.integrableOn)
  intro S hS _
  have hb : MemLp (S.indicator (fun _ : α => (1 : ℝ))) p.dual.q μ :=
    memLp_indicator_const p.dual.q hS.nullMeasurableSet 1 (Or.inr (measure_ne_top μ S))
  let b := hb.toLp (S.indicator (fun _ : α => (1 : ℝ)))
  let B : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let P := B.lpPairing μ p.q p.dual.q
  let L : Lp E p.q μ →L[ℝ] E := P.flip b
  have hL (w : Lp E p.q μ) : L w = ∫ x in S, w x ∂μ := by
    change P w b = _
    rw [ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [hb.coeFn_toLp] with x hx
    change b x • w x = S.indicator (fun x => w x) x
    rw [hx]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, indicator_of_mem hxS, one_smul]
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxS, zero_smul]
  have hfS : Integrable f ((μ.restrict S).prod ν) :=
    hf.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  calc
    (∫ x in S, (∫ t, F t ∂ν) x ∂μ) = L (∫ t, F t ∂ν) := (hL _).symm
    _ = ∫ t, L (F t) ∂ν := (L.integral_comp_comm hF).symm
    _ = ∫ t, ∫ x in S, f (x,t) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hsections] with t ht
      rw [hL]
      exact integral_congr_ae (ae_restrict_of_ae ht)
    _ = ∫ x in S, ∫ t, f (x,t) ∂ν ∂μ :=
      (integral_integral_swap (f := fun x t => f (x,t)) hfS).symm

end Wiener.LocalEnergy.Weak.Testing
