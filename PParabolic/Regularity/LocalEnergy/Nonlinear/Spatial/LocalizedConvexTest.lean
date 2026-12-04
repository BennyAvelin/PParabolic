/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.LocalizedChainRule
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.LocalizedChainRuleSource

/-! The localized convex test and its time-integrability properties. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time

open FunctionSpaces FunctionSpaces.Evolution

/-- (manuscript, `bridge:localized-chain-rule`). The cutoff extension's derivative identity
transports the global bound on `G'` to the second derivative of `J`. -/
theorem abs_deriv_deriv_le_of_hasDerivAt
    {J G : ℝ → ℝ} {A : ℝ}
    (hJG : ∀ s, HasDerivAt J (G s) s)
    (hGbound : ∀ s, |deriv G s| ≤ A) :
    ∀ s, |deriv (deriv J) s| ≤ A := by
  have hderiv : deriv J = G := funext fun s => (hJG s).deriv
  intro s
  simpa only [hderiv] using hGbound s

/-- (manuscript, `bridge:localized-chain-rule`). The localized chain rule test transported to the
canonical `SobolevZero` carrier. The cutoff inputs are the same `J`, `G`, and `Q` data provided
by; no dimension restriction is used. -/
noncomputable def localizedConvexTest {n : ℕ}
    (p : Exponent) {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {δ τ : ℝ} (q : W1pFunction D ⊤)
    (hq : ∀ x, 0 ≤ q.toFun x)
    {K : Set (Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ x, x ∉ K → q.toFun x = 0)
    (J G : ℝ → ℝ) (A : ℝ)
    (hJG : ∀ s, HasDerivAt J (G s) s)
    (hJ2 : ContDiff ℝ 2 J)
    (hconv : ConvexOn ℝ univ J)
    (hGbound : ∀ s, |deriv G s| ≤ A)
    (u : Time δ τ → Sobolev p ho) :
    Time δ τ → SobolevZero p ho := by
  let hq' : ∀ᵐ x ∂spatialMeasure D, 0 ≤ q.toFun x := Filter.Eventually.of_forall hq
  let hqK' : ∀ᵐ x ∂spatialMeasure D, x ∉ K → q.toFun x = 0 :=
    Filter.Eventually.of_forall hqK
  let hM := abs_deriv_deriv_le_of_hasDerivAt hJG hGbound
  exact fun t =>
    (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv
      p ho).symm
      (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap
        p ho hb q hq' hK hKD hqK' J hJ2 hconv hM (u t))

/-- (manuscript, `bridge:localized-chain-rule`). For arbitrary cutoff data the canonical test has
the literal value and gradient formulas, belongs strongly to Bochner `Lᵖ`, and the original dual
derivative pairs with it integrably. -/
theorem memLp_localizedConvexTest_and_integrable_pairing {n : ℕ}
    (p : Exponent) {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {δ τ : ℝ} (q : W1pFunction D ⊤)
    (hq : ∀ x, 0 ≤ q.toFun x)
    {K : Set (Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ x, x ∉ K → q.toFun x = 0)
    (J G : ℝ → ℝ) (A : ℝ)
    (hJG : ∀ s, HasDerivAt J (G s) s)
    (hJ2 : ContDiff ℝ 2 J)
    (hconv : ConvexOn ℝ univ J)
    (hGbound : ∀ s, |deriv G s| ≤ A)
    (u : Time δ τ → Sobolev p ho)
    (hu : MemLp u p.q (timeMeasure δ τ))
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hd : MemLp d p.dual.q (timeMeasure δ τ)) :
    (∀ t : Time δ τ,
      ((localizedConvexTest p ho hb q hq hK hKD hqK J G A hJG hJ2 hconv hGbound u t).val.fst
          : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => q.toFun x * deriv J ((u t).val.fst x)) ∧
    (∀ t : Time δ τ,
      ((localizedConvexTest p ho hb q hq hK hKD hqK J G A hJG hJ2 hconv hGbound u t).val.snd
          : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        fun x =>
          (q.toFun x * deriv (deriv J) ((u t).val.fst x)) • (u t).val.snd x +
            deriv J ((u t).val.fst x) • HilbertVec.ofVec (q.grad x)) ∧
    MemLp
      (localizedConvexTest p ho hb q hq hK hKD hqK J G A hJG hJ2 hconv hGbound u)
      p.q (timeMeasure δ τ) ∧
    Integrable
      (fun t => d t (localizedConvexTest p ho hb q hq hK hKD hqK J G A
        hJG hJ2 hconv hGbound u t))
      (timeMeasure δ τ) ∧
    Integrable
      (fun t => |d t (localizedConvexTest p ho hb q hq hK hKD hqK J G A
        hJG hJ2 hconv hGbound u t)|)
      (timeMeasure δ τ) := by
  let test := localizedConvexTest p ho hb q hq hK hKD hqK J G A
    hJG hJ2 hconv hGbound u
  let VMap := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleVMap
    p ho hb q (Filter.Eventually.of_forall hq) hK hKD (Filter.Eventually.of_forall hqK)
    J hJ2 hconv (abs_deriv_deriv_le_of_hasDerivAt hJG hGbound)
  let E := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv
    p ho
  have hV : MemLp (fun t => VMap (u t)) p.q (timeMeasure δ τ) :=
    FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_localizedChainRuleVMap
      p ho hb q (Filter.Eventually.of_forall hq) hK hKD (Filter.Eventually.of_forall hqK)
      J hJ2 hconv (abs_deriv_deriv_le_of_hasDerivAt hJG hGbound) hu
  have hcont : Continuous (fun z : Sobolev p ho =>
      E.symm (VMap z)) := by
    exact E.symm.continuous.comp
      (FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.continuous_localizedChainRuleVMap
        p ho hb q (Filter.Eventually.of_forall hq) hK hKD (Filter.Eventually.of_forall hqK)
        J hJ2 hconv (abs_deriv_deriv_le_of_hasDerivAt hJG hGbound))
  have hstrong : AEStronglyMeasurable test (timeMeasure δ τ) := by
    change AEStronglyMeasurable (fun t => E.symm (VMap (u t))) (timeMeasure δ τ)
    exact hcont.comp_aestronglyMeasurable hu.1
  have htest : MemLp test p.q (timeMeasure δ τ) := by
    apply hV.of_le hstrong
    filter_upwards with t
    change ‖E.symm (VMap (u t))‖ ≤ ‖VMap (u t)‖
    exact le_of_eq (E.symm.norm_map _)
  have hpair : Integrable (fun t => d t (test t)) (timeMeasure δ τ) :=
    FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd htest
  have habs : Integrable (fun t => |d t (test t)|) (timeMeasure δ τ) := by
    simpa only [Real.norm_eq_abs] using hpair.norm
  refine ⟨?_, ?_, ?_, hpair, habs⟩
  · intro t
    change ((FunctionSpaces.ZeroTraceClass.toSobolev p ho (E.symm (VMap (u t)))).val.fst
        : Space n → ℝ) =ᵐ[spatialMeasure D] _
    rw [FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv_symm_toSobolev]
    exact FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap_value_ae
      p ho hb q J hJ2
      (abs_deriv_deriv_le_of_hasDerivAt hJG hGbound) (u t)
  · intro t
    change ((FunctionSpaces.ZeroTraceClass.toSobolev p ho (E.symm (VMap (u t)))).val.snd
        : Space n → HilbertVec n) =ᵐ[spatialMeasure D] _
    rw [FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedZeroTraceSubspaceClassEquiv_symm_toSobolev]
    exact FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleMap_gradient_ae
      p ho hb q J hJ2
      (abs_deriv_deriv_le_of_hasDerivAt hJG hGbound) (u t)
  · exact htest

end PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time
end
