/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Boundary.Necessity.ForcedDifference
public import PParabolic.Comparison.Weak.NegativePart.ExistsNegativePartTest
public import PParabolic.Comparison.Weak.NegativePart.NonnegOfHomogeneousAndNonnegativeLift
public import PParabolic.Equation.Weak.Distribution.AeHomogeneousDualEquationOfDistribution
public import PParabolic.Equation.Weak.Energy.ExistsForcedDifferenceGradientBound
public import PParabolic.Equation.Weak.Energy.ExistsWeightedShiftedPowerBound
public import PParabolic.Equation.Weak.Energy.WeightedShiftedPowerBalance
public import PParabolic.Equation.Weak.FluxBounds.ExistsAveragedShiftedFluxBound
public import PParabolic.Equation.Weak.FluxBounds.ExistsHomogeneousFluxPowerBound
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.Flux
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAverageLimits
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.LowerComparison
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
public import PParabolic.FunctionSpaces.API.DirichletValueMaps
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.TimeDependent.Averaging.IntegralInnerIntervalAverageProduct
public import PParabolic.FunctionSpaces.TimeDependent.Averaging.IntervalAverageProductPairingErrorAndWeakLimitIff
public import PParabolic.FunctionSpaces.TimeDependent.Averaging.TendstoIntervalAverageProfile
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.StrongApproximation
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Regularity.Degenerate.ForcedFlux.Decomposition
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicFlux
public import PParabolic.Regularity.Degenerate.ReplacementFlux.PowerBalance
public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimePowerEnergy
public import PParabolic.Regularity.Power.Young

/-! Comparator solution declarations for WeakEquation. -/

@[expose] public section

namespace PParabolic.Comparator.WeakEquation
end PParabolic.Comparator.WeakEquation

namespace PParabolic

section solution_001

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped ENNReal Topology

open PParabolic

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.WeakEquation.exists_averaged_shifted_flux_bound (p : Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      (D : Set (Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (b T : ℝ) (hbt : b < T) (N : ℕ) (hN : 0 < N)
      (c : Fin (N + 1) → ClosedTime b T)
      (hc : StrictMono (fun k => (c k).val))
      (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T)
      (a : Space n × Time b T → HilbertVec n)
      (ha : MemLp a p.q (spaceTimeMeasure D b T))
      (z : Fin N → DirichletSpace hn p ho hb),
    let Q := fun k : Fin N => {t : Time b T | (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
    let Z := fun t : Time b T => ∑ k : Fin N, (Q k).indicator (fun _ => z k) t
    let F := fun xt : Space n × Time b T =>
      Equation.pFlux p (a xt + (Z xt.2).gradientLp xt.1) - Equation.pFlux p (a xt)
    let rhs := C * ((eLpNorm a p.q (spaceTimeMeasure D b T)).toReal ^ (p.val - 1) +
      (eLpNorm Z p.q (timeMeasure b T)).toReal ^ (p.val - 1))
    MemLp Z p.q (timeMeasure b T) ∧
    MemLp F p.dual.q (spaceTimeMeasure D b T) ∧
    ∃ Fprofile : Time b T → Lp (HilbertVec n) p.dual.q (spatialMeasure D),
      StronglyMeasurable Fprofile ∧
      MemLp Fprofile p.dual.q (timeMeasure b T) ∧
      (∀ᵐ t ∂timeMeasure b T,
        (Fprofile t : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => F (x,t))) ∧
      let K := DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
      let B := fun t : Time b T => ∑ k : Fin N, (Q k).indicator
        (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
          ∫ s in Q k, K (Fprofile s) ∂timeMeasure b T) t
      AEStronglyMeasurable F (spaceTimeMeasure D b T) ∧
      MemLp B p.dual.q (timeMeasure b T) ∧
      (eLpNorm B p.dual.q (timeMeasure b T)).toReal ≤ rhs ∧
      (eLpNorm F p.dual.q (spaceTimeMeasure D b T)).toReal ≤ rhs ∧
      (eLpNorm Fprofile p.dual.q (timeMeasure b T)).toReal ≤ rhs := by
  first | exact PParabolic.exists_averaged_shifted_flux_bound | (apply PParabolic.exists_averaged_shifted_flux_bound; all_goals assumption)

end solution_001

end PParabolic

namespace PParabolic.Comparator.WeakEquation

end PParabolic.Comparator.WeakEquation

namespace PParabolic

section solution_002

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped ENNReal Topology

open PParabolic

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.WeakEquation.integral_inner_interval_average_product
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) (N : ℕ) (hN : 0 < N)
    (c : Fin (N + 1) → ClosedTime b T)
    (hc : StrictMono (fun k => (c k).val))
    (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T)
    (F Φ : Space n × Time b T → HilbertVec n)
    (hF : MemLp F p.dual.q (spaceTimeMeasure D b T))
    (hΦ : MemLp Φ p.q (spaceTimeMeasure D b T)) :
    let Q := fun k : Fin N => {t : Time b T | (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
    let E := fun (f : Space n × Time b T → HilbertVec n) (xt : Space n × Time b T) =>
      ∑ k : Fin N, (Q k).indicator
        (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
          ∫ s in Q k, f (xt.1,s) ∂timeMeasure b T) xt.2
    MemLp (E F) p.dual.q (spaceTimeMeasure D b T) ∧
    MemLp (E Φ) p.q (spaceTimeMeasure D b T) ∧
    Integrable (fun xt => inner ℝ (E F xt) (Φ xt)) (spaceTimeMeasure D b T) ∧
    Integrable (fun xt => inner ℝ (F xt) (E Φ xt)) (spaceTimeMeasure D b T) ∧
    (∫ xt, inner ℝ (E F xt) (Φ xt) ∂spaceTimeMeasure D b T) =
      ∫ xt, inner ℝ (F xt) (E Φ xt) ∂spaceTimeMeasure D b T := by
  first | exact PParabolic.integral_inner_interval_average_product | (apply PParabolic.integral_inner_interval_average_product; all_goals assumption)

end solution_002

end PParabolic

namespace PParabolic.Comparator.WeakEquation

end PParabolic.Comparator.WeakEquation

namespace PParabolic

section solution_003

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped ENNReal Topology

open PParabolic

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.WeakEquation.interval_average_product_pairing_error_and_weak_limit_iff
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) {ι : Type*} (l : Filter ι)
    (N : ι → ℕ) (hN : ∀ j, 0 < N j)
    (c : (j : ι) → Fin (N j + 1) → ClosedTime b T)
    (hc : ∀ j, StrictMono (fun k => (c j k).val))
    (hfirst : ∀ j, (c j 0).val = b)
    (hlast : ∀ j, (c j (Fin.last (N j))).val = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ k : Fin (N j),
      (c j k.succ).val - (c j k.castSucc).val < ε)
    (F : ι → Space n × Time b T → HilbertVec n)
    (hF : ∀ j, MemLp (F j) p.dual.q (spaceTimeMeasure D b T))
    (M : ℝ) (hM : ∀ j, ‖(hF j).toLp (F j)‖ ≤ M) :
    let E := fun (j : ι) (f : Space n × Time b T → HilbertVec n)
      (xt : Space n × Time b T) =>
      ∑ k : Fin (N j),
        {t : Time b T | (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val}.indicator
        (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
          ∫ s : Time b T in {t | (c j k.castSucc).val < t.val ∧ t.val ≤ (c j k.succ).val},
            f (xt.1,s) ∂timeMeasure b T) xt.2
    ∃ hAvg : ∀ j, MemLp (E j (F j)) p.dual.q (spaceTimeMeasure D b T),
      (∀ Φ : Space n × Time b T → HilbertVec n,
        MemLp Φ p.q (spaceTimeMeasure D b T) →
        Tendsto (fun j => ∫ xt, inner ℝ (E j (F j) xt - F j xt) (Φ xt)
          ∂spaceTimeMeasure D b T) l (𝓝 0)) ∧
      ∀ f : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T),
        (∀ L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T)),
          Tendsto (fun j => L ((hAvg j).toLp (E j (F j)))) l (𝓝 (L f))) ↔
        (∀ L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T)),
          Tendsto (fun j => L ((hF j).toLp (F j))) l (𝓝 (L f))) := by
  first | exact PParabolic.interval_average_product_pairing_error_and_weak_limit_iff | (apply PParabolic.interval_average_product_pairing_error_and_weak_limit_iff; all_goals assumption)

end solution_003

end PParabolic

namespace PParabolic.Comparator.WeakEquation

end PParabolic.Comparator.WeakEquation

namespace PParabolic

section solution_004

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped ENNReal Topology

open PParabolic

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.WeakEquation.tendsto_interval_average_profile
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqfin : q ≠ ∞)
    {b T : ℝ} (hbt : b < T) {ι : Type*} (l : Filter ι)
    (N : ι → ℕ) (hN : ∀ j, 0 < N j)
    (c : (j : ι) → Fin (N j + 1) → ClosedTime b T)
    (hc : ∀ j, StrictMono (fun k => (c j k).val))
    (hfirst : ∀ j, (c j 0).val = b)
    (hlast : ∀ j, (c j (Fin.last (N j))).val = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ k : Fin (N j),
      (c j k.succ).val - (c j k.castSucc).val < ε)
    (g : Time b T → X) (hg : MemLp g q (timeMeasure b T)) :
    let E := fun (j : ι) (t : Time b T) => ∑ k : Fin (N j),
      {r : Time b T | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val}.indicator
      (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
        ∫ s : Time b T in {r | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val},
          g s ∂timeMeasure b T) t
    (∀ j, MemLp (E j) q (timeMeasure b T) ∧
      eLpNorm (E j) q (timeMeasure b T) ≤ eLpNorm g q (timeMeasure b T)) ∧
    Tendsto (fun j => eLpNorm (fun t => E j t - g t) q (timeMeasure b T)) l (𝓝 0) := by
  first | exact PParabolic.tendsto_interval_average_profile | (apply PParabolic.tendsto_interval_average_profile; all_goals assumption)

end solution_004

end PParabolic

namespace PParabolic.Comparator.WeakEquation

end PParabolic.Comparator.WeakEquation

namespace PParabolic

section solution_005

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped ENNReal Topology

open PParabolic

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.WeakEquation.exists_negative_part_test
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp2 : 2 < p.val)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (U Z : HPath D b T)
    (u : Time b T → Sobolev p ho)
    (z : Time b T → DirichletSpace hn p ho hb)
    (hu : MemLp u p.q (timeMeasure b T))
    (hz : MemLp z p.q (timeMeasure b T))
    (huU : ∀ᵐ t ∂timeMeasure b T,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hzZ : ∀ᵐ t ∂timeMeasure b T,
      DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) (z t) = Z.interior t)
    (hU0 : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ U.interior t x)
    (hZ0 : Z (initialTime hbt) = 0) :
    ∃ W : HPath D b T,
      (∀ t : ClosedTime b T, W t = Lp.posPart (-(U + Z) t)) ∧
      W (initialTime hbt) = 0 ∧
      ∃ w : Time b T → DirichletSpace hn p ho hb,
        MemLp w p.q (timeMeasure b T) ∧
        (∀ᵐ t ∂timeMeasure b T,
          DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) (w t) = W.interior t) ∧
        (∀ᵐ t ∂timeMeasure b T,
          ((w t).gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
            (fun x => if (U + Z).interior t x < 0 then
              -((u t).val.snd x + (z t).gradientLp x) else 0)) ∧
        ((∫ t, ‖w t‖ ^ p.val ∂timeMeasure b T) ≤
          ∫ t, ∫ x, ‖(u t).val.snd x + (z t).gradientLp x‖ ^ p.val
            ∂spatialMeasure D ∂timeMeasure b T) ∧
        (eLpNorm w p.q (timeMeasure b T)).toReal ^ p.val ≤
          ∫ t, ∫ x, ‖(u t).val.snd x + (z t).gradientLp x‖ ^ p.val
            ∂spatialMeasure D ∂timeMeasure b T := by
  first | exact PParabolic.exists_negative_part_test | (apply PParabolic.exists_negative_part_test; all_goals assumption)

end solution_005

end PParabolic

namespace PParabolic.Comparator.WeakEquation

end PParabolic.Comparator.WeakEquation

namespace PParabolic

section solution_006

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped ENNReal Topology

open PParabolic

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.WeakEquation.nonneg_of_homogeneous_and_nonnegative_lift
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp2 : 2 < p.val)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (U Z : HPath D b T)
    (u : Time b T → Sobolev p ho)
    (z : Time b T → DirichletSpace hn p ho hb)
    (hu : MemLp u p.q (timeMeasure b T))
    (hz : MemLp z p.q (timeMeasure b T))
    (huU : ∀ᵐ t ∂timeMeasure b T,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hzZ : ∀ᵐ t ∂timeMeasure b T,
      DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) (z t) = Z.interior t)
    (hU0 : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ U.interior t x)
    (hZ0 : Z (initialTime hbt) = 0)
    (d : Time b T → DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (timeMeasure b T))
    (hderiv : ∀ φ : DirichletSpace hn p ho hb, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo b T →
      (∫ t, inner ℝ ((U + Z).interior t)
        (DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) φ) * deriv ψ t.val
        ∂timeMeasure b T) = -(∫ t, d t φ * ψ t.val ∂timeMeasure b T))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ t, ∫ x, -(U + Z).interior t x * deriv (fun s => φ (x,s)) t.val +
        inner ℝ (Equation.pFlux p ((u t).val.snd x + (z t).gradientLp x))
          (smoothSpatialGradient (fun y => φ (y,t.val)) x)
          ∂spatialMeasure D ∂timeMeasure b T) = 0) :
    (∀ t : ClosedTime b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (U + Z) t x) ∧
    (∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (U + Z).interior t x) := by
  first | exact PParabolic.nonneg_of_homogeneous_and_nonnegative_lift | (apply PParabolic.nonneg_of_homogeneous_and_nonnegative_lift; all_goals assumption)

end solution_006

end PParabolic

namespace PParabolic.Comparator.WeakEquation

end PParabolic.Comparator.WeakEquation

namespace PParabolic

section solution_007

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped ENNReal Topology

open PParabolic

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.WeakEquation.weighted_shifted_power_balance
    (p : Exponent) (hp2 : 2 < p.val)
    (β γ : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδ : 0 < δ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (u t).val.fst x ∧ (u t).val.fst x ≤ M)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    let P := fun s : ClosedTime δ τ => ∫ x,
      (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D
    let L := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (β - 1) *
        ‖G xt‖ ^ p.val * (η xt.1) ^ p.val
    let X := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ β * (η xt.1) ^ (p.val - 1) *
        inner ℝ (Equation.pFlux p (G xt)) (smoothSpatialGradient η xt.1)
    let Y := fun xt : Space n × Time δ τ =>
      xt.2.val ^ (γ - 1) * (v xt + ε) ^ (1 + β) * (η xt.1) ^ p.val
    let R := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (p.val - 1 + β) *
        ‖smoothSpatialGradient η xt.1‖ ^ p.val
    Integrable L (spaceTimeMeasure D δ τ) ∧
    Integrable X (spaceTimeMeasure D δ τ) ∧
    Integrable Y (spaceTimeMeasure D δ τ) ∧
    Integrable R (spaceTimeMeasure D δ τ) ∧
    τ ^ γ / (1 + β) * P (terminalTime hδτ) +
      β * (∫ xt, L xt ∂spaceTimeMeasure D δ τ) =
      δ ^ γ / (1 + β) * P (initialTime hδτ) +
      γ / (1 + β) * (∫ xt, Y xt ∂spaceTimeMeasure D δ τ) -
      p.val * (∫ xt, X xt ∂spaceTimeMeasure D δ τ) := by
  first | exact PParabolic.weighted_shifted_power_balance | (apply PParabolic.weighted_shifted_power_balance; all_goals assumption)

end solution_007

end PParabolic

namespace PParabolic.Comparator.WeakEquation

end PParabolic.Comparator.WeakEquation

namespace PParabolic

section solution_008

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped ENNReal Topology

open PParabolic

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.WeakEquation.exists_weighted_shifted_power_bound
    (p : Exponent) (hp2 : 2 < p.val) (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδ : 0 < δ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (u t).val.fst x ∧ (u t).val.fst x ≤ M)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (ε : ℝ) (hε : 0 < ε),
    let P := fun s : ClosedTime δ τ => ∫ x,
      (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D
    let L := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (β - 1) *
        ‖G xt‖ ^ p.val * (η xt.1) ^ p.val
    let X := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ β * (η xt.1) ^ (p.val - 1) *
        inner ℝ (Equation.pFlux p (G xt)) (smoothSpatialGradient η xt.1)
    let Y := fun xt : Space n × Time δ τ =>
      xt.2.val ^ (γ - 1) * (v xt + ε) ^ (1 + β) * (η xt.1) ^ p.val
    let R := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (p.val - 1 + β) *
        ‖smoothSpatialGradient η xt.1‖ ^ p.val
    Integrable L (spaceTimeMeasure D δ τ) ∧
    Integrable X (spaceTimeMeasure D δ τ) ∧
    Integrable Y (spaceTimeMeasure D δ τ) ∧
    Integrable R (spaceTimeMeasure D δ τ) ∧
    (∫ xt, L xt ∂spaceTimeMeasure D δ τ) ≤
      C * (∫ xt, R xt ∂spaceTimeMeasure D δ τ) +
      C * γ * (∫ xt, Y xt ∂spaceTimeMeasure D δ τ) +
      C * δ ^ γ * P (initialTime hδτ) := by
  first | exact PParabolic.exists_weighted_shifted_power_bound | (apply PParabolic.exists_weighted_shifted_power_bound; all_goals assumption)

end solution_008

end PParabolic

namespace PParabolic.Comparator.WeakEquation

end PParabolic.Comparator.WeakEquation

namespace PParabolic

section solution_009

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped ENNReal Topology

open PParabolic

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.WeakEquation.exists_homogeneous_flux_power_bound (p : Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀
    {n : ℕ} (hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδ : 0 < δ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ᵐ t ∂timeMeasure δ τ, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (u t).val.fst x ∧ (u t).val.fst x ≤ M)
    (η : Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ D)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (ε : ℝ) (hε : 0 < ε),
    let β := (p.val - 2) / (2 * (p.val - 1))
    let γ := 1 / (2 * (p.val - 1))
    let P := fun s : ClosedTime δ τ => ∫ x,
      (U s x + ε) ^ (1 + β) * (η x) ^ p.val ∂spatialMeasure D
    let L := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (β - 1) *
        ‖G xt‖ ^ p.val * (η xt.1) ^ p.val
    let X := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ β * (η xt.1) ^ (p.val - 1) *
        inner ℝ (Equation.pFlux p (G xt)) (smoothSpatialGradient η xt.1)
    let Y := fun xt : Space n × Time δ τ =>
      xt.2.val ^ (γ - 1) * (v xt + ε) ^ (1 + β) * (η xt.1) ^ p.val
    let R := fun xt : Space n × Time δ τ =>
      xt.2.val ^ γ * (v xt + ε) ^ (p.val - 1 + β) *
        ‖smoothSpatialGradient η xt.1‖ ^ p.val
    Integrable L (spaceTimeMeasure D δ τ) ∧
    Integrable X (spaceTimeMeasure D δ τ) ∧
    Integrable Y (spaceTimeMeasure D δ τ) ∧
    Integrable R (spaceTimeMeasure D δ τ) ∧
    (∫ xt, L xt ∂spaceTimeMeasure D δ τ) ≤
      C * (∫ xt, R xt ∂spaceTimeMeasure D δ τ) +
      C * (∫ xt, Y xt ∂spaceTimeMeasure D δ τ) +
      C * δ ^ γ * P (initialTime hδτ) := by
  first | exact PParabolic.exists_homogeneous_flux_power_bound | (apply PParabolic.exists_homogeneous_flux_power_bound; all_goals assumption)

end solution_009

end PParabolic

namespace PParabolic.Comparator.WeakEquation

end PParabolic.Comparator.WeakEquation

namespace PParabolic

section solution_010

set_option autoImplicit false

set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

open scoped ENNReal Topology

open PParabolic

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

theorem _root_.PParabolic.Comparator.WeakEquation.ae_homogeneous_dual_equation_of_distribution
    (p : Exponent) (hp2 : 2 < p.val)
    {n : ℕ} (hn : 2 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδτ : δ < τ)
    (U : HPath D δ τ) (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → DirichletDual hn p ho hb)
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (huU : ∀ᵐ t ∂timeMeasure δ τ,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : Space n → ℝ))
    (hderiv : ∀ φ : DirichletSpace hn p ho hb, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, inner ℝ (U.interior t)
        (DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) φ) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ))
    (v : Space n × Time δ τ → ℝ) (G : Space n × Time δ τ → HilbertVec n)
    (hv : AEStronglyMeasurable v (spaceTimeMeasure D δ τ))
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hvu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => v (x,t)) =ᵐ[spatialMeasure D] ((u t).val.fst : Space n → ℝ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x,t)) =ᵐ[spatialMeasure D] ((u t).val.snd : Space n → HilbertVec n))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo δ τ →
      (∫ xt, -v xt * deriv (fun s => φ (xt.1,s)) xt.2.val +
        inner ℝ (Equation.pFlux p (G xt))
          (smoothSpatialGradient (fun x => φ (x,xt.2.val)) xt.1)
          ∂spaceTimeMeasure D δ τ) = 0)
 :
    ∀ᵐ t ∂timeMeasure δ τ, ∀ φ : DirichletSpace hn p ho hb,
      d t φ + (∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
        (φ.gradientLp x) ∂spatialMeasure D) = 0 := by
  first | exact PParabolic.ae_homogeneous_dual_equation_of_distribution | (apply PParabolic.ae_homogeneous_dual_equation_of_distribution; all_goals assumption)

end solution_010

end PParabolic

namespace PParabolic.Comparator.WeakEquation

end PParabolic.Comparator.WeakEquation

namespace PParabolic

section solution_011

open Set MeasureTheory Filter

open scoped ENNReal NNReal Topology

theorem _root_.PParabolic.Comparator.WeakEquation.exists_forcedDifference_gradient_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D)
      (hDomain : Bornology.IsBounded D ∨ D = Set.univ)
      (b c : ℝ) (hbc : b < c)
      (u v : PParabolic.Space n × ℝ → ℝ)
      (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c v Gv →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c,
        |u y| ≤ B ∧ |v y| ≤ B) →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b c),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ B) →
      (Bornology.IsBounded D → ∀ᵐ t ∂volume.restrict (Ioo b c),
        PParabolic.MemSobolevZero p D (fun x => u (x,t)-v (x,t))
          (fun x => Gu (x,t)-Gv (x,t))) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c, 0 ≤ u y-v y) →
      ∀ (f : PParabolic.Space n × ℝ → ℝ),
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c, 0 ≤ f y) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b c),
        (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
        ∫ y, f y*φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) →
      Tendsto (fun t : ℝ =>
        eLpNorm (fun x => u (x,t)-v (x,t)) 2 (volume.restrict D))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 (0:ℝ≥0∞)) →
      let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c
      let M := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
      let lam := (n:ℝ)*(p.val-2)+p.val
      (∫⁻ y, ENNReal.ofReal (‖Gu y-Gv y‖^(p.val-1)) ∂μ) ≤
        ENNReal.ofReal (C*(c-b)^(1/lam)) * M^(1+(p.val-2)/lam) ∧
      (M ≠ ⊤ →
        Integrable f μ ∧ M.toReal = (∫ y, f y ∂μ) ∧
        Integrable (fun y => ‖Gu y-Gv y‖^(p.val-1)) μ ∧
        (∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂μ) ≤
          C*(c-b)^(1/lam)*M.toReal^(1+(p.val-2)/lam)) := by
  first | exact PParabolic.exists_forcedDifference_gradient_bound | (apply PParabolic.exists_forcedDifference_gradient_bound; all_goals assumption)

end solution_011

end PParabolic

namespace PParabolic.Comparator.WeakEquation

end PParabolic.Comparator.WeakEquation
