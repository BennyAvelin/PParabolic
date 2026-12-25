/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.FluxLimit
public import PParabolic.Comparison.DifferenceEnergy.SourcePairing
public import PParabolic.Comparison.DifferenceEnergy.TestedPrimitive
public import PParabolic.Comparison.DifferenceEnergy.OriginalPrimitiveLimit
public import Mathlib.Analysis.SpecificLimits.Basic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
/-- The original smooth mixed weak inequality passes through actual nonlinear
regularization to the source nonlinear power inequality. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_power_mixed_inequality {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ) (hbt : b < T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ M)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
      (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.toW1pFunction.grad)
    (hres : ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∀ y, 0 ≤ phi.val y) →
      (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y+
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0)
    (ell : ℝ) (hell : 2 ≤ ell) (eta : ℝ → ℝ)
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta)
    (hs : tsupport eta ⊆ Ioo b T) (heta0 : ∀ t, 0 ≤ eta t) :
    (∫ y, -(v y-u y)^ell*deriv eta y.2 +
      inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
        ((ell*(ell-1)*eta y.2*(v y-u y)^(ell-2)) • (Gv y-Gu y))
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := by
  obtain ⟨delta,hd,hsmall⟩ := PParabolic.Comparison.Internal.Necessity.difference_moving_power_inequality p hp D hD b T hbt
    u v Gu Gv hu hv hL2 hbounded htrace hres ell hell eta heta hc hs heta0
  obtain ⟨margin,B,hm,hB,hBe,hmargin⟩ := PParabolic.Comparison.Internal.compact_time_test_margin hbt heta.continuous hc hs
  let d := min delta margin
  have hd0 : 0 < d := lt_min hd hm
  let s := fun k : ℕ => d / ((k+2 : ℕ) : ℝ)
  have hsp (k : ℕ) : 0 < s k := div_pos hd0 (by positivity)
  have hsd (k : ℕ) : s k < d := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < ((k+2 : ℕ) : ℝ))).mpr
    have hk : (1 : ℝ) < ((k+2 : ℕ) : ℝ) := by norm_cast;omega
    exact (lt_mul_iff_one_lt_right hd0).mpr hk
  have hst : Tendsto s atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat d).comp (tendsto_add_atTop_nat 2)
  have hsd0 (k : ℕ) : s k < delta := (hsd k).trans_le (min_le_left _ _)
  have hsm (k : ℕ) : s k < margin := (hsd k).trans_le (min_le_right _ _)
  have hwin (k : ℕ) : tsupport eta ⊆ Ioo b (T-s k) := hmargin (s k) (hsp k) (hsm k)
  have hprim := PParabolic.Comparison.Internal.Necessity.difference_power_primitive_limit p D b T u v Gu Gv hu hv hL2 hbounded
    ell hell eta heta hc hsp hst
  have hflux := PParabolic.Comparison.Internal.Necessity.difference_power_flux_limit p D b T u v Gu Gv hu hv hbounded ell hell eta
    heta.continuous hc hs hsp hst
  have ht := hprim.neg.add hflux
  have hlimle :
      -(∫ y, (v y-u y)^ell*deriv eta y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) +
      (∫ t, ∫ x in D,
        inner ℝ ((univ ×ˢ Ioo b T).indicator (fun y => PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (x,t))
          (PParabolic.Comparison.Internal.Necessity.sourcePowerTestGradient b T ell eta (fun y => v y-u y) (fun y => Gv y-Gu y) (x,t))) ≤ 0 := by
    apply le_of_tendsto ht
    apply Eventually.of_forall
    intro k
    have hi := hsmall (s k) (hsp k) (hsd0 k)
    have heqP : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-s k), (∫ x in D,
        (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T (s k) (fun y => v y-u y) (x,t.val))^ell*deriv eta t.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-s k)) =
        ∫ y, (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T (s k) (fun y => v y-u y) y)^ell*deriv eta y.2
          ∂(volume.restrict D).prod volume := by
      have hbridge := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := b) (T := T-s k)
        (fun t => ∫ x in D, (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T (s k) (fun y => v y-u y) (x,t))^ell*deriv eta t)
      rw [hbridge]
      calc
        _ = ∫ t, ∫ x in D,
            (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T (s k) (fun y => v y-u y) (x,t))^ell*deriv eta t := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro t ht0
          have he : deriv eta t = 0 := image_eq_zero_of_notMem_tsupport
            (fun hx => ht0 (hwin k (tsupport_deriv_subset hx)))
          simp only [he,mul_zero,integral_zero]
        _ = _ := (integral_prod_symm _ hi.2.1).symm
    have heqF : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-s k), (∫ x in D,
        inner ℝ (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T (s k) Gu Gv (x,t.val))
          (PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T (s k) ell eta (fun y => v y-u y) (fun y => Gv y-Gu y) (x,t.val)))
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-s k)) =
        ∫ t, ∫ x in D, inner ℝ (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T (s k) Gu Gv (x,t))
          (PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T (s k) ell eta (fun y => v y-u y) (fun y => Gv y-Gu y) (x,t)) := by
      have hbridge := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := b) (T := T-s k)
        (fun t => ∫ x in D, inner ℝ (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T (s k) Gu Gv (x,t))
          (PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T (s k) ell eta (fun y => v y-u y) (fun y => Gv y-Gu y) (x,t)))
      rw [hbridge]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht0
      have he : eta t = 0 := image_eq_zero_of_notMem_tsupport (fun hx => ht0 (hwin k hx))
      simp only [PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient,he,mul_zero,zero_mul,zero_smul,inner_zero_right,integral_zero]
    rw [heqP,heqF] at hi
    exact hi.2.2
  obtain ⟨M,hM⟩ := hbounded
  have hG := PParabolic.Comparison.Internal.Necessity.moving_power_gradient_limit p D b T (fun y => v y-u y) (fun y => Gv y-Gu y)
    (hv.value_memLp.sub hu.value_memLp) (hv.gradient_memLp.sub hu.gradient_memLp)
    M hM ell hell eta heta.continuous hc hsp hst
  let gtest := fun y : PParabolic.Space n × ℝ => (ell*(ell-1)*eta y.2*(v y-u y)^(ell-2)) • (Gv y-Gu y)
  have hgt : MemLp gtest p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    have hx := hG.2.1
    change MemLp ((univ ×ˢ Ioo b T).indicator gtest) p.q ((volume.restrict D).prod volume) at hx
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet] at hx
    have hm0 : ((volume.restrict D).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo b T) =
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      rw [← Measure.prod_restrict,Measure.restrict_univ]
      rfl
    rwa [hm0] at hx
  have hf := PParabolic.Comparison.Internal.Necessity.difference_flux_memLp p n D b T u v Gu Gv hu hv
  have heqFlux := PParabolic.Comparison.Internal.integral_zero_extended_pairing p D b T
    (fun y => PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) gtest hf hgt
  change _ + (∫ t, ∫ x in D,
      inner ℝ ((univ ×ˢ Ioo b T).indicator (fun y => PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (x,t))
        ((univ ×ˢ Ioo b T).indicator gtest (x,t))) ≤ 0 at hlimle
  rw [heqFlux] at hlimle
  have hpow := PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable p n D b T u v Gu Gv hu hv hL2 ⟨M,hM⟩ ell hell
  have hdeta : Continuous (deriv eta) := heta.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := hdeta.norm.bddAbove_range_of_hasCompactSupport hc.deriv.norm
  have hiP : Integrable (fun y => (v y-u y)^ell*deriv eta y.2)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    hpow.mul_bdd (hdeta.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun y => hC (mem_range_self y.2))
  have hiF := PParabolic.Comparison.Internal.integrable_inner_of_dual_memLp (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) p hf hgt
  calc
    _ = -(∫ y, (v y-u y)^ell*deriv eta y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)+
        (∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (gtest y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      simp only [neg_mul]
      change (∫ y, -((v y-u y)^ell*deriv eta y.2)+inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (gtest y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = _
      simpa only [Pi.neg_apply,integral_neg] using (integral_add hiP.neg hiF)
    _ ≤ 0 := hlimle
end Wiener.Necessity
