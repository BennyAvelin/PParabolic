/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.MixedEnergy
public import PParabolic.Comparison.DifferenceEnergy.SourceGradient
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_power_energy (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ cp : ℝ, 0 < cp ∧ ∀ (n : ℕ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu →
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv →
    (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ C) →
    (∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ M) →
    (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
      (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D]
        w.toW1pFunction.grad) →
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
      (∫ y, -(v y-u y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) →
    ∀ (ell : ℝ), 2 ≤ ell → ∀ (eta : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) eta →
      HasCompactSupport eta → tsupport eta ⊆ Ioo b T → (∀ t, 0 ≤ eta t) →
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        PParabolic.FunctionSpaces.HasWeakGradientOn D
          (fun x => (v (x,t)-u (x,t))^((ell+p.val-2)/p.val))
          (fun x i => ((ell+p.val-2)/p.val *
            (v (x,t)-u (x,t))^((ell+p.val-2)/p.val-1)) *
              (Gv (x,t)-Gu (x,t)) i)) ∧
      Integrable (fun y : PParabolic.Space n × ℝ => eta y.2 *
        ‖((ell+p.val-2)/p.val * (v y-u y)^((ell+p.val-2)/p.val-1)) •
          (Gv y-Gu y)‖^p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∫ t in Ioo b T,
        -(∫ x in D, (v (x,t)-u (x,t))^ell) * deriv eta t +
          cp * (ell*(ell-1)/(ell+p.val-2)^p.val) * eta t *
            ∫ x in D, ‖((ell+p.val-2)/p.val *
              (v (x,t)-u (x,t))^((ell+p.val-2)/p.val-1)) •
                (Gv (x,t)-Gu (x,t))‖^p.val) ≤ 0 := by
  refine ⟨(2 : ℝ)^(2-p.val)*p.val^p.val,
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos p.pos _),?_⟩
  intro n D hD b T hbt u v Gu Gv hu hv hL2 hbounded htrace hres ell hell eta heta hc hs heta0
  refine ⟨PParabolic.Comparison.Internal.Necessity.difference_power_weakGradient p n D hD b T u v Gu Gv hbounded htrace ell hell,
    PParabolic.Comparison.Internal.Necessity.difference_power_gradient_integrable p n D b T u v Gu Gv hu hv hbounded ell hell eta heta hc,?_⟩
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let K := ((2 : ℝ)^(2-p.val)*p.val^p.val)*(ell*(ell-1)/(ell+p.val-2)^p.val)
  let a := fun y : PParabolic.Space n × ℝ => -(v y-u y)^ell*deriv eta y.2
  let e := fun y : PParabolic.Space n × ℝ => eta y.2 *
    ‖((ell+p.val-2)/p.val*(v y-u y)^((ell+p.val-2)/p.val-1)) • (Gv y-Gu y)‖^p.val
  let f := fun y : PParabolic.Space n × ℝ => inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
    ((ell*(ell-1)*eta y.2*(v y-u y)^(ell-2)) • (Gv y-Gu y))
  have hmix := PParabolic.Comparison.Internal.Necessity.difference_power_mixed_inequality p hp D hD b T hbt u v Gu Gv
    hu hv hL2 hbounded htrace hres ell hell eta heta hc hs heta0
  change (∫ y, a y+f y ∂μ) ≤ 0 at hmix
  have hpow := PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable p n D b T u v Gu Gv hu hv hL2 hbounded ell hell
  have hdeta : Continuous (deriv eta) := heta.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := hdeta.norm.bddAbove_range_of_hasCompactSupport hc.deriv.norm
  have hiP : Integrable (fun y => (v y-u y)^ell*deriv eta y.2) μ :=
    hpow.mul_bdd (hdeta.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun y => hC (mem_range_self y.2))
  have hiA : Integrable a μ := by
    apply hiP.neg.congr
    exact Eventually.of_forall fun y => by dsimp only [a,Pi.neg_apply];ring
  have hiE : Integrable e μ :=
    PParabolic.Comparison.Internal.Necessity.difference_power_gradient_integrable p n D b T u v Gu Gv hu hv hbounded ell hell eta heta hc
  obtain ⟨M,hM⟩ := hbounded
  have hgt := PParabolic.Comparison.Internal.Necessity.source_power_test_gradient_memLp p D b T (fun y => v y-u y) (fun y => Gv y-Gu y)
    (hv.value_memLp.sub hu.value_memLp) (hv.gradient_memLp.sub hu.gradient_memLp)
    M hM ell hell eta heta.continuous hc
  have hiF : Integrable f μ := PParabolic.Comparison.Internal.integrable_inner_of_dual_memLp μ p
    (PParabolic.Comparison.Internal.Necessity.difference_flux_memLp p n D b T u v Gu Gv hu hv) hgt
  have hpnt : ∀ᵐ y ∂μ, K*e y ≤ f y := by
    filter_upwards [hM] with y hy
    have hmono := mul_le_mul_of_nonneg_left
      (PParabolic.Comparison.Internal.Necessity.difference_power_diffusion_bound p hp n ell (v y-u y) hell hy.1 (Gv y) (Gu y)) (heta0 y.2)
    dsimp only [K,e,f]
    rw [inner_smul_right]
    calc
      _ = eta y.2 * (((2 : ℝ)^(2-p.val)*p.val^p.val)*(ell*(ell-1)/(ell+p.val-2)^p.val)*
          ‖((ell+p.val-2)/p.val*(v y-u y)^((ell+p.val-2)/p.val-1)) • (Gv y-Gu y)‖^p.val) := by ring
      _ ≤ eta y.2 * (ell*(ell-1)*(v y-u y)^(ell-2)*inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (Gv y-Gu y)) := hmono
      _ = _ := by ring
  have hle : (∫ y, a y+K*e y ∂μ) ≤ 0 :=
    (integral_mono_ae (hiA.add (hiE.const_mul K)) (hiA.add hiF)
      (hpnt.mono fun y hy => add_le_add (le_refl (a y)) hy)).trans hmix
  change (∫ t in Ioo b T,
    -(∫ x in D, (v (x,t)-u (x,t))^ell)*deriv eta t + K*eta t *
      ∫ x in D, ‖((ell+p.val-2)/p.val*(v (x,t)-u (x,t))^((ell+p.val-2)/p.val-1)) •
        (Gv (x,t)-Gu (x,t))‖^p.val) ≤ 0
  calc
    _ = ∫ t in Ioo b T, ∫ x in D, a (x,t)+K*e (x,t) := by
      apply integral_congr_ae
      filter_upwards [hiA.prod_left_ae,(hiE.const_mul K).prod_left_ae] with t htA htE
      rw [integral_add htA htE]
      simp only [a,e,integral_mul_const,integral_neg,integral_const_mul,mul_assoc]
    _ = ∫ y, a y+K*e y ∂μ := (integral_prod_symm _ (hiA.add (hiE.const_mul K))).symm
    _ ≤ 0 := hle
end Wiener.Necessity
