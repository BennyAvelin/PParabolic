/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Comparison.DifferenceEnergy.Energy
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity


public section

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Sharp difference diffusion, zero-mass reduction, and distributional power energy
on the original potentials in the necessity argument. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_mass_power_energy (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ cp : ℝ, 0 < cp ∧
      (∀ (n : ℕ) (xi zeta : PParabolic.HilbertVec n),
        (2 : ℝ)^(2-p.val)*‖xi-zeta‖^p.val ≤
          inner ℝ (PParabolic.Equation.pFlux p xi-PParabolic.Equation.pFlux p zeta) (xi-zeta)) ∧
      ∀ (n : ℕ) (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (b T : ℝ) (_hbt : b < T)
      (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ),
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
    (∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫⁻ x in D, ENNReal.ofReal (v (x,t)-u (x,t))) ≤ ENNReal.ofReal M) →
    (M=0 → ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => v (x,t)) =ᵐ[volume.restrict D] (fun x => u (x,t))) ∧
    ∀ (ell : ℝ), 2 ≤ ell → ∀ (eta : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) eta →
      HasCompactSupport eta → tsupport eta ⊆ Ioo b T → (∀ t, 0 ≤ eta t) →
      Integrable (fun y => (v y-u y)^ell) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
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
  obtain ⟨cp,hcp,H⟩ := PParabolic.Comparison.Internal.Necessity.difference_power_energy p hp
  refine ⟨cp,hcp,fun n xi zeta => PParabolic.Equation.Internal.Necessity.pFlux_sharp_monotonicity p hp n xi zeta,?_⟩
  intro n D hD b T hbt u v Gu Gv M hu hv hL2 hb htrace hres hmass
  constructor
  · intro hM
    obtain ⟨B,hB⟩ := hb
    have hnn : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
        0 ≤ v (x,t)-u (x,t) :=
      (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hB)).mono
        fun t ht => ht.mono fun x hx => hx.1
    have hm := (hv.value_memLp.aestronglyMeasurable.sub hu.value_memLp.aestronglyMeasurable).prodMk_right
    filter_upwards [hmass,hnn,hm] with t ht hnt hmt
    have hzMass : (∫⁻ x in D, ENNReal.ofReal (v (x,t)-u (x,t))) = 0 := by
      rw [hM,ENNReal.ofReal_zero] at ht
      exact le_antisymm ht bot_le
    have hz := (lintegral_eq_zero_iff' hmt.aemeasurable.ennreal_ofReal).mp hzMass
    filter_upwards [hnt,hz] with x hx hzx
    exact sub_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hzx) hx)
  · intro ell hell eta heta hc hs heta0
    exact ⟨PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable p n D b T u v Gu Gv hu hv hL2 hb ell hell,
      H n D hD b T hbt u v Gu Gv hu hv hL2 hb htrace hres ell hell eta heta hc hs heta0⟩

end Wiener.Necessity
