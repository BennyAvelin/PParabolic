/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Test
public import PParabolic.Equation.Weak.Testing.Range
import PParabolic.Equation.Weak.Basic.Restriction

/-! Original distributional local source data produce genuine nonnegative
power tests of their actual interior Steklov averages. -/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Wiener.LocalEnergy.Power

/-- This original-data consumer constructs the Sobolev profile, its
range-preserving averages and the actual nonnegative power Dirichlet tests.
The result gives range-preserving averages and admissible nonnegative power tests. -/
private theorem exists_local_power_steklov_tests {n : ℕ} (hn : 2 ≤ n) {p : PParabolic.Exponent}
    {D U : Set (PParabolic.Space n)} {b T a c eps M : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g)
    (hU : IsOpen U) (hc : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (hba : b < a) (hac : a < c) (hcT : c < T) (heps : 0 < eps)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M)
    (phi : PParabolic.Space n × ℝ → ℝ)
    (hphi : ∀ t ∈ Ioo a c, ContDiff ℝ (⊤ : ℕ∞) (fun x => phi (x,t)))
    (hcphi : ∀ t ∈ Ioo a c, HasCompactSupport (fun x => phi (x,t)))
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hphi0 : ∀ t ∈ Ioo a c, ∀ x, 0 ≤ phi (x,t)) :
    ∃ z : ℝ → PParabolic.Sobolev p hU, MemLp z p.q volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo a c),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (fun x => v (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (fun x => g (x,t))) ∧
      ∀ (h t : ℝ), 0 < h → a < t → t+h < c →
        ∃ w : PParabolic.FunctionSpaces.DirichletSpace hn p hU (hc.isBounded.subset subset_closure),
          ((w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
            fun x => phi (x,t) ^ p.val * (PParabolic.Analysis.Internal.movingTimeAverage h z t).val.fst x ^ eps) ∧
          ((w.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
            fun x => (eps * (PParabolic.Analysis.Internal.movingTimeAverage h z t).val.fst x ^ (eps - 1) *
                phi (x,t) ^ p.val) • (PParabolic.Analysis.Internal.movingTimeAverage h z t).val.snd x +
              (p.val * phi (x,t) ^ (p.val - 1) *
                (PParabolic.Analysis.Internal.movingTimeAverage h z t).val.fst x ^ eps) •
                PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => phi (x,t)) x) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w.scalarLp x) := by
  have he := h.toHasLocalEnergy.localEnergy U hU hc hUD a c hba hac hcT
  have hrestrict : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a c ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩)
  obtain ⟨z, hz, hsections, havg⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_energy_steklov_range hU
    (hc.isBounded.subset subset_closure) he (ae_mono hrestrict hrange)
  refine ⟨z, hz, hsections, ?_⟩
  intro h t hh hat hthc
  have ht : t ∈ Ioo a c := ⟨hat, (lt_add_of_pos_right t hh).trans hthc⟩
  exact PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_test hn p hU (hc.isBounded.subset subset_closure)
    (PParabolic.Analysis.Internal.movingTimeAverage h z t) heps (havg h t hh hat hthc)
    (fun x => phi (x,t)) (hphi t ht) (hcphi t ht) (hsphi t ht) (hphi0 t ht)

end Wiener.LocalEnergy.Power
