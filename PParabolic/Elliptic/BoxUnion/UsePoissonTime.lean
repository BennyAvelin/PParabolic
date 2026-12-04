/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.BoxUnion.UsePoissonMinimizer
public import PParabolic.Elliptic.PoissonTimeData
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Comparison
open scoped Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The weak solution and all finite-interval energy statements use the fixed
bounded variational Poisson datum supplied by the preceding application. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.poisson_subtract_time_for_fixed_minimizer {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (hbtrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (hbeq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (M : ℝ) (hM : 0 ≤ M)
    (hbnd : ∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ M) :
    PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
      PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      (0 ≤ M) ∧
      (∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ M) ∧
      PParabolic.IsWeakSolution p (D ×ˢ (univ : Set ℝ))
        (fun z => b.toFun z.1-z.2) ∧
      (∀ a d : ℝ, a < d →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d
          (fun z => b.toFun z.1-z.2)
          (fun z => PParabolic.HilbertVec.ofVec (b.grad z.1))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) (1 : ℝ)),
        ∀ᵐ x ∂volume.restrict D, |b.toFun x-t| ≤ M+1) := by
  obtain ⟨hweak, henergy⟩ :=
    PParabolic.Elliptic.Internal.Comparison.poisson_subtract_time_is_weak_solution p D hD hDb hDl b hbeq
  have hlocalBound :
      ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) (1 : ℝ)),
        ∀ᵐ x ∂volume.restrict D, |b.toFun x-t| ≤ M+1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htAbs : |t| ≤ 1 := (abs_lt.mpr ⟨ht.1, ht.2⟩).le
    filter_upwards [hbnd] with x hx
    calc
      |b.toFun x-t| ≤ |b.toFun x|+|t| := by
        calc
          |b.toFun x-t| ≤ |b.toFun x-(0:ℝ)|+|(0:ℝ)-t| :=
            abs_sub_le (b.toFun x) 0 t
          _ = |b.toFun x|+|t| := by simp
      _ ≤ M+1 := add_le_add hx htAbs
  exact ⟨hbtrace, hbeq, hM, hbnd, hweak, henergy, hlocalBound⟩

end Wiener.Resolutivity.Dirichlet
end
