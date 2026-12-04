/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.BoxUnion.UsePoissonMinimizer
public import PParabolic.Elliptic.EllipticBoundaryCaps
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

/-- For one fixed bounded variational Poisson datum, every boundary point and
positive tolerance admits the two local elliptic truncations. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.poisson_boundary_positive_parts_for_fixed_minimizer {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (hbtrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (hbeq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (M : ℝ) (hM : 0 ≤ M)
    (hbnd : ∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ M) :
    (0 ≤ M) ∧
      (∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ M) ∧
      ∀ x0 : PParabolic.Space n, x0 ∈ frontier D → ∀ ε : ℝ, 0 < ε →
        ∃ r0 : ℝ, 0 < r0 ∧
          (∀ x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, |g x-g x0| < ε) ∧
          let wp := fun x => max (b.toFun x-g x0-ε) 0
          let wm := fun x => max (g x0-ε-b.toFun x) 0
          let Gp := fun x => if g x0+ε < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0
          let Gm := fun x => if b.toFun x < g x0-ε then -PParabolic.HilbertVec.ofVec (b.grad x) else 0
          PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 wp ∧
          PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 wm ∧
          PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 wp Gp 1 ∧
          PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 wm Gm 1 ∧
          (∀ x, 0 ≤ wp x) ∧
          (∀ x, 0 ≤ wm x) ∧
          (∀ᵐ x ∂volume.restrict D, wp x ≤ M + |g x0|) ∧
          (∀ᵐ x ∂volume.restrict D, wm x ≤ M + |g x0|) := by
  refine ⟨hM, hbnd, ?_⟩
  intro x0 hx0 ε hε
  obtain ⟨r0, hr0, hosc, hparts⟩ :=
    PParabolic.Elliptic.Internal.Comparison.poisson_boundary_positive_parts hn p D hD hDb hDl g hg b hbtrace hbeq x0 hx0 ε hε
  rcases hparts with ⟨hwpTrace, hwmTrace, hwpSub, _hwmSubZero, hwmSub⟩
  refine ⟨r0, hr0, hosc, hwpTrace, hwmTrace, hwpSub, hwmSub, ?_, ?_, ?_, ?_⟩
  · intro x
    exact le_max_right _ _
  · intro x
    exact le_max_right _ _
  · filter_upwards [hbnd] with x hx
    have hbUpper : b.toFun x ≤ M := (abs_le.mp hx).2
    apply max_le
    · have hneg : -g x0 ≤ |g x0| := by
        simpa only [abs_neg] using (le_abs_self (-g x0))
      linarith
    · positivity
  · filter_upwards [hbnd] with x hx
    have hbLower : -b.toFun x ≤ M := by
      have hh := (abs_le.mp hx).1
      linarith
    apply max_le
    · have hgUpper : g x0 ≤ |g x0| := le_abs_self _
      linarith
    · positivity

end Wiener.Resolutivity.Dirichlet
end
