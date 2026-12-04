/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Analysis.LpDuality.Representation
public import PParabolic.FunctionSpaces.Lp.FiniteLpCoordinates
import Mathlib.Analysis.InnerProductSpace.Dual
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.FluxAverage
end Wiener.Replacement.FluxAverage


/-! Exact representation of every continuous dual test on finite-measure
Euclidean-valued Lp, derived from scalar duality and finite coordinates. -/

public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Wiener.Replacement.FluxAverage

theorem _root_.PParabolic.Existence.Internal.Replacement.FluxAverage.exists_eq_fluxLpPairing {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ)) :
    ∃ g : Lp (PParabolic.HilbertVec n) p.q μ, L = (PParabolic.Analysis.Internal.fluxLpPairing p).flip g := by
  classical
  let b := Module.finBasis ℝ (PParabolic.HilbertVec n)
  let c := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p.dual μ
  let i := PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p.dual μ
  have hscalar (k : Fin (Module.finrank ℝ (PParabolic.HilbertVec n))) :
      ∃ g : Lp ℝ p.q μ, ∀ v : Lp ℝ p.dual.q μ,
        L (i k v) = ∫ x, g x * v x ∂μ := by
    have hr := PParabolic.Analysis.Internal.LpDuality.exists_integral_representation p.dual (L.comp (i k))
    change ∃ g : Lp ℝ p.dual.dual.q μ,
      (∀ v, (L.comp (i k)) v = ∫ x, g x * v x ∂μ) ∧ ‖g‖ ≤ ‖L.comp (i k)‖ at hr
    rw [show p.dual.dual.q = p.q from congrArg PParabolic.Exponent.q p.dual_dual] at hr
    obtain ⟨g, hg, _⟩ := hr
    exact ⟨g, hg⟩
  choose g hg using hscalar
  let v := fun k => (InnerProductSpace.toDual ℝ (PParabolic.HilbertVec n)).symm
    (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate b k)
  let G := fun k => (ContinuousLinearMap.toSpanSingleton ℝ (v k)).compLpL p.q μ (g k)
  refine ⟨∑ k, G k, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  have hpair (k) : L (i k (c k f)) = PParabolic.Analysis.Internal.fluxLpPairing p f (G k) := by
    rw [hg, PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coeFn_coordinateLp b p.dual μ k f,
      ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.toSpanSingleton ℝ (v k)) (g k)]
      with x hx hG
    change c k f x = b.equivFun (f x) k at hx
    change G k x = g k x • v k at hG
    rw [hx, hG, inner_smul_right, real_inner_comm]
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  calc
    L f = L (∑ k, i k (c k f)) :=
      congrArg L (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate_reconstruction b p.dual μ f)
    _ = ∑ k, L (i k (c k f)) := map_sum L _ _
    _ = ∑ k, PParabolic.Analysis.Internal.fluxLpPairing p f (G k) := Finset.sum_congr rfl (fun k _ => hpair k)
    _ = PParabolic.Analysis.Internal.fluxLpPairing p f (∑ k, G k) := (map_sum (PParabolic.Analysis.Internal.fluxLpPairing p f) _ _).symm
    _ = _ := rfl

end Wiener.Replacement.FluxAverage
