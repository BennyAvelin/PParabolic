/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.WindowIntegral
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter Function MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Identifying the source primitive on the inner window also identifies its
full physical-time integral, using the support of the same cutoff. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_physical_primitive_integral {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a T ρ : ℝ} (hρ : 0 < ρ)
    (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a (a+T)) (k : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a+T) → PParabolic.MixedGraph p hD)
    (U L : PParabolic.FunctionSpaces.Evolution.HPath D a (a+T))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)] U.interior)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a+T), (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => F₀.toFun (x,t.val))
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a (a+T) →
      F₀.toFun =ᶠ[𝓝 z] fun y => F.toFun y-k)
    (hsφ : tsupport φ ⊆ univ ×ˢ Ioo (a+ρ) (a+T-ρ)) (H : ℝ → ℝ) :
    let Z0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 T :=
      ⟨fun t => (U+L) (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
        (U+L).continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
    let innerG := fun t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) => ∫ x in D,
      H (Z0 (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x) *
        fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ))
    let physicalG := fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => ∫ x in D,
      H ((u t).val.snd x + F.toFun (x,t.val)-k) *
        fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))
    Integrable innerG (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) →
    Integrable physicalG (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) ∧
    (∫ t, physicalG t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+T)) =
      ∫ t, innerG t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ) := by
  dsimp only
  intro hi
  let g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ := fun t => ∫ x in D,
    H ((u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)).val.snd x + F.toFun (x,a+t.val)-k) *
      fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ))
  have he := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_inner_primitive_identification p hD hρ F F₀ k u U L hU hL φ hnear H
  have hgi : Integrable (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ g) (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) := by
    apply hi.congr
    filter_upwards [he] with t ht
    exact ht
  have hz : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, t.val ∉ Ioo (0+ρ) (T-ρ) → g t = 0 := by
    apply Filter.Eventually.of_forall
    intro t ht
    change (∫ x in D, H ((u (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)).val.snd x + F.toFun (x,a+t.val)-k) *
      fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ))) = 0
    apply integral_eq_zero_of_ae
    apply Filter.Eventually.of_forall
    intro x
    have hs : (x,a+t.val) ∉ tsupport φ := by
      intro hx
      have hv := (hsφ hx).2
      apply ht
      constructor <;> linarith [hv.1,hv.2]
    have hd : fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ)) = 0 := by
      by_contra hne
      exact hs ((tsupport_fderiv_apply_subset ℝ ((0 : PParabolic.Space n),(1 : ℝ))) (subset_tsupport _ hne))
    simp only [hd, mul_zero, Pi.zero_apply]
  obtain ⟨hg, hint⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_inner_window_full_integral hρ g hgi hz
  have hphys : (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => g (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t)) =
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+T) => ∫ x in D,
        H ((u t).val.snd x + F.toFun (x,t.val)-k) *
          fderiv ℝ φ (x,t.val) ((0 : PParabolic.Space n),(1 : ℝ))) := by
    funext t
    have ht : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a t) = t := by
      apply Subtype.ext
      simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime, PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
    simp only [g, ht]
    congr 1
    funext x
    simp [PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
  constructor
  · rw [← hphys]
    exact memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.Reception.TimeTranslation.memLp_unshiftTime a
      (memLp_one_iff_integrable.mpr hg))
  · rw [← hphys, PParabolic.Equation.Internal.Reception.TimeTranslation.integral_unshiftTime a hg, hint]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    exact ht.symm

end Wiener.Resolutivity.Dirichlet
end
