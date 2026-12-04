/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Bilinear
namespace Wiener
end Wiener


/-! Surjectivity of canonical real bidual evaluation passes to closed submodules
and across actual continuous linear equivalences. These are generic conditional
transfer theorems; no ambient Lp or Dirichlet reflexivity is asserted. -/

@[expose] public section

namespace Wiener

/-- A closed submodule inherits surjectivity of canonical bidual evaluation
from its ambient real normed space. Hahn–Banach supplies all extensions. -/
theorem _root_.PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_closedSubmodule
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Submodule ℝ Y) (hClosed : IsClosed (S : Set Y))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S) := by
  classical
  let restrict : (Y →L[ℝ] ℝ) →L[ℝ] (S →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ S Y ℝ).flip S.subtypeL
  intro B
  obtain ⟨y, hy⟩ := hY (B.comp restrict)
  have hyS : y ∈ S := by
    by_contra hnot
    obtain ⟨f, c, hbelow, habove⟩ :=
      geometric_hahn_banach_closed_point S.convex hClosed hnot
    have hvanish (a : S) : f (a : Y) = 0 := by
      by_contra hfa
      let t : ℝ := (c + 1) / f (a : Y)
      have htmem : t • (a : Y) ∈ S := S.smul_mem t a.property
      have ht := hbelow (t • (a : Y)) htmem
      have hteq : f (t • (a : Y)) = c + 1 := by
        rw [map_smul]
        dsimp [t]
        field_simp [hfa]
      linarith only [ht, hteq]
    have hrestrict : restrict f = 0 := by
      ext a
      change f (a : Y) = 0
      exact hvanish a
    have hEval := congrArg
      (fun T : StrongDual ℝ (StrongDual ℝ Y) => T f) hy
    have hfy : f y = 0 := by
      simpa only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
        hrestrict, map_zero] using hEval
    have hcpos : 0 < c := by simpa only [map_zero] using hbelow 0 S.zero_mem
    linarith only [hfy, hcpos, habove]
  let s : S := ⟨y, hyS⟩
  refine ⟨s, ?_⟩
  ext ℓ
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq S ℓ
  have hrestrictL : restrict L = ℓ := by
    ext a
    exact hL a
  have hEval := congrArg
    (fun T : StrongDual ℝ (StrongDual ℝ Y) => T L) hy
  have hEval' : L y = B (restrict L) := by
    simpa only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply] using hEval
  calc
    (NormedSpace.inclusionInDoubleDual ℝ S s) ℓ = ℓ s :=
      NormedSpace.dual_def ℝ S s ℓ
    _ = L y := (hL s).symm
    _ = B (restrict L) := hEval'
    _ = B ℓ := by rw [hrestrictL]

/-- Transport surjectivity of canonical bidual evaluation across an actual
continuous linear equivalence. -/
theorem _root_.PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_of_continuousLinearEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y) := by
  intro B
  let pull : StrongDual ℝ X →L[ℝ] StrongDual ℝ Y :=
    (ContinuousLinearMap.compL ℝ Y X ℝ).flip e.symm.toContinuousLinearMap
  obtain ⟨x, hx⟩ := hX (B.comp pull)
  refine ⟨e x, ?_⟩
  ext f
  have hpull : pull (f.comp e.toContinuousLinearMap) = f := by
    ext y
    change f (e (e.symm y)) = f y
    rw [e.apply_symm_apply]
  have heval := congrArg
    (fun T : StrongDual ℝ (StrongDual ℝ X) => T (f.comp e.toContinuousLinearMap)) hx
  simpa only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply, hpull,
    ContinuousLinearEquiv.coe_coe] using heval

end Wiener
