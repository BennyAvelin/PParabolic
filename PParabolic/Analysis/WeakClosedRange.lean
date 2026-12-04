/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation
namespace Wiener
end Wiener


/-! Weak limits in an actual closed isometric range, tested by every original
continuous linear functional. Hahn–Banach proves membership and extends tests. -/

public section

open Filter
open scoped Topology

namespace Wiener

/-- A closed real submodule contains every ambient weak limit of its elements. -/
private theorem mem_closedSubmodule_of_dual_tendsto
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Submodule ℝ Y) (hclosed : IsClosed (S : Set Y))
    (u : ℕ → Y) (v : Y) (hu : ∀ k, u k ∈ S)
    (hv : ∀ L : StrongDual ℝ Y, Tendsto (fun k => L (u k)) atTop (𝓝 (L v))) : v ∈ S := by
  by_contra hnot
  obtain ⟨f, c, hbelow, habove⟩ :=
    geometric_hahn_banach_closed_point S.convex hclosed hnot
  have hvanish (a : S) : f (a : Y) = 0 := by
    by_contra hfa
    let t : ℝ := (c + 1) / f (a : Y)
    have ht := hbelow (t • (a : Y)) (S.smul_mem t a.property)
    have hteq : f (t • (a : Y)) = c + 1 := by
      rw [map_smul]
      dsimp [t]
      field_simp [hfa]
    linarith only [ht, hteq]
  have hfv : f v = 0 := by
    have hlim := hv f
    have hzero : (fun k => f (u k)) = fun _ => (0 : ℝ) := by
      funext k
      exact hvanish ⟨u k, hu k⟩
    rw [hzero] at hlim
    exact (tendsto_const_nhds_iff.mp hlim).symm
  have hcpos : 0 < c := by simpa only [map_zero] using hbelow 0 S.zero_mem
  linarith only [hfv, hcpos, habove]

/-- An ambient weak limit in a complete isometric source pulls back to one
original source element, with convergence against every original dual test.
All extensions and range membership are proved here. -/
theorem _root_.PParabolic.Analysis.Internal.exists_lift_of_isometry_dual_tendsto
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X →ₗᵢ[ℝ] Y) (u : ℕ → X) (v : Y)
    (hv : ∀ L : StrongDual ℝ Y, Tendsto (fun k => L (e (u k))) atTop (𝓝 (L v))) :
    ∃ x : X, e x = v ∧
      ∀ L : StrongDual ℝ X, Tendsto (fun k => L (u k)) atTop (𝓝 (L x)) := by
  let S := e.toLinearMap.range
  have hclosed : IsClosed (S : Set Y) := e.isometry.isClosedEmbedding.isClosed_range
  have hmem := Wiener.mem_closedSubmodule_of_dual_tendsto S hclosed
    (fun k => e (u k)) v (fun k => ⟨u k, rfl⟩) hv
  let x := e.equivRange.symm ⟨v, hmem⟩
  have hx : e x = v := congrArg Subtype.val (e.equivRange.apply_symm_apply ⟨v, hmem⟩)
  refine ⟨x, hx, ?_⟩
  intro L
  let test : StrongDual ℝ S := L.comp e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨F, hF, _⟩ := exists_extension_norm_eq S test
  have hext (a : X) : F (e a) = L a := by
    have h := hF (e.equivRange a)
    change F (e a) = L (e.equivRange.symm (e.equivRange a)) at h
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    exact h
  have hlim := hv F
  simp only [hext, ← hx] at hlim
  exact hlim

end Wiener
