/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Annular.Geometry
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! Fixed source-free spatial margins for the receiving annulus. -/
public section
noncomputable section
open Set
namespace Wiener.Reception.Singular
open Wiener.LocalEnergy

private theorem spatialLength_add_le {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x+y) ≤ PParabolic.spatialLength x + PParabolic.spatialLength y := by
  simp only [PParabolic.Analysis.spatialLength_eq_norm]
  change ‖PParabolic.HilbertVec.ofVecL n (x+y)‖ ≤ ‖PParabolic.HilbertVec.ofVecL n x‖ + ‖PParabolic.HilbertVec.ofVecL n y‖
  rw [map_add]
  exact norm_add_le _ _

/-- The same fixed radius works at every closed annular center. -/
theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.annular_ball_geometry {n : ℕ} {x0 : PParabolic.Space n}
    (hx0 : x0 ∈ PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n) :
    PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (1/128) ⊆
      {x | (9/8:ℝ) < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < (2:ℝ)} := by
  intro x hx
  have hx' : PParabolic.spatialLength (x-x0) < (1/128:ℝ) := hx
  have hu := Wiener.Reception.Singular.spatialLength_add_le (x-x0) x0
  rw [sub_add_cancel] at hu
  have hl := Wiener.Reception.Singular.spatialLength_add_le (x0-x) x
  rw [sub_add_cancel] at hl
  have hsym : PParabolic.spatialLength (x0-x) = PParabolic.spatialLength (x-x0) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.Analysis.spatialLength_eq_norm]
    have he : PParabolic.HilbertVec.ofVec (x0-x) = -PParabolic.HilbertVec.ofVec (x-x0) := by
      change PParabolic.HilbertVec.ofVecL n (x0-x) = -PParabolic.HilbertVec.ofVecL n (x-x0)
      rw [← map_neg,neg_sub]
    rw [he,norm_neg]
  rw [hsym] at hl
  constructor <;> linarith only [hu,hl,hx',hx0.1,hx0.2]

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.closedOuterAnnulus_subset_ball64 (n : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n ⊆ PParabolic.euclideanBall 64 := by
  intro x hx
  change PParabolic.spatialLength x < 64
  linarith only [hx.2]

end Wiener.Reception.Singular
