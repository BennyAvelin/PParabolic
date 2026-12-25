/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
import Mathlib.Topology.ContinuousMap.Compact
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.NullMeasurable
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HPath
end Wiener.Evolution.HPath


/-! Actual joint representatives from the original H path and Bochner V profile.
-/

public section

noncomputable section
open MeasureTheory Filter

namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

private theorem exists_scalar_fubini_at_index
    (hD : Bornology.IsBounded D) (r : PParabolic.Exponent) (q : ENNReal) [Fact (1 ≤ q)] (hr : r.q = q) :
    ∃ e : Lp ℝ q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
        Lp (Lp ℝ q (PParabolic.FunctionSpaces.spatialMeasure D)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ∀ g, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (g t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => e.symm g (x, t) := by
  subst q
  obtain ⟨e, _, he⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hD b T (E := ℝ) r
  exact ⟨e, he⟩

/-- A continuous closed H path belongs to every time Lr space, including L∞.
The bound is derived from compactness of its actual closed time domain.
-/
theorem _root_.PParabolic.FunctionSpaces.Evolution.HPath.memLp_interior (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (r : ENNReal) :
    MemLp (PParabolic.FunctionSpaces.Evolution.HPath.interior u) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  exact MemLp.of_bound u.continuous_interior.aestronglyMeasurable ‖u‖
    (Eventually.of_forall fun t => u.norm_coe_le_norm (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))

/-- The original H path and V-valued Bochner profile produce one pair of joint
representatives with the full original section correspondence. No joint field,
section-selection map, or representative-existence hypothesis is assumed.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n),
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G ∧
      MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hu := u.memLp_interior 2
  obtain ⟨eU, heU⟩ := Wiener.Evolution.exists_scalar_fubini_at_index (b := b) (T := T) hb
    two 2 (by norm_num [two, PParabolic.Exponent.q])
  let U := eU.symm (hu.toLp (PParabolic.FunctionSpaces.Evolution.HPath.interior u))
  have hg : MemLp (fun t => (z t).gradientLp) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry.toContinuousLinearMap.comp_memLp' hz
  obtain ⟨eG, _, heG⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := PParabolic.HilbertVec n) p
  let G := eG.symm (hg.toLp (fun t => (z t).gradientLp))
  refine ⟨U, G, ⟨(Lp.memLp U).aestronglyMeasurable, (Lp.memLp G).aestronglyMeasurable, ?_⟩, ?_, Lp.memLp G⟩
  · filter_upwards [heU (hu.toLp (PParabolic.FunctionSpaces.Evolution.HPath.interior u)), hu.coeFn_toLp,
      heG (hg.toLp (fun t => (z t).gradientLp)), hg.coeFn_toLp]
      with t hU htU hG htG
    rw [htU] at hU
    rw [htG] at hG
    exact ⟨hU.symm, hG.symm⟩
  · exact Lp.memLp U

end Wiener.Evolution
