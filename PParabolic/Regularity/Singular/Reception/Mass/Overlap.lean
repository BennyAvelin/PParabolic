/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Reception.Mass.Order
public import PParabolic.Regularity.Singular.Mass.Restart
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! Genuine comparison with the original forced path on the physical overlap. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Reception.Singular
open Evolution

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.homogeneous_le_original_on_overlap {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1) (ht1 : t.val < 1) (h1H : 1 ≤ t.val+8)
    {f : PParabolic.Space n × ℝ → ℝ} {u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1}
    {a0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64)}
    {v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) t.val (t.val+8)}
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
      hp (by norm_num : (-5:ℝ)<1) 0 (fun x s _ => f (x,s.val)) u)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
      hp (by linarith : t.val < t.val+8) a0 (fun _ _ _ => 0) v)
    (hf : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1, 0 ≤ f y)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), a0 x ≤ u t x) :
    ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime t.val 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64),
        (v.restrictHorizon h1H) s x ≤ (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath u t.property.1) s x := by
  have htimeSub : Ioo t.val 1 ⊆ Ioo (-5:ℝ) 1 :=
    fun _ hs => ⟨t.property.1.trans_lt hs.1,hs.2⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 64) t.val 1 ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 64) (-5) 1 :=
    Measure.prod_mono le_rfl (Measure.restrict_mono htimeSub le_rfl)
  have hfo : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall 64) t.val 1, 0 ≤ f (y.1,y.2.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr (ae_mono hμ hf)
  have hrestart := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_solution t.property.1 ht1 hu
  have hinit : u ⟨t.val,t.property.1,ht1.le⟩ = u t :=
    congrArg u (Subtype.ext rfl)
  rw [hinit] at hrestart
  exact PParabolic.Regularity.Internal.Reception.Singular.homogeneous_le_forced hp ht1 (hv.restrictHorizon ht1 h1H) hrestart hfo hi

end Wiener.Reception.Singular
