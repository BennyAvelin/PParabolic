/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.OriginalEnergy
public import PParabolic.Regularity.Singular.Mass.JointFlux
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! A common physical gradient for original-input annular energy and mass balance. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Singular
open Evolution Caccioppoli

/-- Original data produce both identities with one physical gradient. This
consumer supplies no upper annular bound, persistence estimate or extinction
hypothesis and does not claim the final mass/extinction theorem. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_original_energy_flux_constant (p : PParabolic.Exponent) :
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (R : ℝ) (_hR : 0 < R)
      (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (T : ℝ) (hT : 0 < T)
      (M : ℝ) (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6*R)))
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6*R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ u0 x ∧ u0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), x ∉ PParabolic.euclideanBall R → u0 x = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp hT u0 (fun _ _ _ => 0) u →
      ∀ (χ η : PParabolic.Space n → ℝ),
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ PParabolic.euclideanBall (6*R) →
        ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ {x | 3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2} →
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      ∃ (z : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R)))
        (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
        (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (6*R)) 0 T)),
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R)) u z U G ∧
        (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (6*R)) 0 T, 0 ≤ U y ∧ U y ≤ M) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
          (∫ y, ‖G y‖ ^ p.val * η y.1 ^ p.val
            ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure (PParabolic.euclideanBall (6*R)) (PParabolic.FunctionSpaces.Evolution.initialTime hT) t) ≤
          Cp * ∫ y, |U y| ^ p.val * ‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖ ^ p.val
            ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure (PParabolic.euclideanBall (6*R)) (PParabolic.FunctionSpaces.Evolution.initialTime hT) t) ∧
        ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
          (∫ x, u s x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) -
            (∫ x, u t x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))) =
          ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)
            ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure (PParabolic.euclideanBall (6*R)) s t := by
  obtain ⟨Cp,hCp,henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_original_annular_caccioppoli_constant p
  refine ⟨Cp,hCp,?_⟩
  intro n hn R hR hp T hT M u0 u hb hs hu χ η hχ hcχ hsχ hη hcη hsη hη01
  obtain ⟨z,U,G,⟨d,hw⟩,hrep,hrange,_hiG,_hiS,he⟩ :=
    henergy n hn R hR hp T hT M u0 u hb hs hu η hη hcη hsη hη01
  obtain ⟨_hiFlux,hbalance⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_joint_cutoff_balance hp hT hw hrep
    (Lp.memLp G) χ hχ hcχ hsχ
  exact ⟨z,U,G,hrep,hrange,he,hbalance⟩

end Wiener.LocalEnergy.Singular
