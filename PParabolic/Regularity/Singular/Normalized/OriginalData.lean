/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Normalized
public import PParabolic.Regularity.Singular.Lower.CanonicalBounds
import PParabolic.Regularity.Upper.Energy.Dirichlet
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! Construction of a measurable representative from a homogeneous energy
solution, with finite canonical lower limit on the open cylinder. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

/-- For a homogeneous energy solution with bounded, supported initial data and
mass bounded below, there is a measurable representative whose canonical lower
limit has a positive bound on the stated cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_normalized_positivity_from_original_data
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ m0 c1 : ℝ, 0 < m0 ∧ 0 < c1 ∧
    ∀ (T M : ℝ) (hT6 : 6 < T) (z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64))
      (z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ z0 x ∧ z0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), x ∉ PParabolic.euclideanBall 2 → z0 x = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        (lt_trans (by norm_num : (0:ℝ)<6) hT6) z0 (fun _ _ _ => 0) z →
      m0 ≤ (∫ x in PParabolic.euclideanBall 2, z0 x) →
      ∃ Z : PParabolic.Space n × ℝ → ℝ,
        AEStronglyMeasurable Z (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) 0 T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
          (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
            (z.interior t : PParabolic.Space n → ℝ)) ∧
        (∀ y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 T,
          (0 : EReal) ≤ PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 T) Z y ∧
          PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 T) Z y ≤ (M : EReal)) ∧
        (∀ y : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) 64) 0 T,
          y.val.1 ∈ PParabolic.euclideanBall 2 → y.val.2 ∈ Icc (5/4:ℝ) 5 →
          ((2*c1:ℝ) : EReal) ≤ PParabolic.essLiminf (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) 0 T) Z y) := by
  obtain ⟨m0,c1,hm0,hc1,hmain⟩ := PParabolic.positivity_of_mass_singular n hn p hpLow hpHigh
  refine ⟨m0,c1,hm0,hc1,?_⟩
  intro T M hT6 z0 z hi hs hz hmass
  have hT : 0 < T := lt_trans (by norm_num : (0:ℝ)<6) hT6
  obtain ⟨profile,d,hw⟩ := hz.2
  obtain ⟨Z,_G,hraw,hshare⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_of_evolutionWitness hn p
      (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) hT z profile d hw
  have hZ := hraw.value_aestronglyMeasurable
  have hZpath := hshare.mono fun _ ht => ht.1
  refine ⟨Z,hZ,hZpath,?_,hmain T M hT6 z0 z Z hi hs hz hZ hZpath hmass⟩
  intro y
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.canonicalLower_interval_of_evolution hn p (PParabolic.euclideanBall 64)
    (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
    (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) 0 T M hT z0 z hi hz Z hZ hZpath y

end Wiener.LocalEnergy.Singular.Lower
