/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.Energy
public import PParabolic.Regularity.Singular.Mass.Source
public import PParabolic.Regularity.Singular.Mass.JointFlux
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import PParabolic.Existence.Reaction.IntervalPreservation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! The lower argument's common-gradient energy and flux identities from original PDE data.
The weighted initial energy is retained on arbitrary closed [s,t]. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.LocalEnergy.Singular.Lower
open Evolution Caccioppoli

/-- All joint fields, the common physical gradient, original weak witness,
endpoint energy and physical cutoff balance are produced from original data.
No local annular height or energy estimate is an input. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_lower_original_energy_flux_constant (p : PParabolic.Exponent) :
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (D : Set (PParabolic.Space n))
      (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
      (T M : ℝ) (hT : 0 < T) (u0 : PParabolic.FunctionSpaces.ValueLp D) (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
      (χ η : PParabolic.Space n → ℝ),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ M) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hT u0 (fun _ _ _ => 0) u →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ D →
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      ∃ (z : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
        (d : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
        (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
        (G : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D 0 T)),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) u z d ∧
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G ∧
        (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D 0 T, 0 ≤ U y ∧ U y ≤ M) ∧
        Integrable (fun y => ‖G y‖^p.val*η y.1^p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D 0 T) ∧
        Integrable (fun y => |U y|^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖^p.val)
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D 0 T) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
          (∫ x, (u t x)^2*η x^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) +
            (∫ y, ‖G y‖^p.val*η y.1^p.val ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t) ≤
          (∫ x, (u s x)^2*η x^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) +
            Cp * ∫ y, |U y|^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖^p.val
              ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
          (∫ x, u s x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D) - (∫ x, u t x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
            ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)
              ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t) := by
  obtain ⟨Cp,hCp,hestimate⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_spatial_caccioppoli_constant p
  refine ⟨Cp,hCp,?_⟩
  intro n hn D ho hb hp T M hT u0 u χ η hi hsol hχ hcχ hsχ hη hcη hsη hη01
  obtain ⟨z,d,hw⟩ := hsol.2
  obtain ⟨U,G,hrep,_hU2,_hGp⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives u z hw.1
  have hzero : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D 0 T 0 (fun _ _ _ => 0) := by
    exact ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
  have hglobal := hsol.interval_invariant_joint hp hT hzero hi
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl) hrep
  have habs : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D 0 T, |U y| ≤ M :=
    hglobal.mono fun _ hy => (abs_of_nonneg hy.1).trans_le hy.2
  have hfull := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_full_witness hp hw
  obtain ⟨a,ha,hgrad,herror,henergy⟩ := hestimate n hn D ho hb hp 0 T hT η
    hη hcη hsη (fun x => (hη01 x).1) (fun x => (hη01 x).2)
    u (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d U M
    hfull.1 hfull.2 hrep.1 (hrep.2.2.mono fun _ ht => ht.1) habs
  have ha' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      (fun x => a (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) := by
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ha
  have hrepA : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U a :=
    ⟨hrep.1,Lp.aestronglyMeasurable a, by
      filter_upwards [hrep.2.2,ha'] with t ht hta
      exact ⟨ht.1,hta⟩⟩
  have hbalance := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_joint_cutoff_balance hp hT hw
    hrepA (Lp.memLp a) χ hχ hcχ hsχ
  exact ⟨z,d,U,a,hw,hrepA,hglobal,hgrad,herror,henergy,hbalance.2⟩

end Wiener.LocalEnergy.Singular.Lower
