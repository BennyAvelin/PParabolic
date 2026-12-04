/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.CutoffBalance
public import PParabolic.Regularity.Singular.Mass.Flux
public import PParabolic.Regularity.Caccioppoli.Slices
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Original-energy cutoff balance for the actual joint physical gradient. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Singular
open Evolution Caccioppoli

/-- Transfer the derived endpoint balance to any genuine joint gradient.
Product integrability is proved before changing integration order. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_joint_cutoff_balance
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) u z d)
    {U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G)
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ D) :
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      (∫ x, u s x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, u t x*χ x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)
        ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    unfold PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
    infer_instance
  have hgradcont := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hχ.of_le (by norm_num))
  obtain ⟨K,hK⟩ := hgradcont.norm.bddAbove_range_of_hasCompactSupport
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcχ).norm
  have ht : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)
      p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    MemLp.of_bound (hgradcont.comp continuous_fst).aestronglyMeasurable K
      (Eventually.of_forall fun y => hK (mem_range_self y.1))
  have hflux := PParabolic.Equation.Internal.integrable_pFlux_inner p hG ht
  obtain ⟨_hi,hbalance⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_cutoff_witness_balance hp hbt h χ hχ hcχ hsχ
  have htime : (fun τ => ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient χ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun τ => ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,τ)))
        (PParabolic.FunctionSpaces.smoothSpatialGradient χ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hrep.2.2] with τ hτ
    apply integral_congr_ae
    filter_upwards [hτ.2] with x hx
    rw [hx]
  refine ⟨hflux,?_⟩
  intro s t hst
  calc
    _ = ∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z τ).gradientLp x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient χ x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hbalance s t hst
    _ = ∫ τ, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,τ)))
        (PParabolic.FunctionSpaces.smoothSpatialGradient χ x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
      integral_congr_ae (htime.filter_mono (ae_mono Measure.restrict_le_self))
    _ = _ := (PParabolic.Regularity.LocalEnergy.Caccioppoli.integral_cylinderSlice_eq_iterated hb s t hflux).symm

/-- The actual source cutoff gradient and annular plateau give the weighted
physical flux bound on every ordered closed time slice. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_joint_flux_holder
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hbD : Bornology.IsBounded D)
    {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    {χ η : PParabolic.Space n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hη : Continuous η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hηχ : ∀ x, PParabolic.FunctionSpaces.smoothSpatialGradient χ x ≠ 0 → η x = 1)
    {K : ℝ} (hK : 0 ≤ K) (hχK : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ K) :
    |∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)
        ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t| ≤
      K*(∫ y, ‖G y‖^p.val*η y.1^p.val ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t)^((p.val-1)/p.val)*
        (PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t).real univ^(1/p.val) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    infer_instance
  let : IsFiniteMeasure (PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure D s t) := by
    unfold PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure
    infer_instance
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_weighted_flux_holder p (hG.mono_measure (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_le s t))
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hχ.of_le (by norm_num))).comp
      continuous_fst).aestronglyMeasurable
    (hη.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun y => hη01 y.1)
    (Eventually.of_forall fun y => hηχ y.1) hK
    (Eventually.of_forall fun y => hχK y.1)

end Wiener.LocalEnergy.Singular
