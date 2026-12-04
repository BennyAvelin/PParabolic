/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Obstacle.Penalty.PathUniqueness
import PParabolic.Obstacle.Penalty.SmoothTranslations

/-!
The initial zero strip for the selected clipped penalty family.
-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

private theorem zero_penalty_solution {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψzero : ∀ x t, t ∈ Ioo b T → ψ (x, t) = 0) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      hDopen hDbounded hp hbt 0
      (fun x t s => ((N : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0)
      (0 : PParabolic.FunctionSpaces.Evolution.HPath D b T) := by
  refine ⟨by simp, ?_⟩
  refine ⟨fun _ => 0, fun _ => 0, ?_⟩
  refine ⟨memLp_const 0, memLp_const 0, ?_, ?_, ?_⟩
  · filter_upwards [] with t
    simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
  · intro v φ hφ hcompact hsupp
    simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
  · filter_upwards [] with t
    intro v
    have hψt (x : PParabolic.Space n) : ψ (x, (t : ℝ)) = 0 :=
      hψzero x t.val t.property
    simp only [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_zero]
    have hflux :
        (∫ x, inner ℝ
          (PParabolic.Equation.pFlux p
            ((0 : PParabolic.FunctionSpaces.GradientLp p D) x))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
      have hz := Lp.coeFn_zero (PParabolic.HilbertVec n) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D)
      calc
        _ = ∫ x, (0 : ℝ) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
          integral_congr_ae (hz.mono fun x hx => by
            rw [hx]
            simp [PParabolic.Equation.pFlux])
        _ = 0 := integral_zero _ _
    have hsource : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        ((N : ℝ) * max (ψ (x, (t : ℝ)) -
          (PParabolic.FunctionSpaces.Evolution.HPath.interior
            (0 : PParabolic.FunctionSpaces.Evolution.HPath D b T) t) x) 0) = 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2
        (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      have hxPath :
          (PParabolic.FunctionSpaces.Evolution.HPath.interior
            (0 : PParabolic.FunctionSpaces.Evolution.HPath D b T) t) x = 0 := by
        change (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0
        exact hx
      rw [hψt x, hxPath]
      simp
    have hright :
        (∫ x, ((N : ℝ) * max (ψ (x, (t : ℝ)) -
          (PParabolic.FunctionSpaces.Evolution.HPath.interior
            (0 : PParabolic.FunctionSpaces.Evolution.HPath D b T) t) x) 0) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hsource] with x hx
      rw [hx]
      simp
    rw [hflux, hright]
    simp

/-- For the fixed global representatives, compact support gives a common initial time interval on which every penalty profile vanishes almost everywhere. (manuscript, `lem:penalty`) -/
theorem initial_strip {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpW : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ)
    (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψm : Measurable ψ) (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ D.carrier ×ˢ Ioi b)
    (hp : PParabolic.IsEnergyExponent n p)
    (paths : ∀ _j T, b < T →
      PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hpath : ∀ j T (hT : b < T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hp hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0)
        (paths j T hT))
    (hsections : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (paths j T hT).interior t)
    (humeas : ∀ j, AEStronglyMeasurable (u j)
      (volume.restrict (D.carrier ×ˢ Ioi b))) :
    ∃ b₀ : ℝ, b < b₀ ∧ ∀ j,
      ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b b₀), u j y = 0 := by
  classical
  have htop : ∃ T : ℝ, b < T ∧ tsupport ψ ⊆ D.carrier ×ˢ Ioo b T := by
    by_cases hne : (tsupport ψ).Nonempty
    · obtain ⟨z, hz, hmax⟩ := hψcompact.exists_isMaxOn hne continuous_snd.continuousOn
      have hbz : b < z.2 := (hψsupport hz).2
      refine ⟨z.2 + 1, by linarith, ?_⟩
      intro y hy
      have hys := hψsupport hy
      refine ⟨hys.1, hys.2, ?_⟩
      have hymax : y.2 ≤ z.2 := hmax hy
      linarith
    · refine ⟨b + 1, by linarith, ?_⟩
      intro y hy
      exact (hne ⟨y, hy⟩).elim
  obtain ⟨T, hbT, hsψT⟩ := htop
  obtain ⟨δ, hδ, hδT, hψzero⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.compact_obstacle_initial_zero_strip
      D.carrier b T hbT ψ hψcompact hsψT
  let b₀ : ℝ := b + 2 * δ
  have hb₀ : b < b₀ := by dsimp [b₀]; linarith
  have hb₀T : b₀ < T := by dsimp [b₀]; exact hδT
  obtain ⟨hpActual, hactual⟩ :=
    PParabolic.Obstacle.Penalty.existsUnique_penalty_solution_on_finite_horizon
      hn p hpW D b a ha ψ hψm hψbounds hψcompact hψsupport
  have hstrip (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b b₀) :
      ψ (x, t.val) = 0 := by
    apply hψzero x t.val
    exact ⟨t.property.1.le, t.property.2.le⟩
  have hprofileMeas (j : ℕ) :
      AEStronglyMeasurable
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b b₀ =>
          u j (y.1, y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b b₀) := by
    have hraw : AEStronglyMeasurable (u j)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b b₀) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      apply (humeas j).mono_measure
      apply Measure.restrict_mono
      · intro y hy
        exact ⟨hy.1, hy.2.1⟩
      · exact le_rfl
    have hmap : AEStronglyMeasurable (u j)
        (Measure.map
          (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime
            (b := b) (T := b₀))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b b₀)) := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
      exact hraw
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b b₀).aestronglyMeasurable_map_iff.mp hmap
  refine ⟨b₀, hb₀, ?_⟩
  intro j
  obtain ⟨v, hv, hvuniq⟩ := hactual j b₀ hb₀
  have hzeroSolution := zero_penalty_solution hn p D.geometry.1
    D.geometry.2.2.1 hb₀ (PParabolic.isEnergyExponent_iff n p |>.mp hpActual)
    (j + 1) ψ (fun x t ht => by
      apply hψzero x t
      exact ⟨ht.1.le, ht.2.le⟩)
  have hpathActual :
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hpActual hb₀ 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ (x, (t : ℝ)) - s) 0)
        (paths j b₀ hb₀) := hpath j b₀ hb₀
  have hpathEq := hvuniq (paths j b₀ hb₀) hpathActual
  have hzeroEq := hvuniq 0 hzeroSolution
  have hpathZero : paths j b₀ hb₀ = 0 := hpathEq.trans hzeroEq.symm
  have hsectionZero :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b b₀,
        (fun x => u j (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (fun _ => (0 : ℝ)) := by
    filter_upwards [hsections j b₀ hb₀] with t ht
    have hpathSectionZero :
        (fun x => (paths j b₀ hb₀).interior t x) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] (fun _ => (0 : ℝ)) := by
      rw [hpathZero]
      filter_upwards [Lp.coeFn_zero ℝ 2
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier)] with x hx
      change ((0 : PParabolic.FunctionSpaces.ValueLp D.carrier) x) = 0 at hx
      exact hx
    exact ht.trans hpathSectionZero
  have hzeroMeas :
      AEStronglyMeasurable
        (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b b₀ =>
          (0 : ℝ))
        ((PParabolic.FunctionSpaces.spatialMeasure D.carrier).prod
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b b₀)) :=
    aestronglyMeasurable_const
  have hae :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      (hprofileMeas j) hzeroMeas hsectionZero
  have haeRaw :
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b b₀,
        u j y = 0 := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D.carrier) (b := b) (T := b₀) (P := fun y => u j y = 0)).mp (by
        filter_upwards [hae] with y hy
        simpa using hy)
  change ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b b₀), u j y = 0
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict] at haeRaw
  exact haeRaw

end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

end
