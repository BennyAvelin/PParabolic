/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.GelfandEnergyPath
public import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
public import PParabolic.Equation.Evolution.ReactionSuperposition
public import PParabolic.Existence.Rothe.Variational.EulerEnergy
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsEvolutionWitness
end Wiener.Evolution.IsEvolutionWitness


/-! Original weak solutions have the full joint physical energy identity.
The raw dual-pairing energy is produced internally, without strengthening
`IsEvolutionSolution` or assuming any energy identity as an input. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
  {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}

/-- The exact raw energy formula for an already given original continuous H
witness follows from its original weak derivative and Bochner memberships. -/
private theorem IsEvolutionWitness.raw_energy_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d) :
    Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      (1/2 : ℝ) * ‖u t‖^2 - (1/2 : ℝ) * ‖u s‖^2 =
        ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hH : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) ∞
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hshared : (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        u.interior := hw.2.2.1
    exact (memLp_congr_ae hshared).mpr (u.memLp_interior ∞)
  have hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro v φ hφ hc hs
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (u.interior t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [hw.2.2.1] with t ht
        rw [ht]
      _ = _ := hw.2.2.2.1 v φ hφ hc hs
  obtain ⟨v, ⟨hAE, hpair, _, henergy⟩, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp hbt hw.1 hw.2.1 hH hweak
  have hv : v = u := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt v u (hAE.symm.trans hw.2.2.1)
  subst v
  exact ⟨hpair, henergy⟩

/-- The original PDE, joint AE sections and their actual Lp memberships turn
the derived raw energy into exactly the manuscript's physical joint formula. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.has_energy_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d)
    {U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G)
    (hU : MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p g u U G := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hgrad : Integrable (fun y => ‖G y‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    simpa only [PParabolic.Exponent.q_toReal] using
      hG.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hreact : Integrable (fun y => g y.1 y.2 (U y) * U y)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    ((PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.comp_memLp (hg := hg) hb hrep.1 2)).integrable_mul hU
  have hgtime : Integrable (fun t => ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hgrad.integral_prod_right
  have hrtime : Integrable (fun t => ∫ x, g x t (U (x,t)) * U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hreact.integral_prod_right
  have hsp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      d t (z t) + (∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, g x t (U (x,t)) * U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hw.2.2.1, hw.2.2.2.2, hrep.2.2] with t hJ he hs
    have hgradEq :
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) ((z t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hs.2] with x hx
      rw [hx, PParabolic.Existence.Internal.inner_pFlux_self]
    have hreactEq :
        (∫ x, g x t (u.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, g x t (U (x,t)) * U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [hJ]
      apply integral_congr_ae
      filter_upwards [hs.1] with x hx
      rw [hx]
    rw [← hgradEq, ← hreactEq]
    exact he (z t)
  obtain ⟨_, henergy⟩ := (Wiener.Evolution.IsEvolutionWitness.raw_energy_identity (hw := hw) hp hbt)
  intro s t hst
  have hdensity : (fun τ => d τ (z τ)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun τ => (∫ x, g x τ (U (x,τ)) * U (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, ‖G (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hsp] with τ hτ
    linarith only [hτ]
  have hi := integral_congr_ae (μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hdensity.filter_mono (ae_mono (Measure.restrict_le_self)))
  have hrSlice : Integrable (fun τ => ∫ x, g x τ (U (x,τ)) * U (x,τ)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := hrtime.mono_measure Measure.restrict_le_self
  have hgSlice : Integrable (fun τ => ∫ x, ‖G (x,τ)‖ ^ p.val
      ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := hgtime.mono_measure Measure.restrict_le_self
  rw [integral_sub hrSlice hgSlice] at hi
  have he := henergy s t hst
  change ‖u t‖^2 / 2 + _ = ‖u s‖^2 / 2 + _
  linarith only [hi, he]

/-- Joint representatives and the exact full physical energy are output data
of every original weak witness; no energy or representative input narrows it. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.exists_joint_energy_representatives
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d) :
    ∃ (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n),
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G ∧
      MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p g u U G := by
  obtain ⟨U, G, hrep, hU, hG⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives u z hw.1
  exact ⟨U, G, hrep, hU, hG, hw.has_energy_identity hp hbt hg hrep hU hG⟩

end Wiener.Evolution
end
