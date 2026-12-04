/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.Equation
import PParabolic.FunctionSpaces.TimeDependent.GelfandEnergyPath
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import PParabolic.Equation.Evolution.MonotonicityPairings
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.IsEvolutionSolution
end Wiener.Evolution.IsEvolutionSolution
namespace Wiener.Evolution.IsEvolutionWitness
end Wiener.Evolution.IsEvolutionWitness


/-! Energy and uniqueness in the original weak evolution solution class.
The raw energy theorem is applied to the original Bochner profiles; continuous
representative uniqueness transfers its conclusions to the supplied H path.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
  {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}

private theorem integrable_time_mul_continuous {f : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun t => f t * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact hf.mul_bdd (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

private theorem integrable_inner_path (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (v : PParabolic.FunctionSpaces.ValueLp D) :
    Integrable (fun t => inner ℝ (u.interior t) v) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hi := (innerSL ℝ v).integrable_comp ((u.memLp_interior 1).integrable le_rfl)
  simpa only [innerSL_apply_apply, real_inner_comm] using hi

/-- Subtract the original raw compact-test identities with all four time
integrals finite. This step does not use the PDE or monotonicity pairings.
-/
private theorem difference_weak_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₁ z₁ d₁)
    (h₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₂ z₂ d₂) :
    ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z₁ t - z₂ t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t, (d₁ t - d₂ t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro v φ hφ hc hs
  have hi₁ := integrable_time_mul_continuous
    (integrable_inner_path u₁ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v))
    (hφ.continuous_deriv (by norm_num))
  have hi₂ := integrable_time_mul_continuous
    (integrable_inner_path u₂ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v))
    (hφ.continuous_deriv (by norm_num))
  have hj₁ := integrable_time_mul_continuous
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p h₁.2.1 (memLp_const v)) hφ.continuous
  have hj₂ := integrable_time_mul_continuous
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p h₂.2.1 (memLp_const v)) hφ.continuous
  have hleft : (∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z₁ t - z₂ t))
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (∫ t, inner ℝ (u₁.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      (∫ t, inner ℝ (u₂.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    rw [← integral_sub hi₁ hi₂]
    apply integral_congr_ae
    filter_upwards [h₁.2.2.1, h₂.2.2.1] with t ht₁ ht₂
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, ht₁, ht₂, inner_sub_left, sub_mul]
  have hright : (∫ t, (d₁ t - d₂ t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (∫ t, d₁ t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      (∫ t, d₂ t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change (∫ t, (d₁ t v - d₂ t v) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
    simp_rw [sub_mul]
    exact integral_sub hj₁ hj₂
  rw [hleft, hright, h₁.2.2.2.1 v φ hφ hc hs, h₂.2.2.2.1 v φ hφ hc hs]
  ring

/-- An original weak witness already has the raw dual-pairing energy identity
at every ordered pair of closed times, including both endpoints.
-/
private theorem IsEvolutionWitness.energy_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d) :
    Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖u t‖^2 - (1/2 : ℝ) * ‖u s‖^2 =
          ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hH : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (memLp_congr_ae h.2.2.1).2 (u.memLp_interior ∞)
  have hw : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro v φ hφ hc hs
    calc
      _ = ∫ t, inner ℝ (u.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [h.2.2.1] with t ht
        rw [ht]
      _ = _ := h.2.2.2.1 v φ hφ hc hs
  obtain ⟨U, ⟨hAE, hpair, _, henergy⟩, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp hbt h.1 h.2.1 hH hw
  have hU : U = u := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt U u (hAE.symm.trans h.2.2.1)
  subst U
  exact ⟨hpair, henergy⟩

/-- The raw energy theorem applies to the difference of two original witnesses.
The H bound and weak identity come from those witnesses themselves.
-/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.difference_energy_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₁ z₁ d₁)
    (hw₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u₂ z₂ d₂) :
    Integrable (fun t => (d₁ t - d₂ t) (z₁ t - z₂ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖(u₁ - u₂) t‖^2 - (1/2 : ℝ) * ‖(u₁ - u₂) s‖^2 =
          ∫ τ, (d₁ τ - d₂ τ) (z₁ τ - z₂ τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hJ : (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z₁ t - z₂ t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (u₁ - u₂).interior := by
    filter_upwards [hw₁.2.2.1, hw₂.2.2.1] with t ht₁ ht₂
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, ht₁, ht₂]
    rfl
  have hH : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z₁ t - z₂ t)) ∞
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (memLp_congr_ae hJ).2 ((u₁ - u₂).memLp_interior ∞)
  obtain ⟨U, ⟨hAE, hpair, _, henergy⟩, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp hbt (hw₁.1.sub hw₂.1)
      (hw₁.2.1.sub hw₂.2.1) hH (PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.difference_weak_identity hp hw₁ hw₂)
  have hU : U = u₁ - u₂ :=
    PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt U (u₁ - u₂)
      (hAE.symm.trans hJ)
  subst U
  exact ⟨hpair, henergy⟩

/-- Two solutions in the original source class with the same arbitrary H initial
value agree as closed continuous H paths. Energy and representatives are derived
inside the proof, without narrowing the original solution class.
-/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {q₀ : PParabolic.FunctionSpaces.ValueLp D} {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt q₀ g u₁)
    (h₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt q₀ g u₂) : u₁ = u₂ := by
  obtain ⟨hi₁, z₁, d₁, hw₁⟩ := h₁
  obtain ⟨hi₂, z₂, d₂, hw₂⟩ := h₂
  obtain ⟨hpair, henergy⟩ := hw₁.difference_energy_identity hp hbt hw₂
  have hi : (u₁ - u₂) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    change u₁ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) - u₂ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0
    rw [hi₁, hi₂, sub_self]
  have hnonpos := hw₁.ae_difference_pairing_nonpos hp hg hw₂
  apply sub_eq_zero.mp
  apply ContinuousMap.ext
  intro t
  have he := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hi, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at he
  have hI : (∫ τ, (d₁ τ - d₂ τ) (z₁ τ - z₂ τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 := by
    change (∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t,
      (d₁ τ - d₂ τ) (z₁ τ - z₂ τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ 0
    simpa only [Pi.zero_apply, integral_zero] using
      integral_mono_ae (hpair.restrict (s := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t))
        (integrable_zero _ _ _) (ae_restrict_of_ae hnonpos)
  have hs : ‖(u₁ - u₂) t‖^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (he.le.trans hI) (by norm_num : (0 : ℝ) < 1/2)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))

end Wiener.Evolution
