/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.Regularity.Singular.Extinction.Barrier
public import PParabolic.Regularity.Singular.Extinction.Scale
public import PParabolic.Regularity.Singular.Extinction.Comparison
import PParabolic.Existence.Reaction.IntervalPreservation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Quantitative singular extinction of the original homogeneous zero-Dirichlet
energy solution, at every actual closed-time L2 slice. 
The existing carrier requires its explicit embedding threshold; this is not
closure of the wider source range outside that carrier. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement

/-- A singular zero-Dirichlet solution vanishes after the quantitative extinction time. -/
theorem _root_.PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.quantitative_singular_extinction :
  ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
  (hp : PParabolic.IsEnergyExponent n p),
  0 < PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp2 ∧
  ∀ (R a c T : ℝ) (_hR : 0 < R) (_ha : 0 ≤ a) (hcT : c < T),
    let D := PParabolic.euclideanBall (n := n) (6 * R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (6 * R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (6 * R)
    ∀ u0 : PParabolic.FunctionSpaces.ValueLp D, ∀ u : PParabolic.FunctionSpaces.Evolution.HPath D c T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hcT u0 (fun _ _ _ => 0) u →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T,
        c + PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp2 * R ^ p.val * a ^ (2 - p.val) ≤ t.val →
        u t = 0 := by
  intro n hn p hp2 hp
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.singularExtinctionConstant_pos hn p hp2, ?_⟩
  intro R a c T hR ha hcT
  dsimp only
  intro u0 u hu hu0
  let M := (7 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m := M - (6 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  have hM : 0 < M := Real.rpow_pos_of_pos (mul_pos (by norm_num) hR) _
  have hk : 0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p
  have hm : 0 < m := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGap_pos p hR
  have hA : 0 ≤ a / m := div_nonneg ha hm.le
  let B := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m) hM hk hA c
  have hBc : Continuous B := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_continuous p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p)
    (a / m) hM hk hA c
  let D := PParabolic.euclideanBall (n := n) (6 * R)
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T → ℝ := fun y => PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B y.2.val ^ (p.val - 1) *
    (1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p (7 * R) y.1 / M)
  obtain ⟨v, hrep, z, d, hv, he, hsign⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.singular_barrier_energy hn p hp2 hp R a c T hR ha hcT
  have h6 : 0 < 6 * R := mul_pos (by norm_num) hR
  have h67 : 6 * R < 7 * R := by linarith only [hR]
  have hvn : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v.interior t x := by
    filter_upwards with t
    filter_upwards [hrep (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) (6 * R)).measurableSet] with x hx hxD
    change 0 ≤ v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x
    rw [hx]
    have hF : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p (7 * R) x :=
      hm.le.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p h6 h67 hxD).1
    exact mul_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_nonneg p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p)
      (a / m) hM hk hA c t.val) hF
  have hfcont : Continuous f := by
    exact (continuous_const.mul
      ((hBc.comp (continuous_subtype_val.comp continuous_snd)).rpow_const
        (fun _ => Or.inr (sub_pos.mpr p.one_lt).le))).mul
      (continuous_const.sub (((PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one p (7 * R)).continuous.comp
        continuous_fst).div_const M))
  have hmeas : MeasurableSet {y | 0 ≤ f y} := measurableSet_le measurable_const hfcont.measurable
  have hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D c T, 0 ≤ f y :=
    (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr hsign)
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u (PParabolic.FunctionSpaces.Evolution.initialTime hcT) x ≤ v (PParabolic.FunctionSpaces.Evolution.initialTime hcT) x := by
    filter_upwards [hu0, hrep (PParabolic.FunctionSpaces.Evolution.initialTime hcT),
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) (6 * R)).measurableSet] with x hx hvx hxD
    rw [hu.1, hvx]
    change u0 x ≤ B c * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p (7 * R) x
    have hBi : B c = a / m := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_initial p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p)
      (a / m) hM hk hA c
    rw [hBi]
    apply hx.2.trans
    calc
      a = (a / m) * m := (div_mul_cancel₀ a hm.ne').symm
      _ ≤ (a / m) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p (7 * R) x :=
        mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p h6 h67 hxD).1 hA
  obtain ⟨zu, du, huW⟩ := hu.2
  have horder := PParabolic.Regularity.Internal.LocalEnergy.Singular.zeroDirichlet_le_full_forced_of_initial_le hp hcT huW hv he hf hvn hi
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D c T 0 (fun _ _ _ => 0) :=
    ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero, le_refl], antitone_const⟩⟩
  have hbounds := hu.interval_invariant hp hcT hg hu0
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  intro t ht
  have hBt : B t.val = 0 := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_zero_after p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m) hM hk hA c t.val
    rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.physical_extinction_delay hn p hp2 R a hR ha]
    exact ht
  have hvzero : v t = 0 := by
    apply Lp.ext
    filter_upwards [hrep t, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    change v t x = (0 : PParabolic.FunctionSpaces.ValueLp D) x
    change v t x = B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p (7 * R) x at hx
    rw [hx, hBt, zero_mul, hz]
    rfl
  apply Lp.ext
  filter_upwards [horder t, hbounds t, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hn hz
  change u t x = (0 : PParabolic.FunctionSpaces.ValueLp D) x
  rw [hvzero, hz] at hx
  exact (le_antisymm hx hn.1).trans hz.symm

private theorem e15_quantitative_singular_extinction :
  ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
  (_hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2),
  ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    0 < PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp2 ∧
    ∀ (R a c T : ℝ) (_hR : 0 < R) (_ha : 0 ≤ a) (hcT : c < T),
      let D := PParabolic.euclideanBall (n := n) (6 * R)
      let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (6 * R)
      let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (6 * R)
      ∀ u0 : PParabolic.FunctionSpaces.ValueLp D, ∀ u : PParabolic.FunctionSpaces.Evolution.HPath D c T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hcT u0 (fun _ _ _ => 0) u →
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x ∧ u0 x ≤ a) →
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T,
          c + PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hp2 * R ^ p.val * a ^ (2 - p.val) ≤ t.val →
          u t = 0 := by
  intro n hn p hpc hp2
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hthreshold : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 * (n : ℝ) / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  exact ⟨hthreshold.trans hpc, PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.quantitative_singular_extinction hn p hp2 (hthreshold.trans hpc)⟩

end Wiener.LocalEnergy.Singular
