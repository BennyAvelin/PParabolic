/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Extinction.BarrierEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Actual full-energy supersolution from the source torsion profile and singular ODE. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.singular_barrier_energy :
  ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
  (R a c T : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hcT : c < T),
  let D := PParabolic.euclideanBall (n := n) (6 * R)
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (6 * R)
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (6 * R)
  let M := (7 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m := M - (6 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let B := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m)
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) hR) _) (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p)
    (div_nonneg ha (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGap_pos p hR).le) c
  ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D c T,
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      v t x = B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p (7 * R) x) ∧
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time c T → PParabolic.Sobolev p ho,
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time c T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp
        (fun y => PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B y.2.val ^ (p.val - 1) *
          (1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p (7 * R) y.1 / M)) z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B t.val ^ (p.val - 1) *
          (1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p (7 * R) x / M)) := by
  intro n hn p hp2 hp R a c T hR ha hcT
  have _horizon := hcT
  dsimp only
  let M := (7 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m := M - (6 * R) ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  have hM : 0 < M := Real.rpow_pos_of_pos (mul_pos (by norm_num) hR) _
  have hk : 0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p
  have hm : 0 < m := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGap_pos p hR
  have hA : 0 ≤ a / m := div_nonneg ha hm.le
  let B := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m) hM hk hA c
  have hB : Continuous B := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_continuous p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p)
    (a / m) hM hk hA c
  let G : ℝ → ℝ := fun t => -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p / M) * B t ^ (p.val - 1)
  have hG : Continuous G := continuous_const.mul (hB.rpow_const
    (fun _ => Or.inr (sub_pos.mpr p.one_lt).le))
  have hderiv (t : ℝ) : HasDerivAt B (G t) t :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_ode p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m) c t hM hk hA
  have h6 : 0 < 6 * R := mul_pos (by norm_num) hR
  have h67 : 6 * R < 7 * R := by linarith only [hR]
  let F := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue (n := n) p (6 * R) (7 * R)
  let Z := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass (n := n) p hp2 (6 * R) (7 * R) h6 h67
  have hZ : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6 * R))] F :=
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass_value_ae p hp2 (6 * R) (7 * R) h6 h67).trans
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue_ae p (6 * R) (7 * R)).symm
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath B hB F, ?_,
    (fun t => B t.val • Z), (fun t => G t.val • PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hp F),
    PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath_fullEnergyWitness hp F Z hZ hB hderiv hG, ?_, ?_⟩
  · intro t
    filter_upwards [Lp.coeFn_smul (B t.val) F,
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue_ae (n := n) p (6 * R) (7 * R)] with x hx hy
    change (B t.val • F : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6 * R))) x = _
    rw [hx, Pi.smul_apply, hy, smul_eq_mul]
  · exact Eventually.of_forall fun t w =>
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_tensor_equation hn p hp2 hp (6 * R) (7 * R) h6 h67 M (B t.val)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_nonneg p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m) hM hk hA c t.val) w
  · filter_upwards with t
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) (6 * R)).measurableSet]
      with x hx
    have hF := (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p h6 h67 hx).2
    have hfac : 0 ≤ 1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p (7 * R) x / M :=
      sub_nonneg.mpr ((div_le_one hM).mpr hF)
    exact mul_nonneg (mul_nonneg hk.le (Real.rpow_nonneg
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_nonneg p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m) hM hk hA c t.val) _)) hfac

end Wiener.LocalEnergy.Singular
