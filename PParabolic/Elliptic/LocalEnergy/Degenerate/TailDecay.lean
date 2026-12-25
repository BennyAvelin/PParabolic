/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
public import PParabolic.Regularity.Singular.Extinction.Comparison
public import PParabolic.Regularity.Singular.Extinction.Barrier
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Existence.Reaction.IntervalPreservation
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.EvolutionRepresentative
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.Existence.CauchyDirichlet.Uniqueness
public import PParabolic.Existence.Reaction.JointEnergyIdentity
public import PParabolic.FunctionSpaces.TimeDependent.GelfandEnergyPath
public import PParabolic.Equation.Weak.Trace.Coherence
public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.Equation.Weak.Trace.WeakIdentity
public import PParabolic.Existence.LocalEnergy.Weak.Trace.Range
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.Regularity.Moser.Cutoff.Measures
import Mathlib.Tactic
public import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate
namespace Wiener.LocalEnergy.Degenerate.OriginalTailEvolutionHorizonData
end Wiener.LocalEnergy.Degenerate.OriginalTailEvolutionHorizonData
namespace Wiener.LocalEnergy.Degenerate.OriginalTailZeroLateralData
end Wiener.LocalEnergy.Degenerate.OriginalTailZeroLateralData
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement

def _root_.PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp2 : p.val < 2) (R R₁ a c : ℝ) (hR : 0 < R) (hR₁ : R < R₁)
    (ha : 0 ≤ a) : ℝ → ℝ :=
  let M := R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m := M - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m)
    (Real.rpow_pos_of_pos (lt_trans hR hR₁) _) (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p)
    (div_nonneg ha (by
      dsimp only [M, m]
      exact (sub_pos.mpr (Real.rpow_lt_rpow hR.le hR₁
        (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))).le)) c

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Singular.singular_barrier_energy_arbitrary_radius :
  ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
  (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
  (R R₁ a c T : ℝ) (hR : 0 < R) (hR₁ : R < R₁)
  (ha : 0 ≤ a) (hcT : c < T),
  let M := R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m := M - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let B := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m)
    (Real.rpow_pos_of_pos (lt_trans hR hR₁) _) (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p)
    (div_nonneg ha (by
      dsimp only [M, m]
      exact (sub_pos.mpr (Real.rpow_lt_rpow hR.le hR₁
        (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))).le)) c
  ∃ v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) c T,
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      v t x = B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x) ∧
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time c T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R),
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time c T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hp v z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hp (fun y => PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B y.2.val ^ (p.val - 1) *
          (1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y.1 / M)) z d ∧
      ∀ᵐ (t : PParabolic.FunctionSpaces.Evolution.Time c T) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c T,
        ∀ᵐ (x : PParabolic.Space n) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B t.val ^ (p.val - 1) *
          (1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x / M) := by
  intro n hn p hp2 hp R R₁ a c T hR hR₁ ha hcT
  dsimp only
  let M := R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m := M - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  have hM : 0 < M := Real.rpow_pos_of_pos (lt_trans hR hR₁) _
  have hk : 0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p
  have hm : 0 < m := by
    dsimp only [m, M]
    exact sub_pos.mpr (Real.rpow_lt_rpow hR.le hR₁
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))
  have hA : 0 ≤ a / m := div_nonneg ha hm.le
  let B := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m) hM hk hA c
  have hB : Continuous B := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_continuous p hp2 M
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m) hM hk hA c
  let G : ℝ → ℝ := fun t => -(PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p / M) * B t ^ (p.val - 1)
  have hG : Continuous G := continuous_const.mul
    (hB.rpow_const (fun _ => Or.inr (sub_pos.mpr p.one_lt).le))
  have hderiv (t : ℝ) : HasDerivAt B (G t) t :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_ode p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m) c t hM hk hA
  let F := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue (n := n) p R R₁
  let Z := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass (n := n) p hp2 R R₁ hR hR₁
  have hZ : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] F :=
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionClass_value_ae p hp2 R R₁ hR hR₁).trans
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue_ae p R R₁).symm
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath B hB F, ?_, (fun t => B t.val • Z),
    (fun t => G t.val • PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hp F),
    PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath_fullEnergyWitness hp F Z hZ hB hderiv hG, ?_, ?_⟩
  · intro t
    filter_upwards [Lp.coeFn_smul (B t.val) F, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionValue_ae (n := n) p R R₁]
      with x hx hy
    change (B t.val • F : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) x = _
    rw [hx, Pi.smul_apply, hy, smul_eq_mul]
  · exact Eventually.of_forall fun t w =>
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_tensor_equation hn p hp2 hp R R₁ hR hR₁ M (B t.val)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_nonneg p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m) hM hk hA c t.val) w
  · filter_upwards with t
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet]
      with x hx
    have hF := (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hR₁ hx).2
    have hfac : 0 ≤ 1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x / M :=
      sub_nonneg.mpr ((div_le_one hM).mpr hF)
    exact mul_nonneg (mul_nonneg hk.le
      (Real.rpow_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_nonneg p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p)
        (a / m) hM hk hA c t.val) _)) hfac

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Singular.original_singular_torsion_comparison_arbitrary_radius
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R R₁ a c T : ℝ) (hR : 0 < R) (hR₁ : R < R₁)
    (ha : 0 ≤ a) (hcT : c < T)
    (u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) c T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hcT u₀ (fun _ _ _ => 0) u)
    (hu₀ : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ u₀ x ∧ u₀ x ≤ a) :
    let B := PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude hn p hp2 R R₁ a c hR hR₁ ha
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T, ∀ᵐ (x : PParabolic.Space n) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u t x ≤ B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by
  let M := R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m := M - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  have hM : 0 < M := Real.rpow_pos_of_pos (lt_trans hR hR₁) _
  have hk : 0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p
  have hm : 0 < m := by
    dsimp only [m, M]
    exact sub_pos.mpr (Real.rpow_lt_rpow hR.le hR₁
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))
  have hA : 0 ≤ a / m := div_nonneg ha hm.le
  let B := PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude hn p hp2 R R₁ a c hR hR₁ ha
  obtain ⟨barrier, hbarrier, zv, dv, hfull, hequation, hforcing⟩ :=
    PParabolic.Elliptic.Internal.LocalEnergy.Singular.singular_barrier_energy_arbitrary_radius hn p hp2 hp R R₁ a c T
      hR hR₁ ha hcT
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      (PParabolic.euclideanBall (n := n) R) c T 0 (fun _ _ _ => (0 : ℝ)) := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ => ⟨fun _ => by simp,
        antitone_const⟩⟩
  have hbound := hu.interval_invariant hp hcT hreaction hu₀
    (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨huinit, zu, du, hw⟩ := hu
  have hinitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u (PParabolic.FunctionSpaces.Evolution.initialTime hcT) x ≤ barrier (PParabolic.FunctionSpaces.Evolution.initialTime hcT) x := by
    have hBc : B c = a / m := by
      dsimp only [B, PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude]
      exact PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_initial p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m)
        hM hk hA c
    have hBcval : B (PParabolic.FunctionSpaces.Evolution.initialTime hcT).val = a / m := by
      simpa only [show (PParabolic.FunctionSpaces.Evolution.initialTime hcT).val = c from rfl] using hBc
    filter_upwards [hu₀, hbarrier (PParabolic.FunctionSpaces.Evolution.initialTime hcT),
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet]
      with x hx hb hxD
    rw [huinit, hb]
    change u₀ x ≤ B (PParabolic.FunctionSpaces.Evolution.initialTime hcT).val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x
    have hprofile := (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hR₁ hxD).1
    calc
      u₀ x ≤ a := hx.2
      _ = (a / m) * m := by field_simp [hm.ne']
      _ ≤ (a / m) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x :=
        mul_le_mul_of_nonneg_left hprofile (div_nonneg ha hm.le)
      _ = B (PParabolic.FunctionSpaces.Evolution.initialTime hcT).val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by rw [hBcval]
  let force : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T → ℝ := fun y =>
    PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B y.2.val ^ (p.val - 1) *
      (1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y.1 / M)
  have hforceContinuous : Continuous force := by
    have htimeB : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T => B y.2.val) :=
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_continuous p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m) hM hk hA c).comp
        (continuous_subtype_val.comp continuous_snd)
    have hspaceF : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T => PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y.1) :=
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one p R₁).continuous.comp continuous_fst
    dsimp only [force]
    exact (continuous_const.mul
      (htimeB.rpow_const (fun _ => Or.inr (sub_pos.mpr p.one_lt).le))).mul
      (continuous_const.sub (hspaceF.div_const M))
  have hforceMeas : MeasurableSet {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T | 0 ≤ force y} :=
    measurableSet_le measurable_const hforceContinuous.measurable
  have hforcingProduct : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) c T, 0 ≤ force y := by
    change ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure c T),
      0 ≤ force y
    simpa only [force, Set.mem_ofPred_eq] using
      (Measure.ae_prod_iff_ae_ae hforceMeas).mpr
        ((Measure.ae_ae_comm hforceMeas).mpr hforcing)
  have hbarrierNonneg : ∀ᵐ (t : PParabolic.FunctionSpaces.Evolution.Time c T) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c T,
      ∀ᵐ (x : PParabolic.Space n) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ barrier.interior t x := by
    filter_upwards with t
    have hBt := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_nonneg p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) (a / m)
      hM hk hA c t.val
    filter_upwards [hbarrier (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet] with x hbx hxD
    change 0 ≤ barrier (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x
    rw [hbx]
    exact mul_nonneg hBt (hm.le.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hR₁ hxD).1)
  have hcomp := PParabolic.Regularity.Internal.LocalEnergy.Singular.zeroDirichlet_le_full_forced_of_initial_le
    (n := n) (hn := hn) (p := p) (D := PParabolic.euclideanBall R)
    (ho := PParabolic.Analysis.isOpen_euclideanBall R) (hb := PParabolic.Analysis.isBounded_euclideanBall R)
    (hp := hp) (hbt := hcT) (hv := hw) (hu := hfull)
    (heU := hequation) (hf := hforcingProduct)
    (hun := hbarrierNonneg) (hi := hinitial)
  change ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T,
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u t x ≤ B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x
  intro t
  filter_upwards [hcomp t, hbarrier t] with x hx hb
  rw [hb] at hx
  exact hx

end Wiener.LocalEnergy.Singular


open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Degenerate
open Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Singular

def _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock (t c : ℝ) : ℝ := Real.log (1 + (t-c)^2)

def _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude (p : PParabolic.Exponent) (M k A c t : ℝ) : ℝ :=
  (A ^ (-(p.val-2)) + ((p.val-2)*k/M) * PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock t c) ^ (-1/(p.val-2))

private theorem tailDecayClock_hasDerivAt (c t : ℝ) :
    HasDerivAt (fun s : ℝ => PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock s c) (2*(t-c)/(1+(t-c)^2)) t := by
  have hpoly : HasDerivAt (fun s : ℝ => 1+(s-c)^2) (2*(t-c)) t := by
    have h := ((hasDerivAt_id t).sub_const c).pow 2
    convert (hasDerivAt_const t (1:ℝ)).add h using 1
    all_goals first | rfl | (dsimp; ring)
  have hpos : 0 < 1+(t-c)^2 := by positivity
  have hlog := (Real.hasDerivAt_log hpos.ne').comp t hpoly
  convert hlog using 1
  all_goals first | rfl | field_simp

private theorem tailDecayClock_nonneg {c t : ℝ} : 0 ≤ PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock t c := by
  apply Real.log_nonneg
  nlinarith [sq_nonneg (t-c)]

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock_slope_bounds {c t : ℝ} (hct : c ≤ t) :
    0 ≤ 2*(t-c)/(1+(t-c)^2) ∧ 2*(t-c)/(1+(t-c)^2) ≤ 1 := by
  have hs : 0 ≤ t-c := sub_nonneg.mpr hct
  have hd : 0 < 1+(t-c)^2 := by positivity
  constructor
  · exact div_nonneg (by positivity) hd.le
  · apply (div_le_one hd).2
    nlinarith [sq_nonneg ((t-c)-1)]

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_pos (p : PParabolic.Exponent) (M k A c t : ℝ)
    (hp : 2 < p.val) (hM : 0 < M) (hk : 0 < k) (hA : 0 < A) :
    0 < PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M k A c t := by
  unfold PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude
  have hq : 0 < p.val - 2 := sub_pos.mpr hp
  have hclock : 0 ≤ PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock t c := Wiener.LocalEnergy.Degenerate.tailDecayClock_nonneg
  have hbase : 0 < A ^ (-(p.val-2)) + ((p.val-2)*k/M) * PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock t c := by
    apply add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hA _)
    exact mul_nonneg (div_nonneg (mul_nonneg hq.le hk.le) hM.le) hclock
  exact Real.rpow_pos_of_pos hbase _

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_initial (p : PParabolic.Exponent) (M k A c : ℝ)
    (hp : 2 < p.val) (_hM : 0 < M) (_hk : 0 < k) (hA : 0 < A) :
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M k A c c = A := by
  have hq : p.val - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  unfold PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock
  simp only [sub_self, zero_pow (by norm_num : (2:ℕ) ≠ 0), add_zero,
    Real.log_one, mul_zero, add_zero]
  rw [← Real.rpow_mul hA.le]
  have he : (-(p.val-2)) * (-1/(p.val-2)) = 1 := by
    field_simp
  rw [he, Real.rpow_one]

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_hasDerivAt (p : PParabolic.Exponent) (M k A c t : ℝ)
    (hp : 2 < p.val) (hM : 0 < M) (hk : 0 < k) (hA : 0 < A) :
    HasDerivAt (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M k A c)
      (-(k/M) * (2*(t-c)/(1+(t-c)^2)) *
        PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M k A c t ^ (p.val-1)) t := by
  let q : ℝ := p.val - 2
  let C : ℝ := A ^ (-q)
  let K : ℝ := q*k/M
  let H : ℝ → ℝ := fun s => C + K * PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock s c
  have hq : 0 < q := by dsimp [q]; linarith
  have hHpos : 0 < H t := by
    dsimp [H,C,K]
    apply add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hA _)
    exact mul_nonneg (div_nonneg (mul_nonneg hq.le hk.le) hM.le)
      Wiener.LocalEnergy.Degenerate.tailDecayClock_nonneg
  have hHderiv : HasDerivAt H (K * (2*(t-c)/(1+(t-c)^2))) t := by
    dsimp [H]
    convert (hasDerivAt_const t C).add
      ((Wiener.LocalEnergy.Degenerate.tailDecayClock_hasDerivAt c t).const_mul K) using 1
    all_goals first | rfl | (simp only [zero_add])
  have houter : HasDerivAt (fun x : ℝ => x ^ (-1/q))
      ((-1/q) * H t ^ (-1/q-1)) (H t) :=
    Real.hasDerivAt_rpow_const (Or.inl hHpos.ne')
  have hpow := houter.comp t hHderiv
  have hBpow : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M k A c t ^ (p.val-1) =
      H t ^ (-1/q-1) := by
    dsimp [PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude,H,C,K,q]
    rw [← Real.rpow_mul hHpos.le]
    have hexp : (-1/(p.val-2)) * (p.val-1) = -1/(p.val-2) - 1 := by
      field_simp [ne_of_gt (sub_pos.mpr hp)]
      ring
    rw [hexp]
  have hcomp : HasDerivAt (fun s : ℝ => H s ^ (-1/q))
      ((-1/q) * H t ^ (-1/q-1) * (K * (2*(t-c)/(1+(t-c)^2)))) t := by
    exact hpow
  have hderiv : HasDerivAt (fun s : ℝ => H s ^ (-1/q))
      (-(k/M) * (2*(t-c)/(1+(t-c)^2)) *
        PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M k A c t ^ (p.val-1)) t := by
    convert hcomp using 1
    · rw [hBpow]
      dsimp [K,q]
      field_simp [ne_of_gt (sub_pos.mpr hp)]
  have hfun : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M k A c = (fun s : ℝ => H s ^ (-1/q)) := by
    funext s
    dsimp [PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude,H,C,K,q]
  rw [hfun]
  exact hderiv

theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_continuous (p : PParabolic.Exponent) (M k A c : ℝ)
    (hp : 2 < p.val) (hM : 0 < M) (hk : 0 < k) (hA : 0 < A) :
    Continuous (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M k A c) :=
  continuous_iff_continuousAt.mpr fun t =>
    (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_hasDerivAt p M k A c t hp hM hk hA).continuousAt

private theorem tailDecayAmplitude_tendsto_zero (p : PParabolic.Exponent) (M k A c : ℝ)
    (hp : 2 < p.val) (hM : 0 < M) (hk : 0 < k) (hA : 0 < A) :
    Tendsto (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M k A c) atTop (nhds 0) := by
  let q : ℝ := p.val-2
  let C : ℝ := A ^ (-q)
  let K : ℝ := q*k/M
  let H : ℝ → ℝ := fun t => C + K * PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock t c
  have hq : 0 < q := by dsimp [q]; linarith
  have hK : 0 < K := by dsimp [K]; exact div_pos (mul_pos hq hk) hM
  have hC : 0 < C := by dsimp [C]; exact Real.rpow_pos_of_pos hA _
  have hHpos (t : ℝ) : 0 < H t := by
    dsimp [H]
    exact add_pos_of_pos_of_nonneg hC (mul_nonneg hK.le tailDecayClock_nonneg)
  have hH : Tendsto H atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro y
    let z : ℝ := (y-C)/K
    refine Filter.eventually_atTop.2 ⟨c + Real.exp z + 1, ?_⟩
    intro t ht
    have hexp : 0 < Real.exp z := Real.exp_pos z
    have hs : Real.exp z ≤ t-c := by dsimp [z] at ht ⊢; linarith
    have hsq : (Real.exp z)^2 ≤ (t-c)^2 := by
      have hprod : 0 ≤ ((t-c)-Real.exp z)*((t-c)+Real.exp z) :=
        mul_nonneg (sub_nonneg.mpr hs) (by linarith)
      nlinarith
    have hquad : Real.exp z ≤ 1 + (t-c)^2 := by
      have he : Real.exp z ≤ 1 + (Real.exp z)^2 := by
        nlinarith [sq_nonneg (Real.exp z - 1)]
      exact he.trans (by nlinarith)
    have hlog : z ≤ PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock t c := by
      dsimp [PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock]
      rw [← Real.log_exp z]
      exact Real.log_le_log hexp hquad
    dsimp [H]
    calc
      y = C + K*z := by dsimp [z]; field_simp [ne_of_gt hK]; ring
      _ ≤ C + K*PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock t c := by
        nlinarith [mul_le_mul_of_nonneg_left hlog hK.le]
  have hpow : Tendsto (fun t : ℝ => H t ^ (1/q)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hq)).comp hH
  have hinv : Tendsto (fun t : ℝ => (H t ^ (1/q))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hformula : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M k A c =
      (fun t : ℝ => (H t ^ (1/q))⁻¹) := by
    funext t
    dsimp [PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude,H,C,K,q]
    have he : -1/(p.val-2) = -(1/(p.val-2)) := by ring
    rw [he, Real.rpow_neg (hHpos t).le]
  rw [hformula]
  exact hinv

/-- The explicit forward p>2 ODE amplitude. -/
private def sourceDegenerateAmplitude (p : PParabolic.Exponent) (M k A c t : ℝ) : ℝ :=
  (A ^ (-(p.val-2)) + ((p.val-2)*k/M) * (t-c)) ^ (-1/(p.val-2))

private theorem sourceDegenerateAmplitude_pos (p : PParabolic.Exponent) (M k A c t : ℝ)
    (hp : 2 < p.val) (hM : 0 < M) (hk : 0 < k) (hA : 0 < A)
    (hct : c ≤ t) : 0 < sourceDegenerateAmplitude p M k A c t := by
  unfold sourceDegenerateAmplitude
  have hq : 0 < p.val-2 := sub_pos.mpr hp
  have hbase : 0 < A ^ (-(p.val-2)) + ((p.val-2)*k/M)*(t-c) := by
    apply add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hA _)
    exact mul_nonneg (div_nonneg (mul_nonneg hq.le hk.le) hM.le) (sub_nonneg.mpr hct)
  exact Real.rpow_pos_of_pos hbase _

private theorem sourceDegenerateAmplitude_initial (p : PParabolic.Exponent) (M k A c : ℝ)
    (hp : 2 < p.val) (_hM : 0 < M) (_hk : 0 < k) (hA : 0 < A) :
    sourceDegenerateAmplitude p M k A c c = A := by
  have hq : p.val-2 ≠ 0 := (sub_pos.mpr hp).ne'
  unfold sourceDegenerateAmplitude
  simp only [sub_self, mul_zero, add_zero]
  rw [← Real.rpow_mul hA.le]
  have he : (-(p.val-2)) * (-1/(p.val-2)) = 1 := by field_simp
  rw [he, Real.rpow_one]

private theorem sourceDegenerateAmplitude_ode (p : PParabolic.Exponent) (M k A c t : ℝ)
    (hp : 2 < p.val) (hM : 0 < M) (hk : 0 < k) (hA : 0 < A)
    (hct : c ≤ t) :
    HasDerivAt (sourceDegenerateAmplitude p M k A c)
      (-(k/M) * sourceDegenerateAmplitude p M k A c t ^ (p.val-1)) t := by
  let q : ℝ := p.val-2
  let H : ℝ → ℝ := fun s => A ^ (-q) + (q*k/M)*(s-c)
  have hq : 0 < q := by dsimp [q]; linarith
  have hHpos : 0 < H t := by
    dsimp [H]
    apply add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hA _)
    exact mul_nonneg (div_nonneg (mul_nonneg hq.le hk.le) hM.le)
      (sub_nonneg.mpr hct)
  have hHderiv : HasDerivAt H (q*k/M) t := by
    dsimp [H]
    convert (hasDerivAt_const t (A ^ (-q))).add
      (((hasDerivAt_id t).sub_const c).const_mul (q*k/M)) using 1
    all_goals first | rfl | ring
  have houter : HasDerivAt (fun x : ℝ => x ^ (-1/q))
      ((-1/q) * H t ^ (-1/q-1)) (H t) :=
    Real.hasDerivAt_rpow_const (Or.inl hHpos.ne')
  have hcomp := houter.comp t hHderiv
  change HasDerivAt (fun s : ℝ => H s ^ (-1/q)) _ t at hcomp
  have hBpow : sourceDegenerateAmplitude p M k A c t ^ (p.val-1) =
      H t ^ (-1/q-1) := by
    dsimp [sourceDegenerateAmplitude,H,q]
    rw [← Real.rpow_mul hHpos.le]
    have hexp : (-1/(p.val-2)) * (p.val-1) = -1/(p.val-2)-1 := by
      field_simp [ne_of_gt (sub_pos.mpr hp)]
      ring
    rw [hexp]
  have hderiv : HasDerivAt (fun s : ℝ => H s ^ (-1/q))
      (-(k/M) * sourceDegenerateAmplitude p M k A c t ^ (p.val-1)) t := by
    convert hcomp using 1
    rw [hBpow]
    dsimp [q]
    field_simp [ne_of_gt (sub_pos.mpr hp)]
  have hfun : sourceDegenerateAmplitude p M k A c = (fun s : ℝ => H s ^ (-1/q)) := by
    funext s
    dsimp [sourceDegenerateAmplitude,H,q]
  rw [hfun]
  exact hderiv

private theorem finite_horizon_degenerate_torsion_comparison_of_pos
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpDegenerate : 2 < p.val)
    (hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {R R₁ c T : ℝ} (hR : 0 < R) (hRR₁ : R < R₁) (hcT : c < T)
    (a : ℝ) (ha : 0 < a) (u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) c T)
    (hsource : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpEnergy hcT u₀ (fun _ _ _ => 0) u)
    (hu₀ : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ u₀ x ∧ u₀ x ≤ a) :
    let C : ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p
    let m : ℝ := C * (R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p)
    let M : ℝ := C * R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let A : ℝ := a / m
    let B : ℝ → ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M 1 A c
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      u t x ≤ B t.val * PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R₁ 1 x := by
  let C : ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p
  let d : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let gap : ℝ := R₁ ^ d - R ^ d
  let m : ℝ := C * gap
  let M : ℝ := C * R₁ ^ d
  let A : ℝ := a / m
  let S : PParabolic.Space n → ℝ := PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R₁ 1
  let B : ℝ → ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M 1 A c
  let θ : ℝ → ℝ := fun t => 2 * (t-c) / (1+(t-c)^2)
  let G : ℝ → ℝ := fun t => -(1/M) * θ t * B t ^ (p.val-1)
  let D := PParabolic.euclideanBall (n := n) R
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  rcases hsource with ⟨hinit, _zU, _dU, hEvolution⟩
  have hR₁ : 0 < R₁ := by linarith
  have hC : 0 < C := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant_pos hn p
  have hd : 0 < d := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)
  have hgap : 0 < gap := by
    dsimp [gap, d]
    exact sub_pos.mpr (Real.rpow_lt_rpow hR.le hRR₁
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))
  have hm : 0 < m := by dsimp [m]; exact mul_pos hC hgap
  have hM : 0 < M := by dsimp [M]; exact mul_pos hC (Real.rpow_pos_of_pos hR₁ _)
  have hA : 0 < A := by dsimp [A]; exact div_pos ha hm
  have hprofile (x : PParabolic.Space n) : S x = C * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by
    simp [S, C, PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower]
  have hprofileBounds {x : PParabolic.Space n} (hx : x ∈ D) :
      m ≤ S x ∧ S x ≤ M := by
    rw [hprofile]
    have hbnds := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hRR₁ hx
    constructor
    · dsimp [m, gap]
      exact mul_le_mul_of_nonneg_left hbnds.1 hC.le
    · dsimp [M]
      exact mul_le_mul_of_nonneg_left hbnds.2 hC.le
  have hBcont : Continuous B :=
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_continuous p M 1 A c hpDegenerate hM (by norm_num) hA
  have hden : Continuous (fun t : ℝ => 1 + (t-c)^2) := by fun_prop
  have htheta : Continuous θ := by
    dsimp [θ]
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div hden
      (fun t => by positivity)
  have hGcont : Continuous G := by
    have hpow : Continuous (fun t : ℝ => B t ^ (p.val-1)) :=
      hBcont.rpow_const (fun _ => Or.inr (sub_pos.mpr p.one_lt).le)
    change Continuous (fun t : ℝ => (-(1/M) * θ t) * B t ^ (p.val-1))
    exact (continuous_const.mul htheta).mul hpow
  have hBderiv (t : ℝ) : HasDerivAt B (G t) t := by
    dsimp [B, G, θ]
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_hasDerivAt p M 1 A c t hpDegenerate hM
        (by norm_num) hA
  let H := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p ho hb S (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R₁ 1)
  let Z := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev p ho H
  let hL2 := PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_of_continuous_bounded ho hb
    (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R₁ 1).continuous 2
  let Fclass : PParabolic.FunctionSpaces.ValueLp D := hL2.toLp S
  have hZ : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] Fclass :=
    (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value p ho H).trans hL2.coeFn_toLp.symm
  let v : PParabolic.FunctionSpaces.Evolution.HPath D c T := PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath B hBcont Fclass
  let z : PParabolic.FunctionSpaces.Evolution.Time c T → PParabolic.Sobolev p ho := fun t => B t.val • Z
  let du : PParabolic.FunctionSpaces.Evolution.Time c T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    fun t => G t.val • PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hpEnergy Fclass
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hpEnergy v z du :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath_fullEnergyWitness hpEnergy Fclass Z hZ hBcont hBderiv hGcont
  have hv (t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T) : (v t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => B t.val * S x := by
    filter_upwards [Lp.coeFn_smul (B t.val) Fclass, hL2.coeFn_toLp] with x hx hy
    change (B t.val • Fclass : PParabolic.FunctionSpaces.ValueLp D) x = _
    rw [hx, Pi.smul_apply, hy, smul_eq_mul]
  have hforce : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hpEnergy
      (fun y => B y.2.val ^ (p.val-1) * (1 - θ y.2.val * S y.1 / M)) z du := by
    filter_upwards with t
    intro w
    obtain ⟨w₁,hvalueW,hgradW⟩ := w.toClass.property
    have hstationary := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_weak_equation hn p ho hb R₁ 1 (by norm_num) w₁
    have hvalueZ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value p ho H
    have hgradZ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_gradient p ho H
    have hgradTest : (fun x => PParabolic.HilbertVec.ofVec (w₁.grad x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        w.gradientLp := hgradW.symm
    have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) (w.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) = B t.val ^ (p.val-1) *
          (∫ x in D, inner ℝ
            (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)))
            (PParabolic.HilbertVec.ofVec (w₁.grad x))) := by
      calc
        _ = ∫ x, B t.val ^ (p.val-1) * inner ℝ
            (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)))
            (PParabolic.HilbertVec.ofVec (w₁.grad x)) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_smul (B t.val) Z.val.snd, hgradZ,
            hgradTest] with x hz hx hy
          change inner ℝ (PParabolic.Equation.pFlux p ((B t.val • Z.val.snd) x)) _ = _
          rw [hz, Pi.smul_apply, hx, hy,
            PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.pFlux_smul_nonneg p ((PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_pos p M 1 A c t
              hpDegenerate hM (by norm_num) hA).le)]
          simp only [inner_smul_left, conj_trivial]
          dsimp [B]
        _ = B t.val ^ (p.val-1) *
              (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)))
                (PParabolic.HilbertVec.ofVec (w₁.grad x))) := by
          rw [integral_const_mul]
    have hvalueS : inner ℝ Fclass ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy)) =
        ∫ x in D, S x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy x) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hL2.coeFn_toLp] with x hx
      rw [hx]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hvalueTest : (∫ x in D, w₁.toFun x) =
        ∫ x in D, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy x) := by
      apply integral_congr_ae
      exact hvalueW.symm.trans (w.toValueLp_ae hpEnergy).symm
    have hdual : du t w = G t.val * (∫ x in D, S x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy x)) := by
      change G t.val * inner ℝ Fclass ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy)) = _
      rw [hvalueS]
    have hFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hb.measure_lt_top⟩
    let W : PParabolic.Space n → ℝ := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy)
    have hIW : Integrable W (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy))).integrable (by norm_num)
    have hIS : Integrable (fun x => S x * W x) (PParabolic.FunctionSpaces.spatialMeasure D) :=
      hL2.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy)))
    have hcalc :
        (∫ x, B t.val ^ (p.val-1) * (1 - θ t.val * S x / M) * W x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          B t.val ^ (p.val-1) * (∫ x, W x ∂PParabolic.FunctionSpaces.spatialMeasure D) +
            G t.val * (∫ x, S x * W x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      calc
        _ = ∫ x, (B t.val ^ (p.val-1) * W x -
            (B t.val ^ (p.val-1) * θ t.val / M) * (S x * W x))
              ∂PParabolic.FunctionSpaces.spatialMeasure D := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by ring
        _ = (∫ x, B t.val ^ (p.val-1) * W x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
            (∫ x, (B t.val ^ (p.val-1) * θ t.val / M) * (S x * W x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
          rw [integral_sub (hIW.const_mul _) (hIS.const_mul _)]
        _ = _ := by
          rw [integral_const_mul, integral_const_mul]
          dsimp [G]
          ring
    calc
      _ = G t.val * (∫ x, S x * W x ∂PParabolic.FunctionSpaces.spatialMeasure D) +
          B t.val ^ (p.val-1) * (∫ x, W x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
        rw [hdual, hflux, hstationary, hvalueTest, one_mul]
      _ = ∫ x, B t.val ^ (p.val-1) *
          (1 - θ t.val * S x / M) * W x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        rw [add_comm]
        exact hcalc.symm
  have hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ v.interior t x := by
    filter_upwards with t
    filter_upwards [ae_restrict_mem ho.measurableSet, hv (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hxD hxv
    change 0 ≤ v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x
    rw [hxv]
    exact mul_nonneg (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_pos p M 1 A c t hpDegenerate hM
      (by norm_num) hA).le (le_trans hm.le (hprofileBounds hxD).1)
  have hinitialOrder : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u (PParabolic.FunctionSpaces.Evolution.initialTime hcT) x ≤ v (PParabolic.FunctionSpaces.Evolution.initialTime hcT) x := by
    filter_upwards [hu₀, ae_restrict_mem ho.measurableSet, hv (PParabolic.FunctionSpaces.Evolution.initialTime hcT)]
      with x hdata hxD hxv
    have hBc : B (PParabolic.FunctionSpaces.Evolution.initialTime hcT).val = A := by
      simpa only [PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using
        (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_initial p M 1 A c hpDegenerate hM
          (by norm_num) hA)
    have hinitx : u (PParabolic.FunctionSpaces.Evolution.initialTime hcT) x = u₀ x :=
      congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D => q x) hinit
    rw [hxv, hBc, hinitx]
    have hAm : A * m = a := by dsimp [A]; field_simp [hm.ne']
    calc
      u₀ x ≤ a := hdata.2
      _ ≤ a := le_rfl
      _ = A * m := hAm.symm
      _ ≤ A * S x := mul_le_mul_of_nonneg_left (hprofileBounds hxD).1 hA.le
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T → ℝ := fun y =>
    B y.2.val ^ (p.val-1) * (1 - θ y.2.val * S y.1 / M)
  have hfcont : Continuous f := by
    have htimeB : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T => B y.2.val) :=
      hBcont.comp (continuous_subtype_val.comp continuous_snd)
    have htimeTheta : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T => θ y.2.val) :=
      htheta.comp (continuous_subtype_val.comp continuous_snd)
    have hspaceS : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T => S y.1) :=
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R₁ 1).continuous.comp continuous_fst
    have hpow : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T =>
        B y.2.val ^ (p.val-1)) := htimeB.rpow_const
          (fun _ => Or.inr (sub_pos.mpr p.one_lt).le)
    dsimp [f]
    exact hpow.mul (continuous_const.sub
      ((htimeTheta.mul hspaceS).div_const M))
  have hsign : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ f (x,t) := by
    filter_upwards with t
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hxD
    have hθ : 0 ≤ θ t.val ∧ θ t.val ≤ 1 :=
      PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock_slope_bounds (c := c) (t := t.val) t.property.1.le
    have hS : 0 ≤ S x := le_trans hm.le (hprofileBounds hxD).1
    have hθS : θ t.val * S x ≤ M := by
      calc
        θ t.val * S x ≤ 1 * S x :=
          mul_le_mul_of_nonneg_right hθ.2 hS
        _ ≤ M := by simpa using (hprofileBounds hxD).2
    have hfactor : 0 ≤ 1 - θ t.val * S x / M :=
      sub_nonneg.mpr ((div_le_one hM).2 hθS)
    dsimp [f]
    exact mul_nonneg (Real.rpow_nonneg
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_pos p M 1 A c t.val hpDegenerate hM (by norm_num) hA).le _)
      hfactor
  have hmeas : MeasurableSet {y | 0 ≤ f y} :=
    measurableSet_le measurable_const hfcont.measurable
  have hres : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D c T, 0 ≤ f y :=
    (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr hsign)
  have hcmp := PParabolic.Regularity.Internal.LocalEnergy.Singular.zeroDirichlet_le_full_forced_of_initial_le
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
    (b := c) (T := T) hpEnergy hcT hEvolution hfull hforce hres hnonneg hinitialOrder
  change ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
    u t x ≤ B t.val * S x
  intro t
  filter_upwards [hcmp t, hv t] with x hle hval
  rw [hval] at hle
  exact hle


/-- Zero initial data remain zero in the homogeneous energy class. -/
private theorem finite_horizon_degenerate_zero_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {R c T : ℝ} (_hR : 0 < R) (hcT : c < T)
    (u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) c T)
    (hsource : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpEnergy hcT u₀ (fun _ _ _ => 0) u)
    (hu₀ : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ u₀ x ∧ u₀ x ≤ 0) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T, u t = 0 := by
  let D := PParabolic.euclideanBall (n := n) R
  have hu₀zero : u₀ = 0 := by
    apply Lp.ext
    filter_upwards [hu₀, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    have hval : u₀ x = 0 := le_antisymm hx.2 (by simpa only [hz] using hx.1)
    exact hval.trans hz.symm
  have hzero : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpEnergy hcT (0 : PParabolic.FunctionSpaces.ValueLp D)
      (fun _ _ _ => 0) (0 : PParabolic.FunctionSpaces.Evolution.HPath D c T) := by
    refine ⟨rfl, (fun _ => 0), (fun _ => 0), ?_⟩
    refine ⟨memLp_const 0, memLp_const 0, ?_, ?_, ?_⟩
    · filter_upwards with t
      simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
    · intro v φ _ _ _
      simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
    · filter_upwards with t
      intro v
      simp only [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_zero]
      have hz := Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)
      have hiFlux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((0 : PParabolic.FunctionSpaces.GradientLp p D) x))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
        calc
          _ = ∫ x, (0 : ℝ) ∂PParabolic.FunctionSpaces.spatialMeasure D := integral_congr_ae
            (hz.mono fun x hx => by rw [hx]; simp [PParabolic.Equation.pFlux])
          _ = 0 := integral_zero _ _
      rw [hiFlux]
      simp
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u₀ x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x := by
    filter_upwards [hu₀, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    calc
      u₀ x ≤ 0 := hx.2
      _ = (0 : PParabolic.FunctionSpaces.ValueLp D) x := hz.symm
  have hiPos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ u₀ x := by
    filter_upwards [hu₀, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    calc
      (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0 := hz
      _ ≤ u₀ x := hx.1
  have hle := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.le_of_initial_le hpEnergy hcT hsource hzero hi
  have hlePos := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.le_of_initial_le hpEnergy hcT hzero hsource hiPos
  intro t
  apply Lp.ext
  filter_upwards [hle t, hlePos t, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hy hz
  have hx' : u t x ≤ 0 := by
    calc
      u t x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x := by simpa only [ContinuousMap.zero_apply] using hx
      _ = 0 := hz
  have hy' : 0 ≤ u t x := by
    calc
      0 = (0 : PParabolic.FunctionSpaces.ValueLp D) x := hz.symm
      _ ≤ u t x := by simpa only [ContinuousMap.zero_apply] using hy
  exact (le_antisymm hx' hy').trans hz.symm


private theorem ae_eq_on_open_product_slices {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (V f : PParabolic.Space n × ℝ → ℝ)
    (hVf : V =ᵐ[volume.restrict (D ×ˢ Ioo b T)] f) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x : PParabolic.Space n => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => f (x,t) := by
  let μ : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  have hmeasure : μ.prod ν = volume.restrict (D ×ˢ Ioo b T) := by
    dsimp [μ, ν, PParabolic.FunctionSpaces.spatialMeasure]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hprod : ∀ᵐ z ∂(μ.prod ν), V z = f z := by
    rw [hmeasure]
    exact hVf
  have hswap : ∀ᵐ z ∂(ν.prod μ), V (z.2,z.1) = f (z.2,z.1) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.tendsto_ae hprod
  have hiter := Measure.ae_ae_of_ae_prod hswap
  filter_upwards [hiter] with t ht
  exact ht

private theorem exists_mem_of_ae_on_open_real {S : Set ℝ}
    (hS : IsOpen S) (hne : S.Nonempty) (P : ℝ → Prop)
    (hP : ∀ᵐ x ∂volume.restrict S, P x) :
    ∃ x, x ∈ S ∧ P x := by
  have hvol : volume S ≠ 0 := hS.measure_ne_zero volume hne
  have hnull : volume.restrict S {x | ¬ P x} = 0 := ae_iff.mp hP
  by_contra hnone
  have hsub : S ⊆ {x | ¬ P x} := by
    intro x hxS hPx
    exact hnone ⟨x, hxS, hPx⟩
  have hzero : volume S = 0 := by
    apply le_antisymm
    · calc
        volume S = volume.restrict S S := by simp [Measure.restrict_apply, hS.measurableSet]
        _ ≤ volume.restrict S {x | ¬ P x} := measure_mono hsub
        _ = 0 := hnull
    · positivity
  exact hvol hzero

private theorem continuous_ge_of_ae_ge_on_ball {n : ℕ} (R c : ℝ)
    (f : PParabolic.Space n → ℝ)
    (hf : ContinuousOn f (PParabolic.euclideanBall (n := n) R))
    (hfae : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R), c ≤ f x)
    (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall (n := n) R) : c ≤ f x := by
  by_contra hnot
  have hstrict : f x < c := lt_of_not_ge hnot
  have hfAt : ContinuousAt f x := (hf x hx).continuousAt
    ((PParabolic.Analysis.isOpen_euclideanBall R).mem_nhds hx)
  have hsmall : {y | f y < c} ∈ 𝓝 x := hfAt.eventually (Iio_mem_nhds hstrict)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ((PParabolic.Analysis.isOpen_euclideanBall R).mem_nhds hx) hsmall)
  have hballD : Metric.ball x r ⊆ PParabolic.euclideanBall (n := n) R := fun y hy => (hball hy).1
  have hballLt : ∀ y ∈ Metric.ball x r, f y < c := fun y hy => (hball hy).2
  have hfalse : ∀ᵐ y ∂volume.restrict (Metric.ball x r), False := by
    filter_upwards [ae_mono (Measure.restrict_mono hballD le_rfl) hfae,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hge hy
    exact (not_le_of_gt (hballLt y hy)) hge
  have hzeroUniv : (volume.restrict (Metric.ball x r)) Set.univ = 0 := by
    simpa using (ae_iff.mp hfalse)
  have hzero : volume (Metric.ball x r) = 0 := by simpa using hzeroUniv
  exact ((Metric.isOpen_ball.measure_pos volume ⟨x,Metric.mem_ball_self hr⟩).ne' hzero)

private theorem continuous_ge_of_ae_ge_on_Ioo {b T : ℝ} (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ioo b T))
    (hfae : ∀ᵐ t ∂volume.restrict (Ioo b T), 0 ≤ f t)
    (t : ℝ) (ht : t ∈ Ioo b T) : 0 ≤ f t := by
  by_contra hnot
  have hstrict : f t < 0 := lt_of_not_ge hnot
  have hfAt : ContinuousAt f t := (hf t ht).continuousAt
    (isOpen_Ioo.mem_nhds ht)
  have hsmall : {s | f s < 0} ∈ 𝓝 t := hfAt.eventually (Iio_mem_nhds hstrict)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_Ioo.mem_nhds ht) hsmall)
  have hballI : Metric.ball t r ⊆ Ioo b T := fun s hs => (hball hs).1
  have hballLt : ∀ s ∈ Metric.ball t r, f s < 0 := fun s hs => (hball hs).2
  have hfalse : ∀ᵐ s ∂volume.restrict (Metric.ball t r), False := by
    filter_upwards [ae_mono (Measure.restrict_mono hballI le_rfl) hfae,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with s hge hs
    exact (not_le_of_gt (hballLt s hs)) hge
  have hzeroUniv : (volume.restrict (Metric.ball t r)) Set.univ = 0 := by
    simpa using (ae_iff.mp hfalse)
  have hzero : volume (Metric.ball t r) = 0 := by simpa using hzeroUniv
  exact ((Metric.isOpen_ball.measure_pos volume ⟨t,Metric.mem_ball_self hr⟩).ne' hzero)

/-- Assuming `hsource` is a homogeneous evolution solution and `hu₀` bounds its
initial data, the p>2 source-height barrier controls the continuous
representative on every slice of the finite horizon. -/
private theorem finite_horizon_degenerate_continuous_barrier_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpDegenerate : 2 < p.val)
    (hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {R R₁ c T : ℝ} (hR : 0 < R) (hRR₁ : R < R₁) (hcT : c < T)
    (a : ℝ) (ha : 0 < a) (u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) c T)
    (hsource : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpEnergy hcT u₀ (fun _ _ _ => 0) u)
    (hu₀ : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ u₀ x ∧ u₀ x ≤ a) :
    ∃ f V : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSolution p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo c T) f ∧
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioo c T) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo c T)] f ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time c T, ∀ x ∈ PParabolic.euclideanBall (n := n) R,
        0 ≤ V (x,t.val) ∧
        V (x,t.val) ≤
          PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p
            (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p * R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p) 1
            ((a / (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p *
              (R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p)))) c t.val *
          PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R₁ 1 x := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo c T
  let C : ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p
  let d : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m : ℝ := C * (R₁ ^ d - R ^ d)
  let M : ℝ := C * R₁ ^ d
  let A : ℝ := a / m
  let B : ℝ → ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M 1 A c
  let S : PParabolic.Space n → ℝ := PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R₁ 1
  have hweakdata := PParabolic.Regularity.Internal.LocalEnergy.Singular.IsEvolutionSolution.exists_weak_representative_from_initial_interval
    hn (p := p) (hD := PParabolic.Analysis.isOpen_euclideanBall R) (hbD := PParabolic.Analysis.isBounded_euclideanBall R)
    hpEnergy hcT u₀ u hsource a hu₀
  obtain ⟨f,hf,hbound,hfslice⟩ := hweakdata
  have hUopen : IsOpen U := by dsimp [U,D]; exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hregular := (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p
    (Or.inr hpDegenerate)).1 U hUopen f hf a ha.le hbound
  obtain ⟨V,hVf,hVp⟩ := hregular
  rcases hVp with ⟨hVcont,_hVweak⟩
  have hVfslice := ae_eq_on_open_product_slices D c T V f hVf
  have hcmpRaw := finite_horizon_degenerate_torsion_comparison_of_pos
    hn p hpDegenerate hpEnergy hR hRR₁ hcT a ha u₀ u hsource hu₀
  have hcmp : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u t x ≤ B t.val * S x := by
    simpa [D,C,d,m,M,A,B,S] using hcmpRaw
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D c T 0
      (fun _ _ _ => (0 : ℝ)) := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
    exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
  have hclosed := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant hpEnergy hcT hreaction hsource hu₀
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  have hAE : ∀ᵐ t ∂volume.restrict (Ioo c T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,t) ∧ V (x,t) ≤ B t * S x := by
    filter_upwards [hVfslice,hfslice,ae_restrict_mem measurableSet_Ioo] with t hVft hft ht
    let τ : PParabolic.FunctionSpaces.Evolution.Time c T := ⟨t,ht.1,ht.2⟩
    have hcmpτ := hcmp (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
    have horder := hclosed (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
    have hrepr := hft ht
    filter_upwards [hVft,hrepr,hcmpτ,horder] with x hV hfu hbar hsign
    have heq : f (x,t) = u (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) x := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hfu
    have hrep : V (x,t) = u (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) x := hV.trans heq
    rw [hrep]
    exact ⟨hsign.1, by simpa only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hbar⟩
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo c T),
      ∀ x ∈ D, 0 ≤ V (x,t) ∧ V (x,t) ≤ B t * S x := by
    filter_upwards [hAE,ae_restrict_mem measurableSet_Ioo] with t htx ht
    have hScont : Continuous S := (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R₁ 1).continuous
    have hVslice : ContinuousOn (fun x : PParabolic.Space n => V (x,t)) D := by
      apply hVcont.comp (continuousOn_id.prodMk continuousOn_const)
      intro x hx
      exact ⟨hx,ht⟩
    have hnonneg : ∀ x ∈ D, 0 ≤ V (x,t) := by
      intro x hx
      exact continuous_ge_of_ae_ge_on_ball R 0 (fun y => V (y,t)) hVslice
        (by filter_upwards [htx] with y hy; exact hy.1) x hx
    have hupper : ∀ x ∈ D, V (x,t) ≤ B t * S x := by
      intro x hx
      exact sub_nonneg.mp (continuous_ge_of_ae_ge_on_ball R 0
        (fun y => B t * S y - V (y,t))
        ((continuous_const.mul hScont).continuousOn.sub hVslice)
        (by filter_upwards [htx] with y hy; exact sub_nonneg.mpr hy.2) x hx)
    intro x hx
    exact ⟨hnonneg x hx,hupper x hx⟩
  refine ⟨f,V,hf,hVcont,hVf,?_⟩
  intro t₀ x hx
  let g : ℝ → ℝ := fun s => B s * S x - V (x,s)
  have hC : 0 < C := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant_pos hn p
  have hR₁ : 0 < R₁ := lt_trans hR hRR₁
  have hd : 0 < d := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)
  have hgap : 0 < R₁ ^ d - R ^ d := by
    exact sub_pos.mpr (Real.rpow_lt_rpow hR.le hRR₁
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))
  have hm : 0 < m := by dsimp [m]; exact mul_pos hC hgap
  have hM : 0 < M := by dsimp [M]; exact mul_pos hC (Real.rpow_pos_of_pos hR₁ _)
  have hA : 0 < A := by dsimp [A]; exact div_pos ha hm
  have hBcont : Continuous B :=
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_continuous p M 1 A c hpDegenerate hM (by norm_num) hA
  have hSx : S x = PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R₁ 1 x := rfl
  have hgcont : ContinuousOn g (Ioo c T) := by
    have hVslice : ContinuousOn (fun s : ℝ => V (x,s)) (Ioo c T) := by
      apply hVcont.comp (continuousOn_const.prodMk continuousOn_id)
      intro s hs
      exact ⟨hx,hs⟩
    dsimp [g]
    exact (hBcont.mul continuous_const).continuousOn.sub hVslice
  have hgae : ∀ᵐ s ∂volume.restrict (Ioo c T), 0 ≤ g s := by
    filter_upwards [hgood] with s hs
    exact sub_nonneg.mpr (hs x hx).2
  have hpoint := continuous_ge_of_ae_ge_on_Ioo g hgcont hgae t₀ t₀.property
  have hVnonneg : ∀ᵐ s ∂volume.restrict (Ioo c T), 0 ≤ V (x,s) := by
    filter_upwards [hgood] with s hs
    exact (hs x hx).1
  have hVcontSlice : ContinuousOn (fun s : ℝ => V (x,s)) (Ioo c T) := by
    apply hVcont.comp (continuousOn_const.prodMk continuousOn_id)
    intro s hs
    exact ⟨hx,hs⟩
  have hVpoint := continuous_ge_of_ae_ge_on_Ioo (fun s => V (x,s))
    hVcontSlice hVnonneg t₀ t₀.property
  exact ⟨hVpoint,sub_nonneg.mp hpoint⟩


/-- Assuming `hsource` is a homogeneous evolution solution and `hu₀` bounds its
initial data, the p<2 source barrier controls the continuous representative on
every slice of the finite horizon. -/
theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.finite_horizon_singular_continuous_barrier_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpSingular : p.val < 2)
    {R R₁ c T : ℝ} (hR : 0 < R) (hRR₁ : R < R₁) (hcT : c < T)
    (a : ℝ) (ha : 0 ≤ a) (u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) c T)
    (hsource : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
      hcT u₀ (fun _ _ _ => 0) u)
    (hu₀ : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ u₀ x ∧ u₀ x ≤ a) :
    ∃ f V : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSolution p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo c T) f ∧
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioo c T) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo c T)] f ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time c T, ∀ x ∈ PParabolic.euclideanBall (n := n) R,
        0 ≤ V (x,t.val) ∧
        V (x,t.val) ≤
          PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude hn p hpSingular R R₁ a c hR hRR₁ ha t.val *
            PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  obtain ⟨f,V,hf,hVcont,hVf,hVslices⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.IsEvolutionSolution.exists_continuous_representative_eq_HPath_every_interior_slice
      hn p hpLow hpSingular (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hcT u₀ u hsource a ha hu₀
  have hcmpRaw := PParabolic.Elliptic.Internal.LocalEnergy.Singular.original_singular_torsion_comparison_arbitrary_radius
    hn p hpSingular
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
      R R₁ a c T hR hRR₁ ha hcT u₀ u hsource hu₀
  let B : ℝ → ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude hn p hpSingular R R₁ a c hR hRR₁ ha
  have hcmp : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u t x ≤ B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by
    simpa [B, PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude] using hcmpRaw
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D c T 0
      (fun _ _ _ => (0 : ℝ)) := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
    exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
  have hclosed := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant
    (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
    hcT hreaction hsource hu₀ (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ => le_rfl)
  have hprofileCont : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one (n := n) p R₁).continuous
  refine ⟨f,V,hf,hVcont,hVf,?_⟩
  intro t x hx
  have hVslice : ContinuousOn (fun y : PParabolic.Space n => V (y,t.val)) D := by
    apply hVcont.comp (continuousOn_id.prodMk continuousOn_const)
    intro y hy
    exact ⟨hy,t.property⟩
  have hAE : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ V (y,t.val) ∧
        V (y,t.val) ≤ B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y := by
    filter_upwards [hVslices t, hclosed (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), hcmp (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)]
      with y hrep horder hbar
    have hEq : V (y,t.val) = u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) y := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hrep
    rw [hEq]
    exact ⟨horder.1, hbar⟩
  have hnonneg : 0 ≤ V (x,t.val) :=
    Wiener.LocalEnergy.Degenerate.continuous_ge_of_ae_ge_on_ball R 0 (fun y => V (y,t.val)) hVslice
      (by filter_upwards [hAE] with y hy; exact hy.1) x hx
  have hupper : V (x,t.val) ≤ B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by
    have hdiff : ContinuousOn (fun y => B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y - V (y,t.val)) D :=
      (continuous_const.mul hprofileCont).continuousOn.sub hVslice
    have hdiffAE : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y - V (y,t.val) := by
      filter_upwards [hAE] with y hy
      exact sub_nonneg.mpr hy.2
    exact sub_nonneg.mp (Wiener.LocalEnergy.Degenerate.continuous_ge_of_ae_ge_on_ball R 0
      (fun y => B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y - V (y,t.val))
      hdiff hdiffAE x hx)
  exact ⟨hnonneg,hupper⟩


private theorem continuous_bound_of_ae_slicebounds {n : ℕ} {R b T : ℝ}
    (V : PParabolic.Space n × ℝ → ℝ) (B : ℝ → ℝ) (S : PParabolic.Space n → ℝ)
    (hVcont : ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioo b T))
    (hBcont : Continuous B) (hScont : Continuous S)
    (hAE : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        0 ≤ V (x,t) ∧ V (x,t) ≤ B t * S x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ x ∈ PParabolic.euclideanBall (n := n) R,
      0 ≤ V (x,t.val) ∧ V (x,t.val) ≤ B t.val * S x := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ x ∈ D, 0 ≤ V (x,t) ∧ V (x,t) ≤ B t * S x := by
    filter_upwards [hAE,ae_restrict_mem measurableSet_Ioo] with t htx ht
    have hVslice : ContinuousOn (fun x : PParabolic.Space n => V (x,t)) D := by
      apply hVcont.comp (continuousOn_id.prodMk continuousOn_const)
      intro x hx
      exact ⟨hx,ht⟩
    have hnonneg : ∀ x ∈ D, 0 ≤ V (x,t) := by
      intro x hx
      exact continuous_ge_of_ae_ge_on_ball R 0 (fun y => V (y,t)) hVslice
        (by filter_upwards [htx] with y hy; exact hy.1) x hx
    have hupper : ∀ x ∈ D, V (x,t) ≤ B t * S x := by
      intro x hx
      have hdiffcont : ContinuousOn (fun y => B t * S y - V (y,t)) D :=
        (continuous_const.mul hScont).continuousOn.sub hVslice
      have hdiffAE : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ B t * S y - V (y,t) := by
        filter_upwards [htx] with y hy
        exact sub_nonneg.mpr hy.2
      exact sub_nonneg.mp (continuous_ge_of_ae_ge_on_ball R 0
        (fun y => B t * S y - V (y,t)) hdiffcont hdiffAE x hx)
    intro x hx
    exact ⟨hnonneg x hx,hupper x hx⟩
  intro t₀ x hx
  have hVtime : ContinuousOn (fun s : ℝ => V (x,s)) (Ioo b T) := by
    apply hVcont.comp (continuousOn_const.prodMk continuousOn_id)
    intro s hs
    exact ⟨hx,hs⟩
  have hupperTime : ContinuousOn (fun s : ℝ => B s * S x - V (x,s)) (Ioo b T) :=
    (hBcont.mul continuous_const).continuousOn.sub hVtime
  have hupperAE : ∀ᵐ s ∂volume.restrict (Ioo b T),
      0 ≤ B s * S x - V (x,s) := by
    filter_upwards [hgood] with s hs
    exact sub_nonneg.mpr (hs x hx).2
  have hnonnegAE : ∀ᵐ s ∂volume.restrict (Ioo b T),
      0 ≤ V (x,s) := by
    filter_upwards [hgood] with s hs
    exact (hs x hx).1
  have hupper := continuous_ge_of_ae_ge_on_Ioo _ hupperTime hupperAE t₀ t₀.property
  have hnonneg := continuous_ge_of_ae_ge_on_Ioo _ hVtime hnonnegAE t₀ t₀.property
  exact ⟨hnonneg,sub_nonneg.mp hupper⟩

private theorem ordinary_sup_tendsto_zero_of_pointwise_bound {n : ℕ} {R c M : ℝ}
    (hR : 0 < R) (_hM : 0 ≤ M) (S : PParabolic.Space n → ℝ)
    (hS : ∀ x ∈ PParabolic.euclideanBall (n := n) R, 0 ≤ S x ∧ S x ≤ M)
    (B : ℝ → ℝ) (hBnonneg : ∀ᶠ t in atTop, 0 ≤ B t)
    (hBlim : Tendsto B atTop (𝓝 0)) (V : PParabolic.Space n × ℝ → ℝ)
    (hpoint : ∀ t : ℝ, c < t → ∀ x ∈ PParabolic.euclideanBall (n := n) R,
      0 ≤ V (x,t) ∧ V (x,t) ≤ B t * S x) :
    Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => V (x,t)) ''
      PParabolic.euclideanBall (n := n) R)) atTop (𝓝 0) := by
  obtain ⟨tB,hBt⟩ := Filter.eventually_atTop.1 hBnonneg
  let c₀ : ℝ := max c tB
  let F : ℝ → ℝ := fun t => if c₀ < t then
    sSup ((fun x : PParabolic.Space n => V (x,t)) '' PParabolic.euclideanBall (n := n) R) else 0
  let G : ℝ → ℝ := fun t => if c₀ < t then B t * M else 0
  have hFG : ∀ t : ℝ, 0 ≤ F t ∧ F t ≤ G t := by
    intro t
    by_cases ht : c₀ < t
    · have htc : c < t := lt_of_le_of_lt (le_max_left c tB) ht
      have htB : tB ≤ t := le_trans (le_max_right c tB) ht.le
      have hB0 : 0 ≤ B t := hBt t htB
      have h0 : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall (n := n) R := by
        change PParabolic.spatialLength (0 : PParabolic.Space n) < R
        simpa [PParabolic.Analysis.spatialLength_eq_norm] using hR
      let E := (fun x : PParabolic.Space n => V (x,t)) '' PParabolic.euclideanBall (n := n) R
      have hE : E.Nonempty := ⟨V (0,t),⟨0,h0,rfl⟩⟩
      have hBdd : BddAbove E := by
        refine ⟨B t * M,?_⟩
        rintro y ⟨x,hx,rfl⟩
        exact (hpoint t htc x hx).2.trans
          (mul_le_mul_of_nonneg_left (hS x hx).2 hB0)
      have hnonneg : 0 ≤ sSup E :=
        (hpoint t htc 0 h0).1 |>.trans
          (le_csSup hBdd (show V (0,t) ∈ E from ⟨0,h0,rfl⟩))
      have hupper : sSup E ≤ B t * M := by
        apply csSup_le hE
        rintro y ⟨x,hx,rfl⟩
        exact (hpoint t htc x hx).2.trans
          (mul_le_mul_of_nonneg_left (hS x hx).2 hB0)
      simpa [F,G,ht] using ⟨hnonneg,hupper⟩
    · simp [F,G,ht]
  have hBM : Tendsto (fun t : ℝ => B t * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using hBlim.mul_const M
  have hGlim : Tendsto G atTop (𝓝 0) := by
    apply hBM.congr'
    filter_upwards [eventually_gt_atTop c₀] with t ht
    simp [G,ht]
  have hFlim : Tendsto F atTop (𝓝 0) := by
    exact squeeze_zero (fun t => (hFG t).1) (fun t => (hFG t).2) hGlim
  have hF_eq : F =ᶠ[atTop] fun t : ℝ =>
      sSup ((fun x : PParabolic.Space n => V (x,t)) '' PParabolic.euclideanBall (n := n) R) := by
    filter_upwards [eventually_gt_atTop c₀] with t ht
    simp [F,ht]
  exact hFlim.congr' hF_eq


/-- The statement that each bounded time window admits a finite-horizon energy
path whose interior slices agree with the given weak representative. -/
public def _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailFiniteHorizonEnergyData
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R c a : ℝ)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (f : PParabolic.Space n × ℝ → ℝ) : Prop :=
  ∀ (s T : ℝ) (_hcs : c < s) (hst : s < T),
    ∃ (u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
      (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) s T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hst u₀ (fun _ _ _ => 0) u ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        0 ≤ u₀ x ∧ u₀ x ≤ a) ∧
      (∀ᵐ t ∂volume.restrict (Ioo s T),
        ∀ ht : t ∈ Ioo s T,
          (fun x : PParabolic.Space n => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior u ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ))

/-- Assuming the original weak solution (`hf`), its bound (`hbound`), and the
finite-horizon energy paths (`hfinite`), the p>2 tail supremum tends to zero.
The torsion height is exactly `a/m`. -/
private theorem original_degenerate_tail_sup_tendsto_zero
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpDegenerate : 2 < p.val)
    (hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R R₁ c a : ℝ) (hR : 0 < R) (hRR₁ : R < R₁) (ha : 0 < a)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : PParabolic.IsWeakSolution p (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f)
    (hbound : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c),
      0 ≤ f y ∧ f y ≤ a)
    (hfinite : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailFiniteHorizonEnergyData hn p R c a hpEnergy f) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c)] f ∧
      Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => V (x,t)) ''
        PParabolic.euclideanBall (n := n) R)) atTop (𝓝 0) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi c
  let s₀ : ℝ := c + 1
  have hcs₀ : c < s₀ := by dsimp [s₀]; linarith
  have ha0 : 0 ≤ a := le_of_lt ha
  have habs : ∀ᵐ y ∂volume.restrict U, |f y| ≤ a := by
    filter_upwards [hbound] with y hy
    exact abs_le.mpr ⟨by linarith,hy.2⟩
  have hUopen : IsOpen U := by dsimp [U,D]; exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hreg := (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p
    (Or.inr hpDegenerate)).1 U hUopen f hf a ha0 habs
  obtain ⟨V,hVf,hVpar⟩ := hreg
  rcases hVpar with ⟨hVcont,_hVweak⟩
  let C : ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p
  let d : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m : ℝ := C * (R₁ ^ d - R ^ d)
  let M : ℝ := C * R₁ ^ d
  let A : ℝ := a / m
  let B : ℝ → ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M 1 A s₀
  let S : PParabolic.Space n → ℝ := PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R₁ 1
  have hC : 0 < C := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant_pos hn p
  have hR₁ : 0 < R₁ := lt_trans hR hRR₁
  have hd : 0 < d := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)
  have hgap : 0 < R₁ ^ d - R ^ d := by
    exact sub_pos.mpr (Real.rpow_lt_rpow hR.le hRR₁
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))
  have hm : 0 < m := by dsimp [m]; exact mul_pos hC hgap
  have hM : 0 < M := by dsimp [M]; exact mul_pos hC (Real.rpow_pos_of_pos hR₁ _)
  have hA : 0 < A := by dsimp [A]; exact div_pos ha hm
  have hBcont : Continuous B :=
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_continuous p M 1 A s₀ hpDegenerate hM (by norm_num) hA
  have hBlim : Tendsto B atTop (𝓝 0) :=
    tailDecayAmplitude_tendsto_zero p M 1 A s₀ hpDegenerate hM (by norm_num) hA
  have hBnonneg : ∀ᶠ t in atTop, 0 ≤ B t :=
    Eventually.of_forall fun t => (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_pos p M 1 A s₀ t
      hpDegenerate hM (by norm_num) hA).le
  have hSbound : ∀ x ∈ D, 0 ≤ S x ∧ S x ≤ M := by
    intro x hx
    have hprof : S x = C * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by
      simp [S,C,PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion,PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile,PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower]
    rw [hprof]
    have hbnds := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hRR₁ hx
    exact ⟨mul_nonneg hC.le (le_trans hgap.le hbnds.1), by
      dsimp [M]
      exact mul_le_mul_of_nonneg_left hbnds.2 hC.le⟩
  have hpoint : ∀ t : ℝ, s₀ < t → ∀ x ∈ D,
      0 ≤ V (x,t) ∧ V (x,t) ≤ B t * S x := by
    intro t ht x hx
    let T : ℝ := t+1
    have hT : s₀ < T := by dsimp [T]; linarith
    obtain ⟨u₀,u,hsrc,hu₀,hfslice⟩ := hfinite s₀ T hcs₀ hT
    have hcmpRaw := finite_horizon_degenerate_torsion_comparison_of_pos
      hn p hpDegenerate hpEnergy hR hRR₁ hT a ha u₀ u hsrc hu₀
    have hcmp : ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime s₀ T, ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D,
        u τ y ≤ B τ.val * S y := by
      simpa [D,C,d,m,M,A,B,S] using hcmpRaw
    have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D s₀ T 0
        (fun _ _ _ => (0 : ℝ)) := by
      refine ⟨⟨fun _ => measurable_const.nullMeasurable,
        Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
      exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
    have hclosed := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant
      hpEnergy hT hreaction hsrc hu₀ (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun _ => le_rfl)
    have hUT : D ×ˢ Ioo s₀ T ⊆ U := by
      intro y hy
      exact ⟨hy.1,hcs₀.trans hy.2.1⟩
    have hVfT : V =ᵐ[volume.restrict (D ×ˢ Ioo s₀ T)] f :=
      ae_mono (Measure.restrict_mono hUT le_rfl) hVf
    have hVfslice := ae_eq_on_open_product_slices D s₀ T V f hVfT
    have hAE : ∀ᵐ s ∂volume.restrict (Ioo s₀ T),
        ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (y,s) ∧ V (y,s) ≤ B s * S y := by
      filter_upwards [hVfslice,hfslice,ae_restrict_mem measurableSet_Ioo] with s hVf hfu hs
      let τ : PParabolic.FunctionSpaces.Evolution.Time s₀ T := ⟨s,hs.1,hs.2⟩
      have hbar := hcmp (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
      have hsign := hclosed (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
      filter_upwards [hVf,hfu hs,hbar,hsign] with y hVfy hfuy hbarY hsignY
      have heq : f (y,s) = u (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) y := by
        simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hfuy
      have hrep : V (y,s) = u (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) y := hVfy.trans heq
      rw [hrep]
      exact ⟨hsignY.1, by simpa only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hbarY⟩
    have hVcontT : ContinuousOn V (D ×ˢ Ioo s₀ T) :=
      hVcont.mono hUT
    have hfinitePoint := continuous_bound_of_ae_slicebounds
      (R := R) (b := s₀) (T := T) V B S hVcontT hBcont
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R₁ 1).continuous hAE
    let τ : PParabolic.FunctionSpaces.Evolution.Time s₀ T := ⟨t,ht,by dsimp [T]; linarith⟩
    exact hfinitePoint τ x hx
  have hdecay := ordinary_sup_tendsto_zero_of_pointwise_bound
    (n := n) (R := R) (c := s₀) (M := M) hR (by dsimp [M]; positivity)
    S hSbound B hBnonneg hBlim V hpoint
  exact ⟨V,hVcont,hVf,hdecay⟩


/-- Assuming the original weak solution (`hf`), its bound (`hbound`), and the
finite-horizon energy paths (`hfinite`), the p<2 representative is continuous
and its ordinary supremum vanishes after the source extinction time. -/
private theorem original_singular_tail_sup_tendsto_zero
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpSingular : p.val < 2)
    (R R₁ c a : ℝ) (hR : 0 < R) (hRR₁ : R < R₁) (ha : 0 ≤ a)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : PParabolic.IsWeakSolution p (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f)
    (hbound : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c),
      0 ≤ f y ∧ f y ≤ a)
    (hfinite : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailFiniteHorizonEnergyData hn p R c a
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) f) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c)] f ∧
      Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => V (x,t)) ''
        PParabolic.euclideanBall (n := n) R)) atTop (𝓝 0) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi c
  let s₀ : ℝ := c + 1
  have hcs₀ : c < s₀ := by dsimp [s₀]; linarith
  let hpEnergy := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  let Tpower : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let Mp : ℝ := R₁ ^ Tpower
  let gap : ℝ := Mp - R ^ Tpower
  let K : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p
  let A : ℝ := a / gap
  let B : ℝ → ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude hn p hpSingular R R₁ a s₀ hR hRR₁ ha
  let S : PParabolic.Space n → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁
  have hR₁ : 0 < R₁ := lt_trans hR hRR₁
  have hM : 0 < Mp := by dsimp [Mp]; exact Real.rpow_pos_of_pos hR₁ _
  have hk : 0 < K := by dsimp [K]; exact PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p
  have hgap : 0 < gap := by
    dsimp [gap,Mp,Tpower]
    exact sub_pos.mpr (Real.rpow_lt_rpow hR.le hRR₁
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))
  have hA : 0 ≤ A := by dsimp [A]; exact div_nonneg ha hgap.le
  have hBnonneg : ∀ᶠ t in atTop, 0 ≤ B t := by
    apply Eventually.of_forall
    intro t
    dsimp [B,PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude]
    exact PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_nonneg p hpSingular Mp K A hM hk hA s₀ t
  have hBeventually : ∀ᶠ t in atTop, B t = 0 := by
    let tExt : ℝ := s₀ + Mp * A ^ (2-p.val) / ((2-p.val)*K)
    have hzero (t : ℝ) (ht : tExt ≤ t) : B t = 0 := by
      have hz := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_zero_after p hpSingular Mp K A hM hk hA s₀ t
        (by dsimp [tExt] at ht; exact ht)
      simpa [B,PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude,Mp,K,A,gap,Tpower] using hz
    refine Filter.eventually_atTop.2 ⟨tExt,?_⟩
    intro t ht
    exact hzero t ht
  have hBlim : Tendsto B atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hBeventually] with t ht
    exact ht.symm
  have habs : ∀ᵐ y ∂volume.restrict U, |f y| ≤ a := by
    filter_upwards [hbound] with y hy
    exact abs_le.mpr ⟨by linarith,hy.2⟩
  have hUopen : IsOpen U := by dsimp [U,D]; exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hreg := (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p
    (Or.inl ⟨hpLow,hpSingular⟩)).1 U hUopen f hf a ha habs
  obtain ⟨V,hVf,hVpar⟩ := hreg
  rcases hVpar with ⟨hVcont,_hVweak⟩
  have hSbound : ∀ x ∈ D, 0 ≤ S x ∧ S x ≤ Mp := by
    intro x hx
    dsimp [S,Mp,Tpower]
    have hbnds := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hRR₁ hx
    exact ⟨le_trans (sub_nonneg.mpr (Real.rpow_le_rpow hR.le hRR₁.le
      (le_of_lt (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p))))) hbnds.1,
      hbnds.2⟩
  have hpoint : ∀ t : ℝ, s₀ < t → ∀ x ∈ D,
      0 ≤ V (x,t) ∧ V (x,t) ≤ B t * S x := by
    intro t ht x hx
    let T : ℝ := t+1
    have hT : s₀ < T := by dsimp [T]; linarith
    obtain ⟨u₀,u,hsrc,hu₀,hfslice⟩ := hfinite s₀ T hcs₀ hT
    have hcmpRaw := PParabolic.Elliptic.Internal.LocalEnergy.Singular.original_singular_torsion_comparison_arbitrary_radius
      hn p hpSingular hpEnergy R R₁ a s₀ T hR hRR₁ ha hT u₀ u hsrc hu₀
    have hcmp : ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime s₀ T, ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D,
        u τ y ≤ B τ.val * S y := by
      simpa [B,S,PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude] using hcmpRaw
    have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D s₀ T 0
        (fun _ _ _ => (0 : ℝ)) := by
      refine ⟨⟨fun _ => measurable_const.nullMeasurable,
        Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
      exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
    have hclosed := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant
      hpEnergy hT hreaction hsrc hu₀ (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun _ => le_rfl)
    have hUT : D ×ˢ Ioo s₀ T ⊆ U := by
      intro y hy
      exact ⟨hy.1,hcs₀.trans hy.2.1⟩
    have hVfT : V =ᵐ[volume.restrict (D ×ˢ Ioo s₀ T)] f :=
      ae_mono (Measure.restrict_mono hUT le_rfl) hVf
    have hVfslice := ae_eq_on_open_product_slices D s₀ T V f hVfT
    have hAE : ∀ᵐ s ∂volume.restrict (Ioo s₀ T),
        ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (y,s) ∧ V (y,s) ≤ B s * S y := by
      filter_upwards [hVfslice,hfslice,ae_restrict_mem measurableSet_Ioo] with s hVfy hfu hs
      let τ : PParabolic.FunctionSpaces.Evolution.Time s₀ T := ⟨s,hs.1,hs.2⟩
      have hbar := hcmp (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
      have hsign := hclosed (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
      filter_upwards [hVfy,hfu hs,hbar,hsign] with y hVfyY hfuY hbarY hsignY
      have heq : f (y,s) = u (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) y := by
        simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hfuY
      have hrep : V (y,s) = u (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) y := hVfyY.trans heq
      rw [hrep]
      exact ⟨hsignY.1, by simpa only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hbarY⟩
    have hVcontT : ContinuousOn V (D ×ˢ Ioo s₀ T) := hVcont.mono hUT
    have hfinitePoint := continuous_bound_of_ae_slicebounds
      (R := R) (b := s₀) (T := T) V B S hVcontT
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_continuous p hpSingular Mp K A hM hk hA s₀)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_contDiff_one (n := n) p R₁).continuous hAE
    let τ : PParabolic.FunctionSpaces.Evolution.Time s₀ T := ⟨t,ht,by dsimp [T]; linarith⟩
    exact hfinitePoint τ x hx
  have hdecay := ordinary_sup_tendsto_zero_of_pointwise_bound
    (n := n) (R := R) (c := s₀) (M := Mp) hR (Real.rpow_nonneg hR₁.le _)
    S hSbound B hBnonneg hBlim V hpoint
  exact ⟨V,hVcont,hVf,hdecay⟩


/-- Assuming the weak solution (`hf`) has zero upper bound (`hbound`), its
continuous representative vanishes and its tail supremum tends to zero. -/
private theorem original_degenerate_tail_sup_zero_of_zero_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpDegenerate : 2 < p.val)
    (R c : ℝ) (hR : 0 < R) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : PParabolic.IsWeakSolution p (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f)
    (hbound : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c),
      0 ≤ f y ∧ f y ≤ 0) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c)] f ∧
      Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => V (x,t)) ''
        PParabolic.euclideanBall (n := n) R)) atTop (𝓝 0) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi c
  have hzeroF : f =ᵐ[volume.restrict U] (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) := by
    filter_upwards [hbound] with y hy
    exact le_antisymm hy.2 hy.1
  have habs : ∀ᵐ y ∂volume.restrict U, |f y| ≤ 0 := by
    filter_upwards [hbound] with y hy
    exact abs_le.mpr ⟨by linarith,hy.2⟩
  have hUopen : IsOpen U := by dsimp [U,D]; exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hreg := (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p
    (Or.inr hpDegenerate)).1 U hUopen f hf 0 le_rfl habs
  obtain ⟨V,hVf,hVpar⟩ := hreg
  rcases hVpar with ⟨hVcont,_hVweak⟩
  have hVzero : V =ᵐ[volume.restrict U] (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) := hVf.trans hzeroF
  let T : ℝ := c+1
  have hT : c<T := by dsimp [T]; linarith
  have hUT : D ×ˢ Ioo c T ⊆ U := by
    intro y hy
    exact ⟨hy.1,hy.2.1⟩
  have hVzeroT : V =ᵐ[volume.restrict (D ×ˢ Ioo c T)]
      (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) :=
    ae_mono (Measure.restrict_mono hUT le_rfl) hVzero
  have hVslice := ae_eq_on_open_product_slices D c T V
    (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) hVzeroT
  have hAE : ∀ᵐ t ∂volume.restrict (Ioo c T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,t) ∧ V (x,t) ≤ (0 : ℝ) * (0 : ℝ) := by
    filter_upwards [hVslice] with t ht
    filter_upwards [ht] with x hx
    have hz : V (x,t) = 0 := hx
    exact ⟨by rw [hz], by rw [hz]; norm_num⟩
  have hVcontT : ContinuousOn V (D ×ˢ Ioo c T) := hVcont.mono hUT
  have hfinitePoint := continuous_bound_of_ae_slicebounds
    (R := R) (b := c) (T := T) V (fun _ => (0:ℝ)) (fun _ => (0:ℝ))
    hVcontT continuous_const continuous_const hAE
  have hpoint : ∀ t : ℝ, c<t → ∀ x ∈ D,
      0 ≤ V (x,t) ∧ V (x,t) ≤ (0:ℝ) * (0:ℝ) := by
    intro t ht x hx
    let Tt : ℝ := t+1
    have hTt : c<Tt := by dsimp [Tt]; linarith
    have hUTt : D ×ˢ Ioo c Tt ⊆ U := by
      intro y hy
      exact ⟨hy.1,hy.2.1⟩
    have hVcontTt : ContinuousOn V (D ×ˢ Ioo c Tt) := hVcont.mono hUTt
    have hVzeroTt : V =ᵐ[volume.restrict (D ×ˢ Ioo c Tt)]
        (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) :=
      ae_mono (Measure.restrict_mono hUTt le_rfl) hVzero
    have hVsliceTt := ae_eq_on_open_product_slices D c Tt V
      (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) hVzeroTt
    have hAEt : ∀ᵐ s ∂volume.restrict (Ioo c Tt),
        ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 ≤ V (y,s) ∧ V (y,s) ≤ (0:ℝ) * (0:ℝ) := by
      filter_upwards [hVsliceTt] with s hs
      filter_upwards [hs] with y hy
      have hz : V (y,s)=0 := hy
      exact ⟨by rw [hz],by rw [hz]; norm_num⟩
    have hpt := continuous_bound_of_ae_slicebounds (R := R) (b := c) (T := Tt)
      V (fun _ => (0:ℝ)) (fun _ => (0:ℝ)) hVcontTt continuous_const continuous_const hAEt
    let τ : PParabolic.FunctionSpaces.Evolution.Time c Tt := ⟨t,ht,by dsimp [Tt]; linarith⟩
    exact hpt τ x hx
  have hdecay := ordinary_sup_tendsto_zero_of_pointwise_bound
    (n := n) (R := R) (c := c) (M := (0:ℝ)) hR le_rfl (fun _ => (0:ℝ))
    (by intro x hx; exact ⟨le_rfl,le_rfl⟩) (fun _ => (0:ℝ))
    (Eventually.of_forall fun _ => le_rfl) tendsto_const_nhds V hpoint
  exact ⟨V,hVcont,hVf,hdecay⟩

/-- Assuming the weak solution (`hf`), its bound (`hbound`), and finite-horizon
energy paths (`hfinite`), the p>2 tail supremum tends to zero, including when
the amplitude is zero. -/
private theorem original_degenerate_tail_sup_tendsto_zero_all_amplitudes
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpDegenerate : 2 < p.val)
    (hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R R₁ c a : ℝ) (hR : 0 < R) (hRR₁ : R < R₁) (ha : 0 ≤ a)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : PParabolic.IsWeakSolution p (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f)
    (hbound : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c),
      0 ≤ f y ∧ f y ≤ a)
    (hfinite : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailFiniteHorizonEnergyData hn p R c a hpEnergy f) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c)] f ∧
      Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => V (x,t)) ''
        PParabolic.euclideanBall (n := n) R)) atTop (𝓝 0) := by
  by_cases ha0 : a = 0
  · subst a
    exact original_degenerate_tail_sup_zero_of_zero_bound hn p hpDegenerate R c hR f hf hbound
  · have haPos : 0 < a := by
      by_contra hnot
      exact ha0 (le_antisymm (le_of_not_gt hnot) ha)
    exact original_degenerate_tail_sup_tendsto_zero hn p hpDegenerate hpEnergy
      R R₁ c a hR hRR₁ haPos f hf hbound hfinite



private theorem memLp_timeWindowInclusion
    {b T a c : ℝ} (hba : b ≤ a) (hcT : c ≤ T)
    {X : Type*} [NormedAddCommGroup X] {r : ℝ≥0∞}
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : MemLp f r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
      f (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba hcT t)) r
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  let e := PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba hcT
  have hle : (PParabolic.FunctionSpaces.Evolution.timeMeasure a c).map e ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.map_timeWindowInclusion hba hcT]
    exact Measure.restrict_le_self
  exact (hf.mono_measure hle).comp_of_map
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hba hcT).measurable.aemeasurable

/-- Assuming `hsol` is a homogeneous zero-lateral evolution path, its
restriction to an interior closed window is a solution with the original path
slice as its new bottom value. -/
private theorem original_evolution_solution_restrict_window
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T a c : ℝ} (hbt : b < T) (hba : b ≤ a) (hac : a < c) (hcT : c ≤ T)
    (u₀ : PParabolic.FunctionSpaces.ValueLp D) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb hp hbt u₀ (fun _ _ _ => 0) u) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb hp hac
      (u (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hba hcT
        (PParabolic.FunctionSpaces.Evolution.initialTime hac))) (fun _ _ _ => 0)
      (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath u hba hcT) := by
  rcases hsol with ⟨_hinit,z,d,hw⟩
  let e := PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba hcT
  let qmp := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hba hcT
  let u' := PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath u hba hcT
  let z' : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb := fun t => z (e t)
  let d' : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb := fun t => d (e t)
  change (u' (PParabolic.FunctionSpaces.Evolution.initialTime hac) =
      u (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hba hcT
        (PParabolic.FunctionSpaces.Evolution.initialTime hac))) ∧
    ∃ z'' : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
    ∃ d'' : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hD hDb hp (fun _ _ _ => 0) u' z'' d''
  refine ⟨rfl, z', d', ?_⟩
  change MemLp z' p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
    MemLp d' (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z' t) = PParabolic.FunctionSpaces.Evolution.HPath.interior u' t) ∧
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb hp u' d' ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
      d' t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z' t).gradientLp x)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, (0 : ℝ) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x ∂PParabolic.FunctionSpaces.spatialMeasure D)
  refine ⟨memLp_timeWindowInclusion hba hcT hw.1,
    memLp_timeWindowInclusion hba hcT hw.2.1, qmp.ae hw.2.2.1, ?_, qmp.ae hw.2.2.2.2⟩
  intro v φ hφ hc hs
  have hs₂ : tsupport φ ⊆ Ioo b T := by
    intro t ht
    have h := hs ht
    exact ⟨lt_of_le_of_lt hba h.1, lt_of_lt_of_le h.2 hcT⟩
  have hts (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ht : t.val ∉ Ioo a c) :
      φ t.val = 0 ∧ deriv φ t.val = 0 := by
    have hnot : t.val ∉ tsupport φ := fun h => ht (hs h)
    exact ⟨Function.notMem_support.mp (fun h => hnot (subset_tsupport φ h)),
      Function.notMem_support.mp (fun h => hnot (support_deriv_subset h))⟩
  have hleft : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
      ((u.continuous.inner continuous_const).mul
        ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val))
  have hdv : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t v) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
      (hw.2.1.integrable (ENNReal.one_le_ofReal.mpr
        (Real.HolderConjugate.conjExponent p.one_lt).symm.lt.le))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hright : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t v * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hdv.mul_bdd (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun t => hC t.val
        ⟨t.property.1.le, t.property.2.le⟩)
  have hleftTransport :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u' t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val) (e t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = _
    have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.map_timeWindowInclusion hba hcT
    have hle : (PParabolic.FunctionSpaces.Evolution.timeMeasure a c).map e ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      rw [hm]
      exact Measure.restrict_le_self
    rw [← integral_map
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hba hcT).measurable.aemeasurable
      (hleft.aestronglyMeasurable.mono_measure hle), hm]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rcases hts t ht with ⟨_, hder⟩
    rw [hder, mul_zero]
  have hrightTransport :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d (e t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t v * φ t.val) (e t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = _
    have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.map_timeWindowInclusion hba hcT
    have hle : (PParabolic.FunctionSpaces.Evolution.timeMeasure a c).map e ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      rw [hm]
      exact Measure.restrict_le_self
    rw [← integral_map
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hba hcT).measurable.aemeasurable
      (hright.aestronglyMeasurable.mono_measure hle), hm]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rcases hts t ht with ⟨hφt, _⟩
    rw [hφt, mul_zero]
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hleftTransport
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      hw.2.2.2.1 v φ hφ hc hs₂
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d (e t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
      rw [hrightTransport]

/-- The statement that each time strictly after `c` has a bounded interior
energy trace and that the corresponding zero-lateral evolution paths agree with
the original solution on every finite horizon. No trace at `c` is required. -/
public def _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailEvolutionHorizonData
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R c a : ℝ)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (f : PParabolic.Space n × ℝ → ℝ) : Prop :=
  ∀ (b : ℝ), c < b →
    ∃ u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        0 ≤ u₀ x ∧ u₀ x ≤ a) ∧
      ∀ (T : ℝ) (hbT : b < T),
        ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hp hbT u₀ (fun _ _ _ => 0) u ∧
          (∀ᵐ t ∂volume.restrict (Ioo b T),
            ∀ ht : t ∈ Ioo b T,
              (fun x : PParabolic.Space n => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
                (PParabolic.FunctionSpaces.Evolution.HPath.interior u ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ))

/-- Assuming `h₁` and `h₂` are zero-reaction solutions with the same initial
value, restricting the longer solution gives the shorter closed H path. -/
private theorem OriginalTailEvolutionHorizonData.paths_eq_of_same_bottom
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R c T₁ T₂ : ℝ)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hct : c < T₁) (hT : T₁ ≤ T₂)
    (u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u₁ : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) c T₁)
    (u₂ : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) c T₂)
    (h₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hct u₀ (fun _ _ _ => 0) u₁)
    (h₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_of_lt_of_le hct hT) u₀
      (fun _ _ _ => 0) u₂) :
    u₂.restrictHorizon hT = u₁ := by
  let hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      (PParabolic.euclideanBall (n := n) R) c T₁ 0 (fun _ _ _ => (0 : ℝ)) := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
    exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
  have h₂short : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hct u₀ (fun _ _ _ => 0)
      (u₂.restrictHorizon hT) := by
    simpa using h₂.restrictHorizon hct hT
  exact PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hct hreaction h₂short h₁

/-- Assuming `hdata` supplies zero-lateral paths for each later horizon, this
constructs the energy path on any requested finite window by horizon
restriction. -/
theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailEvolutionHorizonData.toFiniteHorizonEnergyData
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R c a : ℝ)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hdata : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailEvolutionHorizonData hn p R c a hp f) :
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailFiniteHorizonEnergyData hn p R c a hp f := by
  intro s T hcs hst
  let b : ℝ := (c + s) / 2
  have hcb : c < b := by dsimp [b]; linarith
  have hbs : b < s := by dsimp [b]; linarith
  rcases hdata b hcb with ⟨u₀, hu₀, hsource⟩
  let Tlong : ℝ := T + 1
  have hbTlong : b < Tlong := by dsimp [Tlong]; linarith
  have hTle : T ≤ Tlong := by dsimp [Tlong]; linarith
  obtain ⟨uLong, hLong, hrawLong⟩ := hsource Tlong hbTlong
  let uC : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T :=
    uLong.restrictHorizon hTle
  have hbT : b < T := lt_trans hbs hst
  have hC : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbT u₀ (fun _ _ _ => 0) uC := by
    simpa [uC] using hLong.restrictHorizon hbT hTle
  have hrawC : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ ht : t ∈ Ioo b T,
        (fun x : PParabolic.Space n => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior uC ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ) := by
    have hInc : Ioo b T ⊆ Ioo b Tlong := by
      intro t ht
      exact ⟨ht.1, lt_of_lt_of_le ht.2 hTle⟩
    have hrawC' := ae_mono
      (Measure.restrict_mono hInc (by rfl : (volume : Measure ℝ) ≤ volume)) hrawLong
    filter_upwards [hrawC'] with t htRaw
    intro ht
    have htLong : t ∈ Ioo b Tlong := hInc ht
    let τ : PParabolic.FunctionSpaces.Evolution.Time b T := ⟨t, ht.1, ht.2⟩
    let τlong : PParabolic.FunctionSpaces.Evolution.Time b Tlong := ⟨t, htLong.1, htLong.2⟩
    have hτ : PParabolic.Existence.Evolution.horizonTimeInclusion hTle τ = τlong := by
      apply Subtype.ext
      rfl
    change (fun x : PParabolic.Space n => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
      (PParabolic.FunctionSpaces.Evolution.HPath.interior uLong (PParabolic.Existence.Evolution.horizonTimeInclusion hTle τ) : PParabolic.Space n → ℝ)
    rw [hτ]
    exact htRaw htLong
  let hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      (PParabolic.euclideanBall (n := n) R) b T 0 (fun _ _ _ => (0 : ℝ)) := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
    exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
  have hclosed := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant
    hp hbT hreaction hC hu₀ (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ => le_rfl)
  let tS : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨s, hbs.le, hst.le⟩
  let u₀S : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R) :=
    uC (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hbs.le le_rfl
      (PParabolic.FunctionSpaces.Evolution.initialTime hst))
  have htraceS : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ u₀S x ∧ u₀S x ≤ a := by
    have heq : PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hbs.le le_rfl
        (PParabolic.FunctionSpaces.Evolution.initialTime hst) = tS := by
      apply Subtype.ext
      rfl
    simpa [u₀S, heq] using hclosed tS
  let uST : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) s T :=
    PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath uC hbs.le le_rfl
  have hST : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hst u₀S (fun _ _ _ => 0) uST := by
    simpa [u₀S, uST] using Wiener.LocalEnergy.Degenerate.original_evolution_solution_restrict_window
      hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp hbT
      hbs.le hst le_rfl u₀ uC hC
  have hrawST : ∀ᵐ t ∂volume.restrict (Ioo s T),
      ∀ ht : t ∈ Ioo s T,
        (fun x : PParabolic.Space n => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior uST ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ) := by
    have hInc : Ioo s T ⊆ Ioo b T := by
      intro t ht
      exact ⟨hbs.trans ht.1, ht.2⟩
    have hrawST' := ae_mono
      (Measure.restrict_mono hInc (by rfl : (volume : Measure ℝ) ≤ volume)) hrawC
    filter_upwards [hrawST'] with t htRaw
    intro ht
    have htC : t ∈ Ioo b T := hInc ht
    have hEq := htRaw htC
    let τ : PParabolic.FunctionSpaces.Evolution.Time s T := ⟨t, ht.1, ht.2⟩
    let τC : PParabolic.FunctionSpaces.Evolution.Time b T := ⟨t, htC.1, htC.2⟩
    have hclosedEq : PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hbs.le le_rfl
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) = PParabolic.FunctionSpaces.Evolution.Time.toClosed τC := by
      apply Subtype.ext
      rfl
    have hpathEq : PParabolic.FunctionSpaces.Evolution.HPath.interior uST τ = PParabolic.FunctionSpaces.Evolution.HPath.interior uC τC := by
      change uC (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hbs.le le_rfl
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) = uC (PParabolic.FunctionSpaces.Evolution.Time.toClosed τC)
      rw [hclosedEq]
    have hpathFunEq : (PParabolic.FunctionSpaces.Evolution.HPath.interior uST τ : PParabolic.Space n → ℝ) =
        PParabolic.FunctionSpaces.Evolution.HPath.interior uC τC :=
      congrArg (fun v : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R) =>
        (v : PParabolic.Space n → ℝ)) hpathEq
    exact hEq.trans (Filter.EventuallyEq.of_eq hpathFunEq.symm)
  exact ⟨u₀S, uST, hST, htraceS, hrawST⟩

/-- Assuming the weak solution (`hf`), its bound (`hbound`), and the finite-
horizon evolution family (`hdata`), the p>2 tail supremum tends to zero. -/
theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.original_degenerate_tail_sup_tendsto_zero_from_evolution_horizons
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpDegenerate : 2 < p.val)
    (hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R R₁ c a : ℝ) (hR : 0 < R) (hRR₁ : R < R₁) (ha : 0 ≤ a)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : PParabolic.IsWeakSolution p (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f)
    (hbound : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c),
      0 ≤ f y ∧ f y ≤ a)
    (hdata : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailEvolutionHorizonData hn p R c a hpEnergy f) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c)] f ∧
      Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => V (x,t)) ''
        PParabolic.euclideanBall (n := n) R)) atTop (𝓝 0) := by
  exact Wiener.LocalEnergy.Degenerate.original_degenerate_tail_sup_tendsto_zero_all_amplitudes hn p hpDegenerate
    hpEnergy R R₁ c a hR hRR₁ ha f hf hbound
    (hdata.toFiniteHorizonEnergyData hn p R c a hpEnergy f)

/-- Assuming the weak solution (`hf`), its bound (`hbound`), and the finite-
horizon evolution family (`hdata`), the p<2 tail supremum tends to zero. -/
theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.original_singular_tail_sup_tendsto_zero_from_evolution_horizons
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpSingular : p.val < 2)
    (R R₁ c a : ℝ) (hR : 0 < R) (hRR₁ : R < R₁) (ha : 0 ≤ a)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : PParabolic.IsWeakSolution p (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f)
    (hbound : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c),
      0 ≤ f y ∧ f y ≤ a)
    (hdata : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailEvolutionHorizonData hn p R c a
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) f) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c)] f ∧
      Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => V (x,t)) ''
        PParabolic.euclideanBall (n := n) R)) atTop (𝓝 0) := by
  exact Wiener.LocalEnergy.Degenerate.original_singular_tail_sup_tendsto_zero hn p hpLow hpSingular R R₁ c a
    hR hRR₁ ha f hf hbound
    (hdata.toFiniteHorizonEnergyData hn p R c a
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) f)

end Wiener.LocalEnergy.Degenerate

end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Degenerate
open Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Trace

/-- The predicate stating that `f` has bounded zero-lateral data on the original
ball cylinder, including zero-trace Sobolev profiles, raw energy, and slice
identifications on every finite horizon. It requires no H path, initial trace,
or evolution equation. -/
public def _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R c a : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) : Prop :=
  ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f G ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c),
      (∫ y in PParabolic.euclideanBall (n := n) R ×ˢ Ioi c,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ y) = 0) ∧
    (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c),
      0 ≤ f y ∧ f y ≤ a) ∧
    ∀ (b : ℝ), c < b → ∀ (T : ℝ), b < T →
      ∃ z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R),
        MemLp z p.q (volume.restrict (Ioo b T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo b T),
          (z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
            (fun x => f (x,t)) ∧
          ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
            (fun x => G (x,t))) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (n := n) R) b T f G

private theorem tail_local_weak_of_open_data
    {n : ℕ} (p : PParabolic.Exponent) (R c b T : ℝ) (hcb : c < b)
    (f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f)
    (hgrad : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f G)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c),
      (∫ y in PParabolic.euclideanBall (n := n) R ×ˢ Ioi c,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ y) = 0) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall (n := n) R) b T f G := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi c
  have hCU : PParabolic.spaceTimeCylinder D b T ⊆ U := by
    intro y hy
    exact ⟨hy.1, lt_trans hcb hy.2.1⟩
  have hmeas : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) :=
    PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict D b T
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hmeas]
    exact hlocal.1.mono_measure (Measure.restrict_mono hCU le_rfl)
  · rw [hmeas]
    exact hgrad.1.mono_measure (Measure.restrict_mono hCU le_rfl)
  · intro E hE hEcompact hED a d hba had hdT
    have hclosed : closure (PParabolic.spaceTimeCylinder E a d) = closure E ×ˢ Icc a d := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo had.ne]
    have hcyl : IsCompact (closure (PParabolic.spaceTimeCylinder E a d)) := by
      rw [hclosed]
      exact hEcompact.prod isCompact_Icc
    have hsub : closure (PParabolic.spaceTimeCylinder E a d) ⊆ U := by
      rw [hclosed]
      intro y hy
      exact ⟨hED hy.1,
        lt_trans hcb (lt_of_lt_of_le hba hy.2.1)⟩
    exact hgrad.2 E hE a d had hcyl hsub
  · intro φ
    let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨φ.val, φ.property.1, φ.property.2.1,
        fun y hy => hCU (φ.property.2.2 hy)⟩
    have hAmbient :
        (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G (φ : PParabolic.Space n × ℝ → ℝ) y) =
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G (φ : PParabolic.Space n × ℝ → ℝ) y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p f G φ
        (fun hs => hy (hCU (φ.property.2.2 hs)))
    calc
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G (φ : PParabolic.Space n × ℝ → ℝ) y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G (φ : PParabolic.Space n × ℝ → ℝ) y := by
            exact PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p f G φ.property.2.2
      _ = ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G (φ : PParabolic.Space n × ℝ → ℝ) y := hAmbient.symm
      _ = 0 := by simpa [U, ψ] using heq ψ


private theorem tail_bound_on_horizon
    {n : ℕ} (R c a b T : ℝ) (hcb : c < b)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∀ᵐ y ∂volume.restrict
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c), 0 ≤ f y ∧ f y ≤ a) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T,
      0 ≤ f y ∧ f y ≤ a := by
  rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
  exact ae_mono (Measure.restrict_mono (by
    intro y hy
    exact ⟨hy.1, lt_trans hcb hy.2.1⟩) le_rfl) hbound

private theorem tail_bound_nonneg
    {n : ℕ} (R c a : ℝ) (hR : 0 < R) (f : PParabolic.Space n × ℝ → ℝ)
    (hbound : ∀ᵐ y ∂volume.restrict
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c), 0 ≤ f y ∧ f y ≤ a) : 0 ≤ a := by
  by_contra hna
  have han : a < 0 := lt_of_not_ge hna
  let b : ℝ := c + 1
  let T : ℝ := c + 2
  have hcb : c < b := by dsimp [b]; linarith
  have hbt : b < T := by dsimp [b, T]; linarith
  have hlocal := tail_bound_on_horizon R c a b T hcb f hbound
  have hfalse : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T, False := by
    filter_upwards [hlocal] with y hy
    linarith
  have hzero : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b T univ = 0 := by
    simpa using (ae_iff.mp hfalse)
  have hpos := PParabolic.Regularity.LocalEnergy.Moser.ball_cylinderMeasure_univ_pos (n := n) hR hbt
  exact (ne_of_gt hpos) hzero

/-- Assuming the original zero-lateral data (`hsource`), each source horizon has
a bounded initial trace, a homogeneous evolution solution, and the original raw
slices. -/
private theorem buildOriginalTailEvolutionHorizon
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R c a : ℝ)
    (hR : 0 < R)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hsource : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData hn p R c a f)
    (b T : ℝ) (hcb : c < b) (hbt : b < T) :
    ∃ u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R),
      ∃ path : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt u₀ (fun _ _ _ => 0) path ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          0 ≤ u₀ x ∧ u₀ x ≤ a) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
            (fun x => f (x,t.val))) := by
  rcases hsource with ⟨G, hlocal, hgrad, heq, hbound, hprofiles⟩
  have ha : 0 ≤ a := tail_bound_nonneg R c a hR f hbound
  have hlocalWeak := tail_local_weak_of_open_data p R c b T hcb f G hlocal hgrad heq
  rcases hprofiles b hcb T hbt with
    ⟨z, hz, hslice, henergy⟩
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let zT : PParabolic.FunctionSpaces.Evolution.Time b (T) → PParabolic.FunctionSpaces.DirichletSpace hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) := fun t => z t.val
  have hzT : MemLp zT p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hz
  have hsliceT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T),
      (zT t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => f (x,t.val)) ∧
      ((zT t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t.val)) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp hslice
  have hboundC : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b (T),
      0 ≤ f y ∧ f y ≤ a := by
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    exact ae_mono (Measure.restrict_mono (by
      intro y hy
      exact ⟨hy.1, lt_trans hcb hy.2.1⟩) le_rfl) hbound
  have hHstrong : AEStronglyMeasurable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b (T) => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (zT t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T)) :=
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).continuous.comp_aestronglyMeasurable
      hzT.aestronglyMeasurable
  have hHbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (zT t) x| ≤ a := by
    have hboundT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ f (x,t.val) ∧ f (x,t.val) ≤ a :=
      (ae_restrict_iff_subtype measurableSet_Ioo).mp
        (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hboundC)
    filter_upwards [hboundT, hsliceT] with t ht hs
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (zT t), hs.1, ht] with x hx hzx hfx
    rw [hx, hzx]
    exact abs_le.mpr ⟨by linarith, hfx.2⟩
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  have hH : MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b (T) => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (zT t)) ∞
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T)) := by
    apply MemLp.of_bound hHstrong
      (measureUnivNNReal (PParabolic.FunctionSpaces.spatialMeasure D) ^ (2 : ℝ≥0∞).toReal⁻¹ * a)
    filter_upwards [hHbound] with t ht
    apply Lp.norm_le_of_ae_bound (by positivity)
    exact ht
  have hGspace : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (T) =>
      G (y.1,y.2.val)) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b (T)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime henergy.gradient_memLp
  have hfluxMem := PParabolic.Equation.Internal.memLp_pFlux p hGspace
  let F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b (T)) :=
    hfluxMem.toLp (fun y => PParabolic.Equation.pFlux p (G (y.1,y.2.val)))
  have hFslice : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      F (x,t) = PParabolic.Equation.pFlux p (G (x,t.val)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfluxMem.coeFn_toLp
  obtain ⟨AF, AR, _, _, hmaps⟩ :=
    PParabolic.Equation.Internal.Evolution.exists_spaceTimeDensityToDual
      (hn := hn) (p := p) (ho := PParabolic.Analysis.isOpen_euclideanBall R)
      (hb := PParabolic.Analysis.isBounded_euclideanBall R) (b := b) (T := T)
  have hAFslice : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T),
      ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R),
        AF F t v = ∫ x, inner ℝ (F (x,t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [(hmaps F 0).2] with t ht
    intro v
    exact (ht v).2.2.1
  let d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) := fun t => -(AF F t)
  have hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change MemLp (fun t => -(AF F t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    exact (Lp.memLp (AF F)).neg
  have hweakSmooth :
      ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R)) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo b (T) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T),
          inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (zT t))
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T), d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.weakIdentity_of_supportedSmooth hp hH hd
    intro ψ hψ hcψ hsψ φ hφ hcφ hsφ
    let v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) :=
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ
    have hprod := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_identity (PParabolic.Analysis.isBounded_euclideanBall R)
      hlocalWeak henergy ψ hψ hcψ hsψ φ hφ hcφ hsφ
    have hleft :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T),
          inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (zT t))
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T)) =
        ∫ t in Ioo b (T),
          (∫ x, f (x,t) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
      apply integral_congr_ae
      filter_upwards [hsliceT] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (zT t), ht.1,
        PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp v,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ] with x hx hzx hvx hψx
      change v.scalarLp x = ψ x at hψx
      rw [hx, hzx, hvx, hψx]
      simp only [Real.inner_apply]
    have hright :
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t in Ioo b T,
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
      calc
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
            ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, AF F t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
              have hfun : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t v * φ t.val) =
                  (fun t => -(AF F t v * φ t.val)) := by
                funext t
                simp [d, mul_comm]
              rw [hfun, integral_neg]
              simp
        _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
            (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
              apply integral_congr_ae
              filter_upwards [hAFslice, hFslice] with t hAF hFt
              rw [hAF v]
              congr 1
              apply integral_congr_ae
              filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_gradient_ae ψ hψ hcψ hsψ, hFt]
                with x hψx hFx
              change v.gradientLp x = PParabolic.FunctionSpaces.smoothSpatialGradient ψ x at hψx
              rw [hFx, hψx]
    exact hleft.trans (hprod.trans hright.symm)
  obtain ⟨path, ⟨hpathAE, _, hpathDerivative, _⟩, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp hbt hzT hd hH hweakSmooth
  have hsourceSlice : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T),
      (path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => f (x,t.val)) := by
    filter_upwards [hpathAE, hsliceT] with t ht hs
    exact ((Filter.EventuallyEq.of_eq
      (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp D => (v : PParabolic.Space n → ℝ)) ht)).symm.trans
      (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (zT t))).trans hs.1
  have hEvolutionEquation : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T),
      ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R),
        d t v +
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zT t).gradientLp x))
            (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
    filter_upwards [hAFslice, hFslice, hsliceT] with t hAF hFt hs
    intro v
    have hflux :
        (fun x => inner ℝ (F (x,t)) (v.gradientLp x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => inner ℝ (PParabolic.Equation.pFlux p ((zT t).gradientLp x))
            (v.gradientLp x)) := by
      filter_upwards [hFt, hs.2] with x hFx hGx
      rw [hFx, hGx]
    have hi := integral_congr_ae hflux
    change -(AF F t v) +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zT t).gradientLp x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0
    rw [hAF v, hi]
    ring
  let u₀ : PParabolic.FunctionSpaces.ValueLp D := path (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
  have hpathBoundRaw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (1 : ℝ) * f (x,t.val)) := by
    filter_upwards [hsourceSlice] with t ht
    filter_upwards [ht] with x hx
    simpa using hx
  have hzeroTraceRange : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ path t x ∧ path t x ≤ a := by
    exact PParabolic.Existence.Internal.LocalEnergy.Weak.Trace.interval_of_raw hbt (PParabolic.Analysis.isBounded_euclideanBall R) path
      (V := f) (q := fun _ => (1 : ℝ)) (M := a) hpathBoundRaw
      (fun _ => by norm_num) (fun _ => by norm_num) hboundC
  have hu₀ : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u₀ x ∧ u₀ x ≤ a := by
    simpa [u₀] using hzeroTraceRange (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
  have hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt u₀ (fun _ _ _ => 0) path := by
    refine ⟨rfl, zT, d, ⟨hzT, hd, hpathAE, hpathDerivative, ?_⟩⟩
    filter_upwards [hEvolutionEquation] with t ht
    intro v
    simpa using ht v
  exact ⟨u₀, path, hsol, hu₀, hsourceSlice⟩


private theorem tail_raw_on_original_time
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) {f : PParabolic.Space n × ℝ → ℝ}
    (hraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t.val)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ ht : t ∈ Ioo b T,
        (fun x : PParabolic.Space n => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (P.interior ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ) := by
  have hreal : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ ht : t ∈ Ioo b T,
        (P.interior ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => f (x,t) := by
    apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
    filter_upwards [hraw] with t ht
    intro ht'
    exact ht
  filter_upwards [hreal] with t ht htime
  exact (ht htime).symm

/-- Assuming the original zero-lateral data (`hsource`), the evolution paths on
all horizons share a common bottom trace. -/
public theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData.toEvolutionHorizonData
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R c a : ℝ)
    (hR : 0 < R)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hsource : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData hn p R c a f) :
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailEvolutionHorizonData hn p R c a hp f := by
  intro b hcb
  let T₀ : ℝ := b + 1
  have hbT₀ : b < T₀ := by dsimp [T₀]; linarith
  obtain ⟨u₀, path₀, hsol₀, hu₀, hraw₀⟩ :=
    Wiener.LocalEnergy.Degenerate.buildOriginalTailEvolutionHorizon hn p R c a hR hp f hsource b T₀ hcb hbT₀
  refine ⟨u₀, hu₀, ?_⟩
  intro T hbt
  obtain ⟨uT, pathT, hsolT, _, hrawT⟩ :=
    Wiener.LocalEnergy.Degenerate.buildOriginalTailEvolutionHorizon hn p R c a hR hp f hsource b T hcb hbt
  have hrawTsource := Wiener.LocalEnergy.Degenerate.tail_raw_on_original_time pathT hrawT
  by_cases hT₀T : T₀ ≤ T
  · have hpaths := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictPath_eq_of_raw (D := PParabolic.euclideanBall (n := n) R)
      (a := b) (c := T₀) (b := b) (T := T)
      hbT₀ le_rfl hT₀T pathT path₀ hrawT hraw₀
    have hclosed : PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion (le_rfl : b ≤ b) hT₀T
        (PParabolic.FunctionSpaces.Evolution.initialTime hbT₀) = PParabolic.FunctionSpaces.Evolution.initialTime hbt := by
      apply Subtype.ext
      rfl
    have hbottom : uT = u₀ := by
      calc
        uT = pathT (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := hsolT.1.symm
        _ = PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath pathT (le_rfl : b ≤ b) hT₀T
              (PParabolic.FunctionSpaces.Evolution.initialTime hbT₀) := by
                change pathT (PParabolic.FunctionSpaces.Evolution.initialTime hbt) =
                  pathT (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion (le_rfl : b ≤ b) hT₀T
                    (PParabolic.FunctionSpaces.Evolution.initialTime hbT₀))
                exact congrArg pathT hclosed.symm
        _ = path₀ (PParabolic.FunctionSpaces.Evolution.initialTime hbT₀) := congrArg
              (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T₀ => P (PParabolic.FunctionSpaces.Evolution.initialTime hbT₀)) hpaths
        _ = u₀ := hsol₀.1
    have hsolT' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt u₀ (fun _ _ _ => 0) pathT := by
      rcases hsolT with ⟨hinit, z, d, hw⟩
      exact ⟨hinit.trans hbottom, z, d, hw⟩
    exact ⟨pathT, hsolT', hrawTsource⟩
  · have hTT₀ : T ≤ T₀ := le_of_not_ge hT₀T
    have hpaths := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictPath_eq_of_raw (D := PParabolic.euclideanBall (n := n) R)
      (a := b) (c := T) (b := b) (T := T₀)
      hbt le_rfl hTT₀ path₀ pathT hraw₀ hrawT
    have hclosed : PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion (le_rfl : b ≤ b) hTT₀
        (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = PParabolic.FunctionSpaces.Evolution.initialTime hbT₀ := by
      apply Subtype.ext
      rfl
    have hbottom : uT = u₀ := by
      calc
        uT = pathT (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := hsolT.1.symm
        _ = PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath path₀ (le_rfl : b ≤ b) hTT₀
              (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := by
                exact (congrArg (fun P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T =>
                  P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) hpaths).symm
        _ = path₀ (PParabolic.FunctionSpaces.Evolution.initialTime hbT₀) := by
                change path₀ (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion (le_rfl : b ≤ b) hTT₀
                  (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = path₀ (PParabolic.FunctionSpaces.Evolution.initialTime hbT₀)
                exact congrArg path₀ hclosed
        _ = u₀ := hsol₀.1
    have hsolT' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt u₀ (fun _ _ _ => 0) pathT := by
      rcases hsolT with ⟨hinit, z, d, hw⟩
      exact ⟨hinit.trans hbottom, z, d, hw⟩
    exact ⟨pathT, hsolT', hrawTsource⟩


/-- Assuming the original zero-lateral data (`hsource`), the p>2 representative
has uniformly vanishing tail supremum. The hypotheses provide the weak solution
and energy trace without requiring an evolution path as input. -/
public theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.original_degenerate_tail_sup_tendsto_zero_from_zero_lateral_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpDegenerate : 2 < p.val)
    (R c a : ℝ) (hR : 0 < R)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hsource : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData hn p R c a f) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c)] f ∧
      Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => V (x,t)) ''
        PParabolic.euclideanBall (n := n) R)) atTop (𝓝 0) := by
  have hcrit : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2
    nlinarith
  have hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    lt_trans hcrit hpDegenerate
  have hdata := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData.toEvolutionHorizonData
    hn p R c a hR hpEnergy f hsource
  rcases hsource with ⟨G, hlocal, hgrad, heq, hbound, _hprofiles⟩
  let hweak : PParabolic.IsWeakSolution p (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f :=
    ⟨hlocal, G, hgrad, heq⟩
  have ha : 0 ≤ a := Wiener.LocalEnergy.Degenerate.tail_bound_nonneg R c a hR f hbound
  have hRR₁ : R < R + 1 := by linarith
  exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.original_degenerate_tail_sup_tendsto_zero_from_evolution_horizons
    hn p hpDegenerate hpEnergy R (R + 1) c a hR hRR₁ ha f hweak hbound hdata

/-- Assuming the original zero-lateral data (`hsource`), the 1<p<2
representative has uniformly vanishing tail supremum. The hypotheses provide
the weak solution and energy trace without requiring an evolution path as input. -/
public theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.original_singular_tail_sup_tendsto_zero_from_zero_lateral_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpSingular : p.val < 2)
    (R c a : ℝ) (hR : 0 < R)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hsource : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData hn p R c a f) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) ∧
      V =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c)] f ∧
      Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => V (x,t)) ''
        PParabolic.euclideanBall (n := n) R)) atTop (𝓝 0) := by
  have hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
  have hdata := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData.toEvolutionHorizonData
    hn p R c a hR hpEnergy f hsource
  rcases hsource with ⟨G, hlocal, hgrad, heq, hbound, _hprofiles⟩
  let hweak : PParabolic.IsWeakSolution p (PParabolic.euclideanBall (n := n) R ×ˢ Ioi c) f :=
    ⟨hlocal, G, hgrad, heq⟩
  have ha : 0 ≤ a := Wiener.LocalEnergy.Degenerate.tail_bound_nonneg R c a hR f hbound
  have hRR₁ : R < R + 1 := by linarith
  exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.original_singular_tail_sup_tendsto_zero_from_evolution_horizons
    hn p hpLow hpSingular R (R + 1) c a hR hRR₁ ha f hweak hbound hdata

end Wiener.LocalEnergy.Degenerate
end
