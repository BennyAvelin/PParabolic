/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Supporting estimates for the Dirichlet evolution energy bound. -/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EulerSupport
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.DerivativeWeak
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.AffineWeak
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointAdapter
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointFamily
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.FamilyBound
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.SolutionUnique
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakLimits
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.WeakPayload
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Endpoint
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Unique
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.SourceBound
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.UniqueSource
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Integrable
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyNode
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.GraphDerivative
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
open MeasureTheory Filter Set Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentGraphAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentGraphSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentDualAdd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentDualSpace {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentExponentLower (p : PParabolic.Exponent) : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentDualLower (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentTimeGraphAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedAddCommGroup (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) ⟨p.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentTimeGraphSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedSpace ℝ (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ((inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))) ℝ inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentTimeDualAdd {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedAddCommGroup (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD))
    inferInstance p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentDualAdd p hD) ⟨p.dual.q_one_lt.le⟩
local instance (priority := 10000) _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentTimeDualSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) :
    NormedSpace ℝ (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :=
  @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (StrongDual ℝ (PParabolic.MixedGraph p hD)) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentDualAdd p hD) ℝ inferInstance
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ParentDualSpace p hD) ⟨p.dual.q_one_lt.le⟩

theorem _root_.PParabolic.existsUnique_cauchyDirichlet_energySolution :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (q : PParabolic.Exponent) (E : Set (PParabolic.Space m))
      (hE : IsOpen E) (hEb : Bornology.IsBounded E) (c K : ℝ) (hK : 0 < K)
      (L : PParabolic.Existence.Replacement.SmoothLifting E c (c + K)),
      ∃ R : PParabolic.BoxUnionEnergySolution q hE hEb hK L,
        ∀ R' : PParabolic.BoxUnionEnergySolution q hE hEb hK L,
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c (c + K), R'.path t = R.path t := by
  intro m hm q E hE hEb c K hK L
  have hab : c < c + K := by linarith
  obtain ⟨_, _, _, _, u, d, _, W, hu, hd, _, hweak, hend, hclaims⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_source hm q hE hEb hab L
  have hderiv : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative q hE W d :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_derivative_of_rep q hE u d W hend.1 hweak.2.2.2.2.1
  have heq : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2LiftedWeakEquation q hE L u d := by
    refine ⟨hu, hd, ?_⟩
    intro v hv
    have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time q hd hv
    obtain ⟨hf, ht, he⟩ := hclaims.2.2.2.2.2 v hv
    have hforce (t : PParabolic.FunctionSpaces.Evolution.Time c (c + K)) : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing q L t (v t) =
        ∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative L t x * (v t).val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure E := by
      unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing
      apply integral_congr_ae
      filter_upwards [(v t).property] with x hx
      change PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative L t x * (v t).val.snd x = _
      rw [hx]
    have hflux (t : PParabolic.FunctionSpaces.Evolution.Time c (c + K)) : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing q L u t (v t) =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux q (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient L t x + (u t).val.fst.val.snd x))
          ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure E := by
      unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient
      apply integral_congr_ae
      filter_upwards [] with x
      rw [add_comm]
      rfl
    refine ⟨hi, ?_, ?_, ?_⟩
    · simp_rw [hflux]
      exact hf
    · simp_rw [hforce]
      exact ht
    · simp_rw [hflux, hforce]
      exact he
  exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_energy_solution_compose hm q hE hEb c K hK L u d W hu hd hend.1 hderiv heq hend.2.1

end Wiener.Resolutivity.Dirichlet
end
