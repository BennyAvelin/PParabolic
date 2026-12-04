/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Supersolutions.Classes
public import PParabolic.Supersolutions.Majorants
import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import Mathlib.Tactic
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich
import PParabolic.Obstacle.Resolutivity.Dirichlet.BarrierSandwich.NeighborhoodGraphEnergy
import PParabolic.Dirichlet.BoxUnion.BarrierSandwich.LiftBound
import PParabolic.Comparison.Energy.BoxUnion.OrderedLiftComparison
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates
import PParabolic.Analysis.Euclidean
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Resolutivity.Dirichlet.InteriorContinuityOfRepresentatives
import PParabolic.Regularity.Continuity.IntrinsicOscillationContraction
import PParabolic.Obstacle.Shifted.SourceGraphLattice
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.NodeDifference
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open Wiener.LocalEnergy.Weak Wiener.Resolutivity.Dirichlet
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Dirichlet

private theorem rn163_ae_cylinder_of_sections {n : ℕ} {D : Set (PParabolic.Space n)}
    {p : PParabolic.Exponent} {a T : ℝ} (f g : PParabolic.Space n × ℝ → ℝ)
    {Gf Gg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hf : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a T f Gf) (hg : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a T g Gg)
    (hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      (fun x => f (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => g (x,t.val))) :
    f =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a T] g := by
  classical
  let ft : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a T → ℝ := fun y => f (y.1,y.2.val)
  let gt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a T → ℝ := fun y => g (y.1,y.2.val)
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a T
  have hfm : AEStronglyMeasurable ft μ := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hf.value_memLp).aestronglyMeasurable
  have hgm : AEStronglyMeasurable gt μ := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hg.value_memLp).aestronglyMeasurable
  let F := hfm.mk ft
  let G := hgm.mk gt
  have hFsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      f (x,t.val) = F (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfm.ae_eq_mk
  have hGsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      g (x,t.val) = G (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hgm.ae_eq_mk
  have hFGsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      F (x,t) = G (x,t) := by
    filter_upwards [hsec,hFsec,hGsec] with t hfg hfT hgT
    filter_upwards [hfg,hfT,hgT] with x hfgx hfTx hgTx
    rw [← hfTx, ← hgTx]
    exact hfgx
  have hmeas : MeasurableSet {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a T | F y = G y} :=
    measurableSet_eq_fun hfm.measurable_mk hgm.measurable_mk
  have hFG : ∀ᵐ y ∂μ, F y = G y :=
    (Measure.ae_prod_iff_ae_ae hmeas).2
      ((Measure.ae_ae_comm hmeas).2 hFGsec)
  have hraw : ∀ᵐ y ∂μ, ft y = gt y := by
    filter_upwards [hFG,hfm.ae_eq_mk,hgm.ae_eq_mk] with y hEq hfEq hgEq
    rw [hfEq,hgEq]
    exact hEq
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff).mp hraw

private theorem rn163_continuous_paste {X : Type*} [PseudoMetricSpace X]
    {K U : Set X} (hU : IsOpen U) (f g q : X → ℝ)
    (hqU : ∀ x ∈ U, q x = g x) (hqOut : ∀ x ∉ U, q x = f x)
    (hf : ContinuousOn f K) (hg : ContinuousOn g U)
    (hboundary : ∀ x, x ∈ K → x ∉ U → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y, y ∈ K → y ∈ U → dist y x < δ →
        |g y - f x| < ε) :
    ContinuousOn q K := by
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  by_cases hxu : x ∈ U
  · intro ε hε
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxu)
    obtain ⟨s,hs,hgxs⟩ :=
      (Metric.continuousWithinAt_iff.mp (hg x hxu)) ε hε
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro y hy hyd
    have hyU : y ∈ U := hball (Metric.mem_ball.mpr (lt_of_lt_of_le hyd (min_le_left _ _)))
    rw [hqU y hyU, hqU x hxu]
    exact hgxs hyU (lt_of_lt_of_le hyd (min_le_right _ _))
  · intro ε hε
    obtain ⟨r,hr,hbd⟩ := hboundary x hx hxu ε hε
    obtain ⟨s,hs,hfx⟩ :=
      (Metric.continuousWithinAt_iff.mp (hf x hx)) ε hε
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro y hy hyd
    by_cases hyU : y ∈ U
    · rw [hqU y hyU, hqOut x hxu]
      have h := hbd y hy hyU (lt_of_lt_of_le hyd (min_le_left _ _))
      simpa only [Real.dist_eq] using h
    · rw [hqOut y hyU, hqOut x hxu]
      exact hfx hy (lt_of_lt_of_le hyd (min_le_right _ _))

private theorem rn163_boundary_from_closed_not_open {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) {a b c : ℝ} (hbc : b < c)
    (z : PParabolic.Space n × ℝ)
    (hz : z ∈ closure D ×ˢ Icc a b)
    (hnot : z ∉ D ×ˢ Ioo a c) :
    z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b) := by
  rcases z with ⟨x,t⟩
  rcases hz with ⟨hx,hta,htb⟩
  have hnot' : ¬ (x ∈ D ∧ a < t ∧ t < c) := by
    intro ht
    exact hnot ht
  by_cases hxD : x ∈ D
  · by_cases htaeq : t = a
    · exact Or.inl ⟨hx,htaeq⟩
    · have hat : a < t := lt_of_le_of_ne hta (Ne.symm htaeq)
      exact False.elim (hnot' ⟨hxD,hat,lt_of_le_of_lt htb hbc⟩)
  · have hxFrontier : x ∈ frontier D := by
      change x ∈ closure D ∧ x ∉ interior D
      exact ⟨hx,fun hi => hxD (hD.interior_eq ▸ hi)⟩
    exact Or.inr ⟨hxFrontier,hta,htb⟩

private theorem rn163_restrict_weakSolution_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hVU : V ⊆ U) (hu : PParabolic.IsWeakSolution p U u) : PParabolic.IsWeakSolution p V u := by
  obtain ⟨hLocal,G,hG,heq⟩ := hu
  have hLocalV : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V u := by
    refine ⟨hLocal.1.mono_measure (Measure.restrict_mono hVU le_rfl),?_⟩
    intro D hD b T hb hcyl hsub
    exact hLocal.2 D hD b T hb hcyl (hsub.trans hVU)
  have hGV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl),?_⟩
    intro D hD b T hb hcyl hsub
    exact hG.2 D hD b T hb hcyl (hsub.trans hVU)
  refine ⟨hLocalV,G,hGV,?_⟩
  intro φ
  let ψ : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hVU⟩
  have hV : (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u G φ.val (fun hm => hz (φ.property.2.2 hm))
  have hU : (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u G φ.val (fun hm => hz (hVU (φ.property.2.2 hm)))
  rw [hV,← hU]
  exact heq ψ

private theorem rn163_weakSolution_congr_ae {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p U u)
    (hAE : v =ᵐ[volume.restrict U] u) : PParabolic.IsWeakSolution p U v := by
  obtain ⟨hLocal,G,hG,heq⟩ := hu
  have hLocalV : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U v := by
    refine ⟨hLocal.1.congr hAE.symm,?_⟩
    intro D hD b c hbc hcyl hsub
    obtain ⟨z,hz,hprofile⟩ := hLocal.2 D hD b c hbc hcyl hsub
    have hsmall : PParabolic.spaceTimeCylinder D b c ⊆ U := subset_closure.trans hsub
    have hCylMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c =
        volume.restrict (PParabolic.spaceTimeCylinder D b c) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      rfl
    have hRawAE : v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b c)] u :=
      ae_mono (Measure.restrict_mono hsmall le_rfl) hAE
    have hLocalAE : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c] u := by
      simpa only [hCylMeasure] using hRawAE
    have hTimeSub := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff).2 hLocalAE
    have hSections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hTimeSub
    have hSections' : ∀ᵐ t ∂volume.restrict (Ioo b c),
        (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t)) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).mp hSections
    refine ⟨z,hz,?_⟩
    filter_upwards [hprofile,hSections'] with t ht hq
    exact ht.trans hq.symm
  have hGradV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v G := by
    refine ⟨hG.1,?_⟩
    intro D hD b c hbc hcyl hsub
    have hsmall : PParabolic.spaceTimeCylinder D b c ⊆ U := subset_closure.trans hsub
    have hCylMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c =
        volume.restrict (PParabolic.spaceTimeCylinder D b c) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      rfl
    have hRawAE : v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b c)] u :=
      ae_mono (Measure.restrict_mono hsmall le_rfl) hAE
    have hLocalAE : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c] u := by
      simpa only [hCylMeasure] using hRawAE
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD b c hbc hcyl hsub)) hLocalAE.symm
      (Filter.EventuallyEq.rfl))
  refine ⟨hLocalV,G,hGradV,?_⟩
  intro φ
  have hInt : (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val y) =
      ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
    apply integral_congr_ae
    filter_upwards [hAE] with y hy
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hy]
  rw [hInt]
  exact heq φ

/-- Interior continuity for the specified lifted energy solution. The interval
length is written as `(b-a)+δ`, so the enlarged right endpoint is the source
endpoint `d = a + ((b-a)+δ)`.  The returned raw value and gradient remain tied
to the one fixed energy solution `S`. -/
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.rn163bGraphDualNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    (inferInstance : SeminormedAddCommGroup ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (inferInstance : NontriviallyNormedField ℝ)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (inferInstance : NormedSpace ℝ ℝ)
    (RingHom.id ℝ)
    (inferInstance : RingHomIsometric (RingHom.id ℝ))
    ℝ
    (inferInstance : NormedField ℝ)
    (inferInstance : NormedSpace ℝ ℝ)
    (inferInstance : SMulCommClass ℝ ℝ ℝ)

private def rn163bConstantLift {n : ℕ} {D : Set (PParabolic.Space n)} {a H : ℝ} (c : ℝ) :
    PParabolic.Existence.Replacement.SmoothLifting D a (a + H) :=
  ⟨fun _ => c, univ, isOpen_univ, subset_univ _, contDiffOn_const⟩

private noncomputable def rn163bConstantEnergySolution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (c : ℝ) :
    PParabolic.BoxUnionEnergySolution p hD hDb hH (rn163bConstantLift (D := D) (a := a) (H := H) c) := by
  let w : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD := fun _ => 0
  let W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H) := ⟨fun _ => 0, continuous_const⟩
  let d : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun _ => 0
  have hgrad : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (rn163bConstantLift (D := D) (a := a) (H := H) c)
        w t x = 0 := by
    intro t
    have hgraph : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w t) x = 0 := by
      have hLp : ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
          PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 :=
        Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)
      filter_upwards [hLp] with x hx
      simpa [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient, w] using hx
    have hspatial : ∀ x : PParabolic.Space n,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient (rn163bConstantLift (D := D) (a := a) (H := H) c)
          x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0 := by
      intro x
      apply PiLp.ext
      intro i
      simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient, rn163bConstantLift]
    filter_upwards [hgraph] with x hx
    change PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (w t) x +
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient (rn163bConstantLift (D := D) (a := a) (H := H) c)
        x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0
    rw [hx, hspatial x]
    simp
  have htime : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∀ x : PParabolic.Space n,
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative (rn163bConstantLift (D := D) (a := a) (H := H) c)
        x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = 0 := by
    intro t x
    simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative, rn163bConstantLift]
  refine {
    correction := w
    path := W
    derivative := d
    correctionMemLp := by
      change MemLp (0 : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))
      exact MemLp.zero
    derivativeMemLp := by
      exact memLp_const (0 : StrongDual ℝ (PParabolic.MixedGraph p hD))
    pathRep := by
      filter_upwards [] with t
      change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (0 : PParabolic.MixedGraph p hD) = (0 : PParabolic.FunctionSpaces.ValueLp D)
      simp
    pathDerivative := by
      refine ⟨?_⟩
      intro v φ hφ hcφ hts
      simp [W, d, PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed]
    weakEquation := by
      refine ⟨?_, ?_, ?_⟩
      · change MemLp (0 : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))
        exact MemLp.zero
      · change MemLp (fun _ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => (0 : StrongDual ℝ (PParabolic.MixedGraph p hD)))
          p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H))
        exact MemLp.of_bound aestronglyMeasurable_const 0
          (Eventually.of_forall fun _ => by simp)
      · intro ψ hψ
        have hflux : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p (rn163bConstantLift (D := D) (a := a) (H := H) c)
              w t (ψ t) = 0 := by
          intro t
          unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing
          have hzero : (fun x => inner ℝ
              (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p
                (rn163bConstantLift (D := D) (a := a) (H := H) c) w t x))
              (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (ψ t) x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
            filter_upwards [hgrad t] with x hx
            simp [hx, PParabolic.Equation.Internal.pFlux_zero]
          rw [integral_congr_ae hzero]
          simp
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [d]
        · exact (integrable_const (0 : ℝ)).congr
            (Filter.Eventually.of_forall fun t => (hflux t).symm)
        · simp [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing, htime]
        · simp [d, hflux, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing, htime]
    initialZero := by
      simp [W]
  }


private theorem rn163b_exact_lift_bound {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      hH F) :
    ∃ M : ℝ, 0 ≤ M ∧
      M = sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z|) ''
        (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a (a + H))) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi),
        |(S.path t : PParabolic.Space n → ℝ) x + F.toFun (x,t.val)| ≤ M := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a (a + H)
  have hD : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hDb : Bornology.IsBounded D :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  have hK : IsCompact K :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
  let x : PParabolic.Space n := fun i => (lo i + hi i) / 2
  have hx : x ∈ D := by
    change ∀ i, lo i < x i ∧ x i < hi i
    intro i
    dsimp [x]
    constructor <;> linarith [hbox i]
  have hKx : (x,a) ∈ K := by
    exact ⟨subset_closure hx, le_rfl, le_add_of_nonneg_right hH.le⟩
  have hFcont : ContinuousOn F.toFun K :=
    F.smooth.continuousOn.mono F.contains
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hFcont.norm
  have hImageBound : BddAbove
      ((fun z : PParabolic.Space n × ℝ => |F.toFun z|) '' K) := by
    refine ⟨C, ?_⟩
    rintro y ⟨z,hz,rfl⟩
    have hzC := hC z hz
    simpa only [Real.norm_eq_abs, abs_abs] using hzC
  let M : ℝ := sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z|) '' K)
  have hMnonneg : 0 ≤ M := by
    dsimp [M]
    exact (abs_nonneg (F.toFun (x,a))).trans
      (le_csSup hImageBound ⟨(x,a),hKx,rfl⟩)
  have hFleM : ∀ z ∈ K, |F.toFun z| ≤ M := by
    intro z hz
    exact le_csSup hImageBound ⟨z,hz,rfl⟩
  let Fplus : PParabolic.Existence.Replacement.SmoothLifting D a (a + H) := rn163bConstantLift M
  let Splus : PParabolic.BoxUnionEnergySolution p hD hDb hH Fplus :=
    rn163bConstantEnergySolution p hD hDb hH M
  let Fminus : PParabolic.Existence.Replacement.SmoothLifting D a (a + H) := rn163bConstantLift (-M)
  let Sminus : PParabolic.BoxUnionEnergySolution p hD hDb hH Fminus :=
    rn163bConstantEnergySolution p hD hDb hH (-M)
  have hUpperBoundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ y ∈ frontier D,
      F.toFun (y,t.val) ≤ Fplus.toFun (y,t.val) + 0 := by
    intro t y hy
    have hbound := hFleM (y,t.val) ⟨frontier_subset_closure hy,t.property⟩
    have hle : F.toFun (y,t.val) ≤ M := (le_abs_self _).trans hbound
    simpa [Fplus,rn163bConstantLift] using hle
  have hUpperInitial : ∀ y ∈ D, F.toFun (y,a) ≤ Fplus.toFun (y,a) + 0 := by
    intro y hy
    have hbound := hFleM (y,a)
      ⟨subset_closure hy,le_rfl,le_add_of_nonneg_right hH.le⟩
    have hle : F.toFun (y,a) ≤ M := (le_abs_self _).trans hbound
    simpa [Fplus,rn163bConstantLift] using hle
  have hLowerBoundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ y ∈ frontier D,
      Fminus.toFun (y,t.val) ≤ F.toFun (y,t.val) + 0 := by
    intro t y hy
    have hbound := hFleM (y,t.val) ⟨frontier_subset_closure hy,t.property⟩
    have hle : -M ≤ F.toFun (y,t.val) := (abs_le.mp hbound).1
    simpa [Fminus,rn163bConstantLift] using hle
  have hLowerInitial : ∀ y ∈ D, Fminus.toFun (y,a) ≤ F.toFun (y,a) + 0 := by
    intro y hy
    have hbound := hFleM (y,a)
      ⟨subset_closure hy,le_rfl,le_add_of_nonneg_right hH.le⟩
    have hle : -M ≤ F.toFun (y,a) := (abs_le.mp hbound).1
    simpa [Fminus,rn163bConstantLift] using hle
  obtain ⟨hUpperData,_⟩ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.dd2EnergyOrderProofStep hn p hD hDb hH
    S Splus 0 hUpperBoundary hUpperInitial
  obtain ⟨_L₁,_Ld₁,_q₁,_hL₁,_hLd₁,_hq₁,_hqsm₁,_hshared₁,
      _hEndpoint₁,_hStage₁,_hIdentity₁,_hNonneg₁,_hPositiveZero₁,hUpper⟩ := hUpperData
  obtain ⟨hLowerData,_⟩ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.dd2EnergyOrderProofStep hn p hD hDb hH
    Sminus S 0 hLowerBoundary hLowerInitial
  obtain ⟨_L₂,_Ld₂,_q₂,_hL₂,_hLd₂,_hq₂,_hqsm₂,_hshared₂,
      _hEndpoint₂,_hStage₂,_hIdentity₂,_hNonneg₂,_hPositiveZero₂,hLower⟩ := hLowerData
  have hzero : ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D, (0 : PParabolic.FunctionSpaces.ValueLp D) y = 0 :=
    Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  have hSpluszero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D, (Splus.path t : PParabolic.Space n → ℝ) y = 0 := by
    intro t
    filter_upwards [hzero] with y hy
    simpa [Splus,rn163bConstantEnergySolution] using hy
  have hSminuszero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D, (Sminus.path t : PParabolic.Space n → ℝ) y = 0 := by
    intro t
    filter_upwards [hzero] with y hy
    simpa [Sminus,rn163bConstantEnergySolution] using hy
  have hUpperValue : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (S.path t : PParabolic.Space n → ℝ) y + F.toFun (y,t.val) ≤ M := by
    intro t
    filter_upwards [hUpper t,hSpluszero t] with y horder hconstant
    rw [hconstant] at horder
    simpa [Fplus,rn163bConstantLift] using horder
  have hLowerValue : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      ∀ᵐ y ∂PParabolic.FunctionSpaces.spatialMeasure D,
        -M ≤ (S.path t : PParabolic.Space n → ℝ) y + F.toFun (y,t.val) := by
    intro t
    filter_upwards [hLower t,hSminuszero t] with y horder hconstant
    rw [hconstant] at horder
    simpa [Fminus,rn163bConstantLift] using horder
  refine ⟨M,hMnonneg,rfl,?_⟩
  intro t
  filter_upwards [hUpperValue t,hLowerValue t] with y hu hl
  exact abs_le.mpr ⟨hl,hu⟩

private theorem dc32_interior_representative {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (F : PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+δ)))
    (S : PParabolic.BoxUnionEnergySolution p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) F) :
    ∃ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+δ)) u G ∧
      PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
        Ioo a (a + ((b-a)+δ))) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
        Ioo a (a + ((b-a)+δ))) u G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+δ)),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
          (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t) ∧
      ∃ M : ℝ, 0 ≤ M ∧
        M = sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z|) ''
          (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ
            Icc a (a + ((b-a)+δ)))) ∧
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a + ((b-a)+δ))), |u z| ≤ M) ∧
        ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
            Ioo a (a + ((b-a)+δ))) ∧
          q =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
            Ioo a (a + ((b-a)+δ)))] u ∧
          PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
            Ioo a (a + ((b-a)+δ))) q ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a
            (a + ((b-a)+δ)) q G ∧
          (∀ w : PParabolic.Space n × ℝ → ℝ,
            ContinuousOn w (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
              Ioo a (a + ((b-a)+δ))) →
            w =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
              Ioo a (a + ((b-a)+δ)))] u →
            ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
              Ioo a (a + ((b-a)+δ)), q z = w z) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let H : ℝ := (b-a)+δ
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (a+H)
  have hD : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hDb : Bornology.IsBounded D :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  have hH : 0 < H := by dsimp [H]; linarith
  have hEnd : a+H = b+δ := by dsimp [H]; ring
  obtain ⟨u,G,hEnergy,hWeak,hCoherent,hShare⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_energy_lift_isWeakSolutionOn p hD hDb hH F S
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))
  have hPsub : P ⊆ closure D ×ˢ Icc a (a+H) := by
    intro z hz
    rcases z with ⟨x,t⟩
    change (x,t) ∈ P at hz
    rcases hz with hz | hz
    · rcases hz with ⟨hx,ht⟩
      have ht' : t = a := Set.mem_singleton_iff.mp ht
      subst t
      exact ⟨hx, le_rfl, by linarith⟩
    · exact ⟨frontier_subset_closure hz.1, hz.2⟩
  have hf : ContinuousOn F.toFun P :=
    F.smooth.continuousOn.mono (hPsub.trans F.contains)
  let Fseq : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H) := fun _ => F
  let Sseq : ∀ j : ℕ, PParabolic.BoxUnionEnergySolution p hD hDb hH (Fseq j) := fun _ => S
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ P, |(Fseq j).toFun z - F.toFun z| < ε := by
    intro ε hε
    refine ⟨0, ?_⟩
    intro j hj z hz
    simpa only [Fseq, sub_self, abs_zero] using hε
  obtain ⟨_Mbar,_hMbar,_hLiftBound,_hSourceBound,_hLateData⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_lift_boundary_bounds hn p hD hDb hH F.toFun hf Fseq hconv Sseq
  obtain ⟨M,hMnonneg,hMsource,hSourceBound⟩ :=
    rn163b_exact_lift_bound hn p lo hi hbox hH F S
  have hBoundTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |u (x,t.val)| ≤ M := by
    filter_upwards [hShare] with t ht
    filter_upwards [hSourceBound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), ht.1] with x hb hu
    rw [hu]
    exact hb
  have hSandwich : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 - M - 0 ≤ u (x,t.val) ∧ u (x,t.val) ≤ 0 + M + 0 := by
    filter_upwards [hBoundTime] with t ht
    filter_upwards [ht] with x hx
    rcases abs_le.mp hx with ⟨hl,hr⟩
    constructor <;> linarith
  have hBoundCylinder := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_section_bounds_to_cylinder p u G hEnergy
    (fun _ : PParabolic.Space n × ℝ => 0) continuous_const 0 M M hBoundTime hSandwich
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hLocalBound : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M' : ℝ, 0 ≤ M' ∧
        ∀ᵐ z ∂volume.restrict E, |u z| ≤ M' := by
    intro E hE hEU
    exact ⟨M, hMnonneg,
      ae_mono (Measure.restrict_mono hEU le_rfl) hBoundCylinder.1⟩
  obtain ⟨q,hqCont,hqAE,hqParabolic,hqUnique⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_continuous_representative hn p U hU u hWeak hLocalBound
  have hMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H) = volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, Measure.volume_eq_prod]
  have hqAE' : q =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H)] u := by
    simpa only [hMeasure] using hqAE
  have hEnergyQ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a+H) q G :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hEnergy) hqAE'.symm Filter.EventuallyEq.rfl)
  refine ⟨u,G,hEnergy,hWeak,hCoherent,hShare,M,hMnonneg,?_,hBoundCylinder.1,
    q,hqCont,hqAE,hqParabolic,hEnergyQ,hqUnique⟩
  simpa [D,H] using hMsource

/-- Boundary forcing for the fixed smooth datum and energy solution. The approximation and
solution families are constant and satisfy the stated barrier and representative estimates. -/
private theorem dc32_boundary_forcing {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (F : PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+δ)))
    (S : PParabolic.BoxUnionEnergySolution p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) F)
    (ζ : PParabolic.Space n × ℝ)
    (hζ : ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ _j : ℕ, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + ((b-a)+δ)),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi),
          |S.path t x + F.toFun (x,t.val)| ≤ M) ∧
      let D := PParabolic.Analysis.Comparison.spatialBox lo hi
      let H := (b-a)+δ
      let U := D ×ˢ Ioo a (a+H)
      let Fseq : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H) := fun _ => F
      let Sseq : ∀ j : ℕ, PParabolic.BoxUnionEnergySolution p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
        ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
        (by linarith : 0 < (b-a)+δ) (Fseq j) := fun _ => S
      (∀ j, Fseq j = F ∧ Sseq j = S) ∧
      ∃ J : ℕ, ∃ B : PParabolic.Space n × ℝ → ℝ,
        ∃ (N : Set (PParabolic.Space n × ℝ)) (u : ℕ → PParabolic.Space n × ℝ → ℝ)
          (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (v : {j : ℕ // J ≤ j} → PParabolic.Space n × ℝ → ℝ),
        Continuous B ∧ B ζ = 0 ∧ (∀ z ∈ U, 0 ≤ B z) ∧
        PParabolic.IsWeakSupersolution p U B ∧ IsOpen N ∧ ζ ∈ N ∧
        (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a+H) (u j) (G j) ∧
          PParabolic.IsWeakSolution p U (u j) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => (Sseq j).path.interior t x + (Fseq j).toFun (x,t.val)) ∧
            (fun x => G j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (Fseq j) (Sseq j).correction t) ∧
        (∀ j : {j : ℕ // J ≤ j},
          ContinuousOn (v j) U ∧
          v j =ᵐ[volume.restrict U] u j.val ∧
          ∀ w : PParabolic.Space n × ℝ → ℝ, ContinuousOn w U →
            w =ᵐ[volume.restrict U] u j.val →
            ∀ z ∈ U, v j z = w z) ∧
        (∀ j (_hj : J ≤ j), ∀ᵐ z ∂volume.restrict U,
          F.toFun ζ - ε - B z ≤ u j z ∧ u j z ≤ F.toFun ζ + ε + B z) ∧
        (∀ j (hj : J ≤ j) z, z ∈ U →
          F.toFun ζ - ε - B z ≤ v ⟨j,hj⟩ z ∧
            v ⟨j,hj⟩ z ≤ F.toFun ζ + ε + B z) ∧
        (∀ j (hj : J ≤ j) z, z ∈ N ∩ U →
          |v ⟨j,hj⟩ z - F.toFun ζ| ≤ ε+1) ∧
        (∀ η : ℝ, 0 < η → ∃ Nη : Set (PParabolic.Space n × ℝ), IsOpen Nη ∧
          ζ ∈ Nη ∧ (∀ z ∈ Nη, B z < η) ∧
          ∀ j (hj : J ≤ j) z, z ∈ Nη ∩ U →
            |v ⟨j,hj⟩ z - F.toFun ζ| ≤ ε+η) ∧
        (∀ j (hj : J ≤ j) η, 0 < η →
          Filter.limsup (fun z => ((|v ⟨j,hj⟩ z - F.toFun ζ| : ℝ) : EReal))
            (𝓝[U] ζ) ≤ ((ε+η : ℝ) : EReal)) ∧
        (∀ j (hj : J ≤ j),
          Filter.limsup (fun z => ((|v ⟨j,hj⟩ z - F.toFun ζ| : ℝ) : EReal))
            (𝓝[U] ζ) ≤ (ε : EReal)) ∧
      ∃ (u0 : PParabolic.Space n × ℝ → ℝ) (G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (q0 : PParabolic.Space n × ℝ → ℝ),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a+H) u0 G0 ∧
        PParabolic.IsWeakSolution p U u0 ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u0 G0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
          (fun x => u0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
          (fun x => G0 (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t) ∧
        ContinuousOn q0 U ∧
        q0 =ᵐ[volume.restrict U] u0 ∧
        (∀ η : ℝ, 0 < η → ∃ Nη : Set (PParabolic.Space n × ℝ), IsOpen Nη ∧
          ζ ∈ Nη ∧ ∀ y ∈ Nη ∩ U, |q0 y - F.toFun ζ| ≤ ε+η) ∧
        Tendsto q0 (𝓝[U] ζ) (𝓝 (F.toFun ζ)) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let H : ℝ := (b-a)+δ
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (a+H)
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (a+H))
  have hD : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hDb : Bornology.IsBounded D :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  have hH : 0 < H := by dsimp [H]; linarith
  have hEnd : a+H = b+δ := by dsimp [H]; ring
  have hPointset :
      ζ ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b) := by
    simpa only [PParabolic.Analysis.Comparison.comparisonBoundary, D, and_true] using hζ
  have hExtended :
      ζ ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ)) := by
    rcases hPointset with hbottom | hlateral
    · exact Or.inl hbottom
    · refine Or.inr ⟨hlateral.1, hlateral.2.1, ?_⟩
      linarith [hlateral.2.2, hδ]
  have hζtime : ζ.2 < b+δ := by
    rcases hPointset with hbottom | hlateral
    · rcases hbottom with ⟨_,ht⟩
      have ht' : ζ.2 = a := Set.mem_singleton_iff.mp ht
      linarith [ht',hab,hδ]
    · linarith [hlateral.2.2,hδ]
  have hPsub : P ⊆ closure D ×ˢ Icc a (a+H) := by
    intro z hz
    rcases z with ⟨x,t⟩
    change (x,t) ∈ P at hz
    rcases hz with hz | hz
    · rcases hz with ⟨hx,ht⟩
      have ht' : t = a := Set.mem_singleton_iff.mp ht
      subst t
      exact ⟨hx, le_rfl, by linarith⟩
    · exact ⟨frontier_subset_closure hz.1, hz.2⟩
  have hf : ContinuousOn F.toFun P :=
    F.smooth.continuousOn.mono (hPsub.trans F.contains)
  let Fseq : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a+H) := fun _ => F
  let Sseq : ∀ j : ℕ, PParabolic.BoxUnionEnergySolution p hD hDb hH (Fseq j) := fun _ => S
  have hconv : ∀ e : ℝ, 0 < e → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ P, |(Fseq j).toFun z - F.toFun z| < e := by
    intro e he
    refine ⟨0, ?_⟩
    intro j hj z hz
    simpa only [Fseq, sub_self, abs_zero] using he
  obtain ⟨M,hMpos,_hLiftBound,hSourceBound,_hLateData⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd33_lift_boundary_bounds hn p hD hDb hH F.toFun hf Fseq hconv Sseq
  have hfDD3 : ContinuousOn F.toFun
      ((closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ))) := by
    simpa only [P, hEnd] using hf
  have hconvDD3 : ∀ e : ℝ, 0 < e → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ z ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a (b+δ)),
        |(Fseq j).toFun z - F.toFun z| < e := by
    simpa only [P, hEnd] using hconv
  have hDD3 := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_boundary_sandwich hn p lo hi hbox hab hδ F.toFun Fseq Sseq
    hfDD3 hconvDD3 ζ hExtended hζtime ε hε
  dsimp [D,H,U,Fseq,Sseq] at hDD3
  rcases hDD3 with ⟨J,B,N,u,G,v,hBcont,hBzero,hBpos,hBweak,hNopen,hNmem,
    hNsmall,hNbound,hsource,hrep,hAE,hpoint,hnear,hlimsup,hlimsupε⟩
  obtain ⟨u0,G0,hEnergy0,hWeak0,hCoherent0,hShare0,M0,hM0,_hMsource0,hBound0,
      q0,hq0Cont,hq0AE,hq0Parabolic,hq0Energy,hq0Unique⟩ :=
    dc32_interior_representative hn p lo hi hbox hab hδ F S
  have hSliceEq (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => u0 (x,t.val)) := by
    filter_upwards [((hsource j).2.2.2),hShare0] with t hs ht
    filter_upwards [hs.1,ht.1] with x hsj htj
    exact hsj.trans htj.symm
  have hCylinderEq (j : ℕ) :
      u j =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H)] u0 :=
    rn163_ae_cylinder_of_sections (p := p) (u j) u0 (hsource j).1 hEnergy0
      (hSliceEq j)
  have hMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H) = volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,Measure.volume_eq_prod]
  have hEq (j : ℕ) : u j =ᵐ[volume.restrict U] u0 := by
    simpa only [hMeasure] using hCylinderEq j
  have hq0eq (j : {j : ℕ // J ≤ j}) : ∀ z ∈ U, v j z = q0 z := by
    apply (hrep j).2.2 q0 hq0Cont
    exact hq0AE.trans (hEq j.val).symm
  have hq0Near : ∀ η : ℝ, 0 < η →
      ∃ Nη : Set (PParabolic.Space n × ℝ), IsOpen Nη ∧ ζ ∈ Nη ∧
        ∀ y ∈ Nη ∩ U, |q0 y - F.toFun ζ| ≤ ε+η := by
    intro η hη
    obtain ⟨Nη,hNη,hζη,_hBη,hnearη⟩ := hnear η hη
    refine ⟨Nη,hNη,hζη,?_⟩
    intro y hy
    rw [← hq0eq ⟨J,le_rfl⟩ y hy.2]
    exact hnearη J le_rfl y hy
  have hNearAll : ∀ η : ℝ, 0 < η →
      ∃ Nη : Set (PParabolic.Space n × ℝ), IsOpen Nη ∧ ζ ∈ Nη ∧
        ∀ y ∈ Nη ∩ U, |q0 y - F.toFun ζ| < η := by
    intro η hη
    let e : ℝ := η/4
    have he : 0 < e := by dsimp [e]; positivity
    have hDD3η := PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_boundary_sandwich hn p lo hi hbox hab hδ F.toFun Fseq Sseq
      hfDD3 hconvDD3 ζ hExtended hζtime e he
    dsimp [D,H,U,Fseq,Sseq] at hDD3η
    rcases hDD3η with ⟨Jη,Bη,Nη,uη,Gη,vη,hBcontη,hBzeroη,hBposη,
      hBweakη,hNopenη,hNmemη,hNsmallη,hNboundη,hsourceη,hrepη,hAEη,
      hpointη,hnearη,hlimsupη,hlimsupεη⟩
    have hSliceη : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
        (fun x => uη Jη (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => u0 (x,t.val)) := by
      filter_upwards [((hsourceη Jη).2.2.2),hShare0] with t hηs h0
      exact hηs.1.trans h0.1.symm
    have hCylinderη := rn163_ae_cylinder_of_sections (p := p) (uη Jη) u0
      (hsourceη Jη).1 hEnergy0 hSliceη
    have hEqη : uη Jη =ᵐ[volume.restrict U] u0 := by
      rw [← hMeasure]
      exact hCylinderη
    have hUniqueη (y : PParabolic.Space n × ℝ) (hy : y ∈ U) :
        vη ⟨Jη,le_rfl⟩ y = q0 y := by
      have hq0AEη : q0 =ᵐ[volume.restrict U] uη Jη := hq0AE.trans hEqη.symm
      have hy' : y ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a (a + ((b-a)+δ)) := by
        simpa only [U,D,H] using hy
      exact (hrepη ⟨Jη,le_rfl⟩).2.2 q0 hq0Cont hq0AEη y hy'
    obtain ⟨Nη',hNη',hζη',_hBη',hnearη'⟩ := hnearη (η/4) (by positivity)
    refine ⟨Nη',hNη',hζη',?_⟩
    intro y hy
    have hraw := hnearη' Jη le_rfl y hy
    rw [← hUniqueη y hy.2]
    have heq : e + η/4 = η/2 := by dsimp [e]; ring
    rw [heq] at hraw
    have hnonneg : 0 ≤ |q0 y - F.toFun ζ| := abs_nonneg _
    linarith
  have hq0Limit : Tendsto q0 (𝓝[U] ζ) (𝓝 (F.toFun ζ)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨Nη,hNη,hζη,hnearAll⟩ := hNearAll η hη
    have hmem : Nη ∩ U ∈ 𝓝[U] ζ := by
      apply (mem_nhdsWithin_iff_exists_mem_nhds_inter).2
      exact ⟨Nη,hNη.mem_nhds hζη,Set.Subset.rfl⟩
    apply Filter.eventually_of_mem hmem
    intro y hy
    simpa only [Real.dist_eq] using hnearAll y hy
  refine ⟨M,hMpos.le,?_,?_⟩
  · simpa only [Sseq,Fseq,D,H] using hSourceBound
  · dsimp only [D,H,U,Fseq,Sseq]
    refine ⟨?_, ?_⟩
    · intro j
      exact ⟨rfl,rfl⟩
    · refine ⟨J,B,N,u,G,v,hBcont,hBzero,hBpos,hBweak,hNopen,hNmem,
        hsource,hrep,hAE,hpoint,hNbound,hnear,hlimsup,hlimsupε,?_⟩
      exact ⟨u0,G0,q0,hEnergy0,hWeak0,hCoherent0,hShare0,hq0Cont,hq0AE,
        hq0Near,hq0Limit⟩

/-- Glue the interior representative to the smooth datum on the parabolic
boundary, retaining the energy value and gradient. -/
private theorem dc32_closed_representative {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (F : PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+δ)))
    (S : PParabolic.BoxUnionEnergySolution p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) F) :
    ∃ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (q0 q : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+δ)) u G ∧
      PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
        Ioo a (a + ((b-a)+δ))) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
        Ioo a (a + ((b-a)+δ))) u G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+δ)),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
          (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t) ∧
      ContinuousOn q0 (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
        Ioo a (a + ((b-a)+δ))) ∧
      q0 =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
        Ioo a (a + ((b-a)+δ)))] u ∧
      (∀ w : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn w (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
          Ioo a (a + ((b-a)+δ))) →
        w =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
          Ioo a (a + ((b-a)+δ)))] u →
        ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ
          Ioo a (a + ((b-a)+δ)), q0 z = w z) ∧
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioc a b, q z = q0 z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = F.toFun z) ∧
      q =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b)] u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a b q G ∧
      PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let H : ℝ := (b-a)+δ
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (a+H)
  let V : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  let c : ℝ := b+δ/2
  let W : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a c
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  have hD : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hH : 0 < H := by dsimp [H]; linarith
  have hbc : b < a+H := by dsimp [H]; linarith
  have hCut : b < c := by dsimp [c]; linarith
  have hcEnd : c < a+H := by dsimp [c,H]; linarith
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hV : IsOpen V := hD.prod isOpen_Ioo
  have hW : IsOpen W := hD.prod isOpen_Ioo
  have hVU : V ⊆ U := by
    intro z hz
    rcases hz with ⟨hx,ha,htb⟩
    exact ⟨hx,ha,lt_trans htb hbc⟩
  have hVW : V ⊆ W := by
    intro z hz
    rcases hz with ⟨hx,ha,htb⟩
    exact ⟨hx,ha,lt_trans htb hCut⟩
  have hWU : W ⊆ U := by
    intro z hz
    rcases hz with ⟨hx,ha,htc⟩
    exact ⟨hx,ha,lt_trans htc hcEnd⟩
  have hKsub : K ⊆ closure D ×ˢ Icc a (a+H) := by
    intro z hz
    rcases hz with ⟨hx,ha,htb⟩
    exact ⟨hx,ha,le_trans htb (le_of_lt hbc)⟩
  have hFcont : ContinuousOn F.toFun K :=
    F.smooth.continuousOn.mono (hKsub.trans F.contains)
  obtain ⟨u,G,hEnergy,hWeak,hCoherent,hShare,_M,_hM,_hMsource,_hBound,
      q0,hq0Cont,hq0AE,hq0Parabolic,hEnergyQ0,hq0Unique⟩ :=
    dc32_interior_representative hn p lo hi hbox hab hδ F S
  have hq0ContW : ContinuousOn q0 W := hq0Cont.mono hWU
  let q : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ W then q0 z else F.toFun z
  have hqIn : ∀ z ∈ W, q z = q0 z := by
    intro z hz
    simp [q,hz]
  have hqOut : ∀ z ∉ W, q z = F.toFun z := by
    intro z hz
    simp [q,hz]
  have hBoundaryNotW : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b,
      z ∉ W := by
    intro z hz hzV
    rcases z with ⟨x,t⟩
    change (x,t) ∈ (closure D ×ˢ ({a} : Set ℝ)) ∪
      (frontier D ×ˢ Icc a b) at hz
    rcases hz with hbottom | hlateral
    · rcases hbottom with ⟨_,ht⟩
      have htt : t = a := Set.mem_singleton_iff.mp ht
      rcases hzV with ⟨_,ha,_⟩
      rw [htt] at ha
      exact (lt_irrefl a ha)
    · rcases hlateral with ⟨hxF,_⟩
      rcases hzV with ⟨hxD,_⟩
      have hxNotInterior : x ∉ interior D := by
        change x ∈ closure D ∧ x ∉ interior D at hxF
        exact hxF.2
      have hxNotD : x ∉ D := by
        intro hxi
        apply hxNotInterior
        rw [hD.interior_eq]
        exact hxi
      exact hxNotD hxD
  have hqBoundary : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b,
      q z = F.toFun z := by
    intro z hz
    exact hqOut z (hBoundaryNotW z hz)
  have hBoundaryEstimate : ∀ z, z ∈ K → z ∉ W → ∀ ε : ℝ, 0 < ε →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, y ∈ K → y ∈ W → dist y z < ρ →
        |q0 y - F.toFun z| < ε := by
    intro z hzK hzW ε hε
    have hzB : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b := by
      have hzB' := rn163_boundary_from_closed_not_open D hD hCut z hzK hzW
      simpa only [PParabolic.Analysis.Comparison.comparisonBoundary,D] using hzB'
    obtain ⟨_Mb,_hMb,_hSourceBound,hRest⟩ :=
      dc32_boundary_forcing hn p lo hi hbox hab hδ F S z hzB (ε/4)
        (by positivity)
    rcases hRest with ⟨_hconstant,hLate⟩
    rcases hLate with ⟨_J,_B,_N,_uB,_GB,_vB,_hBcont,_hBzero,_hBpos,
      _hBweak,_hNopen,_hNmem,_hsourceB,_hrepB,_hAEB,
      _hpointB,_hNboundB,_hnearB,_hlimsupB,_hlimsupεB,hExtraB⟩
    rcases hExtraB with ⟨uB,GB,qB,hEnergyB,_hWeakB,_hCoherentB,hShareB,
      hqBCont,hqBAE,hnearB,_hLimitB⟩
    have hSliceB : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
        (fun x => uB (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => u (x,t.val)) := by
      filter_upwards [hShareB,hShare] with t hB hActual
      exact hB.1.trans hActual.1.symm
    have hCylinderB := rn163_ae_cylinder_of_sections (p := p) uB u
      hEnergyB hEnergy hSliceB
    have hUMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a+H) = volume.restrict U := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,Measure.volume_eq_prod]
    have hUeq : uB =ᵐ[volume.restrict U] u := by
      rw [← hUMeasure]
      exact hCylinderB
    have hqBAEactual : qB =ᵐ[volume.restrict U] u := hqBAE.trans hUeq
    have hq0B : ∀ y ∈ U, q0 y = qB y := hq0Unique qB hqBCont hqBAEactual
    obtain ⟨Nη,hNη,hzη,hqBnear⟩ := hnearB (ε/4) (by positivity)
    obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (hNη.mem_nhds hzη)
    refine ⟨ρ,hρ,?_⟩
    intro y hyK hyW hdist
    have hyU : y ∈ U := hWU hyW
    have hyN : y ∈ Nη := hball (Metric.mem_ball.mpr hdist)
    rw [hq0B y hyU]
    have hest := hqBnear y ⟨hyN,hyU⟩
    have hhalf : |qB y - F.toFun z| ≤ ε/2 := by nlinarith
    exact lt_of_le_of_lt hhalf (by linarith)
  have hqCont : ContinuousOn q K :=
    rn163_continuous_paste hW F.toFun q0 q hqIn hqOut hFcont hq0ContW
      hBoundaryEstimate
  have hq0AEsmall : q0 =ᵐ[volume.restrict V] u :=
    ae_mono (Measure.restrict_mono hVU le_rfl) hq0AE
  have hqAEq0 : q =ᵐ[volume.restrict V] q0 := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hqIn z (hVW hz)
  have hqAE : q =ᵐ[volume.restrict V] u := hqAEq0.trans hq0AEsmall
  have hCylV : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict V := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,Measure.volume_eq_prod]
  have hqAECyl : q =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] u := by
    simpa only [hCylV] using hqAE
  have hTimeSubset : Ioo a b ⊆ Ioo a (a+H) := by
    intro t ht
    exact ⟨ht.1,lt_trans ht.2 hbc⟩
  have hEnergyQ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b q G :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) (Set.Subset.rfl) hTimeSubset))) hqAECyl.symm
      (Filter.EventuallyEq.rfl))
  have hWeakQ0 : PParabolic.IsWeakSolution p V q0 :=
    rn163_restrict_weakSolution_open hVU hq0Parabolic.2
  have hWeakQ : PParabolic.IsWeakSolution p V q :=
    rn163_weakSolution_congr_ae hWeakQ0 hqAEq0
  refine ⟨u,G,q0,q,hEnergy,hWeak,hCoherent,hShare,hq0Cont,hq0AE,hq0Unique,
    hqCont,?_,hqBoundary,hqAE,hEnergyQ,hWeakQ⟩
  intro z hz
  exact hqIn z (by
    rcases hz with ⟨hx,ha,hb'⟩
    exact ⟨hx,ha,lt_of_le_of_lt hb' hCut⟩)

/-- The combined representative and weak-solution result for a fixed smooth energy solution. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dc32_parent {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (F : PParabolic.Existence.Replacement.SmoothLifting (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+δ)))
    (S : PParabolic.BoxUnionEnergySolution p (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi)
      ((PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure)
      (by linarith : 0 < (b-a)+δ) F) :
    ∃ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (q : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a (a + ((b-a)+δ)) u G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + ((b-a)+δ)),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
          (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Analysis.Comparison.spatialBox lo hi)]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t) ∧
      PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b) q ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z = F.toFun z) ∧
      q =ᵐ[volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a b)] u ∧
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a b q G := by
  obtain ⟨u,G,_q0,q,hEnergy,_hWeak,_hCoherent,hShare,_hq0Cont,
      _hq0AE,_hq0Unique,hqCont,_hqInside,hqBoundary,hqAE,hEnergyQ,hWeakQ⟩ :=
    Wiener.Resolutivity.Dirichlet.dc32_closed_representative hn p lo hi hbox hab hδ F S
  exact ⟨u,G,q,hEnergy,hShare,hWeakQ,hqBoundary,hqAE,hqCont,hEnergyQ⟩

end Wiener.Resolutivity.Dirichlet
end
