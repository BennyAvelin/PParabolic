/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Neighborhood estimates for the Dirichlet barrier construction. -/
module
public import PParabolic.Equation.Weak.OpenDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergySolution
import PParabolic.Regularity.Entropy.Estimate.ContinuousRepresentative
import PParabolic.Obstacle.Resolutivity.Dirichlet.InteriorContinuityOfRepresentatives
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.GraphEnergyComparison.TensorMemLp
import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
import PParabolic.Obstacle.Penalty.ObstacleContactQuantitative
import PParabolic.Regularity.Degenerate.ForcedOscillationAlgebra
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Regularity.Upper.Energy.JointSections
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyCore
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.Equation.Operator.Euler.FluxPairing
import Mathlib.Tactic
import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
import PParabolic.Obstacle.Shifted.SourceGraphLattice
import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.NodeDifference
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! The pointwise neighborhood and limsup step for the actual barrier. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported BoundedContinuousFunction
open Wiener.LocalEnergy.Weak
open Wiener.Evolution Wiener.Replacement

namespace Wiener.Resolutivity.Dirichlet

/-- The energy equation and graph derivative give the integrated weak equation
for every fixed graph vector and compactly supported smooth time factor. -/
private theorem dd2_energy_tensor_weak_equation
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (z : PParabolic.MixedGraph p hD) (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a (a + H)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F S.correction t (θ t.val • z)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) +
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (θ t.val • z)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        inner ℝ (S.path.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv θ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  have hm := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_tensor_memLp p a (a + H) z θ hθ hcθ
  have he := S.weakEquation.test (fun t => θ t.val • z) hm
  have hd := S.pathDerivative.test z θ hθ hcθ hsθ
  have hsmul :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        S.derivative t (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        S.derivative t z * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [map_smul, smul_eq_mul, mul_comm]
  rw [hsmul] at he
  linarith [he.2.2.2, hd]

/-- The graph derivative identity for a single compactly supported tensor. -/
private theorem dd2_energy_tensor_derivative
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (z : PParabolic.MixedGraph p hD) (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a (a + H)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
      S.derivative t (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
      inner ℝ (S.path.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) * deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  have hd := S.pathDerivative.test z θ hθ hcθ hsθ
  have he : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
      S.derivative t (θ t.val • z) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        S.derivative t z * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [map_smul, smul_eq_mul, mul_comm]
  rw [he]
  linarith

private theorem memLp_finite_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    {q : ℝ≥0∞} {μ : Measure α} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, MemLp (f i) q μ) :
    MemLp (fun x => s.sum (fun i => f i x)) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change MemLp (fun _ : α => (0 : E)) q μ
    rw [show (fun _ : α => (0 : E)) = (0 : α → E) by ext x; simp]
    exact MemLp.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Admissibility and the distributional time identity for any finite sum
of graph vectors times compactly supported smooth time functions. -/
private theorem dd2_energy_finite_tensor_derivative
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) {m : ℕ}
    (z : Fin m → PParabolic.MixedGraph p hD) (θ : Fin m → ℝ → ℝ)
    (hθ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (θ i))
    (hcθ : ∀ i, HasCompactSupport (θ i))
    (hsθ : ∀ i, tsupport (θ i) ⊆ Ioo a (a + H)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
      ∑ i, θ i t.val • z i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
      S.derivative t (∑ i, θ i t.val • z i)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      -(∑ i, ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        inner ℝ (S.path.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z i)) * deriv (θ i) t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  classical
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  have hm (i : Fin m) := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_smooth_tensor_memLp p a (a + H) (z i) (θ i) (hθ i) (hcθ i)
  constructor
  · exact memLp_finite_sum (α := PParabolic.FunctionSpaces.Evolution.Time a (a + H)) (ι := Fin m)
      (E := PParabolic.MixedGraph p hD) (q := p.q)
      (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) Finset.univ
      (fun i t => θ i t.val • z i) (fun i _ => hm i)
  · have hi (i : Fin m) : Integrable
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => S.derivative t (θ i t.val • z i))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
      (S.weakEquation.test (fun t => θ i t.val • z i) (hm i)).1
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
          ∑ i, S.derivative t (θ i t.val • z i)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [map_sum]
      _ = ∑ i, ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
          S.derivative t (θ i t.val • z i)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
        rw [integral_finsetSum _ (fun i _ => hi i)]
      _ = ∑ i, -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
          inner ℝ (S.path.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z i)) * deriv (θ i) t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact dd2_energy_tensor_derivative p hD hDb hH F S (z i) (θ i)
          (hθ i) (hcθ i) (hsθ i)
      _ = _ := by
        let A : Fin m → ℝ := fun i =>
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
            inner ℝ (S.path.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z i)) * deriv (θ i) t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)
        change (∑ i, -A i) = -(∑ i, A i)
        simp only [Finset.sum_neg_distrib]

/-- The actual correction and smooth lift have one full Sobolev profile,
with the original path value and lifted gradient identified at almost every time. -/
private theorem dd2_energy_lift_sobolev_profile
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.Sobolev p hD,
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
        ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t := by
  obtain ⟨G, hG, hcG, hEq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨L, hLc, hLv, hLg⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth p hD hDb G hG hcG
  have hLift (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H)) :
      ((L t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => F.toFun (x,t.val)) ∧
      ((L t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F · t) := by
    constructor
    · filter_upwards [hLv t.val, ae_restrict_mem hD.measurableSet] with x hx hxD
      exact hx.trans ((hEq (x,t.val) ⟨subset_closure hxD,t.property⟩).eq_of_nhds)
    · filter_upwards [hLg t.val, ae_restrict_mem hD.measurableSet] with x hx hxD
      have hder := PParabolic.Existence.Internal.Replacement.lifting_derivatives_of_local_extension F G hG hEq ⟨x,hxD⟩ t
      have hsource : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x t = PParabolic.Existence.Internal.Replacement.liftingGradient F ⟨x,hxD⟩ t := rfl
      rw [hsource,hder.1]
      exact hx
  let LC : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), PParabolic.Sobolev p hD) :=
    ⟨fun t => L t.val, hLc.comp continuous_subtype_val⟩
  have hLM : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => LC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
    let _ : SecondCountableTopologyEither ℝ (PParabolic.Sobolev p hD) := ⟨Or.inl inferInstance⟩
    have hsm : StronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => L t.val) :=
      hLc.stronglyMeasurable.comp_measurable continuous_subtype_val.measurable
    apply MemLp.of_bound hsm.aestronglyMeasurable ‖LC‖
    filter_upwards [] with t
    exact ContinuousMap.norm_coe_le_norm LC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  let Z : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t) + LC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hZM : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
    ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).comp_memLp' S.correctionMemLp).add hLM
  refine ⟨Z,hZM,?_⟩
  filter_upwards [S.pathRep] with t ht
  have hcorr : ((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.fst : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (S.path.interior t : PParabolic.Space n → ℝ) := by
    change ((S.correction t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    have hp : ((S.correction t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (S.correction t).val.snd := (S.correction t).property
    exact hp.trans (Lp.ext_iff.mp ht)
  have hval := Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.fst
    (LC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).val.fst
  have hgrad := Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.snd
    (LC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).val.snd
  have hL := hLift (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  constructor
  · filter_upwards [hval,hcorr,hL.1] with x hsum hw hf
    change (((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.fst +
      (LC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x) = _ at hsum
    change (((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.fst +
      (LC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x) = _
    rw [hsum,Pi.add_apply,hw]
    change S.path.interior t x + (L t.val).val.fst x = _
    change (L t.val).val.fst x = F.toFun (x,t.val) at hf
    rw [hf]
  · filter_upwards [hgrad,hL.2] with x hsum hf
    change (((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.snd +
      (LC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x) = _ at hsum
    change (((PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.snd +
      (LC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x) = _
    rw [hsum,Pi.add_apply]
    change (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)).val.snd x +
      (L t.val).val.snd x = _
    change (L t.val).val.snd x = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftSpatialGradient F x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) at hf
    rw [hf]
    rfl

/-- Joint representatives of the same lifted solution and its physical
gradient, with their spatial Sobolev identity and space-time Lp bounds. -/
private theorem dd2_energy_lift_joint_representatives
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) :
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ,
    ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.HilbertVec n,
      StronglyMeasurable U ∧ StronglyMeasurable G ∧
      MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
        (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U (x,t)) (fun x i => G (x,t) i) := by
  obtain ⟨Z,hZ,hZspec⟩ := dd2_energy_lift_sobolev_profile p hD hDb hH F S
  obtain ⟨U,G,hU,hG,hsections,hmom⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives
      p hD a (a + H) Z hZ.aestronglyMeasurable
  obtain ⟨hUm,hGm,_,_⟩ := (hmom p.q p.q_lt_top.ne hZ).2.2 rfl
  refine ⟨U,G,hU,hG,hUm,hGm,?_⟩
  filter_upwards [hsections,hZspec] with t ht hz
  exact ⟨ht.1.symm.trans hz.1,ht.2.1.symm.trans hz.2,ht.2.2⟩

/-- The energy path and its smooth lift have the local Bochner and coherent
gradient carriers of the project weak formulation, for one identified value
and gradient representative. -/
private theorem dd2_energy_lift_local_sobolev
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) :
    ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) u g ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (D ×ˢ Ioo a (a + H)) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioo a (a + H)) u g ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
        (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t := by
  obtain ⟨U,G,_hU,_hG,hUm,hGm,hsec⟩ :=
    dd2_energy_lift_joint_representatives p hD hDb hH F S
  let u : PParabolic.Space n × ℝ → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension U
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G
  have hUi : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) => u (y.1,y.2.val)) = U := by
    funext y
    rcases y with ⟨x,t⟩
    simp [u,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,t.property]
  have hGi : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) => g (y.1,y.2.val)) = G := by
    funext y
    rcases y with ⟨x,t⟩
    simp [g,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,t.property]
  have hu : MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a + H)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp (hUi ▸ hUm)
  have hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a + H)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp (hGi ▸ hGm)
  have hwT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,t.val)) (fun x i => g (x,t.val) i) := by
    filter_upwards [hsec] with t ht
    simpa [u,g,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,t.property] using ht.2.2
  have hw : ∀ᵐ t ∂volume.restrict (Ioo a (a + H)),
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,t)) (fun x i => g (x,t) i) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hwT
  have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) u g := ⟨hu,hg,hw⟩
  have hraw := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toRawHasEnergyOnOpen (hE := henergy))
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (D ×ˢ Ioo a (a + H)) u := by
    refine ⟨hraw.1,?_⟩
    intro E hE s t hst hc hs
    have hb : Bornology.IsBounded E :=
      (hc.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hst)
    have hclosed : closure (PParabolic.spaceTimeCylinder E s t) = closure E ×ˢ Icc s t := by
      rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hst.ne]
    have hs' : closure E ×ˢ Icc s t ⊆ D ×ˢ Ioo a (a + H) := by
      rw [← hclosed]
      exact hs
    obtain ⟨z,hz,hzspec⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (hraw.2.2 E hE hb.isCompact_closure s t hst hs')) hE hb)
    exact ⟨z,hz,by filter_upwards [hzspec] with τ hτ; exact hτ.1⟩
  have hcoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioo a (a + H)) u g := by
    refine ⟨hraw.2.1,?_⟩
    intro E hE s t hst hc hs
    have hb : Bornology.IsBounded E :=
      (hc.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hst)
    have hclosed : closure (PParabolic.spaceTimeCylinder E s t) = closure E ×ˢ Icc s t := by
      rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hst.ne]
    have hs' : closure E ×ˢ Icc s t ⊆ D ×ˢ Ioo a (a + H) := by
      rw [← hclosed]
      exact hs
    exact hraw.2.2 E hE hb.isCompact_closure s t hst hs'
  refine ⟨u,g,henergy,hlocal,hcoherent,?_⟩
  filter_upwards [hsec] with t ht
  simpa [u,g,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,t.property] using ⟨ht.1,ht.2.1⟩

private theorem dd2_smooth_section_zeroTrace
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)))
    (L : ℝ → PParabolic.Sobolev p hD)
    (hLv : ∀ t, ((L t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => φ.val (x,t))) (t : ℝ) :
    (L t).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD := by
  let q : PParabolic.Space n → ℝ := fun x => φ.val (x,t)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
    φ.property.1.comp (contDiff_id.prodMk contDiff_const)
  have hcq : HasCompactSupport q :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section φ.property.2.1 t
  have hsq : tsupport q ⊆ D := by
    intro x hx
    exact (φ.property.2.2
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset φ.val t hx)).1
  have hz := PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD q hq hcq hsq
  let M : PParabolic.Sobolev p hD :=
    ⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D q hq hcq, PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p hD hz⟩
  have hvalue : (L t).val.fst = M.val.fst := by
    apply Lp.ext
    have hMq : (M.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q := by
      change (((hq.continuous.memLp_of_hasCompactSupport hcq).restrict D).toLp q : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q
      exact ((hq.continuous.memLp_of_hasCompactSupport hcq).restrict D).coeFn_toLp
    exact (hLv t).trans hMq.symm
  have hLM : L t = M := PParabolic.Sobolev.value_injective p hD hvalue
  have hpair : (L t).val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D q hq hcq := congrArg Subtype.val hLM
  rw [hpair]
  exact hz

private theorem dd2_continuous_graph_path_memLp
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a H : ℝ}
    (P : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H) → PParabolic.MixedGraph p hD) (hPc : Continuous P) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let PC : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), PParabolic.MixedGraph p hD) := ⟨P,hPc⟩
  let _ : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a (a + H)) (PParabolic.MixedGraph p hD) :=
    ⟨Or.inl inferInstance⟩
  apply MemLp.of_bound (hPc.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a (a + H))).stronglyMeasurable.aestronglyMeasurable ‖PC‖
  filter_upwards [] with t
  exact ContinuousMap.norm_coe_le_norm PC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)

private theorem dd2_mixed_graph_path
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a H : ℝ}
    (z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD) (hzc : Continuous z)
    (Q : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (hshare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
      ((z t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Q t : PParabolic.Space n → ℝ)) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H) → PParabolic.MixedGraph p hD,
      Continuous P ∧ ∀ t, (P t).val.fst = z t.val ∧ (P t).val.snd = Q t := by
  let P : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H) → PParabolic.MixedGraph p hD := fun t =>
    ⟨WithLp.toLp 1 (z t.val,Q t),hshare t⟩
  have hPc : Continuous P := by
    apply Continuous.subtype_mk
    exact (WithLp.prod_continuous_toLp 1 _ _).comp
      ((hzc.comp continuous_subtype_val).prodMk Q.continuous)
  exact ⟨P,hPc,fun _ => ⟨rfl,rfl⟩⟩

private theorem dd2_smooth_joint_zeroTrace_profile
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) :
    ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      Continuous z ∧
      (∀ t, ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t)) ∧
      ∀ t, ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t) := by
  obtain ⟨L,hLc,hLv,hLg⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth p hD hDb φ.val
      φ.property.1 φ.property.2.1
  have htrace (t : ℝ) : (L t).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD :=
    dd2_smooth_section_zeroTrace p hD φ L hLv t
  let z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD := fun t => ⟨(L t).val,htrace t⟩
  have hzc : Continuous z := (continuous_subtype_val.comp hLc).subtype_mk _
  refine ⟨z,hzc,hLv,?_⟩
  intro t
  filter_upwards [hLg t] with x hx
  change (L t).val.snd x = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t)
  rw [hx]
  apply PiLp.ext
  intro i
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
    (φ.property.1.differentiable (by simp)) x t (PParabolic.FunctionSpaces.Internal.basisVec i)

private theorem dd2_smooth_joint_test_components
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) :
    ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD, ∃ Q : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H),
      Continuous z ∧
      (∀ t, ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t)) ∧
      (∀ t, ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t)) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => φ.val (x,t.val) := by
  obtain ⟨z,hzc,hzv,hzg⟩ := dd2_smooth_joint_zeroTrace_profile p hD hDb φ
  let Fφ : PParabolic.Existence.Replacement.SmoothLifting D a (a + H) :=
    ⟨φ.val,univ,isOpen_univ,subset_univ _,φ.property.1.contDiffOn⟩
  obtain ⟨Q,hQ⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb Fφ
  exact ⟨z,Q,hzc,hzv,hzg,hQ⟩

/-- A compact smooth joint test gives a continuous path in the actual mixed
zero-trace/L² graph, with its value and spatial gradient identified. -/
private theorem dd2_smooth_joint_test_graph_path
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H) → PParabolic.MixedGraph p hD,
      Continuous P ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (P t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => φ.val (x,t.val)) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (hD := hD) (P t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val) := by
  classical
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  obtain ⟨z,Q,hzc,hzv,hzg,hQ⟩ := dd2_smooth_joint_test_components p hD hDb φ
  have hshare (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H)) :
      ((z t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Q t : PParabolic.Space n → ℝ) :=
    (hzv t.val).trans (hQ t).symm
  obtain ⟨P,hPc,hP⟩ := dd2_mixed_graph_path p hD z hzc Q hshare
  refine ⟨P,hPc,?_,?_⟩
  · intro t
    change ((P t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    rw [(hP t).2]
    exact hQ t
  · intro t
    filter_upwards [hzg t.val] with x hx
    change (P t).val.fst.val.snd x = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)
    rw [(hP t).1]
    exact hx

/-- Every compact smooth joint test is an admissible mixed graph Bochner
test, with its original value and spatial gradient on every time slice. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_in_X
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) :
    ∃ ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD,
      MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => φ.val (x,t.val)) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (hD := hD) (ψ t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val) := by
  obtain ⟨P,hPc,hPv,hPg⟩ := Wiener.Resolutivity.Dirichlet.dd2_smooth_joint_test_graph_path p hD hDb φ
  refine ⟨fun t => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),Wiener.Resolutivity.Dirichlet.dd2_continuous_graph_path_memLp p hD P hPc,?_,?_⟩
  · intro t
    exact hPv (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  · intro t
    exact hPg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)

/-- The actual value sections of a compact smooth joint test form a C¹ L²
path, whose derivative is the test's physical time derivative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1
    {n : ℕ} {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    {a H : ℝ} (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) :
    ∃ Q : ℝ → PParabolic.FunctionSpaces.ValueLp D, ContDiff ℝ 1 Q ∧
      (∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t)) ∧
      ∀ t, ((deriv Q t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let f : C_c(PParabolic.Space n × ℝ,ℝ) := ⟨⟨φ.val,φ.property.1.continuous⟩,φ.property.2.1⟩
  let q := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection f
  have hq := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection_C1 f φ.property.1
  let T : (PParabolic.Space n →ᵇ ℝ) →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
    BoundedContinuousFunction.toLp 2 (PParabolic.FunctionSpaces.spatialMeasure D) ℝ
  let Q : ℝ → PParabolic.FunctionSpaces.ValueLp D := fun t => T (q t)
  have hQc : ContDiff ℝ 1 Q := T.contDiff.comp hq.1
  have hQd (t : ℝ) : deriv Q t = T (deriv q t) := by
    exact (T.hasFDerivAt.comp_hasDerivAt t
      ((hq.1.differentiable (by norm_num) t).hasDerivAt)).deriv
  refine ⟨Q,hQc,?_,?_⟩
  · intro t
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (PParabolic.FunctionSpaces.spatialMeasure D) ℝ (q t)] with x hx
    exact hx.trans (show q t x = φ.val (x,t) from
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection_apply f t x)
  · intro t
    rw [hQd]
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (PParabolic.FunctionSpaces.spatialMeasure D) ℝ (deriv q t)] with x hx
    exact hx.trans (hq.2 t x)

private theorem dd2_compact_smooth_value_path_C1
    {n : ℕ} {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    ∃ Q : ℝ → PParabolic.FunctionSpaces.ValueLp D, ContDiff ℝ 1 Q ∧
      (∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t)) ∧
      ∀ t, ((deriv Q t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f (x,t) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let fC : C_c(PParabolic.Space n × ℝ,ℝ) := ⟨⟨f,hf.continuous⟩,hcf⟩
  let q := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection fC
  have hq := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection_C1 fC hf
  let T : (PParabolic.Space n →ᵇ ℝ) →L[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
    BoundedContinuousFunction.toLp 2 (PParabolic.FunctionSpaces.spatialMeasure D) ℝ
  let Q : ℝ → PParabolic.FunctionSpaces.ValueLp D := fun t => T (q t)
  have hQc : ContDiff ℝ 1 Q := T.contDiff.comp hq.1
  have hQd (t : ℝ) : deriv Q t = T (deriv q t) := by
    exact (T.hasFDerivAt.comp_hasDerivAt t
      ((hq.1.differentiable (by norm_num) t).hasDerivAt)).deriv
  refine ⟨Q,hQc,?_,?_⟩
  · intro t
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (PParabolic.FunctionSpaces.spatialMeasure D) ℝ (q t)] with x hx
    exact hx.trans (show q t x = f (x,t) from
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.compactSection_apply fC t x)
  · intro t
    rw [hQd]
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (PParabolic.FunctionSpaces.spatialMeasure D) ℝ (deriv q t)] with x hx
    exact hx.trans (hq.2 t x)

private theorem dd2_lift_C1_sections
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a H : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) :
    ∃ P : ℝ → PParabolic.FunctionSpaces.ValueLp D, ContDiff ℝ 1 P ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), (P t.val : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => F.toFun (x,t.val)) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ((deriv P t.val : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F · (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
  obtain ⟨G,hG,hGc,hGeq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨P,hPc,hPv,hPd⟩ := dd2_compact_smooth_value_path_C1 hDb G hG hGc
  refine ⟨P,hPc,?_,?_⟩
  · intro t
    filter_upwards [hPv t.val,ae_restrict_mem hD.measurableSet] with x hx hxD
    have hnear := hGeq (x,t.val) ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩
    exact hx.trans hnear.eq_of_nhds
  · intro t
    filter_upwards [hPd t.val,ae_restrict_mem hD.measurableSet] with x hx hxD
    have hnear := hGeq (x,t.val) ⟨subset_closure hxD,⟨t.property.1.le,t.property.2.le⟩⟩
    rw [hx]
    change (fderiv ℝ G (x,t.val)) (0,1) = (fderiv ℝ F.toFun (x,t.val)) (0,1)
    rw [hnear.fderiv_eq]

/-- The C¹ Hilbert-valued test path has its ordinary distributional time
derivative against every fixed mixed-graph vector. -/
private theorem dd2_C1_value_path_distributional_derivative
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D) (hQ : ContDiff ℝ 1 Q)
    (z : PParabolic.MixedGraph p hD) (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a (a + H)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (Q t.val) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) *
      deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (deriv Q t.val) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) *
        θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  let J : ℝ → ℝ := fun t => inner ℝ (Q t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)
  let K : ℝ → ℝ := fun t => inner ℝ (deriv Q t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)
  have hJd (t : ℝ) : HasDerivAt J (K t) t := by
    let L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ := innerSL ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)
    have h := L.hasFDerivAt.comp_hasDerivAt t ((hQ.differentiable (by norm_num) t).hasDerivAt)
    have hJ : (fun s => L (Q s)) = J := by
      funext s
      change inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) (Q s) =
        inner ℝ (Q s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)
      exact real_inner_comm (Q s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)
    have hK : L (deriv Q t) = K t := by
      change inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) (deriv Q t) =
        inner ℝ (deriv Q t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)
      exact real_inner_comm (deriv Q t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)
    change HasDerivAt (fun s => L (Q s)) (L (deriv Q t)) t at h
    rw [hJ,hK] at h
    exact h
  have hJc : Continuous J := hQ.continuous.inner continuous_const
  have hKc : Continuous K := (hQ.continuous_deriv (by norm_num)).inner continuous_const
  have hθdc : Continuous (deriv θ) := hθ.continuous_deriv (by norm_num)
  have hIBP := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := J) (u' := K) (v := θ) (v' := deriv θ)
    (fun t _ => hJd t) (fun t _ => (hθ.differentiable (by norm_num) t).hasDerivAt)
    ((hJc.mul hθdc).integrable_of_hasCompactSupport hcθ.deriv.mul_left)
    ((hKc.mul hθ.continuous).integrable_of_hasCompactSupport hcθ.mul_left)
    ((hJc.mul hθ.continuous).integrable_of_hasCompactSupport hcθ.mul_left)
  have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), J t.val * deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : ℝ, J t * deriv θ t := by
    calc
      _ = ∫ t in Ioo a (a + H), J t * deriv θ t :=
        PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => J t * deriv θ t)
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [deriv_of_notMem_tsupport (fun h => ht (hsθ h)),mul_zero]
  have hright : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), K t.val * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : ℝ, K t * θ t := by
    calc
      _ = ∫ t in Ioo a (a + H), K t * θ t :=
        PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => K t * θ t)
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hsθ h)),mul_zero]
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), J t.val * deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) = _
  rw [hleft,hright]
  exact hIBP

/-- The C¹ test-value path has the canonical graph-dual derivative, in the
actual dual Bochner space and with its fixed-vector time identity. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_value_path_graph_dual
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D) (hQ : ContDiff ℝ 1 Q) :
    ∃ B : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp B p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
      (∀ t z, B t z = inner ℝ (deriv Q t.val) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)) ∧
      ∀ (z : PParabolic.MixedGraph p hD) (θ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a (a + H) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (Q t.val) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) *
          deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), B t z * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
    exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
      (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
      inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
      inferInstance (RingHom.id ℝ) inferInstance
  let A := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
  let B : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD) := fun t => A (deriv Q t.val)
  let BC : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
    ⟨fun t => A (deriv Q t.val),
      A.continuous.comp ((hQ.continuous_deriv (by norm_num)).comp continuous_subtype_val)⟩
  have hBm : MemLp B p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
    let _ : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a (a + H))
        (StrongDual ℝ (PParabolic.MixedGraph p hD)) := ⟨Or.inl inferInstance⟩
    have hcont : Continuous B := by
      dsimp only [B]
      exact A.continuous.comp ((hQ.continuous_deriv (by norm_num)).comp continuous_subtype_val)
    apply MemLp.of_bound hcont.stronglyMeasurable.aestronglyMeasurable ‖BC‖
    filter_upwards [] with t
    exact ContinuousMap.norm_coe_le_norm BC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  refine ⟨B,hBm,?_,?_⟩
  · intro t z
    exact PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) _ _
  · intro z θ hθ hcθ hsθ
    simpa only [B,A,PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply] using
      Wiener.Resolutivity.Dirichlet.dd2_C1_value_path_distributional_derivative p hD Q hQ z θ hθ hcθ hsθ

private theorem dd2_graph_path_weak
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (d : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) = W.interior t)
    (hder : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD W d) :
    ∀ (v : PParabolic.MixedGraph p hD) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a (a + H) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), d t v * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  intro v θ hθ hcθ hsθ
  have heq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t))
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (W.interior t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
    apply integral_congr_ae
    filter_upwards [hshare] with t ht
    rw [ht]
  rw [heq]
  have h := hder.test v θ hθ hcθ hsθ
  linarith only [h]

/-- The Lions–Magenes energy identity applies to the original mixed graph path
and its continuous L² representative. -/
private theorem dd2_graph_path_energy
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (hH : 0 < H)
    (u : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (d : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) = W.interior t)
    (hder : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD W d) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), s.val ≤ t.val →
      (1/2 : ℝ) * ‖W t‖^2 - (1/2 : ℝ) * ‖W s‖^2 =
        ∫ τ, d τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  obtain ⟨V,hV,_hUnique⟩ := PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent
    (p := p) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (lt_add_of_pos_right a hH) hu hd
      (dd2_graph_path_weak p hD u W d hshare hder)
  have hVW : V = W := by
    apply PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_hpath_ext_of_ae hH V W
    filter_upwards [hV.1,hshare] with t hv hw
    exact hv.symm.trans hw
  rw [hVW] at hV
  exact hV.2.2

private theorem dd2_dual_pairing_sub_integral
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) (d e : α → StrongDual ℝ X) (u v : α → X)
    (hdu : Integrable (fun x => d x (u x)) μ)
    (hdv : Integrable (fun x => d x (v x)) μ)
    (heu : Integrable (fun x => e x (u x)) μ)
    (hev : Integrable (fun x => e x (v x)) μ) :
    (∫ x, (d x - e x) (u x - v x) ∂μ) =
      (∫ x, d x (u x) ∂μ) - (∫ x, d x (v x) ∂μ) -
      (∫ x, e x (u x) ∂μ) + ∫ x, e x (v x) ∂μ := by
  have h1 := integral_sub hdu hdv
  have h2 := integral_sub (hdu.sub hdv) heu
  have h3 := integral_add ((hdu.sub hdv).sub heu) hev
  simp only [Pi.sub_apply] at h2 h3
  have hpoint : (∫ x, (d x - e x) (u x - v x) ∂μ) =
      ∫ x, (d x (u x) - d x (v x) - e x (u x) + e x (v x)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [sub_apply,map_sub]
    ring
  rw [hpoint]
  linarith only [h1,h2,h3]

/-- Polarizing the Lions–Magenes energy identity gives the product rule for two
actual mixed-graph paths and their continuous L² representatives. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_graph_path_product
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (hH : 0 < H)
    (u v : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (W V : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (d e : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)))
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)))
    (he : MemLp e p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)))
    (hWu : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u τ) = W.interior τ)
    (hVv : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v τ) = V.interior τ)
    (hW : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD W d) (hV : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD V e)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H)) (hst : s.val ≤ t.val) :
    inner ℝ (W t) (V t) - inner ℝ (W s) (V s) =
      (∫ τ, d τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
        ∫ τ, e τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  have hshare : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((u-v) τ) = (W-V).interior τ := by
    filter_upwards [hWu,hVv] with τ h₁ h₂
    change PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u τ-v τ) = W.interior τ - V.interior τ
    rw [map_sub,h₁,h₂]
  have hder := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2_graphDerivative_sub p hD W V d e hd he hW hV
  have hdiff := Wiener.Resolutivity.Dirichlet.dd2_graph_path_energy p hD hH (u-v) (W-V) (d-e)
    (hu.sub hv) (hd.sub he) hshare hder s t hst
  have hfirst := Wiener.Resolutivity.Dirichlet.dd2_graph_path_energy p hD hH u W d hu hd hWu hW s t hst
  have hsecond := Wiener.Resolutivity.Dirichlet.dd2_graph_path_energy p hD hH v V e hv he hVv hV s t hst
  have hdu := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hu).integrableOn (s := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)
  have hdv := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hv).integrableOn (s := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)
  have heu := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p he hu).integrableOn (s := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)
  have hev := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p he hv).integrableOn (s := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t)
  have hexpand : (∫ τ, (d-e) τ ((u-v) τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      (∫ τ, d τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) -
      (∫ τ, d τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) -
      (∫ τ, e τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
      ∫ τ, e τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
    Wiener.Resolutivity.Dirichlet.dd2_dual_pairing_sub_integral (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) d e u v hdu hdv heu hev
  rw [hexpand] at hdiff
  change (1/2 : ℝ) * ‖W t - V t‖^2 - (1/2 : ℝ) * ‖W s - V s‖^2 = _ at hdiff
  have hns := norm_sub_sq_real (W s) (V s)
  have hnt := norm_sub_sq_real (W t) (V t)
  nlinarith only [hdiff,hfirst,hsecond,hns,hnt]

private theorem dd2_C1_test_path_data
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D) (hQ : ContDiff ℝ 1 Q) :
    ∃ V : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H),
    ∃ B : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD),
      MemLp B p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
      (∀ t, V t = Q t.val) ∧
      (∀ t z, B t z = inner ℝ (deriv Q t.val) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)) ∧
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD V B := by
  have hBex := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_value_path_graph_dual n p D hD a H Q hQ
  obtain ⟨B,hBm,hBval,hBdist⟩ := hBex
  let V : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H) := ⟨fun t => Q t.val,hQ.continuous.comp continuous_subtype_val⟩
  have hVder : PParabolic.Existence.Internal.Resolutivity.Dirichlet.HasDD2GraphDerivative p hD V B := by
    refine ⟨?_⟩
    intro z θ hθ hcθ hsθ
    exact hBdist z θ hθ hcθ hsθ
  exact ⟨V,B,hBm,fun _ => rfl,hBval,hVder⟩

private theorem dd2_full_time_slice {a H : ℝ} (hH : 0 < H) :
    PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH))
      (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH)) = PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
  let hab : a < a + H := lt_add_of_pos_right a hH
  change (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)).restrict (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.terminalTime hab)) = _
  have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.terminalTime hab) = univ := by
    ext t
    exact iff_true_intro ⟨t.property.1,t.property.2.le⟩
  rw [hs,Measure.restrict_univ]

private theorem dd2_graph_product_zero_endpoints
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (hH : 0 < H)
    (u v : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (W V : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (d e : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hV0 : V (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)) = 0)
    (hV1 : V (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH)) = 0)
    (hp : inner ℝ (W (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH)))
          (V (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH))) -
        inner ℝ (W (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)))
          (V (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH))) =
        (∫ τ, d τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH))
          (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH))) +
        ∫ τ, e τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH))
          (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right a hH))) :
    (∫ τ, d τ (v τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      -(∫ τ, e τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  rw [hV0,hV1] at hp
  simp only [inner_zero_right,sub_self] at hp
  have hm := @dd2_full_time_slice a H hH
  have hA := congrArg (fun μ : Measure (PParabolic.FunctionSpaces.Evolution.Time a (a + H)) => ∫ τ, d τ (v τ) ∂μ) hm
  have hB := congrArg (fun μ : Measure (PParabolic.FunctionSpaces.Evolution.Time a (a + H)) => ∫ τ, e τ (u τ) ∂μ) hm
  have hsum := congrArg₂ (fun x y : ℝ => x + y) hA.symm hB.symm
  have hz := hsum.trans hp.symm
  linarith only [hz]

private theorem dd2_C1_dual_path_integral
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (u : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H)) (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (B : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hB : ∀ t z, B t z = inner ℝ (deriv Q t.val) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) = W.interior t) :
    (∫ t, B t (u t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (deriv Q t.val) (W.interior t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
  apply integral_congr_ae
  filter_upwards [hshare] with t ht
  rw [hB,ht]

/-- A compact-endpoint C¹ Hilbert test with its matching graph path can be
integrated by parts against the graph derivative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_graph_test_time_identity
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)))
    (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D) (hQ : ContDiff ℝ 1 Q)
    (hψQ : ∀ t, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) = Q t.val)
    (hQa : Q a = 0) (hQb : Q (a + H) = 0) :
    (∫ t, S.derivative t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (deriv Q t.val) (S.path.interior t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  have hData := @Wiener.Resolutivity.Dirichlet.dd2_C1_test_path_data n p D hD a H Q hQ
  obtain ⟨V,B,hBm,hV,hBval,hVder⟩ := hData
  have hVshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) = V.interior t := by
    filter_upwards [] with t
    exact (hψQ t).trans (hV (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
  let hab : a < a + H := lt_add_of_pos_right a hH
  have hV0 : V (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 := (hV (PParabolic.FunctionSpaces.Evolution.initialTime hab)).trans hQa
  have hV1 : V (PParabolic.FunctionSpaces.Evolution.terminalTime hab) = 0 := (hV (PParabolic.FunctionSpaces.Evolution.terminalTime hab)).trans hQb
  have hp := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_graph_path_product n p D hD a H hH S.correction ψ S.path V S.derivative B
    S.correctionMemLp hψ S.derivativeMemLp hBm S.pathRep hVshare
    S.pathDerivative hVder (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.terminalTime hab) hab.le
  have hprod := @Wiener.Resolutivity.Dirichlet.dd2_graph_product_zero_endpoints n p D hD a H hH
    S.correction ψ S.path V S.derivative B hV0 hV1 hp
  have hBint := @Wiener.Resolutivity.Dirichlet.dd2_C1_dual_path_integral n p D hD a H S.correction S.path Q B hBval S.pathRep
  rw [hBint] at hprod
  exact hprod

private theorem dd2_test_value_path_zero_endpoints
    {n : ℕ} {D : Set (PParabolic.Space n)} {a H : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)))
    (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hQ : ∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t)) :
    Q a = 0 ∧ Q (a + H) = 0 := by
  have hzero (t : ℝ) (ht : t = a ∨ t = a + H) (x : PParabolic.Space n) : φ.val (x,t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have htime := (φ.property.2.2 hm).2
    rcases ht with ht | ht
    · linarith only [ht,htime.1]
    · linarith only [ht,htime.2]
  constructor
  · apply Lp.ext
    filter_upwards [hQ a,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    exact hx.trans ((hzero a (Or.inl rfl) x).trans hz.symm)
  · apply Lp.ext
    filter_upwards [hQ (a + H),Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    exact hx.trans ((hzero (a + H) (Or.inr rfl) x).trans hz.symm)

private theorem dd2_test_time_inner_at_time
    {n : ℕ} {D : Set (PParabolic.Space n)} {a H : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)))
    (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D) (W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (hQd : ∀ t, ((deriv Q t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)) (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
    inner ℝ (deriv Q t.val) (W.interior t) =
      ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * W.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hQd t.val] with x hx
  simp only [RCLike.inner_apply,conj_trivial]
  rw [hx]
  ring

private theorem dd2_test_time_inner_integral
    {n : ℕ} {D : Set (PParabolic.Space n)} {a H : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)))
    (Q : ℝ → PParabolic.FunctionSpaces.ValueLp D) (W : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H))
    (hQd : ∀ t, ((deriv Q t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (deriv Q t.val) (W.interior t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * W.interior t x
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
  apply integral_congr_ae
  exact Eventually.of_forall (dd2_test_time_inner_at_time φ Q W hQd)

/-- The compact smooth test is an admissible graph path, and the
pairing with the graph derivative has the time integration identity for the
correction path. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_time_identity
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) :
    ∃ ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD,
      MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => φ.val (x,t.val)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (hD := hD) (ψ t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∧
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => ∫ x,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
      (∫ t, S.derivative t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x
            ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  have htest := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_in_X n p D hD hDb a H φ
  obtain ⟨ψ,hψ,hψv,hψg⟩ := htest
  have htestPath := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 n D hDb a H φ
  obtain ⟨Q,hQc,hQv,hQd⟩ := htestPath
  obtain ⟨hQa,hQb⟩ := @Wiener.Resolutivity.Dirichlet.dd2_test_value_path_zero_endpoints n D a H φ Q hQv
  have hψQ (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) = Q t.val := by
    apply Lp.ext
    exact (hψv t).trans (hQv t.val).symm
  have htime := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_C1_graph_test_time_identity n p D hD hDb a H hH F S ψ hψ Q hQc hψQ hQa hQb
  have hinner := @Wiener.Resolutivity.Dirichlet.dd2_test_time_inner_integral n D a H φ Q S.path hQd
  let J : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),ℝ) :=
    ⟨fun t => inner ℝ (deriv Q t.val) (S.path t),
      ((hQc.continuous_deriv (by norm_num)).comp continuous_subtype_val).inner S.path.continuous⟩
  have hJi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => J (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
    have hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => J (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 1
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
      apply MemLp.of_bound (J.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a (a + H))).aestronglyMeasurable ‖J‖
      filter_upwards [] with t
      exact ContinuousMap.norm_coe_le_norm J (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    exact hm.integrable le_rfl
  have hpathInt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => ∫ x,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
    hJi.congr (Eventually.of_forall (Wiener.Resolutivity.Dirichlet.dd2_test_time_inner_at_time φ Q S.path hQd))
  refine ⟨ψ,hψ,hψv,hψg,hpathInt,?_⟩
  rw [hinner] at htime
  exact htime

/-- Ordinary integration by parts for two C¹ L² paths, one vanishing at
the endpoints of the source interval. -/
private theorem dd2_C1_value_paths_product_integral
    {n : ℕ} {D : Set (PParabolic.Space n)} {a H : ℝ} (hH : 0 < H)
    (P Q : ℝ → PParabolic.FunctionSpaces.ValueLp D) (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (hQa : Q a = 0) (hQb : Q (a + H) = 0) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (deriv P t.val) (Q t.val) +
      inner ℝ (P t.val) (deriv Q t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) = 0 := by
  let R : ℝ → ℝ := fun t => inner ℝ (P t) (Q t)
  let r : ℝ → ℝ := fun t => inner ℝ (deriv P t) (Q t) + inner ℝ (P t) (deriv Q t)
  have hder (t : ℝ) : HasDerivAt R (r t) t := by
    have h := HasDerivAt.inner ℝ ((hP.differentiable (by norm_num) t).hasDerivAt)
      ((hQ.differentiable (by norm_num) t).hasDerivAt)
    simpa only [R,r,add_comm] using h
  have hr : Continuous r :=
    ((hP.continuous_deriv (by norm_num)).inner hQ.continuous).add
      (hP.continuous.inner (hQ.continuous_deriv (by norm_num)))
  have hftc : (∫ t in a..(a + H), r t) = R (a + H) - R a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hr.intervalIntegrable _ _)
  have hzero : R (a + H) - R a = 0 := by
    simp only [R,hQa,hQb,inner_zero_right,sub_self]
  let hab : a < a + H := lt_add_of_pos_right a hH
  have hs := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice_integral_eq_intervalIntegral (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.terminalTime hab) hab.le r
  have hm := @dd2_full_time_slice a H hH
  have hi := congrArg (fun μ : Measure (PParabolic.FunctionSpaces.Evolution.Time a (a + H)) => ∫ t, r t.val ∂μ) hm
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), r t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) = 0
  calc
    _ = ∫ t, r t.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) (PParabolic.FunctionSpaces.Evolution.terminalTime hab) := hi.symm
    _ = ∫ t in a..(a + H), r t := hs
    _ = R (a + H) - R a := hftc
    _ = 0 := hzero

private theorem dd2_lift_test_pairing_at_time
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)))
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD) (P Q : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hPd : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ((deriv P t.val : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftTimeDerivative F · (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (hQv : ∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t))
    (hψv : ∀ t, (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => φ.val (x,t.val)) (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
    inner ℝ (deriv P t.val) (Q t.val) = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t) := by
  rw [L2.inner_def]
  unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing
  apply integral_congr_ae
  filter_upwards [hPd t,hQv t.val,hψv t] with x hp hq hψ
  simp only [RCLike.inner_apply,conj_trivial]
  rw [hp,hq,hψ]
  ring

private theorem dd2_lift_test_time_derivative_at_time
    {n : ℕ} {D : Set (PParabolic.Space n)} {a H : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) (P Q : ℝ → PParabolic.FunctionSpaces.ValueLp D)
    (hPv : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), (P t.val : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => F.toFun (x,t.val))
    (hQd : ∀ t, ((deriv Q t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t)) (t : PParabolic.FunctionSpaces.Evolution.Time a (a + H)) :
    inner ℝ (P t.val) (deriv Q t.val) =
      ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hPv t,hQd t.val] with x hp hq
  simp only [RCLike.inner_apply,conj_trivial]
  rw [hp,hq]

/-- The actual smooth lift's forcing pairing integrates by parts in time
against the same compact smooth joint test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_lift_test_time_identity
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)))
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (hψv : ∀ t, (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (ψ t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => φ.val (x,t.val)) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) *
      F.toFun (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
    (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) *
        F.toFun (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) := by
  have hPs := @Wiener.Resolutivity.Dirichlet.dd2_lift_C1_sections n D hD hDb a H F
  obtain ⟨P,hPc,hPv,hPd⟩ := hPs
  have hQs := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 n D hDb a H φ
  obtain ⟨Q,hQc,hQv,hQd⟩ := hQs
  obtain ⟨hQa,hQb⟩ := @Wiener.Resolutivity.Dirichlet.dd2_test_value_path_zero_endpoints n D a H φ Q hQv
  have hsum := @Wiener.Resolutivity.Dirichlet.dd2_C1_value_paths_product_integral n D a H hH P Q hPc hQc hQa hQb
  have hAc : Continuous (fun t => inner ℝ (deriv P t) (Q t)) :=
    (hPc.continuous_deriv (by norm_num)).inner hQc.continuous
  have hBc : Continuous (fun t => inner ℝ (P t) (deriv Q t)) :=
    hPc.continuous.inner (hQc.continuous_deriv (by norm_num))
  have hAi := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := a) (T := a + H) hAc 1).integrable le_rfl
  have hBi := (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := a) (T := a + H) hBc 1).integrable le_rfl
  have hFint : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a + H) => ∫ x,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
    hBi.congr (Eventually.of_forall (@Wiener.Resolutivity.Dirichlet.dd2_lift_test_time_derivative_at_time n D a H F φ P Q hPv hQd))
  have hsplit := integral_add hAi hBi
  have hAeq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (deriv P t.val) (Q t.val)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact @Wiener.Resolutivity.Dirichlet.dd2_lift_test_pairing_at_time n p D hD a H F φ ψ P Q hPd hQv hψv t
  have hBeq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), inner ℝ (P t.val) (deriv Q t.val)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact @Wiener.Resolutivity.Dirichlet.dd2_lift_test_time_derivative_at_time n D a H F φ P Q hPv hQd t
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), (fun t => inner ℝ (deriv P t.val) (Q t.val)) t +
      (fun t => inner ℝ (P t.val) (deriv Q t.val)) t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) = 0 at hsum
  rw [hsplit,hAeq,hBeq] at hsum
  exact ⟨hFint,by linarith only [hsum]⟩

private theorem dd2_lifted_flux_test_sections
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H)))
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD)
    (hψg : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2GraphGradient p (hD := hD) (ψ t) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F S.correction t (ψ t) =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (g (x,t.val))) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val))
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  filter_upwards [hg] with t ht
  unfold PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing
  apply integral_congr_ae
  filter_upwards [ht,hψg t] with x hx hψ
  rw [← hx,hψ]

private theorem dd2_lifted_value_test_sections
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => S.path.interior t x + F.toFun (x,t.val))
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * u (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        (∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D) +
        ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  have hQs := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_test_value_path_C1 n D hDb a H φ
  obtain ⟨Q,_hQc,_hQv,hQd⟩ := hQs
  have hPs := @dd2_lift_C1_sections n D hD hDb a H F
  obtain ⟨P,_hPc,hPv,_hPd⟩ := hPs
  filter_upwards [hu] with t ht
  have hφt : MemLp (fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (Lp.memLp (deriv Q t.val)).ae_eq (hQd t.val)
  have hFt : MemLp (fun x => F.toFun (x,t.val)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (Lp.memLp (P t.val)).ae_eq (hPv t)
  have hpath : Integrable (fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x)
      (PParabolic.FunctionSpaces.spatialMeasure D) := hφt.integrable_mul (Lp.memLp (S.path.interior t))
  have hF : Integrable (fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val))
      (PParabolic.FunctionSpaces.spatialMeasure D) := hφt.integrable_mul hFt
  calc
    _ = ∫ x, (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x +
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      rw [hx]
      ring
    _ = _ := integral_add hpath hF

private theorem dd2_weak_integrand_fubini
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    {a H : ℝ} (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) u g)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) :
    (∫ y in D ×ˢ Ioo a (a + H), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ.val y) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * u (x,t.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x,
        inner ℝ (PParabolic.Equation.pFlux p (g (x,t.val))) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val))
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a + H)
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let _ : IsFiniteMeasure (volume.restrict (Ioo a (a + H))) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo a (a + H)))))
  let A : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y * u y
  let B : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)
  let _ : ENNReal.HolderTriple p.dual.q p.q 1 := p.holder_conjugate.symm
  have ht : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) p.dual.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q μ
  have hA : Integrable A μ := ht.integrable_mul henergy.value_memLp
  have hB : Integrable B μ := PParabolic.Equation.Internal.integrable_pFlux_inner p henergy.gradient_memLp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q μ)
  have hAprod : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) => A (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr (memLp_one_iff_integrable.mpr hA))
  have hBprod : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) => B (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr (memLp_one_iff_integrable.mpr hB))
  have hmeasure : μ = volume.restrict (D ×ˢ Ioo a (a + H)) := by
    dsimp [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [Measure.prod_restrict,Measure.volume_eq_prod]
  rw [← hmeasure]
  have hfun : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ.val = -A + B := by
    funext y
    dsimp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,A,B]
    ring
  rw [hfun]
  change (∫ y, (-A) y + B y ∂μ) = _
  rw [integral_add hA.neg hB]
  change (∫ y, -A y ∂μ) + (∫ y, B y ∂μ) = _
  rw [integral_neg]
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a (a + H) A,
    ← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a (a + H) B]
  have hAf : (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H), A (y.1,y.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x, A (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) :=
    integral_prod_symm _ hAprod
  have hBf : (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H), B (y.1,y.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x, B (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) :=
    integral_prod_symm _ hBprod
  rw [hAf,hBf]

private theorem dd2_lifted_weak_test_zero
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) u g)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
      (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a (a + H))) :
    (∫ y in D ×ˢ Ioo a (a + H), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ.val y) = 0 := by
  have htest := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_joint_test_time_identity n p D hD hDb a H hH F S φ
  obtain ⟨ψ,hψ,hψv,hψg,hpathInt,htime⟩ := htest
  obtain ⟨hFint,hforce⟩ := @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_smooth_lift_test_time_identity n p D hD hDb a H hH F φ ψ hψv
  have heq := S.weakEquation.test ψ hψ
  have hu : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => S.path.interior t x + F.toFun (x,t.val)) := hshare.mono (fun _ h => h.1)
  have hg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t :=
    hshare.mono (fun _ h => h.2)
  have hvSect := @dd2_lifted_value_test_sections n p D hD hDb a H hH F S u hu φ
  have hgSect := @dd2_lifted_flux_test_sections n p D hD hDb a H hH F S g hg φ ψ hψg
  have hValue : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * u (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) +
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H),
          (∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * S.path.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D) +
          (∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) * F.toFun (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := integral_congr_ae hvSect
      _ = _ := integral_add hpathInt hFint
  have hFlux : (∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedFluxPairing p F S.correction t (ψ t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a (a + H), ∫ x,
        inner ℝ (PParabolic.Equation.pFlux p (g (x,t.val))) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val))
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H) := integral_congr_ae hgSect
  rw [dd2_weak_integrand_fubini p hDb u g henergy φ]
  linarith only [heq.2.2.2,htime,hforce,hValue,hFlux]

/-- A graph-energy solution with its smooth lift is a weak
solution on the full open cylinder, for the same path value and gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_energy_lift_isWeakSolutionOn
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) :
    ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) u g ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a + H)) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioo a (a + H)) u g ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => S.path.interior t x + F.toFun (x,t.val)) ∧
        (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S.correction t := by
  obtain ⟨u,g,henergy,hlocal,hcoherent,hshare⟩ :=
    Wiener.Resolutivity.Dirichlet.dd2_energy_lift_local_sobolev p hD hDb hH F S
  have hWeak : PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a + H)) u := by
    refine ⟨hlocal,g,hcoherent,?_⟩
    intro φ
    exact Wiener.Resolutivity.Dirichlet.dd2_lifted_weak_test_zero p hD hDb hH F S u g henergy hshare φ
  exact ⟨u,g,henergy,hWeak,hcoherent,hshare⟩

private theorem dd2_ae_product_le_of_sections
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f g : α × β → ℝ) (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) ≤ g (x,t)) :
    ∀ᵐ y ∂μ.prod ν, f y ≤ g y := by
  let F := hf.mk f
  let G := hg.mk g
  have hfF : f =ᵐ[μ.prod ν] F := hf.ae_eq_mk
  have hgG : g =ᵐ[μ.prod ν] G := hg.ae_eq_mk
  have hFs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) = F (x,t) := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfF
  have hGs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, g (x,t) = G (x,t) := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hgG
  have hm : MeasurableSet {y : α × β | F y ≤ G y} :=
    measurableSet_le hf.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable
  have hFGs : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, F (x,t) ≤ G (x,t) := by
    filter_upwards [hsec,hFs,hGs] with t ht hft hgt
    filter_upwards [ht,hft,hgt] with x hx hfx hgx
    rw [← hfx,← hgx]
    exact hx
  have hFG : ∀ᵐ y ∂μ.prod ν, F y ≤ G y :=
    (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hFGs)
  filter_upwards [hFG,hfF,hgG] with y hy hfy hgy
  rw [hfy,hgy]
  exact hy

/-- Sectionwise source bounds and the sandwich transfer to the actual
product cylinder for the same jointly measurable energy representative. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_section_bounds_to_cylinder
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {a H : ℝ}
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) u g)
    (B : PParabolic.Space n × ℝ → ℝ) (hB : Continuous B) (c ε M : ℝ)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |u (x,t.val)| ≤ M)
    (hsandwich : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      c - ε - B (x,t.val) ≤ u (x,t.val) ∧ u (x,t.val) ≤ c + ε + B (x,t.val)) :
    (∀ᵐ y ∂volume.restrict (D ×ˢ Ioo a (a + H)), |u y| ≤ M) ∧
    ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo a (a + H)),
      c - ε - B y ≤ u y ∧ u y ≤ c + ε + B y := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)
  let uT : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ := fun y => u (y.1,y.2.val)
  let BT : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ := fun y => B (y.1,y.2.val)
  have huT : AEStronglyMeasurable uT (μ.prod ν) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr henergy.value_memLp).aestronglyMeasurable
  have hBT : Continuous BT := hB.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have habs : AEStronglyMeasurable (fun y => |uT y|) (μ.prod ν) := by
    simpa only [Real.norm_eq_abs] using huT.norm
  have hlow : AEStronglyMeasurable (fun y => c - ε - BT y) (μ.prod ν) :=
    (continuous_const.sub hBT).aestronglyMeasurable
  have hhigh : AEStronglyMeasurable (fun y => c + ε + BT y) (μ.prod ν) :=
    (continuous_const.add hBT).aestronglyMeasurable
  have hbprod : ∀ᵐ y ∂μ.prod ν, |uT y| ≤ M :=
    Wiener.Resolutivity.Dirichlet.dd2_ae_product_le_of_sections μ ν _ _ habs aestronglyMeasurable_const hbound
  have hlsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, c - ε - BT (x,t) ≤ uT (x,t) :=
    hsandwich.mono (fun _ h => h.mono (fun _ h' => h'.1))
  have hrsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, uT (x,t) ≤ c + ε + BT (x,t) :=
    hsandwich.mono (fun _ h => h.mono (fun _ h' => h'.2))
  have hlprod := Wiener.Resolutivity.Dirichlet.dd2_ae_product_le_of_sections μ ν _ _ hlow huT hlsec
  have hrprod := Wiener.Resolutivity.Dirichlet.dd2_ae_product_le_of_sections μ ν _ _ huT hhigh hrsec
  have hbraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a + H), |u y| ≤ M :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hbprod
  have hlraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a + H), c - ε - B y ≤ u y :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hlprod
  have hrraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a + H), u y ≤ c + ε + B y :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hrprod
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (a + H) = volume.restrict (D ×ˢ Ioo a (a + H)) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,Measure.volume_eq_prod]
  rw [← hm]
  exact ⟨hbraw,hlraw.and hrraw⟩

/-- Continuity of the actual barrier and the full-range representative turn
the late-index a.e. sandwich into the boundary limsup estimate. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_neighborhood_node
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) {a b δ : ℝ}
    (f : PParabolic.Space n × ℝ → ℝ) (ζ : PParabolic.Space n × ℝ)
    (ε : ℝ) (u : ℕ → PParabolic.Space n × ℝ → ℝ) (J : ℕ)
    (B : PParabolic.Space n × ℝ → ℝ)
    (hBcont : Continuous B)
    (hBnonneg : ∀ z ∈ D ×ˢ Ioo a (b + δ), 0 ≤ B z)
    (hBzero : B ζ = 0)
    (hWeak : ∀ j, J ≤ j → PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b + δ)) (u j))
    (hUniformBound : ∃ M : ℝ, 0 ≤ M ∧
      ∀ j, J ≤ j → ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a (b + δ)), |u j z| ≤ M)
    (hSandwich : ∀ j, J ≤ j →
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a (b + δ)),
        f ζ - ε - B z ≤ u j z ∧ u j z ≤ f ζ + ε + B z) :
    ∃ v : {j : ℕ // J ≤ j} → PParabolic.Space n × ℝ → ℝ,
      (∀ j : {j : ℕ // J ≤ j},
        ContinuousOn (v j) (D ×ˢ Ioo a (b + δ)) ∧
        v j =ᵐ[volume.restrict (D ×ˢ Ioo a (b + δ))] u j.val ∧
        ∀ w : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn w (D ×ˢ Ioo a (b + δ)) →
          w =ᵐ[volume.restrict (D ×ˢ Ioo a (b + δ))] u j.val →
          ∀ z ∈ D ×ˢ Ioo a (b + δ), v j z = w z) ∧
      (∀ j (hj : J ≤ j), ∀ z ∈ D ×ˢ Ioo a (b + δ),
        f ζ - ε - B z ≤ v ⟨j, hj⟩ z ∧ v ⟨j, hj⟩ z ≤ f ζ + ε + B z) ∧
      (∀ η : ℝ, 0 < η →
        ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ ζ ∈ N ∧
          (∀ z ∈ N, B z < η) ∧
          ∀ j (hj : J ≤ j), ∀ z ∈ N ∩ (D ×ˢ Ioo a (b + δ)),
            |v ⟨j, hj⟩ z - f ζ| ≤ ε + η) ∧
      (∀ j (hj : J ≤ j) η, 0 < η →
        Filter.limsup (fun z => ((|v ⟨j, hj⟩ z - f ζ| : ℝ) : EReal))
          (𝓝[D ×ˢ Ioo a (b + δ)] ζ) ≤ ((ε + η : ℝ) : EReal)) ∧
      ∀ j (hj : J ≤ j),
        Filter.limsup (fun z => ((|v ⟨j, hj⟩ z - f ζ| : ℝ) : EReal))
          (𝓝[D ×ˢ Ioo a (b + δ)] ζ) ≤ (ε : EReal) := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a (b + δ)
  have hUopen : IsOpen U := hD.prod isOpen_Ioo
  obtain ⟨M, hM, hBound⟩ := hUniformBound
  let v : {j : ℕ // J ≤ j} → PParabolic.Space n × ℝ → ℝ := fun j =>
    Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_continuous_representative hn p U hUopen (u j.val)
      (hWeak j.val j.property) (by
        intro E hE hEU
        exact ⟨M, hM,
          ae_mono (Measure.restrict_mono hEU le_rfl) (hBound j.val j.property)⟩))
  have hvSpec (j : {j : ℕ // J ≤ j}) :
      ContinuousOn (v j) U ∧
      v j =ᵐ[volume.restrict U] u j.val ∧
      ∀ w : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn w U → w =ᵐ[volume.restrict U] u j.val →
        ∀ z ∈ U, v j z = w z := by
    dsimp [v]
    have hs := Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd37_continuous_representative hn p U hUopen (u j.val)
        (hWeak j.val j.property) (by
          intro E hE hEU
          exact ⟨M, hM,
            ae_mono (Measure.restrict_mono hEU le_rfl) (hBound j.val j.property)⟩))
    exact ⟨hs.1, hs.2.1, hs.2.2.2⟩
  have hvIneq (j : {j : ℕ // J ≤ j}) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      f ζ - ε - B z ≤ v j z ∧ v j z ≤ f ζ + ε + B z := by
    have hUpperAE : ∀ᵐ y ∂volume.restrict U,
        v j y - B y ≤ f ζ + ε := by
      filter_upwards [hvSpec j |>.2.1, hSandwich j.val j.property] with y hy hs
      rw [hy]
      linarith [hs.2]
    have hLowerAE : ∀ᵐ y ∂volume.restrict U,
        -(v j y) - B y ≤ -(f ζ) + ε := by
      filter_upwards [hvSpec j |>.2.1, hSandwich j.val j.property] with y hy hs
      rw [hy]
      linarith [hs.1]
    have hUpper := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae hUopen
      ((hvSpec j).1.sub hBcont.continuousOn) hUpperAE z hz
    have hLower := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae hUopen
      ((hvSpec j).1.neg.sub hBcont.continuousOn) hLowerAE z hz
    change v j z - B z ≤ f ζ + ε at hUpper
    change -(v j z) - B z ≤ -(f ζ) + ε at hLower
    constructor <;> linarith
  have hNear (η : ℝ) (hη : 0 < η) :
      ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ ζ ∈ N ∧
        (∀ z ∈ N, B z < η) ∧
        ∀ j (hj : J ≤ j), ∀ z ∈ N ∩ U, |v ⟨j, hj⟩ z - f ζ| ≤ ε + η := by
    let N : Set (PParabolic.Space n × ℝ) := {z | B z < η}
    have hNopen : IsOpen N := isOpen_lt hBcont continuous_const
    have hζN : ζ ∈ N := by
      dsimp [N]
      rw [hBzero]
      exact hη
    refine ⟨N, hNopen, hζN, ?_, ?_⟩
    · intro z hz
      exact hz
    · intro j hj z hz
      have hBη : B z < η := hz.1
      have hB0 := hBnonneg z hz.2
      have hineq := hvIneq ⟨j, hj⟩ z hz.2
      apply abs_le.mpr
      constructor <;> linarith
  have hLimsup (j : ℕ) (hj : J ≤ j) :
      Filter.limsup (fun z => ((|v ⟨j, hj⟩ z - f ζ| : ℝ) : EReal)) (𝓝[U] ζ) ≤
        (ε : EReal) := by
    apply (Filter.limsup_le_iff).2
    intro c hεc
    obtain ⟨r, hεr, hrc⟩ := EReal.exists_between_coe_real hεc
    let η : ℝ := (r - ε) / 2
    have hη : 0 < η := by dsimp [η]; linarith [EReal.coe_lt_coe_iff.mp hεr]
    obtain ⟨N, hNopen, hζN, _hBN, hnear⟩ := hNear η hη
    have hNevent0 : ∀ᶠ z in 𝓝 ζ, z ∈ N := hNopen.mem_nhds hζN
    have hNevent : ∀ᶠ z in 𝓝[U] ζ, z ∈ N :=
      hNevent0.filter_mono nhdsWithin_le_nhds
    have hev : ∀ᶠ z in 𝓝[U] ζ,
        ((|v ⟨j, hj⟩ z - f ζ| : ℝ) : EReal) < c := by
      filter_upwards [eventually_mem_nhdsWithin, hNevent] with z hzU hzN
      have hnear' := hnear j hj z ⟨hzN, hzU⟩
      have hgap : ε + η < r := by
        dsimp [η]
        linarith [EReal.coe_lt_coe_iff.mp hεr]
      have hreal : |v ⟨j, hj⟩ z - f ζ| < r := lt_of_le_of_lt hnear' hgap
      exact (EReal.coe_lt_coe_iff.mpr hreal).trans hrc
    exact hev
  have hLimsupEta (j : ℕ) (hj : J ≤ j) (η : ℝ) (hη : 0 < η) :
      Filter.limsup (fun z => ((|v ⟨j, hj⟩ z - f ζ| : ℝ) : EReal)) (𝓝[U] ζ) ≤
        ((ε + η : ℝ) : EReal) := by
    apply (Filter.limsup_le_iff).2
    intro c hηc
    obtain ⟨r, hηr, hrc⟩ := EReal.exists_between_coe_real hηc
    obtain ⟨N, hNopen, hζN, _hBN, hnear⟩ := hNear η hη
    have hNevent0 : ∀ᶠ z in 𝓝 ζ, z ∈ N := hNopen.mem_nhds hζN
    have hNevent : ∀ᶠ z in 𝓝[U] ζ, z ∈ N :=
      hNevent0.filter_mono nhdsWithin_le_nhds
    have hev : ∀ᶠ z in 𝓝[U] ζ,
        ((|v ⟨j, hj⟩ z - f ζ| : ℝ) : EReal) < c := by
      filter_upwards [eventually_mem_nhdsWithin, hNevent] with z hzU hzN
      have hnear' := hnear j hj z ⟨hzN, hzU⟩
      have hreal : |v ⟨j, hj⟩ z - f ζ| < r :=
        lt_of_le_of_lt hnear' (EReal.coe_lt_coe_iff.mp hηr)
      exact (EReal.coe_lt_coe_iff.mpr hreal).trans hrc
    exact hev
  exact ⟨v, (fun j => hvSpec j), (fun j hj z hz => hvIneq ⟨j, hj⟩ z hz),
    hNear, hLimsupEta, hLimsup⟩

/-- Neighborhood and limsup estimates for an energy-solution family and one
fixed barrier, assuming the bound and sandwich on each time section. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_neighborhood_graph_energy
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a H : ℝ} (hH : 0 < H)
    (F : ℕ → PParabolic.Existence.Replacement.SmoothLifting D a (a + H))
    (S : ∀ j, PParabolic.BoxUnionEnergySolution p hD hDb hH (F j))
    (f : PParabolic.Space n × ℝ → ℝ) (ζ : PParabolic.Space n × ℝ) (ε : ℝ) (J : ℕ)
    (B : PParabolic.Space n × ℝ → ℝ) (hBcont : Continuous B)
    (hBnonneg : ∀ z ∈ D ×ˢ Ioo a (a + H), 0 ≤ B z) (hBzero : B ζ = 0)
    (hUniformBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ j, J ≤ j →
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |(S j).path.interior t x + (F j).toFun (x,t.val)| ≤ M)
    (hSandwich : ∀ j, J ≤ j → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        f ζ - ε - B (x,t.val) ≤ (S j).path.interior t x + (F j).toFun (x,t.val) ∧
        (S j).path.interior t x + (F j).toFun (x,t.val) ≤ f ζ + ε + B (x,t.val)) :
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ g : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ v : {j : ℕ // J ≤ j} → PParabolic.Space n × ℝ → ℝ,
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) (u j) (g j) ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a + H)) (u j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioo a (a + H)) (u j) (g j) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => (S j).path.interior t x + (F j).toFun (x,t.val)) ∧
          (fun x => g j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (F j) (S j).correction t) ∧
      (∀ j : {j : ℕ // J ≤ j}, ContinuousOn (v j) (D ×ˢ Ioo a (a + H)) ∧
        v j =ᵐ[volume.restrict (D ×ˢ Ioo a (a + H))] u j.val ∧
        ∀ w : PParabolic.Space n × ℝ → ℝ, ContinuousOn w (D ×ˢ Ioo a (a + H)) →
          w =ᵐ[volume.restrict (D ×ˢ Ioo a (a + H))] u j.val →
          ∀ z ∈ D ×ˢ Ioo a (a + H), v j z = w z) ∧
      (∀ j (hj : J ≤ j), ∀ z ∈ D ×ˢ Ioo a (a + H),
        f ζ - ε - B z ≤ v ⟨j,hj⟩ z ∧ v ⟨j,hj⟩ z ≤ f ζ + ε + B z) ∧
      (∀ η : ℝ, 0 < η → ∃ N : Set (PParabolic.Space n × ℝ), IsOpen N ∧ ζ ∈ N ∧
        (∀ z ∈ N, B z < η) ∧ ∀ j (hj : J ≤ j), ∀ z ∈ N ∩ (D ×ˢ Ioo a (a + H)),
          |v ⟨j,hj⟩ z - f ζ| ≤ ε + η) ∧
      (∀ j (hj : J ≤ j) η, 0 < η →
        Filter.limsup (fun z => ((|v ⟨j,hj⟩ z - f ζ| : ℝ) : EReal))
          (𝓝[D ×ˢ Ioo a (a + H)] ζ) ≤ ((ε + η : ℝ) : EReal)) ∧
      ∀ j (hj : J ≤ j), Filter.limsup (fun z => ((|v ⟨j,hj⟩ z - f ζ| : ℝ) : EReal))
        (𝓝[D ×ˢ Ioo a (a + H)] ζ) ≤ (ε : EReal) := by
  classical
  have hex : ∀ j, ∃ u : PParabolic.Space n × ℝ → ℝ, ∃ g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (a + H) u g ∧ PParabolic.IsWeakSolution p (D ×ˢ Ioo a (a + H)) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (D ×ˢ Ioo a (a + H)) u g ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (S j).path.interior t x + (F j).toFun (x,t.val)) ∧
        (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p (F j) (S j).correction t :=
    fun j => PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd2_energy_lift_isWeakSolutionOn p hD hDb hH (F j) (S j)
  choose u g hsource using hex
  obtain ⟨M,hM,hbound⟩ := hUniformBound
  have hCyl (j : ℕ) (hj : J ≤ j) :
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a (a + H)), |u j z| ≤ M) ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a (a + H)),
        f ζ - ε - B z ≤ u j z ∧ u j z ≤ f ζ + ε + B z := by
    have hbsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |u j (x,t.val)| ≤ M := by
      filter_upwards [(hsource j).2.2.2,hbound j hj] with t ht hb
      filter_upwards [ht.1,hb] with x hx hbx
      rw [hx]
      exact hbx
    have hssec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        f ζ - ε - B (x,t.val) ≤ u j (x,t.val) ∧
          u j (x,t.val) ≤ f ζ + ε + B (x,t.val) := by
      filter_upwards [(hsource j).2.2.2,hSandwich j hj] with t ht hs
      filter_upwards [ht.1,hs] with x hx hsx
      rw [hx]
      exact hsx
    exact PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_section_bounds_to_cylinder p (u j) (g j) (hsource j).1 B hBcont (f ζ) ε M hbsec hssec
  have hWeak : ∀ j, J ≤ j → PParabolic.IsWeakSolution p (D ×ˢ Ioo a ((a + H) + 0)) (u j) := by
    intro j _
    simpa only [add_zero] using (hsource j).2.1
  have hBound : ∃ M' : ℝ, 0 ≤ M' ∧ ∀ j, J ≤ j →
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a ((a + H) + 0)), |u j z| ≤ M' := by
    refine ⟨M,hM,?_⟩
    intro j hj
    simpa only [add_zero] using (hCyl j hj).1
  have hSand : ∀ j, J ≤ j → ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a ((a + H) + 0)),
      f ζ - ε - B z ≤ u j z ∧ u j z ≤ f ζ + ε + B z := by
    intro j hj
    simpa only [add_zero] using (hCyl j hj).2
  have hBn : ∀ z ∈ D ×ˢ Ioo a ((a + H) + 0), 0 ≤ B z := by
    simpa only [add_zero] using hBnonneg
  obtain ⟨v,hRep,hPoint,hNear,hEta,hFinal⟩ :=
    @PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.dd33_neighborhood_node n hn p D hD a (a + H) 0 f ζ ε u J B hBcont hBn hBzero hWeak hBound hSand
  refine ⟨u,g,v,hsource,?_,?_,?_,?_,?_⟩
  · simpa only [add_zero] using hRep
  · simpa only [add_zero] using hPoint
  · simpa only [add_zero] using hNear
  · simpa only [add_zero] using hEta
  · simpa only [add_zero] using hFinal

end Wiener.Resolutivity.Dirichlet
end
