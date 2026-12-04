/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Reflection.CapProfile
import PParabolic.Existence.Reaction.IntervalPreservation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Original-data energy comparison on each reflected cap, at every closed time. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement

/-- The original homogeneous source solution satisfies every fixed-plane cap
order. Both the cap positivepart test and the reflected PDE are produced
internally, and bounded L² path maps give the closed-time order passage. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.energy_cap_order
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6*R) : Set (PParabolic.Space n))) (M : ℝ)
    (h0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ u0 x ∧ u0 x ≤ M)
    (hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), x ∉ PParabolic.euclideanBall R → u0 x = 0)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6*R)) 0 T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
      hp hT u0 (fun _ _ _ => 0) u)
    (e : PParabolic.HilbertVec n) (he : ‖e‖ = 1) (a : ℝ) (ha : R ≤ a) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a),
      u t x ≤ u t (PParabolic.Regularity.Internal.LocalEnergy.Singular.planeReflection e a x) := by
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (n := n) (PParabolic.euclideanBall (6*R)) 0 T 0 (fun _ _ _ => 0) :=
    ⟨⟨fun _ => measurable_const.nullMeasurable,Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
  have hbounds := hu.interval_invariant hp hT hreaction h0
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨hi,z,d,h⟩ := hu
  have hnn : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ (z t).scalarLp x := by
    filter_upwards [h.2.2.1] with t ht
    have hsource : ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
        (u.interior t : PParabolic.Space n → ℝ) := ((z t).toValueLp_ae hp).symm.trans (by rw [ht])
    filter_upwards [hsource,hbounds (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hbound
    exact hx.symm ▸ hbound.1
  let v := PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedPath e a u
  let U := PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedPath hR e he ha u
  obtain ⟨hv,heV⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.cap_restricted_homogeneous_witness hp e a h
  obtain ⟨hU,heU⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.cap_reflected_homogeneous_witness hp hR e he ha h
  obtain ⟨w,hw,hH,hG⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_cap_positivePart_profile hp hR e he ha h hnn
  have hpair := PParabolic.Existence.Internal.Replacement.full_difference_positivePart_pairing_nonpos hp heV heU
    (Eventually.of_forall fun _ => le_rfl) hH hG
  obtain ⟨_,hE⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hT (v-U) 0
    (hv.2.1.sub hU.2.1) hw (hv.2.2.2.sub hp hU.2.2.2 hv.2.1 hU.2.1) hH
  have hiCap : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a), v (PParabolic.FunctionSpaces.Evolution.initialTime hT) x ≤ U (PParabolic.FunctionSpaces.Evolution.initialTime hT) x := by
    change ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a),
      PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictionL2 R e a (u (PParabolic.FunctionSpaces.Evolution.initialTime hT)) x ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectionL2 hR e he ha (u (PParabolic.FunctionSpaces.Evolution.initialTime hT)) x
    rw [hi]
    exact PParabolic.Regularity.Internal.LocalEnergy.Singular.initial_cap_order hR e he ha u0 (h0.mono (fun _ hx => hx.1)) hs
  have hzero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-U) (PParabolic.FunctionSpaces.Evolution.initialTime hT)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hiCap,Lp.coeFn_sub (v (PParabolic.FunctionSpaces.Evolution.initialTime hT)) (U (PParabolic.FunctionSpaces.Evolution.initialTime hT)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a))] with x hx hsub hzero
    change (v (PParabolic.FunctionSpaces.Evolution.initialTime hT)-U (PParabolic.FunctionSpaces.Evolution.initialTime hT)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)) x
    rw [hsub,Pi.sub_apply,hzero]
    exact sub_nonpos.mpr hx
  have horderInterior : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a),
      v.interior t x ≤ U.interior t x := by
    apply Eventually.of_forall
    intro t
    have ht := hE (PParabolic.FunctionSpaces.Evolution.initialTime hT) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) t.property.1.le
    rw [hzero,sub_zero] at ht
    have hI : (∫ τ, (PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictedDual R e a (d τ)-PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectedDual hR e he ha (d τ)) (w τ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ≤ 0 :=
      integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
    have hz := le_antisymm (ht.trans_le hI)
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg ((v-U) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0)
    have ho := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hz
    filter_upwards [ho,Lp.coeFn_sub (v.interior t) (U.interior t),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a))] with x hx hsub hzero
    change (v.interior t-U.interior t) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.Regularity.Internal.LocalEnergy.Singular.reflectionCap R e a)) x at hx
    rw [hsub,Pi.sub_apply,hzero] at hx
    exact sub_nonpos.mp hx
  have hclosed := PParabolic.Analysis.Internal.Analysis.order_closed_paths_of_ae hT v U v.continuous U.continuous horderInterior
  intro t
  filter_upwards [hclosed t,PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_capRestrictionL2 R e a (u t),
    PParabolic.Regularity.Internal.LocalEnergy.Singular.coeFn_capReflectionL2 hR e he ha (u t)] with x hx hvx hUx
  change PParabolic.Regularity.Internal.LocalEnergy.Singular.capRestrictionL2 R e a (u t) x ≤ PParabolic.Regularity.Internal.LocalEnergy.Singular.capReflectionL2 hR e he ha (u t) x at hx
  rw [hvx,hUx] at hx
  exact hx

end Wiener.LocalEnergy.Singular
