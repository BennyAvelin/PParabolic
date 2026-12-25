/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.NecessityPositivePartContinuation
public import PParabolic.Obstacle.Penalty.PenalizationContinuityForWienerCriteria
public import PParabolic.Obstacle.Penalty.Sufficiency.JointRepresentative
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltySupremum
public import PParabolic.Capacity.Limits.ContinuousPotentialConvergence
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Capacity.CompactReduction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal NNReal

namespace Wiener.Necessity

private theorem srwf_ae_cylinder_le_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm hs
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod

private theorem srwf_ae_sections_of_cylinder_eq {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (heq : v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] w) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => w (x,t.val) := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have heqST : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      fun y => w (y.1,y.2.val) := by
    have heqC : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] w := by
      rw [hμ]
      exact heq
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
      (D := D) (b := b) (T := T) (P := fun y => v y = w y)).2 heqC
  have heqMk : hvm.mk _ =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] hwm.mk _ :=
    hvm.ae_eq_mk.symm.trans (heqST.trans hwm.ae_eq_mk)
  have hEqMkSections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hvm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val)) (x,t) =
        hwm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val)) (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae heqMk)
  have hvmEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hvm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val)) (x,t) = v (x,t.val) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae
        hvm.ae_eq_mk)] with t ht
    filter_upwards [ht] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  have hwmEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hwm.mk (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val)) (x,t) = w (x,t.val) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae
        hwm.ae_eq_mk)] with t ht
    filter_upwards [ht] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  filter_upwards [hEqMkSections,hvmEq,hwmEq] with t ht hvt hwt
  filter_upwards [ht,hvt,hwt] with x hx hvx hwx
  exact hvx.symm.trans (hx.trans hwx)

private def srwf_closed_extension {n : ℕ} (C : Set (PParabolic.Space n × ℝ))
    (V : C → ℝ) : PParabolic.Space n × ℝ → ℝ :=
  Function.extend (Subtype.val : C → PParabolic.Space n × ℝ) V (fun _ => 0)

private theorem srwf_closed_extension_continuousOn {n : ℕ}
    (C : Set (PParabolic.Space n × ℝ)) (V : C → ℝ) (hV : Continuous V) :
    ContinuousOn (srwf_closed_extension C V) C := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : (fun z : C => srwf_closed_extension C V z.val) = V := by
    funext z
    exact Subtype.val_injective.extend_apply V (fun _ => 0) z
  change Continuous (fun z : C => srwf_closed_extension C V z.val)
  rw [hEq]
  exact hV

private theorem srwf_lpeq_ae {n : ℕ} {D : Set (PParabolic.Space n)}
    {u v : PParabolic.FunctionSpaces.ValueLp D} (h : u = v) :
    (u : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v : PParabolic.Space n → ℝ) := by
  have hsub : u - v = 0 := sub_eq_zero.mpr h
  filter_upwards [Lp.coeFn_sub u v, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
  have hfun := congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D => q x) hsub
  change (u - v) x = (u : PParabolic.Space n → ℝ) x - (v : PParabolic.Space n → ℝ) x at hx
  rw [hx, hz] at hfun
  exact sub_eq_zero.mp hfun

private theorem srwf_high_finite_representative {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hp2 : 2 < p.val) (R b c S a : ℝ) (hR : 0 < R) (hbc : b < c)
    (hS : c ≤ S) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b c)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) (hN : 1 ≤ N)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (max S c + 1))
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
      hpE (by
        have hMax : max S c = S := max_eq_left hS
        have hcH : c < max S c + 1 := by rw [hMax]; linarith
        exact hbc.trans hcH)
      0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b (max S c + 1)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (max S c + 1),
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ)) ∧
      PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (max S c + 1)) V := by
  classical
  let H : ℝ := max S c + 1
  have hbH : b < H := by
    dsimp only [H]
    have hMax : max S c = S := max_eq_left hS
    have hcH : c < max S c + 1 := by rw [hMax]; linarith
    exact hbc.trans hcH
  obtain ⟨hp0, P0, hP0, _hOriginal, huniq0, U, G, V0,
      hEnergy, hShareU, hV0cont, hV0ae, _hV0zero, _hforce, _hinitial, _hboundary⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.nproof_continuous_penalization_step2_source_complete
      n hn p hp2 R b c H a hR hbc hbH ha ψ hψ hcψ hsψ hψbounds N hN
  have hproofEq : hp0 = hpE := Subsingleton.elim _ _
  subst hp0
  have hP0Eq : P = P0 := huniq0 P hP
  let C : Set (PParabolic.Space n × ℝ) := closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b H
  let V : PParabolic.Space n × ℝ → ℝ := srwf_closed_extension C V0
  have hVcont : ContinuousOn V C := srwf_closed_extension_continuousOn C V0 hV0cont
  have hQ : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) := by
    rw [PParabolic.spaceTimeCylinder]
    exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hQC : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H ⊆ C := by
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hVQcont : ContinuousOn V (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) :=
    hVcont.mono hQC
  have hVmeas : AEStronglyMeasurable V
      (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)) :=
    hVQcont.aestronglyMeasurable hQ.measurableSet
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (n := n) (PParabolic.euclideanBall (n := n) R) b H =
      volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hUmeas : AEStronglyMeasurable U
      (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)) := by
    rw [← hμ]
    exact hEnergy.value_memLp.aestronglyMeasurable
  have hVaeU : V =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)] U := by
    filter_upwards [hV0ae, ae_restrict_mem hQ.measurableSet] with z hzV hzQ
    have hVeq : V z = V0 ⟨z, hQC hzQ⟩ := by
      exact Subtype.val_injective.extend_apply V0 (fun _ => 0) ⟨z, hQC hzQ⟩
    exact hVeq.trans (hzV hzQ)
  have hsecVU := srwf_ae_sections_of_cylinder_eq (PParabolic.euclideanBall (n := n) R) b H V U
    hVmeas hUmeas hVaeU
  have hsecUP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) :=
    hShareU.mono fun t ht =>
      ht.trans (srwf_lpeq_ae (congrArg (fun q => PParabolic.FunctionSpaces.Evolution.HPath.interior q t) hP0Eq.symm))
  have hsecVP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := by
    filter_upwards [hsecVU, hsecUP] with t hVU hUP
    change (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
      (fun x => U (x,t.val)) at hVU
    change (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
      (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) at hUP
    exact hVU.trans hUP
  obtain ⟨rawV, rawG, _rawEnergy, rawWeak, rawShare, _rawEquation⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpE hbH N a ha ψ hψ hψbounds P hP
  have hrvmeas : AEStronglyMeasurable rawV
      (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)) := rawWeak.1.1
  have hRVleV := srwf_ae_cylinder_le_of_sections (PParabolic.euclideanBall (n := n) R) b H rawV V
    hrvmeas hVmeas (by
      filter_upwards [rawShare,hsecVP] with t hraw hV
      filter_upwards [hraw,hV] with x hx hVx
      exact le_of_eq (hx.trans hVx.symm))
  have hVleRV := srwf_ae_cylinder_le_of_sections (PParabolic.euclideanBall (n := n) R) b H V rawV
    hVmeas hrvmeas (by
      filter_upwards [hsecVP,rawShare] with t hV hraw
      filter_upwards [hV,hraw] with x hVx hx
      exact le_of_eq (hVx.trans hx.symm))
  have hEqRV : rawV =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)] V := by
    filter_upwards [hRVleV,hVleRV] with z hz hz'
    exact le_antisymm hz hz'
  have hweakRV : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) rawV := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := rawWeak))
  have hweakV := PParabolic.IsWeakSupersolution.congr_ae_open p
    (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) hQ rawV V hweakRV hEqRV
  have hVcont' : ContinuousOn V (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b H) := by
    simpa only [C] using hVcont
  refine ⟨V, ?_, hsecVP, hweakV⟩
  simpa only [H] using hVcont'

private theorem srwf_singular_finite_representative {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (R b c S a : ℝ) (hR : 0 < R) (hbc : b < c) (hS : c ≤ S)
    (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b c)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (Kψ : NNReal) (hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)))
    (N : ℕ) (hN : 1 ≤ N)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b (max S c + 1))
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) (by
        have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) := by
          apply div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
        exact hfrac.trans hpc) (by
        have hMax : max S c = S := max_eq_left hS
        rw [hMax]
        linarith [hbc]) 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b (max S c + 1)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (max S c + 1),
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ)) ∧
      PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (max S c + 1)) V := by
  classical
  let H : ℝ := max S c + 1
  have hbH : b < H := by
    dsimp only [H]
    have hMax : max S c = S := max_eq_left hS
    rw [hMax]
    linarith [hbc]
  have haA : 0 < a + 1 := by linarith
  have hψboundsA : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a + 1 := by
    intro y
    exact ⟨(hψbounds y).1, le_trans (hψbounds y).2 (by linarith)⟩
  have hpc2 : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
        2 * (n : ℝ) / ((n : ℝ) + 1) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    exact hfrac.trans hpc
  obtain ⟨hpJ, fam, hfamily⟩ :=
    PParabolic.Obstacle.Internal.Sufficiency.Penalization.continuous_penalization_original_representatives_extend
      n hn p hpc hp2 R hR b c hbc (a + 1) haA ψ hψ hcψ hsψ hψboundsA
      Kψ hKψ N hN
  rcases hfamily with ⟨hsolFam, hcompatFam, huniqFam, hboundsFam, _hpenFam, hspatial⟩
  have hproofEq : hpJ = hpc2 := Subsingleton.elim _ _
  subst hpJ
  rcases hspatial S with ⟨KN, U, _hLip, _hSlices, hUcont, hUrep, _hUzero⟩
  have hpathEq : P = fam H hbH := huniqFam H hbH P (by simpa only [H] using hP)
  let C : Set (PParabolic.Space n × ℝ) := closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b H
  let f : C → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b H := fun z =>
    (z.val.1, ⟨z.val.2, z.property.2.1, z.property.2.2⟩)
  have hf : Continuous f := by
    apply (continuous_fst.comp continuous_subtype_val).prodMk
    exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
  let V0 : C → ℝ := fun z => U (f z)
  have hV0cont : Continuous V0 := hUcont.comp hf
  let V : PParabolic.Space n × ℝ → ℝ := srwf_closed_extension C V0
  have hVcont : ContinuousOn V C := srwf_closed_extension_continuousOn C V0 hV0cont
  have hQ : IsOpen (PParabolic.spaceTimeCylinder (n := n) (PParabolic.euclideanBall (n := n) R) b H) := by
    rw [PParabolic.spaceTimeCylinder]
    exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hQC : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H ⊆ C := by
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hVQcont : ContinuousOn V (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) :=
    hVcont.mono hQC
  have hVmeas : AEStronglyMeasurable V
      (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)) :=
    hVQcont.aestronglyMeasurable hQ.measurableSet
  have hsecUP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := by
    filter_upwards [] with t
    let ct : PParabolic.FunctionSpaces.Evolution.ClosedTime b H := PParabolic.FunctionSpaces.Evolution.Time.toClosed t
    have hct : ct = PParabolic.FunctionSpaces.Evolution.Time.toClosed t := rfl
    have hzC (x : PParabolic.euclideanBall (n := n) R) : ((x.1,t.val) : PParabolic.Space n × ℝ) ∈ C := by
      exact ⟨subset_closure x.2, t.property.1.le, t.property.2.le⟩
    have hpathEq' : fam H hbH ct = P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) :=
      congrArg (fun q => q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) hpathEq.symm
    have hpathAE := srwf_lpeq_ae hpathEq'
    have hpath : (PParabolic.FunctionSpaces.Evolution.HPath.interior (fam H hbH) t : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)] (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := by
      rw [hct] at hpathAE
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hpathAE
    have hfunAE : (fun x : PParabolic.Space n => U (x,ct)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := by
      filter_upwards [hUrep ct,hpath] with x hxU hxP
      exact hxU.trans hxP
    filter_upwards [hfunAE, ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet]
      with x hxU hxBall
    have hVeq : V (x,t.val) = U (x,ct) := by
      have hExt : V (x,t.val) = V0 ⟨(x,t.val), hzC ⟨x,hxBall⟩⟩ :=
        Subtype.val_injective.extend_apply V0 (fun _ => 0)
          ⟨(x,t.val), hzC ⟨x,hxBall⟩⟩
      change V (x,t.val) = U (f ⟨(x,t.val), hzC ⟨x,hxBall⟩⟩)
      rw [hExt]
    exact hVeq.trans hxU
  have hsecVP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := hsecUP
  obtain ⟨rawV, rawG, _rawEnergy, rawWeak, rawShare, _rawEquation⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.penalty_path_raw_supersolution_source hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpc2 hbH N a ha ψ hψ hψbounds P hP
  have hrvmeas : AEStronglyMeasurable rawV
      (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)) := rawWeak.1.1
  have hRVleV := srwf_ae_cylinder_le_of_sections (PParabolic.euclideanBall (n := n) R) b H rawV V
    hrvmeas hVmeas (by
      filter_upwards [rawShare,hsecVP] with t hraw hV
      filter_upwards [hraw,hV] with x hx hVx
      exact le_of_eq (hx.trans hVx.symm))
  have hVleRV := srwf_ae_cylinder_le_of_sections (PParabolic.euclideanBall (n := n) R) b H V rawV
    hVmeas hrvmeas (by
      filter_upwards [hsecVP,rawShare] with t hV hraw
      filter_upwards [hV,hraw] with x hVx hx
      exact le_of_eq (hVx.trans hx.symm))
  have hEqRV : rawV =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)] V := by
    filter_upwards [hRVleV,hVleRV] with z hz hz'
    exact le_antisymm hz hz'
  have hweakRV : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) rawV := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := rawWeak))
  have hweakV := PParabolic.IsWeakSupersolution.congr_ae_open p
    (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) hQ rawV V hweakRV hEqRV
  have hVcont' : ContinuousOn V (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b H) := by
    simpa only [C] using hVcont
  refine ⟨V, ?_, hsecVP, hweakV⟩
  simpa only [H] using hVcont'

private theorem srwf_continuous_le_of_ae_open {n : ℕ}
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f Q) (hg : ContinuousOn g Q)
    (hfg : ∀ᵐ z ∂volume.restrict Q, f z ≤ g z) :
    ∀ z ∈ Q, f z ≤ g z := by
  have hmaxC : ContinuousOn (fun z => max (f z - g z) 0) Q :=
    continuous_max.continuousOn.comp ((hf.sub hg).prodMk continuousOn_const)
      (fun _ _ => Set.mem_univ _)
  have hmaxAE : (fun z => max (f z - g z) 0) =ᵐ[volume.restrict Q] fun _ => 0 := by
    filter_upwards [hfg] with z hz
    rw [max_eq_right (sub_nonpos.mpr hz)]
  intro z hz
  have hzero := Measure.eqOn_open_of_ae_eq hmaxAE hQ hmaxC continuousOn_const
  have h := le_max_left (f z - g z) 0
  have hzeroAt : max (f z - g z) 0 = 0 := @hzero z hz
  rw [hzeroAt] at h
  exact sub_nonpos.mp h

private theorem srwf_compatible_finite_continuous_glue {n : ℕ} (D : Set (PParabolic.Space n))
    (b c : ℝ) (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ T hT, ContinuousOn (U T hT) (closure D ×ˢ Icc b T))
    (hcompat : ∀ S T (hS : c ≤ S) (hT : c ≤ T), S ≤ T →
      EqOn (U S hS) (U T hT) (closure D ×ˢ Icc b S)) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (closure D ×ˢ Ici b) ∧
      ∀ T (hT : c ≤ T), EqOn u (U T hT) (closure D ×ˢ Icc b T) := by
  let H : PParabolic.Space n × ℝ → ℝ := fun z => max c z.2 + 1
  have hH (z : PParabolic.Space n × ℝ) : c ≤ H z := by
    dsimp only [H]
    linarith only [le_max_left c z.2]
  have hHt (z : PParabolic.Space n × ℝ) : z.2 < H z := by
    dsimp only [H]
    linarith only [le_max_right c z.2]
  let u : PParabolic.Space n × ℝ → ℝ := fun z => U (H z) (hH z) z
  have hvalue (T : ℝ) (hT : c ≤ T) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure D ×ˢ Icc b T) : u z = U T hT z := by
    by_cases hTH : T ≤ H z
    · exact (hcompat T (H z) hT (hH z) hTH hz).symm
    · have hHT : H z ≤ T := le_of_not_ge hTH
      have hzH : z ∈ closure D ×ˢ Icc b (H z) := ⟨hz.1, hz.2.1, (hHt z).le⟩
      exact hcompat (H z) T (hH z) hT hHT hzH
  refine ⟨u, ?_, ?_⟩
  · intro z hz
    let T := H z
    have hzT : z ∈ closure D ×ˢ Icc b T := ⟨hz.1, hz.2, (hHt z).le⟩
    have hnear : closure D ×ˢ Icc b T ∈ 𝓝[closure D ×ˢ Ici b] z := by
      have hlt : ∀ᶠ y : PParabolic.Space n × ℝ in 𝓝 z, y.2 < T :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds (hHt z)
      filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds] with y hy hyt
      exact ⟨hy.1, hy.2, hyt.le⟩
    have hc := ((hcont T (hH z)) z hzT).mono_of_mem_nhdsWithin hnear
    have heq : u =ᶠ[𝓝[closure D ×ˢ Ici b] z] U T (hH z) := by
      filter_upwards [hnear] with y hy
      exact hvalue T (hH z) y hy
    exact hc.congr_of_eventuallyEq heq (hvalue T (hH z) z hzT)
  · intro T hT z hz
    exact hvalue T hT z hz

private theorem srwf_continuation_local_bochner_of_finite_family {n : ℕ} (p : PParabolic.Exponent)
    (R b c : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hagree : ∀ T hT, EqOn u (U T hT) (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T))
    (hUsuper : ∀ T hT, PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) (U T hT)) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Analysis.Comparison.continuationCylinder R b) u := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  refine ⟨hucont.aestronglyMeasurable hΩopen.measurableSet, ?_⟩
  intro D hD s t hst hcompact hsub
  let T := max c t + 1
  have hcT : c ≤ T := by dsimp only [T]; linarith only [le_max_left c t]
  have htT : t < T := by dsimp only [T]; linarith only [le_max_right c t]
  have hcl : closure (PParabolic.spaceTimeCylinder D s t) = closure D ×ˢ Icc s t := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
  have hQT : closure (PParabolic.spaceTimeCylinder D s t) ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T := by
    intro z hz
    have hzΩ := hsub hz
    have hzt : z.2 ≤ t := by rw [hcl] at hz; exact hz.2.2
    exact ⟨hzΩ.1, hzΩ.2, hzt.trans_lt htT⟩
  obtain ⟨w, hw, he⟩ := (hUsuper T hcT).1.2 D hD s t hst hcompact hQT
  refine ⟨w, hw, ?_⟩
  filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with τ hτ hτI
  filter_upwards [hτ, ae_restrict_mem hD.measurableSet] with x hx hxD
  have hzQT : (x, τ) ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T :=
    hQT (subset_closure ⟨hxD, hτI⟩)
  have heq : u (x, τ) = U T hcT (x, τ) :=
    hagree T hcT ⟨subset_closure hzQT.1, hzQT.2.1.le, hzQT.2.2.le⟩
  exact hx.trans heq.symm

private theorem srwf_continuation_weak_supersolution_glue {n : ℕ} (p : PParabolic.Exponent)
    (R b c : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hagree : ∀ T hT, EqOn u (U T hT) (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T))
    (hUsuper : ∀ T hT, PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) (U T hT)) :
    PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) u := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : ℝ → Set (PParabolic.Space n × ℝ) := fun T => PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  have hQopen (T : ℝ) : IsOpen (Q T) := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hQΩ (T : ℝ) : Q T ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hQclosed (T : ℝ) : Q T ⊆ closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T :=
    fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hlocal := srwf_continuation_local_bochner_of_finite_family p R b c u U
    hucont hagree hUsuper
  obtain ⟨G, hGm, hGE, _hGint, _hGuniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩopen u hlocal
  refine ⟨hlocal, G, ⟨hGm, ?_⟩, ?_⟩
  · intro D hD s t hst hcompact hsub
    exact (hGE D hD s t hst hcompact hsub).1
  · intro φ hφ
    obtain ⟨M, hM⟩ := (φ.property.2.1.image continuous_snd).bddAbove
    let T := max c M + 1
    have hcT : c ≤ T := by dsimp only [T]; linarith only [le_max_left c M]
    have hMT : M < T := by dsimp only [T]; linarith only [le_max_right c M]
    have hφT : tsupport φ.val ⊆ Q T := by
      intro z hz
      have hzΩ := φ.property.2.2 hz
      have hzM : z.2 ≤ M := hM (mem_image_of_mem Prod.snd hz)
      exact ⟨hzΩ.1, hzΩ.2, hzM.trans_lt hMT⟩
    obtain ⟨GT, hGT, hsign⟩ := (hUsuper T hcT).2
    have hGcohT : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (Q T) (U T hcT) G := by
      refine ⟨hGm.mono_measure (Measure.restrict_mono (hQΩ T) le_rfl), ?_⟩
      intro D hD s t hst hcompact hsub
      have hE := (hGE D hD s t hst hcompact (hsub.trans (hQΩ T))).1
      apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) _ EventuallyEq.rfl)
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
      exact hagree T hcT (hQclosed T (hsub (subset_closure hz)))
    obtain ⟨H, _hHm, _hHE, _hHint, huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hQopen T)
        (U T hcT) (hUsuper T hcT).1
    have hHG := (huniq G hGcohT.1 hGcohT.2).1
    have hHGT := (huniq GT hGT.1 hGT.2).1
    have hGGT : G =ᵐ[volume.restrict (Q T)] GT := hHG.symm.trans hHGT
    have hUeq : u =ᵐ[volume.restrict (Q T)] U T hcT := by
      filter_upwards [ae_restrict_mem (hQopen T).measurableSet] with z hz
      exact hagree T hcT (hQclosed T hz)
    let φT : PParabolic.Analysis.smoothTestSubmodule (Q T) :=
      ⟨φ.val, φ.property.1, φ.property.2.1, hφT⟩
    have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[volume.restrict (Q T)]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hcT) GT φT.val := by
      filter_upwards [hUeq, hGGT] with z hu hG
      change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hcT) GT φ.val z
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hu, hG]
    have htransport : (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
          (fun h => hz (φ.property.2.2 h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
          (fun h => hz (hφT h)))]
    calc
      0 ≤ ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U T hcT) GT φT.val z :=
        hsign φT hφ
      _ = ∫ z in Q T, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z :=
        (integral_congr_ae hpair).symm
      _ = ∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := htransport.symm

/-- The penalized paths yield a pointwise continuous increasing sequence of
weak supersolutions between zero and the source cap. Its pointwise supremum is
lower semicontinuous, bounded by the cap, and superparabolic. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.continuous_penalty_supremum_from_original_sequence_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t))) :
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      (∀ j T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) (paths j T hT)) ∧
      ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
        (∀ j, PParabolic.IsWeakSupersolution p
          (PParabolic.Analysis.Comparison.continuationCylinder R b) (u j)) ∧
        (∀ (j : ℕ) (z : PParabolic.Space n × ℝ), z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
          0 ≤ u j z ∧ u j z ≤ a) ∧
        (∀ (z : PParabolic.Space n × ℝ), z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b →
          Monotone (fun j => u j z)) ∧
        (∀ j T (hT : b < T),
          ContinuousOn (u j) (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ))) ∧
        ∃ U : PParabolic.Space n × ℝ → EReal,
          U = (fun z => ⨆ j : ℕ, (u j z : EReal)) ∧
          LowerSemicontinuousOn U (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
            (0 : EReal) ≤ U z ∧ U z ≤ (a : EReal)) ∧
          PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b) U := by
  classical
  have hcritical : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
    nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val :=
    hpRange.elim And.left (fun hp2 => hcritical.trans hp2)
  obtain ⟨hpE, sourcePaths, _sourceGlobal, hsourceSol, hsourceUnique,
      hsourceCompat, _sourceBoundsAndCont, hsourceBounds, _sourceZero,
      _sourceOff, hsourceOrder, _sourcePenalty⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation n hn p hpc
      R hR b c hbc a ha ψ hψ hcψ hsψ hψbounds
  let paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b := fun j => sourcePaths (j + 1)
  have hsol (j : ℕ) (T : ℝ) (hT : b < T) :
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) ψ) (paths j T hT) :=
    hsourceSol (j + 1) T hT
  have finiteRep (j : ℕ) (S : ℝ) (hS : c ≤ S) :
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn V (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b (max S c + 1)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (max S c + 1),
          (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j (max S c + 1) (by
              have hMax : max S c = S := max_eq_left hS
              rw [hMax]
              linarith [hbc])) t : PParabolic.Space n → ℝ)) ∧
        PParabolic.IsWeakSupersolution p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (max S c + 1)) V := by
    let H : ℝ := max S c + 1
    have hbt : b < H := by
      dsimp only [H]
      have hMax : max S c = S := max_eq_left hS
      rw [hMax]
      linarith [hbc]
    let P := paths j H hbt
    have hP := hsol j H hbt
    rcases hpRange with ⟨hpcLow,hpLow⟩ | hpHigh
    · obtain ⟨Kψ,hLip⟩ := hKψ hpLow
      exact Wiener.Necessity.srwf_singular_finite_representative hn p hpcLow hpLow R b c S a
        hR hbc hS ha ψ hψ hcψ hsψ hψbounds Kψ hLip (j+1) (by omega)
        P (by simpa only [P,H] using hP)
    · exact Wiener.Necessity.srwf_high_finite_representative hn p hpE hpHigh R b c S a
        hR hbc hS ha ψ hψ hcψ hsψ hψbounds (j+1) (by omega) P
        (by simpa only [P,H] using hP)
  let rep : ℕ → (S : ℝ) → c ≤ S → PParabolic.Space n × ℝ → ℝ :=
    fun j S hS => (finiteRep j S hS).choose
  have repFacts (j : ℕ) (S : ℝ) (hS : c ≤ S) := (finiteRep j S hS).choose_spec
  have repCont (j : ℕ) (S : ℝ) (hS : c ≤ S) :
      ContinuousOn (rep j S hS) (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b (max S c + 1)) :=
    (repFacts j S hS).1
  have repSlice (j : ℕ) (S : ℝ) (hS : c ≤ S) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (max S c + 1),
        (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j (max S c + 1) (by
            have hMax : max S c = S := max_eq_left hS
            rw [hMax]
            linarith [hbc])) t : PParabolic.Space n → ℝ) :=
    (repFacts j S hS).2.1
  have repWeak (j : ℕ) (S : ℝ) (hS : c ≤ S) :
      PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (max S c + 1)) (rep j S hS) :=
    (repFacts j S hS).2.2
  have repLower (j : ℕ) (S : ℝ) (hS : c ≤ S) :
      ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (max S c + 1),
        0 ≤ rep j S hS z := by
    let H := max S c + 1
    have hbt : b < H := by
      dsimp [H]
      have hcmax : c ≤ max S c := le_max_right S c
      linarith [hbc]
    have hQ : IsOpen (PParabolic.spaceTimeCylinder (n := n) (PParabolic.euclideanBall (n := n) R) b H) := by
      rw [PParabolic.spaceTimeCylinder]
      exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
    have hQclosed : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H ⊆
        closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b H := by
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have hcont : ContinuousOn (rep j S hS) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) :=
      (repCont j S hS).mono hQclosed
    have hmeas : AEStronglyMeasurable (rep j S hS)
        (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)) :=
      hcont.aestronglyMeasurable hQ.measurableSet
    have hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R), 0 ≤ rep j S hS (x,t.val) := by
      filter_upwards [repSlice j S hS] with t ht
      change (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j H hbt) t : PParabolic.Space n → ℝ) at ht
      filter_upwards [ht, hsourceBounds (j+1) H hbt (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hbound
      rw [hx]
      exact hbound.1
    have hae := Wiener.Necessity.srwf_ae_cylinder_le_of_sections (PParabolic.euclideanBall (n := n) R) b H
      (fun _ => 0) (rep j S hS) aestronglyMeasurable_const hmeas hsection
    exact Wiener.Necessity.srwf_continuous_le_of_ae_open (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)
      hQ (fun _ => 0) (rep j S hS) continuousOn_const hcont hae
  have repUpper (j : ℕ) (S : ℝ) (hS : c ≤ S) :
      ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (max S c + 1),
        rep j S hS z ≤ a := by
    let H := max S c + 1
    have hbt : b < H := by
      dsimp [H]
      have hcmax : c ≤ max S c := le_max_right S c
      linarith [hbc]
    have hQ : IsOpen (PParabolic.spaceTimeCylinder (n := n) (PParabolic.euclideanBall (n := n) R) b H) := by
      rw [PParabolic.spaceTimeCylinder]
      exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
    have hQclosed : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H ⊆
        closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b H := by
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have hcont : ContinuousOn (rep j S hS) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) :=
      (repCont j S hS).mono hQclosed
    have hmeas : AEStronglyMeasurable (rep j S hS)
        (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)) :=
      hcont.aestronglyMeasurable hQ.measurableSet
    have hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R), rep j S hS (x,t.val) ≤ a := by
      filter_upwards [repSlice j S hS] with t ht
      change (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j H hbt) t : PParabolic.Space n → ℝ) at ht
      filter_upwards [ht, hsourceBounds (j+1) H hbt (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hbound
      rw [hx]
      exact hbound.2
    have hae := Wiener.Necessity.srwf_ae_cylinder_le_of_sections (PParabolic.euclideanBall (n := n) R) b H
      (rep j S hS) (fun _ => a) hmeas aestronglyMeasurable_const hsection
    exact Wiener.Necessity.srwf_continuous_le_of_ae_open (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)
      hQ (rep j S hS) (fun _ => a) hcont continuousOn_const hae
  have repOrder (j : ℕ) (S : ℝ) (hS : c ≤ S) :
      ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (max S c + 1),
        rep j S hS z ≤ rep (j+1) S hS z := by
    let H := max S c + 1
    have hbt : b < H := by
      dsimp [H]
      have hcmax : c ≤ max S c := le_max_right S c
      linarith [hbc]
    have hQ : IsOpen (PParabolic.spaceTimeCylinder (n := n) (PParabolic.euclideanBall (n := n) R) b H) := by
      rw [PParabolic.spaceTimeCylinder]
      exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
    have hQclosed : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H ⊆
        closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b H := by
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have hcont₁ : ContinuousOn (rep j S hS) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) :=
      (repCont j S hS).mono hQclosed
    have hcont₂ : ContinuousOn (rep (j+1) S hS) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) :=
      (repCont (j+1) S hS).mono hQclosed
    have hmeas₁ : AEStronglyMeasurable (rep j S hS)
        (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)) :=
      hcont₁.aestronglyMeasurable hQ.measurableSet
    have hmeas₂ : AEStronglyMeasurable (rep (j+1) S hS)
        (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)) :=
      hcont₂.aestronglyMeasurable hQ.measurableSet
    have hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b H,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          rep j S hS (x,t.val) ≤ rep (j+1) S hS (x,t.val) := by
      filter_upwards [repSlice j S hS, repSlice (j+1) S hS] with t ht ht'
      change (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j H hbt) t : PParabolic.Space n → ℝ) at ht
      change (fun x => rep (j+1) S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths (j+1) H hbt) t : PParabolic.Space n → ℝ) at ht'
      filter_upwards [ht, ht', hsourceOrder (j+1) H hbt (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)]
        with x hx hx' horder
      rw [hx, hx']
      exact horder
    have hae := Wiener.Necessity.srwf_ae_cylinder_le_of_sections (PParabolic.euclideanBall (n := n) R) b H
      (rep j S hS) (rep (j+1) S hS) hmeas₁ hmeas₂ hsection
    exact Wiener.Necessity.srwf_continuous_le_of_ae_open (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)
      hQ (rep j S hS) (rep (j+1) S hS) hcont₁ hcont₂ hae
  have repCompat (j : ℕ) (S T : ℝ) (hS : c ≤ S) (hT : c ≤ T) (hST : S ≤ T) :
      EqOn (rep j S hS) (rep j T hT)
        (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b S) := by
    let HS := max S c + 1
    let HT := max T c + 1
    have hHS : b < HS := by
      dsimp [HS]
      have hMax : max S c = S := max_eq_left hS
      rw [hMax]
      linarith [hbc]
    have hHT : b < HT := by
      dsimp [HT]
      have hMax : max T c = T := max_eq_left hT
      rw [hMax]
      linarith [hbc]
    have hSH : HS ≤ HT := by
      have hmax : max S c ≤ max T c := max_le_max hST (le_rfl : c ≤ c)
      dsimp only [HS, HT]
      nlinarith [hmax]
    have hSleHS : S ≤ HS := by
      dsimp only [HS]
      rw [max_eq_left hS]
      linarith
    have hQ : IsOpen (PParabolic.spaceTimeCylinder (n := n) (PParabolic.euclideanBall (n := n) R) b HS) := by
      rw [PParabolic.spaceTimeCylinder]
      exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
    have hQclosedHS : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b HS ⊆
        closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b HS := by
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have hcontS : ContinuousOn (rep j S hS)
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b HS) :=
      (repCont j S hS).mono hQclosedHS
    have hcontT : ContinuousOn (rep j T hT)
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b HS) :=
      (repCont j T hT).mono (by
        intro z hz
        exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le.trans hSH⟩)
    have hmeasS : AEStronglyMeasurable (rep j S hS)
        (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b HS)) :=
      hcontS.aestronglyMeasurable hQ.measurableSet
    have hmeasT : AEStronglyMeasurable (rep j T hT)
        (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b HS)) :=
      hcontT.aestronglyMeasurable hQ.measurableSet
    have hsliceS : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b HS,
        (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j HS hHS) t : PParabolic.Space n → ℝ) := by
      simpa only [HS] using repSlice j S hS
    have hsliceT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b HS,
        (fun x => rep j T hT (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j HT hHT)
            (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hSH t) : PParabolic.Space n → ℝ) := by
      have hlong := QuasiMeasurePreserving.ae
        (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion
        (b := b) hSH) (repSlice j T hT)
      simpa only [HT, PParabolic.Existence.Evolution.horizonTimeInclusion] using hlong
    have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b HS,
        (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (fun x => rep j T hT (x,t.val)) := by
      filter_upwards [hsliceS, hsliceT] with t htS htT
      change (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j HS hHS) t : PParabolic.Space n → ℝ) at htS
      change (fun x => rep j T hT (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j HT hHT)
          (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hSH t) : PParabolic.Space n → ℝ) at htT
      have hpath := hsourceCompat (j+1) HS HT hHS hHT hSH (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      have hpathEq : paths j HS hHS (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
          paths j HT hHT (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion (b := b) hSH
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
        exact hpath
      have hpathAE := Wiener.Necessity.srwf_lpeq_ae hpathEq
      have hpathSections : (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j HS hHS) t : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j HT hHT)
            (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hSH t) : PParabolic.Space n → ℝ) := by
        have hincl : PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion (b := b) hSH
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hSH t) :=
          Subtype.ext rfl
        rw [hincl] at hpathAE
        simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hpathAE
      exact htS.trans (hpathSections.trans htT.symm)
    have hleST : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b HS,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          rep j S hS (x,t.val) ≤ rep j T hT (x,t.val) := by
      filter_upwards [hsections] with t ht
      change (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (fun x => rep j T hT (x,t.val)) at ht
      filter_upwards [ht] with x hx
      exact le_of_eq hx
    have hleTS : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b HS,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          rep j T hT (x,t.val) ≤ rep j S hS (x,t.val) := by
      filter_upwards [hsections] with t ht
      change (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (fun x => rep j T hT (x,t.val)) at ht
      filter_upwards [ht] with x hx
      exact le_of_eq hx.symm
    have hle1 := Wiener.Necessity.srwf_ae_cylinder_le_of_sections (PParabolic.euclideanBall (n := n) R) b HS
      (rep j S hS) (rep j T hT) hmeasS hmeasT hleST
    have hle2 := Wiener.Necessity.srwf_ae_cylinder_le_of_sections (PParabolic.euclideanBall (n := n) R) b HS
      (rep j T hT) (rep j S hS) hmeasT hmeasS hleTS
    have hae : rep j S hS =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b HS)]
        rep j T hT := by
      filter_upwards [hle1, hle2] with z hz hz'
      exact le_antisymm hz hz'
    have hpoint := Measure.eqOn_open_of_ae_eq hae hQ hcontS hcontT
    have hclosure : closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b HS) =
        closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b HS := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hHS.ne]
    have hcontSClosed : ContinuousOn (rep j S hS)
        (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b HS) := repCont j S hS
    have hcontTClosed : ContinuousOn (rep j T hT)
        (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b HS) :=
      (repCont j T hT).mono (by
        intro z hz
        exact ⟨hz.1, hz.2.1, hz.2.2.trans hSH⟩)
    have hclosedEq := hpoint.of_subset_closure hcontSClosed hcontTClosed
      hQclosedHS (by rw [hclosure])
    intro z hz
    have hzHS : z ∈ closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b HS :=
      ⟨hz.1, hz.2.1, hz.2.2.trans hSleHS⟩
    exact hclosedEq hzHS
  let globalFamily : (j : ℕ) → (S : ℝ) → c ≤ S → PParabolic.Space n × ℝ → ℝ :=
    fun j S hS => rep j S hS
  let global : ℕ → PParabolic.Space n × ℝ → ℝ := fun j =>
    (Wiener.Necessity.srwf_compatible_finite_continuous_glue (PParabolic.euclideanBall (n := n) R) b c
      (globalFamily j) (fun S hS => (repCont j S hS).mono (by
        intro z hz
        have hSH : S ≤ max S c + 1 := by linarith [le_max_left S c]
        exact ⟨hz.1, hz.2.1, hz.2.2.trans hSH⟩)) (fun S T hS hT hST =>
        repCompat j S T hS hT hST)).choose
  have globalFacts (j : ℕ) :=
    (Wiener.Necessity.srwf_compatible_finite_continuous_glue (PParabolic.euclideanBall (n := n) R) b c
      (globalFamily j) (fun S hS => (repCont j S hS).mono (by
        intro z hz
        have hSH : S ≤ max S c + 1 := by linarith [le_max_left S c]
        exact ⟨hz.1, hz.2.1, hz.2.2.trans hSH⟩)) (fun S T hS hT hST =>
        repCompat j S T hS hT hST)).choose_spec
  have globalCont (j : ℕ) :
      ContinuousOn (global j) (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Ici b) :=
    (globalFacts j).1
  have globalAgree (j : ℕ) (S : ℝ) (hS : c ≤ S) :
      EqOn (global j) (rep j S hS)
        (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b S) :=
    (globalFacts j).2 S hS
  have globalContΩ (j : ℕ) :
      ContinuousOn (global j) (PParabolic.Analysis.Comparison.continuationCylinder R b) :=
    (globalCont j).mono (by
      intro z hz
      change z.1 ∈ PParabolic.euclideanBall (n := n) R ∧ b < z.2 at hz
      exact ⟨subset_closure hz.1, le_of_lt hz.2⟩)
  have globalWeak (j : ℕ) :
      PParabolic.IsWeakSupersolution p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) (global j) := by
    let finiteLocal : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ := fun T hT => rep j T hT
    have hLocalWeak : ∀ T hT, PParabolic.IsWeakSupersolution p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) (finiteLocal T hT) := by
      intro T hT
      let H := max T c + 1
      have hTH : T < H := by
        dsimp [H]
        linarith [le_max_left T c]
      have hQH : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) := by
        rw [PParabolic.spaceTimeCylinder]
        exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
      have hQT : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) := by
        rw [PParabolic.spaceTimeCylinder]
        exact (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
      have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H := by
        intro z hz
        exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hTH⟩
      have hweakH := repWeak j T hT
      have hweakH' : PParabolic.IsWeakSupersolution p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H) (rep j T hT) := by
        simpa only [H] using hweakH
      exact PParabolic.IsWeakSupersolution.restrict_open p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b H)
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T)
        hQH hQT hsub (rep j T hT) hweakH'
    exact Wiener.Necessity.srwf_continuation_weak_supersolution_glue p R b c (global j) finiteLocal
      (globalContΩ j) (globalAgree j) hLocalWeak
  have globalBounds (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) :
      0 ≤ global j z ∧ global j z ≤ a := by
    let S := max c z.2 + 1
    have hS : c ≤ S := by
      dsimp [S]
      linarith [le_max_left c z.2]
    have hzS : z ∈ closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b S := by
      refine ⟨subset_closure hz.1, ?_, ?_⟩
      · exact hz.2.le
      · dsimp [S]
        linarith [le_max_right c z.2]
    have hzOpen : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (max S c + 1) := by
      refine ⟨hz.1, hz.2, ?_⟩
      have htS : z.2 < S := by
        dsimp [S]
        linarith [le_max_right c z.2]
      have hSleH : S ≤ max S c + 1 := by
        linarith [le_max_left S c]
      exact htS.trans_le hSleH
    have hEq := globalAgree j S hS hzS
    rw [hEq]
    exact ⟨repLower j S hS z hzOpen, repUpper j S hS z hzOpen⟩
  have globalStep (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) : global j z ≤ global (j+1) z := by
    let S := max c z.2 + 1
    have hS : c ≤ S := by
      dsimp [S]
      linarith [le_max_left c z.2]
    have hzS : z ∈ closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b S := by
      refine ⟨subset_closure hz.1, hz.2.le, ?_⟩
      dsimp [S]
      linarith [le_max_right c z.2]
    have hzOpen : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b (max S c + 1) := by
      refine ⟨hz.1, hz.2, ?_⟩
      have htS : z.2 < S := by
        dsimp [S]
        linarith [le_max_right c z.2]
      have hSleH : S ≤ max S c + 1 := by
        linarith [le_max_left S c]
      exact htS.trans_le hSleH
    rw [globalAgree j S hS hzS, globalAgree (j+1) S hS hzS]
    exact repOrder j S hS z hzOpen
  have globalMonotone (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) : Monotone (fun j => global j z) :=
    monotone_nat_of_le_succ (fun j => globalStep j z hz)
  have globalSlice (j : ℕ) (T : ℝ) (hT : b < T) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => global j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ) := by
    let S := max c T
    have hS : c ≤ S := le_max_left c T
    have hTS : T ≤ S := le_max_right c T
    let H := max S c + 1
    have hTH : T ≤ H := by
      dsimp [H]
      linarith [hTS, le_max_left S c]
    have hHb : b < H := by
      dsimp [H]
      linarith [hbc, hS, le_max_left S c]
    have hRepSourceH : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j H hHb)
            (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTH t) : PParabolic.Space n → ℝ) := by
      have hlong := QuasiMeasurePreserving.ae
        (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion
        (b := b) hTH) (repSlice j S hS)
      simpa only [H, PParabolic.Existence.Evolution.horizonTimeInclusion] using hlong
    have hRepSource : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ) := by
      filter_upwards [hRepSourceH] with t ht
      change (fun x => rep j S hS (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j H hHb)
          (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTH t) : PParabolic.Space n → ℝ) at ht
      have hpath := hsourceCompat (j+1) T H hT hHb hTH (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      have hpathEq : paths j T hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
          paths j H hHb (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion (b := b) hTH (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
        exact hpath
      have hpathAE := Wiener.Necessity.srwf_lpeq_ae hpathEq
      have hpathSections : (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j H hHb)
            (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTH t) : PParabolic.Space n → ℝ) := by
        have hincl : PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion (b := b) hTH
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTH t) :=
          Subtype.ext rfl
        rw [hincl] at hpathAE
        simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hpathAE
      exact ht.trans hpathSections.symm
    have hGlobalRep (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
        (fun x => global j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (fun x => rep j S hS (x,t.val)) := by
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet] with x hx
      have hz : (x,t.val) ∈ closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b S := by
        exact ⟨subset_closure hx, t.property.1.le, t.property.2.le.trans hTS⟩
      exact globalAgree j S hS hz
    filter_upwards [hRepSource] with t ht
    exact (hGlobalRep t).trans ht
  have hExportRep : ∀ j T (hT : b < T),
      ContinuousOn (global j) (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => global j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths j T hT) t : PParabolic.Space n → ℝ)) := by
    intro j T hT
    exact ⟨(globalCont j).mono (by
      intro z hz
      exact ⟨hz.1, hz.2.1⟩), globalSlice j T hT⟩
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hweak (j : ℕ) : PParabolic.IsWeakSupersolution p Ω (global j) := by
    simpa only [Ω] using globalWeak j
  have hcontinuous (j : ℕ) : ContinuousOn (global j) Ω := by
    simpa only [Ω] using globalContΩ j
  have hzero (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : 0 ≤ global j z :=
    (globalBounds j z hz).1
  have hupper (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : global j z ≤ a :=
    (globalBounds j z hz).2
  have hmono (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Monotone (fun j => global j z) :=
    globalMonotone z hz
  have hstepFive := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_supremum_step_five_source hn p hpE
    R b a hR ha global hweak hcontinuous hzero hupper hmono
  have hstepFive' :
      LowerSemicontinuousOn (fun z => ⨆ j : ℕ, (global j z : EReal)) Ω ∧
      (∀ z ∈ Ω, (0 : EReal) ≤ (⨆ j : ℕ, (global j z : EReal)) ∧
        (⨆ j : ℕ, (global j z : EReal)) ≤ (a : EReal)) ∧
      PParabolic.IsSuperparabolic p Ω (fun z => ⨆ j : ℕ, (global j z : EReal)) := by
    simpa only [Ω] using hstepFive
  refine ⟨hpE, paths, hsol, global, ?_, ?_, ?_, ?_, hExportRep, ?_⟩
  · exact globalContΩ
  · exact hweak
  · exact globalBounds
  · intro z hz
    exact globalMonotone z hz
  · refine ⟨fun z => ⨆ j : ℕ, (global j z : EReal), rfl, ?_⟩
    exact hstepFive'

end Wiener.Necessity
end
