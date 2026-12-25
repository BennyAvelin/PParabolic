/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Reception.Singular.CapacitaryReceptionEarlierMass
public import PParabolic.Regularity.Singular.Reception.Estimate
public import PParabolic.Supersolutions.LocalEnergy.Degenerate.PlateauPersistence
public import PParabolic.Regularity.Degenerate.TraceQuarterProofSteps
public import PParabolic.Obstacle.Penalty.Sufficiency.PositivePartContinuation
import PParabolic.Regularity.Upper.Energy.Dirichlet
import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer
import PParabolic.Regularity.Upper.Continuous.Degenerate.Exhaustion
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy Wiener.LocalEnergy.Singular.Lower Wiener.LocalEnergy.Singular.Comparison
open scoped Topology ENNReal
namespace Wiener.Reception.Singular

private theorem reception_homogeneous_plateau_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (s : ℝ) (hs : (-5:ℝ) < s) (hs1 : s < 1)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) s 1)
    (z : PParabolic.FunctionSpaces.Evolution.Time s 1 → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
      (PParabolic.Analysis.isBounded_euclideanBall 64))
    (d : PParabolic.FunctionSpaces.Evolution.Time s 1 → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
      (PParabolic.Analysis.isBounded_euclideanBall 64))
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
      (PParabolic.Analysis.isBounded_euclideanBall 64) hp (fun _ _ _ => 0) P z d)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hUcont : ContinuousOn U (PParabolic.euclideanBall 64 ×ˢ Icc (-5:ℝ) 1))
    (hshare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
        (P t : PParabolic.Space n → ℝ))
    (a b : ℝ) (hb : 0 < b)
    (hbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s 1,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ P t x ∧ P t x ≤ a)
    (hrecv : ∀ x ∈ PParabolic.euclideanBall 2, b ≤ U (x,s)) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 2 ×ˢ Ioo s 1) U G ∧
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall 2 ×ˢ Ioo s 1),
        0 ≤ U y ∧ U y ≤ M) ∧
      PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p 2 s 1 U G ∧
      PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace 2 b s 1 U := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall 64
  have hUopen : ContinuousOn U (D ×ˢ Ioo s 1) := by
    apply hUcont.mono
    intro y hy
    exact ⟨hy.1, ⟨le_of_lt (hs.trans hy.2.1), hy.2.2.le⟩⟩
  have hUmeas : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hUopen.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall 64).prod isOpen_Ioo).measurableSet
  obtain ⟨w,G,hraw0,hs0⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_of_evolutionWitness hn p
    (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64) hp hs1 P z d hw
  have hsec : ∀ᵐ t ∂volume.restrict (Ioo s 1),
      (fun x => w (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hs0] with t ht
    exact ht.1.trans (hshare (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
  have hwU : w =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s 1] U :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hraw0.value_aestronglyMeasurable hUmeas hsec
  have hrawU := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.congr_ae (h := hraw0) hwU (EventuallyEq.rfl))
  have hsub : PParabolic.euclideanBall (n := n) 2 ⊆ D := by
    intro x hx
    exact hx.trans (by norm_num : (2:ℝ)<64)
  have hraw2 := (PParabolic.Regularity.Internal.LocalEnergy.raw_supersolution_of_local_weak_solution hrawU).restrict_open
    (Set.prod_mono hsub subset_rfl) ((PParabolic.Analysis.isOpen_euclideanBall (n := n) 2).prod isOpen_Ioo)
  have hshareAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [] with t
    exact hshare (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hUbounds : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s 1, 0 ≤ U y ∧ U y ≤ a := by
    have hlo : (fun _ : PParabolic.Space n × ℝ => (0:ℝ)) ≤ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s 1] U := by
      apply PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections aestronglyMeasurable_const hUmeas
      apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
      filter_upwards [hshareAE] with t ht
      filter_upwards [ht,hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hbnd
      exact hx.symm ▸ hbnd.1
    have hhi : U ≤ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s 1] (fun _ => a) := by
      apply PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections hUmeas aestronglyMeasurable_const
      apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
      filter_upwards [hshareAE] with t ht
      filter_upwards [ht,hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hbnd
      exact hx.symm ▸ hbnd.2
    filter_upwards [hlo,hhi] with y h1 h2
    exact ⟨h1,h2⟩
  have hbounded : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall 2 ×ˢ Ioo s 1),
      0 ≤ U y ∧ U y ≤ a := by
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s 1 = volume.restrict (D ×ˢ Ioo s 1) := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      rfl
    rw [hμ] at hUbounds
    exact ae_mono (Measure.restrict_mono (Set.prod_mono hsub subset_rfl) le_rfl) hUbounds
  have hsource : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p 2 s 1 U G := by
    intro r _hr hr2 c _hsc hc1
    have hrD : PParabolic.euclideanBall (n := n) r ⊆ D := by
      intro x hx
      exact hx.trans (by linarith only [hr2] : r < 64)
    let zs : PParabolic.FunctionSpaces.Evolution.Time s 1 → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) 64) :=
      fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
    have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) hp P zs d := hw.toFullEnergyWitness hp
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hrD (P.restrictHorizon hc1.le)
    let zz : PParabolic.FunctionSpaces.Evolution.Time s c → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) r) :=
      fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isOpen_euclideanBall r) hrD
        (zs (PParabolic.Existence.Evolution.horizonTimeInclusion hc1.le t))
    let dd : PParabolic.FunctionSpaces.Evolution.Time s c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) r)
        (PParabolic.Analysis.isBounded_euclideanBall r) :=
      fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hrD (d (PParabolic.Existence.Evolution.horizonTimeInclusion hc1.le t))
    have he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall r)
        (PParabolic.Analysis.isBounded_euclideanBall r) hp Q zz dd :=
      PParabolic.Regularity.Internal.LocalEnergy.fullEnergyWitness_spatial_restrict (PParabolic.Regularity.Internal.LocalEnergy.fullEnergyWitness_restrictHorizon hfull hc1.le) hrD
    have hall : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((zs t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
      filter_upwards [hs0] with t ht
      refine ⟨hshare (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), ?_⟩
      simpa only [zs,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht.2
    have hh := MeasureTheory.QuasiMeasurePreserving.ae
      (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion hc1.le) hall
    have hprofile : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
        (zz t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)]
          (Q.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)]
          (Q.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)]
          ((zz t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
      filter_upwards [he.2.2.1,hh] with t ht hsrc
      refine ⟨ht, ?_, ?_⟩
      · have hu := ae_mono (Measure.restrict_mono hrD le_rfl) hsrc.1
        filter_upwards [hu,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hrD
          (P.interior (PParabolic.Existence.Evolution.horizonTimeInclusion hc1.le t))] with x hx hy
        exact hx.trans hy.symm
      · have hg := ae_mono (Measure.restrict_mono hrD le_rfl) hsrc.2
        filter_upwards [hg,PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p (PParabolic.Analysis.isOpen_euclideanBall 64)
          (PParabolic.Analysis.isOpen_euclideanBall r) hrD (zs (PParabolic.Existence.Evolution.horizonTimeInclusion hc1.le t))] with x hx hy
        exact hx.trans hy.symm
    refine ⟨Q,zz,dd,he.1,he.2.1,hprofile,?_⟩
    intro q θ hθ hcθ hsθ
    rw [← he.2.2.2 q θ hθ hcθ hsθ]
    apply integral_congr_ae
    filter_upwards [hprofile] with t ht
    congr 1
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht.2.1,PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp q] with x hx hq
    change U (x,t.val)*q.scalarLp x = inner ℝ ((Q.interior t : PParabolic.FunctionSpaces.ValueLp _) x)
      (((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := q) hp) : PParabolic.FunctionSpaces.ValueLp _) x)
    rw [hx,hq]
    exact mul_comm _ _
  have htrace : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace 2 b s 1 U := by
    apply PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace.of_ae_initial_trace p (by norm_num) hb hs1 hraw2
      (hbounded.mono fun _ hy => hy.1) univ (by simp)
    · intro r _hr hr2
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) r).measurableSet] with x hx
      have hx2 : x ∈ PParabolic.euclideanBall (n := n) 2 := hx.trans hr2
      have hxD : x ∈ D := hsub hx2
      have hUorig : ContinuousOn U (D ×ˢ Ioo (-5:ℝ) 1) := by
        apply hUcont.mono
        intro y hy
        exact ⟨hy.1,hy.2.1.le,hy.2.2.le⟩
      have hUat : ContinuousAt U (x,s) :=
        (hUorig (x,s) ⟨hxD,hs,hs1⟩).continuousAt
          (((PParabolic.Analysis.isOpen_euclideanBall 64).prod isOpen_Ioo).mem_nhds ⟨hxD,hs,hs1⟩)
      have ht : Tendsto (fun t : ℝ => U (x,t)) (𝓝 s) (𝓝 (U (x,s))) :=
        hUat.tendsto.comp ((continuousAt_const.prodMk continuousAt_id).tendsto)
      simpa only [Set.univ_inter] using ht.mono_left nhdsWithin_le_nhds
    · intro r _hr hr2
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) r).measurableSet] with x hx
      exact hrecv x (hx.trans hr2)
  exact ⟨G,hraw2,⟨a,hbounded⟩,hsource,htrace⟩


private theorem exists_reception_small_loss (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (b C : ℝ) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ η < 1/4 ∧
      C*((2*η)/(2:ℝ)^p.val)^(1/(2-p.val)) ≤ b/2 := by
  let α : ℝ := 1/(2-p.val)
  let d : ℝ := (2:ℝ)^p.val
  have hα : 0 < α := by dsimp only [α]; positivity
  have hc : ContinuousAt (fun t : ℝ => C*((2*t)/d)^α) 0 := by
    have hbase : ContinuousAt (fun t : ℝ => (2*t)/d) 0 := by fun_prop
    have hh : ContinuousAt (fun t : ℝ => ((2*t)/d)^α) 0 :=
      hbase.rpow_const (Or.inr hα.le)
    exact continuousAt_const.mul hh
  have hsmall : {t : ℝ | C*((2*t)/d)^α < b/2} ∈ 𝓝 0 := by
    apply hc.tendsto (Iio_mem_nhds ?_)
    simpa only [mul_zero,zero_div,Real.zero_rpow (ne_of_gt hα),mul_zero] using
      (show (0:ℝ)<b/2 by linarith)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hsmall
  let η : ℝ := min (1/8) (δ/2)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη4 : η < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have hηδ : η < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hmem : η ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hη]
    exact hηδ
  have hbound := hδsub hmem
  exact ⟨η,hη,hη4,le_of_lt hbound⟩


private theorem reception_source_mass_halfline_eq
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (N : ℕ) (ψ U : PParabolic.Space n × ℝ → ℝ)
    (hsψ : tsupport ψ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
      y.2 ∈ Icc (-33/8:ℝ) (-15/8)})
    (P : (T : ℝ) → (hT : (-5:ℝ)<T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) T)
    (hsol : ∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
      (PParabolic.Analysis.isBounded_euclideanBall 64) hp hT 0
      (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) (P T hT))
    (hUcont : ∀ (T : ℝ), (-5:ℝ) < T → ContinuousOn U (PParabolic.euclideanBall 64 ×ˢ Icc (-5:ℝ) T))
    (hshare : ∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
        (P T hT t : PParabolic.Space n → ℝ)) :
    (∫ y, (N:ℝ)*max (ψ y-U y) 0
      ∂volume.restrict (PParabolic.euclideanBall 64 ×ˢ Ioi (-5:ℝ))) =
    (∫ y, (N:ℝ)*max (ψ y-U y) 0
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall 64
  let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ y-U y) 0
  have hUpositive : ∀ x ∈ D, ∀ t : ℝ, -5 < t → 0 ≤ U (x,t) := by
    intro x hx t ht
    let T := t+1
    have hT : (-5:ℝ) < T := by dsimp only [T]; linarith
    have htT : t < T := by dsimp only [T]; linarith
    have hcont : ContinuousOn U (PParabolic.spaceTimeCylinder D (-5) T) := by
      apply (hUcont T hT).mono
      intro y hy
      exact ⟨hy.1,hy.2.1.le,hy.2.2.le⟩
    have hmeas : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) T) := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      exact hcont.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall 64).prod isOpen_Ioo).measurableSet
    have hPnon := (PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p D (PParabolic.Analysis.isOpen_euclideanBall 64)
      (PParabolic.Analysis.isBounded_euclideanBall 64) hp (-5) T hT N ψ (P T hT) (hsol T hT)).1
    have hUlower : (fun _ : PParabolic.Space n × ℝ => (0:ℝ)) ≤ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) T] U := by
      apply PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections aestronglyMeasurable_const hmeas
      apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
      filter_upwards [] with q
      filter_upwards [hshare T hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed q),hPnon (PParabolic.FunctionSpaces.Evolution.Time.toClosed q)] with x hxq hPq
      exact hxq.symm ▸ hPq
    have hneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) T, -U y ≤ 0 :=
      hUlower.mono fun _ hy => neg_nonpos.mpr hy
    have hpoint := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.pointwise_le_of_ae
      (PParabolic.Analysis.isOpen_euclideanBall 64) hcont.neg hneg
    exact neg_nonpos.mp (hpoint (x,t) ⟨hx,ht,htT⟩)
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo (-5:ℝ) 1
  let Qall : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi (-5:ℝ)
  have hzero : ∀ᵐ y ∂volume.restrict Qall, y ∉ Q → f y = 0 := by
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall 64).prod isOpen_Ioi).measurableSet]
      with y hy hout
    have ht1 : 1 ≤ y.2 := by
      by_contra hnot
      exact hout ⟨hy.1,hy.2,lt_of_not_ge hnot⟩
    have hψzero : ψ y = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have ht := (hsψ hm).2.2
      linarith only [ht1,ht]
    have hu := hUpositive y.1 hy.1 y.2 hy.2
    dsimp only [f]
    rw [hψzero,zero_sub,max_eq_right (neg_nonpos.mpr hu),mul_zero]
  have hsub : Q ⊆ Qall := by
    intro y hy
    exact ⟨hy.1,hy.2.1⟩
  have hμ : (volume.restrict Qall).restrict Q = volume.restrict Q := by
    rw [Measure.restrict_restrict ((PParabolic.Analysis.isOpen_euclideanBall 64).prod isOpen_Ioo).measurableSet,
      Set.inter_eq_left.mpr hsub]
  have hint := setIntegral_eq_integral_of_ae_compl_eq_zero hzero
  change (∫ y, f y ∂volume.restrict Qall) =
    ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1
  rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
  change (∫ y, f y ∂volume.restrict Qall) = ∫ y, f y ∂volume.restrict Q
  rw [← hμ]
  exact hint.symm


/-- Contraposition and the singular plateau loss for the actual continued
positive-part penalization family. All constants precede the obstacle data. -/
theorem _root_.PParabolic.Boundary.Internal.Reception.Singular.reception_step4_singular_continued_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ m0 c1 Cmass C η : ℝ,
      0 < m0 ∧ 0 < c1 ∧ c1 ≤ 1 ∧ 0 < Cmass ∧ 0 < C ∧
      0 < η ∧ η < 1/4 ∧
      C*((2*η)/(2:ℝ)^p.val)^(1/(2-p.val)) ≤ c1/2 ∧
      (∃ cprofile : ℝ, 0 < cprofile ∧
        c1 ≤ min 1 ((cprofile*(((5/4:ℝ)/(2:ℝ)^p.val)^(1/(2-p.val))))/2) ∧
        ∀ (T M : ℝ) (hT6 : 6 < T)
          (z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) 64))
          (z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) 0 T),
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ z0 x ∧ z0 x ≤ M) →
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), x ∉ PParabolic.euclideanBall 2 → z0 x = 0) →
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
            (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (lt_trans (by norm_num : (0:ℝ)<6) hT6)
            z0 (fun _ _ _ => 0) z →
          m0 ≤ (∫ x in PParabolic.euclideanBall 2, z0 x) →
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val → t.val ≤ 6 →
            ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2),
              cprofile*(t.val/(2:ℝ)^p.val)^(1/(2-p.val)) ≤ z t x) ∧
      ∀ (a : ℝ), 0 < a → ∀ (N : ℕ) (ψ U : PParabolic.Space n × ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ →
      tsupport ψ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
        y.2 ∈ Icc (-33/8:ℝ) (-15/8)} →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
      ∀ (P : (T : ℝ) → (hT : (-5:ℝ)<T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) T),
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) hT 0
        (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) (P T hT)) →
      (∀ (T : ℝ), (-5:ℝ) < T → ContinuousOn U (PParabolic.euclideanBall 64 ×ˢ Icc (-5:ℝ) T)) →
      (∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
          (P T hT t : PParabolic.Space n → ℝ)) →
      ∀ Cstar : ℝ, Cmass < Cstar →
      Cstar < (∫ y, (N:ℝ)*max (ψ y-U y) 0
        ∂volume.restrict (PParabolic.euclideanBall 64 ×ˢ Ioi (-5:ℝ))) →
      (∀ x ∈ PParabolic.euclideanBall 2, c1 ≤ U (x,-η)) ∧
      (∀ x ∈ PParabolic.euclideanBall 1, ∀ t ∈ Icc (-η) η,
        c1-C*((2*η)/(2:ℝ)^p.val)^(1/(2-p.val)) ≤ U (x,t)) ∧
      (∀ x ∈ PParabolic.euclideanBall 1, ∀ t ∈ Icc (-η) η, c1/2 ≤ U (x,t)) := by
  obtain ⟨m0,cstep,hm0,hcstep,hcstep1,hprofile,_hstep⟩ :=
    PParabolic.Obstacle.Internal.Reception.Singular.reception_step2_singular_literal_source n hn p hpLow hpHigh
  obtain ⟨cm,Cmass,hcm,hcm1,hCmass,hMass⟩ :=
    PParabolic.Regularity.Internal.Reception.Singular.exists_total_forcing_mass_constant_of_continuous_source n hn p hpLow hpHigh
  obtain ⟨C,_Cbar,hC,_hCbar,hPlateau⟩ :=
    PParabolic.Supersolutions.Internal.LocalEnergy.exists_singular_plateau_comparison n hn ⟨p,hpHigh⟩
  let c1 : ℝ := min cm cstep
  have hc1 : 0 < c1 := lt_min hcm hcstep
  have hc1cm : c1 ≤ cm := min_le_left _ _
  have hc1step : c1 ≤ cstep := min_le_right _ _
  have hc1one : c1 ≤ 1 := hc1step.trans hcstep1
  obtain ⟨η,hη,hη4,hloss⟩ := Wiener.Reception.Singular.exists_reception_small_loss p hpHigh c1 C hc1
  obtain ⟨cprofile,hcprofile,hcstepEq,hpos⟩ := hprofile
  refine ⟨m0,c1,Cmass,C,η,hm0,hc1,hc1one,hCmass,hC,hη,hη4,hloss,?_,?_⟩
  · refine ⟨cprofile,hcprofile,?_,hpos⟩
    rw [← hcstepEq]
    exact hc1step
  · intro a ha N ψ U hψ hsψ hψbounds P hsol hUcont hshare Cstar hCstar hmass
    let hpE := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
    let P1 : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) 1 := P 1 (by norm_num)
    let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ y-U y) 0
    have hP1 : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) hpE (by norm_num : (-5:ℝ)<1) 0
        (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) P1 := hsol 1 (by norm_num)
    have hcont1 : ContinuousOn U (PParabolic.euclideanBall 64 ×ˢ Icc (-5:ℝ) 1) :=
      hUcont 1 (by norm_num)
    have hshare1 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
          (P1 t : PParabolic.Space n → ℝ) := hshare 1 (by norm_num)
    obtain ⟨hf,hfb,hfs,hforced,hPbound⟩ :=
      PParabolic.Obstacle.Internal.Reception.Singular.reception_singular_literal_source_inputs n hn p hpLow a ha.le N ψ hψ hsψ hψbounds
        P1 hP1 U hcont1 hshare1
    have hUopen : ContinuousOn U (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 64) (-5) 1) := by
      apply hcont1.mono
      intro y hy
      exact ⟨hy.1,hy.2.1.le,hy.2.2.le⟩
    have hUmeas : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1) := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      exact hUopen.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall 64).prod isOpen_Ioo).measurableSet
    have hshareAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
          (P1.interior t : PParabolic.Space n → ℝ) := by
      filter_upwards [] with t
      exact hshare1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hmassEq := Wiener.Reception.Singular.reception_source_mass_halfline_eq hn p hpE N ψ U hsψ P hsol hUcont hshare
    have hmassFinite : Cstar < ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 64) (-5) 1 := by
      rw [← hmassEq]
      exact hmass
    have hrecv : ∀ x ∈ PParabolic.euclideanBall (n := n) 2, c1 ≤ U (x,-η) := by
      intro x hx
      by_contra hnot
      have hsmall : U (x,-η) < cm := (lt_of_not_ge hnot).trans_le hc1cm
      have hh := hMass a ((N:ℝ)*a) f P1 hforced hPbound hf hfb hfs U hUmeas
        hshareAE hUopen η ⟨hη,hη4⟩ ⟨x,hx,hsmall⟩
      linarith only [hCstar,hmassFinite,hh]
    have hclip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p (PParabolic.euclideanBall 64)
      (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64) hpE (-5) 1
      (by norm_num) N ψ P1 hP1
    have hpen : PParabolic.Boundary.Internal.LocalEnergy.IsContinuousZeroDataPenalty hn p (PParabolic.euclideanBall 64)
        (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64) hpE (-5) 1
        (by norm_num) N ψ U := by
      refine ⟨hcont1,P1,?_,hshare1⟩
      change PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) hpE (by norm_num : (-5:ℝ)<1) 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P1
      exact hclip.2
    have hzero : ∀ x : PParabolic.Space n, ∀ t ∈ Ioo (-η) (1:ℝ), ψ (x,t) = 0 := by
      intro x t ht
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have htime := (hsψ hm).2.2
      linarith only [hη4,ht.1,htime]
    have hstart : (-5:ℝ) ≤ -η := by linarith only [hη4]
    obtain ⟨Pr,z,d,hw,hshareR⟩ := PParabolic.Boundary.Internal.LocalEnergy.continuous_penalty_homogeneous_after hn p
      (PParabolic.euclideanBall 64) (PParabolic.Analysis.isOpen_euclideanBall 64) (PParabolic.Analysis.isBounded_euclideanBall 64)
      hpE (-5) 1 (by norm_num) N ψ U hpen (-η) hstart hzero
    have hs : (-5:ℝ) < -η := by linarith only [hη4]
    have hs1 : -η < (1:ℝ) := by linarith only [hη]
    have hboundR : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-η) 1,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64), 0 ≤ Pr t x ∧ Pr t x ≤ a := by
      intro t
      let t0 : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1 := ⟨t.val,hs.le.trans t.property.1,t.property.2⟩
      filter_upwards [hshareR t,hshare1 t0,hPbound t0] with x hr ho hbnd
      have heq : Pr t x = P1 t0 x := hr.symm.trans ho
      rw [heq]
      exact hbnd
    obtain ⟨G,hraw,hbounded,henergy,htrace⟩ := Wiener.Reception.Singular.reception_homogeneous_plateau_data
      hn p hpE (-η) hs hs1 Pr z d hw U hcont1 hshareR a c1 hc1 hboundR hrecv
    have hcomparison := hPlateau 2 c1 (-η) 1 (by norm_num) hc1 hs1 U G
      hraw hbounded henergy htrace
    have hUlocal : ContinuousOn U (PParabolic.euclideanBall 2 ×ˢ Ioo (-η) (1:ℝ)) := by
      apply hcont1.mono
      intro y hy
      exact ⟨hy.1.trans (by norm_num : (2:ℝ)<64),
        ⟨by linarith only [hy.2.1,hη4],hy.2.2.le⟩⟩
    have hOpen : IsOpen (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (-η) (1:ℝ)) :=
      (PParabolic.Analysis.isOpen_euclideanBall 2).prod isOpen_Ioo
    have hpow0 : 0 ≤ ((2*η)/(2:ℝ)^p.val)^(1/(2-p.val)) := by positivity
    have hdisplay : ∀ x ∈ PParabolic.euclideanBall (n := n) 1, ∀ t ∈ Icc (-η) η,
        c1-C*((2*η)/(2:ℝ)^p.val)^(1/(2-p.val)) ≤ U (x,t) := by
      intro x hx t ht
      have hxLen : PParabolic.spatialLength x < (1:ℝ) := hx
      have hx2 : x ∈ PParabolic.euclideanBall (n := n) 2 := hxLen.trans (by norm_num : (1:ℝ)<2)
      by_cases ht0 : t = -η
      · rw [ht0]
        linarith only [hrecv x hx2,mul_nonneg hC.le hpow0]
      · have hts : -η < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have ht1 : t < (1:ℝ) := by linarith only [ht.2,hη4]
        let y : PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo (-η) (1:ℝ) := ⟨(x,t),hx2,hts,ht1⟩
        have hxHalf : PParabolic.spatialLength x ≤ (2:ℝ)/2 := by norm_num; exact hxLen.le
        have hcan := hcomparison.2.2.2.2 x hxHalf t ⟨hts,ht1⟩ y.property
        rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt _ hOpen U y
          ((hUlocal y.val y.property).continuousAt (hOpen.mem_nhds y.property))] at hcan
        have hpoint : c1-C*((t-(-η))/(2:ℝ)^p.val)^(1/(2-p.val)) ≤ U (x,t) :=
          EReal.coe_le_coe_iff.mp hcan
        have hden : 0 < (2:ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
        have hbase0 : 0 ≤ (t-(-η))/(2:ℝ)^p.val := by positivity
        have hbase : (t-(-η))/(2:ℝ)^p.val ≤ (2*η)/(2:ℝ)^p.val := by
          apply div_le_div_of_nonneg_right _ hden.le
          linarith only [ht.2]
        have hα : 0 ≤ 1/(2-p.val) := by positivity
        have hpow := Real.rpow_le_rpow hbase0 hbase hα
        have hmul := mul_le_mul_of_nonneg_left hpow hC.le
        linarith only [hpoint,hmul]
    refine ⟨hrecv,hdisplay,?_⟩
    intro x hx t ht
    have hh := hdisplay x hx t ht
    linarith only [hloss,hh]


/-- Step 4 of the proof of `lem:reception` for `p_c < p < 2`: if the total forcing mass exceeds `C_*`,
Step 2 gives a large earlier mass, and the comparison solution of `s:BIV-lower` started from it gives
the lower bound `c₁ ≤ U` on `B_1 × [-1/8, 1/8]`. -/
theorem _root_.PParabolic.Boundary.Internal.Reception.Singular.reception_step4_singular_direct_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ m0 c1 Cmass : ℝ, 0 < m0 ∧ 0 < c1 ∧ c1 ≤ 1/2 ∧ 0 < Cmass ∧
      ∀ (a : ℝ), 0 < a → ∀ (N : ℕ) (ψ U : PParabolic.Space n × ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ →
      tsupport ψ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
        y.2 ∈ Icc (-33/8:ℝ) (-15/8)} →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
      ∀ (P : (T : ℝ) → (hT : (-5:ℝ)<T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) 64) (-5) T),
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall 64)
        (PParabolic.Analysis.isBounded_euclideanBall 64) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) hT 0
        (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) (P T hT)) →
      (∀ (T : ℝ), (-5:ℝ) < T → ContinuousOn U (PParabolic.euclideanBall 64 ×ˢ Icc (-5:ℝ) T)) →
      (∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 64)]
          (P T hT t : PParabolic.Space n → ℝ)) →
      ∀ Cstar : ℝ, Cmass < Cstar →
      Cstar < (∫ y, (N:ℝ)*max (ψ y-U y) 0
        ∂volume.restrict (PParabolic.euclideanBall 64 ×ˢ Ioi (-5:ℝ))) →
      ∀ x ∈ PParabolic.euclideanBall 1, ∀ t ∈ Icc (-(1/8:ℝ)) (1/8), c1 ≤ U (x,t) := by
  let comparison :=
    PParabolic.Obstacle.Internal.Reception.Singular.reception_step2_singular_literal_source
      n hn p hpLow hpHigh
  let m0 := Classical.choose comparison
  let cL := Classical.choose (Classical.choose_spec comparison)
  have hm0 : 0 < m0 := (Classical.choose_spec (Classical.choose_spec comparison)).1
  have hcL : 0 < cL := (Classical.choose_spec (Classical.choose_spec comparison)).2.1
  let c1 := min cL (1/2)
  have hc1 : 0 < c1 := lt_min hcL (by norm_num)
  let earlierMassBound :=
    PParabolic.Regularity.Internal.Reception.Singular.exists_total_forcing_mass_of_earlier_mass_bound
      n hn p hpLow hpHigh m0 hm0.le
  let Cmass := Classical.choose earlierMassBound
  refine ⟨m0,c1,Cmass,hm0,hc1,min_le_right _ _,(Classical.choose_spec earlierMassBound).1,?_⟩
  intro a ha N ψ U hψ hsψ hψbounds P hsol hUcont hshare Cstar hCstar hmass
  let D := PParabolic.euclideanBall (n := n) 64
  let hpE := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  have htime : (-5:ℝ) < 1 := by norm_num
  let P1 := P 1 htime
  let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ y-U y) 0
  have hcont1 := hUcont 1 htime
  have hshare1 := hshare 1 htime
  obtain ⟨hf,hfb,hfs,hforced,hPbound⟩ :=
    PParabolic.Obstacle.Internal.Reception.Singular.reception_singular_literal_source_inputs
      n hn p hpLow a ha.le N ψ hψ hsψ hψbounds P1 (hsol 1 htime) U hcont1 hshare1
  have hUopen : ContinuousOn U (PParabolic.spaceTimeCylinder D (-5) 1) :=
    hcont1.mono fun _ hy => ⟨hy.1,hy.2.1.le,hy.2.2.le⟩
  have hUmeas : AEStronglyMeasurable U
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hUopen.aestronglyMeasurable
      ((PParabolic.Analysis.isOpen_euclideanBall 64).prod isOpen_Ioo).measurableSet
  have hshareAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (P1.interior t : PParabolic.Space n → ℝ) :=
    Eventually.of_forall fun t => hshare1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hmassEq :=
    reception_source_mass_halfline_eq hn p hpE N ψ U hsψ P hsol hUcont hshare
  have hmassFinite : Cstar < ∫ y, f y
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (-5) 1 := by
    rw [← hmassEq]
    exact hmass
  have hearlier : ∃ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      t.val ∈ Icc (-17/4:ℝ) (-7/4) ∧ m0 < ∫ x in PParabolic.euclideanBall 2, P1 t x := by
    by_contra! hsmall
    have hbound := (Classical.choose_spec earlierMassBound).2
      a ((N:ℝ)*a) f P1 hforced hPbound hf hfb hfs U hUmeas hshareAE hsmall
    exact (not_lt_of_ge hbound) (hCstar.trans hmassFinite)
  obtain ⟨t,ht,htMass⟩ := hearlier
  have hsub : PParabolic.euclideanBall (n := n) 2 ⊆ D :=
    fun _ hx => hx.trans (by norm_num : (2:ℝ) < 64)
  have htMassU : m0 < ∫ x in PParabolic.euclideanBall 2, U (x,t.val) := by
    rw [integral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) (hshare1 t))]
    exact htMass
  have htI : t.val ∈ Icc (-9/2:ℝ) (-3/2) :=
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hcomparison := (Classical.choose_spec (Classical.choose_spec comparison)).2.2.2.2
    a ha.le N ψ hψ hsψ hψbounds P1 (hsol 1 htime) U hcont1 hshare1
  obtain ⟨_a0,v,_Z,_hZmeas,_hZshare,_hdatum,_hdatumBound,_hdatumSupport,_hdatumMass,
    _hdatumIntegrable,_hdatumLp,_hv,_hunique,⟨h1H,_hpathOrder,horder⟩,hlower,_⟩ :=
    hcomparison.1 t htI
  intro x hx s hs
  have hts : t.val ≤ s := by linarith only [ht.2,hs.1]
  have hs1 : s ≤ 1 := by linarith only [hs.2]
  let r : PParabolic.FunctionSpaces.Evolution.ClosedTime t.val 1 := ⟨s,hts,hs1⟩
  let q : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 8 :=
    PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftClosedTime t.val
      (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion h1H r)
  have hqval : q.val = s-t.val := rfl
  have hqLow : (5/4:ℝ) ≤ q.val := by rw [hqval]; linarith only [ht.2,hs.1]
  have hqHigh : q.val ≤ 5 := by rw [hqval]; linarith only [ht.1,hs.2]
  have hshift :
      ((PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath t.val v).restrictHorizon
        h1H) r = v q := rfl
  have horderB2 := ae_restrict_of_ae_restrict_of_subset hsub (horder r)
  rw [hshift] at horderB2
  have hslice : ∀ᵐ z ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 2),
      2*c1 ≤ U (z,s) := by
    filter_upwards [hlower htMassU q hqLow hqHigh,horderB2] with z hlow hle
    exact (mul_le_mul_of_nonneg_left (min_le_left cL (1/2)) (by norm_num)).trans (hlow.trans hle)
  -- Apply the continuous order lemma to the spatial slice extended constantly in time.
  let negSlice : PParabolic.Space n × ℝ → ℝ := fun y => -U (y.1,s)
  have hsliceCont : ContinuousOn negSlice
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall 2) (-5) 1) := by
    apply hcont1.neg.comp (continuous_fst.prodMk continuous_const).continuousOn
    intro y hy
    exact ⟨hsub hy.1,by linarith only [hs.1],hs1⟩
  have hsliceAE : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall 2) (-5) 1, negSlice y ≤ -(2*c1) :=
    Measure.quasiMeasurePreserving_fst.ae (hslice.mono fun _ hy => neg_le_neg hy)
  have hx2 : x ∈ PParabolic.euclideanBall (n := n) 2 := hx.trans (by norm_num : (1:ℝ) < 2)
  have hpoint :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.pointwise_le_of_ae
      (PParabolic.Analysis.isOpen_euclideanBall 2) hsliceCont hsliceAE (x,0)
      ⟨hx2,by norm_num,by norm_num⟩
  exact (by linarith only [hc1] : c1 ≤ 2*c1).trans (neg_le_neg_iff.mp hpoint)

end Wiener.Reception.Singular
end
