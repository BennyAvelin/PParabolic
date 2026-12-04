/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RemovalRetainedObstacleComposition
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltyRepresentativeUniqueness
public import PParabolic.Capacity.CompactCapacityHeightConsistency
public import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
import PParabolic.Boundary.Necessity.RemovalWholePenaltyConstruction
public import PParabolic.Capacity.WholeSpace.WholeSpacePenaltyLimit
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped ENNReal Topology CompactlySupported
open Filter Wiener.LocalEnergy.Weak.Trace
private theorem penalty_path_zero_lateral_trace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (R b T : ℝ) (hbt : b < T)
    (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbt 0 g P)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P.interior t : PParabolic.Space n → ℝ)) :
    ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t) := by
  obtain ⟨_hinit,z,d,hw⟩ := hP
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p)
    (ho := PParabolic.Analysis.isOpen_euclideanBall R) (hb := PParabolic.Analysis.isBounded_euclideanBall R)
  let wT : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R) := fun t => E (z t)
  have hwmT : MemLp wT p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := E.toContinuousLinearMap.comp_memLp' hw.1
  let w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R) :=
    Function.extend (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) wT (fun _ => 0)
  have hwe (t : PParabolic.FunctionSpaces.Evolution.Time b T) : w t.val = wT t := Subtype.val_injective.extend_apply _ _ t
  have hwm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (memLp_congr_ae (Eventually.of_forall hwe)).mpr hwmT
  refine ⟨w,PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp hwm,?_⟩
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [hw.2.2.1,hrep] with t ht hsec
  rw [hwe t]
  change ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] _
  exact ((z t).toValueLp_ae hpE).symm.trans
    ((EventuallyEq.of_eq (congrArg (fun q : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) => (q : PParabolic.Space n → ℝ)) ht)).trans hsec.symm)
private theorem penalty_continuous_initial_zero_collar {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (R b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a) (N : ℕ)
    (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbc 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N φ) P)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : ContinuousOn u (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c))
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c, (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P.interior t : PParabolic.Space n → ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ b + 2*δ < c ∧
      ∀ y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (b+2*δ), u y = 0 := by
  obtain ⟨δ,hδ,hδc,_hφzero,hPzero⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_initial_zero_strip hn p (PParabolic.euclideanBall R)
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE b c hbc N a ha φ hφ hcφ hsφ hφa P hP
  have hsec : ∀ᵐ t ∂volume.restrict (Ioo b (b+2*δ)),
      (fun x => u (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun _ => 0 := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    have hsmall := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion (le_refl b) hδc.le).ae hrep
    filter_upwards [hsmall] with t ht
    let tc : PParabolic.FunctionSpaces.Evolution.ClosedTime b c := ⟨t.val,t.property.1.le,(t.property.2.trans hδc).le⟩
    have hz : P tc = 0 := hPzero tc t.property.2.le
    have hzero : ((0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun _ => 0 :=
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))
    exact ht.trans ((EventuallyEq.of_eq (congrArg (fun q : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) => (q : PParabolic.Space n → ℝ)) hz)).trans hzero)
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioo b (b+2*δ)),
      ∀ x ∈ PParabolic.euclideanBall R, u (x,t) = 0 := by
    filter_upwards [hsec,ae_restrict_mem isOpen_Ioo.measurableSet] with t ht hti
    have hc : ContinuousOn (fun x => u (x,t)) (PParabolic.euclideanBall R) := by
      apply hu.comp (continuous_id.prodMk continuous_const).continuousOn
      intro x hx
      exact ⟨hx,hti.1,hti.2.trans hδc⟩
    exact Measure.eqOn_open_of_ae_eq ht (PParabolic.Analysis.isOpen_euclideanBall R) hc continuousOn_const
  refine ⟨δ,hδ,hδc,?_⟩
  intro y hy
  have hcont : ContinuousOn (fun t => u (y.1,t)) (Ioo b (b+2*δ)) := by
    apply hu.comp (continuous_const.prodMk continuous_id).continuousOn
    intro t ht
    exact ⟨hy.1,ht.1,ht.2.trans hδc⟩
  have hae : (fun t => u (y.1,t)) =ᵐ[volume.restrict (Ioo b (b+2*δ))] fun _ => 0 := by
    filter_upwards [hpoint] with t ht
    exact ht y.1 hy.1
  exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hcont continuousOn_const hy.2

private theorem removal_ball_added_source_mass_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hφa : ∀ z, 0 ≤ φ z ∧ φ z ≤ a) (j : ℕ) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u z ∧ u z ≤ a) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) u ∧
      (∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
        ∃ path : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ T (hT : b < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
            (path T hT)) ∧
        (∀ T (hT : b < T),
          ContinuousOn u (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (path T hT) t : PParabolic.Space n → ℝ))) ∧
      ∃ μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder R b),
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder R b) u J ∧
          ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J η.val)
              (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
            (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J η.val z) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, η.val z.val ∂μ) ∧
        μ.support ⊆ {z : PParabolic.Analysis.Comparison.continuationCylinder R b | z.val ∈ tsupport φ} ∧
        μ (Subtype.val ⁻¹' tsupport φ) ≤
          PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p
            (Or.inr hp2) ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩
            (Subtype.val ⁻¹' tsupport φ) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
          (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
            ((j+1:ℕ):ℝ)*max (φ z-u z) 0 * η.val z) =
            ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, η.val z.val ∂μ) ∧
        (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ) * max (φ y-u y) 0)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b c) ≤
            PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
              ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩ ∧
        (∃ F : C_c(PParabolic.Space n × ℝ, ℝ),
          (∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
            F y = ((j+1:ℕ):ℝ)*max (φ y-u y) 0) ∧
          μ = Measure.comap (Subtype.val : PParabolic.Analysis.Comparison.continuationCylinder R b → PParabolic.Space n × ℝ)
            (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (tsupport φ) F y)))) ∧
        (∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
          0 ≤ ((j+1:ℕ):ℝ)*max (φ y-u y) 0 ∧
          ((j+1:ℕ):ℝ)*max (φ y-u y) 0 ≤ ((j+1:ℕ):ℝ)*a ∧
          (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (φ y-u y) 0 = 0)) ∧
        IntegrableOn (fun y => ((j+1:ℕ):ℝ)*max (φ y-u y) 0)
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) volume ∧
        (∫ y in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c,
          ((j+1:ℕ):ℝ)*max (φ y-u y) 0) ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
            ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩).toReal := by
  obtain ⟨u,hcont,hbound,hweak,hpath,μ,hμloc,hμreg,⟨G,hG,hGrep⟩,hsupport,hcap,hsource⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_actual_penalty_reaction_capacity_bound hn p hp2 R b c a hR hbc ha
      φ hφ hcφ hsφ hφa j
  obtain ⟨hpE,path,hsol,hrep⟩ := hpath
  obtain ⟨v,hvcont,_hvbound,hpE',path',hvsol,hvrep,hmass⟩ :=
    PParabolic.Boundary.Internal.Necessity.removal_actual_penalty_source_capacity_mass_bound hn p hp2 R b c a hR hbc ha
      φ hφ hcφ hsφ hφa j
  have huQ : ContinuousOn u (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) := by
    apply hcont.mono
    intro y hy
    exact ⟨hy.1,hy.2.1⟩
  have hvQ : ContinuousOn v (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) := by
    apply hvcont.mono
    intro y hy
    exact ⟨hy.1,hy.2.1⟩
  have he := PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpE (PParabolic.euclideanBall R)
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b c a hbc ha.le φ hφ hφa (j+1)
    (path c hbc) (path' c hbc) u v (hsol c hbc) (hvsol c hbc)
    huQ hvQ (hrep c hbc).2 (hvrep c hbc).2
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) b c =
      volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hreact : (fun y => ENNReal.ofReal (((j+1:ℕ):ℝ) * max (φ y-u y) 0)) =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b c]
      (fun y => ENNReal.ofReal (((j+1:ℕ):ℝ) * max (φ y-max (v y) 0) 0)) := by
    rw [hmeasure]
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo)] with y hy
    have hu := (hbound y ⟨hy.1,hy.2.1⟩).1
    rw [← he hy, max_eq_left hu]
  have hmass' : (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ) * max (φ y-u y) 0)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b c) ≤
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
          ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩ := by
    rw [lintegral_congr_ae hreact]
    exact hmass
  have hsrc (y : PParabolic.Space n × ℝ) (hy : y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) :
      0 ≤ ((j+1:ℕ):ℝ)*max (φ y-u y) 0 ∧
      ((j+1:ℕ):ℝ)*max (φ y-u y) 0 ≤ ((j+1:ℕ):ℝ)*a ∧
      (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (φ y-u y) 0 = 0) := by
    have hj : 0 ≤ ((j+1:ℕ):ℝ) := Nat.cast_nonneg _
    refine ⟨mul_nonneg hj (le_max_right _ _),
      mul_le_mul_of_nonneg_left (max_le (by linarith [(hφa y).2,(hbound y hy).1]) ha.le) hj, ?_⟩
    intro hyK
    have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport hyK
    have hm : max (φ y-u y) 0 = 0 := by
      apply max_eq_right
      rw [hz]
      linarith [(hbound y hy).1]
    rw [hm,mul_zero]
  let f : PParabolic.Space n × ℝ → ℝ := fun y => ((j+1:ℕ):ℝ)*max (φ y-u y) 0
  have hfcont : ContinuousOn f (tsupport φ) := by
    exact continuousOn_const.mul (continuous_max.comp_continuousOn
      ((hφ.continuousOn.sub (huQ.mono hsφ)).prodMk continuousOn_const))
  have hfK : IntegrableOn f (tsupport φ) volume := hfcont.integrableOn_compact hcφ.isCompact
  have hfi : IntegrableOn f (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) volume := by
    have hi : IntegrableOn ((tsupport φ).indicator f) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) volume :=
      (hfK.integrable_indicator (isClosed_tsupport φ).measurableSet).integrableOn
    apply hi.congr
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo)] with y hy
    by_cases hyK : y ∈ tsupport φ
    · simp [hyK]
    · have hzero := (hsrc y ⟨hy.1,hy.2.1⟩).2.2 hyK
      simp only [indicator_of_notMem hyK]
      exact hzero.symm
  have hf0 : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c), 0 ≤ f y :=
    ae_of_all _ (fun y => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  let d : PParabolic.CapacityDatum n := ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩
  obtain ⟨_μ,_hl,_hr,_hrep,_hsupp,_hmem,_hupper,_hsup,_heq,_hid,_hidreal,_hcapμ,_hSup,_hreal,_hrealSet,hfin,_hfinreal⟩ :=
    PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p (Or.inr hp2) d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hKΩ : tsupport φ ⊆ Ω := by
    intro y hy
    have h := hsφ hy
    exact ⟨h.1,h.2.1⟩
  let K : Set Ω := Subtype.val ⁻¹' tsupport φ
  have hKcompact : IsCompact K :=
    (Topology.IsEmbedding.subtypeVal).isInducing.isCompact_preimage' hcφ
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hKΩ)
  let frel : Ω → ℝ := fun y => ((j+1:ℕ):ℝ)*max (φ y.val-u y.val) 0
  have hfrel : Continuous frel := by
    dsimp [frel]
    have hucont : Continuous (fun y : Ω => u y.val) :=
      hcont.comp_continuous continuous_subtype_val (fun y => y.property)
    exact continuous_const.mul (((hφ.comp continuous_subtype_val).sub hucont).max continuous_const)
  have hfrelSupp : tsupport frel ⊆ K := by
    apply closure_minimal ?_ hKcompact.isClosed
    intro y hy
    change frel y ≠ 0 at hy
    by_contra hyK
    apply hy
    exact (hsrc y.val y.property).2.2 (by simpa only [K,Set.mem_preimage,Subtype.coe_eta] using hyK)
  let fC : C_c(Ω, ℝ) :=
    ⟨⟨frel,hfrel⟩,hKcompact.of_isClosed_subset isClosed_closure hfrelSupp⟩
  let F : C_c(PParabolic.Space n × ℝ, ℝ) := PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hΩ fC
  have hFΩ (y : PParabolic.Space n × ℝ) (hy : y ∈ Ω) : F y = f y := by
    change (PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hΩ fC) y = frel ⟨y,hy⟩
    rw [PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply_of_mem hΩ fC y hy]
    rfl
  have hFK : IntegrableOn (F : PParabolic.Space n × ℝ → ℝ) (tsupport φ) volume :=
    F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport |>.integrableOn
  have hFK0 : ∀ᵐ y ∂volume.restrict (tsupport φ), 0 ≤ F y := by
    filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with y hy
    rw [hFΩ y (hKΩ hy)]
    exact (hsrc y (hKΩ hy)).1
  have hden := PParabolic.Capacity.Internal.Necessity.source_restricted_density_measure_source Ω hΩ (tsupport φ) hcφ.isCompact hKΩ F hFK hFK0
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
    (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (tsupport φ) F y)))
  have hνrep (η : PParabolic.Analysis.smoothTestSubmodule Ω) :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G η.val y) = ∫ y : Ω, η.val y.val ∂ν := by
    have hh := (hden.2.2.2.2.2.2 F.continuous.measurable) η
    calc
      _ = ∫ y in Ω, f y * η.val y := (hGrep η).2.trans (hsource η).symm
      _ = ∫ y in Ω, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (tsupport φ) F y * η.val y := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
        by_cases hyK : y ∈ tsupport φ
        · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hyK,hFΩ y hy]
        · have hz := (hsrc y hy).2.2 hyK
          simp only [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,indicator_of_notMem hyK,zero_mul]
          change f y * η.val y = 0
          rw [show f y = 0 from hz,zero_mul]
      _ = ∫ y : Ω, η.val y.val ∂ν := hh.2.symm
  obtain ⟨μ₀,_hμ₀,huniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ u hweak
  have hμeq := huniq μ ⟨hμloc,hμreg,G,hG,hGrep⟩
  have hνeq := huniq ν ⟨hden.2.1,hden.2.2.1,G,hG,fun η => ⟨(hGrep η).1,hνrep η⟩⟩
  have hμν : μ = ν := hμeq.trans hνeq.symm
  have hreal := ENNReal.toReal_mono hfin.ne hmass'
  have hlin := ofReal_integral_eq_lintegral_ofReal hfi hf0
  rw [hmeasure, ← hlin, ENNReal.toReal_ofReal (integral_nonneg_of_ae hf0)] at hreal
  exact ⟨u,hcont,hbound,hweak,⟨hpE,path,hsol,hrep⟩,μ,hμloc,hμreg,⟨G,hG,hGrep⟩,hsupport,hcap,hsource,hmass',⟨F,hFΩ,hμν⟩,hsrc,hfi,hreal⟩
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_added_source_mass_admissible {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hφa : ∀ z, 0 ≤ φ z ∧ φ z ≤ a) (j : ℕ) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u z ∧ u z ≤ a) ∧
      PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) u ∧
      (∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
        ∃ path : PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ T (hT : b < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
            (path T hT)) ∧
        (∀ T (hT : b < T),
          ContinuousOn u (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior (path T hT) t : PParabolic.Space n → ℝ))) ∧
      ∃ μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder R b),
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder R b) u J ∧
          ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J η.val)
              (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
            (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J η.val z) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, η.val z.val ∂μ) ∧
        μ.support ⊆ {z : PParabolic.Analysis.Comparison.continuationCylinder R b | z.val ∈ tsupport φ} ∧
        μ (Subtype.val ⁻¹' tsupport φ) ≤
          PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p
            (Or.inr hp2) ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩
            (Subtype.val ⁻¹' tsupport φ) ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
          (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
            ((j+1:ℕ):ℝ)*max (φ z-u z) 0 * η.val z) =
            ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, η.val z.val ∂μ) ∧
        (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ) * max (φ y-u y) 0)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b c) ≤
            PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
              ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩ ∧
        (∃ F : C_c(PParabolic.Space n × ℝ, ℝ),
          (∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
            F y = ((j+1:ℕ):ℝ)*max (φ y-u y) 0) ∧
          μ = Measure.comap (Subtype.val : PParabolic.Analysis.Comparison.continuationCylinder R b → PParabolic.Space n × ℝ)
            (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (tsupport φ) F y)))) ∧
        (∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
          0 ≤ ((j+1:ℕ):ℝ)*max (φ y-u y) 0 ∧
          ((j+1:ℕ):ℝ)*max (φ y-u y) 0 ≤ ((j+1:ℕ):ℝ)*a ∧
          (y ∉ tsupport φ → ((j+1:ℕ):ℝ)*max (φ y-u y) 0 = 0)) ∧
        IntegrableOn (fun y => ((j+1:ℕ):ℝ)*max (φ y-u y) 0)
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) volume ∧
        (∫ y in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c,
          ((j+1:ℕ):ℝ)*max (φ y-u y) 0) ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
            ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩).toReal ∧
        (let d : PParabolic.CapacityDatum n := ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩
         μ ∈ {ν : Measure (PParabolic.Capacity.continuation d) |
          IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
          ν.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} ∧
          ∃ w : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            (∀ z : PParabolic.Capacity.continuation d, 0 ≤ w z.val ∧ w z.val ≤ d.height) ∧
            PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Capacity.continuation d) w ∧
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) w G ∧
            (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G η.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
              Integrable (fun z : PParabolic.Capacity.continuation d => η.val z.val) ν ∧
              (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w G η.val z) =
                ∫ z : PParabolic.Capacity.continuation d, η.val z.val ∂ν) ∧
            Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)))
              (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter d.bottom d.top) (𝓝 0) ∧
            (∀ T : ℝ, d.bottom < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
              MemLp z p.q (volume.restrict (Ioo d.bottom T)) ∧
              ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
                ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)] fun x => w (x,t))}) := by
  obtain ⟨u,hcont,hbound,hweak,⟨hpE,path,hsol,hrep⟩,μ,hμloc,hμreg,⟨G,hG,hGrep⟩,
    hsupp,hcap,hsource,hmass,hF,hsrc,hfi,hreal⟩ :=
      Wiener.Necessity.removal_ball_added_source_mass_source hn p hp2 R b c a hR hbc ha φ hφ hcφ hsφ hφa j
  have huQ : ContinuousOn u (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) := by
    apply hcont.mono
    intro y hy
    exact ⟨hy.1,hy.2.1⟩
  obtain ⟨δ,hδ,hδc,hzero⟩ := Wiener.Necessity.penalty_continuous_initial_zero_collar hn p R b c a hbc ha.le
    φ hφ hcφ hsφ hφa (j+1) hpE (path c hbc) (hsol c hbc) u huQ (hrep c hbc).2
  have hnear : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c, t ∈ Ioo b (b+2*δ) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin b c)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by linarith : b < b+2*δ))] with t ht htδ
    exact ⟨ht.1,htδ⟩
  have hinitial : Tendsto (fun t : ℝ => eLpNorm (fun x => u (x,t)) 2
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hnear] with t ht
    have he : (fun x => u (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun _ => 0 := by
      filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
      exact hzero (x,t) ⟨hx,ht⟩
    rw [eLpNorm_congr_ae he]
    change 0 = eLpNorm (0 : PParabolic.Space n → ℝ) 2 _
    simp
  have htrace : ∀ T : ℝ, b < T → ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t) := by
    intro T hT
    exact Wiener.Necessity.penalty_path_zero_lateral_trace hn p R b T hT hpE (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ)
      (path T hT) (hsol T hT) u (hrep T hT).2
  let : IsLocallyFiniteMeasure μ := hμloc
  let : Measure.Regular μ := hμreg
  have hμadm : μ ∈ {ν : Measure (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) |
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {z : PParabolic.Analysis.Comparison.continuationCylinder R b | z.val ∈ tsupport φ} ∧
      ∃ w : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        (∀ z : PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ w z.val ∧ w z.val ≤ a) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Analysis.Comparison.continuationCylinder R b) w ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder R b) w H ∧
        (∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H η.val) (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder R b => η.val z.val) ν ∧
          (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H η.val z) =
            ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, η.val z.val ∂ν) ∧
        Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0) ∧
        (∀ T : ℝ, b < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall R),
          MemLp z p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T), ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => w (x,t))} := by
    refine ⟨hμloc,hμreg,hsupp,u,G,(fun z => hbound z.val z.property),hweak.1,hG,?_,hinitial,htrace⟩
    intro η
    exact ⟨(hGrep η).1,PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ η,(hGrep η).2⟩
  exact ⟨u,hcont,hbound,hweak,⟨hpE,path,hsol,hrep⟩,μ,hμloc,hμreg,⟨G,hG,hGrep⟩,
    hsupp,hcap,hsource,hmass,hF,hsrc,hfi,hreal,hμadm⟩
end Wiener.Necessity
