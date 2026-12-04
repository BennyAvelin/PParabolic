/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Reception.CapacitaryReceptionOuterObstacles
public import PParabolic.Capacity.Sufficiency.Penalization.ContinuousPenalization
public import PParabolic.Obstacle.Penalty.NecessityPositivePartContinuation
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Boundary.Reception.DegenerateReceptionMassTransfer
public import PParabolic.Boundary.Reception.SingularReceptionContinuation
public import PParabolic.Capacity.Evolution.Penalty.ContinuationPenalizationLimit
public import PParabolic.Capacity.Infrastructure.Necessity.OuterObstacleLimitParent
public import PParabolic.Capacity.CompactCapacityHeightConsistency
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
public import PParabolic.Capacity.IntrinsicScaling
public import PParabolic.Regularity.Singular.Lower.RawOrder
import PParabolic.Capacity.Infrastructure.Necessity.BoxContact
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
import PParabolic.Supersolutions.Majorants
import PParabolic.Analysis.TestFunctions.SourceContracts
import PParabolic.Boundary.Reception.CapacitaryReceptionCompactApproxUse
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Scaling
open scoped Topology ContDiff ENNReal CompactlySupported BoundedContinuousFunction
namespace Wiener.PotentialTheory
private theorem smooth_test_convergence_to_continuous_test_capacitary_reception_complete {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (μi : ℕ → Measure U) (μ : Measure U)
    [∀ i, IsLocallyFiniteMeasure (μi i)] [IsLocallyFiniteMeasure μ]
    (hbound : ∀ K : Set U, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (μi i).real K ≤ C)
    (hlim : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Tendsto (fun i => ∫ z : U, φ.val z.val ∂μi i) atTop
        (𝓝 (∫ z : U, φ.val z.val ∂μ))) :
    ∀ f : C_c(U, ℝ), Tendsto (fun i => ∫ z : U, f z ∂μi i) atTop
      (𝓝 (∫ z : U, f z ∂μ)) := by
  intro f
  let e := PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTestLinear hU f
  obtain ⟨K, hK, heK, hKU⟩ := exists_compact_between e.property.1 hU e.property.2
  obtain ⟨φ, hφK, hφ⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_sequence_in_compact e hK hKU heK
  let L : Set U := Subtype.val ⁻¹' K
  have hL : IsCompact L :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hKU)
  have hfL : tsupport f ⊆ L := by
    rw [← PParabolic.Analysis.Internal.PotentialTheory.restrict_extendContinuousTest hU f]
    exact (tsupport_comp_subset_preimage e.val continuous_subtype_val).trans
      (preimage_mono (heK.trans interior_subset))
  have hφL (j : ℕ) : tsupport (PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest (φ j)) ⊆ L :=
    (tsupport_comp_subset_preimage (φ j).val continuous_subtype_val).trans
      (preimage_mono (hφK j))
  have hnorm : Tendsto (fun j ↦ ‖(PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest (φ j) - f).toBoundedContinuousFunction‖)
      atTop (𝓝 0) := by
    have hdiff (j : ℕ) : PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest (φ j) - f =
        PParabolic.Analysis.Internal.PotentialTheory.restrictContinuousTest (PParabolic.Analysis.Internal.PotentialTheory.smoothToContinuousTest (φ j) - e) := by
      ext z
      change (φ j).val z.val - f z = (φ j).val z.val - PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest hU f z.val
      rw [PParabolic.Analysis.Internal.PotentialTheory.extendContinuousTest_apply hU f z]
    simp only [hdiff, PParabolic.Analysis.Internal.PotentialTheory.norm_restrictContinuousTest_eq hU]
    change Tendsto (fun j ↦ ‖PParabolic.Analysis.Internal.PotentialTheory.smoothTestToBCF (φ j) - e.val‖) atTop (𝓝 0)
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hφ
  obtain ⟨C,hC,hCbound⟩ := hbound L hL
  have hμC : 0 ≤ μ.real L := measureReal_nonneg
  let A : ℝ := C + μ.real L + 1
  have hA : 0 < A := by dsimp [A]; linarith
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hδ : 0 < ε / (3*A) := by positivity
  obtain ⟨j,hj⟩ := Filter.eventually_atTop.mp (hnorm (Iio_mem_nhds hδ))
  let g := PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest (φ j)
  have hnormj : ‖(g - f).toBoundedContinuousFunction‖ < ε / (3*A) := hj j le_rfl
  have hsmall : A * ‖(g-f).toBoundedContinuousFunction‖ < ε/3 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 3*A)).mp hnormj
    nlinarith
  have hleft (i : ℕ) : |(∫ z : U, f z ∂μi i) - ∫ z : U, g z ∂μi i| < ε/3 := by
    have hb := PParabolic.Analysis.Internal.PotentialTheory.abs_integral_le_compact_mass (μi i) hL (g-f)
      ((tsupport_sub _ _).trans (union_subset (hφL j) hfL))
    simp only [CompactlySupportedContinuousMap.sub_apply] at hb
    rw [integral_sub g.integrable f.integrable, abs_sub_comm] at hb
    have hh : (μi i).real L * ‖(g-f).toBoundedContinuousFunction‖ ≤
        A * ‖(g-f).toBoundedContinuousFunction‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp [A]; linarith [hCbound i]
    exact lt_of_le_of_lt (hb.trans hh) hsmall
  have hright : |(∫ z : U, g z ∂μ) - ∫ z : U, f z ∂μ| < ε/3 := by
    have hb := PParabolic.Analysis.Internal.PotentialTheory.abs_integral_le_compact_mass μ hL (g-f)
      ((tsupport_sub _ _).trans (union_subset (hφL j) hfL))
    simp only [CompactlySupportedContinuousMap.sub_apply] at hb
    rw [integral_sub g.integrable f.integrable] at hb
    have hh : μ.real L * ‖(g-f).toBoundedContinuousFunction‖ ≤
        A * ‖(g-f).toBoundedContinuousFunction‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp [A]; linarith
    exact lt_of_le_of_lt (hb.trans hh) hsmall
  have hg := hlim (φ j)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hg (Metric.ball_mem_nhds _ (by linarith : 0 < ε/3)))
  refine ⟨N, fun i hi => ?_⟩
  have hmid : |(∫ z : U, g z ∂μi i) - ∫ z : U, g z ∂μ| < ε/3 := by
    simpa only [g, Metric.mem_ball, Real.dist_eq, PParabolic.Analysis.Internal.PotentialTheory.restrictSmoothTest_apply] using hN i hi
  change dist (∫ z : U, f z ∂μi i) (∫ z : U, f z ∂μ) < ε
  rw [Real.dist_eq]
  have htri := abs_sub_le (∫ z : U, f z ∂μi i) (∫ z : U, g z ∂μi i) (∫ z : U, f z ∂μ)
  have htri' := abs_sub_le (∫ z : U, g z ∂μi i) (∫ z : U, g z ∂μ) (∫ z : U, f z ∂μ)
  linarith [hleft i]
/-- The compact-mass bound follows from finite total masses and their convergence. -/
private theorem smooth_test_convergence_of_total_mass_capacitary_reception_complete {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (μi : ℕ → Measure U) (μ : Measure U)
    [∀ i, IsLocallyFiniteMeasure (μi i)] [IsLocallyFiniteMeasure μ]
    (hfin : ∀ i, μi i univ < ⊤) (hμfin : μ univ < ⊤)
    (htotal : Tendsto (fun i => μi i univ) atTop (𝓝 (μ univ)))
    (hlim : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Tendsto (fun i => ∫ z : U, φ.val z.val ∂μi i) atTop
        (𝓝 (∫ z : U, φ.val z.val ∂μ))) :
    ∀ f : C_c(U, ℝ), Tendsto (fun i => ∫ z : U, f z ∂μi i) atTop
      (𝓝 (∫ z : U, f z ∂μ)) := by
  apply smooth_test_convergence_to_continuous_test_capacitary_reception_complete U hU μi μ
  · intro K _hK
    have hreal := (ENNReal.tendsto_toReal (ne_of_lt hμfin)).comp htotal
    obtain ⟨B,hB⟩ := hreal.bddAbove_range
    refine ⟨max 0 B, le_max_left _ _, ?_⟩
    intro i
    exact (measureReal_mono (subset_univ K) (ne_of_lt (hfin i))).trans
      ((hB ⟨i,rfl⟩).trans (le_max_right _ _))
  · exact hlim

end Wiener.PotentialTheory

namespace Wiener.Reception

private theorem smooth_compact_support_spatial_slices_lipschitz
    {n : ℕ} (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    ∃ Kψ : NNReal, ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)) := by
  let D : Set (PParabolic.Space n × ℝ) := tsupport ψ
  let g : PParabolic.Space n × ℝ → NNReal := fun z => ‖fderiv ℝ ψ z‖₊
  have hg : Continuous g := by
    exact (hψ.continuous_fderiv (by norm_num)).nnnorm
  have hbdd : BddAbove (g '' D) := by
    exact hcψ.bddAbove_image hg.continuousOn
  obtain ⟨Kψ, hKψ0, hKψbound⟩ := hbdd.exists_ge (0:NNReal)
  have hgrad (z : PParabolic.Space n × ℝ) : g z ≤ Kψ := by
    by_cases hz : z ∈ D
    · exact hKψbound (g z) ⟨z,hz,rfl⟩
    · have hnear : Dᶜ ∈ 𝓝 z :=
        (isClosed_tsupport ψ).isOpen_compl.mem_nhds (by simpa [D] using hz)
      have heq : ψ =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
        filter_upwards [hnear] with y hy
        exact image_eq_zero_of_notMem_tsupport (by simpa [D] using hy)
      have hconst : HasFDerivAt (fun _ : PParabolic.Space n × ℝ => (0:ℝ)) 0 z :=
        hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) z
      have hzero : HasFDerivAt ψ 0 z := hconst.congr_of_eventuallyEq heq
      change ‖fderiv ℝ ψ z‖₊ ≤ Kψ
      rw [hzero.fderiv]
      simp
  have hdiff : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hlipOn : LipschitzOnWith Kψ ψ Set.univ :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => hdiff z) (fun z _ => hgrad z) convex_univ
  have hlip : LipschitzWith Kψ ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact hlipOn.dist_le_mul x (Set.mem_univ x) y (Set.mem_univ y)
  refine ⟨Kψ, ?_⟩
  intro t
  have hmap : LipschitzWith 1 (fun x : PParabolic.Space n => (x,t)) :=
    by
      simpa only [id_eq, max_eq_left (show (0:NNReal) ≤ 1 by norm_num)] using
        LipschitzWith.prodMk LipschitzWith.id (LipschitzWith.const t)
  have hcomp := hlip.comp hmap
  simpa only [Function.comp_def, mul_one] using hcomp

private theorem reception_step5_parent_actual_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b c a : ℝ) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ f : PParabolic.Space n × ℝ → ℝ,
    ∃ U : PParabolic.Space n × ℝ → ℝ,
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ μ : Measure Q,
    ∃ ν : ℕ → Measure Q,
      (∀ k T (hT : b < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ψ) (paths k T hT)) ∧
      (∀ k T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0
          (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ψ) w → w = paths k T hT) ∧
      (∀ k, ContinuousOn (u k) Ω) ∧
      (∀ k T (hT : b < T),
        ContinuousOn (u k) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths k T hT) t : PParabolic.Space n → ℝ))) ∧
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
      (∀ z ∈ Ω,
        f z = U z ∧
        PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z =
          (U z : EReal)) ∧
      (∀ C : Set (PParabolic.Space n × ℝ), IsCompact C → C ⊆ Ω →
        TendstoUniformlyOn (fun k z => u k z) f atTop C) ∧
      (PParabolic.IsWeakSupersolution p Q f ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q f H ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ z) =
            ∫ z : Q, φ.val z.val ∂μ) ∧
      (∀ k, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (u k) (G k) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u k) (G k) φ z) =
            ∫ z : Q, φ.val z.val ∂(ν k)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z, ((k+1:ℕ):ℝ) * max (ψ z-u k z) 0 * φ.val z
            ∂volume.restrict Q) =
            ∫ z : Q, φ.val z.val ∂(ν k))) ∧
      (∀ k, (ν k).support ⊆ {z : Q | z.val ∈ tsupport ψ}) ∧
      μ.support ⊆ {z : Q | z.val ∈ tsupport ψ} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Tendsto (fun k => ∫ z : Q, φ.val z.val ∂(ν k)) atTop
          (𝓝 (∫ z : Q, φ.val z.val ∂μ))) ∧
      Tendsto (fun k => (ν k) Set.univ) atTop (𝓝 (μ Set.univ)) ∧
      (∀ k, ENNReal.ofReal (∫ z,
        ((k+1:ℕ):ℝ) * max (ψ z-u k z) 0 ∂volume.restrict Q) = (ν k) Set.univ) ∧
      Tendsto (fun k => ∫ z,
        ((k+1:ℕ):ℝ) * max (ψ z-u k z) 0 ∂volume.restrict Q) atTop
        (𝓝 ((μ {z : Q | z.val ∈ tsupport ψ}).toReal)) := by
  classical
  let hKψ : p.val < 2 → ∃ Kψ : NNReal,
      ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)) := by
    intro _
    exact smooth_compact_support_spatial_slices_lipschitz ψ hψ hcψ
  obtain ⟨hpE, paths, u, f, U, G, H, μ, ν, B, C, hdata⟩ :=
    PParabolic.Capacity.Internal.Sufficiency.Penalization.suff_penalization_parent_complete
      hn p hpRange R hR b c a hbc ha ψ hψ.continuous hcψ hsψ hψbounds hKψ
  rcases hdata with ⟨hsol,huniq,hucont,hushare,hubounds,hmono,hf,huniform,
    hUcont,hUident,hbal,hzero,hpenzero,hBnonneg,hBbound,hweakdata,
    hnuData,hnuSupport,hmuSupport,htestConvergence,htotalConvergence,
    hmassIdentity,hmassENN,hmassReal,hCnonneg,henergy,hGlobal,hOmega,hpathsB⟩
  refine ⟨hpE,paths,u,f,U,H,G,μ,ν,hsol,huniq,hucont,hushare,hUcont,?_,?_,
    hweakdata,hnuData,hnuSupport,hmuSupport,htestConvergence,htotalConvergence,
    hmassIdentity,hmassReal⟩
  · intro z hz
    exact ⟨(hUident z hz).1, (hUident z hz).2.2.2.2⟩
  · exact huniform

private theorem reception_step5_actual_representative_eq_parent
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R b : ℝ)
    (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (N : ℕ) (hN : 1 ≤ N) (ψ : PParabolic.Space n × ℝ → ℝ)
    (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (huniq : ∀ k T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ψ) w → w = paths k T hT)
    (hparentCont : ∀ k, ContinuousOn (u k) (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hparentShare : ∀ k T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths k T hT) t : PParabolic.Space n → ℝ))
    (P : (T : ℝ) → (hT : b < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hbranchSol : ∀ T (hT : b < T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hT 0 (fun x t v => (N:ℝ) * max (ψ (x,t.val)-v) 0) (P T hT))
    (hbranchCont : ∀ T (_hT : b < T),
      ContinuousOn U (PParabolic.euclideanBall R ×ˢ Icc b T))
    (hbranchShare : ∀ T (hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T),
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (P T hT t : PParabolic.Space n → ℝ)) :
    ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
      U z = u (N-1) z := by
  classical
  intro z hz
  rcases z with ⟨x,t⟩
  change x ∈ PParabolic.euclideanBall R ∧ b < t at hz
  let T := t+1
  have hT : b < T := by dsimp [T]; linarith
  have htT : t < T := by dsimp [T]; linarith
  have hk : (N-1)+1 = N := Nat.sub_add_cancel hN
  have hPclip : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (P T hT) :=
    (PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hpE b T hT N ψ (P T hT) (hbranchSol T hT)).2
  have hpath : P T hT = paths (N-1) T hT := by
    apply huniq (N-1) T hT (P T hT)
    simpa only [hk] using hPclip
  let tc : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨t, hz.2.le, htT.le⟩
  have hsection : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun y => u (N-1) (y,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun y => U (y,s.val)) := by
    filter_upwards [hparentShare (N-1) T hT] with s hs
    filter_upwards [hs, hbranchShare T hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed s)] with y hy hs'
    have hpathsEq :
        (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths (N-1) T hT) s : PParabolic.Space n → ℝ) =
          (P T hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) := by
      change (paths (N-1) T hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) = _
      exact congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T =>
        (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ)) (hpath.symm)
    exact hy.trans ((congrFun hpathsEq y).trans hs'.symm)
  have hparentOpen : ContinuousOn (u (N-1))
      (PParabolic.euclideanBall R ×ˢ Ioo b T) := by
    apply (hparentCont (N-1)).mono
    intro y hy
    have hyΩ : y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := by
      change y.1 ∈ PParabolic.euclideanBall R ∧ y.2 ∈ Ioo b T at hy
      change y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2
      exact ⟨hy.1,hy.2.1⟩
    exact hyΩ
  have hbranchOpen : ContinuousOn U (PParabolic.euclideanBall R ×ˢ Ioo b T) := by
    apply (hbranchCont T hT).mono
    intro y hy
    exact ⟨hy.1,hy.2.1.le,hy.2.2.le⟩
  have hspaceTime :
      u (N-1) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T] U := by
    let sec : ℝ → Prop := fun s =>
      (fun y => u (N-1) (y,s)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun y => U (y,s))
    have htime : ∀ᵐ s ∂volume.restrict (Ioo b T), sec s :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (P := sec)).mp hsection
    have huMeas : AEStronglyMeasurable (u (N-1))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      exact hparentOpen.aestronglyMeasurable
        ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo).measurableSet
    have hUMeas : AEStronglyMeasurable U
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T) := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      exact hbranchOpen.aestronglyMeasurable
        ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo).measurableSet
    have htimePoint : ∀ᵐ s ∂volume.restrict (Ioo b T),
        ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R),
          u (N-1) (y,s) = U (y,s) := by
      filter_upwards [htime] with s hs
      exact hs
    exact PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      (μ := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))
      (ν := volume.restrict (Ioo b T)) huMeas hUMeas
      htimePoint
  have hspaceTime' :
      u (N-1) =ᵐ[volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)] U := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict] at hspaceTime
    exact hspaceTime
  have hopen : IsOpen (PParabolic.euclideanBall R ×ˢ Ioo b T) :=
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hEqOn := Measure.eqOn_open_of_ae_eq hspaceTime' hopen hparentOpen hbranchOpen
  have hmem : (x,t) ∈ PParabolic.euclideanBall R ×ˢ Ioo b T :=
    ⟨hz.1, hz.2, htT⟩
  exact (hEqOn hmem).symm


/-- Assuming uniqueness of the penalty solutions (`huniq`), continuity of `u`
(`hparentCont`), and its almost-everywhere agreement with those solutions on
each time slice (`hparentShare`), the penalty reaction for `U` on the finite
source cylinder equals that for `u (N - 1)`. -/
private theorem reception_step5_actual_source_mass_matches_parent
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (L : ℝ)
    (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (N : ℕ) (hN : 1 ≤ N) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hsψ : tsupport ψ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
      y.2 ∈ Icc (-33/8:ℝ) (-15/8)})
    (paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n (8*L) (-5))
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (huniq : ∀ k T (hT : (-5:ℝ) < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L))
        hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ψ) w → w = paths k T hT)
    (hparentCont : ∀ k, ContinuousOn (u k) (PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)))
    (hparentShare : ∀ k T (hT : (-5:ℝ) < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5) T,
        (fun x => u k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths k T hT) t : PParabolic.Space n → ℝ))
    (P : (T : ℝ) → (hT : (-5:ℝ) < T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) T)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hbranchSol : ∀ T (hT : (-5:ℝ) < T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L))
        hpE hT 0 (fun x t v => (N:ℝ) * max (ψ (x,t.val)-v) 0) (P T hT))
    (hbranchCont : ∀ T (_hT : (-5:ℝ) < T),
      ContinuousOn U (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) T))
    (hbranchShare : ∀ T (hT : (-5:ℝ) < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P T hT t : PParabolic.Space n → ℝ)) :
    (∫ z, (N:ℝ) * max (ψ z-U z) 0
      ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ))) =
    (∫ z, (((N-1)+1:ℕ):ℝ) * max (ψ z-u (N-1) z) 0
      ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) 1)) := by
  have hUeq := reception_step5_actual_representative_eq_parent hn p (8*L) (-5)
    hpE N hN ψ paths u huniq hparentCont hparentShare P U hbranchSol hbranchCont hbranchShare
  have hhalf := PParabolic.Boundary.Internal.Reception.Degenerate.reception_degenerate_source_mass_halfline_eq
    hn p L hpE N ψ U hsψ P hbranchSol hbranchCont hbranchShare
  rw [hhalf, PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo).measurableSet]
    with z hz
  have heq := hUeq z ⟨hz.1,hz.2.1⟩
  rw [heq, Nat.sub_add_cancel hN]

/-- Fixed-obstacle penalization and source mass convergence for the actual
    smooth outer-obstacle family of the reception construction. -/
private theorem reception_outer_penalty_mass_convergence_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (L : ℝ) (hL : 4 < L)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKsource : K ⊆ closure (PParabolic.euclideanBall 1 ×ˢ Ioo (-4:ℝ) (-2)))
    (a : ℝ) (ha : 0 < a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)
    ∃ (F : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, IsCompact (F j) ∧
        F j ⊆ interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ Icc (-33/8:ℝ) (-15/8)) ∧
        K ⊆ interior (F j)) ∧
      Antitone F ∧ (⋂ j, F j) = K ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O → ∀ᶠ j in atTop, F j ⊆ O) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ F j ∧
        tsupport (ψ j) ⊆ {z : PParabolic.Space n × ℝ | PParabolic.spatialLength z.1 ≤ (9/8:ℝ) ∧
          z.2 ∈ Icc (-33/8:ℝ) (-15/8)} ∧
        (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧ ∀ z ∈ K, ψ j z = a) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      ∀ j, ∃ (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
        (P : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n (8*L) (-5))
        (u U : ℕ → PParabolic.Space n × ℝ → ℝ) (f V : PParabolic.Space n × ℝ → ℝ)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (μ : Measure Q) (ν : ℕ → Measure Q),
        (∀ k T (hT : (-5:ℝ) < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
          (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hpE hT 0
          (fun x t v => ((k+1:ℕ):ℝ) * max (ψ j (x,t.val)-v) 0) (P k T hT)) ∧
        (∀ k, ContinuousOn (U k) (closure (PParabolic.euclideanBall (8*L)) ×ˢ Ici (-5:ℝ))) ∧
        (∀ k T (hT : (-5:ℝ) < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
          (fun x => U k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
            (P k T hT t : PParabolic.Space n → ℝ)) ∧
        (∀ k x, x ∈ closure (PParabolic.euclideanBall (8*L)) → U k (x,-5)=0) ∧
        (∀ k z, z ∈ Ω → 0 ≤ U k z ∧ U k z ≤ a) ∧
        (∀ k z, z ∈ Ω → U k z = u k z) ∧
        ContinuousOn V (closure (PParabolic.euclideanBall (8*L)) ×ˢ Ici (-5:ℝ)) ∧
        (∀ z ∈ Ω, f z = V z ∧
          PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = (V z : EReal)) ∧
        (∀ C : Set (PParabolic.Space n × ℝ), IsCompact C → C ⊆ Ω →
          TendstoUniformlyOn (fun k z => U k z) V atTop C) ∧
        (PParabolic.IsWeakSupersolution p Q V ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q V H ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ) (volume.restrict Q) ∧
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ z) = ∫ z : Q, φ.val z.val ∂μ) ∧
        (∀ k, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (u k) (G k) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u k) (G k) φ z) = ∫ z : Q, φ.val z.val ∂(ν k)) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            (∫ z in Q, ((k+1:ℕ):ℝ) * max (ψ j z-U k z) 0 * φ.val z) =
              ∫ z : Q, φ.val z.val ∂(ν k))) ∧
        (∀ k, IsLocallyFiniteMeasure (ν k) ∧ Measure.Regular (ν k)) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ k, (ν k).support ⊆ {z : Q | z.val ∈ tsupport (ψ j)}) ∧
        μ.support ⊆ {z : Q | z.val ∈ tsupport (ψ j)} ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Tendsto (fun k => ∫ z : Q, φ.val z.val ∂(ν k)) atTop
            (𝓝 (∫ z : Q, φ.val z.val ∂μ))) ∧
        μ {z : Q | z.val ∈ tsupport (ψ j)} = μ Set.univ ∧
        μ Set.univ < ⊤ ∧
        Tendsto (fun k => (ν k) Set.univ) atTop (𝓝 (μ Set.univ)) ∧
        (∀ k, ENNReal.ofReal (∫ z, ((k+1:ℕ):ℝ) * max (ψ j z-U k z) 0
          ∂volume.restrict Ω) = (ν k) Set.univ) ∧
        Tendsto (fun k => ∫ z, ((k+1:ℕ):ℝ) * max (ψ j z-U k z) 0
          ∂volume.restrict Ω) atTop
          (𝓝 (μ Set.univ).toReal) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd1 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hd2 : (0:ℝ) < (n:ℝ)+2 := by positivity
  have hcrit : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) := by
    apply (div_lt_div_iff₀ hd2 hd1).2
    nlinarith
  have hpSmall : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    rcases hp with ⟨hpLow,_⟩ | hpHigh
    · exact hcrit.trans hpLow
    · have hc : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
        apply (div_lt_iff₀ hd1).2
        nlinarith
      exact hcrit.trans (hc.trans hpHigh)
  have hR : 0 < 8*L := by nlinarith [hL]
  obtain ⟨χ,F,ψ,hF,hFanti,hFinter,hFevent,hψ,hψanti,_hψlim,hpen⟩ :=
    PParabolic.Boundary.Internal.Reception.reception_outer_obstacles_and_penalties n hn p hpSmall L hL K hK hKsource a ha
  refine ⟨F,ψ,?_,hFanti,hFinter,hFevent,?_,hψanti,?_⟩
  · intro j
    exact ⟨(hF j).1,(hF j).2.1,(hF j).2.2.1⟩
  · intro j
    exact ⟨(hψ j).1,(hψ j).2.1,(hψ j).2.2.1,(hψ j).2.2.2.1,
      (hψ j).2.2.2.2.1,(hψ j).2.2.2.2.2.1⟩
  · intro j
    have hsψ : tsupport (ψ j) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) 0 := by
      intro z hz
      have hzB := (hψ j).2.2.2.1 hz
      change PParabolic.spatialLength z.1 < 8*L ∧ (-5:ℝ) < z.2 ∧ z.2 < 0
      exact ⟨lt_of_le_of_lt hzB.1 (by nlinarith [hL]), by linarith [hzB.2.1], by linarith [hzB.2.2]⟩
    have hparent := reception_step5_parent_actual_data hn p hp (8*L) hR (-5) 0 a (by norm_num) ha.le
      (ψ j) (hψ j).1 (hψ j).2.1 hsψ (hψ j).2.2.2.2.1
    obtain ⟨hpE,paths,u,f,V,H,G,μ,ν,hsol,huniq,hucont,hushare,hVcont,hident,hunif,
      hweak,hnu,hnuSupp,hmuSupp,hconv,htotal,hmassid,hmasslim⟩ := hparent
    have hpen' (k : ℕ) := hpen j (k+1) (by omega)
    choose P U src m hPsol hUcont hUshare hbottom _hboundary hbounds _hearly
      hsrc hm _hint _hsrcbounds using hpen'
    have hUEq (k : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : U k z = u k z := by
      have h := reception_step5_actual_representative_eq_parent hn p (8*L) (-5)
        hpE (k+1) (by omega) (ψ j) paths u huniq hucont
        (fun k T hT => (hushare k T hT).2) (P k) (U k)
        (hPsol k) (fun T hT => (hUcont k).mono (fun z hz => ⟨subset_closure hz.1,hz.2.1⟩))
        (hUshare k) z hz
      simpa using h
    have hMassEq (k : ℕ) :
        (∫ z, ((k+1:ℕ):ℝ) * max (ψ j z-U k z) 0 ∂volume.restrict Ω) =
        (∫ z, ((k+1:ℕ):ℝ) * max (ψ j z-u k z) 0 ∂volume.restrict Q) := by
      have h := reception_step5_actual_source_mass_matches_parent hn p L hpE (k+1) (by omega)
        (ψ j) (hψ j).2.2.2.1 paths u huniq hucont
        (fun k T hT => (hushare k T hT).2) (P k) (U k) (hPsol k)
        (fun T hT => (hUcont k).mono (fun z hz => ⟨subset_closure hz.1,hz.2.1⟩)) (hUshare k)
      simpa [Ω,Q,PParabolic.Analysis.Comparison.continuationCylinder] using h
    have hDini (C : Set (PParabolic.Space n × ℝ)) (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
        TendstoUniformlyOn (fun k z => U k z) V atTop C := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hunif C hC hCΩ)) ε hε] with k hk
      intro z hz
      simpa only [hUEq k z (hCΩ hz), (hident z (hCΩ hz)).1] using hk z hz
    have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo
    have hEqFV : f =ᵐ[volume.restrict Q] V := by
      filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
      exact (hident z ⟨hz.1,hz.2.1⟩).1
    have hVweak : PParabolic.IsWeakSupersolution p Q V :=
      PParabolic.IsWeakSupersolution.congr_ae_open p Q hQopen f V hweak.1 hEqFV
    have hVgrad : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q V H := by
      refine ⟨hweak.2.1.1, ?_⟩
      intro D hD b c hbc hcompact hsub
      apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hweak.2.1.2 D hD b c hbc hcompact hsub)) ?_ Filter.EventuallyEq.rfl)
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
      have hzQ := hsub (subset_closure hz)
      exact (hident z ⟨hzQ.1,hzQ.2.1⟩).1
    have hVrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ) (volume.restrict Q) ∧
        (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ z) = ∫ z : Q, φ.val z.val ∂μ := by
      intro φ
      have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f H φ =ᵐ[volume.restrict Q]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ := by
        filter_upwards [hEqFV] with z hz
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hz]
      exact ⟨((hweak.2.2 φ).1.congr heq), (integral_congr_ae heq).symm.trans (hweak.2.2 φ).2⟩
    have hmassOf : Tendsto (fun k => ENNReal.ofReal
        (∫ z, ((k+1:ℕ):ℝ) * max (ψ j z-u k z) 0 ∂volume.restrict Q)) atTop
        (𝓝 (μ Set.univ)) := by
      have heq : (fun k => ENNReal.ofReal
          (∫ z, ((k+1:ℕ):ℝ) * max (ψ j z-u k z) 0 ∂volume.restrict Q)) =
          (fun k => (ν k) Set.univ) := funext hmassid
      rw [heq]
      exact htotal
    have hμEq : μ Set.univ = ENNReal.ofReal ((μ {z : Q | z.val ∈ tsupport (ψ j)}).toReal) :=
      tendsto_nhds_unique hmassOf (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmasslim)
    have hμfin : μ Set.univ < ⊤ := by rw [hμEq]; exact ENNReal.ofReal_lt_top
    have hSfin : μ {z : Q | z.val ∈ tsupport (ψ j)} ≠ ⊤ :=
      ne_of_lt ((measure_mono (Set.subset_univ _)).trans_lt hμfin)
    have hμS : μ {z : Q | z.val ∈ tsupport (ψ j)} = μ Set.univ := by
      rw [hμEq, ENNReal.ofReal_toReal hSfin]
    have hμreg : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ := by
      let : LocallyCompactSpace Q := hQopen.locallyCompactSpace
      let : IsFiniteMeasure μ := ⟨hμfin⟩
      let : IsLocallyFiniteMeasure μ := inferInstance
      exact ⟨inferInstance, Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ⟩
    have hνreg (k : ℕ) : IsLocallyFiniteMeasure (ν k) ∧ Measure.Regular (ν k) := by
      have hfin : (ν k) Set.univ < ⊤ := by rw [← hmassid k]; exact ENNReal.ofReal_lt_top
      let : LocallyCompactSpace Q := hQopen.locallyCompactSpace
      let : IsFiniteMeasure (ν k) := ⟨hfin⟩
      let : IsLocallyFiniteMeasure (ν k) := inferInstance
      exact ⟨inferInstance, Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (ν k)⟩
    have hNu (k : ℕ) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (u k) (G k) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u k) (G k) φ z) = ∫ z : Q, φ.val z.val ∂(ν k)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z in Q, ((k+1:ℕ):ℝ) * max (ψ j z-U k z) 0 * φ.val z) = ∫ z : Q, φ.val z.val ∂(ν k)) := by
      refine ⟨(hnu k).1,(hnu k).2.1,?_⟩
      intro φ
      calc
        _ = ∫ z in Q, ((k+1:ℕ):ℝ) * max (ψ j z-u k z) 0 * φ.val z := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo).measurableSet] with z hz
          rw [hUEq k z ⟨hz.1,hz.2.1⟩]
        _ = _ := (hnu k).2.2 φ
    refine ⟨hpE,P,u,U,f,V,H,G,μ,ν,hPsol,hUcont,hUshare,hbottom,hbounds,hUEq,hVcont,hident,hDini,
      ⟨hVweak,hVgrad,hVrep⟩,hNu,hνreg,hμreg.1,hμreg.2,hnuSupp,hmuSupp,hconv,hμS,hμfin,htotal,?_,?_⟩
    · intro k
      rw [hMassEq k]
      exact hmassid k
    · have heq : (fun k => ∫ z, ((k+1:ℕ):ℝ) * max (ψ j z-U k z) 0 ∂volume.restrict Ω) =
          (fun k => ∫ z, ((k+1:ℕ):ℝ) * max (ψ j z-u k z) 0 ∂volume.restrict Q) := funext hMassEq
      rw [heq]
      rw [← hμS]
      exact hmasslim
end Wiener.Reception
namespace Wiener.Reception.Degenerate
open Wiener.LocalEnergy Wiener.LocalEnergy.Upper.Continuous.Degenerate
open Wiener.LocalEnergy.Degenerate.Reception Wiener.LocalEnergy.Singular.Lower Wiener.Reception.Singular

/-- The degenerate estimate for any continued source family
    satisfying the source support conditions. -/
private theorem reception_degenerate_step4_continued_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ κ L Cmass : ℝ, 0 < κ ∧ 4 < L ∧
      4 ≤ κ*(2:ℝ)^(2-p.val)*(4*L)^p.val ∧
      2 ≤ κ*(2*L)^p.val ∧ 0 < Cmass ∧
      ∀ (a : ℝ), 0 < a → ∀ (N : ℕ), 1 ≤ N →
      ∀ (F : Set (PParabolic.Space n × ℝ)), IsCompact F →
        F ⊆ interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ
          Icc (-33/8:ℝ) (-15/8)) →
      ∀ (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ F →
      tsupport ψ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
        y.2 ∈ Icc (-33/8:ℝ) (-15/8)} →
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
      ∀ (P : (T : ℝ) → (hT : (-5:ℝ)<T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L)) (-5) T)
        (U : PParabolic.Space n × ℝ → ℝ),
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
        (PParabolic.Analysis.isBounded_euclideanBall (8*L)) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) hT 0
        (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) (P T hT)) →
      ContinuousOn U (closure (PParabolic.euclideanBall (8*L)) ×ˢ Ici (-5:ℝ)) →
      (∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T), (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P T hT t : PParabolic.Space n → ℝ)) →
      (∀ x ∈ closure (PParabolic.euclideanBall (8*L)), U (x,-5)=0) →
      (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ), 0 ≤ U y ∧ U y ≤ a) →
      ∀ Cstar : ℝ, Cmass < Cstar →
      Cstar < (∫ y, (N:ℝ)*max (ψ y-U y) 0
        ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ))) →
        (¬ (sInf ((fun x : PParabolic.Space n => U (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1)) ∧
        (∀ x ∈ PParabolic.euclideanBall (2*L), 1 < U (x,-1)) ∧
        (∀ x ∈ PParabolic.euclideanBall (2*L), Tendsto (fun t : ℝ => U (x,t)) (𝓝[>] (-1:ℝ)) (𝓝 (U (x,-1)))) ∧
        (∀ x ∈ PParabolic.euclideanBall L, ∀ t ∈ Icc (-1:ℝ) (1/2), 1 ≤ U (x,t)) := by
  obtain ⟨κ,L,C1,C2,Astar,C,hκ,hprovider,hL,hclock1,hclock2,_hC1,_hC2,_hAstar1,_hAstar2,hC,hStep2⟩ :=
    PParabolic.Boundary.Internal.Reception.Degenerate.reception_step2_degenerate_neighborhood_source n hn p hp2
  obtain ⟨Cmass,hCmass,htransfer⟩ := PParabolic.Boundary.Internal.Reception.Degenerate.reception_degenerate_source_mass_transfer n hn p hp2 L C hL hC
  refine ⟨κ,L,Cmass,hκ,hL,hclock1,hclock2,hCmass,?_⟩
  intro a ha N hN F hFcompact hFsubset ψ hψsmooth hψF hψsupportInput hψbounds P U hsol hcont hshare hbottom hbounds Cstar hstar hmass
  let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  let ϕ := ψ
  have hψsupport : tsupport ϕ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
      y.2 ∈ Icc (-33/8:ℝ) (-15/8)} := hψsupportInput
  let P1 : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L)) (-5) 1 := P 1 (by norm_num)
  have hP1 : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
      (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp (by norm_num : (-5:ℝ)<1) 0
      (fun x t v => (N:ℝ)*max (ϕ (x,t.val)-v) 0) P1 := hsol 1 (by norm_num)
  have hcont1 : ContinuousOn U (PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1) := by
    apply hcont.mono
    intro y hy
    exact ⟨subset_closure hy.1,hy.2.1⟩
  have hshare1 : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) 1,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P1 t : PParabolic.Space n → ℝ) := hshare 1 (by norm_num)
  have hUbound : ∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Icc (-5:ℝ) 1,
      0 ≤ U y ∧ U y ≤ a := by
    intro y hy
    by_cases ht : y.2 = -5
    · have hz := hbottom y.1 (subset_closure hy.1)
      have heq : U y = 0 := by rcases y with ⟨x,t⟩; simp only at ht; subst t; exact hz
      rw [heq]
      exact ⟨le_rfl,ha.le⟩
    · have ht' : (-5:ℝ) < y.2 := lt_of_le_of_ne hy.2.1 (Ne.symm ht)
      exact hbounds y ⟨hy.1,ht'⟩
  obtain ⟨_V,_hVc,_hVs,_hEq,_hdisp,_hsteps,hsmallmass⟩ :=
    hStep2 a ha.le N hN ϕ hψsmooth F hFcompact hFsubset hψF hψbounds P1 hP1 U hcont1 hshare1
  have hreceiverSmallImpliesMass :
      sInf ((fun x : PParabolic.Space n => U (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1 →
      (∫ y, (N:ℝ)*max (ϕ y-U y) 0
        ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ))) ≤ Cmass := by
    intro hsmall
    apply htransfer a ha.le N hN ϕ U hψsmooth F hFcompact hFsubset hψF hψbounds P hsol
    · intro T hT
      exact hcont.mono (fun y hy => ⟨subset_closure hy.1,hy.2.1⟩)
    · exact hshare
    · exact hsmallmass hsmall
  have hnotSmall : ¬ (sInf ((fun x : PParabolic.Space n => U (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1) := by
    intro hsmall
    have hmassle := hreceiverSmallImpliesMass hsmall
    change Cstar < ∫ y, (N:ℝ)*max (ϕ y-U y) 0
      ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ)) at hmass
    linarith only [hstar,hmass,hmassle]
  have hrecv : ∀ x ∈ PParabolic.euclideanBall (n := n) (2*L), 1 < U (x,-1) := by
    intro x hx
    by_contra hnot
    have hxle : U (x,-1) ≤ 1 := le_of_not_gt hnot
    have hbd : BddBelow ((fun x : PParabolic.Space n => U (x,-1)) '' PParabolic.euclideanBall (2*L)) := by
      refine ⟨0,?_⟩
      rintro y ⟨z,hz,rfl⟩
      apply (hUbound (z,-1) ⟨?_,by norm_num⟩).1
      exact hz.trans (by linarith only [hL] : 2*L < 8*L)
    have hsmall : sInf ((fun x : PParabolic.Space n => U (x,-1)) '' PParabolic.euclideanBall (2*L)) ≤ 1 :=
      (csInf_le hbd ⟨x,hx,rfl⟩).trans hxle
    have hmassle := hreceiverSmallImpliesMass hsmall
    change Cstar < ∫ y, (N:ℝ)*max (ϕ y-U y) 0
      ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ)) at hmass
    linarith only [hstar,hmass,hmassle]
  have htrace : ∀ x ∈ PParabolic.euclideanBall (n := n) (2*L),
      Tendsto (fun t : ℝ => U (x,t)) (𝓝[>] (-1:ℝ)) (𝓝 (U (x,-1))) := by
    intro x hx
    have hxD : x ∈ PParabolic.euclideanBall (n := n) (8*L) :=
      hx.trans (by linarith only [hL] : 2*L < 8*L)
    have hopen : IsOpen (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-5:ℝ) 1) :=
      (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
    have hlocal : ContinuousOn U (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-5:ℝ) 1) :=
      hcont1.mono (fun y hy => ⟨hy.1,hy.2.1.le,hy.2.2.le⟩)
    have hc : ContinuousAt U (x,-1) :=
      (hlocal (x,-1) ⟨hxD,by norm_num⟩).continuousAt (hopen.mem_nhds ⟨hxD,by norm_num⟩)
    have ht : ContinuousAt (fun t : ℝ => U (x,t)) (-1) :=
      hc.comp (continuousAt_const.prodMk continuousAt_id)
    exact ht.tendsto.mono_left nhdsWithin_le_nhds
  have hclip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p (PParabolic.euclideanBall (8*L))
    (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp (-5) 1
    (by norm_num) N ϕ P1 hP1
  have hpen : PParabolic.Boundary.Internal.LocalEnergy.IsContinuousZeroDataPenalty hn p (PParabolic.euclideanBall (8*L))
      (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp (-5) 1
      (by norm_num) N ϕ U := ⟨hcont1,P1,hclip.2,hshare1⟩
  have hzero : ∀ x : PParabolic.Space n, ∀ t ∈ Ioo (-1:ℝ) 1, ϕ (x,t) = 0 := by
    intro x t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hh := (hψsupport hmem).2.2
    linarith only [ht.1,hh]
  obtain ⟨Pr,z,d,hw,hrestartShare⟩ := PParabolic.Boundary.Internal.LocalEnergy.continuous_penalty_homogeneous_after hn p
    (PParabolic.euclideanBall (8*L)) (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) hp
    (-5) 1 (by norm_num) (N:ℝ) ϕ U hpen (-1) (by norm_num) hzero
  have hC : ContinuousOn U (PParabolic.euclideanBall (n := n) (8*L) ×ˢ Ioo (-1:ℝ) 1) :=
    hcont1.mono (fun y hy => ⟨hy.1,by linarith only [hy.2.1],hy.2.2.le⟩)
  have hmeas : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall (n := n) (8*L)) (-1) 1) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hC.aestronglyMeasurable ((PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo).measurableSet
  obtain ⟨G,hraw,hpaths⟩ := PParabolic.Regularity.Internal.LocalEnergy.raw_data_of_shared_homogeneous_witness hn p
    (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _) hp (by norm_num)
    Pr z d hw U hmeas hrestartShare
  have hsmall : PParabolic.euclideanBall (n := n) (2*L) ⊆ PParabolic.euclideanBall (8*L) := by
    intro x hx
    exact hx.trans (by linarith only [hL] : 2*L < 8*L)
  have hraw' := PParabolic.IsWeakSupersolutionWith.restrict_open hraw
    (Set.prod_mono hsmall subset_rfl)
    ((PParabolic.Analysis.isOpen_euclideanBall (n := n) (2*L)).prod isOpen_Ioo)
  have hpaths' : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp
      (PParabolic.euclideanBall (n := n) (2*L)) (-1) 1 U G := by
    intro E hoE hbE hcE hE a c hsa hac hcS
    exact hpaths E hoE hbE hcE (hE.trans hsmall) a c hsa hac hcS
  have hL2 := PParabolic.Regularity.Internal.LocalEnergy.localL2Path_of_shared_hpath Pr U hsmall le_rfl le_rfl
    (fun t => (hrestartShare t).symm)
  have hbnd : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict
      (PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1), 0 ≤ U y ∧ U y ≤ M := by
    refine ⟨a,?_⟩
    filter_upwards [ae_restrict_mem
      ((PParabolic.Analysis.isOpen_euclideanBall (n := n) (2*L)).prod isOpen_Ioo).measurableSet] with y hy
    exact hUbound y ⟨hsmall hy.1,by linarith only [hy.2.1],hy.2.2.le⟩
  have hinit : ∀ r : ℝ, 0 < r → r < 2*L →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), 1 ≤ U (x,-1) := by
    intro r _hr hrL
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) r).measurableSet] with x hx
    exact (hrecv x (hx.trans hrL)).le
  obtain ⟨_hae,_hslices,hcanonical⟩ := hprovider (2*L) (-1) 1 1 (by linarith only [hL])
    (by norm_num) (by norm_num) U G hraw' hpaths' hL2 hbnd hinit
  have hstop : min (1:ℝ) (-1+κ*1^(2-p.val)*(2*L)^p.val) = 1 := by
    rw [Real.one_rpow,mul_one,min_eq_left]
    linarith only [hclock2]
  have hpoint : ∀ x ∈ PParabolic.euclideanBall (n := n) L, ∀ t ∈ Ioo (-1:ℝ) 1,
      1 ≤ U (x,t) := by
    intro x hx t ht
    have hx2 : x ∈ PParabolic.euclideanBall (n := n) (2*L) :=
      hx.trans (by linarith only [hL] : L < 2*L)
    let y : PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1 := ⟨(x,t),hx2,ht⟩
    have hrec : y.val ∈ PParabolic.euclideanBall ((2*L)/2) ×ˢ
        Ioo (-1:ℝ) (min 1 (-1+κ*1^(2-p.val)*(2*L)^p.val)) := by
      rw [hstop,show (2*L)/2=L by ring]
      exact ⟨hx,ht⟩
    have hh := hcanonical y hrec
    have hC' : ContinuousOn U (PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1) :=
      hC.mono (Set.prod_mono hsmall subset_rfl)
    have hOpen : IsOpen (PParabolic.euclideanBall (n := n) (2*L) ×ˢ Ioo (-1:ℝ) 1) :=
      (PParabolic.Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
    rw [PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt _ hOpen U y
      ((hC' y.val y.property).continuousAt (hOpen.mem_nhds y.property))] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have hclosed : ∀ x ∈ PParabolic.euclideanBall (n := n) L, ∀ t ∈ Icc (-1:ℝ) (1/2), 1 ≤ U (x,t) := by
    intro x hx t ht
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · subst t
      exact (hrecv x (hx.trans (by linarith only [hL] : L < 2*L))).le
    · exact hpoint x hx t ⟨hlt,lt_of_le_of_lt ht.2 (by norm_num)⟩
  exact ⟨hnotSmall,hrecv,htrace,hclosed⟩

end Wiener.Reception.Degenerate

namespace Wiener.Reception
open Wiener.LocalEnergy.Singular.Lower

private theorem reception_step4_common_receiver
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∃ L Cmass r t₀ t₁ d : ℝ,
      4 < L ∧ 0 < Cmass ∧ 0 < r ∧ r < 8*L ∧ (-5:ℝ) < t₀ ∧ t₀ ≤ t₁ ∧ 0 < d ∧
      (2 < p.val → r = L ∧ t₀ = -1 ∧ t₁ = 1/2 ∧ d = 1) ∧
      (p.val < 2 → L = 8 ∧ r = 1 ∧ ∃ η c₁ : ℝ, 0 < η ∧ η < 1/4 ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
        t₀ = -η ∧ t₁ = η ∧ d = c₁/2) ∧
      ∀ (a : ℝ), 0 < a → ∀ (N : ℕ), 1 ≤ N →
      ∀ (F : Set (PParabolic.Space n × ℝ)), IsCompact F →
        F ⊆ interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ
          Icc (-33/8:ℝ) (-15/8)) →
      ∀ (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ F →
      tsupport ψ ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
        y.2 ∈ Icc (-33/8:ℝ) (-15/8)} → (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
      ∀ (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
        (P : (T : ℝ) → (hT : (-5:ℝ)<T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L)) (-5) T)
        (U : PParabolic.Space n × ℝ → ℝ),
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
        (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hpE hT 0
        (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) (P T hT)) →
      ContinuousOn U (closure (PParabolic.euclideanBall (8*L)) ×ˢ Ici (-5:ℝ)) →
      (∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T), (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
        (P T hT t : PParabolic.Space n → ℝ)) →
      (∀ x ∈ closure (PParabolic.euclideanBall (8*L)), U (x,-5)=0) →
      (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ), 0 ≤ U y ∧ U y ≤ a) →
      ∀ Cstar : ℝ, Cmass < Cstar →
      Cstar < (∫ y, (N:ℝ)*max (ψ y-U y) 0
        ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ))) →
      ∀ x ∈ PParabolic.euclideanBall r, ∀ t ∈ Icc t₀ t₁, d ≤ U (x,t) := by
  rcases hp with ⟨hpLow,hpHigh⟩ | hp2
  · obtain ⟨_m0,c₁,Cmass,C,η,_hm0,hc₁,hc₁one,hCmass,_hC,hη,hη4,_hloss,_hprofile,hstep⟩ :=
      PParabolic.Boundary.Internal.Reception.Singular.reception_step4_singular_continued_source n hn p hpLow hpHigh
    refine ⟨8,Cmass,1,-η,η,c₁/2,by norm_num,hCmass,by norm_num,by norm_num,
      by linarith,by linarith,by linarith,?_,?_,?_⟩
    · intro hbad
      linarith
    · intro _
      exact ⟨rfl,rfl,η,c₁,hη,hη4,hc₁,hc₁one,rfl,rfl,rfl⟩
    · intro a ha N _hN F _hFcompact _hFsubset ψ hψsmooth _hψF hψsupport hψbounds
        hpE P U hsol hcont hshare _hbottom _hbounds Cstar hstar hmass
      have hR : (8:ℝ)*8=64 := by norm_num
      rw [← hR] at hstep
      have hcont' : ∀ T, (-5:ℝ)<T → ContinuousOn U (PParabolic.euclideanBall ((8:ℝ)*8) ×ˢ Icc (-5:ℝ) T) := by
        intro T hT
        exact hcont.mono (fun z hz => ⟨subset_closure hz.1,hz.2.1⟩)
      exact (hstep a ha N ψ U hψsmooth hψsupport hψbounds P hsol hcont' hshare Cstar hstar hmass).2.2

  · obtain ⟨κ,L,Cmass,_hκ,hL,_hclock1,_hclock2,hCmass,hstep⟩ :=
      Wiener.Reception.Degenerate.reception_degenerate_step4_continued_source n hn p hp2
    refine ⟨L,Cmass,L,-1,1/2,1,hL,hCmass,by linarith,by linarith,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
    · intro _
      exact ⟨rfl,rfl,rfl,rfl⟩
    · intro hbad
      linarith
    · intro a ha N hN F hFcompact hFsubset ψ hψsmooth hψF hψsupport hψbounds
        hpE P U hsol hcont hshare hbottom hbounds Cstar hstar hmass
      exact (hstep a ha N hN F hFcompact hFsubset ψ hψsmooth hψF hψsupport hψbounds
        P U hsol hcont hshare hbottom hbounds Cstar hstar hmass).2.2.2

/-- Removing the penalty on every actual reception outer obstacle, including
    weak source convergence, total mass convergence and the two receiver bounds. -/
private theorem reception_step5_penalty_removal_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∃ L Cmass Cstar r t₀ t₁ d : ℝ,
      4 < L ∧ 0 < Cmass ∧ Cmass < Cstar ∧ 0 < r ∧ r < 8*L ∧
      (-5:ℝ) < t₀ ∧ t₀ ≤ t₁ ∧ 0 < d ∧
      (2 < p.val → r = L ∧ t₀ = -1 ∧ t₁ = 1/2 ∧ d = 1) ∧
      (p.val < 2 → L = 8 ∧ r = 1 ∧ ∃ η c₁ : ℝ, 0 < η ∧ η < 1/4 ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
        t₀ = -η ∧ t₁ = η ∧ d = c₁/2) ∧
      ∀ (K : Set (PParabolic.Space n × ℝ)), IsCompact K →
        K ⊆ closure (PParabolic.euclideanBall 1 ×ˢ Ioo (-4:ℝ) (-2)) →
      ∀ (a : ℝ), 0 < a →
      let Ω := PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)
      ∃ (F : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ j, IsCompact (F j) ∧
          F j ⊆ interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ Icc (-33/8:ℝ) (-15/8)) ∧
          K ⊆ interior (F j)) ∧
        Antitone F ∧ (⋂ j, F j) = K ∧
        (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O → ∀ᶠ j in atTop, F j ⊆ O) ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
          tsupport (ψ j) ⊆ F j ∧
          tsupport (ψ j) ⊆ {z : PParabolic.Space n × ℝ | PParabolic.spatialLength z.1 ≤ (9/8:ℝ) ∧
            z.2 ∈ Icc (-33/8:ℝ) (-15/8)} ∧
          (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧ ∀ z ∈ K, ψ j z = a) ∧
        (∀ z, Antitone (fun j => ψ j z)) ∧
        ∀ j, ∃ (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
          (P : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n (8*L) (-5))
          (U : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ)
          (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Q) (ν : ℕ → Measure Q),
          (∀ k T (hT : (-5:ℝ) < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
            (PParabolic.Analysis.isOpen_euclideanBall (8*L)) (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hpE hT 0
            (fun x t v => ((k+1:ℕ):ℝ) * max (ψ j (x,t.val)-v) 0) (P k T hT)) ∧
          (∀ k, ContinuousOn (U k) (closure (PParabolic.euclideanBall (8*L)) ×ˢ Ici (-5:ℝ))) ∧
          (∀ k T (hT : (-5:ℝ) < T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
            (fun x => U k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
              (P k T hT t : PParabolic.Space n → ℝ)) ∧
          (∀ k z, z ∈ Ω → 0 ≤ U k z ∧ U k z ≤ a) ∧
          ContinuousOn V (closure (PParabolic.euclideanBall (8*L)) ×ˢ Ici (-5:ℝ)) ∧
          (∀ z ∈ Ω, PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = (V z : EReal)) ∧
          (∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψ j) z = (V z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψ j)) z = (V z : EReal)) ∧
          (∀ C : Set (PParabolic.Space n × ℝ), IsCompact C → C ⊆ Ω →
            TendstoUniformlyOn (fun k z => U k z) V atTop C) ∧
          PParabolic.IsWeakSupersolution p Q V ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q V H ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ) (volume.restrict Q) ∧
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ z) = ∫ z : Q, φ.val z.val ∂μ) ∧
          (∀ (k : ℕ) (φ : PParabolic.Analysis.smoothTestSubmodule Q),
            (∫ z in Q, ((k+1:ℕ):ℝ) * max (ψ j z-U k z) 0 * φ.val z) =
              ∫ z : Q, φ.val z.val ∂(ν k)) ∧
          (∀ k, IsLocallyFiniteMeasure (ν k) ∧ Measure.Regular (ν k)) ∧
          IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          (∀ k, (ν k).support ⊆ {z : Q | z.val ∈ F 0}) ∧
          (∀ k z, z ∈ Ω → z ∉ tsupport (ψ j) →
            ((k+1:ℕ):ℝ) * max (ψ j z-U k z) 0 = 0) ∧
          μ.support ⊆ {z : Q | z.val ∈ tsupport (ψ j)} ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Tendsto (fun k => ∫ z : Q, φ.val z.val ∂(ν k)) atTop
              (𝓝 (∫ z : Q, φ.val z.val ∂μ))) ∧
          (∀ f : C_c(Q, ℝ), (∀ k, Integrable f (ν k)) ∧ Integrable f μ ∧
            Tendsto (fun k => ∫ z : Q, f z ∂(ν k)) atTop (𝓝 (∫ z : Q, f z ∂μ))) ∧
          μ Set.univ < ⊤ ∧
          Tendsto (fun k => (ν k) Set.univ) atTop (𝓝 (μ Set.univ)) ∧
          (∀ k, ENNReal.ofReal (∫ z, ((k+1:ℕ):ℝ) * max (ψ j z-U k z) 0
            ∂volume.restrict Ω) = (ν k) Set.univ) ∧
          Tendsto (fun k => ∫ z, ((k+1:ℕ):ℝ) * max (ψ j z-U k z) 0
            ∂volume.restrict Ω) atTop (𝓝 (μ Set.univ).toReal) ∧
          (Cstar < (μ Set.univ).toReal →
            ∀ x ∈ PParabolic.euclideanBall r, ∀ t ∈ Icc t₀ t₁, d ≤ V (x,t)) ∧
          (∃ χ : PParabolic.Analysis.smoothTestSubmodule Q, (∀ z ∈ F 0, χ.val z = 1) ∧
            ∀ z, χ.val z ∈ Icc 0 1) := by
  classical
  obtain ⟨L,Cmass,r,t₀,t₁,d,hL,hCmass,hr,hrR,ht₀,ht₀₁,hd,hdeg,hsing,hstep⟩ :=
    reception_step4_common_receiver n hn p hp
  let Cstar := Cmass+1
  have hstar : Cmass < Cstar := by dsimp [Cstar]; linarith
  refine ⟨L,Cmass,Cstar,r,t₀,t₁,d,hL,hCmass,hstar,hr,hrR,ht₀,ht₀₁,hd,hdeg,hsing,?_⟩
  intro K hK hKsource a ha
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)
  obtain ⟨F,ψ,hF,hFanti,hFinter,hFnear,hψ,hψanti,hfamily⟩ :=
    reception_outer_penalty_mass_convergence_source hn p hp L hL K hK hKsource a ha
  refine ⟨F,ψ,hF,hFanti,hFinter,hFnear,hψ,hψanti,?_⟩
  intro j
  obtain ⟨hpE,P,u,U,f,V,H,G,μ,ν,hPsol,hUcont,hUshare,hbottom,hbounds,hUEq,hVcont,hident,hDini,
    hweak,hNu,hνreg,hμloc,hμreg,hνsupp,hμsupp,hconv,hμS,hμfin,htotal,hmassid,hmasslim⟩ := hfamily j
  have hsψ : tsupport (ψ j) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) 0 := by
    intro z hz
    have hzB := (hψ j).2.2.2.1 hz
    change PParabolic.spatialLength z.1 < 8*L ∧ (-5:ℝ) < z.2 ∧ z.2 < 0
    exact ⟨lt_of_le_of_lt hzB.1 (by nlinarith [hL]), by linarith [hzB.2.1], by linarith [hzB.2.2]⟩
  obtain ⟨_hpE,_paths,_hpaths,hE8⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.suff_penalization_continuation_e8_use_application hn p hp
      (8*L) (-5) 0 a (by nlinarith [hL]) (by norm_num) ha.le
      (ψ j) (hψ j).1.continuous (hψ j).2.1 hsψ (hψ j).2.2.2.2.1
  obtain ⟨Vfinite,_v,_G,_H,_ν,_μ,hredQ,hpin,_hrest⟩ := hE8 ((0:ℝ)+1) (by norm_num)
  have hfinitePotential (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψ j) z = (V z : EReal) ∧
      PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψ j)) z = (V z : EReal) := by
    have hΩz : z ∈ Ω := ⟨hz.1,hz.2.1⟩
    have hpin' : PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z =
        (Vfinite z : EReal) := by simpa [PParabolic.balayage, Ω] using hpin z hz
    have heq : (Vfinite z : EReal) = (V z : EReal) := hpin'.symm.trans (hident z hΩz).2
    exact ⟨(hredQ z hz).1.trans heq,(hredQ z hz).2.trans heq⟩
  have hνcommon (k : ℕ) : (ν k).support ⊆ {z : Q | z.val ∈ F 0} := by
    intro z hz
    exact hFanti (Nat.zero_le j) ((hψ j).2.2.1 (hνsupp k hz))
  have hsourcezero (k : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) (hzs : z ∉ tsupport (ψ j)) :
      ((k+1:ℕ):ℝ) * max (ψ j z-U k z) 0 = 0 := by
    have hψ0 := image_eq_zero_of_notMem_tsupport hzs
    rw [hψ0,zero_sub,max_eq_right (neg_nonpos.mpr (hbounds k z hz).1),mul_zero]
  have hreceiver (hM : Cstar < (μ Set.univ).toReal) :
      ∀ x ∈ PParabolic.euclideanBall r, ∀ t ∈ Icc t₀ t₁, d ≤ V (x,t) := by
    intro x hx t ht
    have hzΩ : (x,t) ∈ Ω := by
      change PParabolic.spatialLength x < 8*L ∧ (-5:ℝ) < t
      exact ⟨lt_trans hx hrR, lt_of_lt_of_le ht₀ ht.1⟩
    have hpoint : Tendsto (fun k => U k (x,t)) atTop (𝓝 (V (x,t))) :=
      (hDini {(x,t)} isCompact_singleton (singleton_subset_iff.mpr hzΩ)).tendsto_at (mem_singleton _)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hpoint
    filter_upwards [hmasslim (isOpen_Ioi.mem_nhds hM)] with k hk
    exact hstep a ha (k+1) (by omega) (F j) (hF j).1 (hF j).2.1 (ψ j)
      (hψ j).1 (hψ j).2.2.1 (hψ j).2.2.2.1 (hψ j).2.2.2.2.1
      hpE (P k) (U k) (hPsol k) (hUcont k) (hUshare k) (hbottom k) (hbounds k)
      Cstar hstar hk x hx t ht
  let : ∀ k, IsLocallyFiniteMeasure (ν k) := fun k => (hνreg k).1
  let : IsLocallyFiniteMeasure μ := hμloc
  have hνfin (k : ℕ) : (ν k) Set.univ < ⊤ := by
    rw [← hmassid k]
    exact ENNReal.ofReal_lt_top
  have hcc := Wiener.PotentialTheory.smooth_test_convergence_of_total_mass_capacitary_reception_complete Q
    ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo) ν μ hνfin hμfin htotal hconv
  have hcc' (f : C_c(Q, ℝ)) : (∀ k, Integrable f (ν k)) ∧ Integrable f μ ∧
      Tendsto (fun k => ∫ z : Q, f z ∂(ν k)) atTop (𝓝 (∫ z : Q, f z ∂μ)) :=
    ⟨fun _ => f.integrable, f.integrable, hcc f⟩
  have hF0Q : F 0 ⊆ Q := by
    intro z hz
    have hbox := interior_subset ((hF 0).2.1 hz)
    change PParabolic.spatialLength z.1 ≤ (9/8:ℝ) ∧ z.2 ∈ Icc (-33/8:ℝ) (-15/8) at hbox
    change PParabolic.spatialLength z.1 < 8*L ∧ (-5:ℝ) < z.2 ∧ z.2 < (0:ℝ)+1
    exact ⟨lt_of_le_of_lt hbox.1 (by nlinarith [hL]), by linarith [hbox.2.1], by linarith [hbox.2.2]⟩
  obtain ⟨χ,hχ01,hχone⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff
    ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo) (hF 0).1 hF0Q
  have hcut : ∃ χ : PParabolic.Analysis.smoothTestSubmodule Q, (∀ z ∈ F 0, χ.val z = 1) ∧
      ∀ z, χ.val z ∈ Icc 0 1 :=
    ⟨χ, fun z hz => (subset_of_mem_nhdsSet hχone) hz, hχ01⟩
  refine ⟨hpE,P,U,V,H,μ,ν,hPsol,hUcont,hUshare,hbounds,hVcont,?_,hfinitePotential,hDini,
    hweak.1,hweak.2.1,hweak.2.2,?_,hνreg,hμloc,hμreg,hνcommon,hsourcezero,hμsupp,hconv,hcc',hμfin,
    htotal,hmassid,hmasslim,hreceiver,hcut⟩
  · intro z hz
    exact (hident z hz).2
  · intro k φ
    exact (hNu k).2.2 φ
open Wiener.Comparison

private theorem reception_raw_energy_congr_ae {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v G)
    (hvu : v =ᵐ[volume.restrict U] u) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
  refine ⟨h.1.congr hvu, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  have hC : PParabolic.spaceTimeCylinder D a b ⊆ U := by
    intro z hz
    exact hDU ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  have hAE : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] u :=
    hvu.filter_mono (ae_mono hmeasure)
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (h.2.2 D hD hDc a b hab hDU)) hAE EventuallyEq.rfl)

/-- The mass estimate for the same outer potentials and their finite-cylinder Riesz measures. -/
private theorem reception_outer_same_family_e8_mass
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (L a : ℝ) (hL : 4 < L) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (F : ℕ → Set (PParabolic.Space n × ℝ)) (hFcompact : ∀ j, IsCompact (F j))
    (hFanti : Antitone F) (hFinter : ⋂ j, F j = K)
    (hFnear : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O → ∀ᶠ j in atTop, F j ⊆ O)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1))
    (hF0Q : F 0 ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1))
    (ψ V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψcont : ∀ j, Continuous (ψ j)) (hψcompact : ∀ j, HasCompactSupport (ψ j))
    (hψF : ∀ j, tsupport (ψ j) ⊆ F j)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψK : ∀ j z, z ∈ K → ψ j z = a)
    (hψanti : ∀ z, Antitone (fun j => ψ j z))
    (hVbounds : ∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5) → 0 ≤ V j z ∧ V j z ≤ a)
    (hVred : ∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5) →
      PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5))
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)) (ψ j)) z = (V j z : EReal))
    (H : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (μ : ℕ → Measure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)))
    (hVweak : ∀ j, PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)) (V j))
    (hVgrad : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)) (V j) (H j))
    (hμloc : ∀ j, IsLocallyFiniteMeasure (μ j)) (hμreg : ∀ j, Measure.Regular (μ j))
    (hμrep : ∀ j (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1))),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (V j) (H j) φ) (volume.restrict
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1))) ∧
      (∫ z in PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1),
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (V j) (H j) φ z) = ∫ z, φ.val z.val ∂(μ j))
    (hμsupp : ∀ j, (μ j).support ⊆ {z | z.val ∈ tsupport (ψ j)}) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)
    let d : PParabolic.CapacityDatum n :=
      { radius := 8*L, bottom := -5, top := ((0:ℝ)+1), height := a, compactSet := K,
        radius_pos := by nlinarith [hL], bottom_lt_top := by norm_num, height_pos := ha,
        isCompact := hK, subset := hKQ }
    (∀ z ∈ Ω, Antitone (fun j => V j z)) ∧
    (∀ z ∈ Ω, ((sInf (Set.range fun j => V j z) : ℝ) : EReal) =
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (K.indicator (fun _ => a)) z) ∧
    (fun z => ((sInf (Set.range fun j => V j z) : ℝ) : EReal)) =ᵐ[volume.restrict Ω]
      PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) ∧
    ∃ μK : Measure Q,
      IsLocallyFiniteMeasure μK ∧ Measure.Regular μK ∧
      μK.support ⊆ {z : Q | z.val ∈ K} ∧
      μK = PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Tendsto (fun j => ∫ z : Q, φ.val z.val ∂(μ j)) atTop
          (𝓝 (∫ z : Q, φ.val z.val ∂μK))) ∧
      (∀ j, (μ j) Set.univ < ⊤) ∧ μK Set.univ < ⊤ ∧
      Tendsto (fun j => (μ j) Set.univ) atTop (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d)) ∧
      Tendsto (fun j => ((μ j) Set.univ).toReal) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal) ∧
      (∀ Cstar : ℝ, Cstar < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal →
        ∀ᶠ j in atTop, Cstar < ((μ j) Set.univ).toReal) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioi
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hKΩ : K ⊆ Ω := hKQ.trans hQΩ
  have hψΩ (j : ℕ) : tsupport (ψ j) ⊆ Ω :=
    (hψF j).trans ((hFanti (Nat.zero_le j)).trans (hF0Q.trans hQΩ))
  have hnear : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O := by
    intro O hO hKO
    filter_upwards [hFnear O hO hKO] with j hj
    exact (hψF j).trans hj
  have hψsource (j : ℕ) : Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
      tsupport (ψ j) ⊆ Ω ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧
      ∀ z ∈ K, ψ j z = a := ⟨hψcont j,hψcompact j,hψΩ j,hψbounds j,hψK j⟩
  obtain ⟨hPanti,hPpoint,hPae,_U,_G,_HG,_ν,_μ,_hP,_hUraw,_hNuRep,_hNuSupp,
    _hSraw,_hSloc,_hSreg,_hSrep,_hSsupp,_hTop,_hMass⟩ :=
    PParabolic.Capacity.Internal.Necessity.outer_obstacle_limit_parent_source hn p hp (8*L) (-5) a
      (by nlinarith [hL]) ha K hK hKΩ ψ hψsource hψanti hnear
  have hPV (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.balayage p (8*L) (-5) (ψ j) z = (V j z : EReal) := by
    simpa [PParabolic.balayage,Ω] using hVred j z hz
  have hVanti (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => V j z) := by
    intro j k hjk
    apply EReal.coe_le_coe_iff.mp
    calc
      (V k z : EReal) = PParabolic.balayage p (8*L) (-5) (ψ k) z := (hPV k z hz).symm
      _ ≤ PParabolic.balayage p (8*L) (-5) (ψ j) z := hPanti z hz hjk
      _ = (V j z : EReal) := hPV j z hz
  let W : PParabolic.Space n × ℝ → ℝ := fun z => sInf (Set.range (fun j => V j z))
  have hVlimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => V j z) atTop (𝓝 (W z)) := by
    have hbelow : BddBelow (Set.range fun j => V j z) := by
      refine ⟨0,?_⟩
      rintro y ⟨j,rfl⟩
      exact (hVbounds j z hz).1
    change Tendsto (fun j => V j z) atTop (𝓝 (⨅ j, V j z))
    exact tendsto_atTop_ciInf (hVanti z hz) hbelow
  have hPTendsto (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => PParabolic.balayage p (8*L) (-5) (ψ j) z) atTop (𝓝 (W z : EReal)) := by
    have hh := EReal.tendsto_coe.mpr (hVlimit z hz)
    have heq : (fun j => PParabolic.balayage p (8*L) (-5) (ψ j) z) =
        (fun j => (V j z : EReal)) := funext (fun j => hPV j z hz)
    rw [heq]
    exact hh
  have hRaw (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (W z : EReal) = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (K.indicator (fun _ => a)) z :=
    tendsto_nhds_unique (hPTendsto z hz) (hPpoint z hz)
  have hWae : (fun z => (W z : EReal)) =ᵐ[volume.restrict Ω]
      PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) := by
    filter_upwards [ae_restrict_mem hΩopen.measurableSet,hPae] with z hz hlim
    exact tendsto_nhds_unique (hPTendsto z hz) hlim
  have hWreal : W =ᵐ[volume.restrict Q]
      (fun z => (PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) z).toReal) := by
    filter_upwards [ae_mono (Measure.restrict_mono hQΩ le_rfl) hWae] with z hz
    exact by simpa using congrArg EReal.toReal hz
  have hVraw (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Q (V j) (H j) := by
    refine ⟨⟨(hVweak j).1.1,(hVgrad j).1,?_⟩,?_⟩
    · intro D hD hDc b c hbc hbox
      have heq : closure (PParabolic.spaceTimeCylinder D b c) = closure D ×ˢ Icc b c := by
        rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hbc.ne]
      apply (hVgrad j).2 D hD b c hbc
      · rw [heq]
        exact hDc.prod isCompact_Icc
      · rw [heq]
        exact hbox
    · intro φ hφ
      rw [(hμrep j φ).2]
      exact integral_nonneg (fun z => hφ z.val)
  have hVboundAE (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, 0 ≤ V j z ∧ V j z ≤ a := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    exact hVbounds j z (hQΩ hz)
  have hVlimAE : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => V j z) atTop (𝓝 (W z)) := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    exact hVlimit z (hQΩ hz)
  obtain ⟨G,hWraw,_hlocal,μK,ρ,hμKloc,hμKreg,hρreg,hμKrep,hρrep,hρlim,_hmass⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Q hQopen a V H W hVraw hVboundAE hVlimAE
  have hμeq (j : ℕ) : μ j = ρ j := by
    exact (PParabolic.IsWeakSupersolutionWith.Internal.original_measure_eq (hu := (hVraw j)) hQopen (μ j) (ρ j) (hμloc j) (hμreg j)
      (hρreg j).1 (hρreg j).2 (fun φ => (hμrep j φ).2) (fun φ => (hρrep j φ).2.2))
  have hweak (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      Tendsto (fun j => ∫ z : Q, φ.val z.val ∂(μ j)) atTop (𝓝 (∫ z : Q, φ.val z.val ∂μK)) := by
    simpa only [hμeq] using hρlim φ
  have hFQ (j : ℕ) : F j ⊆ Q := (hFanti (Nat.zero_le j)).trans hF0Q
  have hScompact (j : ℕ) : IsCompact ({z : Q | z.val ∈ F j} : Set Q) := by
    let e : F j → Q := fun z => ⟨z.val,hFQ j z.property⟩
    have he : Continuous e := continuous_subtype_val.subtype_mk _
    let : CompactSpace (F j) := isCompact_iff_compactSpace.mp (hFcompact j)
    have him : e '' univ = {z : Q | z.val ∈ F j} := by
      ext z
      constructor
      · rintro ⟨y,_,rfl⟩; exact y.property
      · intro hz; exact ⟨⟨z.val,hz⟩,mem_univ _,Subtype.ext rfl⟩
    rw [← him]
    exact isCompact_univ.image he
  let : IsLocallyFiniteMeasure μK := hμKloc
  let : Measure.Regular μK := hμKreg
  let : ∀ j, IsLocallyFiniteMeasure (μ j) := hμloc
  let : ∀ j, Measure.Regular (μ j) := hμreg
  have hcommon (j : ℕ) : (μ j).support ⊆ {z : Q | z.val ∈ F 0} := by
    intro z hz
    exact hFanti (Nat.zero_le j) (hψF j (hμsupp j hz))
  obtain ⟨_hsupp0,_hzero0,hμfin,hμKfin,hMass,_cut⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit Q hQopen μ μK
      {z : Q | z.val ∈ F 0} (hScompact 0) hcommon hweak
  have hμKsupp (z : Q) (hz : z ∈ μK.support) : z.val ∈ K := by
    have hzAll : ∀ m, z.val ∈ F m := by
      intro m
      let μshift : ℕ → Measure Q := fun j => μ (j+m)
      let : ∀ j, IsLocallyFiniteMeasure (μshift j) := fun j => hμloc (j+m)
      let : ∀ j, Measure.Regular (μshift j) := fun j => hμreg (j+m)
      have hshiftSupp : ∀ j, (μshift j).support ⊆ {z : Q | z.val ∈ F m} := by
        intro j y hy
        exact hFanti (by omega : m ≤ j+m) (hψF (j+m) (hμsupp (j+m) hy))
      have hshiftLim (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
          Tendsto (fun j => ∫ y : Q, φ.val y.val ∂(μshift j)) atTop
            (𝓝 (∫ y : Q, φ.val y.val ∂μK)) :=
        (hweak φ).comp (tendsto_add_atTop_nat m)
      have hh := PParabolic.Analysis.Internal.PotentialTheory.common_compact_support_mass_limit Q hQopen μshift μK
        {z : Q | z.val ∈ F m} (hScompact m) hshiftSupp hshiftLim
      exact hh.1 hz
    rw [← hFinter]
    exact mem_iInter.mpr hzAll
  let d : PParabolic.CapacityDatum n :=
    { radius := 8*L, bottom := -5, top := ((0:ℝ)+1), height := a, compactSet := K,
      radius_pos := by nlinarith [hL], bottom_lt_top := by norm_num, height_pos := ha,
      isCompact := hK, subset := hKQ }
  let potential : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) z).toReal
  have hpotgrad : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q potential G :=
    (reception_raw_energy_congr_ae hWraw.1 hWreal).coherent
  have hpotrep (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ) (volume.restrict Q) ∧
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ z) = ∫ z : Q, φ.val z.val ∂μK := by
    have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W G φ =ᵐ[volume.restrict Q]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p potential G φ := by
      filter_upwards [hWreal] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hz,potential]
    exact ⟨(hμKrep φ).1.congr heq,(integral_congr_ae heq).symm.trans (hμKrep φ).2.2⟩
  obtain ⟨_hSource,_hSourceUnique,_hCylinder,_hMap,_hFinite,_hMassK,hUniq⟩ :=
    PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d
  have hμcanonical : μK = PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d := by
    apply hUniq μK
    exact ⟨hμKloc,hμKreg,G,hpotgrad,hpotrep⟩
  have hμuniv : μK Set.univ = μK (Subtype.val ⁻¹' K) := by
    apply measure_congr
    filter_upwards [μK.support_mem_ae_of_regular] with z hz
    exact propext (iff_of_true (mem_univ z) (hμKsupp z hz))
  have hCap : μK Set.univ = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d := by
    rw [hμuniv,hμcanonical]
    rfl
  have hMassCap : Tendsto (fun j => (μ j) Set.univ) atTop
      (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d)) := by
    rw [← hCap]
    exact hMass
  obtain ⟨_ν,_loc,_reg,_rep,_sup,_mem,_ub,_sSup,_eq,_id,_real,_meas,_supcap,_realsup,
    _realsup2,hCapFin,_of⟩ := PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p hp d
  have hReal : Tendsto (fun j => ((μ j) Set.univ).toReal) atTop
      (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal) :=
    (ENNReal.tendsto_toReal hCapFin.ne).comp hMassCap
  refine ⟨hVanti,hRaw,hWae,μK,hμKloc,hμKreg,hμKsupp,hμcanonical,hweak,hμfin,hμKfin,hMassCap,hReal,?_⟩
  intro Cstar hstar
  exact hReal (isOpen_Ioi.mem_nhds hstar)

private theorem reception_superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) :
    PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, he hz ▸ hfinite⟩
  · intro a b s t hab hst hbox h hc hp hb z hz
    rw [← he (hbox (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hbox h hc hp ?_ z hz
    intro y hy
    rw [he (hbox (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hb y hy


private theorem reception_off_support_compactness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Ω F₀ : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (hF₀ : IsCompact F₀)
    (ψ V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ j, tsupport (ψ j) ⊆ F₀)
    (hsource : ∀ j, ∃ v : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSolution p (Ω \ tsupport (ψ j)) v ∧ EqOn v (V j) Ω)
    (hVcont : ∀ j, ContinuousOn (V j) Ω)
    (a : ℝ) (ha : 0 ≤ a)
    (hVbounds : ∀ j z, z ∈ Ω → 0 ≤ V j z ∧ V j z ≤ a) :
    (∀ j, PParabolic.IsWeakSolution p (Ω \ F₀) (V j)) ∧
    ∃ (f : PParabolic.Space n × ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousOn f (Ω \ F₀) ∧
      ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ Ω \ F₀ →
        TendstoUniformlyOn (fun j => V (φ j)) f atTop E := by
  classical
  let O := Ω \ F₀
  have hO : IsOpen O := hΩ.sdiff hF₀.isClosed
  have hweak (j : ℕ) : PParabolic.IsWeakSolution p O (V j) := by
    obtain ⟨v,hv,heq⟩ := hsource j
    have ht := PParabolic.IsWeakSolution.congr_on (hΩ.sdiff (isClosed_tsupport (ψ j)))
      v (V j) hv (fun z hz => heq hz.1)
    have hsub : O ⊆ Ω \ tsupport (ψ j) := by
      intro z hz
      exact ⟨hz.1,fun hs => hz.2 (hψ j hs)⟩
    exact PParabolic.IsWeakSolution.restrict_open hsub (V j) ht
  have hcap : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ O →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ∀ᵐ z ∂volume.restrict E, |V j z| ≤ M := by
    intro E hE hEO
    refine ⟨a,ha,?_⟩
    intro j
    filter_upwards [ae_restrict_mem hE.measurableSet] with z hz
    have hb := hVbounds j z (hEO hz).1
    rw [abs_le]
    exact ⟨(neg_nonpos.mpr ha).trans hb.1,hb.2⟩
  obtain ⟨v,f,φ,hv,hφ,hf,hu⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity
      hn p hp).2.2.1 O hO V hweak hcap
  have heq (j : ℕ) : EqOn (v j) (V j) O :=
    Measure.eqOn_open_of_ae_eq (hv j).1 hO (hv j).2.1 ((hVcont j).mono (fun _ hz => hz.1))
  refine ⟨hweak,f,φ,hφ,hf.1,?_⟩
  intro E hE hEO
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hnear := (Metric.tendstoUniformlyOn_iff.mp (hu E hE hEO)) ε hε
  filter_upwards [hnear] with j hj
  intro z hz
  simpa only [heq (φ j) (hEO hz)] using hj z hz

private theorem reception_tendstoUniformlyOn_compactPotential {n : ℕ}
    (Ω O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (V : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hf : ContinuousOn f O)
    (hsub : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ O →
      TendstoUniformlyOn (fun j => V (φ j)) f atTop E)
    (hVcont : ∀ j, ContinuousOn (V j) Ω)
    (hVanti : ∀ z ∈ Ω, Antitone (fun j => V j z))
    (hWtendsto : ∀ z ∈ Ω, Tendsto (fun j => V j z) atTop
      (𝓝 (sInf (Set.range fun j => V j z))))
    (P : PParabolic.Space n × ℝ → EReal)
    (hWae : (fun z => ((sInf (Set.range fun j => V j z) : ℝ) : EReal)) =ᵐ[volume.restrict Ω] P)
    (hPcast : ∀ z ∈ Ω, ((P z).toReal : EReal) = P z)
    (hPcont : ContinuousOn (fun z => (P z).toReal) O) :
    EqOn (fun z => sInf (Set.range fun j => V j z)) (fun z => (P z).toReal) O ∧
    ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ O →
      TendstoUniformlyOn V (fun z => (P z).toReal) atTop E := by
  classical
  let W : PParabolic.Space n × ℝ → ℝ := fun z => sInf (Set.range fun j => V j z)
  have hsubPoint (z : PParabolic.Space n × ℝ) (hz : z ∈ O) :
      Tendsto (fun j => V (φ j) z) atTop (𝓝 (f z)) := by
    rw [← tendstoUniformlyOn_singleton_iff_tendsto]
    exact hsub {z} isCompact_singleton (singleton_subset_iff.mpr hz)
  have hfW (z : PParabolic.Space n × ℝ) (hz : z ∈ O) : f z = W z := by
    apply tendsto_nhds_unique (hsubPoint z hz)
    exact (hWtendsto z (hOΩ hz)).comp hφ.tendsto_atTop
  have hWaeO : (fun z => ((W z : ℝ) : EReal)) =ᵐ[volume.restrict O] P :=
    ae_mono (Measure.restrict_mono hOΩ le_rfl) hWae
  have hfae : f =ᵐ[volume.restrict O] (fun z => (P z).toReal) := by
    filter_upwards [hWaeO, ae_restrict_mem hO.measurableSet] with z hzP hzO
    apply EReal.coe_injective
    calc
      (f z : EReal) = ((W z : ℝ) : EReal) := congrArg (fun x : ℝ => (x : EReal)) (hfW z hzO)
      _ = P z := hzP
      _ = ((P z).toReal : EReal) := (hPcast z (hOΩ hzO)).symm
  have hfP : EqOn f (fun z => (P z).toReal) O :=
    Measure.eqOn_open_of_ae_eq hfae hO hf hPcont
  have hWP : EqOn W (fun z => (P z).toReal) O := by
    intro z hz
    exact (hfW z hz).symm.trans (hfP (x := z) hz)
  refine ⟨?_, ?_⟩
  · intro z hz
    exact hWP (x := z) hz
  · intro E hE hEO
    exact Antitone.tendstoUniformlyOn_of_forall_tendsto hE
      (fun j => (hVcont j).mono (fun z hz => hOΩ (hEO hz)))
      (fun z hz => hVanti z (hOΩ (hEO hz)))
      (hPcont.mono hEO)
      (fun z hz => by
        have hpoint := hWtendsto z (hOΩ (hEO hz))
        change Tendsto (fun j => V j z) atTop (𝓝 (W z)) at hpoint
        rw [hWP (x := z) (hEO hz)] at hpoint
        exact hpoint)

/-- The outer-obstacle mass limit and receiver bound on the normalized source
    cylinder for the corresponding obstacles and Riesz measures. -/
private theorem reception_outer_limit_normalized_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∃ (L Cmass Cstar r t₀ t₁ d : ℝ) (hL : 4 < L),
      0 < Cmass ∧ Cmass < Cstar ∧ 0 < r ∧ r < 8*L ∧
      (-5:ℝ) < t₀ ∧ t₀ ≤ t₁ ∧ 0 < d ∧
      (2 < p.val → r = L ∧ t₀ = -1 ∧ t₁ = 1/2 ∧ d = 1) ∧
      (p.val < 2 → L = 8 ∧ r = 1 ∧ ∃ η c₁ : ℝ, 0 < η ∧ η < 1/4 ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
        t₀ = -η ∧ t₁ = η ∧ d = c₁/2) ∧
      ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
        K ⊆ closure (PParabolic.euclideanBall 1 ×ˢ Ioo (-4:ℝ) (-2)) →
      ∀ (a : ℝ) (ha : 0 < a),
      let Ω := PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)
      ∃ hKQ : K ⊆ Q,
      let cd : PParabolic.CapacityDatum n :=
        { radius := 8*L, bottom := -5, top := ((0:ℝ)+1), height := a, compactSet := K,
          radius_pos := by nlinarith [hL], bottom_lt_top := by norm_num, height_pos := ha,
          isCompact := hK, subset := hKQ }
      ∃ (F : ℕ → Set (PParabolic.Space n × ℝ)) (ψ V : ℕ → PParabolic.Space n × ℝ → ℝ)
        (H : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : ℕ → Measure Q) (μK : Measure Q),
        (∀ j, IsCompact (F j) ∧
          F j ⊆ interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ Icc (-33/8:ℝ) (-15/8)) ∧
          K ⊆ interior (F j)) ∧
        Antitone F ∧ (⋂ j, F j) = K ∧
        (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O → ∀ᶠ j in atTop, F j ⊆ O) ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
          tsupport (ψ j) ⊆ F j ∧
          (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧ ∀ z ∈ K, ψ j z = a) ∧
        (∀ z, Antitone (fun j => ψ j z)) ∧
        (∀ j, ContinuousOn (V j) (closure (PParabolic.euclideanBall (8*L)) ×ˢ Ici (-5:ℝ))) ∧
        (∀ j z, z ∈ Ω → 0 ≤ V j z ∧ ψ j z ≤ V j z) ∧
        (∀ j z, z ∈ Ω → 0 ≤ V j z ∧ V j z ≤ a) ∧
        (∀ j, PParabolic.IsWeakSupersolution p Q (V j)) ∧
        (∀ z ∈ Ω, 0 ≤ sInf (Set.range fun j => V j z) ∧
          sInf (Set.range fun j => V j z) ≤ a) ∧
        (∀ z ∈ Ω, Tendsto (fun j => V j z) atTop (𝓝 (sInf (Set.range fun j => V j z)))) ∧
        (∀ j, PParabolic.IsSuperparabolic p Ω (fun z => (V j z : EReal))) ∧
        (∀ j, ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j), ∀ z ∈ Ω, (V j z : EReal) ≤ v z) ∧
        (∀ j z, z ∈ Ω → PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = (V j z : EReal)) ∧
        (∀ j z, z ∈ Q → PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψ j) z = (V j z : EReal) ∧
          PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψ j)) z = (V j z : EReal)) ∧
        (∀ j, IsLocallyFiniteMeasure (μ j) ∧ Measure.Regular (μ j)) ∧
        (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (V j) (H j) ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (V j) (H j) φ) (volume.restrict Q) ∧
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (V j) (H j) φ z) = ∫ z : Q, φ.val z.val ∂(μ j)) ∧
        (∀ j, (μ j).support ⊆ {z : Q | z.val ∈ tsupport (ψ j)}) ∧
        (∀ z ∈ Ω, Antitone (fun j => V j z)) ∧
        (∀ z ∈ Ω, ((sInf (Set.range fun j => V j z) : ℝ) : EReal) =
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (K.indicator (fun _ => a)) z) ∧
        (fun z => ((sInf (Set.range fun j => V j z) : ℝ) : EReal)) =ᵐ[volume.restrict Ω]
          PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) ∧
        IsLocallyFiniteMeasure μK ∧ Measure.Regular μK ∧
        μK.support ⊆ {z : Q | z.val ∈ K} ∧
        μK = PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp cd ∧
        μK Set.univ = μK (Subtype.val ⁻¹' K) ∧
        μK (Subtype.val ⁻¹' K) = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q, Tendsto (fun j => ∫ z : Q, φ.val z.val ∂(μ j)) atTop
          (𝓝 (∫ z : Q, φ.val z.val ∂μK))) ∧
        (∀ f : C_c(Q, ℝ), (∀ j, Integrable f (μ j)) ∧ Integrable f μK ∧
          Tendsto (fun j => ∫ z : Q, f z ∂(μ j)) atTop (𝓝 (∫ z : Q, f z ∂μK))) ∧
        Tendsto (fun j => (μ j) Set.univ) atTop (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd)) ∧
        Tendsto (fun j => ((μ j) Set.univ).toReal) atTop
          (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal) ∧
        (∀ j, Cstar < ((μ j) Set.univ).toReal →
          ∀ x ∈ PParabolic.euclideanBall r, ∀ t ∈ Icc t₀ t₁, d ≤ V j (x,t)) ∧
        (Cstar < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
          (∀ᶠ j in atTop, Cstar < ((μ j) Set.univ).toReal) ∧
          (∀ᶠ j in atTop, ∀ x ∈ PParabolic.euclideanBall r, ∀ t ∈ Icc t₀ t₁, d ≤ V j (x,t)) ∧
          (∀ z ∈ PParabolic.euclideanBall (n := n) r ×ˢ Ioo t₀ t₁,
            d ≤ sInf (Set.range fun j => V j z)) ∧
          (∀ z ∈ PParabolic.euclideanBall (n := n) r ×ˢ Ioo t₀ t₁,
            (d : EReal) ≤ PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) z) ∧
          (∀ x ∈ PParabolic.euclideanBall r, ∀ t ∈ Icc t₀ t₁,
            d ≤ (PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) (x,t)).toReal)) ∧
        (∃ χ : PParabolic.Analysis.smoothTestSubmodule Q, (∀ z ∈ F 0, χ.val z = 1) ∧
          ∀ z, χ.val z ∈ Icc 0 1) ∧
        ContinuousOn (fun z => (PParabolic.balayage p (8*L) (-5)
          (K.indicator (fun _ => a)) z).toReal) (Ω \ K) := by
  classical
  obtain ⟨L,Cmass,Cstar,r,t₀,t₁,d,hL,hCmass,hstar,hr,hrR,ht₀,ht₀₁,hd,hdeg,hsing,hsource⟩ :=
    reception_step5_penalty_removal_source n hn p hp
  refine ⟨L,Cmass,Cstar,r,t₀,t₁,d,hL,hCmass,hstar,hr,hrR,ht₀,ht₀₁,hd,hdeg,hsing,?_⟩
  intro K hK hKsource a ha
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)
  obtain ⟨F,ψ,hF,hFanti,hFinter,hFnear,hψ,hψanti,hfamily⟩ := hsource K hK hKsource a ha
  have hF0Q : F 0 ⊆ Q := by
    intro z hz
    have hbox := interior_subset ((hF 0).2.1 hz)
    change PParabolic.spatialLength z.1 ≤ (9/8:ℝ) ∧ z.2 ∈ Icc (-33/8:ℝ) (-15/8) at hbox
    change PParabolic.spatialLength z.1 < 8*L ∧ (-5:ℝ) < z.2 ∧ z.2 < (0:ℝ)+1
    exact ⟨lt_of_le_of_lt hbox.1 (by nlinarith [hL]), by linarith [hbox.2.1], by linarith [hbox.2.2]⟩
  have hKQ : K ⊆ Q := fun z hz => hF0Q (interior_subset ((hF 0).2.2 hz))
  let cd : PParabolic.CapacityDatum n :=
    { radius := 8*L, bottom := -5, top := ((0:ℝ)+1), height := a, compactSet := K,
      radius_pos := by nlinarith [hL], bottom_lt_top := by norm_num, height_pos := ha,
      isCompact := hK, subset := hKQ }
  choose hpE P U V H μ ν hPsol hUcont hUshare hUbounds hVcont hΩred hQred hDini
    hVweak hVgrad hVrep hνrep hνreg hμloc hμreg hνsupp hsourcezero hμsupp hconv _hcc hμfin
    htotal hmassid hmasslim hreceiver _hcut using hfamily
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hψΩ (j : ℕ) : tsupport (ψ j) ⊆ Ω :=
    (hψ j).2.2.1.trans ((hFanti (Nat.zero_le j)).trans (hF0Q.trans hQΩ))
  have hVsource (j : ℕ) := PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp (8*L) (-5) a
    (by nlinarith [hL]) ha.le (ψ j) (hψ j).1.continuous (hψ j).2.1 (hψΩ j) (hψ j).2.2.2.2.1
  let O : Set (PParabolic.Space n × ℝ) := Ω \ F 0
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioi
  have hweakSource (j : ℕ) : ∃ v : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSolution p (Ω \ tsupport (ψ j)) v ∧ EqOn v (V j) Ω := by
    obtain ⟨v,_hc,_hw,hvr,_hb,_hl,_ht,_hcontact,hoff,_hvsuper,_hvmin,hvred,_hi,_hbound⟩ := hVsource j
    have heq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : v z = V j z := by
      apply EReal.coe_injective
      exact ((hvred z hz).2).symm.trans (hΩred j z hz)
    exact ⟨v,hoff,fun z hz => heq z hz⟩
  have hVprops (j : ℕ) :
      (∀ z, z ∈ Ω → 0 ≤ V j z ∧ ψ j z ≤ V j z) ∧
      PParabolic.IsSuperparabolic p Ω (fun z => (V j z : EReal)) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j), ∀ z ∈ Ω, (V j z : EReal) ≤ v z) := by
    obtain ⟨v,_hc,_hw,hvr,_hb,_hl,_ht,_hcontact,hoff,hvsuper,hvmin,hvred,_hi,_hbound⟩ := hVsource j
    have heq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : v z = V j z := by
      apply EReal.coe_injective
      exact ((hvred z hz).2).symm.trans (hΩred j z hz)
    refine ⟨?_,?_,?_⟩
    · intro z hz
      rw [← heq z hz]
      exact ⟨(hvr z hz).1,(hvr z hz).2.2⟩
    · apply reception_superparabolic_congr_on hvsuper
      intro z hz
      exact congrArg (fun x : ℝ => (x : EReal)) (heq z hz)
    · intro w hw z hz
      rw [← heq z hz]
      exact hvmin w hw z hz
  have hVbounds (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : 0 ≤ V j z ∧ V j z ≤ a := by
    have hpoint : Tendsto (fun k => U j k z) atTop (𝓝 (V j z)) :=
      (hDini j {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)
    constructor
    · apply le_of_tendsto_of_tendsto tendsto_const_nhds hpoint
      exact Filter.Eventually.of_forall (fun k => (hUbounds j k z hz).1)
    · apply le_of_tendsto hpoint
      exact Filter.Eventually.of_forall (fun k => (hUbounds j k z hz).2)
  have hψF0 : ∀ j, tsupport (ψ j) ⊆ F 0 := by
    intro j
    exact ((hψ j).2.2.1).trans (hFanti (Nat.zero_le j))
  have hVcontΩ (j : ℕ) : ContinuousOn (V j) Ω :=
    (hVcont j).mono (by
      intro z hz
      change PParabolic.spatialLength z.1 < 8*L ∧ (-5:ℝ) < z.2 at hz
      exact ⟨subset_closure hz.1, le_of_lt hz.2⟩)
  have hOffSupport := reception_off_support_compactness hn p hp Ω (F 0) hΩopen (hF 0).1
    ψ V hψF0 hweakSource hVcontΩ a ha.le hVbounds
  have ht₀lower : (-1:ℝ) ≤ t₀ := by
    rcases hp with ⟨_,hp2⟩ | hp2
    · obtain ⟨_,_,η,c₁,_hη,hη4,_hc₁,_hc₁one,ht0,_ht1,_hd⟩ := hsing hp2
      linarith
    · obtain ⟨_,ht0,_ht1,_hd⟩ := hdeg hp2
      linarith
  have hF0time (z : PParabolic.Space n × ℝ) (hz : z ∈ F 0) : z.2 ≤ (-15/8:ℝ) := by
    have hzB := interior_subset ((hF 0).2.1 hz)
    change PParabolic.spatialLength z.1 ≤ (9/8:ℝ) ∧ z.2 ∈ Icc (-33/8:ℝ) (-15/8) at hzB
    exact hzB.2.2
  have hReceiverSubsetO : PParabolic.euclideanBall (n := n) r ×ˢ Icc t₀ t₁ ⊆ O := by
    intro z hz
    have hzΩ : z ∈ Ω := by
      change PParabolic.spatialLength z.1 < 8*L ∧ (-5:ℝ) < z.2
      exact ⟨lt_trans hz.1 hrR, lt_of_lt_of_le ht₀ hz.2.1⟩
    refine ⟨hzΩ,?_⟩
    intro hzF
    have htime := hF0time z hzF
    linarith [ht₀lower, hz.2.1]
  obtain ⟨hVanti,hRaw,hWae,μK,hμKloc,hμKreg,hμKsupp,hμKcanonical,hweak,hμfinite,hμKfinite,hMass,hReal,hthreshold⟩ :=
    reception_outer_same_family_e8_mass hn p hp L a hL ha K hK F
      (fun j => (hF j).1) hFanti hFinter hFnear hKQ hF0Q ψ V
      (fun j => (hψ j).1.continuous) (fun j => (hψ j).2.1)
      (fun j => (hψ j).2.2.1) (fun j z => (hψ j).2.2.2.2.1 z)
      (fun j z hz => (hψ j).2.2.2.2.2 z hz) hψanti hVbounds hΩred H μ
      hVweak hVgrad hμloc hμreg hVrep hμsupp
  have hψout (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
      tsupport (ψ j) ⊆ F j ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧ ∀ z ∈ K, ψ j z = a :=
    ⟨(hψ j).1,(hψ j).2.1,(hψ j).2.2.1,(hψ j).2.2.2.2.1,(hψ j).2.2.2.2.2⟩
  have hRiesz (j : ℕ) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (V j) (H j) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (V j) (H j) φ) (volume.restrict Q) ∧
        (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (V j) (H j) φ z) = ∫ z : Q, φ.val z.val ∂(μ j) :=
    ⟨hVgrad j,hVrep j⟩
  let : Measure.Regular μK := hμKreg
  have hμKall : μK Set.univ = μK (Subtype.val ⁻¹' K) := by
    apply measure_congr
    filter_upwards [μK.support_mem_ae_of_regular] with z hz
    exact propext (iff_of_true (mem_univ z) (hμKsupp hz))
  have hμKcap : μK (Subtype.val ⁻¹' K) = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd := by
    rw [hμKcanonical]
    rfl
  let : ∀ j, IsLocallyFiniteMeasure (μ j) := hμloc
  let : IsLocallyFiniteMeasure μK := hμKloc
  have hMassK : Tendsto (fun j => (μ j) Set.univ) atTop (𝓝 (μK Set.univ)) := by
    simpa only [hμKall,hμKcap] using hMass
  have hcc := Wiener.PotentialTheory.smooth_test_convergence_of_total_mass_capacitary_reception_complete Q
    ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo) μ μK hμfinite hμKfinite hMassK hweak
  have hcc' (f : C_c(Q, ℝ)) : (∀ j, Integrable f (μ j)) ∧ Integrable f μK ∧
      Tendsto (fun j => ∫ z : Q, f z ∂(μ j)) atTop (𝓝 (∫ z : Q, f z ∂μK)) :=
    ⟨fun _ => f.integrable, f.integrable, hcc f⟩
  obtain ⟨χ,hχ01,hχone⟩ := PParabolic.Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff
    ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo) (hF 0).1 hF0Q
  have hcut : ∃ χ : PParabolic.Analysis.smoothTestSubmodule Q, (∀ z ∈ F 0, χ.val z = 1) ∧
      ∀ z, χ.val z ∈ Icc 0 1 :=
    ⟨χ, fun z hz => (subset_of_mem_nhdsSet hχone) hz, hχ01⟩
  let P : PParabolic.Space n × ℝ → EReal :=
    PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a))
  let Pcompact : PParabolic.Space n × ℝ → ℝ := fun z => (P z).toReal
  obtain ⟨_hPweak,_hPbounds,_hPmeasure,_hPtrace,_hPzero,hPpar,_hPboundary⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp cd
  have hPcast (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (Pcompact z : EReal) = P z := by
    have hb := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p cd).2.2.2.1 ⟨z,hz⟩
    change (0:EReal) ≤ P z ∧ P z ≤ (a:EReal) at hb
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top a) hb.2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb.1)
  have hcompactContinuous : ContinuousOn Pcompact (Ω \ K) := by
    simpa [Pcompact,P,cd,PParabolic.Capacity.continuation,PParabolic.Capacity.obstacle,Ω] using hPpar.1
  have hK0 : K ⊆ F 0 := fun z hz => interior_subset ((hF 0).2.2 hz)
  have hOopen : IsOpen O := hΩopen.sdiff (hF 0).1.isClosed
  have hOΩ : O ⊆ Ω := fun _ hz => hz.1
  have hOK : O ⊆ Ω \ K := by
    intro z hz
    exact ⟨hz.1,fun hzK => hz.2 (hK0 hzK)⟩
  have hPcont : ContinuousOn Pcompact O := hcompactContinuous.mono hOK
  obtain ⟨f,φ,hφ,hf,hsub⟩ := hOffSupport.2
  have hWbounds (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ sInf (Set.range fun j => V j z) ∧ sInf (Set.range fun j => V j z) ≤ a := by
    have hbelow : BddBelow (Set.range fun j => V j z) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨j,rfl⟩
      exact (hVbounds j z hz).1
    refine ⟨le_csInf (Set.range_nonempty _) ?_, ?_⟩
    · rintro _ ⟨j,rfl⟩
      exact (hVbounds j z hz).1
    · exact (csInf_le hbelow ⟨0,rfl⟩).trans (hVbounds 0 z hz).2
  have hWtendsto (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => V j z) atTop (𝓝 (sInf (Set.range fun j => V j z))) := by
    have hbelow : BddBelow (Set.range fun j => V j z) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨j,rfl⟩
      exact (hVbounds j z hz).1
    change Tendsto (fun j => V j z) atTop (𝓝 (⨅ j, V j z))
    exact tendsto_atTop_ciInf (hVanti z hz) hbelow
  obtain ⟨hWEqP,hUniform⟩ := reception_tendstoUniformlyOn_compactPotential Ω O hOopen hOΩ
    V f φ hφ hf hsub hVcontΩ hVanti hWtendsto P hWae hPcast hPcont
  refine ⟨hKQ,F,ψ,V,H,μ,μK,hF,hFanti,hFinter,hFnear,hψout,hψanti,hVcont,(fun j => (hVprops j).1),hVbounds,hVweak,hWbounds,hWtendsto,
    (fun j => (hVprops j).2.1),(fun j => (hVprops j).2.2),hΩred,hQred,
    (fun j => ⟨hμloc j,hμreg j⟩),hRiesz,hμsupp,hVanti,hRaw,hWae,hμKloc,hμKreg,
    hμKsupp,hμKcanonical,hμKall,hμKcap,hweak,hcc',hMass,hReal,hreceiver,?_,hcut,hcompactContinuous⟩
  intro hM
  have hEventuallyV : ∀ᶠ j in atTop, ∀ x ∈ PParabolic.euclideanBall r, ∀ t ∈ Icc t₀ t₁,
      d ≤ V j (x,t) := by
    filter_upwards [hthreshold Cstar hM] with j hj
    exact hreceiver j hj
  have hClosedLower (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall r)
      (t : ℝ) (ht : t ∈ Icc t₀ t₁) : d ≤ Pcompact (x,t) := by
    have hzClosed : (x,t) ∈ PParabolic.euclideanBall (n := n) r ×ˢ Icc t₀ t₁ := ⟨hx,ht⟩
    have hzO : (x,t) ∈ O := hReceiverSubsetO hzClosed
    have hpoint : Tendsto (fun j => V j (x,t)) atTop (𝓝 (Pcompact (x,t))) := by
      rw [← tendstoUniformlyOn_singleton_iff_tendsto]
      exact hUniform {(x,t)} isCompact_singleton (singleton_subset_iff.mpr hzO)
    exact ge_of_tendsto hpoint (hEventuallyV.mono fun j hj => hj x hx t ht)
  have hInfLower (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.euclideanBall (n := n) r ×ˢ Ioo t₀ t₁) :
      d ≤ sInf (Set.range fun j => V j z) := by
    have hzClosed : z ∈ PParabolic.euclideanBall (n := n) r ×ˢ Icc t₀ t₁ :=
      ⟨hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
    have hzO : z ∈ O := hReceiverSubsetO hzClosed
    have hpoint := hClosedLower z.1 hz.1 z.2 ⟨hz.2.1.le,hz.2.2.le⟩
    have hpoint' : d ≤ Pcompact z := by simpa only [Prod.eta] using hpoint
    change d ≤ (P z).toReal at hpoint'
    calc
      d ≤ (P z).toReal := hpoint'
      _ = sInf (Set.range fun j => V j z) := (hWEqP (x := z) hzO).symm
  have hInner (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.euclideanBall (n := n) r ×ˢ Ioo t₀ t₁) :
      (d : EReal) ≤ P z := by
    have hzClosed : z ∈ PParabolic.euclideanBall (n := n) r ×ˢ Icc t₀ t₁ :=
      ⟨hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
    have hzO : z ∈ O := hReceiverSubsetO hzClosed
    have hreal := hClosedLower z.1 hz.1 z.2 ⟨hz.2.1.le,hz.2.2.le⟩
    have hreal' : d ≤ Pcompact z := by simpa only [Prod.eta] using hreal
    have hcoe : (d : EReal) ≤ (Pcompact z : EReal) := EReal.coe_le_coe_iff.mpr hreal'
    rw [hPcast z hzO.1] at hcoe
    exact hcoe
  exact ⟨hthreshold Cstar hM,hEventuallyV,hInfLower,hInner,hClosedLower⟩

private theorem reception_riesz_measure_identify {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (μ : Measure (PParabolic.Capacity.cylinder d))
    (hpoint : ∀ z ∈ PParabolic.Capacity.continuation d,
      (u z : EReal) = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z)
    (hgrad : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.cylinder d) u G)
    (hloc : IsLocallyFiniteMeasure μ) (hreg : Measure.Regular μ)
    (hrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.cylinder d),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict (PParabolic.Capacity.cylinder d)) ∧
      (∫ z in PParabolic.Capacity.cylinder d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
        ∫ z, φ.val z.val ∂μ) :
    μ = PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d := by
  let Q := PParabolic.Capacity.cylinder d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hQΩ : Q ⊆ PParabolic.Capacity.continuation d := fun _ hz => ⟨hz.1,hz.2.1⟩
  have heq : u =ᵐ[volume.restrict Q] P := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    have hh := congrArg EReal.toReal (hpoint z (hQΩ hz))
    simpa [P] using hh
  have hPgrad : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q P G := by
    refine ⟨hgrad.1,?_⟩
    intro D hD b c hbc hcompact hsub
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hgrad.2 D hD b c hbc hcompact hsub)) ?_ Filter.EventuallyEq.rfl)
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
    have hzQ := hsub (subset_closure hz)
    have hh := congrArg EReal.toReal (hpoint z (hQΩ hzQ))
    simpa [P] using hh
  have hPrep (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict Q) ∧
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) = ∫ z : Q, φ.val z.val ∂μ := by
    have hh : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[volume.restrict Q] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ := by
      filter_upwards [heq] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hz]
    exact ⟨(hrep φ).1.congr hh, (integral_congr_ae hh).symm.trans (hrep φ).2⟩
  obtain ⟨_hs,_hu,_hc,_hm,_hf,_hmass,huniq⟩ :=
    PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d
  exact huniq μ ⟨hloc,hreg,G,hPgrad,hPrep⟩

/-- Intrinsic transport of the canonical compact potential and capacity. -/
private theorem reception_compact_capacity_scaling_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (q r b : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let s := q ^ (2-p.val) * r ^ p.val
    let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
    ∃ d' : PParabolic.CapacityDatum n,
      d'.radius = d.radius/r ∧ d'.bottom = (d.bottom-b)/s ∧
      d'.top = (d.top-b)/s ∧ d'.height = d.height/q ∧
      d'.compactSet = T ⁻¹' d.compactSet ∧
      T ⁻¹' PParabolic.Capacity.cylinder d = PParabolic.Capacity.cylinder d' ∧
      T ⁻¹' PParabolic.Capacity.continuation d = PParabolic.Capacity.continuation d' ∧
      (∀ z ∈ PParabolic.Capacity.continuation d',
        PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z =
          ((q⁻¹ : ℝ) : EReal) * PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (T z)) ∧
      (∀ z ∈ PParabolic.Capacity.continuation d',
        (PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z).toReal =
          q⁻¹ * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (T z)).toReal) ∧
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d' = ENNReal.ofReal ((q*r^n)⁻¹) *
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d').toReal =
        (q*r^n)⁻¹ * (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal := by
  obtain ⟨d',hR,hb,ht,ha,hK,hQ,hΩ,hpot,u,v,G,H,μu,μv,hupoint,hvpoint,hvscale,
    _huweak,_hvweak,hugrad,hvgrad,hμuloc,hμureg,hμvloc,hμvreg,hμurep,hμvrep,
    _hμuuniq,_hμvuniq,_htransport,hmass⟩ :=
    PParabolic.Capacity.Internal.Comparison.intrinsic_capacitary_potential_mass_transport_source hn p hp d q r b hq hr
  let s : ℝ := q ^ (2-p.val) * r ^ p.val
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b r s
  have hreal (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Capacity.continuation d') :
      (PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z).toReal =
        q⁻¹ * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (T z)).toReal := by
    have hzT : T z ∈ PParabolic.Capacity.continuation d := by
      have hzpre : z ∈ T ⁻¹' PParabolic.Capacity.continuation d := by rw [hΩ]; exact hz
      exact hzpre
    have hu : u (T z) = (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (T z)).toReal := by
      simpa using congrArg EReal.toReal (hupoint (T z) hzT)
    have hv : v z = (PParabolic.balayage p d'.radius d'.bottom (PParabolic.Capacity.obstacle d') z).toReal := by
      simpa using congrArg EReal.toReal (hvpoint z hz)
    calc
      _ = v z := hv.symm
      _ = q⁻¹ * u (T z) := hvscale z hz
      _ = _ := by rw [hu]
  have hμu := reception_riesz_measure_identify hn p hp d u G μu hupoint hugrad hμuloc hμureg hμurep
  have hμv := reception_riesz_measure_identify hn p hp d' v H μv hvpoint hvgrad hμvloc hμvreg hμvrep
  have hcap : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d' = ENNReal.ofReal ((q*r^n)⁻¹) *
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d := by
    simpa only [PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity,← hμu,← hμv] using hmass
  have hfactor : 0 ≤ (q*r^n)⁻¹ := inv_nonneg.mpr (mul_nonneg hq.le (pow_nonneg hr.le _))
  refine ⟨d',hR,hb,ht,ha,hK,hQ,hΩ,hpot,hreal,hcap,?_⟩
  rw [hcap, ENNReal.toReal_mul, ENNReal.toReal_ofReal hfactor]

private theorem reception_compactData_eq_fields {n : ℕ}
    (d e : PParabolic.CapacityDatum n)
    (hR : d.radius = e.radius) (hb : d.bottom = e.bottom)
    (ht : d.top = e.top) (ha : d.height = e.height) (hK : d.compactSet = e.compactSet) : d = e := by
  cases d
  cases e
  simp_all

private theorem reception_unscale_from_normalized {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (L Cstar r₀ t₀ t₁ d : ℝ) (hL : 4 < L) (hr₀ : r₀ < 8*L) (ht₀ : (-5:ℝ) < t₀)
    (hNorm : ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
      K ⊆ closure (PParabolic.euclideanBall 1 ×ˢ Ioo (-4:ℝ) (-2)) →
      ∀ (a : ℝ) (ha : 0 < a),
      ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1),
      let cd : PParabolic.CapacityDatum n :=
        { radius := 8*L, bottom := -5, top := ((0:ℝ)+1), height := a, compactSet := K,
          radius_pos := by nlinarith [hL], bottom_lt_top := by norm_num, height_pos := ha,
          isCompact := hK, subset := hKQ }
      Cstar < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
      ∀ x ∈ PParabolic.euclideanBall r₀, ∀ t ∈ Icc t₀ t₁,
        d ≤ (PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) (x,t)).toReal)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (D : PParabolic.CapacityDatum n) :
    let s := q ^ (2-p.val) * r ^ p.val
    D.radius = 8*L*r → D.bottom = -5*s → D.top = s →
    D.compactSet ⊆ closure (PParabolic.euclideanBall r ×ˢ Ioo (-4*s) (-2*s)) →
    Cstar*(q*r^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp D).toReal →
    ∀ x ∈ PParabolic.euclideanBall (r₀*r), ∀ t ∈ Icc (t₀*s) (t₁*s),
      d*q ≤ (PParabolic.balayage p D.radius D.bottom (PParabolic.Capacity.obstacle D) (x,t)).toReal := by
  classical
  dsimp only
  intro hRadius hBottom hTop hKsource hMass x hx t ht
  let s : ℝ := q ^ (2-p.val) * r ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let T := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 r s
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) 0 hr hs
  have hT (z : PParabolic.Space n × ℝ) : T z = e z := by
    simp [T,e,s,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  have hPre : T ⁻¹' (PParabolic.euclideanBall (n := n) r ×ˢ Ioo (-4*s) (-2*s)) =
      PParabolic.euclideanBall 1 ×ˢ Ioo (-4:ℝ) (-2) := by
    have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpaceTime_preimage_cylinder (0 : PParabolic.Space n) 0 hr hs 1 (-4) (-2)
    simpa [T,PParabolic.spaceTimeCylinder,PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero,mul_comm] using h
  have hPreClosure : T ⁻¹' closure (PParabolic.euclideanBall (n := n) r ×ˢ Ioo (-4*s) (-2*s)) =
      closure (PParabolic.euclideanBall 1 ×ˢ Ioo (-4:ℝ) (-2)) := by
    have heq : T = (e : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ) := funext hT
    calc
      _ = closure (T ⁻¹' (PParabolic.euclideanBall (n := n) r ×ˢ Ioo (-4*s) (-2*s))) := by
        rw [heq]
        exact e.preimage_closure _
      _ = _ := by rw [hPre]
  obtain ⟨D',hR,hb,htop,ha,hK,hQ,hΩ,hpot,hreal,hcap,hcapReal⟩ :=
    reception_compact_capacity_scaling_source hn p hp D q r 0 hq hr
  have hR' : D'.radius = 8*L := by rw [hR,hRadius]; field_simp
  have hb' : D'.bottom = -5 := by rw [hb,hBottom]; field_simp [ne_of_gt hs]; ring
  have ht' : D'.top = 1 := by rw [htop,hTop]; field_simp [ne_of_gt hs]; ring
  have hKnorm : D'.compactSet ⊆ closure (PParabolic.euclideanBall 1 ×ˢ Ioo (-4:ℝ) (-2)) := by
    rw [hK]
    intro z hz
    have hz' : z ∈ T ⁻¹' closure (PParabolic.euclideanBall (n := n) r ×ˢ Ioo (-4*s) (-2*s)) := hKsource hz
    rw [hPreClosure] at hz'
    exact hz'
  obtain ⟨hKQ,hrecv⟩ := hNorm D'.compactSet D'.isCompact hKnorm D'.height D'.height_pos
  let cd : PParabolic.CapacityDatum n :=
    { radius := 8*L, bottom := -5, top := ((0:ℝ)+1), height := D'.height, compactSet := D'.compactSet,
      radius_pos := by nlinarith [hL], bottom_lt_top := by norm_num, height_pos := D'.height_pos,
      isCompact := D'.isCompact, subset := hKQ }
  have hcd : D' = cd := by
    apply reception_compactData_eq_fields D' cd
    · exact hR'
    · exact hb'
    · simpa [cd] using ht'
    · rfl
    · rfl
  have hfactor : 0 < q*r^n := mul_pos hq (pow_pos hr _)
  have hThreshold : Cstar < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal := by
    rw [← hcd,hcapReal]
    have hh : Cstar < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp D).toReal / (q*r^n) :=
      (lt_div_iff₀ hfactor).2 hMass
    simpa [div_eq_mul_inv,mul_comm] using hh
  let z : PParabolic.Space n × ℝ := e.symm (x,t)
  have hTz : T z = (x,t) := by rw [hT]; exact e.apply_symm_apply (x,t)
  have hX : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) r z.1 = x := by
    simpa [T,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime] using congrArg Prod.fst hTz
  have hTime : s*z.2=t := by
    simpa [T,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineTime] using congrArg Prod.snd hTz
  have hy : z.1 ∈ PParabolic.euclideanBall r₀ := by
    have hpre := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball (0 : PParabolic.Space n) hr r₀
    have hh : z.1 ∈ PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) r ⁻¹'
        PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (r*r₀) := by
      change PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) r z.1 ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (r*r₀)
      rw [hX]
      simpa [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero,mul_comm] using hx
    rw [hpre] at hh
    exact hh
  have hτ : z.2 ∈ Icc t₀ t₁ := by
    constructor
    · have hh : s*t₀ ≤ s*z.2 := by nlinarith [ht.1,hTime]
      by_contra hnot
      have hgt : z.2 < t₀ := lt_of_not_ge hnot
      have hp := mul_lt_mul_of_pos_left hgt hs
      linarith
    · have hh : s*z.2 ≤ s*t₁ := by nlinarith [ht.2,hTime]
      by_contra hnot
      have hgt : t₁ < z.2 := lt_of_not_ge hnot
      have hp := mul_lt_mul_of_pos_left hgt hs
      linarith
  have hzΩ : z ∈ PParabolic.Capacity.continuation D' := by
    change z ∈ PParabolic.Analysis.Comparison.continuationCylinder D'.radius D'.bottom
    rw [hR',hb']
    exact ⟨lt_trans hy hr₀,lt_of_lt_of_le ht₀ hτ.1⟩
  have hscaled : (PParabolic.balayage p (8*L) (-5)
      (D'.compactSet.indicator (fun _ => D'.height)) z).toReal =
      q⁻¹ * (PParabolic.balayage p D.radius D.bottom (PParabolic.Capacity.obstacle D) (x,t)).toReal := by
    have hh := hreal z hzΩ
    change (PParabolic.balayage p D'.radius D'.bottom (PParabolic.Capacity.obstacle D') z).toReal =
      q⁻¹ * (PParabolic.balayage p D.radius D.bottom (PParabolic.Capacity.obstacle D) (T z)).toReal at hh
    rw [hTz] at hh
    simpa [hR',hb',PParabolic.Capacity.obstacle] using hh
  have hbound := hrecv hThreshold z.1 hy z.2 hτ
  change d ≤ (PParabolic.balayage p (8*L) (-5)
      (D'.compactSet.indicator (fun _ => D'.height)) z).toReal at hbound
  rw [hscaled] at hbound
  have hdiv : d ≤ (PParabolic.balayage p D.radius D.bottom (PParabolic.Capacity.obstacle D) (x,t)).toReal / q := by
    simpa [div_eq_mul_inv,mul_comm] using hbound
  exact (le_div_iff₀ hq).mp hdiv

private theorem superparabolic_restrict_open_source {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hyNG⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hyNG.1.1, ⟨hyNG.1.2, hyNG.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hc hp hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hc hp hbd z hz

private theorem constant_future_extension_subparabolic_source {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (hb : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
    PParabolic.IsSubparabolic p Θ (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) := by
  have hstruct := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_negative_lsc_and_finite p Θ hΘ v m M hv hb
  have husc := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_usc p Θ hΘ v m M hv hb
  have hbounds := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_bounds Θ hΘ v m M hb
  refine ⟨hstruct.1, hstruct.2.1, hstruct.2.2, ?_⟩
  intro a b s t hab hst hbox h hc hp hbd
  by_cases ht : t < 0
  · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_negative_box p Θ v m hv a b s t hab hst
      ht hbox h hc hp hbd
  · by_cases hs : 0 ≤ s
    · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_future_box p Θ hΘ v m M hb a b s t hst hs
        hbox h hc hp hbd
    · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_crossing_box p Θ hΘ v m M hv hb a b s t hab
        (lt_of_not_ge hs) (le_of_not_gt ht) hbox h hc hp hbd

private theorem finite_majorant_extend_to_continuation {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (ha : 0 ≤ a)
    (v : PParabolic.Space n × ℝ → EReal)
    (hv : PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) v)
    (hbound : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      0 ≤ v z ∧ v z ≤ (a : EReal)) :
    ∃ V : PParabolic.Space n × ℝ → EReal,
      PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b) V ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, V z = v z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ V z) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Θ : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R (b-T)
  let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) T 1
      (1 ^ (2-p.val) * 1 ^ p.val)
  let τi : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,z.2-T)
  have hscale : (1:ℝ)^(2-p.val) * (1:ℝ)^p.val = 1 := by simp
  have hτ (z : PParabolic.Space n × ℝ) : τ z = (z.1,T+z.2) := by
    rcases z with ⟨x,t⟩
    simp [τ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  have hτiτ (z : PParabolic.Space n × ℝ) : τi (τ z) = z := by
    rcases z with ⟨x,t⟩
    simp only [hτ, τi]
    congr 1
    ring
  have hττi (z : PParabolic.Space n × ℝ) : τ (τi z) = z := by
    rcases z with ⟨x,t⟩
    rw [hτ]
    simp [τi]
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hΘ : IsOpen Θ := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hpreQ : τ ⁻¹' Q = PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ := by
    ext z
    rw [Set.mem_preimage]
    rw [hτ z]
    simp only [Q, Θ, PParabolic.spaceTimeCylinder, PParabolic.Analysis.Comparison.continuationCylinder, PParabolic.Supersolutions.Internal.Comparison.negativeTimePart,
      Set.mem_prod, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx,hbt,htT⟩
      exact ⟨⟨hx, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hx,hbt⟩,htT⟩
      exact ⟨hx, by linarith, by linarith⟩
  have hpreΩ : τ ⁻¹' Ω = Θ := by
    ext z
    rw [Set.mem_preimage]
    rw [hτ z]
    simp only [Ω, Θ, PParabolic.Analysis.Comparison.continuationCylinder, Set.mem_prod, Set.mem_Ioi]
    constructor <;> rintro ⟨hx,hbt⟩ <;> exact ⟨hx, by linarith⟩
  have hvShift0 :=
    (PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source hn p hp Q hQ 1 1 T
      (by norm_num) (by norm_num) v).mp hv
  have hvShift : PParabolic.IsSuperparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) (fun z => v (τ z)) := by
    rw [hpreQ] at hvShift0
    simpa [τ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hvShift0
  let vs : PParabolic.Space n × ℝ → EReal := fun z => -v (τ z)
  have hvSub : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) vs := by
    simpa [PParabolic.IsSubparabolic, vs] using
      (PParabolic.isSuperparabolic_iff_isSubparabolic_neg p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) (fun z => v (τ z))).mp hvShift
  have hbShift : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ,
      (-a : EReal) ≤ vs z ∧ vs z ≤ 0 := by
    intro z hz
    have hzQ : τ z ∈ Q := by
      have hzpre : z ∈ τ ⁻¹' Q := by rw [hpreQ]; exact hz
      exact Set.mem_preimage.mp hzpre
    have hbv := hbound (τ z) hzQ
    constructor
    · exact EReal.neg_le_neg_iff.mpr hbv.2
    · change -v (τ z) ≤ (0 : EReal)
      simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr hbv.1
  let vf : PParabolic.Space n × ℝ → EReal := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ vs (-a)
  have hvfSub : PParabolic.IsSubparabolic p Θ vf :=
    constant_future_extension_subparabolic_source p Θ hΘ vs (-a) 0 hvSub hbShift
  have hvfSuper : PParabolic.IsSuperparabolic p Θ (fun z => -vf z) := by
    apply (PParabolic.isSuperparabolic_iff_isSubparabolic_neg p Θ (fun z => -vf z)).2
    simpa using hvfSub
  let V : PParabolic.Space n × ℝ → EReal := fun z => -vf (τi z)
  have hVShift : PParabolic.IsSuperparabolic p (τ ⁻¹' Ω)
      (fun z => ((1⁻¹ : ℝ) : EReal) * V (τ z)) := by
    rw [hpreΩ]
    simpa [V, hτiτ] using hvfSuper
  have hVSuper : PParabolic.IsSuperparabolic p Ω V :=
    (PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source hn p hp Ω hΩ 1 1 T
      (by norm_num) (by norm_num) V).mpr hVShift
  have hVQ : ∀ z ∈ Q, V z = v z := by
    intro z hz
    have ht : (τi z).2 < 0 := by
      change z.2-T < 0
      linarith [hz.2.2]
    dsimp [V, vf, vs]
    rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_pos ht]
    rw [hττi]
    simp only [neg_neg]
  have hVnonneg : ∀ z ∈ Ω, 0 ≤ V z := by
    intro z hz
    have hzΘ : τi z ∈ Θ := by
      rw [← hpreΩ]
      change τ (τi z) ∈ Ω
      rw [hττi]
      exact hz
    have hbvf := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_bounds Θ hΘ vs (-a) 0 hbShift (τi z) hzΘ
    have hle0 : vf (τi z) ≤ (0:EReal) := by
      dsimp [vf] at hbvf ⊢
      simpa [max_eq_right (show -a ≤ 0 by linarith)] using hbvf.2
    dsimp [V]
    simpa using EReal.neg_le_neg_iff.mpr hle0
  exact ⟨V,hVSuper,hVQ,hVnonneg⟩

private theorem continuation_reduction_eq_finite_horizon {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) :
    ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ z =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hQΩ : Q ⊆ Ω := by
    intro z hz
    exact ⟨hz.1,hz.2.1⟩
  have hΩQ (w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ) :
      PParabolic.IsSuperparabolic p Q w.val ∧ ∀ z ∈ Q, 0 ≤ w.val z ∧ (ψ z : EReal) ≤ w.val z := by
    refine ⟨superparabolic_restrict_open_source w.property.1 hQ hQΩ, ?_⟩
    intro z hz
    exact w.property.2 z (hQΩ hz)
  have hQleΩ (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z := by
    change (⨅ w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, w.val z) ≤ _
    apply le_iInf
    intro w
    exact iInf_le_of_le ⟨w.val,hΩQ w⟩ le_rfl
  have hΩleQ (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z := by
    change (⨅ w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ, w.val z) ≤ _
    apply le_iInf
    intro w
    let v : PParabolic.Space n × ℝ → EReal := fun y => min (w.val y) (a : EReal)
    have hv : PParabolic.IsSuperparabolic p Q v := by
      exact w.property.1.min (PParabolic.IsSuperparabolic.const p Q hQ a)
    have hbound : ∀ y ∈ Q, 0 ≤ v y ∧ v y ≤ (a:EReal) := by
      intro y hy
      have hw := w.property.2 y hy
      refine ⟨le_min hw.1 (EReal.coe_nonneg.mpr ha), min_le_right _ _⟩
    have hmajor : ∀ y ∈ Q, (ψ y : EReal) ≤ v y := by
      intro y hy
      have hw := w.property.2 y hy
      exact le_min hw.2 (EReal.coe_le_coe_iff.mpr (hbψ y).2)
    obtain ⟨V,hV,hVQ,hVnonneg⟩ :=
      finite_majorant_extend_to_continuation hn p hp R b T a ha v hv hbound
    have hVmajor : ∀ y ∈ Ω, 0 ≤ V y ∧ (ψ y : EReal) ≤ V y := by
      intro y hy
      have hnonneg := hVnonneg y hy
      by_cases hyQ : y ∈ Q
      · rw [hVQ y hyQ]
        exact ⟨hbound y hyQ |>.1,hmajor y hyQ⟩
      · have hyts : y ∉ tsupport ψ := fun h => hyQ (hsψ h)
        have hzero : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyts
        rw [hzero]
        exact ⟨hnonneg, hnonneg⟩
    have hVmem : V ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ := ⟨hV,hVmajor⟩
    calc
      _ ≤ V z := iInf_le_of_le ⟨V,hVmem⟩ le_rfl
      _ = v z := hVQ z hz
      _ ≤ w.val z := min_le_left _ _
  intro z hz
  exact le_antisymm (hQleΩ z hz) (hΩleQ z hz)


/-- The compact indicator has the same reduction on the source cylinder and its continuation. -/
private theorem reception_finite_reduction_indicator_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (ha : 0 ≤ a) (K : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) :
    ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
        (K.indicator (fun _ => a)) z =
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) (K.indicator (fun _ => a)) z := by
  classical
  apply continuation_reduction_eq_finite_horizon hn p hp R b T a ha
  · intro z
    by_cases hz : z ∈ K <;> simp [hz,ha]
  · apply (closure_minimal ?_ hK.isClosed).trans hKQ
    intro z hz
    by_contra h
    exact hz (by simp [h])

private theorem reception_eventual_majorant_source {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (K : Set (PParabolic.Space n × ℝ)) (hKΩ : K ⊆ Ω)
    (a : ℝ) (ψ V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψbounds : ∀ j y, 0 ≤ ψ j y ∧ ψ j y ≤ a)
    (hnear : ∀ O, IsOpen O → K ⊆ O → ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O)
    (hVleast : ∀ j, ∀ w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j), ∀ z ∈ Ω, (V j z : EReal) ≤ w z)
    (w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (K.indicator (fun _ => a))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, (∀ y ∈ Ω, (ψ j y : EReal) ≤ w.val y + (ε : EReal)) ∧
      (∀ y ∈ Ω, (V j y : EReal) ≤ w.val y + (ε : EReal)) ∧
      (∀ y ∈ Ω, y ∈ tsupport (ψ j) → (a : EReal) < w.val y + (ε : EReal)) := by
  classical
  let O : Set (PParabolic.Space n × ℝ) := Ω ∩ {y | ((a - ε : ℝ) : EReal) < w.val y}
  have hOopen : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hsc := (lowerSemicontinuousWithinAt_iff.mp (w.property.1.1 y hy.1))
      ((a - ε : ℝ) : EReal) hy.2
    have hsc' : ∀ᶠ z in 𝓝 y, ((a - ε : ℝ) : EReal) < w.val z := by
      simpa only [hΩ.nhdsWithin_eq hy.1] using hsc
    filter_upwards [hΩ.mem_nhds hy.1, hsc'] with z hzΩ hzw
    exact ⟨hzΩ, hzw⟩
  have hKO : K ⊆ O := by
    intro y hy
    have hyΩ := hKΩ hy
    have hw := w.property.2 y hyΩ
    have hobs : K.indicator (fun _ => a) y = a := by simp [hy]
    rw [hobs] at hw
    exact ⟨hyΩ, (EReal.coe_lt_coe_iff.mpr (by linarith [hε])).trans_le hw.2⟩
  filter_upwards [hnear O hOopen hKO] with j hsupport
  have hshift : (fun y => w.val y + (ε : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j) := by
    refine ⟨PParabolic.Capacity.Internal.Necessity.superparabolic_add_constant_source w.property.1, ?_⟩
    intro y hy
    have hw := w.property.2 y hy
    have hnonneg : (0 : EReal) ≤ w.val y + (ε : EReal) :=
      add_nonneg hw.1 (EReal.coe_le_coe_iff.mpr hε.le)
    refine ⟨hnonneg, ?_⟩
    by_cases hys : y ∈ tsupport (ψ j)
    · have hlt := (hsupport hys).2
      by_cases htop : w.val y = ⊤
      · simp [htop]
      · have hcoe : ((w.val y).toReal : EReal) = w.val y :=
          EReal.coe_toReal htop (w.property.1.2.1 y hy)
        have hreal : a - ε < (w.val y).toReal := by
          apply EReal.coe_lt_coe_iff.mp
          rw [hcoe]
          exact hlt
        have hψ : ψ j y ≤ (w.val y).toReal + ε := by linarith [(hψbounds j y).2]
        have hsum : w.val y + (ε : EReal) = (((w.val y).toReal + ε : ℝ) : EReal) := by
          rw [EReal.coe_add, hcoe]
        change (ψ j y : EReal) ≤ w.val y + (ε : EReal)
        rw [hsum]
        exact EReal.coe_le_coe_iff.mpr hψ
    · rw [image_eq_zero_of_notMem_tsupport hys]
      simpa only [EReal.coe_zero] using hnonneg
  refine ⟨fun y hy => (hshift.2 y hy).2, fun y hy => hVleast j _ hshift y hy, ?_⟩
  intro y hy hys
  have hlt := (hsupport hys).2
  by_cases htop : w.val y = ⊤
  · simp [htop]
  · have hcoe : ((w.val y).toReal : EReal) = w.val y :=
      EReal.coe_toReal htop (w.property.1.2.1 y hy)
    have hreal : a - ε < (w.val y).toReal := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hcoe]
      exact hlt
    have hsum : w.val y + (ε : EReal) = (((w.val y).toReal + ε : ℝ) : EReal) := by
      rw [EReal.coe_add, hcoe]
    rw [hsum]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
/-- Full outer-obstacle limit and its intrinsically scaled receiver bounds. -/
theorem _root_.PParabolic.Boundary.Internal.Reception.reception_outer_limit_and_scaled_receiver_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    ∃ (L Cmass Cstar r t₀ t₁ d : ℝ) (hL : 4 < L),
      0 < Cmass ∧ Cmass < Cstar ∧ 0 < r ∧ r < 8*L ∧
      (-5:ℝ) < t₀ ∧ t₀ ≤ t₁ ∧ 0 < d ∧
      (2 < p.val → r = L ∧ t₀ = -1 ∧ t₁ = 1/2 ∧ d = 1) ∧
      (p.val < 2 → L = 8 ∧ r = 1 ∧ ∃ η c₁ : ℝ, 0 < η ∧ η < 1/4 ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
        t₀ = -η ∧ t₁ = η ∧ d = c₁/2) ∧
      (∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
        K ⊆ closure (PParabolic.euclideanBall 1 ×ˢ Ioo (-4:ℝ) (-2)) →
      ∀ (a : ℝ) (ha : 0 < a),
      let Ω := PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)
      ∃ hKQ : K ⊆ Q,
      let cd : PParabolic.CapacityDatum n :=
        { radius := 8*L, bottom := -5, top := ((0:ℝ)+1), height := a, compactSet := K,
          radius_pos := by nlinarith [hL], bottom_lt_top := by norm_num, height_pos := ha,
          isCompact := hK, subset := hKQ }
      ∃ (F : ℕ → Set (PParabolic.Space n × ℝ)) (ψ V : ℕ → PParabolic.Space n × ℝ → ℝ)
        (H : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : ℕ → Measure Q) (μK : Measure Q),
        ((∀ j, IsCompact (F j) ∧
          F j ⊆ interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ Icc (-33/8:ℝ) (-15/8)) ∧
          K ⊆ interior (F j)) ∧
        Antitone F ∧ (⋂ j, F j) = K ∧
        (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O → ∀ᶠ j in atTop, F j ⊆ O) ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
          tsupport (ψ j) ⊆ F j ∧
          (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧ ∀ z ∈ K, ψ j z = a) ∧
        (∀ z, Antitone (fun j => ψ j z)) ∧
        (∀ j, ContinuousOn (V j) (closure (PParabolic.euclideanBall (8*L)) ×ˢ Ici (-5:ℝ))) ∧
        (∀ j z, z ∈ Ω → 0 ≤ V j z ∧ ψ j z ≤ V j z) ∧
        (∀ j z, z ∈ Ω → 0 ≤ V j z ∧ V j z ≤ a) ∧
        (∀ j, PParabolic.IsWeakSupersolution p Q (V j)) ∧
        (∀ z ∈ Ω, 0 ≤ sInf (Set.range fun j => V j z) ∧
          sInf (Set.range fun j => V j z) ≤ a) ∧
        (∀ z ∈ Ω, Tendsto (fun j => V j z) atTop (𝓝 (sInf (Set.range fun j => V j z)))) ∧
        (∀ j, PParabolic.IsSuperparabolic p Ω (fun z => (V j z : EReal))) ∧
        (∀ j, ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j), ∀ z ∈ Ω, (V j z : EReal) ≤ v z) ∧
        (∀ j z, z ∈ Ω → PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = (V j z : EReal)) ∧
        (∀ j z, z ∈ Q → PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψ j) z = (V j z : EReal) ∧
          PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψ j)) z = (V j z : EReal)) ∧
        (∀ j, IsLocallyFiniteMeasure (μ j) ∧ Measure.Regular (μ j)) ∧
        (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (V j) (H j) ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (V j) (H j) φ) (volume.restrict Q) ∧
            (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (V j) (H j) φ z) = ∫ z : Q, φ.val z.val ∂(μ j)) ∧
        (∀ j, (μ j).support ⊆ {z : Q | z.val ∈ tsupport (ψ j)}) ∧
        (∀ z ∈ Ω, Antitone (fun j => V j z)) ∧
        (∀ z ∈ Ω, ((sInf (Set.range fun j => V j z) : ℝ) : EReal) =
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (K.indicator (fun _ => a)) z) ∧
        (fun z => ((sInf (Set.range fun j => V j z) : ℝ) : EReal)) =ᵐ[volume.restrict Ω]
          PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) ∧
        IsLocallyFiniteMeasure μK ∧ Measure.Regular μK ∧
        μK.support ⊆ {z : Q | z.val ∈ K} ∧
        μK = PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp cd ∧
        μK Set.univ = μK (Subtype.val ⁻¹' K) ∧
        μK (Subtype.val ⁻¹' K) = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q, Tendsto (fun j => ∫ z : Q, φ.val z.val ∂(μ j)) atTop
          (𝓝 (∫ z : Q, φ.val z.val ∂μK))) ∧
        (∀ f : C_c(Q, ℝ), (∀ j, Integrable f (μ j)) ∧ Integrable f μK ∧
          Tendsto (fun j => ∫ z : Q, f z ∂(μ j)) atTop (𝓝 (∫ z : Q, f z ∂μK))) ∧
        Tendsto (fun j => (μ j) Set.univ) atTop (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd)) ∧
        Tendsto (fun j => ((μ j) Set.univ).toReal) atTop
          (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal) ∧
        (∀ j, Cstar < ((μ j) Set.univ).toReal →
          ∀ x ∈ PParabolic.euclideanBall r, ∀ t ∈ Icc t₀ t₁, d ≤ V j (x,t)) ∧
        (Cstar < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
          (∀ᶠ j in atTop, Cstar < ((μ j) Set.univ).toReal) ∧
          (∀ᶠ j in atTop, ∀ x ∈ PParabolic.euclideanBall r, ∀ t ∈ Icc t₀ t₁, d ≤ V j (x,t)) ∧
          (∀ z ∈ PParabolic.euclideanBall (n := n) r ×ˢ Ioo t₀ t₁,
            d ≤ sInf (Set.range fun j => V j z)) ∧
          (∀ z ∈ PParabolic.euclideanBall (n := n) r ×ˢ Ioo t₀ t₁,
            (d : EReal) ≤ PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) z) ∧
          (∀ x ∈ PParabolic.euclideanBall r, ∀ t ∈ Icc t₀ t₁,
            d ≤ (PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) (x,t)).toReal)) ∧
        (∃ χ : PParabolic.Analysis.smoothTestSubmodule Q, (∀ z ∈ F 0, χ.val z = 1) ∧
          ∀ z, χ.val z ∈ Icc 0 1) ∧
        ContinuousOn (fun z => (PParabolic.balayage p (8*L) (-5)
          (K.indicator (fun _ => a)) z).toReal) (Ω \ K)) ∧
        (∀ z ∈ Q, ((sInf (Set.range fun j => V j z) : ℝ) : EReal) =
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (K.indicator (fun _ => a)) z) ∧
        ((fun z => ((sInf (Set.range fun j => V j z) : ℝ) : EReal)) =ᵐ[volume.restrict Q]
          PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a))) ∧
        ((fun z => ((sInf (Set.range fun j => V j z) : ℝ) : EReal)) =ᵐ[volume.restrict Q]
          (fun z => PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (K.indicator (fun _ => a))) z)) ∧
        (∀ j z, z ∉ tsupport (ψ j) → ψ j z = 0) ∧
        (∀ (w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (K.indicator (fun _ => a))) (ε : ℝ), 0 < ε →
          ∀ j z, z ∈ Ω → z ∉ tsupport (ψ j) →
            ψ j z = 0 ∧ (0 : EReal) ≤ w.val z + (ε : EReal)) ∧
        (∀ j, (μ j).support ⊆ {z : Q | z.val ∈ F 0}) ∧
        (∀ z ∈ K, z.2 < t₀) ∧
        (∀ j, (fun z => (V j z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (K.indicator (fun _ => a))) ∧
        (∀ z ∈ Ω, PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (K.indicator (fun _ => a)) z ≤
          ((sInf (Set.range fun j => V j z) : ℝ) : EReal) ∧
          ((sInf (Set.range fun j => V j z) : ℝ) : EReal) ≤
            PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (K.indicator (fun _ => a)) z) ∧
        (∀ (w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (K.indicator (fun _ => a))) (ε : ℝ), 0 < ε →
          ∀ z ∈ Ω, ((sInf (Set.range fun j => V j z) : ℝ) : EReal) ≤ w.val z ∧
            ((sInf (Set.range fun j => V j z) : ℝ) : EReal) ≤ w.val z + (ε : EReal)) ∧
        (∀ j, (fun z => (V j z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q (K.indicator (fun _ => a))) ∧
        (∀ (w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q (K.indicator (fun _ => a))) (ε : ℝ), 0 < ε →
          ∀ j z, z ∈ Q → z ∉ tsupport (ψ j) →
            ψ j z = 0 ∧ (0 : EReal) ≤ w.val z + (ε : EReal)) ∧
        (∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (K.indicator (fun _ => a)) z ≤
          ((sInf (Set.range fun j => V j z) : ℝ) : EReal) ∧
          ((sInf (Set.range fun j => V j z) : ℝ) : EReal) ≤
            PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (K.indicator (fun _ => a)) z) ∧
        (∀ (w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q (K.indicator (fun _ => a))) (ε : ℝ), 0 < ε →
          ∀ z ∈ Q, ((sInf (Set.range fun j => V j z) : ℝ) : EReal) ≤ w.val z ∧
            ((sInf (Set.range fun j => V j z) : ℝ) : EReal) ≤ w.val z + (ε : EReal)) ∧
        (∀ (w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q (K.indicator (fun _ => a))) (ε : ℝ), 0 < ε →
          let O := Q ∩ {y | ((a - ε : ℝ) : EReal) < w.val y}
          IsOpen O ∧ K ⊆ O ∧ ∀ᶠ j in atTop, F j ⊆ O) ∧
        (∀ (w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q (K.indicator (fun _ => a))) (ε : ℝ), 0 < ε →
          ∀ᶠ j in atTop, (∀ y ∈ Q, (ψ j y : EReal) ≤ w.val y + (ε : EReal)) ∧
            (∀ y ∈ Q, (V j y : EReal) ≤ w.val y + (ε : EReal)) ∧
            (∀ y ∈ Q, y ∈ tsupport (ψ j) → (a : EReal) < w.val y + (ε : EReal))) ∧
        (∀ (w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (K.indicator (fun _ => a))) (ε : ℝ), 0 < ε →
          let O := Ω ∩ {y | ((a - ε : ℝ) : EReal) < w.val y}
          IsOpen O ∧ K ⊆ O ∧ ∀ᶠ j in atTop, F j ⊆ O) ∧
        (∀ (w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (K.indicator (fun _ => a))) (ε : ℝ), 0 < ε →
          ∀ᶠ j in atTop, (∀ y ∈ Ω, (ψ j y : EReal) ≤ w.val y + (ε : EReal)) ∧
            (∀ y ∈ Ω, (V j y : EReal) ≤ w.val y + (ε : EReal)) ∧
      (∀ y ∈ Ω, y ∈ tsupport (ψ j) → (a : EReal) < w.val y + (ε : EReal)))) ∧
      (∀ (q R : ℝ) (hq : 0 < q) (hR : 0 < R),
        let s := q ^ (2-p.val) * R ^ p.val
        ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
          K ⊆ closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) →
        ∀ (a : ℝ) (ha : 0 < a),
        ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s,
        let cd : PParabolic.CapacityDatum n :=
          { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
            radius_pos := by
              have _hLpos : 0 < L := by linarith
              positivity
            bottom_lt_top := by
              have hspos : 0 < s := by dsimp [s]; positivity
              linarith
            height_pos := ha,
            isCompact := hK, subset := hKQ }
        Cstar * (q*R^n) < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
        (∀ x ∈ PParabolic.euclideanBall (r*R), ∀ t ∈ Icc (t₀*s) (t₁*s),
          d*q ≤ (PParabolic.balayage p cd.radius cd.bottom (PParabolic.Capacity.obstacle cd) (x,t)).toReal) ∧
        (2 < p.val → ∀ x ∈ PParabolic.euclideanBall (L*R), ∀ t ∈ Icc (-s) (s/2),
          q ≤ (PParabolic.balayage p cd.radius cd.bottom (PParabolic.Capacity.obstacle cd) (x,t)).toReal) ∧
        (p.val < 2 → ∃ η c₁ : ℝ, 0 < η ∧ η < 1/4 ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
          ∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-η*s) (η*s),
            (c₁/2)*q ≤ (PParabolic.balayage p cd.radius cd.bottom (PParabolic.Capacity.obstacle cd) (x,t)).toReal)) := by
  classical
  obtain ⟨L,Cmass,Cstar,r,t₀,t₁,d,hL,hCmass,hstar,hr,hrR,ht₀,ht₀₁,hd,hdeg,hsing,hsource⟩ :=
    Wiener.Reception.reception_outer_limit_normalized_source n hn p hp
  refine ⟨L,Cmass,Cstar,r,t₀,t₁,d,hL,hCmass,hstar,hr,hrR,ht₀,ht₀₁,hd,hdeg,hsing,?_,?_⟩
  · intro K hK hKsource a ha
    obtain ⟨hKQ,F,ψ,V,H,μ,μK,hdata⟩ := hsource K hK hKsource a ha
    have hold := hdata
    rcases hdata with ⟨hF,hFa,_hFi,hFnear,hψ,_hψa,_hVc,hVm,_hVbounds,_hVweak,_hWbounds,_hWtendsto,hVs,hVmin,_hOr,hQr,
      _hμreg,_hμrep,hμsupp,_hVa,hraw,hWae,_hKloc,_hKreg,_hKsupp,_hKcanon,
      _hKall,_hKcap,_hweak,_hcc,_hMass,_hReal,_hreceiver,_hconclusion,_hcut,_hcont⟩
    refine ⟨hKQ,F,ψ,V,H,μ,μK,hold,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5) := ⟨hz.1,hz.2.1⟩
      exact (hraw z hzΩ).trans (Wiener.Reception.reception_finite_reduction_indicator_source hn p hp
        (8*L) (-5) ((0:ℝ)+1) a ha.le K hK hKQ z hz).symm
    · have hQΩ : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (8*L)) (-5) ((0:ℝ)+1) ⊆
          PParabolic.Analysis.Comparison.continuationCylinder (n := n) (8*L) (-5) := fun _ hz => ⟨hz.1,hz.2.1⟩
      exact ae_mono (Measure.restrict_mono hQΩ le_rfl) hWae
    · let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)
      have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo
      have hb (z : PParabolic.Space n × ℝ) (_hz : z ∈ Q) :
          0 ≤ K.indicator (fun _ => a) z ∧ K.indicator (fun _ => a) z ≤ a := by
        by_cases hzK : z ∈ K <;> simp [hzK,ha.le]
      have hsource := PParabolic.Boundary.Internal.Reception.compact_indicator_raw_reduction_eq_balayage_ae_source hn p hp Q hQ a ha.le K
      have hbridge := PParabolic.Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
        p Q hQ a ha.le (K.indicator (fun _ => a)) hb
      filter_upwards [hsource, ae_restrict_mem hQ.measurableSet] with z hz hzQ
      have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5) := ⟨hzQ.1,hzQ.2.1⟩
      have hfinite := Wiener.Reception.reception_finite_reduction_indicator_source hn p hp
        (8*L) (-5) ((0:ℝ)+1) a ha.le K hK hKQ z hzQ
      exact ((hraw z hzΩ).trans hfinite.symm).trans (hz.trans (hbridge z hzQ))
    · intro j z hz
      exact image_eq_zero_of_notMem_tsupport hz
    · intro w ε hε j z hz hzs
      exact ⟨image_eq_zero_of_notMem_tsupport hzs,
        add_nonneg (w.property.2 z hz).1 (EReal.coe_nonneg.mpr hε.le)⟩
    · intro j z hz
      exact hFa (Nat.zero_le j) ((hψ j).2.2.1 (hμsupp j hz))
    · intro z hz
      have hzF : z ∈ F 0 := interior_subset ((hF 0).2.2 hz)
      have hzB := interior_subset ((hF 0).2.1 hzF)
      change PParabolic.spatialLength z.1 ≤ (9/8:ℝ) ∧ z.2 ∈ Icc (-33/8:ℝ) (-15/8) at hzB
      have ht : (-1:ℝ) ≤ t₀ := by
        rcases hp with ⟨_,hp2⟩ | hp2
        · obtain ⟨_,_,η,c₁,_hη,hη4,_hc₁,_hc₁one,ht0,_ht1,_hd⟩ := hsing hp2
          linarith
        · obtain ⟨_,ht0,_ht1,_hd⟩ := hdeg hp2
          linarith
      linarith [hzB.2.2]
    · intro j
      refine ⟨hVs j, ?_⟩
      intro z hz
      refine ⟨EReal.coe_nonneg.mpr (hVm j z hz).1, ?_⟩
      by_cases hzK : z ∈ K
      · have hψK := (hψ j).2.2.2.2 z hzK
        simp only [Set.indicator_of_mem hzK]
        exact EReal.coe_le_coe_iff.mpr (hψK ▸ (hVm j z hz).2)
      · simpa only [Set.indicator_of_notMem hzK, EReal.coe_zero] using
          EReal.coe_nonneg.mpr (hVm j z hz).1
    · intro z hz
      exact ⟨(hraw z hz).ge, (hraw z hz).le⟩
    · intro w ε hε z hz
      have hw : PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5))
          (K.indicator (fun _ => a)) z ≤ w.val z := by
        change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5))
          (K.indicator (fun _ => a)), v.val z) ≤ w.val z
        exact iInf_le (fun v => v.val z) w
      have hwε : w.val z ≤ w.val z + (ε : EReal) :=
        le_add_of_nonneg_right (EReal.coe_nonneg.mpr hε.le)
      rw [hraw z hz]
      exact ⟨hw,hw.trans hwε⟩
    · intro j
      have hQΩ : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (8*L)) (-5) ((0:ℝ)+1) ⊆
          PParabolic.Analysis.Comparison.continuationCylinder (n := n) (8*L) (-5) := fun _ hz => ⟨hz.1,hz.2.1⟩
      refine ⟨Wiener.Reception.superparabolic_restrict_open_source (hVs j)
        ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo) hQΩ, ?_⟩
      intro z hz
      have hzΩ := hQΩ hz
      refine ⟨EReal.coe_nonneg.mpr (hVm j z hzΩ).1, ?_⟩
      by_cases hzK : z ∈ K
      · have hψK := (hψ j).2.2.2.2 z hzK
        simp only [Set.indicator_of_mem hzK]
        exact EReal.coe_le_coe_iff.mpr (hψK ▸ (hVm j z hzΩ).2)
      · simpa only [Set.indicator_of_notMem hzK, EReal.coe_zero] using
          EReal.coe_nonneg.mpr (hVm j z hzΩ).1
    · intro w ε hε j z hz hzs
      exact ⟨image_eq_zero_of_notMem_tsupport hzs,
        add_nonneg (w.property.2 z hz).1 (EReal.coe_nonneg.mpr hε.le)⟩
    · intro z hz
      have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5) := ⟨hz.1,hz.2.1⟩
      have heq := (hraw z hzΩ).trans (Wiener.Reception.reception_finite_reduction_indicator_source hn p hp
        (8*L) (-5) ((0:ℝ)+1) a ha.le K hK hKQ z hz).symm
      exact ⟨heq.ge,heq.le⟩
    · intro w ε hε z hz
      have hzΩ : z ∈ PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5) := ⟨hz.1,hz.2.1⟩
      have hfinite := Wiener.Reception.reception_finite_reduction_indicator_source hn p hp
        (8*L) (-5) ((0:ℝ)+1) a ha.le K hK hKQ z hz
      have hw : PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1))
          (K.indicator (fun _ => a)) z ≤ w.val z := by
        change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1))
          (K.indicator (fun _ => a)), v.val z) ≤ w.val z
        exact iInf_le (fun v => v.val z) w
      have hwε : w.val z ≤ w.val z + (ε : EReal) :=
        le_add_of_nonneg_right (EReal.coe_nonneg.mpr hε.le)
      rw [hraw z hzΩ, ← hfinite]
      exact ⟨hw,hw.trans hwε⟩
    · intro w ε hε
      let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1)
      let O : Set (PParabolic.Space n × ℝ) := Q ∩ {y | ((a - ε : ℝ) : EReal) < w.val y}
      have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo
      have hOopen : IsOpen O := by
        apply isOpen_iff_mem_nhds.mpr
        intro y hy
        have hsc := (lowerSemicontinuousWithinAt_iff.mp (w.property.1.1 y hy.1))
          ((a - ε : ℝ) : EReal) hy.2
        have hsc' : ∀ᶠ z in 𝓝 y, ((a - ε : ℝ) : EReal) < w.val z := by
          change ∀ᶠ z in 𝓝[Q] y, ((a - ε : ℝ) : EReal) < w.val z at hsc
          simpa only [hQ.nhdsWithin_eq hy.1] using hsc
        filter_upwards [hQ.mem_nhds hy.1, hsc'] with z hzQ hzw
        exact ⟨hzQ, hzw⟩
      have hKO : K ⊆ O := by
        intro y hy
        have hyQ : y ∈ Q := hKQ hy
        have hw := w.property.2 y hyQ
        have hobs : K.indicator (fun _ => a) y = a := by simp [hy]
        rw [hobs] at hw
        exact ⟨hyQ, (EReal.coe_lt_coe_iff.mpr (by linarith [hε])).trans_le hw.2⟩
      exact ⟨hOopen,hKO,hFnear O hOopen hKO⟩
    · intro w ε hε
      apply Wiener.Reception.reception_eventual_majorant_source p
        (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1))
        ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioo) K hKQ a ψ V
        (fun j y => (hψ j).2.2.2.1 y) ?_ ?_ w ε hε
      · intro O hO hKO
        filter_upwards [hFnear O hO hKO] with j hj
        exact ((hψ j).2.2.1).trans hj
      · intro j v hv z hz
        rw [← (hQr j z hz).1]
        change (⨅ u : PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1))
          (ψ j), u.val z) ≤ v z
        exact iInf_le_of_le ⟨v,hv⟩ le_rfl
    · intro w ε hε
      let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5)
      let O : Set (PParabolic.Space n × ℝ) := Ω ∩ {y | ((a - ε : ℝ) : EReal) < w.val y}
      have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioi
      have hOopen : IsOpen O := by
        apply isOpen_iff_mem_nhds.mpr
        intro y hy
        have hsc := (lowerSemicontinuousWithinAt_iff.mp (w.property.1.1 y hy.1))
          ((a - ε : ℝ) : EReal) hy.2
        have hsc' : ∀ᶠ z in 𝓝 y, ((a - ε : ℝ) : EReal) < w.val z := by
          change ∀ᶠ z in 𝓝[Ω] y, ((a - ε : ℝ) : EReal) < w.val z at hsc
          simpa only [hΩ.nhdsWithin_eq hy.1] using hsc
        filter_upwards [hΩ.mem_nhds hy.1, hsc'] with z hzΩ hzw
        exact ⟨hzΩ, hzw⟩
      have hKO : K ⊆ O := by
        intro y hy
        have hyΩ : y ∈ Ω := ⟨(hKQ hy).1,(hKQ hy).2.1⟩
        have hw := w.property.2 y hyΩ
        have hobs : K.indicator (fun _ => a) y = a := by simp [hy]
        rw [hobs] at hw
        exact ⟨hyΩ, (EReal.coe_lt_coe_iff.mpr (by linarith [hε])).trans_le hw.2⟩
      exact ⟨hOopen,hKO,hFnear O hOopen hKO⟩
    · intro w ε hε
      apply Wiener.Reception.reception_eventual_majorant_source p (PParabolic.Analysis.Comparison.continuationCylinder (8*L) (-5))
        ((PParabolic.Analysis.isOpen_euclideanBall (8*L)).prod isOpen_Ioi) K (fun _ hz => ⟨(hKQ hz).1,(hKQ hz).2.1⟩)
        a ψ V (fun j y => (hψ j).2.2.2.1 y) ?_ hVmin w ε hε
      intro O hO hKO
      filter_upwards [hFnear O hO hKO] with j hj
      exact ((hψ j).2.2.1).trans hj
  have hNorm : ∀ (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K),
      K ⊆ closure (PParabolic.euclideanBall 1 ×ˢ Ioo (-4:ℝ) (-2)) →
      ∀ (a : ℝ) (ha : 0 < a),
      ∃ hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L)) (-5) ((0:ℝ)+1),
      let cd : PParabolic.CapacityDatum n :=
        { radius := 8*L, bottom := -5, top := ((0:ℝ)+1), height := a, compactSet := K,
          radius_pos := by nlinarith [hL], bottom_lt_top := by norm_num, height_pos := ha,
          isCompact := hK, subset := hKQ }
      Cstar < (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp cd).toReal →
      ∀ x ∈ PParabolic.euclideanBall r, ∀ t ∈ Icc t₀ t₁,
        d ≤ (PParabolic.balayage p (8*L) (-5) (K.indicator (fun _ => a)) (x,t)).toReal := by
    intro K hK hKsource a ha
    obtain ⟨hKQ,F,ψ,V,H,μ,μK,hdata⟩ := hsource K hK hKsource a ha
    rcases hdata with ⟨_hF,_hFa,_hFi,_hFn,_hψ,_hψa,_hVc,_hVm,_hVbounds,_hVweak,_hWbounds,_hWtendsto,_hVs,_hVmin,_hOr,_hQr,
      _hμreg,_hμrep,_hμsupp,_hVa,_hraw,_hWae,_hKloc,_hKreg,_hKsupp,_hKcanon,
      _hKall,_hKcap,_hweak,_hcc,_hMass,_hReal,_hreceiver,hconclusion,_hcut,_hcont⟩
    refine ⟨hKQ,?_⟩
    dsimp only
    intro hM x hx t ht
    exact (hconclusion hM).2.2.2.2 x hx t ht
  intro q R hq hR
  dsimp only
  intro K hK hKsource a ha
  let s : ℝ := q ^ (2-p.val) * R ^ p.val
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hR _)
  have hspace : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosed : IsClosed ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc (-4*s) (-2*s)) :=
    (isClosed_le hspace continuous_const).prod isClosed_Icc
  have hclosure : closure (PParabolic.euclideanBall R ×ˢ Ioo (-4*s) (-2*s)) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc (-4*s) (-2*s) := by
    apply closure_minimal ?_ hclosed
    intro z hz
    change PParabolic.spatialLength z.1 < R ∧ z.2 ∈ Ioo (-4*s) (-2*s) at hz
    exact ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩
  have hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8*L*R)) (-5*s) s := by
    intro z hz
    have hh := hclosure (hKsource hz)
    change PParabolic.spatialLength z.1 ≤ R ∧ z.2 ∈ Icc (-4*s) (-2*s) at hh
    change PParabolic.spatialLength z.1 < 8*L*R ∧ -5*s < z.2 ∧ z.2 < s
    exact ⟨lt_of_le_of_lt hh.1 (by nlinarith [hL,hR]), by linarith [hh.2.1,hs], by linarith [hh.2.2,hs]⟩
  refine ⟨hKQ,?_⟩
  let cd : PParabolic.CapacityDatum n :=
    { radius := 8*L*R, bottom := -5*s, top := s, height := a, compactSet := K,
      radius_pos := by positivity, bottom_lt_top := by linarith [hs], height_pos := ha,
      isCompact := hK, subset := hKQ }
  intro hM
  have hscaled := Wiener.Reception.reception_unscale_from_normalized hn p hp L Cstar r t₀ t₁ d hL hrR ht₀ hNorm
    q R hq hR cd rfl rfl rfl hKsource hM
  refine ⟨hscaled,?_,?_⟩
  · intro hp2 x hx t ht
    obtain ⟨hr',ht0,ht1,hd'⟩ := hdeg hp2
    have hx' : x ∈ PParabolic.euclideanBall (r*R) := by simpa [hr'] using hx
    have ht' : t ∈ Icc (t₀*s) (t₁*s) := by
      rw [ht0,ht1]
      exact ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
    have hh := hscaled x hx' t ht'
    simpa [hd',cd,s] using hh
  · intro hp2
    obtain ⟨_hL8,hr',η,c₁,hη,hη4,hc₁,hc₁one,ht0,ht1,hd'⟩ := hsing hp2
    refine ⟨η,c₁,hη,hη4,hc₁,hc₁one,?_⟩
    intro x hx t ht
    have hx' : x ∈ PParabolic.euclideanBall (r*R) := by simpa [hr'] using hx
    have ht' : t ∈ Icc (t₀*s) (t₁*s) := by simpa [ht0,ht1] using ht
    have hh := hscaled x hx' t ht'
    simpa [hd',cd,s] using hh
end Wiener.Reception
end
