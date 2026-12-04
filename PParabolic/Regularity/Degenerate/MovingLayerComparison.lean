/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MovingBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
public import PParabolic.Regularity.Degenerate.SourceEnergyData
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
public import PParabolic.Regularity.Singular.PlateauBarrier
public import PParabolic.Analysis.PositivePartEnergy
import PParabolic.Regularity.Singular.Lower.Exponent
import PParabolic.Regularity.Singular.Comparison.Nested
import PParabolic.Equation.Replacement.Order.BoundaryNorm
import PParabolic.Equation.Weak.Testing.NonlinearTests
import PParabolic.Equation.Weak.TruncatedEnergyOpen
import PParabolic.Equation.Evolution.TruncationDissipativity
import PParabolic.Equation.Weak.Trace.Coherence
import PParabolic.Regularity.Singular.Reception.Estimate
import PParabolic.Regularity.Degenerate.Cold.PlateauPersistenceComposition
import PParabolic.Regularity.Upper.Energy.Dirichlet
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Regularity.Comparison.RawResidualComparison
import PParabolic.Regularity.Singular.OscillationExhaustion
import PParabolic.Regularity.Singular.Mass.Restart
import PParabolic.Regularity.Singular.Lower.RawOrder
public import PParabolic.Regularity.Plateau.EnergyPaths
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Regularity.Singular.Extinction.BarrierEquation
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Regularity.Singular.Lower.BallBoundary
import PParabolic.Equation.ExplicitSolutions.BottomPowerCalculus
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.DirichletComparison
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.PlateauPath
end Wiener.LocalEnergy.PlateauPath

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open Wiener.BoundaryTrace
open scoped Topology ENNReal
namespace Wiener.LocalEnergy

namespace PlateauPath

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.PlateauPath.plateau_source_representative_on_ball
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R b s S : ℝ) (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
      0 ≤ v y ∧ v y ≤ M)
    (henergy : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G)
    (htrace : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v)
    (r : ℝ) (hr : 0 < r) (hrR : r < R) (c : ℝ) (hsc : s < c) (hcS : c < S) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      V =ᵐ[volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo s c)] v ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall r ×ˢ Ioo s c) V G ∧
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp (PParabolic.euclideanBall r) s c V G ∧
      (∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ PParabolic.euclideanBall r →
        ∀ t ∈ Ico s c, MemLp (fun x => V (x,t)) 2 (volume.restrict E) ∧
          Tendsto (fun τ => eLpNorm (fun x => V (x,τ)-V (x,t)) 2
            (volume.restrict E)) (𝓝[Ico s c] t) (𝓝 0)) ∧
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo s c),
        0 ≤ V y ∧ V y ≤ M) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < r →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall ρ), b ≤ V (x,s)) ∧
      ∃ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall r) s c, ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime s c,
        (fun x => V (x,τ.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)] (Q τ : PParabolic.Space n → ℝ) := by
  have hsub : PParabolic.euclideanBall (n := n) r ×ˢ Ioo s c ⊆ PParabolic.euclideanBall R ×ˢ Ioo s S :=
    fun y hy => ⟨hy.1.trans hrR,hy.2.1,hy.2.2.trans hcS⟩
  have hrraw := PParabolic.IsWeakSupersolutionWith.restrict_open hraw hsub
    ((PParabolic.Analysis.isOpen_euclideanBall r).prod isOpen_Ioo)
  obtain ⟨P,z,d,he,hPr,hG⟩ := henergy.fullEnergyWitness hp r hr hrR c hsc hcS
  have hvm : AEStronglyMeasurable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hrraw.1.1
  obtain ⟨V,_hVm,hVv,hVP⟩ := PParabolic.Regularity.Internal.LocalEnergy.exists_shared_hpath_representative hsc P v hvm hPr
  rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict] at hVv
  refine ⟨V,hVv,PParabolic.Regularity.Internal.LocalEnergy.raw_supersolution_congr_value hrraw hVv.symm,?_,?_,?_,?_,?_⟩
  · apply PParabolic.Regularity.Internal.LocalEnergy.localSourceEnergyPaths_of_fullEnergyWitness he subset_rfl le_rfl le_rfl V G
    filter_upwards [hG] with t ht
    exact ⟨hVP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),ht.symm⟩
  · exact PParabolic.Regularity.Internal.LocalEnergy.localL2Path_of_shared_hpath P V subset_rfl le_rfl le_rfl (fun t => (hVP t).symm)
  · obtain ⟨M,hM⟩ := hbounded
    refine ⟨M,?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hM,hVv] with y hy hvy
    rw [hvy]
    exact hy
  · have hfilter : PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s c ≤ PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S :=
      inf_le_inf (nhdsWithin_mono s (fun t ht => ⟨ht.1,ht.2.trans hcS⟩)) le_rfl
    have hi := PParabolic.Regularity.Internal.LocalEnergy.initial_order_of_shared_path_deficit (PParabolic.Analysis.isBounded_euclideanBall r) hsc P v hPr
      ((htrace.initialTrace r hr hrR).mono_left hfilter)
    have hbottom : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), b ≤ V (x,s) := by
      filter_upwards [hi,hVP (PParabolic.FunctionSpaces.Evolution.initialTime hsc)] with x hx hvx
      change V (x,s) = (P (PParabolic.FunctionSpaces.Evolution.initialTime hsc)) x at hvx
      rw [hvx]
      exact hx
    intro ρ _hρ hρr
    exact ae_mono (Measure.restrict_mono (fun x hx => hx.trans hρr) le_rfl) hbottom
  · exact ⟨P, hVP⟩

open Wiener.LocalEnergy.Degenerate

private theorem plateau_full_restrictHorizon
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a c T : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D a T} {z : PParabolic.FunctionSpaces.Evolution.Time a T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time a T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d) (hcT : c ≤ T) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (P.restrictHorizon hcT)
      (fun t => z (PParabolic.Existence.Evolution.horizonTimeInclusion hcT t))
      (fun t => d (PParabolic.Existence.Evolution.horizonTimeInclusion hcT t)) := by
  refine ⟨PParabolic.Existence.Internal.Evolution.memLp_horizonTimeInclusion hcT he.1,
    PParabolic.Existence.Internal.Evolution.memLp_horizonTimeInclusion hcT he.2.1,
    (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion hcT).ae he.2.2.1,?_⟩
  exact PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.restrictHorizon
    (he.2.1.integrable p.dual.q_one_lt.le) he.2.2.2 hcT

private theorem plateau_layer_comparison_data (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b R s : ℝ), 0 < b → 0 < R →
      let L := s+(R/2)^p.val/(K*b^(p.val-2))
      let F := fun y : PParabolic.Space n × ℝ =>
        b*(max (1-((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) 0)^((p.val-1)/(p.val-2))
      ∃ B : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s L)
          B (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B) ∧
        (∀ a c, s < a → a < c → c ≤ L →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (n := n) R) a c B (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B)) ∧
        (∀ a c, s < a → a < c → c ≤ L →
          ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) a c)
            (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
            (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)),
            PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d ∧
            ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
              (P τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => B (x,τ.val)) ∧
        ContinuousOn B (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Ioc s L) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall (n := n) R), ∀ t ∈ Ioc s L, B (x,t) = b) ∧
        (∀ x ∈ PParabolic.euclideanBall (n := n) R, ∀ t ∈ Ioc s L, 0 ≤ B (x,t)) ∧
        (∀ t ∈ Ioc s L, ∀ x : PParabolic.Space n,
          PParabolic.spatialLength x ≤ R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t → B (x,t) = 0) ∧
        (∀ y : PParabolic.Space n × ℝ, PParabolic.spatialLength y.1 ≤ R → y.2 ∈ Ioc s L → B y = F y) := by
  obtain ⟨K,_C,hK,_hC,_hscalar,hbuild⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_plateau_boundary_layer n hn p hp
  refine ⟨K,hK,?_⟩
  intro b R s hb hR
  let L := s+(R/2)^p.val/(K*b^(p.val-2))
  obtain ⟨_hlife,hlife,B,hagree,hraw,hbd,_hinitial,hzero,_hann,_hfront,hpaths⟩ :=
    hbuild b R s hb hR
  let F := fun y : PParabolic.Space n × ℝ =>
    b*(max (1-((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) 0)^((p.val-1)/(p.val-2))
  have hgamma : 0 < (p.val-1)/(p.val-2) :=
    div_pos (by linarith only [hp]) (sub_pos.mpr hp)
  have hBF : ∀ y : PParabolic.Space n × ℝ, PParabolic.spatialLength y.1 ≤ R →
      y.2 ∈ Ioc s L → B y = F y := by
    intro y hyr hyt
    have hw := (hlife y.2 hyt.1).mpr hyt.2
    let yy : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerDomain (n := n) p.val K b s R :=
      ⟨y,hp,hK,hb,hR,hyr,hyt.1,hw⟩
    have he := hagree yy
    change B y = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer p.val K b s R yy at he
    rw [he]
    unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer
    split_ifs with ha
    · exact (congrArg (fun r : ℝ => b*r)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_active (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hyt.1)
          (sub_nonneg.mpr hyr) (by linarith only [ha]))).symm
    · dsimp only [F]
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero hgamma (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hyt.1)
        (by linarith only [le_of_not_gt ha]),mul_zero]
  have hclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ {x | PParabolic.spatialLength x ≤ R} := by
    apply closure_minimal (fun x hx => (show PParabolic.spatialLength x < R from hx).le)
    have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact isClosed_le hlen continuous_const
  have hFC : ∀ y : PParabolic.Space n × ℝ, y.2 ∈ Ioc s L → ContDiffAt ℝ 1 F y := by
    intro y hy
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_layer_formula hp hK hb hy.1
      (by linarith only [(hlife y.2 hy.1).mpr hy.2,hR]) y.1
  have hBC : ContinuousOn B (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Ioc s L) := by
    apply (show ContinuousOn F (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Ioc s L) from
      fun y hy => (hFC y hy.2).continuousAt.continuousWithinAt).congr
    intro y hy
    exact hBF y (hclosure hy.1) hy.2
  refine ⟨B,hraw,?_,?_,hBC,?_,?_,hzero,hBF⟩
  · intro a c hsa hac hcL
    let U : Set (PParabolic.Space n × ℝ) :=
      {y | s < y.2 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < R}
    have hwcont : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).rpow_const
        (fun _ => Or.inr (one_div_pos.mpr p.pos).le)
    have hU : IsOpen U :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (hwcont.comp continuous_snd) continuous_const)
    have hFE := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasEnergyOnOpen p U hU F
      (fun y hy => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_layer_formula hp hK hb hy.1 hy.2 y.1)
    have hsub : closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc a c ⊆ U := by
      intro y hy
      have hst : s < y.2 := hsa.trans_le hy.2.1
      exact ⟨hst,by linarith only [(hlife y.2 hst).mpr (hy.2.2.trans hcL),hR]⟩
    have he := hFE.2.2 (PParabolic.euclideanBall (n := n) R) (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R).isCompact_closure a c hac hsub
    have hm : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) a c,
        y ∈ PParabolic.euclideanBall R ×ˢ Ioo a c := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      exact ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo).measurableSet
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := he))
    · filter_upwards [hm] with y hy
      exact (hBF y hy.1.le ⟨hsa.trans hy.2.1,hy.2.2.le.trans hcL⟩).symm
    · filter_upwards [hm] with y hy
      have hopen : IsOpen (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s L) :=
        (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
      have heq : B =ᶠ[𝓝 y] F := by
        filter_upwards [hopen.mem_nhds
          (show y ∈ PParabolic.euclideanBall (n := n) R ×ˢ Ioo s L from
            ⟨hy.1,hsa.trans hy.2.1,hy.2.2.trans_le hcL⟩)] with z hz
        exact hBF z hz.1.le ⟨hz.2.1,hz.2.2.le⟩
      unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      rw [heq.fderiv_eq]
  · intro a c hsa hac hcL
    have haL : a < L := hac.trans_le hcL
    obtain ⟨P,hP,z,d,he⟩ := hpaths a hsa haL
    exact ⟨P.restrictHorizon hcL,fun τ => z (PParabolic.Existence.Evolution.horizonTimeInclusion hcL τ),
      fun τ => d (PParabolic.Existence.Evolution.horizonTimeInclusion hcL τ),plateau_full_restrictHorizon he hcL,
      fun τ => hP (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hcL τ)⟩
  · intro x hx t ht
    have hxr : PParabolic.spatialLength x = R := by
      rw [(PParabolic.Analysis.isOpen_euclideanBall (n := n) R).frontier_eq] at hx
      exact le_antisymm (hclosure hx.1) (le_of_not_gt hx.2)
    exact hbd t ht x hxr
  · intro x hx t ht
    rw [hBF (x,t) hx.le ht]
    exact mul_nonneg hb.le (Real.rpow_nonneg (le_max_right _ _) _)

private theorem plateau_lateral_cutoff {n : ℕ} (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (a c b k : ℝ)
    (B : PParabolic.Space n × ℝ → ℝ) (hB : ContinuousOn B (closure D ×ˢ Icc a c))
    (hbd : ∀ x ∈ frontier D, ∀ t ∈ Icc a c, B (x,t) = b) (hk : k < b) :
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ D ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ x ∈ D, ∀ t ∈ Icc a c, B (x,t) ≤ k → χ x = 1 := by
  let C := closure D ×ˢ Icc a c
  let K := C ∩ B ⁻¹' Iic k
  have hC : IsCompact C := hb.isCompact_closure.prod isCompact_Icc
  have hK : IsCompact K := hC.of_isClosed_subset
    (hB.preimage_isClosed_of_isClosed hC.isClosed isClosed_Iic) inter_subset_left
  have hKD : Prod.fst '' K ⊆ D := by
    rintro x ⟨y,hy,rfl⟩
    by_contra hx
    have hfront : y.1 ∈ frontier D := by
      rw [ho.frontier_eq]
      exact ⟨hy.1.1,hx⟩
    have he := hbd y.1 hfront y.2 hy.1.2
    have hh : B y ≤ k := hy.2
    rw [show y = (y.1,y.2) from rfl,he] at hh
    exact (not_le_of_gt hk) hh
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (hK.image continuous_fst) ho hKD
  refine ⟨χ,hχ,hcχ,hsχ,hχ01,?_⟩
  intro x hx t ht hhigh
  exact subset_of_mem_nhdsSet hχone ⟨(x,t),⟨⟨subset_closure hx,ht⟩,hhigh⟩,rfl⟩

private theorem plateau_constant_class {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) (k : ℝ) :
    ∃ C : PParabolic.Sobolev p ho,
      ((C.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => k) ∧
      ((C.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0) := by
  obtain ⟨χ,hχ,hcχ,_hs,_hr,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    hb.isCompact_closure isOpen_univ (subset_univ (closure D))
  let φ := fun x => k*χ x
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.mul hχ
  have hcφ : HasCompactSupport φ := hcχ.mul_left
  let C := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p ho φ hφ hcφ
  refine ⟨C,?_,?_⟩
  · filter_upwards [(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p ho φ hφ hcφ).1,
      ae_restrict_mem ho.measurableSet] with x hx hxD
    exact hx.trans (by rw [show φ x = k*χ x from rfl,
      subset_of_mem_nhdsSet hχone (subset_closure hxD),mul_one])
  · filter_upwards [(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p ho φ hφ hcφ).2,
      ae_restrict_mem ho.measurableSet] with x hx hxD
    rw [hx]
    have he : φ =ᶠ[𝓝 x] (fun _ => k) := by
      filter_upwards [eventually_nhdsSet_iff_forall.mp hχone x (subset_closure hxD)] with y hy
      change k*χ y = k
      rw [hy,mul_one]
    apply PiLp.ext
    intro i
    change fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
    rw [he.fderiv_eq,fderiv_const_apply,zero_apply]
private theorem plateau_full_gradient_identification
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a c : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D a c} {z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G)
    (hPr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => G (x,t.val) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hgrad := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hE.weakGradient
  have hmem := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp)
  filter_upwards [he.2.2.1,hPr,hgrad,hmem] with t ht hPt hwt hmt
  have hval : ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val) :=
    ht.trans hPt
  have hw := (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hwt) hval.symm (fun _ => EventuallyEq.rfl))
  have heq := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p ho
    (fun i => (Lp.memLp (z t).val.snd).eval_piLp i)
    (fun i => hmt.eval_piLp i) (z t).property hw
  filter_upwards [Filter.eventually_all.mpr heq] with x hx
  exact PiLp.ext (fun i => hx i)

/-- Comparison with a moving supersolution whose lateral value is the plateau.
Only the original full-energy paths enter the temporal chain. -/
private theorem plateau_barrier_order
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {s c b : ℝ} (hsc : s < c)
    (B V : PParabolic.Space n × ℝ → ℝ) (GB GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hrawB : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s c) B GB)
    (hrawV : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s c) V GV)
    (hEB : ∀ a, s < a → a < c → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c B GB)
    (hEV : ∀ a, s < a → a < c → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V GV)
    (hpathsB : ∀ a, s < a → a < c →
      ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
        (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d ∧
        ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
          (P τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B (x,τ.val))
    (hpathsV : ∀ a, s < a → a < c →
      ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
        (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d ∧
        ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          (P.interior τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,τ.val))
    (hBC : ContinuousOn B (closure D ×ˢ Ioc s c))
    (hbd : ∀ x ∈ frontier D, ∀ τ ∈ Ioc s c, B (x,τ) = b)
    (hBpos : ∀ x ∈ D, ∀ τ ∈ Ioc s c, 0 ≤ B (x,τ))
    (hVpos : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c, 0 ≤ V y)
    (Q : PParabolic.FunctionSpaces.Evolution.HPath D s c)
    (hQ : ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime s c,
      (Q τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,τ.val))
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, b ≤ V (x,s)) :
    ∀ t ∈ Ioc s c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, b-B (x,t) ≤ V (x,t) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  intro t ht
  have hdelta : ∀ δ : ℝ, 0 < δ → ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      b-δ ≤ B (x,t)+V (x,t) := by
    intro δ hδ
    let k := b-δ
    let q : PParabolic.FunctionSpaces.ValueLp D := -(Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) k)
    have hq : (q : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => -k := by
      filter_upwards [Lp.coeFn_neg (Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) k),
        Lp.coeFn_const 2 (PParabolic.FunctionSpaces.spatialMeasure D) k] with x hx hc
      simp only [Pi.neg_apply, Function.const_apply] at hx hc
      exact hx.trans (congrArg Neg.neg hc)
    obtain ⟨C,hCv,hCg⟩ := plateau_constant_class p ho hb k
    let a0 := (s+t)/2
    have ha0 : s < a0 := by dsimp only [a0]; linarith only [ht.1]
    have ha0t : a0 < t := by dsimp only [a0]; linarith only [ht.1]
    have ha0c : a0 < c := ha0t.trans_le ht.2
    obtain ⟨P0,_z0,_d0,_he0,hP0⟩ := hpathsB a0 ha0 ha0c
    let tt : PParabolic.FunctionSpaces.Evolution.ClosedTime a0 c := ⟨t,ha0t.le,ht.2⟩
    let tq : PParabolic.FunctionSpaces.Evolution.ClosedTime s c := ⟨t,ht.1.le,ht.2⟩
    let E := PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-P0 tt-Q tq) q
    have hbound : ∀ a (ha : s < a) (hat : a < t),
        E ≤ (1/2 : ℝ)*‖Q ⟨a,ha.le,(hat.trans_le ht.2).le⟩-Q (PParabolic.FunctionSpaces.Evolution.initialTime hsc)‖^2 := by
      intro a ha hat
      have hac : a < c := hat.trans_le ht.2
      obtain ⟨P,zB,dB,heB,hP⟩ := hpathsB a ha hac
      obtain ⟨PV,zV,dV,heV,hPV⟩ := hpathsV a ha hac
      have hPVall : ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
          (PV τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,τ.val) := by
        have heq : PV = PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath Q ha.le le_rfl := by
          apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw hac PV _ hPV
          exact Eventually.of_forall fun τ => hQ ⟨τ.val,ha.le.trans τ.property.1.le,τ.property.2.le⟩
        intro τ
        rw [heq]
        exact hQ ⟨τ.val,ha.le.trans τ.property.1,τ.property.2⟩
      have hPB : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          (P.interior τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B (x,τ.val) :=
        Eventually.of_forall fun τ => hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
      have hGB := plateau_full_gradient_identification heB (hEB a ha hac) hPB
      have hGV := plateau_full_gradient_identification heV (hEV a ha hac) hPV
      let Z := fun τ => C-zB τ-zV τ
      have hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
        ((memLp_const C).sub heB.1).sub heV.1
      have hZv : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          ((Z τ).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => ((-P-PV).interior τ-q) x := by
        filter_upwards [heB.2.2.1,heV.2.2.1] with τ hzb hzv
        filter_upwards [hCv,hzb,hzv,hq,
          Lp.coeFn_sub (C-zB τ).val.fst (zV τ).val.fst,
          Lp.coeFn_sub C.val.fst (zB τ).val.fst,
          Lp.coeFn_sub ((-P-PV).interior τ) q,
          Lp.coeFn_sub (-P.interior τ) (PV.interior τ),
          Lp.coeFn_neg (P.interior τ)] with x hcx hbx hvx hqx hs1 hs2 hs3 hs4 hn
        change (Z τ).val.fst x = (C-zB τ).val.fst x-(zV τ).val.fst x at hs1
        change (C-zB τ).val.fst x = C.val.fst x-(zB τ).val.fst x at hs2
        have hinter : (-P-PV).interior τ = -P.interior τ-PV.interior τ := by
          simp only [PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.sub_apply, ContinuousMap.neg_apply]
        rw [hinter] at hs3
        simp only [Pi.sub_apply, Pi.neg_apply] at hs3 hs4 hn
        rw [hinter,hs1,hs2,hcx,hbx,hvx,hs3,hs4,hn,hqx]
        ring
      have hZg : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          ((Z τ).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => -(zB τ).val.snd x-(zV τ).val.snd x := by
        apply Eventually.of_forall
        intro τ
        filter_upwards [hCg,Lp.coeFn_sub (C-zB τ).val.snd (zV τ).val.snd,
          Lp.coeFn_sub C.val.snd (zB τ).val.snd] with x hcx hs1 hs2
        change (Z τ).val.snd x = (C-zB τ).val.snd x-(zV τ).val.snd x at hs1
        change (C-zB τ).val.snd x = C.val.snd x-(zB τ).val.snd x at hs2
        rw [hs1,hs2,hcx,zero_sub]
      obtain ⟨χ,hχ,hcχ,hsχ,_hχ01,hone⟩ := plateau_lateral_cutoff D ho hb a c b k B
        (hBC.mono (prod_mono subset_rfl (fun τ hτ => ⟨ha.trans_le hτ.1,hτ.2⟩)))
        (fun x hx τ hτ => hbd x hx τ ⟨ha.trans_le hτ.1,hτ.2⟩)
        (by dsimp only [k]; linarith only [hδ])
      have hposV : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,τ.val) :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
          (hVpos.filter_mono (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono subset_rfl
            (fun τ hτ => ⟨ha.trans hτ.1,hτ.2⟩)))))
      have hχone : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 < (Z τ).val.fst x → χ x = 1 := by
        filter_upwards [hZv,hPB,hPV,hposV] with τ hz hbτ hvτ hnonneg
        filter_upwards [hz,hbτ,hvτ,hnonneg,ae_restrict_mem ho.measurableSet,
          Lp.coeFn_sub ((-P-PV).interior τ) q,
          Lp.coeFn_sub (-P.interior τ) (PV.interior τ),
          Lp.coeFn_neg (P.interior τ),hq] with x hzx hbtx hvtx hx0 hxD hs1 hs2 hn hqx
        intro hhigh
        apply hone x hxD τ.val ⟨τ.property.1.le,τ.property.2.le⟩
        have hinter : (-P-PV).interior τ = -P.interior τ-PV.interior τ := by
          simp only [PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.sub_apply, ContinuousMap.neg_apply]
        rw [hinter] at hs1
        simp only [Pi.sub_apply, Pi.neg_apply] at hs1 hs2 hn
        rw [hzx,hinter,hs1,hs2,hn,hqx,hbtx,hvtx] at hhigh
        linarith only [hhigh,hx0]
      have hrB := PParabolic.IsWeakSupersolutionWith.restrict_open hrawB
        (prod_mono subset_rfl (fun τ hτ => ⟨ha.trans hτ.1,hτ.2⟩)) (ho.prod isOpen_Ioo)
      have hrV := PParabolic.IsWeakSupersolutionWith.restrict_open hrawV
        (prod_mono subset_rfl (fun τ hτ => ⟨ha.trans hτ.1,hτ.2⟩)) (ho.prod isOpen_Ioo)
      have hmon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_sum_energy_antitone
        hp hac heB heV hrB hrV
        (hEB a ha hac) (hEV a ha hac) hPB hPV hGB hGV q Z hZ hZv hZg
        χ (hχ.of_le (by simp)) hcχ hsχ hχone (PParabolic.FunctionSpaces.Evolution.initialTime hac)
        ⟨t,hat.le,ht.2⟩ hat.le
      have hPt : P ⟨t,hat.le,ht.2⟩ = P0 tt :=
        Lp.ext ((hP ⟨t,hat.le,ht.2⟩).trans (hP0 tt).symm)
      have hPVt : PV ⟨t,hat.le,ht.2⟩ = Q tq :=
        Lp.ext ((hPVall ⟨t,hat.le,ht.2⟩).trans (hQ tq).symm)
      change PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-P ⟨t,hat.le,ht.2⟩-PV ⟨t,hat.le,ht.2⟩) q ≤ _ at hmon
      rw [hPt,hPVt] at hmon
      apply hmon.trans
      have hnorm : ‖Lp.posPart ((-P-PV) (PParabolic.FunctionSpaces.Evolution.initialTime hac)-q)‖ ≤
          ‖Q ⟨a,ha.le,hac.le⟩-Q (PParabolic.FunctionSpaces.Evolution.initialTime hsc)‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [Lp.coeFn_posPart ((-P-PV) (PParabolic.FunctionSpaces.Evolution.initialTime hac)-q),
          Lp.coeFn_sub ((-P-PV) (PParabolic.FunctionSpaces.Evolution.initialTime hac)) q,
          Lp.coeFn_sub (-P (PParabolic.FunctionSpaces.Evolution.initialTime hac)) (PV (PParabolic.FunctionSpaces.Evolution.initialTime hac)),
          Lp.coeFn_neg (P (PParabolic.FunctionSpaces.Evolution.initialTime hac)),hq,hP (PParabolic.FunctionSpaces.Evolution.initialTime hac),
          hPVall (PParabolic.FunctionSpaces.Evolution.initialTime hac), hQ ⟨a,ha.le,hac.le⟩,hQ (PParabolic.FunctionSpaces.Evolution.initialTime hsc),hi,
          Lp.coeFn_sub (Q ⟨a,ha.le,hac.le⟩) (Q (PParabolic.FunctionSpaces.Evolution.initialTime hsc)),
          ae_restrict_mem ho.measurableSet]
          with x hpos hs1 hs2 hn hqx hbax hvax hqax hqsx hix hdiff hxD
        have happ : (-P-PV) (PParabolic.FunctionSpaces.Evolution.initialTime hac) = -P (PParabolic.FunctionSpaces.Evolution.initialTime hac)-PV (PParabolic.FunctionSpaces.Evolution.initialTime hac) := by
          simp only [ContinuousMap.sub_apply, ContinuousMap.neg_apply]
        rw [happ] at hs1
        simp only [Pi.sub_apply, Pi.neg_apply] at hs1 hs2 hn hdiff
        rw [hpos,happ,hs1,hs2,hn,hqx,hbax,hvax,hdiff,hqax,hqsx,Real.norm_eq_abs,
          Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
        simp only [PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val]
        have hB0 := hBpos x hxD a ⟨ha,hac.le⟩
        apply max_le _ (abs_nonneg _)
        have hh : k-B (x,a)-V (x,a) ≤ V (x,s)-V (x,a) := by
          dsimp only [k]
          linarith only [hix,hB0,hδ]
        have habs : V (x,s)-V (x,a) ≤ |V (x,a)-V (x,s)| := by
          rw [← neg_sub]
          exact neg_le_abs _
        linarith only [hh,habs]
      change (1/2 : ℝ)*‖Lp.posPart ((-P-PV) (PParabolic.FunctionSpaces.Evolution.initialTime hac)-q)‖^2 ≤ _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by norm_num)
    let aj := fun j : ℕ => s+(t-s)/((j:ℝ)+2)
    have haj (j : ℕ) : s < aj j := by
      dsimp only [aj]
      exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr ht.1) (by positivity))
    have hajt (j : ℕ) : aj j < t := by
      dsimp only [aj]
      have hden : 1 < (j:ℝ)+2 := by linarith only [show (0:ℝ) ≤ (j:ℝ) from Nat.cast_nonneg j]
      have hh := div_lt_self (sub_pos.mpr ht.1) hden
      linarith only [hh]
    have hajlim : Tendsto aj atTop (𝓝 s) := by
      have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      have hh' : Tendsto (fun j : ℕ => 1/((j:ℝ)+2)) atTop (𝓝 (0:ℝ)) := by
        have he : (fun j : ℕ => 1/((j:ℝ)+2)) =
            (fun j : ℕ => 1/((j:ℝ)+1)) ∘ (fun j : ℕ => j+1) := by
          funext j
          simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
          congr 1
          ring
        rw [he]
        exact hh
      simpa only [aj,div_eq_mul_inv,one_div,one_mul,mul_zero,add_zero] using
        ((tendsto_const_nhds (x := s)).add (hh'.const_mul (t-s)))
    let atime := fun j : ℕ => (⟨aj j,(haj j).le,((hajt j).trans_le ht.2).le⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime s c)
    have hatime : Tendsto atime atTop (𝓝 (PParabolic.FunctionSpaces.Evolution.initialTime hsc)) :=
      tendsto_subtype_rng.mpr hajlim
    have hlim : Tendsto (fun j => (1/2 : ℝ)*‖Q (atime j)-Q (PParabolic.FunctionSpaces.Evolution.initialTime hsc)‖^2)
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] using
        (((Q.continuous.tendsto _).comp hatime).sub_const (Q (PParabolic.FunctionSpaces.Evolution.initialTime hsc))).norm.pow 2 |>.const_mul (1/2 : ℝ)
    have hE0 : E = 0 := le_antisymm
      (ge_of_tendsto hlim (Eventually.of_forall fun j => hbound (aj j) (haj j) (hajt j)))
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
    have hle := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hE0
    filter_upwards [hle,hP0 tt,hQ tq,hq,Lp.coeFn_sub (-P0 tt) (Q tq),
      Lp.coeFn_neg (P0 tt)] with x hx hbtx hvtx hqx hs hn
    change (-P0 tt-Q tq) x ≤ q x at hx
    simp only [Pi.sub_apply, Pi.neg_apply] at hs hn
    rw [hs,hn,hbtx,hvtx,hqx] at hx
    dsimp only [k] at hx
    linarith only [hx]
  have hseq := fun j : ℕ => hdelta (1/((j:ℝ)+1)) (by positivity)
  filter_upwards [ae_all_iff.mpr hseq] with x hx
  have hle : b ≤ B (x,t)+V (x,t) :=
    le_of_tendsto (by simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (Eventually.of_forall hx)
  linarith only [hle]

/-- A raw source supersolution dominates the moving layer in every
interior slice. The initial comparison is taken on a strictly larger ball, so
no boundary trace is inserted into the raw value. -/
private theorem plateau_original_profile_order (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
        0 ≤ v y ∧ v y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G → PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v →
      ∀ r : ℝ, 0 < r → r < R →
      ∀ c : ℝ, s < c → c < S →
        c < s+(r/2)^p.val/(K*b^(p.val-2)) →
        ∀ᵐ t ∂volume.restrict (Ioo s c),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r),
          b-(if r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t < PParabolic.spatialLength x then
            b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val
              ((r-PParabolic.spatialLength x)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t) else 0)
            ≤ v (x,t) := by
  obtain ⟨K,hK,hbuild⟩ := plateau_layer_comparison_data n hn p hp
  refine ⟨K,hK,?_⟩
  intro R b s S hR hb hsS v G hraw hbounded henergy htrace r hr hrR c hsc hcS hcL
  let L := s+(r/2)^p.val/(K*b^(p.val-2))
  have hL : L = s+(r/2)^p.val/(K*b^(p.val-2)) := rfl
  obtain ⟨B,hrawB,hEB,hpathsB,hBC,hbd,hBpos,_hzero,hBF⟩ := hbuild b r s hb hr
  let rbig := (r+R)/2
  have hrsmall : r < rbig := by dsimp only [rbig]; linarith only [hrR]
  have hrbigR : rbig < R := by dsimp only [rbig]; linarith only [hrR]
  let cbig := (c+S)/2
  have hcBig : c < cbig := by dsimp only [cbig]; linarith only [hcS]
  have hcBigS : cbig < S := by dsimp only [cbig]; linarith only [hcS]
  obtain ⟨V,hVv,hrawV,hVE,_hVL2,hVB,hVI,Q,hQ⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.PlateauPath.plateau_source_representative_on_ball hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) R b s S v G hraw hbounded henergy htrace
      rbig (by linarith only [hr,hrsmall]) hrbigR cbig (hsc.trans hcBig) hcBigS
  let D := PParabolic.euclideanBall (n := n) r
  have hDopen : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall r
  have hDbdd : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall r
  have hDcompact : IsCompact (closure D) := hDbdd.isCompact_closure
  have hDsubset : closure D ⊆ PParabolic.euclideanBall rbig :=
    PParabolic.Regularity.Internal.LocalEnergy.closure_euclideanBall_subset_of_lt hrsmall
  have htime : Ioo s c ⊆ Ioo s cbig := fun _ ht => ⟨ht.1,ht.2.trans hcBig⟩
  have hrawV' : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s c) V G :=
    PParabolic.IsWeakSupersolutionWith.restrict_open hrawV
      (prod_mono (subset_closure.trans hDsubset) htime) (hDopen.prod isOpen_Ioo)
  have hEB' : ∀ a, s < a → a < c → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c B
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B) := by
    intro a ha hac
    exact hEB a c ha hac (le_of_lt hcL)
  have hEV' : ∀ a, s < a → a < c → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G := by
    intro a ha hac
    exact hrawV.1.2.2 D hDopen hDcompact a c hac (by
      intro y hy
      exact ⟨hDsubset hy.1,lt_of_lt_of_le ha hy.2.1,
        lt_of_le_of_lt hy.2.2 hcBig⟩)
  have hpathsB' : ∀ a, s < a → a < c →
      ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p hDopen)
        (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hDopen hDbdd),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hDopen hDbdd (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d ∧
        ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
          (P τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B (x,τ.val) := by
    intro a ha hac
    obtain ⟨P,z,d,he,hshare⟩ := hpathsB a c ha hac (le_of_lt hcL)
    exact ⟨P,z,d,he,hshare⟩
  have hpathsV' : ∀ a, s < a → a < c →
      ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p hDopen)
        (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hDopen hDbdd),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hDopen hDbdd (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d ∧
        ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          (P.interior τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,τ.val) := by
    intro a ha hac
    obtain ⟨P,z,d,he,hshare⟩ := hVE D hDopen hDbdd hDcompact hDsubset
      a c ha hac hcBig
    exact ⟨P,z,d,he,hshare.mono (fun _ h => h.1.symm)⟩
  let Qr := PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath
      (fun (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall r) => hx.trans hrsmall) Q)
      le_rfl hcBig.le
  have hQr : ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime s c,
      (Qr τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,τ.val) := by
    intro τ
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae
        (fun (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall r) => hx.trans hrsmall) (Q
        ⟨τ.val,τ.property.1,τ.property.2.trans hcBig.le⟩)).trans
      (ae_mono (Measure.restrict_mono
          (fun (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall r) => hx.trans hrsmall) le_rfl)
        (hQ ⟨τ.val,τ.property.1,τ.property.2.trans hcBig.le⟩).symm)
  have hinitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, b ≤ V (x,s) := by
    exact hVI r hr (by linarith only [hrsmall])
  obtain ⟨M,hM⟩ := hVB
  have hpos : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall rbig ×ˢ Ioo s cbig),
      0 ≤ V y := hM.mono (fun _ hy => hy.1)
  have hVpos : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c, 0 ≤ V y := by
    have hsub : D ×ˢ Ioo s c ⊆ PParabolic.euclideanBall rbig ×ˢ Ioo s cbig := by
      intro y hy
      exact ⟨hy.1.trans hrsmall,hy.2.1,hy.2.2.trans hcBig⟩
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hpos
  have hBC' : ContinuousOn B (closure D ×ˢ Ioc s c) :=
    hBC.mono (prod_mono subset_rfl (fun t ht =>
      ⟨ht.1, le_trans ht.2 (le_of_lt hcL)⟩))
  have hbd' : ∀ x ∈ frontier D, ∀ t ∈ Ioc s c, B (x,t) = b := by
    intro x hx t ht
    exact hbd x hx t ⟨ht.1,le_trans ht.2 (le_of_lt hcL)⟩
  have hBpos' : ∀ x ∈ D, ∀ t ∈ Ioc s c, 0 ≤ B (x,t) := by
    intro x hx t ht
    exact hBpos x hx t ⟨ht.1,le_trans ht.2 (le_of_lt hcL)⟩
  have horder := plateau_barrier_order hn p hDopen hDbdd
    (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) hsc B V (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B) G
    (PParabolic.IsWeakSupersolutionWith.restrict_open hrawB
      (prod_mono subset_rfl (fun t ht => ⟨ht.1,ht.2.trans hcL⟩))
      (hDopen.prod isOpen_Ioo)) hrawV' hEB' hEV' hpathsB' hpathsV' hBC' hbd' hBpos'
    hVpos Qr hQr hinitial
  have hVshare : ∀ᵐ t ∂volume.restrict (Ioo s c),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, V (x,t) = v (x,t) := by
    have hprod' : V =ᵐ[volume.restrict (D ×ˢ Ioo s c)] v := by
      exact ae_mono (Measure.restrict_mono (by
        intro y hy
        exact ⟨hy.1.trans hrsmall,hy.2.1,hy.2.2.trans hcBig⟩) le_rfl) hVv
    have hprod : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c] v := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      exact hprod'
    change V =ᵐ[(volume.restrict D).prod (volume.restrict (Ioo s c))] v at hprod
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod
  have htarget : ∀ y : PParabolic.Space n × ℝ, PParabolic.spatialLength y.1 ≤ r →
      y.2 ∈ Ioo s c → B y =
      (if r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1 then
        b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val
          ((r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) else 0) := by
    intro y hyr hyt
    have hB := hBF y hyr ⟨hyt.1,
      le_trans hyt.2.le (le_of_lt hcL)⟩
    have hB' : B y = b * (max
        (1-((r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) 0)^
          ((p.val-1)/(p.val-2)) := by
      change B y = (fun y : PParabolic.Space n × ℝ =>
        b*(max (1-((r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) 0)^
          ((p.val-1)/(p.val-2))) y
      exact hB
    have hwpos : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 :=
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos (p := p.val) hK hb hyt.1
    by_cases ha : r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1
    · rw [if_pos ha, hB']
      have hd : 0 ≤ r-PParabolic.spatialLength y.1 := sub_nonneg.mpr hyr
      have hdl : r-PParabolic.spatialLength y.1 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 := by
        linarith only [ha]
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_active hwpos hd hdl]
    · rw [if_neg ha, hB']
      have hdl : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 ≤ r-PParabolic.spatialLength y.1 := by
        linarith only [ha]
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero
        (div_pos (by linarith only [hp]) (sub_pos.mpr hp)) hwpos hdl, mul_zero]
  have hVshare' : ∀ᵐ t ∂volume, t ∈ Ioo s c →
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, V (x,t) = v (x,t) :=
    (ae_restrict_iff' measurableSet_Ioo).mp hVshare
  apply (ae_restrict_iff' measurableSet_Ioo).2
  filter_upwards [hVshare'] with (t : ℝ) hshare
  intro htime
  have horderT := horder t ⟨htime.1,htime.2.le⟩
  have hshareT := hshare htime
  have hxMem : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∈ D := ae_restrict_mem hDopen.measurableSet
  filter_upwards [horderT,hshareT,hxMem] with (x : PParabolic.Space n) hx hxv hxD
  rw [htarget (x,t) hxD.le htime] at hx
  rw [← hxv]
  exact hx

/-- The shorter-strip comparison exhausts to the literal moving
profile bound on its full lifespan, simultaneously for every radius. -/
private theorem plateau_original_profile_order_full_lifespan (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
        0 ≤ v y ∧ v y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G → PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v →
      ∀ r : ℝ, 0 < r → (hrR : r < R) →
        let B := fun y : PParabolic.Space n × ℝ =>
          if r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1 then
            b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val
              ((r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) else 0
        let H := min S (s+(r/2)^p.val/(K*b^(p.val-2)))
        (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo s H),
          b-min (v y) b ≤ B y) ∧
        ∀ y : PParabolic.euclideanBall r ×ˢ Ioo s H,
          ((b-B y.val : ℝ) : EReal) ≤
            PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s S) v
              ⟨y.val,⟨lt_trans y.property.1 hrR,y.property.2.1,
                lt_of_lt_of_le y.property.2.2 (min_le_left _ _)⟩⟩ := by
  obtain ⟨K,hK,horder⟩ := plateau_original_profile_order n hn p hp
  refine ⟨K,hK,?_⟩
  intro R b s S hR hb hsS v G hraw hbounded hsource htrace r hr hrR
  dsimp only
  let L := s+(r/2)^p.val/(K*b^(p.val-2))
  let H := min S L
  let D := PParabolic.euclideanBall (n := n) r
  let B : PParabolic.Space n × ℝ → ℝ := fun y =>
    if r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1 then
      b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val
        ((r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) else 0
  have hden : 0 < K*b^(p.val-2) := mul_pos hK (Real.rpow_pos_of_pos hb _)
  have hL : s < L := lt_add_of_pos_right _ (div_pos
    (Real.rpow_pos_of_pos (by positivity : 0 < r/2) _) hden)
  have hH : s < H := lt_min hsS hL
  have hHS : H ≤ S := min_le_left _ _
  have hHL : H ≤ L := min_le_right _ _
  have hBnonneg : ∀ x ∈ D, ∀ t, s < t → t < H → 0 ≤ B (x,t) := by
    intro x hx t hst htH
    change PParabolic.spatialLength x < r at hx
    by_cases ha : r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t < PParabolic.spatialLength x
    · have hl : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t :=
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hst
      have hd : 0 ≤ r-PParabolic.spatialLength x := sub_nonneg.mpr hx.le
      have hdl : r-PParabolic.spatialLength x < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t := by
        linarith only [ha]
      change 0 ≤ if r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t < PParabolic.spatialLength x then
        b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val
          ((r-PParabolic.spatialLength x)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t) else 0
      rw [if_pos ha]
      rw [← PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_active hl hd hdl]
      exact mul_nonneg hb.le (Real.rpow_nonneg (le_max_right _ _) _)
    · simp [B,ha]
  let cseq : ℕ → ℝ := fun j => H-(H-s)/((j:ℝ)+2)
  have hcseq (j : ℕ) : s < cseq j ∧ cseq j < H := by
    have hj : 1 < (j:ℝ)+2 := by norm_cast; omega
    have hfrac0 : 0 < (H-s)/((j:ℝ)+2) := div_pos (sub_pos.mpr hH) (by positivity)
    have hfraclt : (H-s)/((j:ℝ)+2) < H-s := div_lt_self (sub_pos.mpr hH) hj
    dsimp only [cseq]
    constructor <;> linarith only [hfrac0,hfraclt]
  have hcseq_lim : Tendsto cseq atTop (𝓝 H) := by
    have hden : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (2:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
    have hinv : Tendsto (fun j : ℕ => 1/((j:ℝ)+2)) atTop (𝓝 0) := by
      convert tendsto_inv_atTop_zero.comp hden using 1
      funext j
      simp only [one_div,Function.comp_apply]
    have hfrac : Tendsto (fun j : ℕ => (H-s)/((j:ℝ)+2)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,one_mul,mul_zero] using
        (tendsto_const_nhds (x := H-s)).mul hinv
    simpa only [cseq,sub_zero] using (tendsto_const_nhds (x := H)).sub hfrac
  have hbase (j : ℕ) :
      ∀ᵐ t ∂volume.restrict (Ioo s (cseq j)),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, b-B (x,t) ≤ v (x,t) := by
    have hj := hcseq j
    have hcS : cseq j < S := hj.2.trans_le hHS
    have hcL : cseq j < L := hj.2.trans_le hHL
    simpa only [L,B,sub_eq_add_neg] using
      horder R b s S hR hb hsS v G hraw hbounded hsource htrace r hr hrR
        (cseq j) hj.1 hcS hcL
  have hall : ∀ᵐ t ∂volume.restrict (Ioo s H),
      ∀ j : ℕ, t ∈ Ioo s (cseq j) →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, b-B (x,t) ≤ v (x,t) := by
    apply ae_all_iff.mpr
    intro j
    have hj := (ae_restrict_iff' measurableSet_Ioo).mp (hbase j)
    exact ae_mono Measure.restrict_le_self hj
  have htime : ∀ᵐ t ∂volume.restrict (Ioo s H),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, b-min (v (x,t)) b ≤ B (x,t) := by
    filter_upwards [hall,ae_restrict_mem measurableSet_Ioo] with t hj ht
    have hevent : ∀ᶠ j : ℕ in atTop, t < cseq j :=
      hcseq_lim.eventually (Ioi_mem_nhds ht.2)
    obtain ⟨j,hjt⟩ := hevent.exists
    have horder_t := hj j ⟨ht.1,hjt⟩
    filter_upwards [horder_t,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall r).measurableSet] with x hx hxD
    have hBn := hBnonneg x hxD t ht.1 ht.2
    by_cases hvb : v (x,t) < b
    · rw [min_eq_left hvb.le]
      linarith only [hx,hBn]
    · have hbv : b ≤ v (x,t) := le_of_not_gt hvb
      rw [min_eq_right hbv]
      simpa only [sub_self] using hBn
  have hrawMeas : AEStronglyMeasurable v
      (volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)) := hraw.1.1
  have hinner : PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H ⊆
      PParabolic.euclideanBall R ×ˢ Ioo s S := by
    intro y hy
    exact ⟨hy.1.trans hrR,hy.2.1,hy.2.2.trans_le hHS⟩
  have hrawMeasInner : AEStronglyMeasurable v
      (volume.restrict (PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H)) :=
    hrawMeas.mono_measure (Measure.restrict_mono hinner le_rfl)
  let v' := hrawMeasInner.mk v
  have hv'meas : Measurable v' := hrawMeasInner.stronglyMeasurable_mk.measurable
  have hvEq : v =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H)] v' :=
    hrawMeasInner.ae_eq_mk
  have hvEqSections : ∀ᵐ t ∂volume.restrict (Ioo s H),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t)=v' (x,t) := by
    have hcyl : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s H, v y=v' y := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      exact hvEq
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hcyl
  let pred : PParabolic.Space n → ℝ → Prop := fun x t =>
    b-min (v' (x,t)) b ≤ B (x,t)
  have hBmeas : Measurable B := by
    have hgamma : 0 < (p.val-1)/(p.val-2) := by
      exact div_pos (by linarith only [hp]) (by linarith only [hp])
    have hwidth : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).rpow_const
        (fun _ => Or.inr (one_div_pos.mpr p.pos).le)
    have hprofile : Continuous (fun z : ℝ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val z) :=
      (continuous_const.sub (continuous_id.pow 2)).rpow_const
        (fun _ => Or.inr hgamma.le)
    have hlength : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hif : MeasurableSet {y : PParabolic.Space n × ℝ |
        r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1} := by
      exact measurableSet_lt
        (measurable_const.sub (hwidth.measurable.comp measurable_snd))
        (hlength.measurable.comp measurable_fst)
    have harg : Measurable (fun y : PParabolic.Space n × ℝ =>
        (r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) := by
      fun_prop
    change Measurable (fun y : PParabolic.Space n × ℝ =>
      if r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1 then
        b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val
          ((r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) else 0)
    exact Measurable.ite hif (measurable_const.mul (hprofile.measurable.comp harg)) measurable_const
  have hpred : MeasurableSet {y : PParabolic.Space n × ℝ | pred y.1 y.2} := by
    apply measurableSet_le
    · fun_prop
    · exact hBmeas
  have htime' : ∀ᵐ t ∂volume.restrict (Ioo s H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      pred x t := by
    filter_upwards [htime,hvEqSections] with t ht heq
    filter_upwards [ht,heq] with x hx hxeq
    simpa only [pred,hxeq] using hx
  have hspatialTime : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ᵐ t ∂volume.restrict (Ioo s H), pred x t :=
    (Measure.ae_ae_comm hpred).mpr htime'
  have hprod : ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo s H)), pred y.1 y.2 :=
    (Measure.ae_prod_iff_ae_ae hpred).mpr hspatialTime
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s H =
      volume.restrict (PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hprod' : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H),
      b-min (v' y) b ≤ B y := by
    have : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s H, pred y.1 y.2 := by
      change ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo s H)), pred y.1 y.2
      exact hprod
    rw [hmeasure] at this
    simpa only [pred] using this
  have htarget : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H),
      b-min (v y) b ≤ B y := by
    filter_upwards [hprod',hvEq] with y hy heq
    simpa only [heq] using hy
  have hinner' : PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H ⊆
      PParabolic.euclideanBall R ×ˢ Ioo s S := hinner
  have horderLocal : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H),
      b-B y ≤ v y := by
    filter_upwards [htarget,
      ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall r).prod isOpen_Ioo).measurableSet]
      with y hy hyD
    obtain ⟨hx,ht⟩ := hyD
    have hBn := hBnonneg y.1 hx y.2 ht.1 ht.2
    by_cases hvb : v y < b
    · have h' : b-v y ≤ B y := by simpa only [min_eq_left hvb.le] using hy
      linarith only [h',hBn]
    · have hbv : b ≤ v y := le_of_not_gt hvb
      linarith only [hbv,hBn]
  have horderDouble :
      ∀ᵐ y ∂(volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S)).restrict
        (PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H), b-B y ≤ v y := by
    rw [Measure.restrict_restrict_of_subset hinner']
    exact horderLocal
  have hwidth_lt (t : ℝ) (hst : s < t) (htH : t < H) :
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t < r := by
    have htL : t < L := lt_of_lt_of_le htH hHL
    have htime : t-s < (r/2)^p.val/(K*b^(p.val-2)) := by
      dsimp only [L] at htL
      linarith only [htL]
    have hclock : K*b^(p.val-2)*(t-s) < (r/2)^p.val := by
      have hh := (lt_div_iff₀ hden).mp htime
      nlinarith only [hh]
    have hbase : 0 ≤ K*b^(p.val-2)*(t-s) := by positivity
    calc
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t =
          (K*b^(p.val-2)*(t-s))^(1/p.val) := rfl
      _ < ((r/2)^p.val)^(1/p.val) :=
        Real.rpow_lt_rpow hbase hclock (one_div_pos.mpr p.pos)
      _ = r/2 := by rw [one_div,Real.rpow_rpow_inv (by positivity) p.pos.ne']
      _ < r := by linarith only [hr]
  have hcanonical : ∀ y : PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H,
      ((b-B y.val : ℝ) : EReal) ≤
        PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s S) v
          ⟨y.val,⟨lt_trans y.property.1 hrR,y.property.2.1,
            lt_of_lt_of_le y.property.2.2 (min_le_left _ _)⟩⟩ := by
    intro y
    let F : PParabolic.Space n × ℝ → ℝ := fun z =>
      b*(max (1-((r-PParabolic.spatialLength z.1)/
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s z.2)^2) 0)^((p.val-1)/(p.val-2))
    have hgamma : 0 < (p.val-1)/(p.val-2) :=
      div_pos (by linarith only [hp]) (by linarith only [hp])
    have hwidth : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.val.2 :=
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb y.property.2.1
    have hwidthR : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.val.2 < r :=
      hwidth_lt y.val.2 y.property.2.1 y.property.2.2
    have hformula (z : PParabolic.Space n × ℝ)
        (hz : z ∈ PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H) : B z = F z := by
      have hzx : PParabolic.spatialLength z.1 < r := hz.1
      have hzt : s < z.2 := hz.2.1
      have hwidthz : 0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s z.2 :=
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hzt
      have hwidthzR : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s z.2 < r :=
        hwidth_lt z.2 hzt hz.2.2
      by_cases ha : r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s z.2 < PParabolic.spatialLength z.1
      · have hd : 0 ≤ r-PParabolic.spatialLength z.1 := sub_nonneg.mpr hzx.le
        have hdl : r-PParabolic.spatialLength z.1 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s z.2 := by
          linarith only [ha]
        simp only [B,if_pos ha,F]
        rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_active hwidthz hd hdl]
      · have hd : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s z.2 ≤
            r-PParabolic.spatialLength z.1 := by
          have hh := le_of_not_gt ha
          linarith only [hh]
        simp only [B,if_neg ha,F]
        rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero hgamma hwidthz hd]
        ring
    have hF : ContDiffAt ℝ 1 F y.val := by
      exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_layer_formula hp hK hb
        y.property.2.1 hwidthR y.val.1
    have hUopen : IsOpen (PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H) :=
      (PParabolic.Analysis.isOpen_euclideanBall r).prod isOpen_Ioo
    have hUmem : PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H ∈ 𝓝 y.val :=
      hUopen.mem_nhds y.property
    have hBeq : B =ᶠ[𝓝 y.val] F := by
      filter_upwards [hUmem] with z hz
      exact hformula z hz
    have hBcont : ContinuousAt B y.val :=
      hF.continuousAt.congr_of_eventuallyEq hBeq
    have hgcont : ContinuousAt (fun z => b-B z) y.val :=
      continuousAt_const.sub hBcont
    exact PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf
      (PParabolic.euclideanBall R ×ˢ Ioo s S) v (fun z => b-B z)
      ⟨y.val, hinner' y.property⟩
      (PParabolic.euclideanBall (n := n) r ×ˢ Ioo s H) hUmem hgcont horderDouble
  exact ⟨htarget,hcanonical⟩

end PlateauPath

/-- An inactive strict mask has zero flux and zero positive-part energy,
including almost every pair of raw time slices. -/
private theorem inactive_mask_pairwise_energy
    {n : ℕ} (D : Set (PParabolic.Space n)) (s H : ℝ)
    (d : PParabolic.Space n × ℝ → ℝ) (A W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hd : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s H), d y ≤ 0) :
    ∀ᵐ ac ∂volume.restrict (Ioo s H ×ˢ Ioo s H), ac.1 < ac.2 →
      Integrable (fun x => (max (d (x,ac.1)) 0)^2) (volume.restrict D) ∧
      Integrable (fun x => (max (d (x,ac.2)) 0)^2) (volume.restrict D) ∧
      Integrable (fun y => inner ℝ (A y) (if 0 < d y then W y else 0))
        (volume.restrict (D ×ˢ Ioo ac.1 ac.2)) ∧
      0 ≤ (∫ y, inner ℝ (A y) (if 0 < d y then W y else 0)
        ∂volume.restrict (D ×ˢ Ioo ac.1 ac.2)) ∧
      (1/2:ℝ)*(∫ x in D, (max (d (x,ac.2)) 0)^2) +
        (∫ y, inner ℝ (A y) (if 0 < d y then W y else 0)
          ∂volume.restrict (D ×ˢ Ioo ac.1 ac.2)) ≤
      (1/2:ℝ)*(∫ x in D, (max (d (x,ac.1)) 0)^2) := by
  let ν : Measure ℝ := volume.restrict (Ioo s H)
  have hzero : (fun y => (max (d y) 0)^2) =ᵐ[
      volume.restrict (D ×ˢ Ioo s H)] 0 := by
    filter_upwards [hd] with y hy
    simp only [max_eq_right hy, zero_pow (by decide : 2 ≠ 0), Pi.zero_apply]
  have hflux : (fun y => inner ℝ (A y) (if 0 < d y then W y else 0)) =ᵐ[
      volume.restrict (D ×ˢ Ioo s H)] 0 := by
    filter_upwards [hd] with y hy
    simp only [if_neg (not_lt_of_ge hy), inner_zero_right, Pi.zero_apply]
  have hsections : ∀ᵐ t ∂ν,
      (fun x => (max (d (x,t)) 0)^2) =ᵐ[volume.restrict D] 0 := by
    have hz : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s H, (max (d y) 0)^2 = 0 := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      exact hzero
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hz
  have hgood : ∀ᵐ t ∂ν,
      ((fun x => (max (d (x,t)) 0)^2) =ᵐ[volume.restrict D] 0) ∧ t ∈ Ioo s H :=
    hsections.and (ae_restrict_mem measurableSet_Ioo)
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hgood
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hgood
  have hν : (volume : Measure (ℝ × ℝ)).restrict (Ioo s H ×ˢ Ioo s H) = ν.prod ν := by
    dsimp only [ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [← hν] at hfst hsnd
  filter_upwards [hfst,hsnd] with ac ha hc
  intro _hac
  have hsub : D ×ˢ Ioo ac.1 ac.2 ⊆ D ×ˢ Ioo s H := by
    intro y hy
    exact ⟨hy.1,ha.2.1.trans hy.2.1,hy.2.2.trans hc.2.2⟩
  have hf : (fun y => inner ℝ (A y) (if 0 < d y then W y else 0)) =ᵐ[
      volume.restrict (D ×ˢ Ioo ac.1 ac.2)] 0 :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hflux
  have hi1 : Integrable (fun x => (max (d (x,ac.1)) 0)^2) (volume.restrict D) :=
    (integrable_zero _ ℝ (volume.restrict D)).congr ha.1.symm
  have hi2 : Integrable (fun x => (max (d (x,ac.2)) 0)^2) (volume.restrict D) :=
    (integrable_zero _ ℝ (volume.restrict D)).congr hc.1.symm
  have hiF : Integrable (fun y => inner ℝ (A y) (if 0 < d y then W y else 0))
      (volume.restrict (D ×ˢ Ioo ac.1 ac.2)) :=
    (integrable_zero _ ℝ (volume.restrict (D ×ˢ Ioo ac.1 ac.2))).congr hf.symm
  have hI1 : (∫ x in D, (max (d (x,ac.1)) 0)^2) = 0 := by
    rw [integral_congr_ae ha.1]
    simp only [Pi.zero_apply, integral_zero]
  have hI2 : (∫ x in D, (max (d (x,ac.2)) 0)^2) = 0 := by
    rw [integral_congr_ae hc.1]
    simp only [Pi.zero_apply, integral_zero]
  have hIF : (∫ y, inner ℝ (A y) (if 0 < d y then W y else 0)
      ∂volume.restrict (D ×ˢ Ioo ac.1 ac.2)) = 0 := by
    rw [integral_congr_ae hf]
    simp only [Pi.zero_apply, integral_zero]
  refine ⟨hi1,hi2,hiF,?_,?_⟩
  · rw [hIF]
  · rw [hI1,hI2,hIF]
    norm_num

private theorem moving_profile_clock_eq (p K b R : ℝ) (hb : 0 < b) (hR : 0 < R) :
    (R/2)^p/(K*b^(p-2)) = (2^p*K)⁻¹*b^(2-p)*R^p := by
  have hbpow : b^(2-p) = (b^(p-2))⁻¹ := by
    rw [← Real.rpow_neg hb.le]
    congr 1
    ring
  rw [Real.div_rpow hR.le (by norm_num : (0:ℝ) ≤ 2),hbpow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem moving_profile_core_exhaustion
    {n : ℕ} (p : PParabolic.Exponent)
    (K R b s S : ℝ) (hK : 0 < K) (hR : 0 < R) (hb : 0 < b)
    (v : PParabolic.Space n × ℝ → ℝ)
    (horder : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo s
        (min S (s+(r/2)^p.val/(K*b^(p.val-2))))),
        b-min (v y) b ≤
          (if r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1 then
            b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val
              ((r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) else 0)) :
    ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (R/2) ×ˢ
      Ioo s (min S (s+(2^p.val*K)⁻¹*b^(2-p.val)*R^p.val))), b ≤ v y := by
  let L : ℝ → ℝ := fun r => s+(r/2)^p.val/(K*b^(p.val-2))
  have hlocal (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (r/2) ×ˢ Ioo s (min S (L r))), b ≤ v y := by
    have hsub : PParabolic.euclideanBall (n := n) (r/2) ×ˢ Ioo s (min S (L r)) ⊆
        PParabolic.euclideanBall r ×ˢ Ioo s (min S (L r)) := by
      intro y hy
      exact ⟨hy.1.trans (half_lt_self hr),hy.2⟩
    have ho := ae_mono (Measure.restrict_mono hsub le_rfl) (horder r hr hrR)
    filter_upwards [ho,ae_restrict_mem
      ((PParabolic.Analysis.isOpen_euclideanBall (n := n) (r/2)).prod isOpen_Ioo).measurableSet]
      with y hy hym
    have htime : y.2 ≤ L r := hym.2.2.le.trans (min_le_right _ _)
    have hw : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 ≤ r/2 :=
      ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_layer_lifetime p.pos hK hb hr s).2 y.2 hym.2.1).mpr htime
    have hx : PParabolic.spatialLength y.1 < r/2 := hym.1
    have hnot : ¬ r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1 := by
      linarith only [hw,hx]
    rw [if_neg hnot] at hy
    exact (sub_nonpos.mp hy).trans (min_le_left _ _)
  let ε : ℕ → ℝ := fun j => (1/2:ℝ)^j/2
  let r : ℕ → ℝ := fun j => R*(1-ε j)
  have hεpos (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  have hεup (j : ℕ) : ε j ≤ 1/2 :=
    div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
  have hr (j : ℕ) : 0 < r j := by
    have hh : 0 < 1-ε j := by linarith only [hεup j]
    exact mul_pos hR hh
  have hrR (j : ℕ) : r j < R := by
    have hh := mul_pos hR (hεpos j)
    dsimp only [r]
    linarith only [hh]
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).div_const (2:ℝ)
  have hrlim : Tendsto r atTop (𝓝 R) := by
    simpa only [sub_zero,mul_one] using
      (tendsto_const_nhds (x := R)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hεlim)
  have hhalflim : Tendsto (fun j => r j/2) atTop (𝓝 (R/2)) := hrlim.div_const 2
  have hLcont : Continuous L :=
    continuous_const.add (((continuous_id.div_const 2).rpow_const
      (fun _ => Or.inr p.pos.le)).div_const (K*b^(p.val-2)))
  have hLlim : Tendsto (fun j => L (r j)) atTop (𝓝 (L R)) :=
    (hLcont.tendsto R).comp hrlim
  have hcover : PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s (min S (L R)) ⊆
      ⋃ j : ℕ, PParabolic.euclideanBall (r j/2) ×ˢ Ioo s (min S (L (r j))) := by
    intro y hy
    have hx : PParabolic.spatialLength y.1 < R/2 := hy.1
    have ht : y.2 < L R := hy.2.2.trans_le (min_le_right _ _)
    obtain ⟨j,hjx,hjt⟩ := ((hhalflim.eventually (Ioi_mem_nhds hx)).and
      (hLlim.eventually (Ioi_mem_nhds ht))).exists
    exact mem_iUnion.mpr ⟨j,hjx,hy.2.1,
      lt_min (hy.2.2.trans_le (min_le_left _ _)) hjt⟩
  have hall : ∀ᵐ y ∂volume.restrict
      (⋃ j : ℕ, PParabolic.euclideanBall (r j/2) ×ˢ Ioo s (min S (L (r j)))), b ≤ v y := by
    rw [ae_restrict_iUnion_iff]
    exact fun j => hlocal (r j) (hr j) (hrR j)
  have hresult := ae_mono (Measure.restrict_mono hcover le_rfl) hall
  have hclock : L R = s+(2^p.val*K)⁻¹*b^(2-p.val)*R^p.val := by
    dsimp only [L]
    rw [moving_profile_clock_eq p.val K b R hb hR]
  rw [hclock] at hresult
  exact hresult

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.exists_moving_layer_comparison (n : ℕ) (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R b s S : ℝ) (_hR : 0 < R), 0 < b → s < S →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p.val (PParabolic.euclideanBall R ×ˢ Ioo s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
        0 ≤ v y ∧ v y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p.val R s S v G → PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v →
      (∀ r : ℝ, 0 < r → r < R →
        let B := fun y : PParabolic.Space n × ℝ =>
          if r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val.val K b s y.2 < PParabolic.spatialLength y.1 then
            b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val.val
              ((r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val.val K b s y.2) else 0
        let Gu := fun y => -(if v y < b then G y else 0)
        let GB := fun y : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => B (x,y.2)) y.1
        let F := fun y => inner ℝ (PParabolic.Equation.pFlux p.val (Gu y)-PParabolic.Equation.pFlux p.val (GB y))
          (if 0 < b-min (v y) b-B y then Gu y-GB y else 0)
        let H := min S (s+(r/2)^p.val.val/(K*b^(p.val.val-2)))
        ∀ᵐ ac ∂volume.restrict (Ioo s H ×ˢ Ioo s H), ac.1 < ac.2 →
          Integrable (fun x => (max (b-min (v (x,ac.1)) b-B (x,ac.1)) 0)^2)
            (volume.restrict (PParabolic.euclideanBall r)) ∧
          Integrable (fun x => (max (b-min (v (x,ac.2)) b-B (x,ac.2)) 0)^2)
            (volume.restrict (PParabolic.euclideanBall r)) ∧
          Integrable F (volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo ac.1 ac.2)) ∧
          0 ≤ (∫ y, F y ∂volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo ac.1 ac.2)) ∧
          (1/2:ℝ)*(∫ x in PParabolic.euclideanBall r, (max (b-min (v (x,ac.2)) b-B (x,ac.2)) 0)^2) +
            (∫ y, F y ∂volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo ac.1 ac.2)) ≤
          (1/2:ℝ)*(∫ x in PParabolic.euclideanBall r, (max (b-min (v (x,ac.1)) b-B (x,ac.1)) 0)^2)) ∧
      (∀ r : ℝ, 0 < r → r < R →
        let B := fun y : PParabolic.Space n × ℝ =>
          if r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val.val K b s y.2 < PParabolic.spatialLength y.1 then
            b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val.val
              ((r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val.val K b s y.2) else 0
        ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo s
          (min S (s+(r/2)^p.val.val/(K*b^(p.val.val-2))))),
          b-min (v y) b ≤ B y) ∧
      (∀ (r : ℝ) (_hr : 0 < r) (hrR : r < R),
        let B := fun y : PParabolic.Space n × ℝ =>
          if r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val.val K b s y.2 < PParabolic.spatialLength y.1 then
            b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val.val
              ((r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val.val K b s y.2) else 0
        ∀ y : PParabolic.euclideanBall r ×ˢ Ioo s
          (min S (s+(r/2)^p.val.val/(K*b^(p.val.val-2)))),
        ((b-B y.val : ℝ) : EReal) ≤
          PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s S) v
            ⟨y.val, ⟨lt_trans y.property.1 hrR,
              y.property.2.1, lt_of_lt_of_le y.property.2.2 (min_le_left _ _)⟩⟩) ∧
      (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (R/2) ×ˢ
        Ioo s (min S (s+(2^p.val.val*K)⁻¹*b^(2-p.val.val)*R^p.val.val))), b ≤ v y) := by
  obtain ⟨K,hK,hprofile⟩ := Wiener.LocalEnergy.PlateauPath.plateau_original_profile_order_full_lifespan n hn p.val p.property
  refine ⟨K,hK,?_⟩
  intro R b s S hR hb hsS v G hraw hbounded henergy htrace
  have hdata := hprofile R b s S hR hb hsS v G hraw hbounded henergy htrace
  refine ⟨?_,?_,?_,?_⟩
  · intro r hr hrR
    let B : PParabolic.Space n × ℝ → ℝ := fun y =>
      if r-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val.val K b s y.2 < PParabolic.spatialLength y.1 then
        b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p.val.val
          ((r-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val.val K b s y.2) else 0
    let Gu : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => -(if v y < b then G y else 0)
    let GB : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
      PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => B (x,y.2)) y.1
    let H := min S (s+(r/2)^p.val.val/(K*b^(p.val.val-2)))
    have hd : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo s H),
        b-min (v y) b-B y ≤ 0 :=
      (hdata r hr hrR).1.mono (fun _ hy => sub_nonpos.mpr hy)
    exact Wiener.LocalEnergy.inactive_mask_pairwise_energy (PParabolic.euclideanBall r) s H
      (fun y => b-min (v y) b-B y)
      (fun y => PParabolic.Equation.pFlux p.val (Gu y)-PParabolic.Equation.pFlux p.val (GB y))
      (fun y => Gu y-GB y) hd
  · intro r hr hrR
    exact (hdata r hr hrR).1
  · intro r hr hrR
    exact (hdata r hr hrR).2
  · exact Wiener.LocalEnergy.moving_profile_core_exhaustion p.val K R b s S hK hR hb v
      (fun r hr hrR => (hdata r hr hrR).1)

end Wiener.LocalEnergy
