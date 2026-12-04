/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialRecursiveEnergy
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
import PParabolic.Capacity.CompactReduction
import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
import PParabolic.Equation.Weak.RawOpen
import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
import PParabolic.Supersolutions.LocalRestriction
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Obstacle.Penalty.ContinuousBallObstacle
import PParabolic.Obstacle.Penalty.RadialBoundaryCap
import PParabolic.Supersolutions.Classes
import PParabolic.Obstacle.Penalty.SmoothTranslations
import PParabolic.Obstacle.Penalty.SpatialTranslation
import PParabolic.Elliptic.EllipticBoundaryCaps
import PParabolic.Obstacle.Penalty.LiteralPenaltySource
import PParabolic.Obstacle.Penalty.ZeroObstacle
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Equation.Weak.Basic.DownwardJump
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Supersolutions.Properties
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Analysis.SmoothCompactCutoff
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal ContDiff
private theorem continuation_local_bochner_of_finite_family {n : ℕ} (p : PParabolic.Exponent)
    (R b c : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hagree : ∀ T hT, EqOn u (U T hT) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hUsuper : ∀ T hT, PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (U T hT)) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.Analysis.Comparison.continuationCylinder R b) u := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  refine ⟨hucont.aestronglyMeasurable hΩopen.measurableSet, ?_⟩
  intro D hD s t hst hcompact hsub
  let T := max c t + 1
  have hcT : c ≤ T := by dsimp only [T]; linarith only [le_max_left c t]
  have htT : t < T := by dsimp only [T]; linarith only [le_max_right c t]
  have hcl : closure (PParabolic.spaceTimeCylinder D s t) = closure D ×ˢ Icc s t := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
  have hQT : closure (PParabolic.spaceTimeCylinder D s t) ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
    intro z hz
    have hzΩ := hsub hz
    have hzt : z.2 ≤ t := by rw [hcl] at hz; exact hz.2.2
    exact ⟨hzΩ.1, hzΩ.2, hzt.trans_lt htT⟩
  obtain ⟨w, hw, he⟩ := (hUsuper T hcT).1.2 D hD s t hst hcompact hQT
  refine ⟨w, hw, ?_⟩
  filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with τ hτ hτI
  filter_upwards [hτ, ae_restrict_mem hD.measurableSet] with x hx hxD
  have hzQT : (x, τ) ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T :=
    hQT (subset_closure ⟨hxD, hτI⟩)
  have heq : u (x, τ) = U T hcT (x, τ) :=
    hagree T hcT ⟨subset_closure hzQT.1, hzQT.2.1.le, hzQT.2.2.le⟩
  exact hx.trans heq.symm

/-- The local finite inequalities assemble into one weak supersolution with
one coherent gradient on the continuation cylinder. -/
private theorem continuation_weak_supersolution_glue {n : ℕ} (p : PParabolic.Exponent)
    (R b c : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hagree : ∀ T hT, EqOn u (U T hT) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hUsuper : ∀ T hT, PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (U T hT)) :
    PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) u := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : ℝ → Set (PParabolic.Space n × ℝ) := fun T => PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hΩopen : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hQopen (T : ℝ) : IsOpen (Q T) := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ (T : ℝ) : Q T ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hQclosed (T : ℝ) : Q T ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
    fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hlocal := continuation_local_bochner_of_finite_family p R b c u U hucont hagree hUsuper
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


private theorem continuation_boundary_cap_weak_supersolution {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (b T : ℝ) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) :
    PParabolic.IsWeakSupersolution p
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioo b T)
      (fun z => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R z.1) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  obtain ⟨u, huzero, hu⟩ := PParabolic.Obstacle.Internal.Evolution.zero_obstacle_penalty_solution n hn p D
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b T hbt hp 1
  have huLit : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun (_ : PParabolic.Space n) (_ : PParabolic.FunctionSpaces.Evolution.Time b T) s => (1 : ℝ) * max (0 - s) 0) u := by
    obtain ⟨hinit, z, d, hw⟩ := hu
    refine ⟨hinit, z, d, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_⟩
    filter_upwards [hw.2.2.2.2] with t ht
    intro v
    have hu0 : PParabolic.FunctionSpaces.Evolution.HPath.interior u t = (0 : PParabolic.FunctionSpaces.ValueLp D) := by
      change u ⟨t.val, t.property.1.le, t.property.2.le⟩ = 0
      exact huzero _
    have hu0ae : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, PParabolic.FunctionSpaces.Evolution.HPath.interior u t x = 0 := by
      rw [hu0]
      exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    have he : (fun x => (1 : ℝ) * max (0 - PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0 *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (1 : ℝ) * max (0 - max (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) 0) 0 *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x) := by
      filter_upwards [hu0ae] with x hx
      rw [hx]
      simp only [sub_self, max_self]
    rw [integral_congr_ae he]
    exact ht v
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) := contDiff_const
  have hcψ : HasCompactSupport (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) := by
    refine HasCompactSupport.intro isCompact_empty ?_
    intro z _hz
    rfl
  have hsψ : tsupport (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) ⊆
      PParabolic.euclideanBall r ×ˢ Ioo b T := by
    change tsupport (0 : PParabolic.Space n × ℝ → ℝ) ⊆ _
    simp only [tsupport_zero, empty_subset]
  have hbψ : ∀ z : PParabolic.Space n × ℝ, 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ a :=
    fun _ => ⟨le_rfl, ha⟩
  have huLit' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => ((1 : ℕ) : ℝ) * max ((fun _ : PParabolic.Space n × ℝ => (0 : ℝ))
        (x, t.val) - s) 0) u := by
    simpa only [Nat.cast_one] using huLit
  have hcap := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_cap_reaction_and_comparison
    hn p a r R b T ha hr hrR hbt hp (fun _ => 0) hψ hcψ hsψ hbψ 1 (by norm_num) u huLit'
  exact (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hcap.2.1))


private theorem compactPotential_superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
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
    rintro z ⟨hz,hfinite⟩
    exact ⟨hz,(he hz ▸ hfinite)⟩
  · intro a b s t hab hst hcl h hc hp hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hc hp _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hbd y hy

/-- The literal stationary radial cap is superparabolic on the whole
continuation cylinder. -/
private theorem boundary_cap_superparabolic_continuation {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (a r R b : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) :
    PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b)
      (fun y => (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap (n := n) p a r R y.1 : EReal)) := by
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let F : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R y.1
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hprops := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  obtain ⟨hFc,_hDiff,_hl,_hr,_hd,_hdb,_hh,_ha,_hg,_hMF,_hMG,_hplateau,_hb,
    hrange,_hfr,_hfstrict,_hflux,_hpositive⟩ := hprops
  have hFcont : ContinuousOn F Ω :=
    hFc.comp continuous_fst.continuousOn (fun y hy => (show PParabolic.spatialLength y.1 < R from hy.1).le)
  have hFweak : PParabolic.IsWeakSupersolution p Ω F :=
    continuation_weak_supersolution_glue p R b (b+1) F (fun _ _ => F) hFcont
      (fun _ _ _ _ => rfl) (fun T hT =>
        continuation_boundary_cap_weak_supersolution hn p a r R ha hr hrR b T
          (by linarith) hp)
  have hlower : ∀ y ∈ Ω, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 y ∧
      ∃ m : ℝ, ∀ᵐ z ∂(volume.restrict Ω).restrict V, m ≤ F z := by
    intro y _hy
    refine ⟨univ,univ_mem,0,?_⟩
    rw [Measure.restrict_univ]
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact (hrange z.1 (show PParabolic.spatialLength z.1 ≤ R from le_of_lt hz.1)).1
  obtain ⟨Fcan,hFcan,hFsuper⟩ := PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p Ω hΩ F hFweak hlower
  apply compactPotential_superparabolic_congr_on hFsuper
  intro y hy
  rw [hFcan ⟨y,hy⟩]
  exact PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt Ω hΩ F ⟨y,hy⟩
    ((hFcont y hy).continuousAt (hΩ.mem_nhds hy))

private theorem compact_carrier_inner_radius {n : ℕ} (R b : ℝ) (hR : 0 < R)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S) (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ y ∈ S, y.1 ∈ PParabolic.euclideanBall r := by
  have hΩ : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨χ,_hχ,hcχ,hsχ,_hbχ,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hS hΩ hSΩ
  obtain ⟨M,hM⟩ := (hcχ.isCompact.image continuous_snd).bddAbove
  let T := max b M + 1
  have hsT : tsupport χ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
    intro y hy
    exact ⟨(hsχ hy).1,(hsχ hy).2,by
      have ht := hM (mem_image_of_mem Prod.snd hy)
      dsimp [T]; linarith [le_max_right b M]⟩
  obtain ⟨r,hr,hrR,hsr⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_inner_support_radius R b T hR χ hcχ hsT
  refine ⟨r,hr,hrR,?_⟩
  intro y hy
  apply (hsr _).1
  apply subset_tsupport
  change χ y ≠ 0
  rw [hχone.self_of_nhdsSet y hy]
  norm_num

/-- The source-energy paragraph for one recursive family, with the same
canonical potentials, unique measures, common radial cap and initial strip. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_energy_cap_and_trace {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (U : ℕ → PParabolic.Space n × ℝ → ℝ),
      IsCompact S ∧ S ⊆ PParabolic.Capacity.continuation d ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (h j) ∧ HasCompactSupport (h j) ∧
        tsupport (h j) ⊆ S ∧ d.compactSet ⊆ interior {z | h j z = 1} ∧
        ∀ z, 0 ≤ h j z ∧ h j z ≤ 1) ∧
      (∀ z, Antitone (fun j => h j z)) ∧
      (∀ j, tsupport (h (j+1)) ⊆ interior {z | h j z = 1} ∧
        tsupport (h (j+1)) ⊆ PParabolic.Capacity.continuation d ∩
          Metric.thickening (1 / ((j : ℝ) + 2)) d.compactSet) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (h j) ⊆ O) ∧
      (∀ j, ContinuousOn (U j) (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) (U j) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d, 0 ≤ U j z ∧ U j z ≤ d.height ∧
          d.height * h j z ≤ U j z) ∧
        PParabolic.IsSuperparabolic p (PParabolic.Capacity.continuation d) (fun z => (U j z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z),
          ∀ z ∈ PParabolic.Capacity.continuation d, (U j z : EReal) ≤ v z) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z) z = (U j z : EReal))) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d → U (j+1) z ≤ U j z) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) z ≤
          (U j z : EReal)) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∃ μ : Measure (PParabolic.Capacity.continuation d),
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) (U j) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
            (∫ y in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val y) =
              ∫ y : PParabolic.Capacity.continuation d, φ.val y.val ∂μ) ∧
        (∀ ν : Measure (PParabolic.Capacity.continuation d), IsLocallyFiniteMeasure ν → Measure.Regular ν →
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) (U j) G ∧
            ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
              (∫ y in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val y) =
                ∫ y : PParabolic.Capacity.continuation d, φ.val y.val ∂ν) → ν = μ) ∧
        μ (Subtype.val ⁻¹' S) ≤ ENNReal.ofReal B ∧
        (∀ T : ℝ, d.bottom < T → ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T) (U j) H ∧
          Integrable (fun y => ‖H y‖ ^ p.val)
            (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)) ∧
          (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, ‖H y‖ ^ p.val) ≤
            d.height * (μ (Subtype.val ⁻¹' S)).toReal ∧
          (∫ t in Ioo d.bottom T, ∫ x in PParabolic.euclideanBall d.radius, ‖H (x,t)‖ ^ p.val) =
            (∫ y in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, ‖H y‖ ^ p.val) ∧
          (∫ t in Ioo d.bottom T, ∫ x in PParabolic.euclideanBall d.radius, ‖H (x,t)‖ ^ p.val) ≤
            d.height * (μ (Subtype.val ⁻¹' S)).toReal)) ∧
      (∃ r ε : ℝ, 0 < r ∧ r < d.radius ∧ 0 < ε ∧
        (∀ j y, y ∈ tsupport (h j) → y.1 ∈ PParabolic.euclideanBall r) ∧
        (∀ j y, y ∈ PParabolic.Capacity.continuation d →
          0 ≤ U j y ∧ U j y ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p d.height r d.radius y.1) ∧
        (∀ y ∈ PParabolic.Capacity.continuation d,
          0 ≤ (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) y).toReal ∧
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) y).toReal ≤
            PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p d.height r d.radius y.1 ∧
          0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) y).toReal ∧
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) y).toReal ≤
            PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p d.height r d.radius y.1) ∧
        (∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+ε),
          (∀ j, d.height * h j (x,t) = 0 ∧ U j (x,t) = 0) ∧
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d) (x,t) = 0 ∧
          PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t) = 0)) ∧
      (∀ j, (∀ T : ℝ, d.bottom < T →
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
          MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
              fun x => U j (x,t)) ∧
        (∀ T : ℝ, d.bottom < T →
          tsupport (fun y => d.height * h j y) ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T →
          ∀ y ∈ PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)
              (fun z => d.height * h j z) y = (U j y : EReal))) ∧
      (∀ T : ℝ, d.bottom < T →
        ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
          MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall d.radius)]
              fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ PParabolic.euclideanBall d.radius, d.radius-δ < PParabolic.spatialLength x →
          ∀ t : ℝ, d.bottom < t →
            |(PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal| < ε) := by
  classical
  obtain ⟨h,S,U,hS,hSΩ,hh,hanti,hrec,hevent,hdata,hmono,hrawle,hEnergy⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_recursive_energy_family hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨r,hr,hrR,hSr⟩ := Wiener.Necessity.compact_carrier_inner_radius d.radius d.bottom d.radius_pos S hS hSΩ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    rcases hp with hp | hp
    · exact (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)).trans hp.1
    · exact ((div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).2 (by nlinarith)).trans hp
  let F : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p d.height r d.radius y.1
  have hprops := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p d.height r d.radius d.height_pos.le hr hrR
  obtain ⟨_hFc,_hDiff,_hl,_hr,_hd,_hdb,_hh,_ha,_hg,_hMF,_hMG,hplateau,_hb,
    hrange,_hfr,_hfstrict,_hflux,_hpositive⟩ := hprops
  have hFsuper := Wiener.Necessity.boundary_cap_superparabolic_continuation hn p d.height r d.radius d.bottom
    d.height_pos.le hr hrR hpE
  have hF0 (y : PParabolic.Space n × ℝ) (hy : y ∈ Ω) : 0 ≤ F y :=
    (hrange y.1 (show PParabolic.spatialLength y.1 ≤ d.radius from le_of_lt hy.1)).1
  have hDom (j : ℕ) (y : PParabolic.Space n × ℝ) (hy : y ∈ Ω) : d.height * h j y ≤ F y := by
    by_cases hys : y ∈ tsupport (h j)
    · have hyr : PParabolic.spatialLength y.1 < r := hSr y ((hh j).2.2.1 hys)
      change d.height * h j y ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p d.height r d.radius y.1
      rw [hplateau y.1 hyr.le]
      exact (mul_le_mul_of_nonneg_left ((hh j).2.2.2.2 y).2 d.height_pos.le).trans_eq (mul_one _)
    · rw [image_eq_zero_of_notMem_tsupport hys,mul_zero]
      exact hF0 y hy
  have hUcap (j : ℕ) (y : PParabolic.Space n × ℝ) (hy : y ∈ Ω) : U j y ≤ F y := by
    apply EReal.coe_le_coe_iff.mp
    exact (hdata j).2.2.2.2.1 (fun y => (F y : EReal))
      ⟨hFsuper,fun y hy => ⟨EReal.coe_le_coe_iff.mpr (hF0 y hy),
        EReal.coe_le_coe_iff.mpr (hDom j y hy)⟩⟩ y hy
  let ψ : PParabolic.Space n × ℝ → ℝ := fun y => d.height * h 0 y
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const.mul (hh 0).1
  have hψS : tsupport ψ ⊆ S := fun y hy => (hh 0).2.2.1 (tsupport_mul_subset_right hy)
  have hcψ : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    exact fun y hy => hψS (subset_tsupport (f := ψ) hy)
  have hbψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ d.height := fun y =>
    ⟨mul_nonneg d.height_pos.le ((hh 0).2.2.2.2 y).1,
      (mul_le_mul_of_nonneg_left ((hh 0).2.2.2.2 y).2 d.height_pos.le).trans_eq (mul_one _)⟩
  obtain ⟨V,_hVc,_hVw,_hVb,_hVbottom,_hVlat,_hVtrace,_hVcontact,_hVoff,_hVs,
    _hVmin,hVred,⟨ε,hε,hVzero⟩,_hVdecay⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp d.radius d.bottom d.height
        d.radius_pos d.height_pos.le ψ hψ.continuous hcψ (hψS.trans hSΩ) hbψ
  have hVU : EqOn V (U 0) Ω := by
    intro y hy
    exact EReal.coe_injective ((hVred y hy).1.symm.trans ((hdata 0).2.2.2.2.2 y hy))
  have hUzero (j : ℕ) (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall d.radius)
      (t : ℝ) (ht : t ∈ Ioo d.bottom (d.bottom+ε)) : U j (x,t) = 0 := by
    have hz : (x,t) ∈ Ω := ⟨hx,ht.1⟩
    have hz0 : U 0 (x,t) = 0 := (hVU hz).symm.trans (hVzero x hx t ht)
    have haU : Antitone (fun j => U j (x,t)) := antitone_nat_of_succ_le (fun j => hmono j (x,t) hz)
    exact le_antisymm (hz0 ▸ haU (Nat.zero_le j)) ((hdata j).2.2.1 (x,t) hz).1
  have hBounds := PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d
  have hRaw0 (y : PParabolic.Space n × ℝ) (hy : y ∈ Ω) :
      0 ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) y := hBounds.2.2.1 ⟨y,hy⟩ |>.1
  have hP0 (y : PParabolic.Space n × ℝ) (hy : y ∈ Ω) :
      0 ≤ PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) y := hBounds.2.2.2.1 ⟨y,hy⟩ |>.1
  have hPRaw (y : PParabolic.Space n × ℝ) :
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) y ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) y := by
    apply iSup_le
    intro ρ
    exact iInf_le_of_le ⟨y,PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self y ρ.property.1⟩ le_rfl
  have hRawCoe (y : PParabolic.Space n × ℝ) (hy : y ∈ Ω) :
      ((PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) y).toReal : EReal) =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) y := by
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (hrawle 0 y hy)
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hRaw0 y hy))
  have hPCoe (y : PParabolic.Space n × ℝ) (hy : y ∈ Ω) :
      ((PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) y).toReal : EReal) =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) y := by
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) ((hPRaw y).trans (hrawle 0 y hy))
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hP0 y hy))
  obtain ⟨_hPw,_hPb,_hPμ,hPtrace,_hPstrip,_hPparabolic,hPboundary⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p hp d
  refine ⟨h,S,U,hS,hSΩ,hh,hanti,hrec,hevent,hdata,hmono,hrawle,hEnergy,
    ⟨r,ε,hr,hrR,hε,?_,?_,?_,?_⟩,?_,hPtrace,hPboundary⟩
  · intro j y hy
    exact hSr y ((hh j).2.2.1 hy)
  · intro j y hy
    exact ⟨((hdata j).2.2.1 y hy).1,hUcap j y hy⟩
  · intro y hy
    have hR0 : 0 ≤ (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) y).toReal := by
      apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_zero,hRawCoe y hy]
      exact hRaw0 y hy
    have hRU : (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) y).toReal ≤ U 0 y := by
      apply EReal.coe_le_coe_iff.mp
      rw [hRawCoe y hy]
      exact hrawle 0 y hy
    have hPnonneg : 0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) y).toReal := by
      apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_zero,hPCoe y hy]
      exact hP0 y hy
    have hPraw : (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) y).toReal ≤
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) y).toReal := by
      apply EReal.coe_le_coe_iff.mp
      rw [hPCoe y hy,hRawCoe y hy]
      exact hPRaw y
    exact ⟨hR0,hRU.trans (hUcap 0 y hy),hPnonneg,hPraw.trans (hRU.trans (hUcap 0 y hy))⟩
  · intro x hx t ht
    have hz : (x,t) ∈ Ω := ⟨hx,ht.1⟩
    have hRzero : PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) (x,t) = 0 := by
      apply le_antisymm _ (hRaw0 (x,t) hz)
      have h := hrawle 0 (x,t) hz
      rw [hUzero 0 x hx t ht,EReal.coe_zero] at h
      exact h
    refine ⟨?_,hRzero,le_antisymm ((hPRaw (x,t)).trans hRzero.le) (hP0 (x,t) hz)⟩
    intro j
    refine ⟨le_antisymm ?_ (mul_nonneg d.height_pos.le ((hh j).2.2.2.2 (x,t)).1),hUzero j x hx t ht⟩
    have h := ((hdata j).2.2.1 (x,t) hz).2.2
    rwa [hUzero j x hx t ht] at h

  · intro j
    let ψj : PParabolic.Space n × ℝ → ℝ := fun y => d.height * h j y
    have hψj : ContDiff ℝ (⊤ : ℕ∞) ψj := contDiff_const.mul (hh j).1
    have hψjS : tsupport ψj ⊆ S := fun y hy => (hh j).2.2.1 (tsupport_mul_subset_right hy)
    have hcψj : HasCompactSupport ψj := by
      apply HasCompactSupport.of_support_subset_isCompact hS
      exact fun y hy => hψjS (subset_tsupport (f := ψj) hy)
    have hbψj : ∀ y, 0 ≤ ψj y ∧ ψj y ≤ d.height := fun y =>
      ⟨mul_nonneg d.height_pos.le ((hh j).2.2.2.2 y).1,
        (mul_le_mul_of_nonneg_left ((hh j).2.2.2.2 y).2 d.height_pos.le).trans_eq (mul_one _)⟩
    constructor
    · obtain ⟨V,_hVc,_hVw,_hVb,_hVbottom,_hVlat,hVtrace,_hVcontact,_hVoff,_hVs,
        _hVmin,hVred,_hVstrip,_hVdecay⟩ :=
          PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp d.radius d.bottom d.height
            d.radius_pos d.height_pos.le ψj hψj.continuous hcψj (hψjS.trans hSΩ) hbψj
      have hVU : EqOn V (U j) Ω := fun y hy =>
        EReal.coe_injective ((hVred y hy).1.symm.trans ((hdata j).2.2.2.2.2 y hy))
      intro T hT
      obtain ⟨w,hw,he⟩ := hVtrace T hT
      refine ⟨w,hw,?_⟩
      filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with t ht htI
      filter_upwards [ht,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet] with x hx hxD
      exact hx.trans (hVU ⟨hxD,htI.1⟩)
    · intro T hT hsT
      obtain ⟨_hpE,_u,_v,V,_hsol,_hrep,_hlim,_hVc,_hVw,_hVb,hVred,hVfinite⟩ :=
        PParabolic.Obstacle.Internal.Comparison.smooth_continuation_obstacle_penalized_limit_source hn p hp d.radius d.bottom T d.height
          d.radius_pos hT d.height_pos.le ψj hψj hcψj hsT hbψj
      intro y hy
      exact (hVfinite y hy).symm.trans
        ((hVred y ⟨hy.1,hy.2.1⟩).trans ((hdata j).2.2.2.2.2 y ⟨hy.1,hy.2.1⟩))


end Wiener.Necessity
end
