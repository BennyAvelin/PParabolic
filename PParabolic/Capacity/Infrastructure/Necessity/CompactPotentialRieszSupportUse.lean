/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Measure.Support
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalLimit
import PParabolic.Capacity.Infrastructure.Necessity.CompactContinuityOfReduction
import PParabolic.Capacity.Infrastructure.Necessity.OuterObstacleInclusionLimit
import PParabolic.Capacity.DecreasingCompactCutoffs
import PParabolic.Capacity.Capacity.ReductionRieszSupport
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Obstacle.Penalty.ContinuationObstacle
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

namespace Wiener.Necessity

open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

private theorem real_coe_inf_range_CPC2b {ι : Type*} [Nonempty ι]
    (f : ι → ℝ) (hb : BddBelow (Set.range f)) :
    ((sInf (Set.range f) : ℝ) : EReal) = ⨅ i, (f i : EReal) := by
  apply le_antisymm
  · exact le_iInf fun i => EReal.coe_le_coe_iff.mpr (csInf_le hb ⟨i, rfl⟩)
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : c ≤ sInf (Set.range f) := by
      apply le_csInf (Set.range_nonempty f)
      rintro y ⟨i, rfl⟩
      exact EReal.coe_le_coe_iff.mp (hc'.le.trans (iInf_le _ i))
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc)

private theorem off_source_equation_for_coherent_gradient {n : ℕ}
    (p : PParabolic.Exponent) (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsClosed S)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω u)
    (hOff : PParabolic.IsWeakSolution p (Ω \ S) u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      tsupport φ.val ⊆ Ω \ S →
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) = 0 := by
  let V : Set (PParabolic.Space n × ℝ) := Ω \ S
  have hV : IsOpen V := hΩ.sdiff hS
  have hVΩ : V ⊆ Ω := Set.sdiff_subset
  have hLocalV : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p V u := by
    refine ⟨hLocal.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?_⟩
    intro D hD b c hbc hcompact hsubset
    exact hLocal.2 D hD b c hbc hcompact (hsubset.trans hVΩ)
  have hGonV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V u G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hVΩ le_rfl), ?_⟩
    intro D hD b c hbc hcompact hsubset
    exact hG.2 D hD b c hbc hcompact (hsubset.trans hVΩ)
  obtain ⟨Goff, hGoff, hOffEq⟩ := hOff.2
  intro φ hφ
  let φV : PParabolic.Analysis.smoothTestSubmodule V :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hφ⟩
  have hpair := PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients
    p V hV u hLocalV G Goff hGonV hGoff φV
  have hzeroV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hmem => hy (hφ hmem))
  have hzeroΩ (y : PParabolic.Space n × ℝ) (hy : y ∉ Ω) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hmem => hy (hφ hmem).1)
  have hleft :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV).symm
  calc
    (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) =
        ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := hleft
    _ = ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Goff φV.val y := hpair
    _ = 0 := hOffEq φV

private theorem compactPotential_riesz_support {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃! μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.Capacity.continuation d)
            (fun z => (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle d) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Integrable
              (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p d.radius d.bottom
                  (PParabolic.Capacity.obstacle d) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation d)) ∧
            (∫ z in PParabolic.Capacity.continuation d,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p d.radius d.bottom
                  (PParabolic.Capacity.obstacle d) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
        μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let K : Set (PParabolic.Space n × ℝ) := d.compactSet
  let u : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle d) z).toReal
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKΩ : K ⊆ Ω := by
    intro z hz
    have h := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at h
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨h.1, h.2.1⟩
  obtain ⟨χ, S, hScompact, hSΩ, hχ, hχanti, hχnear⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs Ω hΩ K d.isCompact hKΩ
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => d.height * χ j z
  have hψdata (j : ℕ) :
      Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ Ω ∧
        (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ d.height) ∧
        ∀ z ∈ K, ψ j z = d.height := by
    have hχj := hχ j
    refine ⟨continuous_const.mul hχj.1.continuous, ?_, ?_, ?_, ?_⟩
    · apply HasCompactSupport.of_support_subset_isCompact hScompact
      intro z hz
      exact hχj.2.2.1 (tsupport_mul_subset_right (subset_tsupport (f := ψ j) hz))
    · intro z hz
      exact hSΩ ((hχ j).2.2.1 (tsupport_mul_subset_right hz))
    · intro z
      constructor
      · exact mul_nonneg d.height_pos.le (hχj.2.2.2.2 z).1
      · calc
          d.height * χ j z ≤ d.height * 1 :=
            mul_le_mul_of_nonneg_left (hχj.2.2.2.2 z).2 d.height_pos.le
          _ = d.height := by ring
    · intro z hz
      have hOne : χ j z = 1 := by
        simpa only [Set.mem_ofPred_eq] using interior_subset (hχj.2.2.2.1 hz)
      simp [ψ, hOne]
  have hψanti : ∀ z, Antitone (fun j => ψ j z) := by
    intro z i j hij
    exact mul_le_mul_of_nonneg_left (hχanti z hij) d.height_pos.le
  have hψnear : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O := by
    intro O hO hKO
    filter_upwards [hχnear O hO hKO] with j hj
    exact tsupport_mul_subset_right.trans hj
  have houter := PParabolic.Capacity.Internal.Necessity.continuous_obstacle_outer_limit_raw_source
    hn p hp d.radius d.bottom d.height d.radius_pos d.height_pos
    K d.isCompact ψ hψdata hψanti hψnear hKΩ
  have hPmono (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.balayage p d.radius d.bottom (ψ (j + 1)) z ≤
        PParabolic.balayage p d.radius d.bottom (ψ j) z := houter.1 j z hz
  have hInfRaw (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (⨅ j, PParabolic.balayage p d.radius d.bottom (ψ j) z) =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := by
    simpa [Ω, K, PParabolic.Capacity.continuation, PParabolic.Capacity.obstacle] using houter.2.2.2.2.1 z hz
  have hUresult (j : ℕ) :
      ∃ U : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn U (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
        PParabolic.IsWeakSupersolution p Ω U ∧
        (∀ z ∈ Ω, 0 ≤ U z ∧ U z ≤ d.height ∧ ψ j z ≤ U z) ∧
        (∀ x ∈ closure (PParabolic.euclideanBall d.radius), U (x,d.bottom) = 0) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall d.radius), ∀ t ∈ Ici d.bottom, U (x,t) = 0) ∧
        (∀ T : ℝ, d.bottom < T →
          ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius),
            MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
                fun x => U (x,t)) ∧
        PParabolic.IsWeakSolution p (Ω ∩ {z | ψ j z < U z}) U ∧
        PParabolic.IsWeakSolution p (Ω \ tsupport (ψ j)) U ∧
        PParabolic.IsSuperparabolic p Ω (fun z => (U z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j), ∀ z ∈ Ω,
          (U z : EReal) ≤ v z) ∧
        (∀ z ∈ Ω,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j) z = (U z : EReal) ∧
          PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z =
            (U z : EReal)) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ PParabolic.euclideanBall d.radius,
          ∀ t ∈ Ioo d.bottom (d.bottom + ε), U (x,t) = 0) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ PParabolic.euclideanBall d.radius, d.radius - δ < PParabolic.spatialLength x →
          ∀ t : ℝ, d.bottom < t → |U (x,t)| < ε) := by
    exact PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp
      d.radius d.bottom d.height d.radius_pos d.height_pos.le (ψ j)
      (hψdata j).1 (hψdata j).2.1 (hψdata j).2.2.1 (hψdata j).2.2.2.1
  choose U hUcont hUweak hUrange hUbottom hUlateral hUtrace hUcontact hUoff
      hUsuper hUminimum hUred hUstrip hUlateralNear using hUresult
  have hUbal (j : ℕ) (z : Ω) :
      PParabolic.balayage p d.radius d.bottom (ψ j) z.val =
        (U j z.val : EReal) := by
    change PParabolic.Analysis.Comparison.lowerRegularization Ω
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z.val = _
    exact (hUred j z.val z.property).2
  have hUmono (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : U (j + 1) z ≤ U j z := by
    apply EReal.coe_le_coe_iff.mp
    calc
      (U (j + 1) z : EReal) =
          PParabolic.balayage p d.radius d.bottom (ψ (j + 1)) z :=
        (hUbal (j + 1) ⟨z, hz⟩).symm
      _ ≤ PParabolic.balayage p d.radius d.bottom (ψ j) z := hPmono j z hz
      _ = (U j z : EReal) := hUbal j ⟨z, hz⟩
  have hUanti (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => U j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact hUmono j z hz
  have hUbelow (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      BddBelow (Set.range fun j => U j z) := by
    refine ⟨0, ?_⟩
    rintro y ⟨j, rfl⟩
    exact (hUrange j z hz).1
  let W : PParabolic.Space n × ℝ → ℝ := fun z => sInf (Set.range fun j => U j z)
  have hWlimit (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    change Tendsto (fun j => U j z) atTop (𝓝 (⨅ j, U j z))
    exact tendsto_atTop_ciInf (hUanti z hz) (hUbelow z hz)
  have hWcast (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((W z : ℝ) : EReal) =
        ⨅ j, PParabolic.balayage p d.radius d.bottom (ψ j) z := by
    dsimp [W]
    rw [real_coe_inf_range_CPC2b (fun j => U j z) (hUbelow z hz)]
    apply iInf_congr
    intro j
    exact (hUbal j ⟨z, hz⟩).symm
  have hΩopen : IsOpen Ω := hΩ
  have hAEred := PParabolic.Capacity.Internal.Necessity.compactContinuity_suffCompactApproximation_use
    hn p hp d.radius d.bottom d.height d.radius_pos d.height_pos
    (fun _ : ℕ => K) (fun _ => d.isCompact) K d.isCompact hKΩ
    (fun _ => subset_rfl)
  have hPbound (z : Ω) :
      0 ≤ PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val ∧
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val ≤
          (d.height : EReal) :=
    (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 z
  have huCast (z : Ω) :
      ((u z.val : ℝ) : EReal) =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val := by
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top d.height) (hPbound z).2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hPbound z).1))
  have hWlimitAE : ∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => U j z) atTop (𝓝 (u z)) := by
    filter_upwards [hAEred, ae_restrict_mem hΩopen.measurableSet] with z hAE hz
    have hE : ((W z : ℝ) : EReal) = ((u z : ℝ) : EReal) := by
      calc
        ((W z : ℝ) : EReal) =
            ⨅ j, PParabolic.balayage p d.radius d.bottom (ψ j) z := hWcast z hz
        _ = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := by
          simpa [Ω, K, PParabolic.Capacity.obstacle] using hInfRaw z hz
        _ = PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle d) z := by
              simpa [Ω, K, PParabolic.Capacity.continuation, PParabolic.Capacity.obstacle, iInter_const] using hAE
        _ = ((u z : ℝ) : EReal) := (huCast ⟨z, hz⟩).symm
    have hW : W z = u z := by exact_mod_cast hE
    simpa only [hW] using hWlimit z hz
  have hBoundsAE : ∀ j, ∀ᵐ z ∂volume.restrict Ω,
      0 ≤ U j z ∧ U j z ≤ d.height := by
    intro j
    filter_upwards [ae_restrict_mem hΩopen.measurableSet] with z hz
    exact ⟨(hUrange j z hz).1, (hUrange j z hz).2.1⟩
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j => Classical.choose
    ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hUweak j))
  have hRaw (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j) :=
    Classical.choose_spec
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hUweak j))
  obtain ⟨H, hHraw, _hHproperties, μlim, ν, hμlocal, hμregular, hνregular,
      hμdata, hνdata, hνlim, _hTailSupport⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ d.height U G u
      hRaw hBoundsAE hWlimitAE
  have hSequenceMeasureSupport (j : ℕ) :
      (ν j).support ⊆ {z : Ω | z.val ∈ tsupport (ψ j)} := by
    obtain ⟨Goff, hGoff⟩ := (hUoff j).2
    have hGcoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (U j) (G j) :=
      (hRaw j).1.coherent
    have hOffEq := off_source_equation_for_coherent_gradient p Ω hΩ
      (tsupport (ψ j)) (isClosed_tsupport (ψ j)) (U j) (hUweak j).1
      (hUoff j) (G j) hGcoherent
    have hrepresentation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val y) =
          ∫ y : Ω, φ.val y.val ∂(ν j) := by
      intro φ
      exact (hνdata j φ).2.2
    exact @PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation n
      p hn Ω hΩ (U j) (G j) (ν j) (hνregular j).1 (hνregular j).2 hrepresentation (tsupport (ψ j)) (isClosed_tsupport (ψ j)) hOffEq
  have hOffLimit (φ : PParabolic.Analysis.smoothTestSubmodule Ω)
      (hφ : tsupport φ.val ⊆ Ω \ K) :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y) = 0 := by
    let O : Set (PParabolic.Space n × ℝ) := Ω \ tsupport φ.val
    have hO : IsOpen O := hΩ.sdiff (isClosed_tsupport φ.val)
    have hKO : K ⊆ O := by
      intro z hzK
      refine ⟨hKΩ hzK, ?_⟩
      intro hzφ
      exact (hφ hzφ).2 hzK
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hψnear O hO hKO)
    have hzeroEventually : ∀ᶠ j in atTop,
        (∫ z : Ω, φ.val z.val ∂(ν j)) = 0 := by
      filter_upwards [Filter.eventually_atTop.2 ⟨N, fun j hj => hN j hj⟩] with j hj
      have hνsupport (z : Ω) (hz : z ∈ (ν j).support) : z.val ∈ O := by
        have hsrc := hSequenceMeasureSupport j hz
        exact hj hsrc
      have hzeroAE : (fun z : Ω => φ.val z.val) =ᵐ[ν j] 0 := by
        filter_upwards [@MeasureTheory.Measure.support_mem_ae_of_regular _ _ _ (ν j) (hνregular j).2] with z hz
        exact image_eq_zero_of_notMem_tsupport (fun hmem => (hνsupport z hz).2 hmem)
      exact integral_eq_zero_of_ae hzeroAE
    have hEq :
        (fun j => ∫ z : Ω, φ.val z.val ∂(ν j)) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [hzeroEventually] with j hj
      exact hj
    have hlim0 : Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂(ν j)) atTop (𝓝 0) :=
      (tendsto_congr' hEq).2 tendsto_const_nhds
    have hEqlim := tendsto_nhds_unique hlim0 (hνlim φ)
    rw [(hμdata φ).2.2]
    exact hEqlim.symm
  have hHcoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u H :=
    hHraw.1.coherent
  have hlimitRepresentation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y) =
        ∫ y : Ω, φ.val y.val ∂μlim := fun φ => (hμdata φ).2.2
  have hsupportLimit := @PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation n
    p hn Ω hΩ u H μlim hμlocal hμregular hlimitRepresentation K d.isCompact.isClosed hOffLimit
  obtain ⟨μsource, hμsource, hμsourceUnique⟩ :=
    (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d).2.2.2.2
  have hμlimSource :
      IsLocallyFiniteMeasure μlim ∧ Measure.Regular μlim ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
              (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
              ∫ z : Ω, φ.val z.val ∂μlim) := by
    refine ⟨hμlocal, hμregular, H, hHcoherent, ?_⟩
    intro φ
    exact ⟨(hμdata φ).1, (hμdata φ).2.2⟩
  have hμlimEq : μlim = μsource := hμsourceUnique μlim hμlimSource
  have hsupportSource :
      μsource.support ⊆ {z : Ω | z.val ∈ K} := by
    rw [← hμlimEq]
    exact hsupportLimit
  exact ⟨μsource, ⟨hμsource.1, hμsource.2.1, hμsource.2.2, hsupportSource⟩,
    fun ν hν => hμsourceUnique ν ⟨hν.1, hν.2.1, hν.2.2.1⟩⟩

/-- Shrinking smooth outer obstacles show that the unique Riesz measure of the
compact potential is supported on the compact set. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactContinuity_necPotentials_support_use {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hKjS : ∀ j, Kj j ⊆ S) :
    ∀ j, ∃! μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder R b),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.Analysis.Comparison.continuationCylinder R b)
            (fun z => (PParabolic.balayage p R b
              ((Kj j).indicator (fun _ => a)) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
            Integrable
              (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p R b
                  ((Kj j).indicator (fun _ => a)) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
            (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p R b
                  ((Kj j).indicator (fun _ => a)) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂μ) ∧
        μ.support ⊆
          {z : PParabolic.Analysis.Comparison.continuationCylinder R b | z.val ∈ Kj j} := by
  have htime : IsCompact (Prod.snd '' S) := hS.image continuous_snd
  have hupper := htime.bddAbove
  let top : ℝ := max (b + 1) (sSup (Prod.snd '' S) + 1)
  have hbtop : b < top := by
    dsimp [top]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hStime (z : PParabolic.Space n × ℝ) (hz : z ∈ S) : z.2 < top := by
    have hle : z.2 ≤ sSup (Prod.snd '' S) := le_csSup hupper ⟨z, hz, rfl⟩
    apply lt_of_le_of_lt hle
    dsimp [top]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  intro j
  let d : PParabolic.CapacityDatum n :=
    { radius := R
      bottom := b
      top := top
      height := a
      compactSet := Kj j
      radius_pos := hR
      bottom_lt_top := hbtop
      height_pos := ha
      isCompact := hKj j
      subset := by
        intro z hz
        have hzS := hKjS j hz
        have hzΩ := hSΩ hzS
        change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo b top
        exact ⟨hzΩ.1, hzΩ.2, hStime z hzS⟩ }
  convert Wiener.Necessity.compactPotential_riesz_support hn p hp d using 1 <;> rfl

end Wiener.Necessity
