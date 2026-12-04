/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.OrderClosed
public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.SelectedFrame
public import PParabolic.GeneralReference.WholeSpaceCompactBalayage

import PParabolic.Analysis.Geometry.ComparisonGeometry
import PParabolic.Wiener.Reception.ExistsReceptionSaturationFiniteCumulative.SingularBallExposure
import PParabolic.Wiener.Reception.WholeSpaceCompactBalayageLeCumulativeSingular.ContinuousUniformFamily
import PParabolic.Wiener.Reception.WholeSpaceCompactBalayageLeCumulativeSingular.ContinuousExhaustion
import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageBounds
import PParabolic.Regularity.Entropy.Estimate.LocalGeometry

/-! Proof-specific dyadic reception estimates for whole-space compact balayage. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open PParabolic.GeneralReference
open scoped BigOperators Topology

namespace PParabolic.Internal.TierD.WholeSpaceCompactBalayageLeCumulativeSingular

/-- The fixed
literal finite union of dyadic windows outside an open set is compact. -/
theorem isCompact_dyadic_reception_window_union {n : ℕ}
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (R₀ : ℝ) (_hR₀ : 0 < R₀) (N m : ℕ) (_hN : 1 ≤ N) (_hNm : N ≤ m) :
    IsCompact (⋃ j ∈ Finset.Icc N m,
      Θᶜ ∩ (closure (PParabolic.euclideanBall (n := n) R₀) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j))) := by
  classical
  have hspace : IsCompact (closure (PParabolic.euclideanBall (n := n) R₀)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n R₀
  have hpiece (j : ℕ) : IsCompact
      (Θᶜ ∩ (closure (PParabolic.euclideanBall (n := n) R₀) ×ˢ
        Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j))) := by
    have hband : IsCompact
        (closure (PParabolic.euclideanBall (n := n) R₀) ×ˢ
          Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j)) :=
      hspace.prod isCompact_Icc
    exact hband.of_isClosed_subset
      (hΘ.isClosed_compl.inter hband.isClosed) inter_subset_right
  exact (Finset.Icc N m).isCompact_biUnion (fun j _ => hpiece j)

private theorem global_continuous_reduction_identity {n : ℕ} (p : Exponent)
    (Ψ : Space n × ℝ → ℝ) (V : Space n × ℝ → EReal)
    (hV : V ∈ Supersolutions.Comparison.pointwiseMajorants p univ Ψ)
    (hmin : ∀ v ∈ Supersolutions.Comparison.pointwiseMajorants p univ Ψ, ∀ z, V z ≤ v z) :
    ∀ z, Supersolutions.Comparison.pointwiseReduction p univ Ψ z = V z ∧
      Analysis.Comparison.lowerRegularization univ
        (Supersolutions.Comparison.pointwiseReduction p univ Ψ) z = V z := by
  have hpoint : ∀ z,
      Supersolutions.Comparison.pointwiseReduction p univ Ψ z = V z := by
    intro z
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p univ Ψ, v.val z) = V z
    apply le_antisymm
    · exact iInf_le_of_le ⟨V, hV⟩ le_rfl
    · apply le_iInf
      intro v
      exact hmin v v.property z
  have henv := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
    univ isOpen_univ (Supersolutions.Comparison.pointwiseReduction p univ Ψ)
  intro z
  refine ⟨hpoint z, ?_⟩
  apply le_antisymm
  · exact (henv.2.1 z (Set.mem_univ z)).trans (hpoint z).le
  · exact henv.2.2 V hV.1.1
      (by intro y hy; exact (hpoint y).symm.le) z (Set.mem_univ z)

private theorem whole_space_compact_le_continuous_reduction {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (Ψ : Space n × ℝ → ℝ) (hΨ : ∀ z, 0 ≤ Ψ z)
    (hplateau : ∀ z ∈ K, Ψ z = a) :
    ∀ z, wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z ≤
      Analysis.Comparison.lowerRegularization univ
        (Supersolutions.Comparison.pointwiseReduction p univ Ψ) z := by
  have hobstacle : ∀ z,
      ((K.indicator fun _ : Space n × ℝ => a) z : EReal) ≤ (Ψ z : EReal) := by
    intro z
    by_cases hz : z ∈ K
    · simp [Set.indicator, hz, hplateau z hz]
    · simp [Set.indicator, hz]
      exact hΨ z
  have hmajorants :
      Supersolutions.Comparison.pointwiseMajorants p univ Ψ ⊆
        Supersolutions.Comparison.pointwiseMajorants p univ
          (K.indicator fun _ : Space n × ℝ => a) := by
    intro v hv
    refine ⟨hv.1, ?_⟩
    intro z hz
    exact ⟨(hv.2 z hz).1, (hobstacle z).trans (hv.2 z hz).2⟩
  have hreduction : ∀ z,
      Supersolutions.Comparison.pointwiseReduction p univ
          (K.indicator fun _ : Space n × ℝ => a) z ≤
        Supersolutions.Comparison.pointwiseReduction p univ Ψ z := by
    intro z
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p univ
          (K.indicator fun _ : Space n × ℝ => a), v.val z) ≤
        (⨅ v : Supersolutions.Comparison.pointwiseMajorants p univ Ψ, v.val z)
    apply le_iInf
    intro v
    exact iInf_le_of_le ⟨v.val, hmajorants v.property⟩ le_rfl
  intro z
  change Analysis.Comparison.lowerRegularization univ
      (Supersolutions.Comparison.pointwiseReduction p univ
        (K.indicator fun _ : Space n × ℝ => a)) z ≤
    Analysis.Comparison.lowerRegularization univ
      (Supersolutions.Comparison.pointwiseReduction p univ Ψ) z
  exact Analysis.Comparison.lowerRegularization_mono univ isOpen_univ _ _
    (fun y _ => hreduction y) z (Set.mem_univ z)

/-- (manuscript, `thm:upper-main`, `sec:discussion`):
the selected-frame cumulative estimate passes from the finite dyadic bound to
the literal whole-space compact balayage. -/
theorem whole_space_balayage_le_cumulative_singular {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (hp₂ : p.val < 2) :
    let F := PParabolic.Internal.TierC.tc_c79_selected_frame hn p hp
    ∃ C : ℝ, 0 < C ∧
      ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ)
        (hbΘ : Bornology.IsBounded Θ) (hzero : (0 : Space n × ℝ) ∈ frontier Θ),
      let T : IntrinsicData n p := ⟨Θ, F.L, F.Cstar, hΘ, hbΘ, hzero,
        F.hL, F.hCstar, F.hLsing⟩
      ∀ (a R₀ : ℝ) (ha : 0 < a), 0 < R₀ →
      ∀ (N m : ℕ), 1 ≤ N → N ≤ m →
      let K := ⋃ j ∈ Finset.Icc N m,
        Θᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j))
      ∃ hK : IsCompact K,
        wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha 0 ≤
          ((min a (C * ∑ j ∈ Finset.Icc N m,
            intrinsicWienerTerm hn p hp T a ha j) : ℝ) : EReal) := by
  classical
  obtain ⟨ε, C, hε, hC, hCtwo, hexposure⟩ :=
    PParabolic.Internal.TierC.ExistsReceptionSaturationFiniteCumulative.singular_continuous_exposure_selected
      hn p hp hp₂
  refine ⟨C, hC, ?_⟩
  intro Θ hΘ hbΘ hzero T a R₀ ha hR₀ N m hN hNm K
  have hK : IsCompact K := by
    simpa only [K] using
      isCompact_dyadic_reception_window_union Θ hΘ R₀ hR₀ N m hN hNm
  refine ⟨hK, ?_⟩
  let W : ℝ := ∑ j ∈ Finset.Icc N m,
    intrinsicWienerTerm hn p hp T a ha j
  let q : EReal := wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha 0
  have hqBounds := PParabolic.GeneralReference.wholeSpaceCompactBalayage_bounds
    hn p hp hp₂ K hK a ha 0
  have hqbot : q ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le hqBounds.1)
  have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top a) hqBounds.2
  have hqheight : q.toReal ≤ a := by
    have h := EReal.toReal_le_toReal hqBounds.2 hqbot (EReal.coe_ne_top a)
    simpa only [q, EReal.toReal_coe] using h
  by_cases hlarge : ε * a / 2 ≤ W
  · have hWnonneg : 0 ≤ W :=
      (le_of_lt (by positivity : 0 < ε * a / 2)).trans hlarge
    have hfactor : (2 / ε) * (ε * a / 2) ≤ (2 / ε) * W :=
      mul_le_mul_of_nonneg_left hlarge (le_of_lt (by positivity : 0 < 2 / ε))
    have haScaled : a ≤ (2 / ε) * W := by
      calc
        a = (2 / ε) * (ε * a / 2) := by field_simp [ne_of_gt hε] <;> ring
        _ ≤ (2 / ε) * W := hfactor
    have hCW : a ≤ C * W :=
      haScaled.trans (mul_le_mul_of_nonneg_right hCtwo hWnonneg)
    have hrealFinal : q.toReal ≤ min a (C * W) :=
      le_min hqheight (hqheight.trans hCW)
    exact (EReal.le_coe_toReal hqtop).trans
      (EReal.coe_le_coe_iff.mpr hrealFinal)
  · have hWsmall : W < ε * a / 2 := lt_of_not_ge hlarge
    have hcostReal : q.toReal ≤ C * W := by
      apply le_of_forall_pos_le_add
      intro δ hδ
      let ξ : ℝ := δ / C
      have hξ : 0 < ξ := by dsimp [ξ]; exact div_pos hδ hC
      let η : ℝ := min ξ (ε * a / 4)
      have hη : 0 < η := lt_min hξ (by positivity)
      have hηξ : η ≤ ξ := min_le_left _ _
      have hηcap : η ≤ ε * a / 4 := min_le_right _ _
      have hsmall : W + η < ε * a := by linarith
      let I : Finset ℕ := Finset.range (m - N + 1)
      have hI : I.Nonempty := ⟨0, by simp [I]⟩
      let E : ℕ → Set (Space n × ℝ) := fun i =>
        T.thetaᶜ ∩ (closure (euclideanBall R₀) ×ˢ
          Icc (-4 * intrinsicTime (N + i)) (-2 * intrinsicTime (N + i)))
      obtain ⟨_, _, _, ψ, _, _, _, _, _, hfamily, _,
        Rmin, bmax, c, hRmin, hbmax, hc, href⟩ :=
        hexposure T rfl rfl a R₀ ha hR₀ N m hN hNm η hη hsmall
      have hfamily' : ∀ i ∈ I,
          Continuous (ψ i) ∧ HasCompactSupport (ψ i) ∧
            (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
              ∃ G : Set (Space n × ℝ), IsOpen G ∧ E i ⊆ G ∧
                ∀ z ∈ G, ψ i z = a := by
        intro i hi
        rcases hfamily i hi with
          ⟨_, _, _, hsm, hcompact, _, hbounds, hnear⟩
        exact ⟨hsm.continuous, hcompact, hbounds, hnear⟩
      have hΨdata := PParabolic.Internal.TierD.singular_finite_max_obstacle_data
        a I hI E ψ hfamily'
      rcases hΨdata with ⟨hΨcont, hΨcompact, hΨtsupport, hΨbounds,
        ⟨G, _hGopen, hGsub, hGplateau⟩⟩
      let Ψ : Space n × ℝ → ℝ := I.sup' hI ψ
      have hKsub : K ⊆ ⋃ i ∈ I, E i := by
        intro z hz
        change z ∈ ⋃ j ∈ Finset.Icc N m,
          T.thetaᶜ ∩ (closure (euclideanBall R₀) ×ˢ
            Icc (-4 * intrinsicTime j) (-2 * intrinsicTime j)) at hz
        simp only [Set.mem_iUnion] at hz
        rcases hz with ⟨j, hj, hz⟩
        simp only [Finset.mem_Icc] at hj
        have hjI : j - N ∈ I := by
          simp only [I, Finset.mem_range]
          omega
        have hindex : N + (j - N) = j := by omega
        simp only [Set.mem_iUnion]
        refine ⟨j - N, hjI, ?_⟩
        simpa [E, hindex] using hz
      have hplateau : ∀ z ∈ K, Ψ z = a := by
        intro z hz
        exact hGplateau z (hGsub (hKsub hz))
      have hΨnonneg : ∀ z, 0 ≤ Ψ z := fun z => (hΨbounds z).1
      have hfixed : ∀ R b : ℝ, Rmin ≤ R → b ≤ bmax →
          tsupport Ψ ⊆ spaceTimeCylinder (euclideanBall R) b c ∧
            let Ω := Analysis.Comparison.continuationCylinder (n := n) R b
            ∃ U : Space n × ℝ → ℝ, U 0 ≤ C * (W + η) ∧
              ∀ z ∈ Ω, Supersolutions.Comparison.pointwiseReduction p Ω Ψ z = (U z : EReal) := by
        intro R b hR hb
        obtain ⟨hSupport, U, hUbound, hUred⟩ := href R b hR hb
        exact ⟨hΨtsupport.trans hSupport, U, hUbound, hUred⟩
      have hcontinuation := PParabolic.Internal.TierD.singular_continuation_exhausting_family
        hn p hp a (C * (W + η)) Rmin bmax c (le_of_lt ha) hRmin hbmax hc
        Ψ hΨcont hΨcompact hΨbounds hfixed
      let Ω : ℕ → Set (Space n × ℝ) := fun k =>
        Analysis.Comparison.continuationCylinder (Rmin + k) (bmax - k)
      rcases hcontinuation with
        ⟨hopen, hmono, hcover, horigin, _hsupport, u, hmajor, hupper,
          hmin, _hred, horiginBound⟩
      have htails := PParabolic.Internal.TierD.continuous_reduction_restricted_tails
        hn p hp Ω hopen hmono Ψ a (le_of_lt ha) u hmajor hupper hmin
      rcases htails with ⟨hoverlap, htail⟩
      let V : Space n × ℝ → EReal := fun z =>
        ⨆ k : {k : ℕ // z ∈ Ω k}, u k.val z
      obtain ⟨hVmajor, _hVupper, hVleast, hVlocal⟩ :=
        PParabolic.Internal.TierD.continuous_reduction_exhaustion_glue
          p Ω hopen hmono hcover Ψ a u hmajor hupper hmin hoverlap htail
      have hVbound : V 0 ≤ ((C * (W + η) : ℝ) : EReal) := by
        calc
          V 0 = ⨆ j : ℕ, u (0 + j) 0 := hVlocal 0 0 (horigin 0)
          _ ≤ (C * (W + η) : EReal) := by
            apply iSup_le
            intro j
            exact horiginBound (0 + j)
      have hglobal := global_continuous_reduction_identity p Ψ V hVmajor hVleast
      have hcomparison := whole_space_compact_le_continuous_reduction
        hn p hp hp₂ K hK a ha Ψ hΨnonneg hplateau 0
      have hcompact : q ≤ (C * (W + η) : EReal) := by
        calc
          q ≤ Analysis.Comparison.lowerRegularization univ
              (Supersolutions.Comparison.pointwiseReduction p univ Ψ) 0 := hcomparison
          _ = V 0 := (hglobal 0).2
          _ ≤ ((C * (W + η) : ℝ) : EReal) := hVbound
      have hreal' : q.toReal ≤ C * (W + η) := by
        apply EReal.coe_le_coe_iff.mp
        exact (EReal.coe_toReal_le hqbot).trans hcompact
      have hCη : C * η ≤ δ := by
        calc
          C * η ≤ C * ξ := mul_le_mul_of_nonneg_left hηξ (le_of_lt hC)
          _ = δ := by dsimp [ξ]; field_simp [ne_of_gt hC] <;> ring
      have hslack : C * (W + η) ≤ C * W + δ := by
        calc
          C * (W + η) = C * W + C * η := by ring
          _ ≤ C * W + δ := add_le_add_right hCη (C * W)
      calc
        q.toReal ≤ C * (W + η) := by
          exact hreal'
        _ ≤ C * W + δ := hslack
    have hrealFinal : q.toReal ≤ min a (C * W) := le_min hqheight hcostReal
    exact (EReal.le_coe_toReal hqtop).trans
      (EReal.coe_le_coe_iff.mpr hrealFinal)

end PParabolic.Internal.TierD.WholeSpaceCompactBalayageLeCumulativeSingular
