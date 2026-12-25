/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Analysis.LipschitzBoundary
import PParabolic.Dirichlet.Comparison.LowerObstacleBoundarySeeds
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SubsolutionPoissonModification
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SubsolutionPoissonApproximants
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.Existence
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionLipschitz
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Supersolutions.Majorants
import PParabolic.Supersolutions.Properties
import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
public import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

namespace Wiener.Comparison

private theorem spatialBox_isConnected_source {n : ℕ} (lo hi : PParabolic.Space n)
    (hbox : ∀ i, lo i < hi i) : IsConnected (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  have hne : (PParabolic.Analysis.Comparison.spatialBox lo hi).Nonempty := by
    refine ⟨fun i => (lo i + hi i) / 2, ?_⟩
    intro i
    exact ⟨left_lt_add_div_two.mpr (hbox i), add_div_two_lt_right.mpr (hbox i)⟩
  have hpre : IsPreconnected (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
    have hh := isPreconnected_univ_pi
      (s := fun i : Fin n => Ioo (lo i) (hi i)) (fun _ => isPreconnected_Ioo)
    convert hh using 1
    ext y
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  exact ⟨hne, hpre⟩

private theorem spatialBox_hasLipschitzBoundary_source {n : ℕ} (hn : 2 ≤ n)
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i) :
    PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  have hfaces : ∀ i, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then hi i else lo i) := by
    intro i ⟨j,e⟩ ⟨k,f⟩ heq
    have hj : j = 0 := Fin.eq_zero j
    have hk : k = 0 := Fin.eq_zero k
    subst j
    subst k
    cases e <;> cases f <;> simp_all [ne_of_lt (hbox i), ne_of_gt (hbox i)]
  have hcharts := PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn
    (fun _ : Fin 1 => lo) (fun _ => hi) (fun _ i => hbox i) hfaces
  simpa only [iUnion_const] using hcharts

private theorem continuous_ae_eq_on_open_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : f =ᵐ[volume.restrict U] g) :
    ∀ z ∈ U, f z = g z := by
  intro z hz
  by_contra hne
  have hne' : f z ≠ g z := hne
  have hgap : 0 < |f z - g z| := abs_pos.mpr (sub_ne_zero.mpr hne')
  have hfAt : ContinuousAt f z := (hf z hz).continuousAt (hU.mem_nhds hz)
  have hgAt : ContinuousAt g z := (hg z hz).continuousAt (hU.mem_nhds hz)
  have hdiff : ContinuousAt (fun y => f y - g y) z := hfAt.sub hgAt
  have hnear : {y | 0 < |f y - g y|} ∈ 𝓝 z :=
    hdiff.abs.eventually (Ioi_mem_nhds hgap)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hz) hnear)
  have hballU : Metric.ball z r ⊆ U := by
    intro y hy
    exact (hball hy).1
  have hstrict : ∀ y ∈ Metric.ball z r, 0 < |f y - g y| := by
    intro y hy
    exact (hball hy).2
  have hfalse : ∀ᵐ y ∂volume.restrict (Metric.ball z r), False := by
    filter_upwards [ae_mono (Measure.restrict_mono hballU le_rfl) hfg,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y horder hy
    apply (not_lt_of_ge ?_) (hstrict y hy)
    simp [horder]
  have hzero : volume (Metric.ball z r) = 0 := by
    have hzeroUniv : (volume.restrict (Metric.ball z r)) Set.univ = 0 := by
      simpa using (ae_iff.mp hfalse)
    simpa using hzeroUniv
  exact ((Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hr⟩).ne' hzero)

private theorem weakSolution_subsolution_source {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsWeakSolution p V v) :
    PParabolic.IsWeakSubsolution p V v := by
  rcases hv with ⟨hloc, G, hG, heq⟩
  exact ⟨hloc, G, hG, fun φ _ => (heq φ).le⟩

private theorem weakSolution_supersolution_source {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsWeakSolution p V v) :
    PParabolic.IsWeakSupersolution p V v := by
  rcases hv with ⟨hloc, G, hG, heq⟩
  exact ⟨hloc, G, hG, fun φ _ => (heq φ).symm.le⟩

private theorem weakSolution_congr_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (f g : PParabolic.Space n × ℝ → ℝ) (hf : PParabolic.IsWeakSolution p U f)
    (hfg : ∀ z ∈ U, f z = g z) :
    PParabolic.IsWeakSolution p U g := by
  rcases hf with ⟨hloc, G, hG, heq⟩
  have hAE : f =ᵐ[volume.restrict U] g := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hfg z hz
  have hfull (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
      (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)))
      (hs : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b g G := by
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a b hab hc hs)) _ EventuallyEq.rfl)
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
        ← Measure.volume_eq_prod]
      rfl
    rw [hμ]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
    exact hfg z (hs (subset_closure hz))
  refine ⟨⟨hloc.1.congr hAE, ?_⟩, G, ⟨hG.1, hfull⟩, ?_⟩
  · intro D hD a b hab hc hs
    obtain ⟨z, hz, hshare⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (hfull D hD a b hab hc hs)) hD
      (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hab hc))
    exact ⟨z, hz, hshare.mono (fun _ h => h.1)⟩
  · intro φ
    have hEq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ.val =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p g G φ.val := by
      filter_upwards [hAE] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    rw [← integral_congr_ae hEq]
    exact heq φ

private theorem exists_finite_union_poisson_update {n N : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val ≠ 2) (lo hi : Fin N → PParabolic.Space n)
    (hbox : ∀ j i, lo j i < hi j i) (D : Set (PParabolic.Space n))
    (hDopen : IsOpen D) (hDconn : IsConnected D) (hDbdd : Bornology.IsBounded D)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D) (hD : (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) = D)
    (a b : ℝ) (hab : a < b) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (hKU : closure D ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (i : Fin N) (M : ℝ) (_hM : 0 ≤ M)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hvWeak : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    (hvBound : ∀ z ∈ closure D ×ˢ Icc a b, |v z| ≤ M)
    (hvOrder : ∀ z ∈ closure D ×ˢ Ico a b, (v z : EReal) ≤ u z) :
    ∃ q : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) q ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b, q z = v z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b, (q z : EReal) ≤ u z) ∧
      (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b, v z ≤ q z) ∧
      (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b, |q z| ≤ M) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioc a b,
        PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b v q z = q z) ∧
      ContinuousOn (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b v q)
        (closure D ×ˢ Icc a b) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
        (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b v q) ∧
      (∀ z ∈ closure D ×ˢ Icc a b,
        v z ≤ PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b v q z) ∧
      (∀ z ∈ closure D ×ˢ Icc a b,
        |PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b v q z| ≤ M) ∧
      (∀ z ∈ closure D ×ˢ Ico a b,
        (PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b v q z : EReal) ≤ u z) := by
  classical
  let E := PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)
  have hEopen : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)
  have hEconn : IsConnected E := spatialBox_isConnected_source (lo i) (hi i) (hbox i)
  have hEbdd : Bornology.IsBounded E :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo i) (hi i)).isBounded.subset subset_closure
  have hElip : PParabolic.Analysis.HasLipschitzBoundary E :=
    spatialBox_hasLipschitzBoundary_source hn (lo i) (hi i) (hbox i)
  have hEsub : E ⊆ D := by
    rw [← hD]
    exact subset_iUnion (fun j => PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) i
  let Pbox := PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b
  have hPboxsub : Pbox ⊆ closure D ×ˢ Icc a b := by
    intro z hz
    rcases hz with hbot | hlat
    · have ht : z.2 = a := Set.mem_singleton_iff.mp hbot.2
      exact ⟨closure_mono hEsub hbot.1, by rw [ht]; exact ⟨le_rfl, hab.le⟩⟩
    · exact ⟨closure_mono hEsub (frontier_subset_closure hlat.1), hlat.2⟩
  let f : Pbox → ℝ := fun z => v z.1
  have hfC : Continuous f := by
    have hvc : ContinuousOn v Pbox := hvC.mono hPboxsub
    change Continuous (fun z : Pbox => v z.1)
    exact (continuousOn_iff_continuous_domRestrict).mp hvc
  obtain ⟨q, hqC, hqWeak, hqbd⟩ :=
    PParabolic.Dirichlet.Comparison.exists_continuous_lipschitz_cylinder_solution hn p hpLow hp2 E hEopen hEconn
      hEbdd hElip a b hab f hfC
  have hqbd' : ∀ z ∈ Pbox, q z = v z := by
    intro z hz
    exact hqbd ⟨z, hz⟩
  have hsubbox : E ⊆ D := hEsub
  have hBoxEq : PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b = E ×ˢ Ioo a b := by
    ext z
    simp [PParabolic.Analysis.Comparison.comparisonBox, E, PParabolic.Analysis.Comparison.spatialBox]
  have hBoxSub : PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b ⊆ D ×ˢ Ioo a b := by
    rw [hBoxEq]
    exact Set.prod_mono hEsub subset_rfl
  have hmodify := PParabolic.Dirichlet.Internal.Comparison.subsolution_poisson_modification_from_original_data hn p hpLow hp2
    D hDopen hDconn hDbdd hDlip a b hab (lo i) (hi i) (hbox i) hsubbox
    v hvC hvWeak q hqC hqWeak hqbd'
  rcases hmodify with ⟨_hqgeOpen, hPvC, hPvWeak, _hboundary, hactive, _hcorner⟩
  have hqge : ∀ z ∈ closure E ×ˢ Icc a b, v z ≤ q z :=
    PParabolic.Supersolutions.Internal.Comparison.subsolution_le_box_replacement hn p hpLow hp2 (lo i) (hi i) (hbox i) a b hab
      v q (hvC.mono (Set.prod_mono (closure_mono hEsub) subset_rfl)) hqC
      ((PParabolic.IsWeakSubsolution.Internal.mono_source (hu := hvWeak) hBoxSub)) hqWeak
      (fun z hz => (hqbd' z hz).symm)
  have hqBoundBd : ∀ z ∈ Pbox, |q z| ≤ M := by
    intro z hz
    rw [hqbd' z hz]
    exact hvBound z (hPboxsub hz)
  have hqSub : PParabolic.IsWeakSubsolution p (E ×ˢ Ioo a b) q :=
    weakSolution_subsolution_source p _ q hqWeak
  have hqSuper : PParabolic.IsWeakSupersolution p (E ×ˢ Ioo a b) q :=
    weakSolution_supersolution_source p _ q hqWeak
  have hconstP : PParabolic.IsPParabolic p (E ×ˢ Ioo a b) (fun _ => M) :=
    PParabolic.Equation.Internal.Comparison.constant_parabolic p (E ×ˢ Ioo a b) M
  have hconstC : ContinuousOn (fun _ : PParabolic.Space n × ℝ => M)
      (closure E ×ˢ Icc a b) := continuousOn_const
  have hconstSuper : PParabolic.IsWeakSupersolution p (E ×ˢ Ioo a b)
      (fun _ => M) := weakSolution_supersolution_source p _ _ hconstP.2
  have hupperbd : ∀ z ∈ Pbox, q z ≤ M := by
    intro z hz
    exact (abs_le.mp (hqBoundBd z hz)).2
  have hqUpper := PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2 E hEopen
    hEbdd hElip a b hab q (fun _ => M) hqC hconstC hqSub hconstSuper hupperbd
  have hconstN : PParabolic.IsPParabolic p (E ×ˢ Ioo a b) (fun _ => -M) :=
    PParabolic.Equation.Internal.Comparison.constant_parabolic p (E ×ˢ Ioo a b) (-M)
  have hconstNC : ContinuousOn (fun _ : PParabolic.Space n × ℝ => -M)
      (closure E ×ˢ Icc a b) := continuousOn_const
  have hconstNSub : PParabolic.IsWeakSubsolution p (E ×ˢ Ioo a b)
      (fun _ => -M) := weakSolution_subsolution_source p _ _ hconstN.2
  have hlowerbd : ∀ z ∈ Pbox, -M ≤ q z := by
    intro z hz
    exact (abs_le.mp (hqBoundBd z hz)).1
  have hqLower := PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2 E hEopen
    hEbdd hElip a b hab (fun _ => -M) q hconstNC hqC hconstNSub hqSuper hlowerbd
  have hqBound : ∀ z ∈ closure E ×ˢ Icc a b, |q z| ≤ M := by
    intro z hz
    have hhi := hqUpper.1 z hz
    have hlo := hqLower.1 z hz
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hqleu : ∀ z ∈ E ×ˢ Ioo a b, (q z : EReal) ≤ u z := by
    rintro z ⟨hx, ht⟩
    obtain ⟨c, htc, hcb⟩ := exists_between ht.2
    have hac : a < c := ht.1.trans htc
    have hsmall : closure (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a c) ⊆ U := by
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure (lo i) (hi i) hac]
      intro y hy
      apply hKU
      exact ⟨closure_mono hEsub hy.1,
        ⟨hy.2.1, le_trans hy.2.2 hcb.le⟩⟩
    have hqWeakAB : PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) q := by
      rw [hBoxEq]
      exact hqWeak
    have hqContAB : ContinuousOn q (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) := by
      apply hqC.mono
      intro y hy
      exact ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
    have hparabolic : PParabolic.IsPParabolic p
        (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a c) q := by
      apply PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b)
        (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a c) ?_ q ⟨hqContAB, hqWeakAB⟩
      · intro y hy
        exact ⟨hy.1, hy.2.1, hy.2.2.trans hcb⟩
    have hbdshort : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a c,
        (q y : EReal) ≤ u y := by
      intro y hy
      have hyfull : y ∈ Pbox := by
        rcases hy with hbot | hlat
        · exact Or.inl hbot
        · exact Or.inr ⟨hlat.1, ⟨hlat.2.1, le_trans hlat.2.2 hcb.le⟩⟩
      have hyorder : y ∈ closure D ×ˢ Ico a b := by
        rcases hy with hbot | hlat
        · have hta : y.2 = a := Set.mem_singleton_iff.mp hbot.2
          refine ⟨closure_mono hEsub hbot.1, ?_⟩
          rw [Set.mem_Ico, hta]
          exact ⟨le_rfl, hab⟩
        · exact ⟨closure_mono hEsub (frontier_subset_closure hlat.1),
            ⟨hlat.2.1, hlat.2.2.trans_lt hcb⟩⟩
      rw [hqbd' y hyfull]
      exact hvOrder y hyorder
    have hshort := hu.2.2.2 (lo i) (hi i) a c (hbox i) hac hsmall q
      (hqC.mono (by
        rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure (lo i) (hi i) hac]
        exact Set.prod_mono subset_rfl (Icc_subset_Icc_right hcb.le)))
      hparabolic hbdshort
    exact hshort z ⟨hx, ht.1, htc⟩
  let Pv := PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b v q
  have hvlePv : ∀ z ∈ closure D ×ˢ Icc a b, v z ≤ Pv z := by
    intro z hz
    by_cases ha : z.1 ∈ E ∧ z.2 ∈ Ioc a b
    · have hcondition : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ∧
          a < z.2 ∧ z.2 ≤ b := by simpa [E, mem_Ioc] using ha
      have hpaste : Pv z = max (v z) (q z) := by
        simp [Pv, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hcondition]
      rw [hpaste]
      exact le_max_left _ _
    · have hcondition : ¬(z.1 ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ∧
          a < z.2 ∧ z.2 ≤ b) := by simpa [E, mem_Ioc] using ha
      have hpaste : Pv z = v z := by
        simp [Pv, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hcondition]
      rw [hpaste]
  have hPvEqQ : ∀ z ∈ E ×ˢ Ioc a b, Pv z = q z := by
    simpa only [E] using hactive
  have hPvBound : ∀ z ∈ closure D ×ˢ Icc a b, |Pv z| ≤ M := by
    intro z hz
    by_cases ha : z.1 ∈ E ∧ z.2 ∈ Ioc a b
    · have hzE : z ∈ closure E ×ˢ Icc a b :=
        ⟨subset_closure ha.1, ha.2.1.le, ha.2.2⟩
      have hcondition : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ∧
          a < z.2 ∧ z.2 ≤ b := by simpa [E, mem_Ioc] using ha
      have hpaste : Pv z = max (v z) (q z) := by
        simp [Pv, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hcondition]
      rw [hpaste]
      simpa only [max_self] using
        (PParabolic.Dirichlet.Internal.Comparison.abs_max_of_abs_bounds (v z) (q z) M M (hvBound z hz) (hqBound z hzE))
    · have hcondition : ¬(z.1 ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ∧
          a < z.2 ∧ z.2 ≤ b) := by simpa [E, mem_Ioc] using ha
      have hpaste : Pv z = v z := by
        simp [Pv, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hcondition]
      rw [hpaste]
      exact hvBound z hz
  have hPvOrder : ∀ z ∈ closure D ×ˢ Ico a b, (Pv z : EReal) ≤ u z := by
    intro z hz
    by_cases ha : z.1 ∈ E ∧ z.2 ∈ Ioc a b
    · have hzactive : z ∈ E ×ˢ Ioo a b := ⟨ha.1, ⟨ha.2.1, hz.2.2⟩⟩
      have hqorder := hqleu z hzactive
      have hqge' := hqge z ⟨subset_closure ha.1, ha.2.1.le, ha.2.2⟩
      have hcondition : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ∧
          a < z.2 ∧ z.2 ≤ b := by simpa [E, mem_Ioc] using ha
      have hpaste : Pv z = max (v z) (q z) := by
        simp [Pv, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hcondition]
      rw [hpaste]
      have hmax : max (v z) (q z) = q z := max_eq_right hqge'
      rw [hmax]
      exact hqorder
    · have hcondition : ¬(z.1 ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ∧
          a < z.2 ∧ z.2 ≤ b) := by simpa [E, mem_Ioc] using ha
      have hpaste : Pv z = v z := by
        simp [Pv, PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hcondition]
      rw [hpaste]
      exact hvOrder z hz
  exact ⟨q, hqC, hqWeak, hqbd', hqleu, hqge, hqBound, hPvEqQ, hPvC, hPvWeak,
    hvlePv, hPvBound, hPvOrder⟩

/-- The reduction attains the obstacle's exact maximum on the closed comparison cylinder. -/
private theorem finite_union_exact_max_reduction_source {n N : ℕ}
    (p : PParabolic.Exponent) (lo hi : Fin N → PParabolic.Space n)
    (hconn : IsConnected (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (a b : ℝ) (hab : a < b) (U : Set (PParabolic.Space n × ℝ))
    (hKU : closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hc : ContinuousOn h
      (closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b)))
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z) :
    ∃ m : ℝ, (∃ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        h z = m) ∧
      (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b, h z ≤ m) ∧
      PParabolic.IsSuperparabolic p U (fun z => min (u z) (m : EReal)) ∧
      (∀ z, min (u z) (m : EReal) ≤ (m : EReal)) ∧
      (∃ lclip : ℝ, ∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        (lclip : EReal) < min (u z) (m : EReal)) ∧
      (∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
          (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
        (h z : EReal) ≤ min (u z) (m : EReal)) ∧
      (∃ l : ℝ, ∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        (l : EReal) < u z) := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hDopen : IsOpen D := by
    change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hDbdd : Bornology.IsBounded D := by
    change Bornology.IsBounded (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    exact Bornology.isBounded_iUnion.mpr (fun j =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hclosure : closure (D ×ˢ Ioo a b) = K := by
    dsimp [K]
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact hDbdd.isCompact_closure.prod isCompact_Icc
  have hKU' : K ⊆ U := by
    rw [← hclosure]
    simpa only [D] using hKU
  have hcK : ContinuousOn h K := by
    rw [← hclosure]
    simpa only [D] using hc
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hconn.1
    exact ⟨(x, a), subset_closure hx, ⟨le_rfl, hab.le⟩⟩
  have hPsub : P ⊆ K := by
    rintro z (hbot | hlat)
    · rcases hbot with ⟨hx, ht⟩
      have hta : z.2 = a := Set.mem_singleton_iff.mp ht
      exact ⟨hx, by rw [hta]; exact ⟨le_rfl, hab.le⟩⟩
    · exact ⟨frontier_subset_closure hlat.1, hlat.2⟩
  obtain ⟨m, hattained, hmax, huclip, hclipUpper, hclipLower, hiff⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.superparabolic_min_constant_and_compact_bounds p U K u hu hKcompact hKU'
      h hcK hKne
  obtain ⟨l, hlower⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.superparabolic_compact_strict_lower_bound p U K u hu hKcompact hKU'
  refine ⟨m, ?_, hmax, huclip, hclipUpper, ?_, ?_, ⟨l, hlower⟩⟩
  · obtain ⟨z, hz, heq⟩ := hattained
    exact ⟨z, by simpa [K, D] using hz, heq⟩
  · exact hclipLower
  · intro z hz
    have hzP : z ∈ P := by simpa [P, D] using hz
    have hzK : z ∈ K := hPsub hzP
    exact (hiff z hzK).mp (hbd z (by simpa [P, D] using hzP))

/-- A bounded weak lower-obstacle seed exists on a closed finite-union cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_finite_union_lower_seed_source {n N : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n) (_hbox : ∀ j i, lo j i < hi j i)
    (hconn : IsConnected (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (hlip : PParabolic.Analysis.HasLipschitzBoundary (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (a b : ℝ) (hab : a < b) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hc : ContinuousOn h
      (closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b)))
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ) :
    let P : Set (PParabolic.Space n × ℝ) :=
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b)
    ∃ v₀ : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v₀
        (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b) ∧
      (∃ M : ℝ, ∀ z ∈
        closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b, |v₀ z| ≤ M) ∧
      PParabolic.IsWeakSubsolution p
        ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) v₀ ∧
      (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        (v₀ z : EReal) ≤ u z) ∧
      (∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
        h z - δ ≤ v₀ z) ∧
      (∃ S : Finset P,
        ∃ hS : S.Nonempty,
        ∃ seed : P → (PParabolic.Space n × ℝ → ℝ),
        ∃ radius : P → ℝ,
          (∀ z, ContinuousOn (seed z)
              (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b) ∧
            (∃ M : ℝ, ∀ y ∈
              closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
              |seed z y| ≤ M) ∧
            PParabolic.IsWeakSubsolution p
              ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) (seed z) ∧
            (∀ y ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
              (seed z y : EReal) ≤ u y) ∧ h z.1 - δ < seed z z.1) ∧
          (∀ z, 0 < radius z ∧ ∀ y ∈ Metric.ball z.1 (radius z),
            y ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b →
              h y - δ < seed z y) ∧
          P ⊆ ⋃ z : P, ⋃ (_ : z ∈ S), Metric.ball z.1 (radius z) ∧
          ∀ y, v₀ y = Finset.sup' S hS (fun z => seed z y)) := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let P : Set (PParabolic.Space n × ℝ) := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hDopen : IsOpen D := by
    change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hDbdd : Bornology.IsBounded D := by
    change Bornology.IsBounded (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    exact Bornology.isBounded_iUnion.mpr (fun j =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hclosure : closure (D ×ˢ Ioo a b) = K := by
    dsimp [K]
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hKU' : K ⊆ U := by
    rw [← hclosure]
    simpa only [D] using hKU
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact hDbdd.isCompact_closure.prod isCompact_Icc
  have hcK : ContinuousOn h K := by
    rw [← hclosure]
    simpa only [D] using hc
  have hPsub : P ⊆ K := by
    rintro z (hbot | hlat)
    · rcases hbot with ⟨hx, ht⟩
      have hta : z.2 = a := Set.mem_singleton_iff.mp ht
      exact ⟨hx, by rw [hta]; exact ⟨le_rfl, hab.le⟩⟩
    · exact ⟨frontier_subset_closure hlat.1, hlat.2⟩
  have hPclosed : IsClosed P := by
    dsimp [P]
    exact (isClosed_closure.prod isClosed_singleton).union
      (isClosed_frontier.prod isClosed_Icc)
  have hPcompact : IsCompact P := hKcompact.of_isClosed_subset hPclosed hPsub
  have hPne : P.Nonempty := by
    obtain ⟨x, hx⟩ := hconn.1
    refine ⟨(x, a), Or.inl ⟨subset_closure hx, ?_⟩⟩
    simp
  obtain ⟨Mh, hMh⟩ := hKcompact.exists_bound_of_continuousOn hcK
  have hMh0 : ∀ z ∈ K, h z ≤ Mh := by
    intro z hz
    have hb := hMh z hz
    rw [Real.norm_eq_abs] at hb
    exact (abs_le.mp hb).2
  let uclip : PParabolic.Space n × ℝ → EReal := fun z => min (u z) (Mh : EReal)
  have huclip : PParabolic.IsSuperparabolic p U uclip := by
    simpa only [uclip] using hu.min (PParabolic.IsSuperparabolic.const p U hU Mh)
  have hbdclip : ∀ z ∈ P, (h z : EReal) ≤ uclip z := by
    intro z hz
    have hzK := hPsub hz
    have hleft := hbd z hz
    have hright : (h z : EReal) ≤ (Mh : EReal) :=
      EReal.coe_le_coe_iff.mpr (hMh0 z hzK)
    exact le_min hleft hright
  obtain ⟨mlo, _hmlo, hmlower⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_compact_lower_bound_and_boundary_seeds
    hn p hp D hDopen hDbdd hlip U hU a b hab hKU' uclip huclip h hcK hbdclip
    δ hδ
  have hlocalSeed : ∀ z : P, ∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v K ∧ (∃ M : ℝ, ∀ y ∈ K, |v y| ≤ M) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v ∧
      (∀ y ∈ K, (v y : EReal) ≤ uclip y) ∧ h z.1 - δ < v z.1 := by
    intro z
    exact hmlower z.1 z.2
  let seed : P → PParabolic.Space n × ℝ → ℝ := fun z => Classical.choose (hlocalSeed z)
  have hseed (z : P) := Classical.choose_spec (hlocalSeed z)
  have hballSeed (z : P) : ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball z.1 r, y ∈ K → h y - δ < seed z y := by
    have hdiffC : ContinuousOn (fun y => seed z y - h y + δ) K :=
      (hseed z).1.sub hcK |>.add continuousOn_const
    have hdiffAt : ContinuousWithinAt (fun y => seed z y - h y + δ) K z.1 :=
      hdiffC z.1 (hPsub z.2)
    have hcenter : 0 < seed z z.1 - h z.1 + δ := by
      linarith [(hseed z).2.2.2.2]
    have hevent : {y | 0 < seed z y - h y + δ} ∈ 𝓝[K] z.1 :=
      hdiffAt.eventually (Ioi_mem_nhds hcenter)
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hevent
    obtain ⟨r, hr, hballV⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨r, hr, ?_⟩
    intro y hy hKy
    have hyV : y ∈ V := hballV hy
    have hypos := hVsub ⟨hyV, hKy⟩
    change 0 < seed z y - h y + δ at hypos
    linarith
  let radius : P → ℝ := fun z => Classical.choose (hballSeed z)
  have hradius (z : P) : 0 < radius z ∧
      ∀ y ∈ Metric.ball z.1 (radius z), y ∈ K → h y - δ < seed z y :=
    Classical.choose_spec (hballSeed z)
  have hballsOpen (z : P) : IsOpen (Metric.ball z.1 (radius z)) := Metric.isOpen_ball
  have hballCover : P ⊆ ⋃ z : P, Metric.ball z.1 (radius z) := by
    intro y hy
    let z : P := ⟨y, hy⟩
    exact Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hradius z).1⟩
  obtain ⟨S, hScover⟩ := hPcompact.elim_finite_subcover
    (fun z : P => Metric.ball z.1 (radius z)) hballsOpen hballCover
  have hSne : S.Nonempty := by
    by_contra hS0
    have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS0
    rcases hPne with ⟨y, hy⟩
    have h := hScover hy
    simp [hempty] at h
  let seeds : P → PParabolic.Space n × ℝ → ℝ := seed
  let v₀ : PParabolic.Space n × ℝ → ℝ :=
    fun z => Finset.sup' S hSne (fun i => seeds i z)
  have hv₀C : ContinuousOn v₀ K := by
    exact ContinuousOn.finset_sup'_apply hSne (fun i _ => (hseed i).1)
  have hv₀weak :
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀ := by
    have hc : ∀ i ∈ S, ContinuousOn (seeds i) (D ×ˢ Ioo a b) :=
      fun i _ => (hseed i).1.mono (by
        intro z hz
        exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
    have hw : ∀ i ∈ S,
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) (seeds i) :=
      fun i _ => (hseed i).2.2.1
    exact PParabolic.IsWeakSubsolution.Internal.finset_max_on_cylinder p S hSne
      hDopen hab seeds hw
  have hv₀bound : ∃ M : ℝ, ∀ z ∈ K, |v₀ z| ≤ M := by
    obtain ⟨M, hM⟩ := hKcompact.exists_bound_of_continuousOn hv₀C
    refine ⟨M, ?_⟩
    intro z hz
    have hb := hM z hz
    rw [Real.norm_eq_abs] at hb
    exact hb
  have hv₀le : ∀ z ∈ K, (v₀ z : EReal) ≤ u z := by
    intro z hz
    have hleClip : (v₀ z : EReal) ≤ uclip z := by
      apply Finset.sup'_induction hSne (fun i => seeds i z)
        (p := fun w : ℝ => (w : EReal) ≤ uclip z)
      · intro x hx y hy
        change max (x : EReal) (y : EReal) ≤ uclip z
        exact max_le hx hy
      · intro i hi
        exact (hseed i).2.2.2.1 z hz
    exact hleClip.trans (min_le_left _ _)
  have hv₀bd : ∀ z ∈ P, h z - δ ≤ v₀ z := by
    intro z hz
    have hcover := hScover hz
    rcases Set.mem_iUnion.mp hcover with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨hiS, hiz⟩
    have hzK := hPsub hz
    have hseedGain := (hradius i).2 z hiz hzK
    have hle : seed i z ≤ v₀ z := by
      dsimp [v₀, seeds]
      exact Finset.le_sup' (fun j => seed j z) hiS
    exact le_of_lt hseedGain |>.trans hle
  refine ⟨v₀, hv₀C, hv₀bound, hv₀weak, hv₀le, hv₀bd, ?_⟩
  refine ⟨S, hSne, seed, radius, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨(hseed z).1, (hseed z).2.1, (hseed z).2.2.1, ?_⟩
    refine ⟨?_, (hseed z).2.2.2.2⟩
    intro y hy
    exact ((hseed z).2.2.2.1 y hy).trans (min_le_left _ _)
  · intro z
    exact hradius z
  · simpa only [P] using hScover
  · intro y
    rfl

structure _root_.PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a b M : ℝ) (u : PParabolic.Space n × ℝ → EReal)
    (v₀ : PParabolic.Space n × ℝ → ℝ) (P : Set (PParabolic.Space n × ℝ)) where
  value : PParabolic.Space n × ℝ → ℝ
  continuous : ContinuousOn value (closure D ×ˢ Icc a b)
  subsolution : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) value
  bounded : ∀ z ∈ closure D ×ˢ Icc a b, |value z| ≤ M
  below : ∀ z ∈ closure D ×ˢ Ico a b, (value z : EReal) ≤ u z
  fixedBoundary : ∀ z ∈ P, value z = v₀ z

private theorem exists_finite_union_step_state {n N : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val ≠ 2) (lo hi : Fin N → PParabolic.Space n)
    (hbox : ∀ j i, lo j i < hi j i) (D : Set (PParabolic.Space n))
    (hDopen : IsOpen D) (hDconn : IsConnected D) (hDbdd : Bornology.IsBounded D)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D) (hD : (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) = D)
    (a b : ℝ) (hab : a < b) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure D ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (M : ℝ) (hM : 0 ≤ M)
    (v₀ : PParabolic.Space n × ℝ → ℝ)
    (s : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀
      ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b))) (i : Fin N) :
    ∃ t : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀
        ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)),
      ∃ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) q ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b, q z = s.value z) ∧
        (∀ c, a < c → c < b →
          ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioc a c, (q z : EReal) ≤ u z) ∧
        (∀ c, a < c → c < b →
          ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a c, (q z : EReal) ≤ u z) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b, |q z| ≤ M) ∧
        (∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b, s.value z ≤ q z) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioc a b, t.value z = q z) ∧
        (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) → t.value z = s.value z) ∧
        (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i), t.value (x,b) = q (x,b)) ∧
        (∀ z ∈ closure D ×ˢ Icc a b, s.value z ≤ t.value z) := by
  obtain ⟨q, hqC, hqWeak, hqbd, hqleu, hqge, hqBound, hPvEqQ, hPvC, hPvWeak,
      hvlePv, hPvBound, hPvOrder⟩ :=
    exists_finite_union_poisson_update hn p hpLow hp2 lo hi hbox D hDopen hDconn
      hDbdd hDlip hD a b hab U hU hKU u hu i M hM s.value s.continuous
      s.subsolution s.bounded s.below
  have hfixed : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b s.value q z = s.value z := by
    intro z hz
    rcases hz with hbot | hlat
    · rcases hbot with ⟨_, ht⟩
      have hta : z.2 = a := Set.mem_singleton_iff.mp ht
      simp [PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hta]
    · rcases hlat with ⟨hxfront, ht⟩
      have hxfront' := hxfront
      rw [hDopen.frontier_eq] at hxfront'
      have hxnotD : z.1 ∉ D := hxfront'.2
      have hxnotE : z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) := by
        intro hxE
        apply hxnotD
        rw [← hD]
        exact Set.mem_iUnion.mpr ⟨i, hxE⟩
      simp [PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hxnotE]
  have houtside : ∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) →
      PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b s.value q z = s.value z := by
    intro z hz
    simp [PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hz]
  have hterminal : ∀ x ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i),
      PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b s.value q (x,b) = q (x,b) := by
    intro x hx
    have htime : b ∈ Ioc a b := ⟨hab, le_rfl⟩
    have hge : s.value (x,b) ≤ q (x,b) :=
      hqge (x,b) ⟨subset_closure hx, ⟨hab.le, le_rfl⟩⟩
    simp [PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste, hx, htime, max_eq_right hge]
  refine ⟨
    { value := PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b s.value q
      continuous := hPvC
      subsolution := hPvWeak
      bounded := hPvBound
      below := hPvOrder
      fixedBoundary := fun z hz => (hfixed z hz).trans (s.fixedBoundary z hz) },
    q, hqC, hqWeak, ?_, ?_, ?_, hqBound, ?_, ?_, ?_, ?_, hvlePv⟩
  · intro z hz
    exact hqbd z hz
  · intro c hac hcb z hz
    exact hqleu z ⟨hz.1, ⟨hz.2.1, hz.2.2.trans_lt hcb⟩⟩
  · intro c hac hcb z hz
    have hEi : PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ⊆ D := by
      rw [← hD]
      exact Set.subset_iUnion (fun j : Fin N => PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) i
    have hzFull : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b := by
      rcases hz with hbot | hlat
      · exact Or.inl hbot
      · exact Or.inr ⟨hlat.1, ⟨hlat.2.1, le_trans hlat.2.2 hcb.le⟩⟩
    rw [hqbd z hzFull]
    apply s.below
    rcases hz with hbot | hlat
    · exact ⟨closure_mono hEi hbot.1,
        by have ht : z.2 = a := Set.mem_singleton_iff.mp hbot.2; rw [ht]; exact ⟨le_rfl, hab⟩⟩
    · exact ⟨closure_mono hEi
          (frontier_subset_closure hlat.1),
        ⟨hlat.2.1, lt_of_le_of_lt hlat.2.2 hcb⟩⟩
  · intro z hz
    exact hqge z hz
  · intro z hz
    exact hPvEqQ z hz
  · intro z hz
    change PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b s.value q z = s.value z
    exact houtside z hz
  · intro x hx
    change PParabolic.Dirichlet.Internal.Comparison.poissonModificationPaste (lo i) (hi i) a b s.value q (x,b) = q (x,b)
    exact hterminal x hx

private theorem exists_finite_union_cycle_states {n N : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val ≠ 2) (lo hi : Fin N → PParabolic.Space n)
    (hbox : ∀ j i, lo j i < hi j i) (D : Set (PParabolic.Space n))
    (hDopen : IsOpen D) (hDconn : IsConnected D) (hDbdd : Bornology.IsBounded D)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D) (hD : (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) = D)
    (a b : ℝ) (hab : a < b) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure D ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (M : ℝ) (hM : 0 ≤ M) (v₀ : PParabolic.Space n × ℝ → ℝ)
    (hv₀C : ContinuousOn v₀ (closure D ×ˢ Icc a b))
    (hv₀weak : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v₀)
    (hv₀bound : ∀ z ∈ closure D ×ˢ Icc a b, |v₀ z| ≤ M)
    (hv₀order : ∀ z ∈ closure D ×ˢ Ico a b, (v₀ z : EReal) ≤ u z) :
    ∃ hN : 0 < N, ∃ states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀
        ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)),
      (states 0).value = v₀ ∧
      ∀ k, ∃ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.comparisonBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b) q ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b,
          q z = (states k).value z) ∧
        (∀ c, a < c → c < b →
          ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a c,
            (q z : EReal) ≤ u z) ∧
      (∀ c, a < c → c < b →
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a c,
          (q z : EReal) ≤ u z) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
          (states (k + 1)).value z = q z) ∧
        (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) →
          (states (k + 1)).value z = (states k).value z) ∧
        (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)),
          (states (k + 1)).value (x,b) = q (x,b)) ∧
        (∀ z ∈ closure D ×ˢ Icc a b,
          (states k).value z ≤ (states (k + 1)).value z) := by
  classical
  have hN : 0 < N := by
    by_contra hN
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
    obtain ⟨x, hx⟩ := hDconn.1
    rw [← hD] at hx
    subst N
    simp at hx
  let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  let s₀ : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀ P :=
    { value := v₀
      continuous := hv₀C
      subsolution := hv₀weak
      bounded := hv₀bound
      below := hv₀order
      fixedBoundary := fun _ _ => rfl }
  let idx : ℕ → Fin N := fun k => ⟨k % N, Nat.mod_lt _ hN⟩
  let nextWitness : ∀ (s : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀ P) (i : Fin N),
      ∃ t : PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀ P,
        ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a b) ∧
          PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) q ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a b, q z = s.value z) ∧
          (∀ c, a < c → c < b →
            ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioc a c, (q z : EReal) ≤ u z) ∧
        (∀ c, a < c → c < b →
          ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a c, (q z : EReal) ≤ u z) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioc a b, t.value z = q z) ∧
          (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) → t.value z = s.value z) ∧
          (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i), t.value (x,b) = q (x,b)) ∧
          (∀ z ∈ closure D ×ˢ Icc a b, s.value z ≤ t.value z) :=
    fun s i => by
      obtain ⟨t, q, hqC, hqWeak, hqbd, hqleu, hqbdShort, _hqBound, _hqge,
        hactive, houtside, hterminal, hmono⟩ :=
        exists_finite_union_step_state hn p hpLow hp2 lo hi hbox D
          hDopen hDconn hDbdd hDlip hD a b hab U hU hKU u hu M hM v₀ s i
      exact ⟨t, q, hqC, hqWeak, hqbd, hqleu, hqbdShort,
        hactive, houtside, hterminal, hmono⟩
  let states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀ P := fun k =>
    Nat.rec s₀ (fun j prev => Classical.choose (nextWitness prev (idx j))) k
  have hstatesZero : states 0 = s₀ := rfl
  have hstatesSucc (k : ℕ) :
      states (k + 1) = Classical.choose (nextWitness (states k) (idx k)) := rfl
  refine ⟨hN, states, ?_, ?_⟩
  · simpa [s₀] using congrArg PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState.value hstatesZero
  · intro k
    rcases Classical.choose_spec (nextWitness (states k) (idx k)) with
      ⟨q, hqC, hqWeak, hqbd, hqleu, hqbdShort,
        hactive, houtside, hterminal, hmono⟩
    refine ⟨q, hqC, hqWeak, hqbd, hqleu, hqbdShort, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [hstatesSucc]
      exact hactive z hz
    · intro z hz
      rw [hstatesSucc]
      exact houtside z hz
    · intro x hx
      rw [hstatesSucc]
      exact hterminal x hx
    · intro z hz
      rw [hstatesSucc]
      exact hmono z hz

/-- Cyclic replacements preserve terminal traces and the identity outside the active box. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.finite_union_cycle_source {n N : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hconn : IsConnected (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (hlip : PParabolic.Analysis.HasLipschitzBoundary (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (v₀ : PParabolic.Space n × ℝ → ℝ) (M₀ : ℝ)
    (hv₀C : ContinuousOn v₀
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hM₀ : ∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
      |v₀ z| ≤ M₀)
    (hv₀weak : PParabolic.IsWeakSubsolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) v₀)
    (hv₀order : ∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
      (v₀ z : EReal) ≤ u z)
    (_h : PParabolic.Space n × ℝ → ℝ) (_δ : ℝ)
    (_hv₀boundary : ∀ z ∈
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      _h z - _δ ≤ v₀ z) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        |v₀ z| ≤ M) ∧
      ∃ hN : 0 < N, ∃ states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p
        (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) a b M u v₀
        ((closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
          (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b)),
        (states 0).value = v₀ ∧
        ∀ k, ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.comparisonBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
              (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b) q ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b,
            q z = (states k).value z) ∧
          (∀ c, a < c → c < b →
            ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
              (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a c,
              (q z : EReal) ≤ u z) ∧
          (∀ c, a < c → c < b →
            ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
              (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a c,
              (q z : EReal) ≤ u z) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
            (states (k + 1)).value z = q z) ∧
          (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) →
            (states (k + 1)).value z = (states k).value z) ∧
          (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)),
            (states (k + 1)).value (x,b) = q (x,b)) ∧
          (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
            (states k).value z ≤ (states (k + 1)).value z) := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  have hDopen : IsOpen D := by
    change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hDbdd : Bornology.IsBounded D := by
    change Bornology.IsBounded (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    exact Bornology.isBounded_iUnion.mpr (fun j =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hDconn : IsConnected D := hconn
  have hDlip : PParabolic.Analysis.HasLipschitzBoundary D := hlip
  have hclosure : closure (D ×ˢ Ioo a b) = K := by
    dsimp [K]
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hKU' : K ⊆ U := by
    rw [← hclosure]
    simpa only [D] using hKU
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with hsing | hdeg
    · exact hsing.1
    · have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
        nlinarith
      exact hfrac.trans hdeg
  have hp2 : p.val ≠ 2 := by
    rcases hp with hsing | hdeg
    · exact ne_of_lt hsing.2
    · exact ne_of_gt hdeg
  let M : ℝ := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hv₀bound : ∀ z ∈ K, |v₀ z| ≤ M := by
    intro z hz
    exact (hM₀ z (by simpa [K, D] using hz)).trans (le_max_right _ _)
  have hv₀order' : ∀ z ∈ closure D ×ˢ Ico a b, (v₀ z : EReal) ≤ u z := by
    intro z hz
    apply hv₀order z
    exact ⟨hz.1, hz.2.1, hz.2.2.le⟩
  obtain ⟨hN, states, hstates0, hcycle⟩ := Wiener.Comparison.exists_finite_union_cycle_states
    hn p hpLow hp2 lo hi hbox D hDopen hDconn hDbdd hDlip rfl a b hab U hU hKU'
    u hu M hM v₀ hv₀C hv₀weak hv₀bound hv₀order'
  refine ⟨M, hM, ?_, ⟨hN, states, hstates0, ?_⟩⟩
  · intro z hz
    exact hv₀bound z (by simpa [K, D] using hz)
  · intro k
    obtain ⟨q, hqC, hqWeak, hqbd, hqleu, hqbdShort,
      hactive, houtside, hterminal, hmono⟩ := hcycle k
    exact ⟨q, hqC, hqWeak, hqbd, hqleu, hqbdShort,
      hactive, houtside, hterminal, hmono⟩

private theorem monotone_bounded_tendsto_csSup {f : ℕ → ℝ}
    (hmono : Monotone f) (hbound : ∃ C : ℝ, ∀ k, f k ≤ C) :
    Tendsto f atTop (𝓝 (sSup (Set.range f))) := by
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  have hbdd : BddAbove (Set.range f) := by
    obtain ⟨C, hC⟩ := hbound
    exact ⟨C, by rintro x ⟨k, rfl⟩; exact hC k⟩
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    have hex : ∃ k, x < f k := by
      by_contra hno
      have hupper : ∀ k, f k ≤ x := by
        intro k
        exact le_of_not_gt (fun hk => hno ⟨k, hk⟩)
      have hs : sSup (Set.range f) ≤ x :=
        csSup_le hne (by rintro y ⟨k, rfl⟩; exact hupper k)
      exact (not_le_of_gt hx) hs
    obtain ⟨k, hk⟩ := hex
    have hevent : ∀ᶠ j : ℕ in atTop, x < f j :=
      eventually_atTop.2 ⟨k, fun j hj => lt_of_lt_of_le hk (hmono hj)⟩
    filter_upwards [hevent] with j hj
    exact hj
  · intro x hx
    filter_upwards [Eventually.of_forall fun k =>
      le_csSup hbdd (Set.mem_range_self k)] with k hk
    exact lt_of_le_of_lt hk hx

private theorem finite_cycle_index_ge {N : ℕ} (hN : 0 < N)
    (i : Fin N) (j : ℕ) : j ≤ j * N + i.val + 1 := by
  have hmul : j ≤ j * N := by
    calc
      j = j * 1 := by simp
      _ ≤ j * N := Nat.mul_le_mul_left j (Nat.succ_le_of_lt hN)
  omega

private theorem real_coe_sup_range_source {f : ℕ → ℝ}
    (hb : BddAbove (Set.range f)) :
    ((sSup (Set.range f) : ℝ) : EReal) = ⨆ k, (f k : EReal) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨c, hc, hc'⟩ := EReal.exists_between_coe_real h
    have hcle : sSup (Set.range f) ≤ c := by
      apply csSup_le (Set.range_nonempty f)
      rintro y ⟨k, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_iSup (fun k => (f k : EReal)) k).trans hc.le)
    exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc')
  · exact iSup_le fun k => EReal.coe_le_coe_iff.mpr (le_csSup hb (Set.mem_range_self k))

private theorem exists_finite_union_iterate_limit {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a b M : ℝ) (u : PParabolic.Space n × ℝ → EReal)
    (v₀ : PParabolic.Space n × ℝ → ℝ) (P K : Set (PParabolic.Space n × ℝ))
    (states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀ P)
    (hmono : ∀ k z, z ∈ K → (states k).value z ≤ (states (k + 1)).value z)
    (hK : K ⊆ closure D ×ˢ Icc a b) :
    ∃ w : PParabolic.Space n × ℝ → ℝ, ∀ z ∈ K,
      Tendsto (fun k => (states k).value z) atTop (𝓝 (w z)) ∧
      (∀ k, (states k).value z ≤ w z) ∧
      |w z| ≤ M ∧
      ((w z : EReal) = ⨆ k : ℕ, ((states k).value z : EReal)) := by
  classical
  let w : PParabolic.Space n × ℝ → ℝ := fun z => sSup (Set.range fun k => (states k).value z)
  refine ⟨w, ?_⟩
  intro z hz
  have hmono' : Monotone (fun k => (states k).value z) := by
    intro k l hkl
    induction hkl with
    | refl => exact le_rfl
    | @step l hkl ih => exact ih.trans (hmono l z hz)
  have hub : ∃ C : ℝ, ∀ k, (states k).value z ≤ C := by
    refine ⟨M, ?_⟩
    intro k
    exact (abs_le.mp ((states k).bounded z (hK hz))).2
  have ht := monotone_bounded_tendsto_csSup hmono' hub
  have hne : (Set.range fun k => (states k).value z).Nonempty :=
    Set.range_nonempty _
  have hbdd : BddAbove (Set.range fun k => (states k).value z) := by
    obtain ⟨C, hC⟩ := hub
    exact ⟨C, by rintro y ⟨k, rfl⟩; exact hC k⟩
  have hle (k : ℕ) : (states k).value z ≤ w z := by
    dsimp [w]
    exact le_csSup hbdd (Set.mem_range_self k)
  have hge : -M ≤ w z := by
    dsimp [w]
    exact ((abs_le.mp ((states 0).bounded z (hK hz))).1).trans
      (le_csSup hbdd (Set.mem_range_self 0))
  have hleM : w z ≤ M := by
    dsimp [w]
    apply csSup_le hne
    rintro x ⟨k, rfl⟩
    exact (abs_le.mp ((states k).bounded z (hK hz))).2
  have habs : |w z| ≤ M := abs_le.mpr ⟨hge, hleM⟩
  have hE : ((w z : ℝ) : EReal) = ⨆ k : ℕ, ((states k).value z : EReal) := by
    dsimp [w]
    exact real_coe_sup_range_source hbdd
  exact ⟨by simpa [w] using ht, hle, habs, hE⟩

private theorem finite_union_iterates_homogeneous_on_boxes {n N : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n)
    (hN : 0 < N) (D : Set (PParabolic.Space n)) (hD : (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) = D)
    (a b M : ℝ) (hM : 0 ≤ M) (u : PParabolic.Space n × ℝ → EReal)
    (v₀ : PParabolic.Space n × ℝ → ℝ) (P : Set (PParabolic.Space n × ℝ))
    (states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀ P)
    (hcycle : ∀ k, ∃ q : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.comparisonBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b) q ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
        (states (k + 1)).value z = q z) ∧
      (∀ z ∈ closure D ×ˢ Icc a b,
        (states k).value z ≤ (states (k + 1)).value z))
    (w : PParabolic.Space n × ℝ → ℝ) (K : Set (PParabolic.Space n × ℝ))
    (hwlimit : ∀ z ∈ K,
      Tendsto (fun k => (states k).value z) atTop (𝓝 (w z)) ∧
      (∀ k, (states k).value z ≤ w z) ∧ |w z| ≤ M ∧
      ((w z : EReal) = ⨆ k : ℕ, ((states k).value z : EReal)))
    (hK : K = closure D ×ˢ Icc a b) :
    ∀ i : Fin N,
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) w ∧
      (∀ F : Set (PParabolic.Space n × ℝ), IsCompact F →
        F ⊆ PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b →
        ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
          ∀ j z, z ∈ F → ∀ y, y ∈ F → dist z y < η →
            |(states (j * N + i.val + 1)).value z -
              (states (j * N + i.val + 1)).value y| < ε) := by
  classical
  intro i
  let E := PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)
  let V := E ×ˢ Ioo a b
  have hVopen : IsOpen V := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)).prod isOpen_Ioo
  have hBoxEq : PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b = V := by
    ext z
    simp [V, E, PParabolic.Analysis.Comparison.comparisonBox, PParabolic.Analysis.Comparison.spatialBox]
  let k : ℕ → ℕ := fun j => j * N + i.val
  have hidx (j : ℕ) : (⟨k j % N, Nat.mod_lt _ hN⟩ : Fin N) = i := by
    apply Fin.ext
    change (j * N + i.val) % N = i.val
    have hmul : (j * N) % N = 0 := by simp
    rw [Nat.add_mod, hmul]
    simp only [zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt i.isLt
  have hcycleAt (j : ℕ) : ∃ q : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn q (closure E ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p V q ∧
      (∀ z ∈ E ×ˢ Ioc a b, (states (k j + 1)).value z = q z) := by
    obtain ⟨q, hqC, hqWeak, hactive, _hmono⟩ := hcycle (k j)
    refine ⟨q, ?_, ?_, ?_⟩
    · simpa only [hidx j] using hqC
    · simpa only [hidx j, hBoxEq] using hqWeak
    · simpa only [hidx j] using hactive
  let qseq : ℕ → PParabolic.Space n × ℝ → ℝ := fun j => Classical.choose (hcycleAt j)
  have hqseq (j : ℕ) :
      ContinuousOn (qseq j) (closure E ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p V (qseq j) ∧
      (∀ z ∈ E ×ˢ Ioc a b, (states (k j + 1)).value z = qseq j z) :=
    Classical.choose_spec (hcycleAt j)
  have hKbound (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ V) :
      |qseq j z| ≤ M := by
    have hzK : z ∈ closure D ×ˢ Icc a b := by
      refine ⟨closure_mono (fun x hx => ?_) (subset_closure hz.1),
        ⟨hz.2.1.le, hz.2.2.le⟩⟩
      rw [← hD]
      exact Set.mem_iUnion.mpr ⟨i, hx⟩
    have hstate := (states (k j + 1)).bounded z hzK
    rw [(hqseq j).2.2 z ⟨hz.1, ⟨hz.2.1, hz.2.2.le⟩⟩] at hstate
    exact hstate
  have hWeak (j : ℕ) : PParabolic.IsWeakSolution p V (qseq j) :=
    (hqseq j).2.1
  have hbound (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hFV : F ⊆ V) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ᵐ z ∂volume.restrict F, |qseq j z| ≤ C := by
    refine ⟨M, hM, fun j => ?_⟩
    filter_upwards [ae_restrict_mem hF.measurableSet] with z hz
    exact hKbound j z (hFV hz)
  obtain ⟨v, f, φ, hv, hφ, hf, huniform⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p hp).2.2.1
      V hVopen qseq hWeak hbound
  have hindex : Tendsto (fun j => k (φ j) + 1) atTop atTop := by
    apply tendsto_atTop_mono (fun j => finite_cycle_index_ge hN i (φ j))
    exact hφ.tendsto_atTop
  have hstateLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ V) :
      Tendsto (fun j => (states (k (φ j) + 1)).value z) atTop (𝓝 (w z)) := by
    apply (hwlimit z ?_).1.comp hindex
    rw [hK]
    exact ⟨closure_mono (fun x hx => by
      rw [← hD]
      exact Set.mem_iUnion.mpr ⟨i, hx⟩) (subset_closure hz.1),
      ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hqLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ V) :
      Tendsto (fun j => qseq (φ j) z) atTop (𝓝 (w z)) := by
    apply (hstateLimit z hz).congr'
    filter_upwards with j
    exact (hqseq (φ j)).2.2 z ⟨hz.1, ⟨hz.2.1, hz.2.2.le⟩⟩
  have hrepEq (j : ℕ) : ∀ z ∈ V, v j z = qseq j z := by
    exact continuous_ae_eq_on_open_source V hVopen (v j) (qseq j)
      (hv j).2.1 ((hqseq j).1.mono (by
        intro z hz
        exact ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩)) (hv j).1
  have hrepLimit (z : PParabolic.Space n × ℝ) (hz : z ∈ V) :
      Tendsto (fun j => v (φ j) z) atTop (𝓝 (f z)) := by
    have hsingleton : TendstoUniformlyOn (fun j => v (φ j)) f atTop ({z} : Set (PParabolic.Space n × ℝ)) :=
      huniform {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    exact hsingleton.tendsto_at (mem_singleton z)
  have hfEqw : ∀ z ∈ V, f z = w z := by
    intro z hz
    have hrepToW : Tendsto (fun j => v (φ j) z) atTop (𝓝 (w z)) := by
      apply (hqLimit z hz).congr'
      filter_upwards with j
      exact (hrepEq (φ j) z hz).symm
    exact tendsto_nhds_unique (hrepLimit z hz) hrepToW
  have hPParabolic : PParabolic.IsPParabolic p V w :=
    ⟨(hf.1.congr fun z hz => (hfEqw z hz).symm),
      weakSolution_congr_source p V hVopen f w hf.2 (fun z hz => hfEqw z hz)⟩
  have hEqui : ∀ F : Set (PParabolic.Space n × ℝ), IsCompact F → F ⊆ V →
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
        ∀ j z, z ∈ F → ∀ y, y ∈ F → dist z y < η →
          |(states (j * N + i.val + 1)).value z -
            (states (j * N + i.val + 1)).value y| < ε := by
    intro F hF hFV ε hε
    obtain ⟨η, hη, hmodulus⟩ :=
      (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p hp).2.1
        V hVopen F hF hFV M hM ε hε
    refine ⟨η, hη, ?_⟩
    intro j z hz y hy hdist
    have hqbound : ∀ᵐ x ∂volume.restrict V, |qseq j x| ≤ M := by
      filter_upwards [ae_restrict_mem hVopen.measurableSet] with x hx
      exact hKbound j x hx
    obtain ⟨v, hvAE, hvP, hvMod⟩ := hmodulus (qseq j) (hWeak j) hqbound
    have hqCont : ContinuousOn (qseq j) V := (hqseq j).1.mono (by
      intro x hx
      exact ⟨subset_closure hx.1, ⟨hx.2.1.le, hx.2.2.le⟩⟩)
    have hvEq : ∀ x ∈ V, v x = qseq j x :=
      continuous_ae_eq_on_open_source V hVopen v (qseq j) hvP.1 hqCont hvAE
    have hstateEq (x : PParabolic.Space n × ℝ) (hx : x ∈ V) :
        (states (j * N + i.val + 1)).value x = qseq j x := by
      simpa [k, Nat.add_assoc] using
        (hqseq j).2.2 x ⟨hx.1, ⟨hx.2.1, hx.2.2.le⟩⟩
    calc
      |(states (j * N + i.val + 1)).value z -
          (states (j * N + i.val + 1)).value y|
          = |qseq j z - qseq j y| := by
              rw [hstateEq z (hFV hz), hstateEq y (hFV hy)]
      _ = |v z - v y| := by rw [← hvEq z (hFV hz), ← hvEq y (hFV hy)]
      _ < ε := hvMod z hz y hy hdist
  have hPParabolicBox : PParabolic.IsPParabolic p
      (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) w := by
    simpa only [hBoxEq] using hPParabolic
  have hEquiBox := hEqui
  exact ⟨hPParabolicBox, fun F hF hFbox ε hε =>
    hEquiBox F hF (by simpa only [hBoxEq] using hFbox) ε hε⟩


private theorem finite_union_iterate_limit_subsolution {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b M : ℝ)
    (u : PParabolic.Space n × ℝ → EReal) (v₀ : PParabolic.Space n × ℝ → ℝ)
    (P K : Set (PParabolic.Space n × ℝ))
    (states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p D a b M u v₀ P)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hwlimit : ∀ z ∈ K,
      Tendsto (fun k => (states k).value z) atTop (𝓝 (w z)) ∧
      (∀ k, (states k).value z ≤ w z) ∧ |w z| ≤ M ∧
      ((w z : EReal) = ⨆ k : ℕ, ((states k).value z : EReal)))
    (hK : K = closure D ×ˢ Icc a b) :
    PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) w := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D a b
  have hU : IsOpen U := by
    dsimp [U, PParabolic.spaceTimeCylinder]
    exact hD.prod isOpen_Ioo
  let vseq : ℕ → PParabolic.Space n × ℝ → ℝ := fun k z => M - (states k).value z
  let vlim : PParabolic.Space n × ℝ → ℝ := fun z => M - w z
  have hsuper (k : ℕ) : PParabolic.IsWeakSupersolution p U (vseq k) := by
    have hshift : PParabolic.IsWeakSubsolution p U
        (fun z => (states k).value z - M) := by
      simpa only [sub_eq_add_neg] using
        PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder (states k).subsolution (-M)
    have hneg : PParabolic.IsWeakSubsolution p U (fun z => -vseq k z) := by
      apply (PParabolic.IsWeakSubsolution.Internal.congr_source (hu := hshift) hU)
      intro z hz
      change (states k).value z - M = -(M - (states k).value z)
      ring
    exact (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U (vseq k)).mpr hneg
  let Gseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun k =>
    Classical.choose (PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw (hsuper k))
  have hraw (k : ℕ) : PParabolic.IsWeakSupersolutionWith p U (vseq k) (Gseq k) :=
    Classical.choose_spec (PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw (hsuper k))
  have hbound (k : ℕ) : ∀ᵐ z ∂volume.restrict U, 0 ≤ vseq k z ∧ vseq k z ≤ 2*M := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    have hzK : z ∈ closure D ×ˢ Icc a b :=
      ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    have hstate := abs_le.mp ((states k).bounded z hzK)
    dsimp [vseq]
    constructor <;> linarith
  have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun k => vseq k z) atTop (𝓝 (vlim z)) := by
    have hzK : z ∈ K := by
      rw [hK]
      exact ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
    change Tendsto (fun k => M - (states k).value z) atTop (𝓝 (M - w z))
    exact tendsto_const_nhds.sub (hwlimit z hzK).1
  have hpointAE : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun k => vseq k z) atTop (𝓝 (vlim z)) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact hpoint z hz
  obtain ⟨G, hG, _hrest⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p U hU (2*M)
      vseq Gseq vlim hraw hbound hpointAE
  have hsuperlim : PParabolic.IsWeakSupersolution p U vlim :=
    (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hG))
  have hsubNeg : PParabolic.IsWeakSubsolution p U (fun z => -vlim z) :=
    (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U vlim).mp hsuperlim
  have hshiftBack := PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder hsubNeg M
  apply (PParabolic.IsWeakSubsolution.Internal.congr_source (hu := hshiftBack) hU)
  intro z hz
  change -(M - w z) + M = w z
  ring

private theorem finite_union_box_limit_supersolution {n N : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (lo hi : Fin N → PParabolic.Space n)
    (_hN : 0 < N) (_hbox : ∀ j i, lo j i < hi j i)
    (hunion : (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) = D)
    (a b : ℝ) (w : PParabolic.Space n × ℝ → ℝ)
    (hsub : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) w)
    (hboxSol : ∀ i, PParabolic.IsPParabolic p
      (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) w) :
    PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) w := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D a b
  have hU : U = D ×ˢ Ioo a b := rfl
  obtain ⟨G, hG, hlocal⟩ := (PParabolic.IsWeakSubsolution.Internal.exists_local_cylinder (hu := hsub))
  let raw : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b w G := hlocal.toHasLocalEnergy
  have hrawNeg : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b (fun z => -w z)
      (fun z => -G z) := by
    refine ⟨raw.value_aestronglyMeasurable.neg,
      raw.gradient_aestronglyMeasurable.neg, ?_⟩
    intro V hV hVC hVD α β haα hαβ hβb
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := (raw.localEnergy V hV hVC hVD α β haα hαβ hβb)))
  let V : Fin N → Set (PParabolic.Space n × ℝ) := fun i =>
    PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b
  have hVopen (i : Fin N) : IsOpen (V i) := by
    have hboxopen : IsOpen (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b)
    exact hboxopen.prod isOpen_Ioo
  have hBoxEq (i : Fin N) : V i = PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b := by
    ext z
    simp [V, PParabolic.Analysis.Comparison.comparisonBox, PParabolic.Analysis.Comparison.spatialBox]
  have hVsub (i : Fin N) : V i ⊆ U := by
    rw [hBoxEq, hU]
    exact Set.prod_mono (by
      intro x hx
      rw [← hunion]
      exact Set.mem_iUnion.mpr ⟨i, hx⟩) subset_rfl
  have hcover : U ⊆ ⋃ i, V i := by
    rw [hU, ← hunion]
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, (hBoxEq i).symm ▸ ⟨hi, ht⟩⟩
  have hlocalSub (i : Fin N) :
      PParabolic.IsWeakSubsolution p (V i) (fun z => -w z) := by
    have hsolution : PParabolic.IsWeakSolution p (V i) w := by
      simpa [V] using (hboxSol i).2
    have hsuper : PParabolic.IsWeakSupersolution p (V i) w :=
      weakSolution_supersolution_source p (V i) w hsolution
    exact (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p (V i) w).mp hsuper
  have hnegSub : PParabolic.IsWeakSubsolution p U (fun z => -w z) :=
    hrawNeg.subsolution_of_finite_open_cover V hVopen hVsub hcover
      (fun _ z => -w z) hlocalSub (fun i z hz => rfl)
  have hsuper := (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U w).mpr hnegSub
  simpa [U, hU] using hsuper

private theorem monotone_continuous_limit_uniform_on_compact {α : Type*}
    [MetricSpace α] {K : Set α} (hK : IsCompact K) (hne : K.Nonempty)
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ k, ContinuousOn (f k) K) (hg : ContinuousOn g K)
    (hmono : ∀ x ∈ K, Monotone (fun k => f k x))
    (hlim : ∀ x ∈ K, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    TendstoUniformlyOn f g atTop K := by
  classical
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hle (x : α) (hx : x ∈ K) (k : ℕ) : f k x ≤ g x := by
    apply ge_of_tendsto (hlim x hx)
    filter_upwards [eventually_ge_atTop k] with j hj
    exact hmono x hx hj
  let C : Set α := K
  let V : ℕ → Set C := fun k => {x | dist (f k x.1) (g x.1) < ε}
  have hfC (k : ℕ) : Continuous (fun x : C => f k x.1) :=
    (continuousOn_iff_continuous_domRestrict).mp (hf k)
  have hgC : Continuous (fun x : C => g x.1) :=
    (continuousOn_iff_continuous_domRestrict).mp hg
  have hVopen (k : ℕ) : IsOpen (V k) := by
    change IsOpen ((fun x : C => dist (f k x.1) (g x.1)) ⁻¹' Iio ε)
    exact isOpen_Iio.preimage ((hfC k).dist hgC)
  have hcover : (Set.univ : Set C) ⊆ ⋃ k, V k := by
    intro x _
    have hevent := (Metric.tendsto_nhds.mp (hlim x.1 x.property)) ε hε
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hevent
    refine mem_iUnion.mpr ⟨J, ?_⟩
    change dist (f J x.1) (g x.1) < ε
    exact hJ J le_rfl
  let : CompactSpace C := isCompact_iff_compactSpace.mp hK
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hVopen hcover
  have hSne : S.Nonempty := by
    by_contra hS0
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS0
    obtain ⟨x, hx⟩ := hne
    have hmem := hS (Set.mem_univ (⟨x, hx⟩ : C))
    simp [he] at hmem
  let J : ℕ := S.max' hSne
  have hJcover : ∀ x : C, x ∈ V J := by
    intro x
    obtain ⟨i, hiS, hxi⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    have hiJ : i ≤ J := Finset.le_max' S i hiS
    have hnest := hmono x.1 x.property hiJ
    have hleJ := hle x.1 x.property J
    have hleI := hle x.1 x.property i
    have hdistI : g x.1 - f i x.1 < ε := by
      change dist (f i x.1) (g x.1) < ε at hxi
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleI)] at hxi
      linarith
    have hdistJ : dist (f J x.1) (g x.1) = g x.1 - f J x.1 := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleJ)]
      ring
    change dist (f J x.1) (g x.1) < ε
    rw [hdistJ]
    linarith
  have hJevent : ∀ᶠ k : ℕ in atTop, J ≤ k :=
    Filter.eventually_atTop.2 ⟨J, fun k hk => hk⟩
  filter_upwards [hJevent] with k hk
  intro x hx
  have hxC : (⟨x, hx⟩ : C) ∈ V J := hJcover ⟨x, hx⟩
  have hmonoJK := hmono x hx hk
  have hleK := hle x hx k
  have hleJ := hle x hx J
  have hdistJ : g x - f J x < ε := by
    change dist (f J x) (g x) < ε at hxC
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleJ)] at hxC
    linarith
  have hdistK : dist (f k x) (g x) = g x - f k x := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleK)]
    ring
  rw [dist_comm, hdistK]
  have hsmall : g x - f k x ≤ g x - f J x := by linarith
  exact lt_of_le_of_lt hsmall hdistJ

/-- The pointwise limit of the cyclic sequence retains the seed's comparison bounds. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.finite_union_pointwise_limit_source {n N : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hconn : IsConnected (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (hlip : PParabolic.Analysis.HasLipschitzBoundary (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (a b : ℝ) (hab : a < b) (u : PParabolic.Space n × ℝ → EReal)
    (h : PParabolic.Space n × ℝ → ℝ) (δ : ℝ)
    (v₀ : PParabolic.Space n × ℝ → ℝ) (M₀ : ℝ)
    (hv₀C : ContinuousOn v₀
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hM₀ : ∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
      |v₀ z| ≤ M₀)
    (hv₀weak : PParabolic.IsWeakSubsolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) v₀)
    (hv₀order : ∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
      (v₀ z : EReal) ≤ u z)
    (hv₀boundary : ∀ z ∈
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      h z - δ ≤ v₀ z)
    (M : ℝ) (hM : 0 ≤ M)
    (hv₀bound : ∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
      |v₀ z| ≤ M)
    (hN : 0 < N)
    (states : ℕ → PParabolic.Dirichlet.Internal.Comparison.FiniteUnionIterateState p
      (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) a b M u v₀
      ((closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b)))
    (hstates0 : (states 0).value = v₀)
    (hcycle : ∀ k, ∃ q : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.comparisonBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b) q ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b,
        q z = (states k).value z) ∧
    (∀ c, a < c → c < b →
      ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a c,
        (q z : EReal) ≤ u z) ∧
      (∀ c, a < c → c < b →
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a c,
          (q z : EReal) ≤ u z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
        (states (k + 1)).value z = q z) ∧
      (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) →
        (states (k + 1)).value z = (states k).value z) ∧
      (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)),
        (states (k + 1)).value (x,b) = q (x,b)) ∧
      (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        (states k).value z ≤ (states (k + 1)).value z)) :
    ∃ w H₀ : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v₀ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b) ∧
      (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b, |v₀ z| ≤ M₀) ∧
      PParabolic.IsWeakSubsolution p
        ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) v₀ ∧
      (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        (v₀ z : EReal) ≤ u z) ∧
      (∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
        h z - δ ≤ v₀ z) ∧
      0 ≤ M ∧
      (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        |v₀ z| ≤ M) ∧
      (states 0).value = v₀ ∧
      (∀ k, ∃ q : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Analysis.Comparison.comparisonBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b) q ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b,
          q z = (states k).value z) ∧
      (∀ c, a < c → c < b →
          ∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
            (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a c,
            (q z : EReal) ≤ u z) ∧
      (∀ c, a < c → c < b →
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a c,
          (q z : EReal) ≤ u z) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
          (states (k + 1)).value z = q z) ∧
        (∀ z, z.1 ∉ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) →
          (states (k + 1)).value z = (states k).value z) ∧
        (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)),
          (states (k + 1)).value (x,b) = q (x,b)) ∧
        (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
          (states k).value z ≤ (states (k + 1)).value z)) ∧
      (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        Tendsto (fun k => (states k).value z) atTop (𝓝 (w z)) ∧
        (∀ k, (states k).value z ≤ w z) ∧ |w z| ≤ M ∧
        ((w z : EReal) = ⨆ k : ℕ, ((states k).value z : EReal))) ∧
      (∀ i : Fin N, PParabolic.IsPParabolic p
        (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) w) ∧
      (∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b, (w z : EReal) ≤ u z) ∧
      ContinuousOn H₀ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p
        ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) H₀ ∧
      (∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b), H₀ z = v₀ z) ∧
      (∀ k z, z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b →
        (states k).value z ≤ H₀ z) ∧
      (∀ z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b,
        w z ≤ H₀ z) ∧
      (∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b, H₀ z ≤ w z) ∧
      (∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b), w z = v₀ z) ∧
      (∀ c, a < c → c < b →
        ContinuousOn w (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a c)) ∧
      (∀ c, a < c → c < b →
        TendstoUniformlyOn (fun k z => (states k).value z) w atTop
          (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a c)) ∧
      PParabolic.IsPParabolic p
        ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) w ∧
      (∀ i : Fin N, ∀ F : Set (PParabolic.Space n × ℝ), IsCompact F →
        F ⊆ PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b →
        ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
          ∀ j z, z ∈ F → ∀ y, y ∈ F → dist z y < η →
            |(states (j * N + i.val + 1)).value z -
              (states (j * N + i.val + 1)).value y| < ε) ∧
      (∀ i : Fin N, ∀ ρ : ℝ, 0 < ρ → a < b - ρ →
        ∃ q : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b - ρ)) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a (b - ρ)) q ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a (b - ρ), q z = w z) ∧
          (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a (b - ρ), q z = w z) ∧
          (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ z ∈
            closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b - ρ),
            |(states (j * N + i.val + 1)).value z - q z| < ε) ∧
          (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ z ∈
            closure (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)) ×ˢ Icc a (b - ρ),
            (states (j * N + i.val + 1)).value z - ε ≤ q z ∧
              q z ≤ (states (j * N + i.val + 1)).value z + ε)) := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  have hDopen : IsOpen D := by
    change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hDbdd : Bornology.IsBounded D := by
    change Bornology.IsBounded (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    exact Bornology.isBounded_iUnion.mpr (fun j =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hDconn : IsConnected D := hconn
  have hDlip : PParabolic.Analysis.HasLipschitzBoundary D := hlip
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with hsing | hdeg
    · exact hsing.1
    · have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
        nlinarith
      exact hfrac.trans hdeg
  have hp2 : p.val ≠ 2 := by
    rcases hp with hsing | hdeg
    · exact ne_of_lt hsing.2
    · exact ne_of_gt hdeg
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hstateMono : ∀ k z, z ∈ K →
      (states k).value z ≤ (states (k + 1)).value z := by
    intro k z hz
    obtain ⟨_, _, _, _, _, _, _, _, _, hmono⟩ := hcycle k
    change z ∈ closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b at hz
    exact hmono z hz
  have hcycleBasic : ∀ k, ∃ q : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))) ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.comparisonBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
          (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) a b) q ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.spatialBox (lo (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N))
        (hi (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)) ×ˢ Ioc a b,
        (states (k + 1)).value z = q z) ∧
      (∀ z ∈ closure D ×ˢ Icc a b,
        (states k).value z ≤ (states (k + 1)).value z) := by
    intro k
    obtain ⟨q, hqC, hqWeak, _hqbd, _hqleu, _hqbdShort,
      hactive, _, _, hmono⟩ := hcycle k
    exact ⟨q, hqC, hqWeak, hactive, hmono⟩
  obtain ⟨w, hwlimit⟩ := Wiener.Comparison.exists_finite_union_iterate_limit p D a b M u v₀ P K
    states hstateMono (by intro z hz; exact hz)
  have hwleu : ∀ z ∈ D ×ˢ Ioo a b, (w z : EReal) ≤ u z := by
    rintro z ⟨hzD, hzt⟩
    have hzK : z ∈ K := by
      exact ⟨subset_closure hzD, ⟨hzt.1.le, hzt.2.le⟩⟩
    rw [(hwlimit z hzK).2.2.2]
    apply iSup_le
    intro k
    exact (states k).below z ⟨subset_closure hzD, ⟨hzt.1.le, hzt.2⟩⟩
  have hPsub : P ⊆ K := by
    rintro z (hbot | hlat)
    · rcases hbot with ⟨hx, ht⟩
      have hta : z.2 = a := Set.mem_singleton_iff.mp ht
      exact ⟨hx, by rw [hta]; exact ⟨le_rfl, hab.le⟩⟩
    · exact ⟨frontier_subset_closure hlat.1, hlat.2⟩
  have hv₀CK : ContinuousOn v₀ K := by simpa [K, D] using hv₀C
  let f : P → ℝ := fun z => v₀ z.1
  have hfC : Continuous f := by
    change Continuous (fun z : P => v₀ z.1)
    exact (continuousOn_iff_continuous_domRestrict).mp (hv₀CK.mono hPsub)
  obtain ⟨H₀, hH₀C, hH₀weak, hH₀bd⟩ :=
    PParabolic.Dirichlet.Comparison.exists_continuous_lipschitz_cylinder_solution hn p hpLow hp2 D hDopen hDconn
      hDbdd hDlip a b hab f hfC
  have hH₀bd' : ∀ z ∈ P, H₀ z = v₀ z := by
    intro z hz
    exact hH₀bd ⟨z, hz⟩
  have hH₀super : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) H₀ :=
    Wiener.Comparison.weakSolution_supersolution_source p _ H₀ hH₀weak
  have hboxResults :=
    Wiener.Comparison.finite_union_iterates_homogeneous_on_boxes hn p hp lo hi hN D rfl a b M hM u
      v₀ P states hcycleBasic w K hwlimit rfl
  have hboxP : ∀ i : Fin N, PParabolic.IsPParabolic p
      (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) w := fun i => (hboxResults i).1
  have hactiveEqui := fun i => (hboxResults i).2
  have hsubW : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) w :=
    Wiener.Comparison.finite_union_iterate_limit_subsolution hn p D hDopen a b M u v₀ P K
      states w hwlimit rfl
  have hsuperW : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) w :=
    Wiener.Comparison.finite_union_box_limit_supersolution p D hDopen lo hi hN hbox rfl a b w hsubW hboxP
  have hstateH₀ : ∀ k z, z ∈ K → (states k).value z ≤ H₀ z := by
    intro k z hz
    have hbdstate : ∀ y ∈ P, (states k).value y ≤ H₀ y := by
      intro y hy
      rw [(states k).fixedBoundary y hy, hH₀bd' y hy]
    exact (PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2 D hDopen hDbdd
      hDlip a b hab (states k).value H₀ (states k).continuous hH₀C
      (states k).subsolution hH₀super hbdstate).1 z hz
  have hv₀leW : ∀ z ∈ K, v₀ z ≤ w z := by
    intro z hz
    have hle := (hwlimit z hz).2.1 0
    rw [hstates0] at hle
    exact hle
  have hwleH₀ : ∀ z ∈ K, w z ≤ H₀ z := by
    intro z hz
    apply le_of_tendsto (hwlimit z hz).1
    exact Eventually.of_forall (fun k => hstateH₀ k z hz)
  have hwbd : ∀ z ∈ P, w z = v₀ z := by
    intro z hz
    have hfun : (fun k => (states k).value z) = fun _ : ℕ => v₀ z := by
      funext k
      exact (states k).fixedBoundary z hz
    have hlim0 : Tendsto (fun k => (states k).value z) atTop (𝓝 (v₀ z)) := by
      rw [hfun]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ((hwlimit z (hPsub hz)).1) hlim0
  have hH₀sub : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) H₀ :=
    Wiener.Comparison.weakSolution_subsolution_source p _ H₀ hH₀weak
  have hH₀C' : ContinuousOn H₀ K := by simpa [K, D] using hH₀C
  have hKsub (c : ℝ) (hcb : c < b) :
      closure D ×ˢ Icc a c ⊆ K := by
    exact Set.prod_mono subset_rfl (Icc_subset_Icc le_rfl hcb.le)
  have hVopen (i : Fin N) : IsOpen (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) := by
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b)
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)).prod isOpen_Ioo
  have hwCshort (c : ℝ) (hac : a < c) (hcb : c < b) :
      ContinuousOn w (closure D ×ˢ Icc a c) := by
    let Kc : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a c
    have hKcK : Kc ⊆ K := hKsub c hcb
    have hv₀CKc : ContinuousOn v₀ Kc := hv₀CK.mono hKcK
    have hH₀CKc : ContinuousOn H₀ Kc := hH₀C'.mono hKcK
    intro z hz
    have hzKc : z ∈ Kc := hz
    have hzK : z ∈ K := hKcK hzKc
    by_cases hzInterior : z ∈ D ×ˢ Ioo a b
    · have hxunion : z.1 ∈ ⋃ i, PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) := by
        simpa [D] using hzInterior.1
      obtain ⟨i, hboxMem⟩ := Set.mem_iUnion.mp hxunion
      have hzbox : z ∈ PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b := by
        change z ∈ PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i) ×ˢ Ioo a b
        exact ⟨hboxMem, hzInterior.2⟩
      exact ((hboxP i).1.continuousAt ((hVopen i).mem_nhds hzbox)).continuousWithinAt
    · have hzP : z ∈ P := by
        by_cases hxD : z.1 ∈ D
        · have hta : z.2 = a := by
            by_contra hne
            have hgt : a < z.2 := lt_of_le_of_ne hzKc.2.1 (Ne.symm hne)
            have hlt : z.2 < b := lt_of_le_of_lt hzKc.2.2 hcb
            exact hzInterior ⟨hxD, ⟨hgt, hlt⟩⟩
          exact Or.inl ⟨hzKc.1, by simp [hta]⟩
        · have hfront : z.1 ∈ frontier D := by
            rw [hDopen.frontier_eq]
            exact ⟨hzKc.1, hxD⟩
          exact Or.inr ⟨hfront, ⟨hzKc.2.1, hzKc.2.2.trans hcb.le⟩⟩
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨r₁, hr₁, hvnear⟩ := Metric.continuousWithinAt_iff.mp
        (hv₀CKc z hzKc) (ε / 2) (by linarith)
      obtain ⟨r₂, hr₂, hHnear⟩ := Metric.continuousWithinAt_iff.mp
        (hH₀CKc z hzKc) (ε / 2) (by linarith)
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
      intro y hy hdist
      have hyK : y ∈ K := hKcK hy
      have hdist₁ : dist y z < r₁ := lt_of_lt_of_le hdist (min_le_left _ _)
      have hdist₂ : dist y z < r₂ := lt_of_lt_of_le hdist (min_le_right _ _)
      have hvnear' : |v₀ y - v₀ z| < ε / 2 := by
        simpa only [Real.dist_eq] using hvnear hy hdist₁
      have hHnear' : |H₀ y - H₀ z| < ε / 2 := by
        simpa only [Real.dist_eq] using hHnear hy hdist₂
      have hlow : -ε < w y - w z := by
        rw [hwbd z hzP]
        have hvlower := (abs_lt.mp hvnear').1
        have hmono := sub_le_sub_right (hv₀leW y hyK) (v₀ z)
        linarith
      have hupper : w y - w z < ε := by
        rw [hwbd z hzP]
        have hHupper := (abs_lt.mp hHnear').2
        have hmono := sub_le_sub_right (hwleH₀ y hyK) (v₀ z)
        have hH0eq := hH₀bd' z hzP
        rw [hH0eq] at hHupper
        linarith
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨hlow, hupper⟩
  have _hDini (c : ℝ) (hac : a < c) (hcb : c < b) :
      TendstoUniformlyOn (fun k z => (states k).value z) w atTop
        (closure D ×ˢ Icc a c) := by
    let Kc : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a c
    have hKccompact : IsCompact Kc := hDbdd.isCompact_closure.prod isCompact_Icc
    have hKcne : Kc.Nonempty := by
      obtain ⟨x, hx⟩ := hDconn.1
      exact ⟨(x, a), ⟨subset_closure hx, le_rfl, hac.le⟩⟩
    have hKcK : Kc ⊆ K := hKsub c hcb
    exact Wiener.Comparison.monotone_continuous_limit_uniform_on_compact hKccompact hKcne
      (fun k z => (states k).value z) w
      (fun k => (states k).continuous.mono hKcK)
      (hwCshort c hac hcb)
      (fun z hz => by
        intro k l hkl
        induction hkl with
        | refl => exact le_rfl
        | @step l hkl ih => exact ih.trans (hstateMono l z (hKcK hz)))
      (fun z hz => (hwlimit z (hKcK hz)).1)
  have hWleH₀short (c : ℝ) (hac : a < c) (hcb : c < b) :
      ∀ z ∈ closure D ×ˢ Icc a c, H₀ z ≤ w z := by
    let Pshort : Set (PParabolic.Space n × ℝ) :=
      (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a c)
    have hPshort : Pshort ⊆ P := by
      rintro z (hbot | hlat)
      · exact Or.inl hbot
      · exact Or.inr ⟨hlat.1, ⟨hlat.2.1, hlat.2.2.trans hcb.le⟩⟩
    have h0Cshort : ContinuousOn H₀ (closure D ×ˢ Icc a c) :=
      hH₀C'.mono (hKsub c hcb)
    have h0subshort : PParabolic.IsWeakSubsolution p
        (D ×ˢ Ioo a c) H₀ :=
      (PParabolic.IsWeakSubsolution.Internal.mono_source (hu := hH₀sub) (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hcb.le)))
    have hnegShort := (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p (D ×ˢ Ioo a b) w).mp hsuperW
    have hnegShort' := (PParabolic.IsWeakSubsolution.Internal.mono_source (hu := hnegShort)
      (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hcb.le)))
    have hsuperShort : PParabolic.IsWeakSupersolution p
        (D ×ˢ Ioo a c) w :=
      (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p (D ×ˢ Ioo a c) w).mpr hnegShort'
    have hbdshort : ∀ z ∈ Pshort, H₀ z ≤ w z := by
      intro z hz
      have hzP := hPshort hz
      rw [hH₀bd' z hzP, hwbd z hzP]
    exact (PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2 D hDopen hDbdd
      hDlip a c hac H₀ w h0Cshort (hwCshort c hac hcb) h0subshort hsuperShort
      hbdshort).1
  have hH₀leW : ∀ z ∈ D ×ˢ Ioo a b, H₀ z ≤ w z := by
    rintro z ⟨hzD, hzt⟩
    let c : ℝ := (z.2 + b) / 2
    have hac : a < c := by dsimp [c]; linarith [hzt.1]
    have hcb : c < b := by dsimp [c]; linarith [hzt.2]
    have _huniform := _hDini c hac hcb
    have hzKc : z ∈ closure D ×ˢ Icc a c := by
      exact ⟨subset_closure hzD, ⟨hzt.1.le, by dsimp [c]; linarith [hzt.2]⟩⟩
    exact hWleH₀short c hac hcb z hzKc
  have hwEqH₀ : ∀ z ∈ D ×ˢ Ioo a b, w z = H₀ z := by
    intro z hz
    exact le_antisymm (hwleH₀ z ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩)
      (hH₀leW z hz)
  have hwContinuous : ContinuousOn w (D ×ˢ Ioo a b) := by
    have hsub : D ×ˢ Ioo a b ⊆ closure D ×ˢ Icc a b := by
      rintro z ⟨hzD, hzt⟩
      exact ⟨subset_closure hzD, hzt.1.le, hzt.2.le⟩
    apply (hH₀C'.mono hsub).congr
    intro z hz
    exact hwEqH₀ z hz
  have hwWeakSolution : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) w :=
    Wiener.Comparison.weakSolution_congr_source p (D ×ˢ Ioo a b) (hDopen.prod isOpen_Ioo)
      H₀ w hH₀weak (fun z hz => (hwEqH₀ z hz).symm)
  have hwParabolic : PParabolic.IsPParabolic p (D ×ˢ Ioo a b) w :=
    ⟨hwContinuous, hwWeakSolution⟩
  refine ⟨w, H₀, hv₀C, hM₀, hv₀weak, hv₀order, hv₀boundary, hM,
    hv₀bound, hstates0, hcycle, ?_, hboxP, hwleu, hH₀C', hH₀weak,
    hH₀bd', hstateH₀, hwleH₀, hH₀leW, hwbd, ?_, ?_, hwParabolic,
    hactiveEqui, ?_⟩
  · intro z hz
    exact hwlimit z (by simpa [K, D] using hz)
  · intro c hac hcb
    exact hwCshort c hac hcb
  · intro c hac hcb
    exact _hDini c hac hcb
  · intro i ρ hρ hac
    let E : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox (lo i) (hi i)
    let c : ℝ := b - ρ
    let V : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a c
    have hcb : c < b := by dsimp [c]; linarith
    have hEopen : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)
    have hEconn : IsConnected E := Wiener.Comparison.spatialBox_isConnected_source (lo i) (hi i) (hbox i)
    have hEbound : Bornology.IsBounded E :=
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo i) (hi i)).isBounded.subset subset_closure
    have hElip : PParabolic.Analysis.HasLipschitzBoundary E :=
      Wiener.Comparison.spatialBox_hasLipschitzBoundary_source hn (lo i) (hi i) (hbox i)
    have hEsub : E ⊆ D := by
      intro x hx
      change x ∈ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
      exact Set.mem_iUnion.mpr ⟨i, hx⟩
    have hwCshortBox : ContinuousOn w (closure E ×ˢ Icc a c) :=
      (hwCshort c hac hcb).mono (Set.prod_mono (closure_mono hEsub) subset_rfl)
    let Pshort : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBoundary (lo i) (hi i) a c
    have hPshort : Pshort ⊆ closure E ×ˢ Icc a c := by
      intro z hz
      rcases hz with hbot | hlat
      · exact ⟨hbot.1, by
          have hta : z.2 = a := Set.mem_singleton_iff.mp hbot.2
          rw [hta]
          exact ⟨le_rfl, hac.le⟩⟩
      · exact ⟨frontier_subset_closure hlat.1, hlat.2⟩
    let f : Pshort → ℝ := fun z => w z.1
    have hfC : Continuous f := by
      change Continuous (fun z : Pshort => w z.1)
      exact (continuousOn_iff_continuous_domRestrict).mp (hwCshortBox.mono hPshort)
    obtain ⟨q, hqC, hqWeak, hqbd⟩ :=
      PParabolic.Dirichlet.Comparison.exists_continuous_lipschitz_cylinder_solution hn p hpLow hp2 E hEopen hEconn
        hEbound hElip a c hac f hfC
    have hqbd' : ∀ z ∈ Pshort, q z = w z := by
      intro z hz
      exact hqbd ⟨z, hz⟩
    have hqContV : ContinuousOn q V := hqC.mono (by
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩)
    have hVfull : V ⊆ PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b := by
      intro z hz
      exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hcb⟩
    have hwParabolicShort : PParabolic.IsPParabolic p V w :=
      PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p (PParabolic.Analysis.Comparison.comparisonBox (lo i) (hi i) a b) V hVfull w (hboxP i)
    have hWsub : PParabolic.IsWeakSubsolution p V w :=
      Wiener.Comparison.weakSolution_subsolution_source p V w hwParabolicShort.2
    have hWsuper : PParabolic.IsWeakSupersolution p V w :=
      Wiener.Comparison.weakSolution_supersolution_source p V w hwParabolicShort.2
    have hQsub : PParabolic.IsWeakSubsolution p V q :=
      Wiener.Comparison.weakSolution_subsolution_source p V q hqWeak
    have hQsuper : PParabolic.IsWeakSupersolution p V q :=
      Wiener.Comparison.weakSolution_supersolution_source p V q hqWeak
    have hqleW : ∀ z ∈ closure E ×ˢ Icc a c, q z ≤ w z :=
      (PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2 E hEopen hEbound hElip
        a c hac q w hqC hwCshortBox hQsub hWsuper
        (fun z hz => (hqbd' z hz).le)).1
    have hwleq : ∀ z ∈ closure E ×ˢ Icc a c, w z ≤ q z :=
      (PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2 E hEopen hEbound hElip
        a c hac w q hwCshortBox hqC hWsub hQsuper
        (fun z hz => (hqbd' z hz).symm.le)).1
    have hqEq : ∀ z ∈ closure E ×ˢ Icc a c, q z = w z := by
      intro z hz
      exact le_antisymm (hqleW z hz) (hwleq z hz)
    refine ⟨q, hqC, hqWeak, hqbd', ?_, ?_, ?_⟩
    · intro z hz
      exact hqEq z ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    · intro ε hε
      have huniform := _hDini c hac hcb
      have hevent := (Metric.tendstoUniformlyOn_iff.mp huniform) ε hε
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hevent
      refine ⟨J, ?_⟩
      intro j hj z hz
      have hzD : z ∈ closure D ×ˢ Icc a c := by
        exact ⟨closure_mono hEsub hz.1, hz.2⟩
      have hidx := Wiener.Comparison.finite_cycle_index_ge hN i j
      have hclose := hJ (j * N + i.val + 1) (le_trans hj hidx) z hzD
      have hclose' : |(states (j * N + i.val + 1)).value z - w z| < ε := by
        simpa only [Real.dist_eq, abs_sub_comm] using hclose
      simpa only [hqEq z hz] using hclose'
    · intro ε hε
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp (_hDini c hac hcb)) ε hε)
      refine ⟨J, ?_⟩
      intro j hj z hz
      have hzD : z ∈ closure D ×ˢ Icc a c := by
        exact ⟨closure_mono hEsub hz.1, hz.2⟩
      have hidx := Wiener.Comparison.finite_cycle_index_ge hN i j
      have hclose := hJ (j * N + i.val + 1) (le_trans hj hidx) z hzD
      have hclose' : |(states (j * N + i.val + 1)).value z - q z| < ε := by
        simpa only [Real.dist_eq, abs_sub_comm, hqEq z hz] using hclose
      have hbound := abs_lt.mp hclose'
      constructor <;> linarith

/-- A compactly contained Lipschitz exhaustion of a finite union of boxes.
The perturbations separate every coordinate face, so each finite union in the
exhaustion has Lipschitz boundary. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_finite_union_lipschitz_inner_exhaustion_source {n N : ℕ}
    (hn : 2 ≤ n) (lo hi : Fin N → PParabolic.Space n)
    (hbox : ∀ j i, lo j i < hi j i)
    (hconn : IsConnected (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) :
    ∃ Dseq : ℕ → Set (PParabolic.Space n),
      (∀ ℓ, (Dseq ℓ).Nonempty ∧ IsOpen (Dseq ℓ) ∧ Bornology.IsBounded (Dseq ℓ) ∧
        IsConnected (Dseq ℓ) ∧ PParabolic.Analysis.HasLipschitzBoundary (Dseq ℓ) ∧
        closure (Dseq ℓ) ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ∧
      (∀ K : Set (PParabolic.Space n), IsCompact K → K ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j) →
        ∃ L, ∀ ℓ ≥ L, K ⊆ Dseq ℓ) ∧
      (∀ K : Set (PParabolic.Space n), IsCompact K → K ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j) →
        ∃ L, ∀ ℓ ≥ L, Disjoint K (frontier (Dseq ℓ))) := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  have hN : 0 < N := by
    obtain ⟨x, hx⟩ := hconn.nonempty
    obtain ⟨j, _hj⟩ := Set.mem_iUnion.mp hx
    exact Fin.pos_iff_nonempty.mpr ⟨j⟩
  let width (j : Fin N) (i : Fin n) : ℝ := hi j i - lo j i
  have hwidth (j : Fin N) (i : Fin n) : 0 < width j i := by
    dsimp [width]
    linarith [hbox j i]
  let frac (j : Fin N) (i : Fin n) : ℝ := width j i / (1 + width j i)
  have hfrac (j : Fin N) (i : Fin n) : 0 < frac j i ∧ frac j i ≤ 1 ∧ frac j i ≤ width j i := by
    dsimp [frac]
    have hw := hwidth j i
    constructor
    · exact div_pos hw (by positivity)
    constructor
    · rw [div_le_one (by positivity)]
      linarith
    · exact div_le_self hw.le (by linarith)
  let d (i : Fin n) : ℝ := (1 / (8 * (N : ℝ))) * ∏ j : Fin N, frac j i
  have hdpos (i : Fin n) : 0 < d i := by
    dsimp [d]
    apply mul_pos
    · positivity
    · apply Finset.prod_pos
      intro j hj
      exact (hfrac j i).1
  have hprod_le (j : Fin N) (i : Fin n) : (∏ k : Fin N, frac k i) ≤ frac j i := by
    have hrest : (∏ k ∈ Finset.univ.erase j, frac k i) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro k hk
        exact (hfrac k i).1.le
      · intro k hk
        exact (hfrac k i).2.1
    rw [← Finset.prod_erase_mul Finset.univ (fun k => frac k i) (Finset.mem_univ j)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hrest (hfrac j i).1.le
  have hdbound (j : Fin N) (i : Fin n) :
      ((j.val : ℝ) + 1) * d i ≤ width j i / 8 := by
    have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
    have hjN : (j.val : ℝ) + 1 ≤ (N : ℝ) := by
      have hj : j.val + 1 ≤ N := Nat.succ_le_of_lt j.isLt
      exact_mod_cast hj
    have hbase : d i ≤ width j i / (8 * (N : ℝ)) := by
      dsimp [d]
      calc
        (1 / (8 * (N : ℝ))) * (∏ k : Fin N, frac k i) ≤
            (1 / (8 * (N : ℝ))) * frac j i :=
          mul_le_mul_of_nonneg_left (hprod_le j i) (by positivity)
        _ ≤ (1 / (8 * (N : ℝ))) * width j i :=
          mul_le_mul_of_nonneg_left (hfrac j i).2.2 (by positivity)
        _ = width j i / (8 * (N : ℝ)) := by ring
    calc
      ((j.val : ℝ) + 1) * d i ≤ (N : ℝ) * d i :=
        mul_le_mul_of_nonneg_right hjN (hdpos i).le
      _ ≤ (N : ℝ) * (width j i / (8 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = width j i / 8 := by field_simp [ne_of_gt hNreal]
  let base (q : Fin N × Bool) (i : Fin n) : ℝ := if q.2 then hi q.1 i else lo q.1 i
  let slope (q : Fin N × Bool) : ℝ :=
    if q.2 then -((2 * (q.1.val : ℝ)) + 2) else (2 * (q.1.val : ℝ) + 1)
  have hslope_inj : Function.Injective slope := by
    intro q r heq
    rcases q with ⟨j, bj⟩
    rcases r with ⟨k, bk⟩
    cases bj <;> cases bk
    · dsimp [slope] at heq
      have hjk : (j.val : ℝ) = k.val := by linarith
      have hjk' : j.val = k.val := by exact_mod_cast hjk
      have hjk'' : j = k := Fin.ext hjk'
      subst k
      rfl
    · dsimp [slope] at heq
      have hleft : 0 < (2 * (j.val : ℝ) + 1) := by positivity
      have hright : 0 < (2 * (k.val : ℝ) + 2) := by positivity
      linarith
    · dsimp [slope] at heq
      have hleft : 0 < (2 * (k.val : ℝ) + 1) := by positivity
      have hright : 0 < (2 * (j.val : ℝ) + 2) := by positivity
      linarith
    · dsimp [slope] at heq
      have hjk : (j.val : ℝ) = k.val := by linarith
      have hjk' : j.val = k.val := by exact_mod_cast hjk
      have hjk'' : j = k := Fin.ext hjk'
      subst k
      rfl
  let alpha (i : Fin n) (q : Fin N × Bool) : ℝ := slope q * d i
  have halpha_inj (i : Fin n) : Function.Injective (alpha i) := by
    intro q r heq
    have hdne : d i ≠ 0 := ne_of_gt (hdpos i)
    have hs : slope q = slope r := by
      have hh := heq
      dsimp [alpha] at hh
      field_simp [hdne] at hh
      exact hh
    exact hslope_inj hs
  let face (t : ℝ) (i : Fin n) (q : Fin N × Bool) : ℝ := base q i + t * alpha i q
  let loIn (t : ℝ) (j : Fin N) (i : Fin n) : ℝ := face t i (j, false)
  let hiIn (t : ℝ) (j : Fin N) (i : Fin n) : ℝ := face t i (j, true)
  let DIn (t : ℝ) : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (loIn t j) (hiIn t j)
  let oldBox (j : Fin N) : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let oldCenter (j : Fin N) : PParabolic.Space n := fun i => (lo j i + hi j i) / 2
  have hOldCenter (j : Fin N) : oldCenter j ∈ oldBox j := by
    intro i
    exact ⟨left_lt_add_div_two.mpr (hbox j i),
      add_div_two_lt_right.mpr (hbox j i)⟩
  let overlaps (j k : Fin N) : Prop := (oldBox j ∩ oldBox k).Nonempty
  let reaches (j k : Fin N) : Prop := Relation.ReflTransGen overlaps j k
  have hReachAll : ∀ j k : Fin N, reaches j k := by
    intro j k
    by_contra hnot
    let A : Set (PParabolic.Space n) :=
      ⋃ q : {k : Fin N // reaches j k}, oldBox q.1
    let B : Set (PParabolic.Space n) :=
      ⋃ q : {k : Fin N // ¬ reaches j k}, oldBox q.1
    have hAopen : IsOpen A := isOpen_iUnion (fun q => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
    have hBopen : IsOpen B := isOpen_iUnion (fun q => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _)
    have hDsub : D ⊆ A ∪ B := by
      intro x hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      by_cases hi : reaches j i
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
    have hANe : (D ∩ A).Nonempty := by
      refine ⟨oldCenter j, ?_, ?_⟩
      · exact Set.mem_iUnion.mpr ⟨j, hOldCenter j⟩
      · exact Set.mem_iUnion.mpr ⟨⟨j, Relation.ReflTransGen.refl⟩,
          hOldCenter j⟩
    have hBNe : (D ∩ B).Nonempty := by
      refine ⟨oldCenter k, ?_, ?_⟩
      · exact Set.mem_iUnion.mpr ⟨k, hOldCenter k⟩
      · exact Set.mem_iUnion.mpr ⟨⟨k, hnot⟩, hOldCenter k⟩
    have hAB : Disjoint A B := by
      apply Set.disjoint_left.mpr
      intro x hxA hxB
      obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp hxA
      obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxB
      have hedge : overlaps q.1 r.1 := ⟨x, hxq, hxr⟩
      exact r.2 (Relation.ReflTransGen.tail q.2 hedge)
    obtain ⟨x, ⟨_hxD, hxAB⟩⟩ :=
      hconn.isPreconnected A B hAopen hBopen hDsub hANe hBNe
    exact Set.disjoint_left.mp hAB hxAB.1 hxAB.2
  let overlapPoint (q : {q : Fin N × Fin N // overlaps q.1 q.2}) : PParabolic.Space n :=
    Classical.choose q.2
  have hOverlapPoint (q : {q : Fin N × Fin N // overlaps q.1 q.2}) :
      overlapPoint q ∈ oldBox q.1.1 ∩ oldBox q.1.2 := Classical.choose_spec q.2
  let innerBox (t : ℝ) (j : Fin N) : Set (PParabolic.Space n) :=
    PParabolic.Analysis.Comparison.spatialBox (loIn t j) (hiIn t j)
  let pairGood (j k : Fin N) : Set ℝ :=
    if h : overlaps j k then
      {t | overlapPoint ⟨(j, k), h⟩ ∈ innerBox t j ∧
        overlapPoint ⟨(j, k), h⟩ ∈ innerBox t k}
    else Set.univ
  let goodTimes : Set ℝ := ⋂ q : Fin N × Fin N, pairGood q.1 q.2
  have hLoContinuous (j : Fin N) (i : Fin n) :
      Continuous (fun t : ℝ => loIn t j i) := by
    simp [loIn, face, base, slope, alpha]
    fun_prop
  have hHiContinuous (j : Fin N) (i : Fin n) :
      Continuous (fun t : ℝ => hiIn t j i) := by
    simp [hiIn, face, base, slope, alpha]
    fun_prop
  have hInnerBoxOpen (j : Fin N) (x : PParabolic.Space n) :
      IsOpen {t : ℝ | x ∈ innerBox t j} := by
    change IsOpen {t : ℝ | ∀ i, loIn t j i < x i ∧ x i < hiIn t j i}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite (fun i =>
      (isOpen_Iio.preimage (hLoContinuous j i)).inter
        (isOpen_Ioi.preimage (hHiContinuous j i)))
  have hPairGoodOpen (j k : Fin N) : IsOpen (pairGood j k) := by
    by_cases h : overlaps j k
    · have hpair : pairGood j k =
          {t | overlapPoint ⟨(j, k), h⟩ ∈ innerBox t j ∧
            overlapPoint ⟨(j, k), h⟩ ∈ innerBox t k} := dif_pos h
      rw [hpair]
      exact (hInnerBoxOpen j (overlapPoint ⟨(j, k), h⟩)).inter
        (hInnerBoxOpen k (overlapPoint ⟨(j, k), h⟩))
    · simp [pairGood, h]
  have hGoodOpen : IsOpen goodTimes :=
    isOpen_iInter_of_finite (fun q => hPairGoodOpen q.1 q.2)
  have hZeroInInner (j : Fin N) (x : PParabolic.Space n) (hx : x ∈ oldBox j) :
      x ∈ innerBox 0 j := by
    simpa [innerBox, loIn, hiIn, face, base, slope, alpha, oldBox] using hx
  have hZeroGood : (0 : ℝ) ∈ goodTimes := by
    apply Set.mem_iInter.mpr
    intro q
    by_cases h : overlaps q.1 q.2
    · let q' : {q : Fin N × Fin N // overlaps q.1 q.2} := ⟨q, h⟩
      have hx := hOverlapPoint q'
      have hzero : overlapPoint q' ∈ innerBox 0 q.1 ∧
          overlapPoint q' ∈ innerBox 0 q.2 :=
        ⟨hZeroInInner q.1 (overlapPoint q') hx.1,
          hZeroInInner q.2 (overlapPoint q') hx.2⟩
      simpa only [pairGood, dif_pos h, Set.mem_ofPred_eq] using hzero
    · simp [pairGood, h]
  obtain ⟨rconn, hrconn, hGoodBall⟩ :=
    Metric.isOpen_iff.mp hGoodOpen 0 hZeroGood
  let root (r : Fin n × ((Fin N × Bool) × (Fin N × Bool))) : ℝ :=
    (base r.2.2 r.1 - base r.2.1 r.1) /
      (alpha r.1 r.2.1 - alpha r.1 r.2.2)
  let bad : Set ℝ := Set.range root
  have hbad : bad.Finite := Set.finite_range root
  have havoid (ε : ℝ) (hε : 0 < ε) : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t ∉ bad := by
    let f : ℕ → ℝ := fun m => ε / ((m : ℝ) + 2)
    have hf : Function.Injective f := by
      intro m k hmk
      have he : ε * ((k : ℝ) + 2) = ε * ((m : ℝ) + 2) := by
        dsimp [f] at hmk
        field_simp [ne_of_gt hε] at hmk
        nlinarith [hmk]
      have hcast : (m : ℝ) = k := by nlinarith [he, hε]
      exact Nat.cast_injective hcast
    have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf
    have hnot : ∃ m, f m ∉ bad := by
      by_contra hall
      have hsub : Set.range f ⊆ bad := by
        rintro x ⟨m, rfl⟩
        by_contra hx
        exact hall ⟨m, hx⟩
      exact hbad.not_infinite (hinf.mono hsub)
    obtain ⟨m, hm⟩ := hnot
    refine ⟨f m, ?_, ?_, hm⟩
    · dsimp [f]
      positivity
    · dsimp [f]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
  let tbound (ℓ : ℕ) : ℝ := min (1 / ((ℓ : ℝ) + 2)) rconn
  have htbound (ℓ : ℕ) : 0 < tbound ℓ := lt_min (by positivity) hrconn
  let tseq (ℓ : ℕ) : ℝ := Classical.choose (havoid (tbound ℓ) (htbound ℓ))
  let Dseq : ℕ → Set (PParabolic.Space n) := fun ℓ => DIn (tseq ℓ)
  have htseq (ℓ : ℕ) : 0 < tseq ℓ ∧ tseq ℓ < 1 / ((ℓ : ℝ) + 2) ∧
      tseq ℓ < rconn ∧ tseq ℓ ∉ bad := by
    have hs := Classical.choose_spec (havoid (tbound ℓ) (htbound ℓ))
    refine ⟨hs.1, ?_, ?_, hs.2.2⟩
    · exact lt_of_lt_of_le hs.2.1 (min_le_left _ _)
    · exact lt_of_lt_of_le hs.2.1 (min_le_right _ _)
  have hInBox (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (j : Fin N) (i : Fin n) :
      loIn t j i < hiIn t j i := by
    have hs := hdbound j i
    have hcoef : 0 < ((4 * (j.val : ℝ) + 3) * d i) := mul_pos (by positivity) (hdpos i)
    have hcoef_le : ((4 * (j.val : ℝ) + 3) * d i) ≤ width j i / 2 := by
      have hj : (4 * (j.val : ℝ) + 3) ≤ 4 * ((j.val : ℝ) + 1) := by nlinarith
      calc
        ((4 * (j.val : ℝ) + 3) * d i) ≤ (4 * ((j.val : ℝ) + 1)) * d i :=
          mul_le_mul_of_nonneg_right hj (hdpos i).le
        _ = 4 * (((j.val : ℝ) + 1) * d i) := by ring
        _ ≤ 4 * (width j i / 8) := by nlinarith [hs]
        _ = width j i / 2 := by ring
    have hmove : t * ((4 * (j.val : ℝ) + 3) * d i) < width j i / 2 := by
      have htcoef := mul_lt_mul_of_pos_right ht1 hcoef
      linarith
    dsimp [loIn, hiIn, face, base, slope, alpha, width]
    nlinarith [hmove]
  let innerCenter (t : ℝ) (j : Fin N) : PParabolic.Space n :=
    fun i => (loIn t j i + hiIn t j i) / 2
  have hInnerCenter (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (j : Fin N) :
      innerCenter t j ∈ innerBox t j := by
    intro i
    exact ⟨left_lt_add_div_two.mpr (hInBox t ht ht1 j i),
      add_div_two_lt_right.mpr (hInBox t ht ht1 j i)⟩
  have hInnerConnected (t : ℝ) (ht : 0 < t) (ht1 : t < 1)
      (hgood : t ∈ goodTimes) : IsConnected (DIn t) := by
    have hboxConnected (j : Fin N) : IsConnected (innerBox t j) := by
      simpa [innerBox] using
        Wiener.Comparison.spatialBox_isConnected_source (loIn t j) (hiIn t j) (hInBox t ht ht1 j)
    have hboxSubset (j : Fin N) : innerBox t j ⊆ DIn t := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨j, by simpa [innerBox] using hx⟩
    have hcenterIn (j : Fin N) : innerCenter t j ∈ DIn t :=
      Set.mem_iUnion.mpr ⟨j, hInnerCenter t ht ht1 j⟩
    let component (j : Fin N) : Set (PParabolic.Space n) :=
      connectedComponentIn (DIn t) (innerCenter t j)
    have hboxInComponent (j : Fin N) : innerBox t j ⊆ component j := by
      exact (hboxConnected j).2.subset_connectedComponentIn
        (hInnerCenter t ht ht1 j) (hboxSubset j)
    have hpointComponent (j : Fin N) {x : PParabolic.Space n} (hx : x ∈ innerBox t j) :
        connectedComponentIn (DIn t) x = component j :=
      (connectedComponentIn_eq (hboxInComponent j hx)).symm
    have hedgeComponent (j k : Fin N) (hjk : overlaps j k) :
        component j = component k := by
      have hpair := Set.mem_iInter.mp hgood (j, k)
      let q : {q : Fin N × Fin N // overlaps q.1 q.2} := ⟨(j, k), hjk⟩
      have hpair' : overlapPoint q ∈ innerBox t j ∧
          overlapPoint q ∈ innerBox t k := by
        simpa only [pairGood, dif_pos hjk, Set.mem_ofPred_eq] using hpair
      exact (hpointComponent j hpair'.1).symm.trans (hpointComponent k hpair'.2)
    have hcomponentReach : ∀ j k : Fin N, reaches j k → component j = component k := by
      intro j k hpath
      induction hpath with
      | refl => rfl
      | tail hpath hedge ih => exact ih.trans (hedgeComponent _ _ hedge)
    let j₀ : Fin N := ⟨0, hN⟩
    have hj₀ : innerCenter t j₀ ∈ DIn t := hcenterIn j₀
    have hDcomponent : DIn t = connectedComponentIn (DIn t) (innerCenter t j₀) := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
        have hxmem : x ∈ connectedComponentIn (DIn t) x := mem_connectedComponentIn hx
        have hxcomponent : connectedComponentIn (DIn t) x = component j :=
          hpointComponent j (by simpa [innerBox] using hxj)
        have hcenters := hcomponentReach j₀ j (hReachAll j₀ j)
        have hxeq : connectedComponentIn (DIn t) x =
            connectedComponentIn (DIn t) (innerCenter t j₀) := by
          exact hxcomponent.trans hcenters.symm
        rw [hxeq] at hxmem
        exact hxmem
      · exact connectedComponentIn_subset (DIn t) (innerCenter t j₀)
    rw [hDcomponent]
    exact isConnected_connectedComponentIn_iff.mpr hj₀
  have hFaces (ℓ : ℕ) (i : Fin n) :
      Function.Injective (fun q : Fin N × Bool => if q.2 = true then hiIn (tseq ℓ) q.1 i else loIn (tseq ℓ) q.1 i) := by
    intro q r heq
    have hq : (if q.2 = true then hiIn (tseq ℓ) q.1 i else loIn (tseq ℓ) q.1 i) = face (tseq ℓ) i q := by
      rcases q with ⟨j, b⟩
      cases b <;> rfl
    have hr : (if r.2 = true then hiIn (tseq ℓ) r.1 i else loIn (tseq ℓ) r.1 i) = face (tseq ℓ) i r := by
      rcases r with ⟨j, b⟩
      cases b <;> rfl
    have heq' : face (tseq ℓ) i q = face (tseq ℓ) i r := by rw [← hq, ← hr]; exact heq
    by_contra hqr
    have hα : alpha i q ≠ alpha i r := fun hh => hqr (halpha_inj i hh)
    have hden : alpha i q - alpha i r ≠ 0 := sub_ne_zero.mpr hα
    have hlinear : tseq ℓ * (alpha i q - alpha i r) = base r i - base q i := by
      dsimp [face] at heq
      nlinarith [heq]
    have hroot : tseq ℓ = root (i, (q, r)) := by
      dsimp [root]
      calc
        tseq ℓ = (tseq ℓ * (alpha i q - alpha i r)) / (alpha i q - alpha i r) := by
          field_simp [hden]
        _ = (base r i - base q i) / (alpha i q - alpha i r) := by rw [hlinear]
    exact (htseq ℓ).2.2.2 (Set.mem_range.mpr ⟨(i, (q, r)), hroot.symm⟩)
  have hInOpen (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : IsOpen (DIn t) := by
    dsimp [DIn]
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (loIn t j) (hiIn t j))
  have hInBounded (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : Bornology.IsBounded (DIn t) := by
    apply Bornology.isBounded_iUnion.mpr
    intro j
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (loIn t j) (hiIn t j)).isBounded.subset subset_closure
  have hGoodSeq (ℓ : ℕ) : tseq ℓ ∈ goodTimes := by
    have hball : tseq ℓ ∈ Metric.ball (0 : ℝ) rconn := by
      rw [Metric.mem_ball]
      simpa [Real.dist_eq, abs_of_pos (htseq ℓ).1] using (htseq ℓ).2.2.1
    exact hGoodBall hball
  have hDseqNonempty (ℓ : ℕ) : (Dseq ℓ).Nonempty := by
    refine ⟨innerCenter (tseq ℓ) ⟨0, hN⟩, ?_⟩
    change innerCenter (tseq ℓ) ⟨0, hN⟩ ∈ DIn (tseq ℓ)
    exact Set.mem_iUnion.mpr ⟨⟨0, hN⟩,
      by simpa [innerBox] using hInnerCenter (tseq ℓ) (htseq ℓ).1 (by
        have heps : 1 / ((ℓ : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          have hℓ0 : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
          nlinarith
        exact (htseq ℓ).2.1.trans heps) ⟨0, hN⟩ ⟩
  have hDseqConnected (ℓ : ℕ) : IsConnected (Dseq ℓ) := by
    change IsConnected (DIn (tseq ℓ))
    apply hInnerConnected (tseq ℓ) (htseq ℓ).1
    · have heps : 1 / ((ℓ : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        have hℓ0 : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        nlinarith
      exact (htseq ℓ).2.1.trans heps
    · exact hGoodSeq ℓ
  have hInLip (ℓ : ℕ) : PParabolic.Analysis.HasLipschitzBoundary (DIn (tseq ℓ)) :=
    PParabolic.Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn (loIn (tseq ℓ)) (hiIn (tseq ℓ))
      (hInBox (tseq ℓ) (htseq ℓ).1 (by
        have heps : 1 / ((ℓ : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          have hℓ0 : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
          nlinarith
        exact (htseq ℓ).2.1.trans heps)) (hFaces ℓ)
  have hInClosure (ℓ : ℕ) : closure (Dseq ℓ) ⊆ D := by
    intro x hx
    rw [closure_iUnion_of_finite] at hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    have hc := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds (loIn (tseq ℓ) j) (hiIn (tseq ℓ) j) hxj
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    intro i
    have hlo : lo j i < loIn (tseq ℓ) j i := by
      have hcoef : 0 < (2 * (j.val : ℝ) + 1) * d i := mul_pos (by positivity) (hdpos i)
      calc
        lo j i < lo j i + tseq ℓ * ((2 * (j.val : ℝ) + 1) * d i) :=
          lt_add_of_pos_right _ (mul_pos (htseq ℓ).1 hcoef)
        _ = loIn (tseq ℓ) j i := by simp [loIn, face, base, slope, alpha]
    have hhi : hiIn (tseq ℓ) j i < hi j i := by
      have hcoef : 0 < (2 * (j.val : ℝ) + 2) * d i := mul_pos (by positivity) (hdpos i)
      calc
        hiIn (tseq ℓ) j i = hi j i - tseq ℓ * ((2 * (j.val : ℝ) + 2) * d i) := by
          simp [hiIn, face, base, slope, alpha]
          ring
        _ < hi j i := sub_lt_self _ (mul_pos (htseq ℓ).1 hcoef)
    exact ⟨hlo.trans_le (hc i).1, (hc i).2.trans_lt hhi⟩
  let W (k : ℕ) : Set (PParabolic.Space n) := DIn (1 / ((k : ℝ) + 2))
  have hWopen (k : ℕ) : IsOpen (W k) := by
    apply hInOpen
    · positivity
    · rw [div_lt_one (by positivity)]
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
  have hWsubset (k : ℕ) : W k ⊆ D := by
    intro x hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    have ht0 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have ht1 : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    intro i
    have hcoefL : 0 < (2 * (j.val : ℝ) + 1) * d i := mul_pos (by positivity) (hdpos i)
    have hcoefU : 0 < (2 * (j.val : ℝ) + 2) * d i := mul_pos (by positivity) (hdpos i)
    have hlow : lo j i + 1 / ((k : ℝ) + 2) * ((2 * (j.val : ℝ) + 1) * d i) < x i := by
      simpa [loIn, face, base, slope, alpha] using (hxj i).1
    have hhigh : x i < hi j i + 1 / ((k : ℝ) + 2) * (-(2 * (j.val : ℝ) + 2) * d i) := by
      simpa [hiIn, face, base, slope, alpha] using (hxj i).2
    have hupper : hi j i + 1 / ((k : ℝ) + 2) * (-(2 * (j.val : ℝ) + 2) * d i) < hi j i := by
      have hmove := mul_pos ht0 hcoefU
      nlinarith
    constructor
    · exact (lt_add_of_pos_right (lo j i) (mul_pos ht0 hcoefL)).trans hlow
    · exact hhigh.trans hupper
  have hWmono {k ℓ : ℕ} (hk : k ≤ ℓ) : W k ⊆ Dseq ℓ := by
    intro x hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    have hden : 1 / ((ℓ : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hk 2
    have ht : tseq ℓ < 1 / ((k : ℝ) + 2) := (htseq ℓ).2.1.trans_le hden
    change x ∈ Dseq ℓ
    change x ∈ DIn (tseq ℓ)
    change x ∈ ⋃ j', PParabolic.Analysis.Comparison.spatialBox (loIn (tseq ℓ) j') (hiIn (tseq ℓ) j')
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    intro i
    have hlow : lo j i + 1 / ((k : ℝ) + 2) * ((2 * (j.val : ℝ) + 1) * d i) < x i := by
      simpa [loIn, face, base, slope, alpha] using (hxj i).1
    have hhigh : x i < hi j i + 1 / ((k : ℝ) + 2) * (-(2 * (j.val : ℝ) + 2) * d i) := by
      simpa [hiIn, face, base, slope, alpha] using (hxj i).2
    have hcoefL : 0 < (2 * (j.val : ℝ) + 1) * d i := mul_pos (by positivity) (hdpos i)
    have hcoefU : 0 < (2 * (j.val : ℝ) + 2) * d i := mul_pos (by positivity) (hdpos i)
    have hmoveL := mul_lt_mul_of_pos_right ht hcoefL
    have hmoveU := mul_lt_mul_of_pos_right ht hcoefU
    have hlowNext : lo j i + tseq ℓ * ((2 * (j.val : ℝ) + 1) * d i) < x i := by
      have hstep : lo j i + tseq ℓ * ((2 * (j.val : ℝ) + 1) * d i) <
          lo j i + 1 / ((k : ℝ) + 2) * ((2 * (j.val : ℝ) + 1) * d i) := by
        nlinarith [hmoveL]
      exact hstep.trans hlow
    have hhighNext : x i < hi j i + tseq ℓ * (-(2 * (j.val : ℝ) + 2) * d i) := by
      have hstep : hi j i + 1 / ((k : ℝ) + 2) * (-(2 * (j.val : ℝ) + 2) * d i) <
          hi j i + tseq ℓ * (-(2 * (j.val : ℝ) + 2) * d i) := by nlinarith [hmoveU]
      exact hhigh.trans hstep
    constructor
    · simpa [loIn, face, base, slope, alpha] using hlowNext
    · simpa [hiIn, face, base, slope, alpha] using hhighNext

  have hWcovers : D ⊆ ⋃ k : ℕ, W k := by
    intro x hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    let gap (i : Fin n) := min (x i - lo j i) (hi j i - x i)
    let A : Set ℝ := ⋂ i : Fin n, Iio (gap i / (2 * (((j.val : ℝ) + 1) * d i)))
    have hAopen : IsOpen A := isOpen_iInter_of_finite (fun _ => isOpen_Iio)
    have hA0 : (0 : ℝ) ∈ A := by
      apply Set.mem_iInter.mpr
      intro i
      have hgap1 : 0 < x i - lo j i := sub_pos.mpr (hxj i).1
      have hgap2 : 0 < hi j i - x i := sub_pos.mpr (hxj i).2
      have hgap : 0 < gap i := lt_min hgap1 hgap2
      have hc : 0 < 2 * (((j.val : ℝ) + 1) * d i) :=
        mul_pos (by norm_num) (mul_pos (by positivity) (hdpos i))
      change 0 < gap i / (2 * (((j.val : ℝ) + 1) * d i))
      exact div_pos hgap hc
    have hAnhds : A ∈ 𝓝 (0 : ℝ) := hAopen.mem_nhds hA0
    have htendsto : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat, one_div] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    obtain ⟨k, hkA⟩ := htendsto.eventually hAnhds |>.exists
    have hxW : x ∈ W k := by
      change x ∈ DIn (1 / ((k : ℝ) + 2))
      change x ∈ ⋃ j', PParabolic.Analysis.Comparison.spatialBox (loIn (1 / ((k : ℝ) + 2)) j') (hiIn (1 / ((k : ℝ) + 2)) j')
      apply Set.mem_iUnion.mpr
      refine ⟨j, ?_⟩
      intro i
      have hki : 1 / ((k : ℝ) + 2) < gap i / (2 * (((j.val : ℝ) + 1) * d i)) :=
        Set.mem_Iio.mp ((Set.mem_iInter.mp hkA) i)
      have hc : 0 < 2 * (((j.val : ℝ) + 1) * d i) :=
        mul_pos (by norm_num) (mul_pos (by positivity) (hdpos i))
      have hmove := (lt_div_iff₀ hc).mp hki
      have hgap1 : gap i ≤ x i - lo j i := min_le_left _ _
      have hgap2 : gap i ≤ hi j i - x i := min_le_right _ _
      have hcoefL : (2 * (j.val : ℝ) + 1) * d i ≤ 2 * (((j.val : ℝ) + 1) * d i) := by
        have hd := (hdpos i).le
        nlinarith
      have hcoefU : (2 * (j.val : ℝ) + 2) * d i = 2 * (((j.val : ℝ) + 1) * d i) := by ring
      have hmoveL := mul_le_mul_of_nonneg_left hcoefL (by positivity : 0 ≤ 1 / ((k : ℝ) + 2))
      have hmoveLgap : 1 / ((k : ℝ) + 2) * ((2 * (j.val : ℝ) + 1) * d i) < gap i := by
        exact lt_of_le_of_lt hmoveL hmove
      have hmoveUgap : 1 / ((k : ℝ) + 2) * ((2 * (j.val : ℝ) + 2) * d i) < gap i := by
        simpa [hcoefU] using hmove
      have hgap1 : gap i ≤ x i - lo j i := min_le_left _ _
      have hgap2 : gap i ≤ hi j i - x i := min_le_right _ _
      change loIn (1 / ((k : ℝ) + 2)) j i < x i ∧
        x i < hiIn (1 / ((k : ℝ) + 2)) j i
      constructor
      · dsimp [loIn, face, base, slope, alpha]
        nlinarith [hgap1, hmoveLgap]
      · dsimp [hiIn, face, base, slope, alpha]
        nlinarith [hgap2, hmoveUgap]
    exact Set.mem_iUnion.mpr ⟨k, hxW⟩
  have hWcofinal (K : Set (PParabolic.Space n)) (hK : IsCompact K) (hKD : K ⊆ D) :
      ∃ L, ∀ ℓ ≥ L, K ⊆ Dseq ℓ := by
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hWopen (fun x hx => hWcovers (hKD hx))
    by_cases hKne : K.Nonempty
    · have hsne : s.Nonempty := by
        obtain ⟨x, hx⟩ := hKne
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hs hx)
        obtain ⟨hks, _⟩ := Set.mem_iUnion.mp hk
        exact ⟨k, hks⟩
      refine ⟨s.max' hsne, ?_⟩
      intro ℓ hL x hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hs hx)
      obtain ⟨hks, hxW⟩ := Set.mem_iUnion.mp hk
      exact hWmono (le_trans (s.le_max' k hks) hL) hxW
    · refine ⟨0, ?_⟩
      intro ℓ hL x hx
      exact False.elim (hKne ⟨x, hx⟩)
  refine ⟨Dseq, ?_, hWcofinal, ?_⟩
  · intro ℓ
    have ht1 : tseq ℓ < 1 := by
      have heps : 1 / ((ℓ : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        have hℓ : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        nlinarith
      exact (htseq ℓ).2.1.trans heps
    exact ⟨hDseqNonempty ℓ, hInOpen (tseq ℓ) (htseq ℓ).1 ht1,
      hInBounded (tseq ℓ) (htseq ℓ).1 ht1, hDseqConnected ℓ,
      hInLip ℓ, hInClosure ℓ⟩
  · intro K hK hKD
    obtain ⟨L, hL⟩ := hWcofinal K hK hKD
    refine ⟨L, ?_⟩
    intro ℓ hℓ
    apply Set.disjoint_left.mpr
    intro x hxK hxfront
    have hxDℓ : x ∈ Dseq ℓ := hL ℓ hℓ hxK
    have ht1 : tseq ℓ < 1 := by
      have heps : 1 / ((ℓ : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        have hℓ : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        nlinarith
      exact (htseq ℓ).2.1.trans heps
    rw [(hInOpen (tseq ℓ) (htseq ℓ).1 ht1).frontier_eq] at hxfront
    exact hxfront.2 hxDℓ

/-- The homogeneous limit is bounded above and below by the obstacle data. -/
private theorem finite_union_homogeneous_limit_sandwich_source {n N : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n) (_hbox : ∀ j i, lo j i < hi j i)
    (_hconn : IsConnected (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (hlip : PParabolic.Analysis.HasLipschitzBoundary (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (a b : ℝ) (hab : a < b)
    (_U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen _U)
    (_hKU : closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ _U)
    (u : PParabolic.Space n × ℝ → EReal) (_hu : PParabolic.IsSuperparabolic p _U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hc : ContinuousOn h (closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b)))
    (hh : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) h)
    (_hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (_hδ : 0 < δ)
    (v₀ : PParabolic.Space n × ℝ → ℝ)
    (hv₀boundary : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      h z - δ ≤ v₀ z)
    (w H₀ : PParabolic.Space n × ℝ → ℝ)
    (hH₀C : ContinuousOn H₀
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hH₀weak : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) H₀)
    (hH₀bd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      H₀ z = v₀ z)
    (hH₀leW : ∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b,
      H₀ z ≤ w z)
    (hwleu : ∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b,
      (w z : EReal) ≤ u z) :
    ∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b,
      ((h z - δ : ℝ) : EReal) ≤ (w z : EReal) ∧
        ((h z - δ : ℝ) : EReal) ≤ u z := by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  have hDopen : IsOpen D := by
    change IsOpen (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    exact isOpen_iUnion (fun j => PParabolic.Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
  have hDbdd : Bornology.IsBounded D := by
    change Bornology.IsBounded (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    exact Bornology.isBounded_iUnion.mpr (fun j =>
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset subset_closure)
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with hsing | hdeg
    · exact hsing.1
    · have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
        nlinarith
      exact hfrac.trans hdeg
  have hp2 : p.val ≠ 2 := by
    rcases hp with hsing | hdeg
    · exact ne_of_lt hsing.2
    · exact ne_of_gt hdeg
  have hclosure : closure (D ×ˢ Ioo a b) = closure D ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hcK : ContinuousOn h (closure D ×ˢ Icc a b) := by
    rw [← hclosure]
    simpa only [D] using hc
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hδsub : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
      (fun z => h z - δ) := by
    have hhsub : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) h :=
      weakSolution_subsolution_source p _ h hh
    simpa only [sub_eq_add_neg, PParabolic.spaceTimeCylinder] using
      (PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder hhsub (-δ))
  have hH₀super : PParabolic.IsWeakSupersolution p
      (D ×ˢ Ioo a b) H₀ := weakSolution_supersolution_source p _ H₀ hH₀weak
  have hδbdH₀ : ∀ z ∈ P, h z - δ ≤ H₀ z := by
    intro z hz
    exact (hv₀boundary z hz).trans_eq (hH₀bd z hz).symm
  have hcompare := PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2 D hDopen
    hDbdd hlip a b hab (fun z => h z - δ) H₀ (hcK.sub continuousOn_const)
    hH₀C hδsub hH₀super hδbdH₀
  intro z hz
  have hδH₀z := hcompare.1 z
    ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  exact ⟨(EReal.coe_le_coe_iff.mpr hδH₀z).trans
      (EReal.coe_le_coe_iff.mpr (hH₀leW z hz)),
    (EReal.coe_le_coe_iff.mpr hδH₀z).trans
      ((EReal.coe_le_coe_iff.mpr (hH₀leW z hz)).trans (hwleu z hz))⟩

/-- Exhaustions yield an inner comparison with a common obstacle and parabolic limit. -/
private theorem finite_union_final_inner_comparison_source {n N : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hconn : IsConnected (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (hlip : PParabolic.Analysis.HasLipschitzBoundary (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hc : ContinuousOn h (closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b)))
    (hh : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) h)
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z)
    (δ : ℝ) (hδ : 0 < δ)
    (v₀ : PParabolic.Space n × ℝ → ℝ)
    (hv₀boundary : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      h z - δ ≤ v₀ z)
    (w H₀ : PParabolic.Space n × ℝ → ℝ)
    (hH₀C : ContinuousOn H₀
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b))
    (hH₀weak : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) H₀)
    (hH₀bd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      H₀ z = v₀ z)
    (hH₀leW : ∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b,
      H₀ z ≤ w z)
    (hwleu : ∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b,
      (w z : EReal) ≤ u z)
    (hw : PParabolic.IsPParabolic p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) w)
    (hwC : ∀ c, a < c → c < b →
      ContinuousOn w (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a c)) :
    ∃ Dseq : ℕ → Set (PParabolic.Space n),
      (∀ ℓ, (Dseq ℓ).Nonempty ∧ IsOpen (Dseq ℓ) ∧ Bornology.IsBounded (Dseq ℓ) ∧
        IsConnected (Dseq ℓ) ∧ PParabolic.Analysis.HasLipschitzBoundary (Dseq ℓ) ∧
        closure (Dseq ℓ) ⊆ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))) ∧
      (∀ K : Set (PParabolic.Space n), IsCompact K → K ⊆ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) →
        ∃ L, ∀ ℓ ≥ L, K ⊆ Dseq ℓ) ∧
      (∀ K : Set (PParabolic.Space n), IsCompact K → K ⊆ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) →
        ∃ L, ∀ ℓ ≥ L, Disjoint K (frontier (Dseq ℓ))) ∧
      ∃ boundaryError : ℕ → ℝ → ℝ → ℝ,
        (∀ ℓ ε η, boundaryError ℓ ε η = 0) ∧
        (∀ ε η, 0 < ε → 0 < η → ε + η < b - a → ∀ ℓ,
          let s := a + ε
          let t := b - η
          let V := Dseq ℓ ×ˢ Ioo s t
          let B := (closure (Dseq ℓ) ×ˢ {s}) ∪ (frontier (Dseq ℓ) ×ˢ Icc s t)
          ((PParabolic.IsPParabolic p V h ∧
              PParabolic.IsPParabolic p V w) ∧
            (ContinuousOn h (closure (Dseq ℓ) ×ˢ Icc s t) ∧
              ContinuousOn w (closure (Dseq ℓ) ×ˢ Icc s t) ∧
              Disjoint (Dseq ℓ ×ˢ {t}) B ∧
              (∀ z ∈ B, h z - δ ≤ w z + boundaryError ℓ ε η) ∧
              (∀ z ∈ closure (Dseq ℓ) ×ˢ Icc s t, h z - δ ≤ w z)))) ∧
        (∀ ε η, Tendsto (fun ℓ => boundaryError ℓ ε η) atTop (𝓝 0)) ∧
        (∀ η, 0 < η → Tendsto (fun ε => boundaryError 0 ε η) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
        (∀ ε, 0 < ε → Tendsto (fun η => boundaryError 0 ε η) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
        (∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b, ∃ L, ∀ ℓ ≥ L, ∀ ε, 0 < ε → ε < z.2 - a →
          ∀ η, 0 < η → η < b - z.2 → z ∈ Dseq ℓ ×ˢ Ioo (a + ε) (b - η)) ∧
        (∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b, ((h z - δ : ℝ) : EReal) ≤ (w z : EReal))
:= by
  classical
  let D : Set (PParabolic.Space n) := ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  obtain ⟨Dseq, hDseq, hcofinal, hfrontier⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_finite_union_lipschitz_inner_exhaustion_source hn lo hi hbox hconn
  have hclosure : closure (D ×ˢ Ioo a b) = closure D ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_Ioo hab.ne]
  have hcK : ContinuousOn h (closure D ×ˢ Icc a b) := by
    rw [← hclosure]
    simpa only [D] using hc
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with hsing | hdeg
    · exact hsing.1
    · have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
        nlinarith
      exact hfrac.trans hdeg
  have hp2 : p.val ≠ 2 := by
    rcases hp with hsing | hdeg
    · exact ne_of_lt hsing.2
    · exact ne_of_gt hdeg
  have hcomp := finite_union_homogeneous_limit_sandwich_source hn p hp lo hi hbox
    hconn hlip a b hab U hU hKU u hu h hc hh hbd δ hδ v₀ hv₀boundary
    w H₀ hH₀C hH₀weak hH₀bd hH₀leW hwleu
  let boundaryError : ℕ → ℝ → ℝ → ℝ := fun _ _ _ => 0
  refine ⟨Dseq, hDseq, hcofinal, hfrontier, ⟨boundaryError, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ℓ ε η
    rfl
  · intro ε η hε hη hsum ℓ
    let s := a + ε
    let t := b - η
    let V := Dseq ℓ ×ˢ Ioo s t
    let B := (closure (Dseq ℓ) ×ˢ {s}) ∪ (frontier (Dseq ℓ) ×ˢ Icc s t)
    have hst : s < t := by dsimp [s, t]; linarith
    have haS : a < s := by dsimp [s]; linarith
    have htB : t < b := by dsimp [t]; linarith
    have hclose : closure (Dseq ℓ) ⊆ D := (hDseq ℓ).2.2.2.2.2
    have hDseqSub : Dseq ℓ ⊆ D := subset_closure.trans hclose
    have hVsub : V ⊆ D ×ˢ Ioo a b := by
      rintro z ⟨hzD, hzt⟩
      refine ⟨hDseqSub hzD, ?_⟩
      exact ⟨haS.trans hzt.1, hzt.2.trans htB⟩
    have hcU : ContinuousOn h (D ×ˢ Ioo a b) :=
      hcK.mono (fun z hz => ⟨subset_closure hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩)
    have hpH : PParabolic.IsPParabolic p (D ×ˢ Ioo a b) h := ⟨hcU, hh⟩
    have hpHinner := PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p (D ×ˢ Ioo a b) V hVsub h hpH
    have hpWinner := PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p (D ×ˢ Ioo a b) V hVsub w hw
    have hDclosure : closure (Dseq ℓ) ⊆ closure D := fun z hz => subset_closure (hclose hz)
    have hcInner : ContinuousOn h (closure (Dseq ℓ) ×ˢ Icc s t) :=
      hcK.mono (fun z hz => ⟨hDclosure hz.1, ⟨haS.le.trans hz.2.1, hz.2.2.trans htB.le⟩⟩)
    have hwCInner : ContinuousOn w (closure (Dseq ℓ) ×ˢ Icc s t) := by
      have hcW := hwC t (haS.trans hst) htB
      exact hcW.mono (fun z hz => ⟨hDclosure hz.1, ⟨haS.le.trans hz.2.1, hz.2.2⟩⟩)
    have hBsub : ∀ z ∈ B, z ∈ D ×ˢ Ioo a b := by
      intro z hz
      rcases hz with hbot | hlat
      · rcases hbot with ⟨hx, htime⟩
        have hzs : z.2 = s := Set.mem_singleton_iff.mp htime
        change z.1 ∈ D ∧ z.2 ∈ Ioo a b
        refine ⟨hclose hx, ?_⟩
        rw [hzs]
        exact ⟨haS, hst.trans htB⟩
      · change z.1 ∈ D ∧ z.2 ∈ Ioo a b
        exact ⟨hclose (frontier_subset_closure hlat.1),
          ⟨haS.trans_le hlat.2.1, hlat.2.2.trans_lt htB⟩⟩
    have htopDisjoint : Disjoint (Dseq ℓ ×ˢ {t}) B := by
      apply Set.disjoint_left.mpr
      intro z hzTop hzB
      rcases hzTop with ⟨hx, htimeTop⟩
      rcases hzB with hbot | hlat
      · have htimeBot : z.2 = s := Set.mem_singleton_iff.mp hbot.2
        have htimeTop' : z.2 = t := Set.mem_singleton_iff.mp htimeTop
        exact (ne_of_lt hst) (htimeBot.symm.trans htimeTop')
      · have hxfront : z.1 ∈ frontier (Dseq ℓ) := hlat.1
        rw [(hDseq ℓ).2.1.frontier_eq] at hxfront
        exact hxfront.2 hx
    have hbdInner : ∀ z ∈ B, h z - δ ≤ w z := by
      intro z hz
      exact EReal.coe_le_coe_iff.mp (hcomp z (hBsub z hz)).1
    have hhsubInner : PParabolic.IsWeakSubsolution p V h :=
      weakSolution_subsolution_source p V h hpHinner.2
    have hδsubInner : PParabolic.IsWeakSubsolution p V (fun z => h z - δ) := by
      simpa only [sub_eq_add_neg, PParabolic.spaceTimeCylinder] using
        (PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder hhsubInner (-δ))
    have hwSuperInner : PParabolic.IsWeakSupersolution p V w :=
      weakSolution_supersolution_source p V w hpWinner.2
    have hinnerCmp := PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison hn p hpLow hp2
      (Dseq ℓ) (hDseq ℓ).2.1 (hDseq ℓ).2.2.1 (hDseq ℓ).2.2.2.2.1
      s t hst (fun z => h z - δ) w (hcInner.sub continuousOn_const) hwCInner
      hδsubInner hwSuperInner hbdInner
    refine ⟨⟨hpHinner, hpWinner⟩,
      ⟨hcInner, ⟨hwCInner, ⟨htopDisjoint, ⟨?_, hinnerCmp.1⟩⟩⟩⟩⟩
    · intro z hz
      simpa [boundaryError] using hbdInner z hz
  · intro ε η
    simp [boundaryError]
  · intro η hη
    simp [boundaryError]
  · intro ε hε
    simp [boundaryError]
  · intro z hz
    obtain ⟨L, hL⟩ := hcofinal {z.1} isCompact_singleton (by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hz.1)
    refine ⟨L, ?_⟩
    intro ℓ hℓ ε hε hεz η hη hηz
    have hx : z.1 ∈ Dseq ℓ := hL ℓ hℓ (by simp)
    refine ⟨hx, ⟨?_, ?_⟩⟩
    · change a + ε < z.2
      nlinarith
    · change z.2 < b - η
      nlinarith
  · intro z hz
    exact (hcomp z hz).1

/--
The full connected finite-union comparison keeps the standing exponent range,
the original open neighborhood, the full boundary order, and the before-top
conclusion. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.finite_union_superparabolic_comparison_source {n N : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (lo hi : Fin N → PParabolic.Space n) (hbox : ∀ j i, lo j i < hi j i)
    (hconn : IsConnected (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (hlip : PParabolic.Analysis.HasLipschitzBoundary (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)))
    (a b : ℝ) (hab : a < b)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hKU : closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hc : ContinuousOn h (closure ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b)))
    (hh : PParabolic.IsWeakSolution p
      ((⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b) h)
    (hbd : ∀ z ∈ (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ u z) :
    ∀ z ∈ (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Ioo a b, (h z : EReal) ≤ u z := by
  obtain ⟨m, _, _, huclip, _, _, hbdclip, _⟩ :=
    Wiener.Comparison.finite_union_exact_max_reduction_source p lo hi hconn a b hab U hKU u hu h hc hbd
  let uclip : PParabolic.Space n × ℝ → EReal := fun z => min (u z) (m : EReal)
  have huclip' : PParabolic.IsSuperparabolic p U uclip := by simpa [uclip] using huclip
  have hbdclip' : ∀ z ∈
      (closure (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ {a}) ∪
        (frontier (⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)) ×ˢ Icc a b),
      (h z : EReal) ≤ uclip z := by
    intro z hz
    simpa [uclip] using hbdclip z hz
  intro z hz
  by_contra hnot
  have hgap : u z < (h z : EReal) := lt_of_not_ge hnot
  obtain ⟨c, huc, hch⟩ := EReal.exists_between_coe_real hgap
  have hδ : 0 < h z - c := by
    apply sub_pos.mpr
    exact EReal.coe_lt_coe_iff.mp hch
  obtain ⟨v₀, hv₀C, ⟨M₀, hM₀⟩, hv₀weak, hv₀order, hv₀boundary,
      _hseedConstruction⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_finite_union_lower_seed_source hn p hp lo hi hbox hconn hlip a b hab
      U hU hKU uclip huclip' h hc hbdclip' (h z - c) hδ
  obtain ⟨M, hM, hv₀bound, ⟨hN, states, hstates0, hcycle⟩⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.finite_union_cycle_source hn p hp lo hi hbox hconn hlip a b hab U hU hKU uclip huclip'
      v₀ M₀ hv₀C hM₀ hv₀weak hv₀order h (h z - c) hv₀boundary
  have hpoint := PParabolic.Dirichlet.Internal.Comparison.finite_union_pointwise_limit_source hn p hp lo hi hbox hconn hlip
    a b hab uclip h (h z - c) v₀ M₀ hv₀C hM₀ hv₀weak hv₀order hv₀boundary
    M hM hv₀bound hN states hstates0 hcycle
  obtain ⟨w, H₀, _, _, _, _, hv₀boundary', _, _, _, _, _, _, hwleu,
      hH₀C, hH₀weak, hH₀bd, _, _, hH₀leW, _, _, _, _, _⟩ := hpoint
  have hcomp := Wiener.Comparison.finite_union_homogeneous_limit_sandwich_source hn p hp lo hi hbox
    hconn hlip a b hab U hU hKU uclip huclip' h hc hh hbdclip' (h z - c) hδ
    v₀ hv₀boundary' w H₀ hH₀C hH₀weak hH₀bd hH₀leW hwleu
  have hcoe : h z - (h z - c) = c := by ring
  have hleW : (c : EReal) ≤ (w z : EReal) := by
    have hle := (hcomp z hz).1
    rw [hcoe] at hle
    exact hle
  have hleClip : (w z : EReal) ≤ uclip z := hwleu z hz
  have hle : (c : EReal) ≤ u z := by
    exact hleW.trans (hleClip.trans (min_le_left _ _))
  exact (not_lt_of_ge hle) huc

end Wiener.Comparison
