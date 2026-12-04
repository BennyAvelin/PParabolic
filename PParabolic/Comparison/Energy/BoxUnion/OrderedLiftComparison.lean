/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.Equation.Scaling.Reception.TimeTranslation
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyCore

import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.FluxBalance
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! The source weak equation and the ordered-lift estimate. -/

@[expose] public section

open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

/-- Energy order comparison theorem. -/
private abbrev dd2EnergyOrderStep := @PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2EnergyOrderStepCore

private theorem dd2_energySolution_jointCorrectionValue
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a H : ℝ} (hH : 0 < H) (hDb : Bornology.IsBounded D)
    {F : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)}
    (S : PParabolic.BoxUnionEnergySolution p hD hDb hH F) :
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ,
      StronglyMeasurable U ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
        (S.path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => U (x,t)) := by
  let u : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (S.correction t)
  have hu : AEStronglyMeasurable u (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) :=
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD).continuous.comp_aestronglyMeasurable
      S.correctionMemLp.aestronglyMeasurable
  obtain ⟨U, _G, hU, _hG, hsections, _hmom⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives
      p hD a (a + H) u hu
  refine ⟨U, hU, ?_⟩
  filter_upwards [hsections, S.pathRep] with t ht hpath
  have hgraph : ((u t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (S.correction t) : PParabolic.Space n → ℝ) := by
    change ((S.correction t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (S.correction t).val.snd
    exact (S.correction t).property
  exact (Lp.ext_iff.mp hpath).symm.trans (hgraph.symm.trans ht.1)

private theorem dd2_boundarySup_control
    {n : ℕ} {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    {a H : ℝ} (hH : 0 < H) (F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)) :
    ∃ K : ℝ,
      K = sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) ''
        ((frontier D ×ˢ Icc a (a + H)) ∪ (closure D ×ˢ {a}))) ∧
      0 ≤ K ∧
      ∀ z ∈ (frontier D ×ˢ Icc a (a + H)) ∪ (closure D ×ˢ {a}),
        |F.toFun z - G.toFun z| ≤ K := by
  let bdry : Set (PParabolic.Space n × ℝ) :=
    (frontier D ×ˢ Icc a (a + H)) ∪ (closure D ×ˢ {a})
  let cylinder : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a (a + H)
  have hcompact : IsCompact cylinder := by
    dsimp [cylinder]
    exact hDb.isCompact_closure.prod (isCompact_Icc (a := a) (b := a + H))
  have hsubset : bdry ⊆ cylinder := by
    intro z hz
    rcases z with ⟨x,t⟩
    dsimp [bdry, cylinder] at hz ⊢
    rcases hz with hz | hz
    · rcases hz with ⟨hx,ht⟩
      exact ⟨frontier_subset_closure hx,ht⟩
    · rcases hz with ⟨hx,ht⟩
      simp only [Set.mem_singleton_iff] at ht
      subst t
      exact ⟨hx, ⟨le_rfl, le_add_of_nonneg_right hH.le⟩⟩
  have hFcont : ContinuousOn F.toFun cylinder :=
    F.smooth.continuousOn.mono F.contains
  have hGcont : ContinuousOn G.toFun cylinder :=
    G.smooth.continuousOn.mono G.contains
  obtain ⟨CF,hCF⟩ := hcompact.exists_bound_of_continuousOn hFcont.norm
  obtain ⟨CG,hCG⟩ := hcompact.exists_bound_of_continuousOn hGcont.norm
  let K := sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) '' bdry)
  have himageBound : BddAbove
      ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) '' bdry) := by
    refine ⟨CF + CG, ?_⟩
    rintro y ⟨z,hz,rfl⟩
    have hzc := hsubset hz
    have hFbound : |F.toFun z| ≤ CF := by
      simpa only [Real.norm_eq_abs, abs_abs] using hCF z hzc
    have hGbound : |G.toFun z| ≤ CG := by
      simpa only [Real.norm_eq_abs, abs_abs] using hCG z hzc
    calc
      |F.toFun z - G.toFun z| ≤ |F.toFun z - 0| + |0 - G.toFun z| :=
        abs_sub_le (F.toFun z) 0 (G.toFun z)
      _ = |F.toFun z| + |G.toFun z| := by simp
      _ ≤ CF + CG := add_le_add hFbound hGbound
  have hKnonneg : 0 ≤ K := by
    by_cases hne :
        ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) '' bdry).Nonempty
    · obtain ⟨r,hr⟩ := hne
      rcases hr with ⟨z,hz,rfl⟩
      exact (abs_nonneg _).trans
        (le_csSup himageBound ⟨z,hz,rfl⟩)
    · have hempty :
          ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) '' bdry) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      simp [K, hempty]
  refine ⟨K, ?_, hKnonneg, ?_⟩
  · rfl
  · intro z hz
    exact le_csSup himageBound ⟨z,hz,rfl⟩

private theorem dd2_order_all_time_to_product
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F G : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (pathU pathV : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (U V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
    (hUsm : StronglyMeasurable U) (hVsm : StronglyMeasurable V)
    (hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (pathU.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t)))
    (hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (pathV.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => V (x,t)))
    (EF EG : PParabolic.Space n × ℝ → ℝ) (hEF : Continuous EF) (hEG : Continuous EG)
    (hEFnear : ∀ z ∈ closure D ×ˢ Icc a b, EF =ᶠ[𝓝 z] F.toFun)
    (hEGnear : ∀ z ∈ closure D ×ˢ Icc a b, EG =ᶠ[𝓝 z] G.toFun)
    (k : ℝ)
    (horder : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (pathU t : PParabolic.Space n → ℝ) x + F.toFun (x,t.val) ≤
        (pathV t : PParabolic.Space n → ℝ) x + G.toFun (x,t.val) + k) :
    ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b,
      U z + F.toFun (z.1,z.2.val) ≤ V z + G.toFun (z.1,z.2.val) + k := by
  let coord : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n × ℝ := fun z => (z.1,z.2.val)
  have hcoord : Continuous coord :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let eF : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun z => EF (coord z)
  let eG : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun z => EG (coord z)
  have heF : Continuous eF := hEF.comp hcoord
  have heG : Continuous eG := hEG.comp hcoord
  have hmeas : MeasurableSet
      {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b | U z + eF z ≤ V z + eG z + k} := by
    apply measurableSet_le
    · exact hUsm.measurable.add heF.measurable
    · exact (hVsm.measurable.add heG.measurable).add measurable_const
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      U (x,t) + eF (x,t) ≤ V (x,t) + eG (x,t) + k := by
    filter_upwards [hUrep,hVrep] with t hu hv
    filter_upwards [horder (PParabolic.FunctionSpaces.Evolution.Time.toClosed t), hu, hv,
      ae_restrict_mem hD.measurableSet] with x ho hux hvx hx
    have heFpt : EF (x,t.val) = F.toFun (x,t.val) :=
      (hEFnear (x,t.val) ⟨subset_closure hx,
        ⟨t.property.1.le,t.property.2.le⟩⟩).eq_of_nhds
    have heGpt : EG (x,t.val) = G.toFun (x,t.val) :=
      (hEGnear (x,t.val) ⟨subset_closure hx,
        ⟨t.property.1.le,t.property.2.le⟩⟩).eq_of_nhds
    change U (x,t) + EF (x,t.val) ≤ V (x,t) + EG (x,t.val) + k
    rw [← hux, ← hvx, heFpt, heGpt]
    exact ho
  have hprodExt : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b,
      U z + eF z ≤ V z + eG z + k := by
    change ∀ᵐ z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b), _
    exact (Measure.ae_prod_iff_ae_ae hmeas).2
      ((Measure.ae_ae_comm hmeas).2 htime)
  have hmeasD : MeasurableSet {z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b | z.1 ∈ D} :=
    hD.measurableSet.preimage continuous_fst.measurable
  have hDsections : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, x ∈ D := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact Eventually.of_forall (fun _ => hx)
  have hDprod : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b, z.1 ∈ D := by
    change ∀ᵐ z ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b), _
    exact (Measure.ae_prod_iff_ae_ae hmeasD).2 hDsections
  filter_upwards [hprodExt,hDprod] with z hz hzD
  have heFpt : EF (z.1,z.2.val) = F.toFun (z.1,z.2.val) :=
    (hEFnear (z.1,z.2.val) ⟨subset_closure hzD,
      ⟨z.2.property.1.le,z.2.property.2.le⟩⟩).eq_of_nhds
  have heGpt : EG (z.1,z.2.val) = G.toFun (z.1,z.2.val) :=
    (hEGnear (z.1,z.2.val) ⟨subset_closure hzD,
      ⟨z.2.property.1.le,z.2.property.2.le⟩⟩).eq_of_nhds
  change U z + EF (z.1,z.2.val) ≤ V z + EG (z.1,z.2.val) + k at hz
  rw [heFpt, heGpt] at hz
  exact hz

/-- The comparison and its boundary-supremum contraction for the
actual energy paths and their fixed smooth lifts. -/
theorem _root_.PParabolic.energySolution_order
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a H : ℝ}
    (hH : 0 < H) {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)}
    (S₁ : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (S₂ : PParabolic.BoxUnionEnergySolution p hD hDb hH G) (k : ℝ)
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ x ∈ frontier D,
      F.toFun (x,t.val) ≤ G.toFun (x,t.val) + k)
    (hinitial : ∀ x ∈ D, F.toFun (x,a) ≤ G.toFun (x,a) + k) :
    ∃ U V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ,
        StronglyMeasurable U ∧ StronglyMeasurable V ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
          (S₁.path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => U (x,t))) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
          (S₂.path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => V (x,t))) ∧
        (∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H),
          U z + F.toFun (z.1,z.2.val) ≤ V z + G.toFun (z.1,z.2.val) + k) ∧
        essSup (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
          ((|U z + F.toFun (z.1,z.2.val) -
            (V z + G.toFun (z.1,z.2.val))| : ℝ) : EReal))
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)) ≤
          ((sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) ''
            ((frontier D ×ˢ Icc a (a + H)) ∪ (closure D ×ˢ {a}))) : ℝ) : EReal) := by
  obtain ⟨K,hKeq,hKnonneg,hKbound⟩ :=
    Wiener.Resolutivity.Dirichlet.dd2_boundarySup_control hDb hH F G
  obtain ⟨U,hUsm,hUrep⟩ :=
    Wiener.Resolutivity.Dirichlet.dd2_energySolution_jointCorrectionValue p hD hH hDb S₁
  obtain ⟨V,hVsm,hVrep⟩ :=
    Wiener.Resolutivity.Dirichlet.dd2_energySolution_jointCorrectionValue p hD hH hDb S₂
  obtain ⟨EF,hEFsmooth,_hEFcompact,hEFnear⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨EG,hEGsmooth,_hEGcompact,hEGnear⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb G
  have hEFcont : Continuous EF := hEFsmooth.continuous
  have hEGcont : Continuous EG := hEGsmooth.continuous
  have hinDirect : ∀ x ∈ D,
      F.toFun (x,a) ≤ G.toFun (x,a) + k := hinitial
  obtain ⟨_L0,_Ld0,_q0,_hL0,_hLd0,_hq0,_hq0sm,_hshared0,
      _hEndpoint0,_hStage0,_hIdentity0,_hNonneg0,_hPositiveZero0,hOrderDirect⟩ :=
    Wiener.Resolutivity.Dirichlet.dd2EnergyOrderStep hn p hD hDb hH S₁ S₂ k hboundary hinDirect
  have hbdForwardK : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ x ∈ frontier D,
      F.toFun (x,t.val) ≤ G.toFun (x,t.val) + K := by
    intro t x hx
    have hs := hKbound (x,t.val) (Or.inl ⟨hx,t.property⟩)
    linarith [le_abs_self (F.toFun (x,t.val) - G.toFun (x,t.val))]
  have hinForwardK : ∀ x ∈ D, F.toFun (x,a) ≤ G.toFun (x,a) + K := by
    intro x hx
    have hs := hKbound (x,a) (Or.inr ⟨subset_closure hx, by simp⟩)
    linarith [le_abs_self (F.toFun (x,a) - G.toFun (x,a))]
  obtain ⟨_L1,_Ld1,_q1,_hL1,_hLd1,_hq1,_hq1sm,_hshared1,
      _hEndpoint1,_hStage1,_hIdentity1,_hNonneg1,_hPositiveZero1,hOrderForwardK⟩ :=
    Wiener.Resolutivity.Dirichlet.dd2EnergyOrderStep hn p hD hDb hH S₁ S₂ K hbdForwardK hinForwardK
  have hbdBackwardK : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ x ∈ frontier D,
      G.toFun (x,t.val) ≤ F.toFun (x,t.val) + K := by
    intro t x hx
    have hs := hKbound (x,t.val) (Or.inl ⟨hx,t.property⟩)
    linarith [neg_le_abs (F.toFun (x,t.val) - G.toFun (x,t.val))]
  have hinBackwardK : ∀ x ∈ D, G.toFun (x,a) ≤ F.toFun (x,a) + K := by
    intro x hx
    have hs := hKbound (x,a) (Or.inr ⟨subset_closure hx, by simp⟩)
    linarith [neg_le_abs (F.toFun (x,a) - G.toFun (x,a))]
  obtain ⟨_L2,_Ld2,_q2,_hL2,_hLd2,_hq2,_hq2sm,_hshared2,
      _hEndpoint2,_hStage2,_hIdentity2,_hNonneg2,_hPositiveZero2,hOrderBackwardK⟩ :=
    Wiener.Resolutivity.Dirichlet.dd2EnergyOrderStep hn p hD hDb hH S₂ S₁ K hbdBackwardK hinBackwardK
  have hOrderSource := Wiener.Resolutivity.Dirichlet.dd2_order_all_time_to_product hD F G S₁.path S₂.path
    U V hUsm hVsm hUrep hVrep EF EG hEFcont hEGcont hEFnear hEGnear k hOrderDirect
  have hOrderForwardSource := Wiener.Resolutivity.Dirichlet.dd2_order_all_time_to_product hD F G
    S₁.path S₂.path U V hUsm hVsm hUrep hVrep EF EG hEFcont hEGcont
    hEFnear hEGnear K hOrderForwardK
  have hOrderBackwardSource := Wiener.Resolutivity.Dirichlet.dd2_order_all_time_to_product hD G F
    S₂.path S₁.path V U hVsm hUsm hVrep hUrep EG EF hEGcont hEFcont
    hEGnear hEFnear K hOrderBackwardK
  have hAbsSource : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H),
      |U z + F.toFun (z.1,z.2.val) -
        (V z + G.toFun (z.1,z.2.val))| ≤ K := by
    filter_upwards [hOrderForwardSource,hOrderBackwardSource] with z hf hr
    rw [abs_le]
    constructor <;> linarith [hKnonneg]
  have hAbsEReal : ∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H),
      ((|U z + F.toFun (z.1,z.2.val) -
        (V z + G.toFun (z.1,z.2.val))| : ℝ) : EReal) ≤ (K : EReal) := by
    filter_upwards [hAbsSource] with z hz
    exact EReal.coe_le_coe_iff.mpr hz
  have hess :
      essSup (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
        ((|U z + F.toFun (z.1,z.2.val) -
          (V z + G.toFun (z.1,z.2.val))| : ℝ) : EReal))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)) ≤ (K : EReal) :=
    essSup_le_of_ae_le (K : EReal) hAbsEReal
  refine ⟨U,V,hUsm,hVsm,hUrep,hVrep,hOrderSource, ?_⟩
  calc
    essSup (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
        ((|U z + F.toFun (z.1,z.2.val) -
          (V z + G.toFun (z.1,z.2.val))| : ℝ) : EReal))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)) ≤ (K : EReal) := hess
    _ = ((sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) ''
          ((frontier D ×ˢ Icc a (a + H)) ∪ (closure D ×ˢ {a}))) : ℝ) : EReal) :=
      congrArg (fun r : ℝ => (r : EReal)) hKeq

/-- Fixed-shift dissipation and order estimates imply the boundary-supremum
contraction. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.dd2EnergyOrderProofStep
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a H : ℝ}
    (hH : 0 < H) {F G : PParabolic.Existence.Replacement.SmoothLifting D a (a + H)}
    (S₁ : PParabolic.BoxUnionEnergySolution p hD hDb hH F)
    (S₂ : PParabolic.BoxUnionEnergySolution p hD hDb hH G) (k : ℝ)
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), ∀ x ∈ frontier D,
      F.toFun (x,t.val) ≤ G.toFun (x,t.val) + k)
    (hinitial : ∀ x ∈ D, F.toFun (x,a) ≤ G.toFun (x,a) + k) :
    (∃ L Ld : PParabolic.FunctionSpaces.Evolution.HPath D a (a + H),
      ∃ q : PParabolic.FunctionSpaces.Evolution.Time a (a + H) → PParabolic.MixedGraph p hD,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val))) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), (Ld t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (fderiv ℝ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k).toFun (x,t.val))
            ((0 : PParabolic.Space n),(1 : ℝ)))) ∧
        MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
        AEStronglyMeasurable q (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H)) ∧
        (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q τ) =
            Lp.posPart ((S₁.path - S₂.path) (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) + L.interior τ)) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), s.val ≤ t.val →
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) t) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) s) 0 =
              ∫ τ, ((S₁.derivative - S₂.derivative)
                    (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
                      (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a τ)) +
                  PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (Ld.interior τ)) (q τ)
                ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
        (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H), s.val ≤ t.val →
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) t) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) s) 0 =
              (∫ τ, (S₁.derivative τ - S₂.derivative τ) (q τ)
                  ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
              (∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftForcingPairing p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2DifferenceLift F G k) τ (q τ)
                  ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
          (1 / 2 : ℝ) *
              ‖Lp.posPart ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L) t - 0)‖ ^ 2 +
            ∫ (τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H)),
              (∫ x in {x | 0 < ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L).interior τ :
                PParabolic.Space n → ℝ) x},
                inner ℝ
                  (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x) -
                    PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x))
                  (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x -
                    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x)
                ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                  (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)) t = 0) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
          0 ≤ ∫ (τ : PParabolic.FunctionSpaces.Evolution.Time a (a + H)),
              (∫ x in {x | 0 < ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2OrderedLiftZPath S₁.path S₂.path L).interior τ :
                PParabolic.Space n → ℝ) x},
                inner ℝ
                  (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x) -
                    PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x))
                  (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p F S₁.correction τ x -
                    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd2LiftedGradient p G S₂.correction τ x)
                ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                  (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)) t) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((S₁.path - S₂.path + L) t) 0 = 0) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (a + H),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            (S₁.path t : PParabolic.Space n → ℝ) x + F.toFun (x,t.val) ≤
              (S₂.path t : PParabolic.Space n → ℝ) x + G.toFun (x,t.val) + k)) ∧
      (∃ U V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) → ℝ,
        StronglyMeasurable U ∧ StronglyMeasurable V ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
          (S₁.path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => U (x,t))) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a + H),
          (S₂.path.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => V (x,t))) ∧
        (∀ᵐ z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H),
          U z + F.toFun (z.1,z.2.val) ≤ V z + G.toFun (z.1,z.2.val) + k) ∧
        essSup (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (a + H) =>
          ((|U z + F.toFun (z.1,z.2.val) -
            (V z + G.toFun (z.1,z.2.val))| : ℝ) : EReal))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (a + H)) ≤
          ((sSup ((fun z : PParabolic.Space n × ℝ => |F.toFun z - G.toFun z|) ''
            ((frontier D ×ˢ Icc a (a + H)) ∪ (closure D ×ˢ {a}))) : ℝ) : EReal)) := by
  exact ⟨Wiener.Resolutivity.Dirichlet.dd2EnergyOrderStep hn p hD hDb hH S₁ S₂ k hboundary hinitial,
    PParabolic.energySolution_order hn p hD hDb hH S₁ S₂ k hboundary hinitial⟩

end Wiener.Resolutivity.Dirichlet

end
