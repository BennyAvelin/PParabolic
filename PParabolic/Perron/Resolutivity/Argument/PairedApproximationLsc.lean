/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- F:paired-lsc for the fixed source family and its given subsequence. -/
module
public import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Regularity.Continuity.Argument.PairedApproximationHelpers
public import PParabolic.Perron.Resolutivity.Argument.PairedApproximationGradientBound
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Regularity.Continuity.Argument.CompactExhaustion
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section


namespace Wiener.Resolutivity.Argument
open MeasureTheory Filter
open Wiener.Resolutivity.Obstacle
open scoped ENNReal Topology

local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.pairedNodeLscQFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (volume.restrict d.Q) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.pairedNodeLscSpatialFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.pairedNodeLscTimeFinite (T : ℝ) : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

private theorem regSol_gradient_zero_outside_of_value_zero
    {n : ℕ} {p : PParabolic.Exponent} {d : PParabolic.ShiftedObstacleData n p}
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (u : d.X)
    (hs : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hzero : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ → maps.P u z = 0) :
    ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → maps.G u z = 0 := by
  let μx : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure d.D
  let μt : Measure ℝ := PParabolic.FunctionSpaces.timeMeasure d.T
  have hPset : MeasurableSet {z : PParabolic.Space n × ℝ | z ∉ Θ → maps.P u z = 0} := by
    have hΘ' : MeasurableSet {z : PParabolic.Space n × ℝ | z ∉ Θ} :=
      hΘ.measurableSet.compl
    have hP : MeasurableSet {z : PParabolic.Space n × ℝ | maps.P u z = 0} :=
      measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const
    have he : {z : PParabolic.Space n × ℝ | z ∉ Θ → maps.P u z = 0} =
        {z | z ∉ Θ}ᶜ ∪ {z | maps.P u z = 0} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
    rw [he]
    exact hΘ'.compl.union hP
  have hzeroSection : ∀ᵐ t ∂μt, ∀ᵐ x ∂μx,
      (x, t) ∉ Θ → maps.P u (x, t) = 0 := by
    have h : ∀ᵐ z ∂(μx.prod μt), z ∉ Θ → maps.P u z = 0 := by
      simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, μx, μt] using hzero
    have h := (Measure.ae_prod_iff_ae_ae hPset).mp h
    exact (Measure.ae_ae_comm hPset).mp h
  have hsections : ∀ᵐ t ∂μt,
      ∀ᵐ x ∂μx, (x, t) ∉ Θ → maps.G u (x, t) = 0 := by
    rcases hs with ⟨hvs, hgs⟩
    filter_upwards [hzeroSection, hvs.holds u, hgs.holds u] with t hzt hP hG
    let v := u.1 t
    have hlevel := PParabolic.Obstacle.Internal.sourceMixedGraph_gradient_zero_on_level p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v 0
    filter_upwards [hzt, hP, hG, v.property, hlevel] with x hx hPx hGx hgraph hzeroGrad
    intro hxΘ
    have hpv : PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x = 0 := by
      exact hPx.symm.trans (hx hxΘ)
    have hfirst : v.val.fst.val.fst x = 0 := by
      have heq :
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v :
            PParabolic.Space n → ℝ) x = (v.val.fst.val.fst : PParabolic.Space n → ℝ) x := by
        exact congrArg (fun f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue_apply p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v)
      rw [heq] at hpv
      exact hpv
    have hsecond : v.val.snd x = 0 := hgraph.symm.trans hfirst
    have hg : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x = 0 := hzeroGrad hsecond
    exact hGx.trans hg
  have hGset : MeasurableSet {z : PParabolic.Space n × ℝ | z ∉ Θ → maps.G u z = 0} := by
    have hΘ' : MeasurableSet {z : PParabolic.Space n × ℝ | z ∉ Θ} :=
      hΘ.measurableSet.compl
    have hG : MeasurableSet {z : PParabolic.Space n × ℝ | maps.G u z = 0} :=
      measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const
    have he : {z : PParabolic.Space n × ℝ | z ∉ Θ → maps.G u z = 0} =
        {z | z ∉ Θ}ᶜ ∪ {z | maps.G u z = 0} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
    rw [he]
    exact hΘ'.compl.union hG
  have hprod := (Measure.ae_prod_iff_ae_ae hGset).mpr
    ((Measure.ae_ae_comm hGset).mpr hsections)
  simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, μx, μt] using hprod


private theorem exists_subseq_ae_of_local_eLpNorm_tendsto_restrict
    {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n)
    (μ : Measure (PParabolic.Space n × ℝ)) [IsFiniteMeasure μ]
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (_hΘb : Bornology.IsBounded Θ)
    (f : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hg : AEStronglyMeasurable g μ)
    (hlocal : ∀ K, IsCompact K → K ⊆ Θ →
      Tendsto (fun j => eLpNorm (fun z => f j z - g z) p.q (μ.restrict K))
        atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ z ∂(μ.restrict Θ), Tendsto (fun j => f (ns j) z) atTop (𝓝 (g z)) := by
  let KData := PParabolic.Regularity.Internal.Resolutivity.exists_compact_exhaustion Θ hΘ
  obtain ⟨K, hKcompact, hKsub, hKmono, hKexhaust⟩ := KData
  have hcover : ∀ z ∈ Θ, ∃ j, z ∈ K j := by
    intro z hz
    have hsingleSub : ({z} : Set (PParabolic.Space n × ℝ)) ⊆ Θ := by
      intro y hy
      simpa only [Set.mem_singleton_iff.mp hy] using hz
    obtain ⟨j, hj⟩ := hKexhaust {z} isCompact_singleton hsingleSub
    have hzint : z ∈ interior (K j) := hj (by simp)
    exact ⟨j, interior_subset hzint⟩
  have hunion : (⋃ j, K j) = Θ := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset hKsub
    · intro z hz
      obtain ⟨j, hj⟩ := hcover z hz
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have hΘμ : μ Θ ≠ ⊤ := ne_of_lt (measure_lt_top μ Θ)
  have hμK : Tendsto (fun j => μ (K j)) atTop (𝓝 (μ Θ)) := by
    have hh := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hKmono
    rw [hunion] at hh
    exact hh
  have hdiff (j : ℕ) : μ (Θ \ K j) = μ Θ - μ (K j) :=
    measure_sdiff (hKsub j) (hKcompact j).nullMeasurableSet
      (hKcompact j).measure_ne_top
  have htail : Tendsto (fun j => μ (Θ \ K j)) atTop (𝓝 0) := by
    have hsub := ENNReal.Tendsto.sub tendsto_const_nhds hμK (Or.inl hΘμ)
    have hzero : μ Θ - μ Θ = 0 := tsub_self (μ Θ)
    rw [← hzero]
    exact hsub.congr' (Filter.Eventually.of_forall (fun j => (hdiff j).symm))
  have hpqzero : p.q ≠ 0 := by
    have hpos : 0 < ENNReal.ofReal p.val := ENNReal.ofReal_pos.mpr p.pos
    simpa [PParabolic.Exponent.q] using (ne_of_gt hpos)
  have hlocalMeasure (j : ℕ) :
      TendstoInMeasure (μ.restrict (K j)) f atTop g :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm hpqzero
      (hlocal (K j) (hKcompact j) (hKsub j))
  have hglobal : TendstoInMeasure (μ.restrict Θ) f atTop g := by
    intro ρ hρ
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    by_cases htop : ε = ⊤
    · exact Filter.Eventually.of_forall fun _ => by simp [htop]
    · have hεr : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
      let δ : ℝ≥0∞ := ENNReal.ofReal (ε.toReal / 3)
      have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
      have hsum : δ + δ < ε := by
        have hreal : ε.toReal / 3 + ε.toReal / 3 < ε.toReal := by linarith
        calc
          δ + δ = ENNReal.ofReal (ε.toReal / 3 + ε.toReal / 3) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          _ < ENNReal.ofReal ε.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hreal
          _ = ε := ENNReal.ofReal_toReal htop
      obtain ⟨J, hJ⟩ := (ENNReal.tendsto_atTop_zero.mp htail) δ hδ
      have hlocalBad := hlocalMeasure J ρ hρ
      obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hlocalBad) δ hδ
      have hbound (j : ℕ) :
          (μ.restrict Θ) {z | ρ ≤ edist (f j z) (g z)} ≤
            (μ.restrict (K J)) {z | ρ ≤ edist (f j z) (g z)} + μ (Θ \ K J) := by
        let B : Set (PParabolic.Space n × ℝ) := {z | ρ ≤ edist (f j z) (g z)}
        have hsub : B ∩ Θ ⊆ (B ∩ K J) ∪ (Θ \ K J) := by
          intro z hz
          rcases hz with ⟨hzB, hzΘ⟩
          by_cases hzK : z ∈ K J
          · exact Or.inl ⟨hzB, hzK⟩
          · exact Or.inr ⟨hzΘ, hzK⟩
        calc
          (μ.restrict Θ) B = μ (B ∩ Θ) :=
            Measure.restrict_apply' hΘ.measurableSet
          _ ≤ μ ((B ∩ K J) ∪ (Θ \ K J)) := measure_mono hsub
          _ ≤ μ (B ∩ K J) + μ (Θ \ K J) := measure_union_le _ _
          _ = (μ.restrict (K J)) B + μ (Θ \ K J) := by
            rw [Measure.restrict_apply' (hKcompact J).measurableSet]
      refine Filter.eventually_atTop.2 ⟨N, ?_⟩
      intro j hj
      have hLocalLe :
          (μ.restrict (K J)) {z | ρ ≤ edist (f j z) (g z)} ≤ δ := hN j hj
      have hTailLe : μ (Θ \ K J) ≤ δ := hJ J le_rfl
      exact (hbound j).trans ((add_le_add hLocalLe hTailLe).trans hsum.le)
  obtain ⟨ns, hns, hAE⟩ := hglobal.exists_seq_tendsto_ae
  exact ⟨ns, hns, hAE⟩


local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfc2ProductFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hEq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d = volume.restrict d.Q :=
    (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).symm
  rw [hEq]
  exact isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_bounded d).measure_lt_top.ne

private theorem eLpNorm_eq_ofReal_lp_norm
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure α} (f : Lp E p μ) :
    eLpNorm (fun z => f z) p μ = ENNReal.ofReal ‖f‖ := by
  have hfinite : eLpNorm (fun z => f z) p μ < ⊤ := (Lp.memLp f).eLpNorm_lt_top
  have hnorm : ‖f‖ = (eLpNorm (fun z => f z) p μ).toReal := by
    exact Lp.norm_def f
  calc
    eLpNorm (fun z => f z) p μ =
        ENNReal.ofReal (eLpNorm (fun z => f z) p μ).toReal :=
          (ENNReal.ofReal_toReal (ne_of_lt hfinite)).symm
    _ = ENNReal.ofReal ‖f‖ := congrArg ENNReal.ofReal hnorm.symm

private theorem eLpNorm_sub_eq_ofReal_norm
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure α}
    (f g : Lp E p μ) :
    eLpNorm (fun z => f z - g z) p μ = ENNReal.ofReal ‖f - g‖ := by
  calc
    eLpNorm (fun z => f z - g z) p μ = eLpNorm (fun z => (f - g) z) p μ :=
      eLpNorm_congr_ae (Lp.coeFn_sub f g).symm
    _ = ENNReal.ofReal ‖f - g‖ := eLpNorm_eq_ofReal_lp_norm _

private theorem paired_lsc_gradient
    (p : PParabolic.Exponent) (n : ℕ) (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Perron.Internal.Resolutivity.Argument.C30ApplicationInput p n Cen Cst F R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hBound : ∃ Bseq : ℝ, 0 ≤ Bseq ∧ ∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j‖ ≤ Bseq)
    (hF7a : PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitBody d W c.q (fun m => c.ψ (ns m))
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) wt w)
    (_hF7b : ∃ B : ℝ, 0 ≤ B ∧ (∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)‖ ≤ B) ∧
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤ B)
    (hF7c : (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z = 0) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = 0))
    (hWLocal :
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
        Tendsto (fun m => eLpNorm
          (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z -
            PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z) p.q (volume.restrict K)) atTop (𝓝 0) ∧
        ∀ j, Tendsto (fun m => eLpNorm
          (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
            PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z) p.q (volume.restrict K)) atTop (𝓝 0)))
    (hF8c : (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
      Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z -
          PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z) p.q (volume.restrict K)) atTop (𝓝 0)) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms m)).2 z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z))))
    (hDiagonal : StrictMono ms ∧ (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms m)).2 z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z))) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ m,
        ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2‖ ≤ B)
    (_hWeak : ∀ j, ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun m => L (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1))
        atTop (𝓝 (L (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j))))) :
    ∀ j, ENNReal.ofReal ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤
      Filter.liminf (fun m => ENNReal.ofReal
        ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 -
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2‖) atTop := by
  have hwtSections := hF7a.1
  have hms : StrictMono ms := hDiagonal.1
  have hlocalGradient := hWLocal
  have hpointwiseSecond := hF8c.2
  have hwtOutsideValue := hF7c.1
  have hwOutside : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = 0 ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z = 0 := by
    obtain ⟨hs⟩ := hF7a.2.1
    have hg := regSol_gradient_zero_outside_of_value_zero w.maps w.value hs Θ hΘ hF7c.2
    filter_upwards [hF7c.2, hg] with z hz hgz
    intro hzo
    exact ⟨hz hzo, hgz hzo⟩
  have hfiniteSections (j m : ℕ) : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 := by
    subst W
    exact (PParabolic.Perron.Internal.Resolutivity.Argument.paired_source_sections d Cen Cst F h30.1 c.q (c.ψ (ns m))
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) ns j)).1
  have hfiniteValueBounds (j m : ℕ) : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -c.M * c.ρ (ns m) z ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z ∧
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z ≤ 0 := by
    subst W
    let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q (c.ψ (ns m))
    let aj : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) ns j
    have hs := h30.1.1 (PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d') (PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d') aj
    have hb := hs.2.2.2.2.1
    filter_upwards [hb] with z hz
    have hlower : (c.ψ (ns m)).val z ≤
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F) H ns j m).1 z := hz.1
    rw [hc.2.2.2.2.2 (ns m) z] at hlower
    exact ⟨hlower, hz.2.1⟩
  obtain ⟨B, hB0, hBfinite⟩ := PParabolic.Perron.Internal.Resolutivity.Argument.paired_finite_gradient_bound d Cen Cst F h30.1
    D c W hW H ns hBound
  have hμQ : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d = volume.restrict d.Q :=
    (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).symm
  have hKmeasure (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKΘ : K ⊆ Θ) :
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict K = volume.restrict K := by
    have hKQ : K ⊆ d.Q := hKΘ.trans (subset_closure.trans hΘQ)
    calc
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict K = (volume.restrict d.Q).restrict K := by rw [hμQ]
      _ = volume.restrict (K ∩ d.Q) := Measure.restrict_restrict hK.measurableSet
      _ = volume.restrict K := by rw [Set.inter_eq_left.mpr hKQ]
  have hcut := hc.2.2.2.2.1
  have hρsupport (k : ℕ) : tsupport (c.ρ k) ⊆ Θ :=
    (hcut.2.2.2.2.1 k).2.2.2.1
  intro j
  let normSeq (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal ‖
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 -
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2‖
  have hnormBound (m : ℕ) : ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
      (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 -
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2‖ ≤ 2 * B := by
    calc
      _ ≤ ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1‖ +
          ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hBfinite j (ms m)).1 (hBfinite j (ms m)).2
      _ = 2 * B := by ring
  have hupper : IsBoundedUnder (· ≤ ·) atTop normSeq := by
    refine ⟨ENNReal.ofReal (2 * B), ?_⟩
    simpa only [Filter.eventually_map] using Eventually.of_forall (fun m =>
      ENNReal.ofReal_le_ofReal (hnormBound m))
  have hlower : IsBoundedUnder (· ≥ ·) atTop normSeq := by
    refine ⟨0, ?_⟩
    simpa only [Filter.eventually_map] using Eventually.of_forall (fun m =>
      by positivity)
  obtain ⟨κ, hκnorm, hκtop⟩ :=
    exists_seq_tendsto_liminf hupper.isCoboundedUnder_ge hlower
  let f (k : ℕ) (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ k))).1 z
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)
  have hf : ∀ k, AEStronglyMeasurable (f k) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    intro k
    exact (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
      (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ k))).1)).aestronglyMeasurable
  have hg : AEStronglyMeasurable g (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (Lp.memLp (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j))).aestronglyMeasurable
  have hlocal (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKΘ : K ⊆ Θ) :
      Tendsto (fun k => eLpNorm (fun z => f k z - g z) p.q
        ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict K)) atTop (𝓝 0) := by
    rw [hKmeasure K hK hKΘ]
    exact ((hlocalGradient K hK hKΘ).2 j).comp
      (hms.tendsto_atTop.comp hκtop)
  obtain ⟨σ, hσ, hfirstAE⟩ :=
    exists_subseq_ae_of_local_eLpNorm_tendsto_restrict p hn
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) Θ hΘ hΘb f g hf hg hlocal
  have hfiniteFirstOutside (k : ℕ) :
      ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
          (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).1 z = 0 := by
    let m := ms (κ (σ k))
    let u := (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1
    have hvalue : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z = 0 := by
      filter_upwards [hfiniteValueBounds j m] with z hz
      intro hzΘ
      have hρ : c.ρ (ns m) z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hzρ => hzΘ (hρsupport (ns m) hzρ))
      have hnonneg : 0 ≤ PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z := by
        simpa only [hρ, mul_zero, neg_zero] using hz.1
      exact le_antisymm hz.2 hnonneg
    obtain ⟨hs⟩ := hfiniteSections j m
    exact regSol_gradient_zero_outside_of_value_zero u.maps u.value hs
      Θ hΘ hvalue
  have hfiniteFirstOutsideAll : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, ∀ k,
      z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
        (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).1 z = 0 :=
    ae_all_iff.mpr hfiniteFirstOutside
  have hwtOutsideGradient (j : ℕ) :
      ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z = 0 := by
    rcases hwtSections j with ⟨hs⟩
    exact regSol_gradient_zero_outside_of_value_zero (wt j).maps (wt j).value hs
      Θ hΘ (hwtOutsideValue j)
  have hsecondAE : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Tendsto (fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
        (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).2 z) atTop
          (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z)) := by
    filter_upwards [hpointwiseSecond] with z hz
    have hcomp := hz.comp (hκtop.comp hσ.tendsto_atTop)
    change Tendsto (fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
      (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).2 z) atTop
        (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z))
    exact hcomp
  have hfirstOn : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∈ Θ →
      Tendsto (fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
        (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).1 z) atTop
          (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z)) :=
    (ae_restrict_iff' hΘ.measurableSet).mp hfirstAE
  have hpairAE : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Tendsto (fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
        (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).2 z)
        atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z)) := by
    filter_upwards [hfirstOn, hsecondAE, hfiniteFirstOutsideAll,
      hwtOutsideGradient j, hwOutside] with z hfirstIn hsecond hfirstOut hwtOut hwOut
    by_cases hz : z ∈ Θ
    · exact (hfirstIn hz).sub hsecond
    · have hconst : Tendsto (fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
          (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).1 z) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (Eventually.of_forall (fun k => (hfirstOut k hz).symm))
      simpa [hwtOut hz] using hconst.sub hsecond
  have hpairMem (k : ℕ) : MemLp
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
        (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).2 z)
      p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (Lp.memLp _).sub (Lp.memLp _)
  have htargetMem : MemLp
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z)
      p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := (Lp.memLp _).sub (Lp.memLp _)
  have hfatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
    (p := p.q) (fun k => (hpairMem k).aestronglyMeasurable)
    (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z) htargetMem.aestronglyMeasurable hpairAE
  have hpairNorm (k : ℕ) :
      eLpNorm (fun z =>
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).1 z -
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).2 z)
        p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) = normSeq (κ (σ k)) := by
    exact eLpNorm_sub_eq_ofReal_norm
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
        (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).1)
      (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
        (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).2)
  have hfatou' : eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z)
      p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤
      Filter.liminf (fun k => normSeq (κ (σ k))) atTop := by
    calc
      _ ≤ Filter.liminf (fun k => eLpNorm
          (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient
            (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).1 z -
            PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms (κ (σ k)))).2 z)
          p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop := hfatou
      _ = Filter.liminf (fun k => normSeq (κ (σ k))) atTop :=
        Filter.liminf_congr (Eventually.of_forall hpairNorm)
  have hlimSelected : Tendsto (fun k => normSeq (κ (σ k))) atTop
      (𝓝 (Filter.liminf normSeq atTop)) := hκnorm.comp hσ.tendsto_atTop
  have hliminfSelected :
      Filter.liminf (fun k => normSeq (κ (σ k))) atTop =
        Filter.liminf normSeq atTop := hlimSelected.liminf_eq
  have htargetNorm :
      eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z)
        p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ENNReal.ofReal ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ := by
    exact eLpNorm_sub_eq_ofReal_norm (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)) (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w)
  rw [htargetNorm, hliminfSelected] at hfatou'
  exact hfatou'


theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.paired_lsc_at_background
    (p : PParabolic.Exponent) (n : ℕ) (hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘb : Bornology.IsBounded Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Perron.Internal.Resolutivity.Argument.C30ApplicationInput p n Cen Cst F R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ms : ℕ → ℕ)
    (hBound : ∃ Bseq : ℝ, 0 ≤ Bseq ∧ ∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j‖ ≤ Bseq)
    (hF7a : PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitBody d W c.q (fun m => c.ψ (ns m))
      (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) wt w)
    (hF7b : ∃ B : ℝ, 0 ≤ B ∧ (∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)‖ ≤ B) ∧
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤ B)
    (hF7c : (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z = 0) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = 0))
    (hWLocal :
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
        Tendsto (fun m => eLpNorm
          (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z -
            PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z) p.q (volume.restrict K)) atTop (𝓝 0) ∧
        ∀ j, Tendsto (fun m => eLpNorm
          (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
            PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z) p.q (volume.restrict K)) atTop (𝓝 0)))
    (hF8c : (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
      Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z -
          PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z) p.q (volume.restrict K)) atTop (𝓝 0)) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms m)).2 z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z))))
    (hDiagonal : StrictMono ms ∧ (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms m)).2 z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z))) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ m,
        ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2‖ ≤ B)
    (_hWeak : ∀ j, ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun m => L (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1))
        atTop (𝓝 (L (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j))))) :
    (∀ j, ENNReal.ofReal ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤
      Filter.liminf (fun m => ENNReal.ofReal
        ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 -
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2‖) atTop) ∧
    (∀ j, Tendsto (fun m => eLpNorm
      (fun z => (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z) -
        (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z))
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) := by
  have hlsc := Wiener.Resolutivity.Argument.paired_lsc_gradient p n hn d Θ hΘ hΘb hΘQ D c hc Cen Cst F R h30
    W hW H ns wt w ms hBound hF7a hF7b hF7c hWLocal hF8c hDiagonal _hWeak
  have hms := hDiagonal.1
  have hLpAll := hF7a.2.2.1
  have hvalueConvergence := hF7a.2.2.2.2
  have hLp2 := hLpAll 2 (by norm_num) (by norm_num)
  have hvalueConvergencePair (j : ℕ) : Tendsto
      (fun m => eLpNorm
        (fun z => (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W
          H ns j (ms m)).1 z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c
          W H ns j (ms m)).2 z) -
          (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z))
        2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) := by
    have hvalSeq := hLp2.1
    have hvalLimit := hLp2.2.2.1
    have hvalWLimit := hLp2.2.2.2
    have hU (m : ℕ) : MemLp
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W
          H ns j (ms m)).1) 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt] using hvalSeq j (ms m)
    have hV (m : ℕ) : MemLp
        (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W
          H ns j (ms m)).2) 2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      simpa only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt] using hLp2.2.1 (ms m)
    have hUlim : Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W
          H ns j (ms m)).1 z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z)
        2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) := by
      convert ((hvalueConvergence 2 (by norm_num) (by norm_num)).1 j).comp
        hms.tendsto_atTop using 1
      rfl
    have hVlim : Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W
          H ns j (ms m)).2 z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z)
        2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0) := by
      convert ((hvalueConvergence 2 (by norm_num) (by norm_num)).2).comp
        hms.tendsto_atTop using 1
      rfl
    exact PParabolic.Perron.Internal.Resolutivity.Argument.eLpNorm_pair_difference_tendsto (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W
        H ns j (ms m)).1 z)
      (fun m z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W
        H ns j (ms m)).2 z)
      (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j)) (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w)
      hU hV (hvalLimit j) hvalWLimit hUlim hVlim
  exact ⟨hlsc, hvalueConvergencePair⟩


/-- Lower semicontinuity for the positive construction output. -/
private theorem paired_lsc (p : PParabolic.Exponent) (n : ℕ) (Cst T : ℝ) :
    ∀ (_hn : 1 ≤ n) (d : PParabolic.ShiftedObstacleData n p) (_hTeq : d.T = T)
      (Θ : Set (PParabolic.Space n × ℝ)) (_hΘ : IsOpen Θ) (_hΘb : Bornology.IsBounded Θ)
      (_hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
      (_hD : PParabolic.Perron.Internal.Resolutivity.Argument.boundarySourceAdmissible d D) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
      (_hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) (Cen : ℝ)
      (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
      (_h30 : PParabolic.Perron.Internal.Resolutivity.Argument.C30ApplicationInput p n Cen Cst F R)
      (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (_hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F),
      let hA := PParabolic.Perron.Internal.Resolutivity.Argument.positive_source_construction _hn p d Θ _hΘ _hΘb _hΘQ
        D _hD c _hc Cen Cst F R _h30 W _hW
      let H := Classical.choose hA
      let hAns := Classical.choose_spec hA
      let ns := Classical.choose hAns
      let hAnu := Classical.choose_spec hAns
      let ν := Classical.choose hAnu
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν ∧
      ∀ (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
        (_hF7a : PParabolic.Perron.Internal.Resolutivity.Argument.negativeLimitBody d W c.q (fun m => c.ψ (ns m))
          (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) wt w),
      ∀ (ms : ℕ → ℕ)
      (_hF7b : ∃ B : ℝ, 0 ≤ B ∧ (∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)‖ ≤ B) ∧
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤ B)
      (_hF7c : (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z = 0) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = 0))
      (_hWLocal :
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
        Tendsto (fun m => eLpNorm
          (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z -
            PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z) p.q (volume.restrict K)) atTop (𝓝 0) ∧
        ∀ j, Tendsto (fun m => eLpNorm
          (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
            PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) z) p.q (volume.restrict K)) atTop (𝓝 0)))
      (_hF8c : (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Θ →
      Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z -
          PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z) p.q (volume.restrict K)) atTop (𝓝 0)) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms m)).2 z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z))))
      (_hDiagonal : StrictMono ms ∧ (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 (ms m)).2 z)
          atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z))) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ m,
        ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2‖ ≤ B)
      (_hWeak : ∀ j, ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun m => L (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1))
        atTop (𝓝 (L (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j))))),
    (∀ j, ENNReal.ofReal ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j) - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤
      Filter.liminf (fun m => ENNReal.ofReal
        ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 -
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2‖) atTop) ∧
    (∀ j, Tendsto (fun m => eLpNorm
      (fun z => (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).1 z -
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j (ms m)).2 z) -
        (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z))
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) := by
  intro hn d hTeq Θ hΘ hΘb hΘQ D hD c hc Cen F R h30 W hW
  let hA := PParabolic.Perron.Internal.Resolutivity.Argument.positive_source_construction hn p d Θ hΘ hΘb hΘQ D hD c hc
    Cen Cst F R h30 W hW
  let H := Classical.choose hA
  let hAns := Classical.choose_spec hA
  let ns := Classical.choose hAns
  let hAnu := Classical.choose_spec hAns
  let ν := Classical.choose hAnu
  have hpositive : PParabolic.Perron.Internal.Resolutivity.Argument.positiveSourceBody d Θ D c W H ns ν := Classical.choose_spec hAnu
  refine ⟨hpositive, ?_⟩
  intro wt w hF7a
  have hbg : PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun i => c.ψ (ns i)) D.gradient H := by
    rcases hpositive with ⟨_, _, _, _, _, _, _, _, _, _, hbackground, _, _⟩
    exact hbackground
  have hBound : ∃ Bseq : ℝ, 0 ≤ Bseq ∧ ∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j‖ ≤ Bseq :=
    hbg.2
  intro ms hF7b hF7c hWLocal hF8c hDiagonal hWeak
  exact PParabolic.Perron.Internal.Resolutivity.Argument.paired_lsc_at_background p n hn d Θ hΘ hΘb hΘQ D c hc Cen Cst F R h30
    W hW H ns wt w ms hBound hF7a hF7b hF7c hWLocal hF8c hDiagonal hWeak

end Wiener.Resolutivity.Argument
end
