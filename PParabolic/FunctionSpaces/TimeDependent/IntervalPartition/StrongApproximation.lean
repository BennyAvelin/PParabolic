/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.Analysis.EuclideanMidpointCauchy
public import PParabolic.Analysis.MinimizingSequence
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Analysis.NormalizedMidpoint
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Data.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PParabolic.Analysis.QuadraticMidpointCauchy
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletL1
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceOperations
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation

/-! Contraction and strong convergence of finite-cell time averages on real intervals and open time subtypes. -/

namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped Topology ENNReal NNReal
namespace Wiener.Evolution


@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (N : ℕ) (c : Fin (N+1) → ℝ)
    (g : ℝ → X) (t : ℝ) : X :=
  ∑ k : Fin N, if t ∈ Ioc (c k.castSucc) (c k.succ) then
    (c k.succ - c k.castSucc)⁻¹ • ∫ s in Ioc (c k.castSucc) (c k.succ), g s else 0

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile_contraction_and_tendsto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {J : Type*} (l : Filter J) (b T : ℝ) (hbt : b < T) (q : ℝ≥0∞) (hq : 1 ≤ q) (hqfin : q ≠ ∞)
    (g : ℝ → X) (hg : MemLp g q (volume.restrict (Ioc b T)))
    (N : J → ℕ) (hN : ∀ j, 0 < N j)
    (c : (j : J) → Fin (N j+1) → ℝ)
    (hc : ∀ j, StrictMono (c j))
    (hfirst : ∀ j, c j 0 = b) (hlast : ∀ j, c j (Fin.last (N j)) = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l,
      ∀ k : Fin (N j), c j k.succ - c j k.castSucc < ε) :
    (∀ j, MemLp (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (N j) (c j) g) q (volume.restrict (Ioc b T)) ∧
      eLpNorm (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (N j) (c j) g) q (volume.restrict (Ioc b T)) ≤
        eLpNorm g q (volume.restrict (Ioc b T))) ∧
    Tendsto (fun j => eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (N j) (c j) g t - g t)
      q (volume.restrict (Ioc b T))) l (𝓝 0) := by
  classical
  let : Fact (1 ≤ q) := ⟨hq⟩
  let endpoint (j : J) (k : Fin (N j+1)) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T :=
    ⟨c j k, ⟨by simpa only [hfirst j] using (hc j).monotone (Fin.zero_le k),
      by simpa only [hlast j] using (hc j).monotone (Fin.le_last k)⟩⟩
  have hdis (j : J) : Pairwise fun i k : Fin (N j) => Disjoint
      {t : PParabolic.FunctionSpaces.Evolution.Time b T | c j i.castSucc < t.val ∧ t.val ≤ c j i.succ}
      {t : PParabolic.FunctionSpaces.Evolution.Time b T | c j k.castSucc < t.val ∧ t.val ≤ c j k.succ} := by
    intro i k hik
    apply Set.disjoint_left.mpr
    intro t hi hk
    rcases lt_or_gt_of_ne hik with h | h
    · exact (not_lt_of_ge (hi.2.trans ((hc j).monotone h))) hk.1
    · exact (not_lt_of_ge (hk.2.trans ((hc j).monotone h))) hi.1
  have hcover (j : J) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ∃ k : Fin (N j),
      c j k.castSucc < t.val ∧ t.val ≤ c j k.succ := by
    have hex : ∃ k : Fin (N j+1), t.val ≤ c j k :=
      ⟨Fin.last (N j), by rw [hlast j]; exact t.property.2.le⟩
    let k := Fin.find (fun k => t.val ≤ c j k) hex
    have hk0 : k ≠ 0 := by
      intro he
      have hh := Fin.find_spec hex
      change t.val ≤ c j k at hh
      rw [he,hfirst j] at hh
      exact (not_le_of_gt t.property.1) hh
    obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero hk0
    refine ⟨i, lt_of_not_ge (Fin.find_min hex ?_), ?_⟩
    · change i.castSucc < k
      rw [← hi]
      exact Fin.castSucc_lt_succ
    · rw [hi]
      exact Fin.find_spec hex
  let P (j : J) : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.Partition b T hbt := {
    Cell := Fin (N j)
    left := fun k => endpoint j k.castSucc
    right := fun k => endpoint j k.succ
    positive := fun k => hc j Fin.castSucc_lt_succ
    disjoint := hdis j
    cover := Eventually.of_forall (hcover j) }
  have hmP : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hmesh (ε/2) (half_pos hε)] with j hj
    have hn : 0 ≤ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j) := (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.partition_geometry (P j)).2.1.le
    have hb : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j) ≤ ε/2 := by
      apply csSup_le
      · exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length (P j) ⟨0,hN j⟩, ⟨⟨0,hN j⟩,rfl⟩⟩
      · rintro a ⟨k,rfl⟩
        exact (hj k).le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
    exact hb.trans_lt (half_lt_self hε)
  let emb := MeasurableEmbedding.subtype_coe (s := Ioo b T) measurableSet_Ioo
  have hmap : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) = volume.restrict (Ioc b T) := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure,map_comap_subtype_coe measurableSet_Ioo,restrict_Ioo_eq_restrict_Ioc]
  have hnorm (f : ℝ → X) : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      eLpNorm f q (volume.restrict (Ioc b T)) := by
    rw [← hmap,emb.eLpNorm_map_measure]
    rfl
  have hmem (f : ℝ → X) : MemLp f q (volume.restrict (Ioc b T)) ↔
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    rw [← hmap,emb.memLp_map_measure_iff]
    rfl
  have hgI := (hmem g).mp hg
  let f := hgI.toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => g t.val)
  obtain ⟨E,⟨hE,hcell,_,_,hconv⟩,_⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.existsUnique_interval_average_family (X := X) hbt q hqfin
  have hraw (j : J) : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (N j) (c j) g t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (E (P j) f : PParabolic.FunctionSpaces.Evolution.Time b T → X) := by
    have hall : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ k : Fin (N j), t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell (P j) k →
        E (P j) f t = (c j k.succ-c j k.castSucc)⁻¹ • ∫ s in Ioc (c j k.castSucc) (c j k.succ), g s := by
      apply ae_all_iff.mpr
      intro k
      have hsub : Ioc (c j k.castSucc) (c j k.succ) ⊆ Ioc b T := by
        intro t ht
        exact ⟨lt_of_le_of_lt (endpoint j k.castSucc).property.1 ht.1,
          ht.2.trans (endpoint j k.succ).property.2⟩
      have hi : (∫ t in PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell (P j) k, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          ∫ s in Ioc (c j k.castSucc) (c j k.succ), g s := by
        have he := emb.setIntegral_map (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) g (Ioc (c j k.castSucc) (c j k.succ))
        rw [hmap,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hsub] at he
        rw [he]
        apply integral_congr_ae
        exact ae_restrict_of_ae hgI.coeFn_toLp
      filter_upwards [(hcell (P j) f k).2.1] with t ht
      intro hk
      simpa only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.length,P,endpoint,hi] using ht hk
    filter_upwards [hall] with t ht
    obtain ⟨k,hk⟩ := hcover j t
    have hk' : t ∈ PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.cell (P j) k := hk
    dsimp only [PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile]
    rw [Finset.sum_eq_single k]
    · rw [if_pos (show t.val ∈ Ioc (c j k.castSucc) (c j k.succ) from hk)]
      exact (ht k hk').symm
    · intro i _ hik
      have hn : t.val ∉ Ioc (c j i.castSucc) (c j i.succ) := by
        intro hi
        exact Set.disjoint_left.mp (hdis j hik) hi hk
      exact if_neg hn
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hrawMem (j : J) : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (N j) (c j) g) q (volume.restrict (Ioc b T)) :=
    (hmem _).mpr ((Lp.memLp (E (P j) f)).ae_eq (hraw j).symm)
  constructor
  · intro j
    refine ⟨hrawMem j, ?_⟩
    rw [← hnorm, eLpNorm_congr_ae (hraw j), ← Lp.enorm_def, ← hnorm g,
      ← eLpNorm_congr_ae hgI.coeFn_toLp, ← Lp.enorm_def]
    have he := ((E (P j)).le_opNorm f).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hE (P j)) (norm_nonneg f))
    simpa only [enorm_eq_nnnorm] using (ENNReal.coe_le_coe.mpr (show ‖E (P j) f‖₊ ≤ ‖f‖₊ from he))
  · have hconv' : Tendsto (fun j => E (P j) f) l (𝓝 f) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      by_contra hbad
      have hfreq : ∃ᶠ j in l, ε ≤ dist (E (P j) f) f := by
        simpa only [not_lt] using Filter.not_eventually.mp hbad
      have hex (m : ℕ) : ∃ j, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P j) < 1/(m+1:ℝ) ∧
          ε ≤ dist (E (P j) f) f := by
        have hr : (0:ℝ) < 1/(m+1:ℝ) := by positivity
        have hs := (tendsto_order.mp hmP).2 _ hr
        obtain ⟨j,hj,hsmall⟩ := (hfreq.and_eventually hs).exists
        exact ⟨j,hsmall,hj⟩
      choose a ha using hex
      have hseq : Tendsto (fun m => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.mesh (P (a m))) atTop (𝓝 0) := by
        apply squeeze_zero (fun m => (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.partition_geometry (P (a m))).2.1.le)
          (fun m => (ha m).1.le)
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      have hh := hconv ℕ atTop (fun m => P (a m)) hseq f
      obtain ⟨m,hm⟩ := (Metric.tendsto_nhds.mp hh ε hε).exists
      exact (not_lt_of_ge (ha m).2) hm
    have ht := hconv'.sub_const f
    have ht' := (continuous_enorm.tendsto (0 : Lp X q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))).comp
      (by simpa only [sub_self] using ht)
    have he (j : J) : eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile (N j) (c j) g t-g t)
        q (volume.restrict (Ioc b T)) = ‖E (P j) f-f‖ₑ := by
      rw [← hnorm, Lp.enorm_def]
      apply eLpNorm_congr_ae
      filter_upwards [hraw j,hgI.coeFn_toLp,Lp.coeFn_sub (E (P j) f) f] with t hh hg hs
      rw [hs,Pi.sub_apply,← hh,hg]
    simpa only [he,enorm_zero,Function.comp_def] using ht'


theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_finite_rank_continuous_compact_approximation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqfin : q ≠ ∞)
    (g : ℝ → X) (hg : MemLp g q volume) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ a : Fin L → C(ℝ, ℝ), ∃ v : Fin L → X,
      (∀ k, HasCompactSupport (a k)) ∧
      MemLp (fun t => ∑ k : Fin L, a k t • v k) q volume ∧
      eLpNorm (fun t => g t - ∑ k : Fin L, a k t • v k) q volume < ε := by
  classical
  have _hq := hq
  let P : (ℝ → X) → Prop := fun h => ∃ L : ℕ, ∃ a : Fin L → C(ℝ, ℝ), ∃ v : Fin L → X,
    (∀ k, HasCompactSupport (a k)) ∧ MemLp h q volume ∧ h = fun t => ∑ k, a k t • v k
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  have hbase (v : X) (E : Set ℝ) (hE : MeasurableSet E) (hEf : volume E < ∞)
      (η : ℝ≥0∞) (hη : η ≠ 0) : ∃ h : ℝ → X,
      eLpNorm (h-E.indicator (fun _ => v)) q volume ≤ η ∧ P h := by
    let C : ℝ≥0 := ‖v‖₊+1
    have hC : (C : ℝ≥0∞) ≠ 0 := by simp [C]
    have hτ : η / (C : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hη, by simp⟩
    have hi := memLp_indicator_const q hE.nullMeasurableSet (1 : ℝ) (Or.inr hEf.ne)
    obtain ⟨a, ha, he, hc, hm⟩ := hi.exists_hasCompactSupport_eLpNorm_sub_le hqfin hτ
    let h : ℝ → X := fun t => a t • v
    refine ⟨h, ?_, 1, (fun _ => ⟨a,hc⟩), (fun _ => v), fun _ => ha,
      ((1 : ℝ →L[ℝ] ℝ).smulRight v).comp_memLp' hm, ?_⟩
    · have hb : eLpNorm (h-E.indicator (fun _ => v)) q volume ≤
          (C : ℝ≥0∞)*eLpNorm ((E.indicator (fun _ => (1:ℝ)))-a) q volume := by
        rw [← ENNReal.ofReal_coe_nnreal]
        apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((hc.aestronglyMeasurable.smul aestronglyMeasurable_const).sub
            (aestronglyMeasurable_const.indicator hE)) _ q
        filter_upwards with t
        change ‖a t • v-E.indicator (fun _ => v) t‖ ≤ (C:ℝ)*‖E.indicator (fun _ => (1:ℝ)) t-a t‖
        have hei : E.indicator (fun _ => v) t = E.indicator (fun _ => (1:ℝ)) t • v := by
          by_cases ht : t ∈ E <;> simp [ht]
        rw [hei, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
        calc
          _ ≤ |E.indicator (fun _ => (1:ℝ)) t-a t| * (C:ℝ) :=
            mul_le_mul_of_nonneg_left (show ‖v‖ ≤ (C:ℝ) by simp [C]) (abs_nonneg _)
          _ = _ := by rw [Real.norm_eq_abs, mul_comm]
      exact hb.trans ((mul_le_mul_of_nonneg_left he (show (0:ℝ≥0∞) ≤ C from bot_le)).trans (by
        rw [ENNReal.mul_div_cancel hC (by simp)]))
    · funext t
      simp only [Fin.sum_univ_one, ContinuousMap.coe_mk, h]
  have hadd (f g : ℝ → X) (hf : P f) (hg : P g) : P (f+g) := by
    obtain ⟨L,a,v,ha,hm,hf⟩ := hf
    obtain ⟨K,c,w,hc,hn,hg⟩ := hg
    refine ⟨L+K, Fin.addCases a c, Fin.addCases v w, ?_, hm.add hn, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using ha j
      · simpa using hc j
    · subst f
      subst g
      funext t
      simp only [Pi.add_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  obtain ⟨h, he, L,a,v,ha,hm,hh⟩ := hg.induction_dense hqfin P
    (fun v E hE hEf η hη => hbase v E hE hEf η hη)
    hadd hδ.ne'
  refine ⟨L,a,v,ha,?_,?_⟩
  · simpa only [hh] using hm
  · have he' : eLpNorm (fun t => g t-∑ k, a k t • v k) q volume ≤ δ := by
      change eLpNorm (g - (fun t => ∑ k, a k t • v k)) q volume ≤ δ
      rw [← hh]
      exact he
    exact he'.trans_lt hδε


private theorem translation_Lq_continuity
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqfin : q ≠ ∞)
    (g : ℝ → X) (hg : MemLp g q volume) :
    (∀ h : ℝ, eLpNorm (fun t => g (t+h)) q volume = eLpNorm g q volume) ∧
    Tendsto (fun h : ℝ => eLpNorm (fun t => g (t+h)-g t) q volume) (𝓝 0) (𝓝 0) := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  let : Fact (q ≠ ∞) := ⟨hqfin⟩
  constructor
  · intro h
    exact eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (measurePreserving_add_right volume h)
  · let f := hg.toLp g
    have hc : Continuous (fun h : ℝ => (DomAddAct.mk h : ℝᵈᵃᵃ) +ᵥ f) := by
      fun_prop
    have hlim : Tendsto (fun h : ℝ => (DomAddAct.mk h : ℝᵈᵃᵃ) +ᵥ f) (𝓝 0) (𝓝 f) := by
      simpa only [DomAddAct.mk_zero, zero_vadd] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto
    have hnorm := hlim.edist (tendsto_const_nhds (x := f))
    simp only [edist_self] at hnorm
    have he (h : ℝ) : edist ((DomAddAct.mk h : ℝᵈᵃᵃ) +ᵥ f) f =
        eLpNorm (fun t => g (t+h)-g t) q volume := by
      rw [Lp.edist_def]
      apply eLpNorm_congr_ae
      filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk h) f,
        hg.coeFn_toLp, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hg.coeFn_toLp] with t ha hb hc
      have ha' : ((DomAddAct.mk h : ℝᵈᵃᵃ) +ᵥ f) t = f (t+h) := by
        simpa only [DomAddAct.mk.symm_apply_apply, vadd_eq_add, add_comm] using ha
      exact congrArg₂ (fun a b : X => a-b) (ha'.trans hc) hb
    simpa only [he] using hnorm

private theorem simple_and_scalar_indicator_density
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqfin : q ≠ ∞) :
    (∀ (g : ℝ → X), MemLp g q volume → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ S : SimpleFunc ℝ X, MemLp S q volume ∧ eLpNorm (fun t => g t - S t) q volume < ε) ∧
    (∀ E : Set ℝ, MeasurableSet E → volume E < ∞ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ a : C(ℝ, ℝ), HasCompactSupport a ∧ (∀ t, 0 ≤ a t ∧ a t ≤ 1) ∧
        eLpNorm (fun t => E.indicator (fun _ => (1 : ℝ)) t - a t) q volume < ε) := by
  have _hq := hq
  constructor
  · intro g hg ε hε
    obtain ⟨S, herr, hm⟩ := hg.exists_simpleFunc_eLpNorm_sub_lt hqfin hε.ne'
    exact ⟨S, hm, herr⟩
  · intro E hE hEfin ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    have hm := memLp_indicator_const q hE.nullMeasurableSet (1 : ℝ) (Or.inr hEfin.ne)
    obtain ⟨v, hv, he, hc, _⟩ := hm.exists_hasCompactSupport_eLpNorm_sub_le hqfin hδ.ne'
    let a : C(ℝ, ℝ) := ⟨fun t => max 0 (min 1 (v t)), continuous_const.max (continuous_const.min hc)⟩
    have ha0 (t : ℝ) : 0 ≤ a t := le_max_left _ _
    have ha1 (t : ℝ) : a t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    refine ⟨a, ?_, fun t => ⟨ha0 t, ha1 t⟩, ?_⟩
    · apply hv.mono
      intro t ht
      change a t ≠ 0 at ht
      change v t ≠ 0
      intro hz
      apply ht
      change max 0 (min 1 (v t)) = 0
      rw [hz]
      norm_num
    · apply lt_of_le_of_lt (eLpNorm_mono ((aestronglyMeasurable_const.indicator hE).sub
        a.continuous.aestronglyMeasurable) (fun t => ?_)) (he.trans_lt hδε)
      change ‖E.indicator (fun _ => (1 : ℝ)) t - a t‖ ≤ ‖(E.indicator (fun _ => (1 : ℝ)) - v) t‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases ht : t ∈ E
      · simp only [indicator_of_mem ht, Pi.sub_apply]
        change |1 - max 0 (min 1 (v t))| ≤ |1-v t|
        rcases le_total (v t) 0 with h | h
        · rw [min_eq_right (h.trans (by norm_num)), max_eq_left h, sub_zero, abs_one]
          exact (le_abs_self _).trans' (by linarith)
        · rcases le_total (v t) 1 with h' | h'
          · rw [min_eq_right h', max_eq_right h]
          · rw [min_eq_left h', max_eq_right (by norm_num), sub_self, abs_zero]
            exact abs_nonneg _
      · simp only [indicator_of_notMem ht, Pi.sub_apply, zero_sub, abs_neg]
        change |max 0 (min 1 (v t))| ≤ |v t|
        rcases le_total (v t) 0 with h | h
        · rw [min_eq_right (h.trans (by norm_num)), max_eq_left h, abs_zero]
          exact abs_nonneg _
        · rw [max_eq_right (le_min (by norm_num) h), abs_of_nonneg (le_min (by norm_num) h), abs_of_nonneg h]
          exact min_le_right _ _

end Wiener.Evolution

namespace PParabolic.FunctionSpaces.Evolution

/-- Transfer finite-cell contraction and strong convergence from real intervals
to the open time subtype. -/
theorem tendsto_interval_average_profile
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqfin : q ≠ ∞)
    {b T : ℝ} (hbt : b < T) {ι : Type*} (l : Filter ι)
    (N : ι → ℕ) (hN : ∀ j, 0 < N j)
    (c : (j : ι) → Fin (N j + 1) → ClosedTime b T)
    (hc : ∀ j, StrictMono (fun k => (c j k).val))
    (hfirst : ∀ j, (c j 0).val = b)
    (hlast : ∀ j, (c j (Fin.last (N j))).val = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ k : Fin (N j),
      (c j k.succ).val - (c j k.castSucc).val < ε)
    (g : Time b T → X) (hg : MemLp g q (timeMeasure b T)) :
    let E := fun (j : ι) (t : Time b T) => ∑ k : Fin (N j),
      {r : Time b T | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val}.indicator
      (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
        ∫ s : Time b T in {r | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val},
          g s ∂timeMeasure b T) t
    (∀ j, MemLp (E j) q (timeMeasure b T) ∧
      eLpNorm (E j) q (timeMeasure b T) ≤ eLpNorm g q (timeMeasure b T)) ∧
    Tendsto (fun j => eLpNorm (fun t => E j t - g t) q (timeMeasure b T)) l (𝓝 0) := by
  classical
  let E : ι → Time b T → X := fun j t => ∑ k : Fin (N j),
    {r : Time b T | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val}.indicator
    (fun _ => ((c j k.succ).val - (c j k.castSucc).val)⁻¹ •
      ∫ s : Time b T in {r | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val},
        g s ∂timeMeasure b T) t
  let cReal : (j : ι) → Fin (N j + 1) → ℝ := fun j k => (c j k).val
  let gReal : ℝ → X := Function.extend (Subtype.val : Time b T → ℝ) g 0
  change (∀ j, MemLp (E j) q (timeMeasure b T) ∧
      eLpNorm (E j) q (timeMeasure b T) ≤ eLpNorm g q (timeMeasure b T)) ∧
    Tendsto (fun j => eLpNorm (fun t => E j t - g t) q (timeMeasure b T)) l (𝓝 0)

  let emb := MeasurableEmbedding.subtype_coe (s := Ioo b T) measurableSet_Ioo
  have hmap : (timeMeasure b T).map (Subtype.val : Time b T → ℝ) =
      volume.restrict (Ioc b T) := by
    rw [timeMeasure, map_comap_subtype_coe measurableSet_Ioo,
      restrict_Ioo_eq_restrict_Ioc]
  have hmem (f : ℝ → X) :
      MemLp f q (volume.restrict (Ioc b T)) ↔
        MemLp (fun t : Time b T => f t.val) q (timeMeasure b T) := by
    rw [← hmap, emb.memLp_map_measure_iff]
    rfl
  have hnorm (f : ℝ → X) :
      eLpNorm (fun t : Time b T => f t.val) q (timeMeasure b T) =
        eLpNorm f q (volume.restrict (Ioc b T)) := by
    rw [← hmap, emb.eLpNorm_map_measure]
    rfl
  have hgReal_comp (t : Time b T) : gReal t.val = g t :=
    Subtype.coe_injective.extend_apply g 0 t
  have hgReal_fun : (fun t : Time b T => gReal t.val) = g :=
    funext hgReal_comp
  have hgReal : MemLp gReal q (volume.restrict (Ioc b T)) := by
    apply (hmem gReal).mpr
    simpa only [hgReal_fun] using hg

  have hnorm_g : eLpNorm g q (timeMeasure b T) =
      eLpNorm gReal q (volume.restrict (Ioc b T)) := by
    calc
      eLpNorm g q (timeMeasure b T) =
          eLpNorm (fun t : Time b T => gReal t.val) q (timeMeasure b T) :=
        eLpNorm_congr_ae (Eventually.of_forall (fun t => (hgReal_comp t).symm))
      _ = eLpNorm gReal q (volume.restrict (Ioc b T)) := hnorm gReal

  have hreal := PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile_contraction_and_tendsto
    (X := X) l b T hbt q hq hqfin gReal hgReal N hN cReal
    (fun j => hc j) (fun j => hfirst j) (fun j => hlast j) hmesh

  have hcell_subset (j : ι) (k : Fin (N j)) :
      Ioc (cReal j k.castSucc) (cReal j k.succ) ⊆ Ioc b T := by
    intro x hx
    exact ⟨lt_of_le_of_lt (c j k.castSucc).property.1 hx.1,
      hx.2.trans (c j k.succ).property.2⟩

  have hcell_integral (j : ι) (k : Fin (N j)) :
      (∫ s : Time b T in
        {r | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val},
        g s ∂timeMeasure b T) =
      ∫ s in Ioc (cReal j k.castSucc) (cReal j k.succ), gReal s := by
    let cell : Set (Time b T) :=
      {r | (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val}
    have hcell_eq : cell =
        (Subtype.val : Time b T → ℝ) ⁻¹' Ioc (cReal j k.castSucc) (cReal j k.succ) := by
      ext r
      simp [cell, cReal, Set.mem_Ioc]
    have hmap_cell := emb.setIntegral_map (μ := timeMeasure b T) gReal
      (Ioc (cReal j k.castSucc) (cReal j k.succ))
    rw [hmap, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (hcell_subset j k)] at hmap_cell
    calc
      (∫ s : Time b T in cell, g s ∂timeMeasure b T) =
          ∫ s : Time b T in cell, gReal s.val ∂timeMeasure b T := by
        apply setIntegral_congr_ae
        · rw [hcell_eq]
          exact measurableSet_Ioc.preimage emb.measurable
        · filter_upwards with s hs
          exact (hgReal_comp s).symm
      _ = ∫ s : Time b T in
          (Subtype.val : Time b T → ℝ) ⁻¹' Ioc (cReal j k.castSucc) (cReal j k.succ),
          gReal s.val ∂timeMeasure b T := by rw [hcell_eq]
      _ = ∫ s in Ioc (cReal j k.castSucc) (cReal j k.succ), gReal s := hmap_cell.symm

  have hprofile (j : ι) (t : Time b T) :
      E j t =
        PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile
          (N j) (cReal j) gReal t.val := by
    simp only [E,
      PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile,
      Set.indicator_apply]
    refine Finset.sum_congr rfl ?_
    intro k _
    by_cases ht : t ∈ {r : Time b T |
        (c j k.castSucc).val < r.val ∧ r.val ≤ (c j k.succ).val}
    · have ht' : t.val ∈ Ioc (cReal j k.castSucc) (cReal j k.succ) := by
        simpa [Set.mem_Ioc, cReal] using ht
      rw [if_pos ht, if_pos ht', hcell_integral]
    · have ht' : t.val ∉ Ioc (cReal j k.castSucc) (cReal j k.succ) := by
        simpa [Set.mem_Ioc, cReal] using ht
      rw [if_neg ht, if_neg ht']

  constructor
  · intro j
    have hprofile_mem :
        MemLp (fun t : Time b T =>
          PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile
            (N j) (cReal j) gReal t.val) q (timeMeasure b T) :=
      (hmem _).mp (hreal.1 j).1
    refine ⟨hprofile_mem.ae_eq (Eventually.of_forall (fun t => (hprofile j t).symm)), ?_⟩
    calc
      eLpNorm (E j) q (timeMeasure b T) =
          eLpNorm (fun t : Time b T =>
            PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile
              (N j) (cReal j) gReal t.val) q (timeMeasure b T) := by
        exact eLpNorm_congr_ae (Eventually.of_forall (hprofile j))
      _ = eLpNorm
          (PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile
            (N j) (cReal j) gReal) q (volume.restrict (Ioc b T)) := hnorm _
      _ ≤ eLpNorm gReal q (volume.restrict (Ioc b T)) := (hreal.1 j).2
      _ = eLpNorm g q (timeMeasure b T) := hnorm_g.symm
  · have hnorm_error (j : ι) :
        eLpNorm (fun t : Time b T => E j t - g t) q (timeMeasure b T) =
          eLpNorm
            (fun t : ℝ =>
              PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile
                (N j) (cReal j) gReal t - gReal t)
            q (volume.restrict (Ioc b T)) := by
      have herror_comp :
          (fun t : Time b T => E j t - g t) = fun t =>
            PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile
              (N j) (cReal j) gReal t.val - gReal t.val := by
        funext t
        rw [hprofile j t, ← hgReal_comp t]
      calc
        _ = eLpNorm
            (fun t : Time b T =>
              PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile
                (N j) (cReal j) gReal t.val - gReal t.val)
            q (timeMeasure b T) := by rw [herror_comp]
        _ = eLpNorm
            (fun t : ℝ =>
              PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile
                (N j) (cReal j) gReal t - gReal t)
            q (volume.restrict (Ioc b T)) := hnorm
              (fun t : ℝ =>
                PParabolic.FunctionSpaces.Internal.Evolution.intervalAverageProfile
                  (N j) (cReal j) gReal t - gReal t)
    simpa only [hnorm_error] using hreal.2


end PParabolic.FunctionSpaces.Evolution
