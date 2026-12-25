/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.SpatialCaps
public import PParabolic.Comparison.DifferenceEnergy.FixedSupport
public import PParabolic.Comparison.DifferenceEnergy.ZeroTraceL2
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Nonnegative source W10 functions have one smooth compact sequence in BOTH L2 value and Lp gradient. -/
private theorem exists_nonneg_w10p_mixed_density {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hu2 : MemLp u.toFun 2 (volume.restrict D))
    (hu0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x) :
    ∃ a : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ HasCompactSupport (a k) ∧
        tsupport (a k) ⊆ D ∧ ∀ x, 0 ≤ a k x) ∧
      Tendsto (fun k => eLpNorm (fun x => a k x-u x) 2 (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => a k x-u x) p.q (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (a k) x-PParabolic.HilbertVec.ofVec (u.grad x))
          p.q (volume.restrict D)) atTop (𝓝 0) := by
  classical
  let μ := volume.restrict D
  let X := Lp ℝ 2 μ × (Lp ℝ p.q μ × Lp (PParabolic.HilbertVec n) p.q μ)
  let S : Set X := {z | ∃ f : PParabolic.Space n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ D ∧
      (∀ x, 0 ≤ f x) ∧ (z.1 : PParabolic.Space n → ℝ) =ᵐ[μ] f ∧
        (z.2.1 : PParabolic.Space n → ℝ) =ᵐ[μ] f ∧ (z.2.2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] PParabolic.FunctionSpaces.smoothSpatialGradient f}
  have hum : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q μ :=
    MemLp.of_eval_piLp u.gradMemLp
  let U : X := (hu2.toLp u.toFun,(u.memLp.toLp u.toFun,hum.toLp _))
  obtain ⟨c,K,hc,hcv,hcp,hcg⟩ := PParabolic.Comparison.Internal.exists_w10p_compact_mixed_caps p hD u hu2 hu0
  have hcm (k : ℕ) : MemLp (fun x => PParabolic.HilbertVec.ofVec ((c k).grad x)) p.q μ :=
    MemLp.of_eval_piLp (c k).gradMemLp
  let C : ℕ → X := fun k => ((hc k).2.2.2.1.toLp (c k).toFun,((c k).memLp.toLp (c k).toFun,(hcm k).toLp _))
  have hC : Tendsto C atTop (𝓝 U) := by
    apply Tendsto.prodMk_nhds
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => (hc k).2.2.2.1) _ hu2).mpr hcv
    · apply Tendsto.prodMk_nhds
      · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => (c k).memLp) _ u.memLp).mpr hcp
      · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hcm _ hum).mpr
        exact PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
          (fun k => ((hcm k).sub hum).aestronglyMeasurable) hcg
  have hCS (k : ℕ) : C k ∈ closure S := by
    have hzero : ∀ᵐ x ∂μ, x ∉ K k → c k x = 0 :=
      Eventually.of_forall fun x hx => Function.notMem_support.mp (fun hs => hx ((hc k).2.2.1 hs))
    obtain ⟨a,ha,hav,hap,hag⟩ := PParabolic.Comparison.Internal.exists_nonneg_smooth_mixed_approx_compact p hD
      (hc k).1 (hc k).2.1 (c k) (hc k).2.2.2.1
      (Eventually.of_forall (hc k).2.2.2.2) hzero
    have ham (j : ℕ) : MemLp (a j) 2 μ :=
      ((ha j).1.continuous.memLp_of_hasCompactSupport (ha j).2.1).restrict D
    have hgm (j : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (a j)) p.q μ :=
      PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (ha j).1 (ha j).2.1
    have hamp (j : ℕ) : MemLp (a j) p.q μ :=
      ((ha j).1.continuous.memLp_of_hasCompactSupport (ha j).2.1).restrict D
    let A : ℕ → X := fun j => ((ham j).toLp _,((hamp j).toLp _,(hgm j).toLp _))
    have hA : Tendsto A atTop (𝓝 (C k)) := by
      apply Tendsto.prodMk_nhds
      · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ ham _ (hc k).2.2.2.1).mpr hav
      · apply Tendsto.prodMk_nhds
        · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hamp _ (c k).memLp).mpr hap
        · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hgm _ (hcm k)).mpr
          exact PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
            (fun j => ((hgm j).sub (hcm k)).aestronglyMeasurable) hag
    apply mem_closure_of_tendsto hA
    exact Eventually.of_forall fun j =>
      ⟨a j,(ha j).1,(ha j).2.1,(ha j).2.2.1,(ha j).2.2.2,
        (ham j).coeFn_toLp,(hamp j).coeFn_toLp,(hgm j).coeFn_toLp⟩
  have hU : U ∈ closure S := isClosed_closure.mem_of_tendsto hC
    (Eventually.of_forall hCS)
  obtain ⟨zs,hzs,hz⟩ := mem_closure_iff_seq_limit.mp hU
  choose a ha hac has ha0 hav hap hag using hzs
  refine ⟨a,fun k => ⟨ha k,hac k,has k,ha0 k⟩,?_,?_,?_⟩
  · have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (zs k).1) U.1).mp
      (continuous_fst.tendsto U |>.comp hz)
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae ((hav k).sub hu2.coeFn_toLp)
  · have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (zs k).2.1) U.2.1).mp
      ((continuous_fst.comp continuous_snd).tendsto U |>.comp hz)
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae ((hap k).sub u.memLp.coeFn_toLp)
  · have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (zs k).2.2) U.2.2).mp
      ((continuous_snd.comp continuous_snd).tendsto U |>.comp hz)
    apply ht.congr
    intro k
    exact eLpNorm_congr_ae ((hag k).sub hum.coeFn_toLp)

/-- The nonnegative mixed graph-norm density, on the original arbitrary domain. -/
private theorem nonnegative_zeroTraceL2_smooth_density {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
    (hz0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ z.val.2 x) :
    ∃ phi : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (phi k) ∧ HasCompactSupport (phi k) ∧
        tsupport (phi k) ⊆ D ∧ ∀ x, 0 ≤ phi k x) ∧
      Tendsto (fun k => eLpNorm (fun x => phi k x-z.val.2 x) 2 (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => phi k x-z.val.1.val.fst x) p.q (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (phi k) x-z.val.1.val.snd x)
          p.q (volume.restrict D)) atTop (𝓝 0) := by
  obtain ⟨u,hu,hgu⟩ := z.val.1.property
  have he : (z.val.1.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] z.val.2 := z.property
  have h2 : MemLp u.toFun 2 (volume.restrict D) :=
    (memLp_congr_ae (he.symm.trans hu)).mp (Lp.memLp z.val.2)
  have hu0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x := by
    filter_upwards [hz0,he,hu] with x hx heq hue
    rwa [← hue,heq]
  obtain ⟨a,ha,hv,hvp,hg⟩ := exists_nonneg_w10p_mixed_density p hD u h2 hu0
  refine ⟨a,ha,?_,?_,?_⟩
  · apply hv.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (hu.symm.trans he))
  · apply hvp.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hu.symm)
  · apply hg.congr
    intro k
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hgu.symm)

/-- Literal supported-smooth member of the actual mixed graph. -/
@[expose] def _root_.PParabolic.Comparison.Internal.supportedSmoothMixedGraph {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ D) : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD := by
  let hf2 : MemLp f 2 (volume.restrict D) := (hf.continuous.memLp_of_hasCompactSupport hc).restrict D
  let hfp : MemLp f p.q (volume.restrict D) := (hf.continuous.memLp_of_hasCompactSupport hc).restrict D
  refine ⟨(⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D f hf hc,
    PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD f hf hc hs⟩,hf2.toLp f),?_⟩
  exact hfp.coeFn_toLp.trans hf2.coeFn_toLp.symm

/-- Nonnegative smooth spatial values are dense in the positive cone of the complete mixed graph. -/
theorem _root_.PParabolic.Comparison.Internal.exists_nonneg_supportedSmooth_graph_tendsto {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
    (hz0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ z.val.2 x) :
    ∃ (f : ℕ → PParabolic.Space n → ℝ)
      (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k))
      (hc : ∀ k, HasCompactSupport (f k)) (hs : ∀ k, tsupport (f k) ⊆ D),
      (∀ k x, 0 ≤ f k x) ∧
      Tendsto (fun k => PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD (f k) (hf k) (hc k) (hs k))
        atTop (𝓝 z) := by
  obtain ⟨f,hf,h2,hp,hg⟩ := Wiener.nonnegative_zeroTraceL2_smooth_density p D hD z hz0
  refine ⟨f,fun k => (hf k).1,fun k => (hf k).2.1,
    fun k => (hf k).2.2.1,fun k => (hf k).2.2.2,?_⟩
  have hfm2 (k : ℕ) : MemLp (f k) 2 (volume.restrict D) :=
    ((hf k).1.continuous.memLp_of_hasCompactSupport (hf k).2.1).restrict D
  have hfmp (k : ℕ) : MemLp (f k) p.q (volume.restrict D) :=
    ((hf k).1.continuous.memLp_of_hasCompactSupport (hf k).2.1).restrict D
  have hfgp (k : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (f k)) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hf k).1 (hf k).2.1
  have h2c := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hfm2 _ (Lp.memLp z.val.2)).mpr h2
  have hpc := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hfmp _ (Lp.memLp z.val.1.val.fst)).mpr hp
  have hgc := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hfgp _ (Lp.memLp z.val.1.val.snd)).mpr hg
  simp only [Lp.toLp_coeFn] at h2c hpc hgc
  rw [tendsto_subtype_rng]
  apply Tendsto.prodMk_nhds
  · rw [tendsto_subtype_rng]
    exact (WithLp.prod_continuous_toLp p.q _ _).tendsto
      (z.val.1.val.fst,z.val.1.val.snd) |>.comp (hpc.prodMk_nhds hgc)
  · exact h2c
end Wiener
