/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Analysis.SmoothApproximation.SpatialL1Density
public import PParabolic.Equation.Analysis.SmoothApproximation.MixedSimpleDensity
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

/-- Compatible value-Lp, gradient-Lp and value-L1 classes of capped smooth tests. -/
def _root_.PParabolic.Equation.Internal.cappedSpatialSmoothTriples {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (M : ℝ) (nonneg : Bool) :
    Set ((Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) ×
      Lp ℝ 1 (volume.restrict D)) :=
  {z | z.1 ∈ PParabolic.Equation.Internal.cappedSpatialSmoothPairs p D M nonneg ∧
    (z.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (z.1.1 : PParabolic.Space n → ℝ)}

private theorem zero_mem_cappedSpatialSmoothTriples {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (M : ℝ) (hM : 0 ≤ M) (nonneg : Bool) :
    0 ∈ PParabolic.Equation.Internal.cappedSpatialSmoothTriples p D M nonneg := by
  refine ⟨PParabolic.Equation.Internal.zero_mem_cappedSpatialSmoothPairs p D M hM nonneg,?_⟩
  exact (Lp.coeFn_zero ℝ 1 (volume.restrict D)).trans (Lp.coeFn_zero ℝ p.q (volume.restrict D)).symm

private theorem zeroTrace_triple_mem_cappedSpatialSmoothTriples_closure {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (M : ℝ) (hM : 0 ≤ M) (nonneg : Bool)
    (z : (Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) ×
      Lp ℝ 1 (volume.restrict D))
    (hz : ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (z.1.1 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] u.toFun ∧
      (z.1.2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (hz1 : (z.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (z.1.1 : PParabolic.Space n → ℝ))
    (hzM : ∀ᵐ x ∂volume.restrict D, |z.1.1 x| ≤ M)
    (hz0 : nonneg = true → ∀ᵐ x ∂volume.restrict D, 0 ≤ z.1.1 x) :
    z ∈ closure (PParabolic.Equation.Internal.cappedSpatialSmoothTriples p D M nonneg) := by
  obtain ⟨u,hzu,hzg⟩ := hz
  have hu1 : Integrable u.toFun (volume.restrict D) :=
    (memLp_one_iff_integrable.mp (Lp.memLp z.2)).congr (hz1.trans hzu)
  have huM : ∀ᵐ x ∂volume.restrict D, |u x| ≤ M := by
    filter_upwards [hzM,hzu] with x hx he
    rwa [← he]
  obtain ⟨a,ha,hv,hv1,hg,hpos⟩ := PParabolic.FunctionSpaces.Internal.exists_bounded_zeroTrace_smooth_simultaneous_L1_approximation
    p hD u hu1 M hM huM
  have ham (k : ℕ) : MemLp (a k) p.q (volume.restrict D) :=
    ((ha k).1.continuous.memLp_of_hasCompactSupport (ha k).2.1).restrict D
  have ham1 (k : ℕ) : MemLp (a k) 1 (volume.restrict D) :=
    ((ha k).1.continuous.memLp_of_hasCompactSupport (ha k).2.1).restrict D
  have hgm (k : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (a k)) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (ha k).1 (ha k).2.1
  let A (k : ℕ) := (((ham k).toLp (a k),(hgm k).toLp (PParabolic.FunctionSpaces.smoothSpatialGradient (a k))),
    (ham1 k).toLp (a k))
  have hlv : Tendsto (fun k => (A k).1.1) atTop (𝓝 z.1.1) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (A k).1.1) z.1.1).mpr
    apply hv.congr
    intro k
    exact (eLpNorm_congr_ae ((ham k).coeFn_toLp.sub hzu)).symm
  have hl1 : Tendsto (fun k => (A k).2) atTop (𝓝 z.2) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (A k).2) z.2).mpr
    apply hv1.congr
    intro k
    exact (eLpNorm_congr_ae ((ham1 k).coeFn_toLp.sub (hz1.trans hzu))).symm
  have hgv : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp u.gradMemLp
  have hgl : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (a k) x-PParabolic.HilbertVec.ofVec (u.grad x)) p.q
      (volume.restrict D)) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun k => ((hgm k).sub hgv).aestronglyMeasurable)
    exact hg
  have hlg : Tendsto (fun k => (A k).1.2) atTop (𝓝 z.1.2) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (A k).1.2) z.1.2).mpr
    apply hgl.congr
    intro k
    exact (eLpNorm_congr_ae ((hgm k).coeFn_toLp.sub hzg)).symm
  apply mem_closure_of_tendsto (Filter.Tendsto.prodMk_nhds
    (Filter.Tendsto.prodMk_nhds hlv hlg) hl1)
  apply Eventually.of_forall
  intro k
  refine ⟨?_,(ham1 k).coeFn_toLp.trans (ham k).coeFn_toLp.symm⟩
  refine ⟨a k,(ha k).1,(ha k).2.1,(ha k).2.2.1,(ha k).2.2.2,?_,
    (ham k).coeFn_toLp,(hgm k).coeFn_toLp⟩
  intro htrue
  apply hpos
  filter_upwards [hz0 htrue,hzu] with x hx he
  rwa [← he]

theorem _root_.PParabolic.Equation.Internal.exists_capped_spatial_smooth_triple_simple_approximation
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (M : ℝ) (hM : 0 ≤ M) (nonneg : Bool)
    (Z : α → (Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) ×
      Lp ℝ 1 (volume.restrict D))
    (hZp : MemLp (fun t => (Z t).1) p.q μ)
    (hZ1 : MemLp (fun t => (Z t).2) 1 μ)
    (hZW : ∀ᵐ t ∂μ, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      ((Z t).1.1 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] u.toFun ∧
      ((Z t).1.2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (hZeq : ∀ᵐ t ∂μ, ((Z t).2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] ((Z t).1.1 : PParabolic.Space n → ℝ))
    (hZM : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict D, |(Z t).1.1 x| ≤ M)
    (hZ0 : nonneg = true → ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict D, 0 ≤ (Z t).1.1 x) :
    ∃ s : ℕ → SimpleFunc α
      ((Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) ×
        Lp ℝ 1 (volume.restrict D)),
      (∀ k t, s k t ∈ PParabolic.Equation.Internal.cappedSpatialSmoothTriples p D M nonneg) ∧
      Tendsto (fun k => eLpNorm (fun t => (s k t).1-(Z t).1) p.q μ) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun t => (s k t).2-(Z t).2) 1 μ) atTop (𝓝 0) := by
  let : Fact (p.q ≠ ∞) := ⟨p.q_lt_top.ne⟩
  let : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  apply PParabolic.Equation.Internal.exists_simple_simultaneous_Lp_L1_approximation_in_closure μ p
    (PParabolic.Equation.Internal.cappedSpatialSmoothTriples p D M nonneg)
    (Wiener.zero_mem_cappedSpatialSmoothTriples p D M hM nonneg) Z (hZp.aestronglyMeasurable.prodMk hZ1.aestronglyMeasurable) hZp hZ1
  have hp : ∀ᵐ t ∂μ, nonneg = true → ∀ᵐ x ∂volume.restrict D, 0 ≤ (Z t).1.1 x := by
    by_cases hn : nonneg = true
    · filter_upwards [hZ0 hn] with t ht
      exact fun _ => ht
    · exact Eventually.of_forall (fun _ h => (hn h).elim)
  filter_upwards [hZW,hZeq,hZM,hp] with t ht he hm hp
  exact Wiener.zeroTrace_triple_mem_cappedSpatialSmoothTriples_closure p hD M hM nonneg (Z t) ht he hm hp

end Wiener
end
