/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialHeightCutoffSlices
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialForwardContinuity
import PParabolic.Equation.Analysis.SmoothApproximation.BallDilationTimeL2
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_smooth_approximation
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda τ a c : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hτ : 0 < τ)
    (hba : d.bottom < a) (hac : a < c)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) :
    ∃ GOne GLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) POne GOne ∧
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) PLambda GLambda ∧
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
    let D : PParabolic.Space n × ℝ → ℝ := fun z =>
      deriv θ z.2 * avg z + θ z.2 * ((avg z - q z)/τ)
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
      (lambda • (∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • GOne (z.1,s)) -
        ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • GLambda (z.1,s))
    let U := PParabolic.Capacity.continuation d
    let Q := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let K : Set U := Subtype.val ⁻¹' d.compactSet
    ContinuousOn (fun z : U => v z.val) K ∧
    MemLp D 2 (volume.restrict Q) ∧ MemLp G p.q (volume.restrict Q) ∧
    ∃ ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
      (∀ j, tsupport (ψ j).val ⊆ Q) ∧
      TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val) (fun z : U => v z.val) atTop K ∧
      (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val) 2 (volume.restrict Q)) ∧
      (∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val) p.q (volume.restrict Q)) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ j).val - D)
        2 (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j).val - G)
        p.q (volume.restrict Q)) atTop (𝓝 0) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
  let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
  let D : PParabolic.Space n × ℝ → ℝ := fun z =>
    deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
  let B := PParabolic.euclideanBall (n := n) d.radius
  let Q := B ×ˢ Ioo a c
  let U := PParabolic.Capacity.continuation d
  obtain ⟨H1,H2,hR1,hR2,hE1,hE2,hsl⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_cutoff_zeroTrace_slices hn p hp d lambda hlambda
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
    (lambda • (∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • H1 (z.1,s)) -
      ∫ s in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-s)/τ)) • H2 (z.1,s))
  have htime := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_time_composition hn p hp d lambda hlambda hτ
    a c hba θ hθ hcθ hac hsθ
  have hcont := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous hn p hp d lambda τ hlambda hτ
    N x0 r s T hr hst hK θ hθ.continuous
  have hV : MemLp v p.q (volume.restrict Q) := htime.2.2.1.1
  have hD : MemLp D 2 (volume.restrict Q) := htime.2.2.1.2.2
  have hH1 : MemLp H1 p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hR1.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hE1
  have hH2 : MemLp H2 p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hR2.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hE2
  have ha1 := PParabolic.Capacity.Internal.Necessity.memLp_forward_average_on_future_slab p B (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
    d.bottom a c τ hba hτ H1 hH1
  have ha2 := PParabolic.Capacity.Internal.Necessity.memLp_forward_average_on_future_slab p B (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
    d.bottom a c τ hba hτ H2 hH2
  obtain ⟨C,hC⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hcθ.norm
  have hθtop : MemLp (fun z : PParabolic.Space n × ℝ => θ z.2) ∞ (volume.restrict Q) :=
    memLp_top_of_bound (hθ.continuous.comp continuous_snd).aestronglyMeasurable C
      (Eventually.of_forall fun z => hC (mem_range_self z.2))
  have hG : MemLp G p.q (volume.restrict Q) := ((ha1.const_smul lambda).sub ha2).smul hθtop
  obtain ⟨M,hM,hMbound⟩ := htime.2.2.2.2.1
  obtain ⟨a',c',haa,hac',hc'c,hsupport⟩ := htime.2.2.2.2.2.1
  have hslices : ∀ᵐ t ∂volume.restrict (Ioo a c),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction B p.q,
        (fun x => v (x,t)) =ᵐ[volume.restrict B] u.toFun ∧
        (fun x => G (x,t)) =ᵐ[volume.restrict B] fun x => PParabolic.HilbertVec.ofVec (u.grad x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hsl τ t hτ (hba.trans ht.1) (θ t)
  have hts : ∃ aa cc : ℝ, a < aa ∧ aa < cc ∧ cc < c ∧
      ∀ᵐ z ∂volume.restrict Q, z.2 ∉ Icc aa cc → v z = 0 := by
    exact ⟨a',c',haa,hac',hc'c,Eventually.of_forall fun z hz => (hsupport z hz).1⟩
  have hweak : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∫ z, v z * fderiv ℝ φ z (0,1) ∂volume.restrict Q) =
        -(∫ z, D z * φ z ∂volume.restrict Q) := by
    intro φ hφ hcφ hsφ
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using (htime.2.2.2.2.2.2 φ hφ hcφ hsφ).1
  have hmixed := PParabolic.Equation.Internal.exists_ball_smooth_mixed_uniform_L2_time_approximation p (0 : PParabolic.Space n)
    d.radius d.radius_pos a c hac v G D M hM
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hV)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hG)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hD)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hMbound.mono (fun _ h => h.1))
    (by rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero]; exact hslices)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hts)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      (hcont.2.1.mono (show Q ⊆ U from fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩)))
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hweak)
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hmixed
  obtain ⟨aa,cc,vseq,haa',hacc,hcc,hreg,hvlim,hcoord,hgradlim,htimelim,hpositive,huniform⟩ := hmixed
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩
  have hvsQ (j : ℕ) : tsupport (vseq j) ⊆ Q := by
    intro z hz
    have hs := (hreg j).2.2.1 hz
    exact ⟨hs.1,haa'.trans_le hs.2.1,lt_of_le_of_lt hs.2.2 hcc⟩
  let ψ : ℕ → PParabolic.Analysis.smoothTestSubmodule U := fun j =>
    ⟨vseq j,(hreg j).1,(hreg j).2.1,(hvsQ j).trans hQU⟩
  have hvU : ContinuousOn (fun z : U => v z.val) (Subtype.val ⁻¹' d.compactSet) := by
    apply hcont.2.1.comp continuous_subtype_val.continuousOn
    intro z _
    exact z.property
  have huni := huniform d.compactSet d.isCompact hKQ
  have huniU : TendstoUniformlyOn (fun j (z : U) => (ψ j).val z.val)
      (fun z : U => v z.val) atTop (Subtype.val ⁻¹' d.compactSet) := by
    rw [Metric.tendstoUniformlyOn_iff] at huni ⊢
    intro ε hε
    filter_upwards [huni ε hε] with j hj z hz
    exact hj z.val hz
  refine ⟨H1,H2,hR1,hR2,hvU,hD,hG,ψ,?_,huniU,?_,?_,?_,?_⟩
  · exact hvsQ
  · intro j
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative (hreg j).1 (hreg j).2.1 2 (volume.restrict Q)
  · intro j
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (hreg j).1 (hreg j).2.1 p.q (volume.restrict Q)
  · change Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (vseq j) z - D z)
        2 (volume.restrict Q)) atTop (𝓝 0)
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using htimelim
  · change Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (vseq j) z - G z)
        p.q (volume.restrict Q)) atTop (𝓝 0)
    exact hgradlim
end Wiener.Necessity
end
