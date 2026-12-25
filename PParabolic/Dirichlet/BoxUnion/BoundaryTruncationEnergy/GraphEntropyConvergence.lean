/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphEntropySections
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointMemLpFromSections
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.GraphComponentLimit
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceBochnerL2Limit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Assuming `hw` and `hz` give `L^q` integrability, `hwv` and `hwg` identify each approximating
graph's value and gradient with the regularized entropy expressions, and `hzv` and `hzg` identify
the limit graph with the entropy expressions, the approximating graphs converge to the limit in
`L^q` as the smoothing parameter tends to zero. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_graph_entropy_convergence {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) {ε : ℝ} (hε : 0 < ε)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (w : ℝ → PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : ∀ δ : ℝ, 0 < δ → MemLp (w δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hwv : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((w δ t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x))
    (hwg : ∀ δ : ℝ, 0 < δ → ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((w δ t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x)
    (hzv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x))
    (hzg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((q t).val.snd x) • (q t).val.fst.val.snd x) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x) • PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) :
    Tendsto (fun δ : ℝ => eLpNorm (fun t => w δ t - z t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  obtain ⟨v,G,hvm,_hvp,hGp,hvs,hGs,hval,hgrad⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_cutoff_literal_entropy_limits p hD hDb a b q hq hε φ hφ hcφ
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b
  let tm := PParabolic.FunctionSpaces.Evolution.timeMeasure a b
  let B : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun y => φ (y.1,y.2.val)
  let K : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n := fun y => PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => φ (x,y.2.val)) y.1
  obtain ⟨hBm,_hBp,_hB2,_hBb,hK⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_cutoff_joint_fields hDb a b p.q φ hφ hcφ
  let V : ℝ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun δ y =>
    B y * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v y) - B y * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v y)
  let W : ℝ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n := fun δ y =>
    (B y • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (v y) • G y) + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v y) • K y) -
      (B y • (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (v y) • G y) + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v y) • K y)
  have hsecV (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ t ∂tm,
      (fun x => V δ (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w δ t - z t).val.fst.val.fst :=
    (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_graph_difference_sections p hD φ q (w δ) z v G hvs hGs (hwv δ hδ) (hwg δ hδ) hzv hzg).1
  have hsecW (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ t ∂tm,
      (fun x => W δ (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w δ t - z t).val.fst.val.snd :=
    (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropy_graph_difference_sections p hD φ q (w δ) z v G hvs hGs (hwv δ hδ) (hwg δ hδ) hzv hzg).2
  have hvtime : Tendsto (fun δ : ℝ => eLpNorm (fun t => (w δ t-z t).val.fst.val.fst) p.q tm)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_time_eLpNorm_limit D a b p.q ENNReal.ofReal_ne_top V _ ?_ hval
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hcomp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_graph_components_memLp p hD tm (fun t => w δ t-z t) ((hw δ hδ).sub hz)
    have hvm' : AEStronglyMeasurable (V δ) μ := by
      have hc : AEStronglyMeasurable (fun y => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v y)) μ := ((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).1.continuous.measurable.comp hvm).aestronglyMeasurable
      have hl : AEStronglyMeasurable (fun y => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v y)) μ := ((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_lipschitz hε).1.continuous.measurable.comp hvm).aestronglyMeasurable
      exact (hBm.aestronglyMeasurable.mul hc).sub (hBm.aestronglyMeasurable.mul hl)
    exact ⟨PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_memLp_of_time_sections D a b p.q ENNReal.ofReal_ne_top (V δ) hvm' _ hcomp.1 (hsecV δ hδ), hcomp.1, hsecV δ hδ⟩
  have hgtime : Tendsto (fun δ : ℝ => eLpNorm (fun t => (w δ t-z t).val.fst.val.snd) p.q tm)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_time_eLpNorm_limit D a b p.q ENNReal.ofReal_ne_top W _ ?_ hgrad
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hcomp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_graph_components_memLp p hD tm (fun t => w δ t-z t) ((hw δ hδ).sub hz)
    have hWm : AEStronglyMeasurable (W δ) μ := by
      have hc : AEStronglyMeasurable (fun y => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (v y)) μ := ((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).1.continuous.measurable.comp hvm).aestronglyMeasurable
      have hl : AEStronglyMeasurable (fun y => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v y)) μ := ((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_lipschitz hε).1.continuous.measurable.comp hvm).aestronglyMeasurable
      have hφ1 : ContDiff ℝ 1 (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).1.of_le (by simp)
      have hd : AEStronglyMeasurable (fun y => deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (v y)) μ := ((hφ1.continuous_deriv (by norm_num)).measurable.comp hvm).aestronglyMeasurable
      have hdl : AEStronglyMeasurable (fun y => deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (v y) • G y) μ := by
        -- The strict mask equals the literal derivative times the source gradient a.e.
        have hz0 := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_source_gradient_level p hD hDb q v hvm G hGp hvs hGs 0
        have hze := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_source_gradient_level p hD hDb q v hvm G hGp hvs hGs ε
        have hm : Measurable (fun y => if 0 < v y ∧ v y < ε then 1 / ε else (0 : ℝ)) :=
          Measurable.ite ((measurableSet_lt measurable_const hvm).inter (measurableSet_lt hvm measurable_const)) measurable_const measurable_const
        apply (hm.aestronglyMeasurable.smul hGp.aestronglyMeasurable).congr
        filter_upwards [hz0,hze] with y h0 he
        exact (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_entropySlope_derivative_times_gradient hε (v y) (G y) h0 he).symm
      exact ((hBm.aestronglyMeasurable.smul (hd.smul hGp.aestronglyMeasurable)).add (hc.smul hK.aestronglyMeasurable)).sub
        ((hBm.aestronglyMeasurable.smul hdl).add (hl.smul hK.aestronglyMeasurable))
    exact ⟨PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_memLp_of_time_sections D a b p.q ENNReal.ofReal_ne_top (W δ) hWm _ hcomp.2.1 (hsecW δ hδ), hcomp.2.1, hsecW δ hδ⟩
  have h2time : Tendsto (fun δ : ℝ => eLpNorm (fun t => (w δ t-z t).val.snd) p.q tm)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hw2 (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ t ∂tm, ((w δ t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ ((q t).val.snd x) := by
      filter_upwards [hwv δ hδ] with t ht
      have hc : ((w δ t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w δ t).val.snd := (w δ t).property
      exact hc.symm.trans ht
    have hz2 : ∀ᵐ t ∂tm, ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((q t).val.snd x) := by
      filter_upwards [hzv] with t ht
      have hc : ((z t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd := (z t).property
      exact hc.symm.trans ht
    have hm (δ : ℝ) (hδ : 0 < δ) :
        AEStronglyMeasurable (fun t => (w δ t).val.snd - (z t).val.snd) tm := by
      let F := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      exact (F.continuous.comp_aestronglyMeasurable (hw δ hδ).aestronglyMeasurable).sub
        (F.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
    have hl := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_entropy_bochner_L2_limit hDb p.q φ hφ.continuous hcφ
      (fun t x => (q t).val.snd x) (fun δ t => (w δ t).val.snd) (fun t => (z t).val.snd) hε hm hw2 hz2
    convert hl using 1
    funext δ
    congr 1
  apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_graph_convergence_of_components p hD tm w z hz ?_ hvtime hgtime h2time
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hw δ hδ
end Wiener.Resolutivity.Dirichlet
end
