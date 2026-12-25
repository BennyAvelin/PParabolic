/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.ZeroExtensionRestriction
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
public import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
import PParabolic.Elliptic.EllipticBoundaryCaps
import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Graph
import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import PParabolic.Analysis.Euclidean
import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
public import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.NodeDifference
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet



@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- A smooth, one-sided approximation of the source entropy slope. -/
def _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox (ε δ s : ℝ) : ℝ :=
  (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ s -
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox ε δ s) / ε

private theorem positiveApprox_zero_of_le {c δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ c) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ t = 0 := by
  rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox,
    ← intervalIntegral.integral_zero (a := c) (b := t) (μ := volume)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_ge ht] at hs
  exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ (by linarith [hs.2])

private theorem centeredApprox_eq_positive {c δ t : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox c δ t = PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ t := by
  simp only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox, positiveApprox_zero_of_le hδ hc, sub_zero]

/-- The same smoothing parameter controls smoothness, monotonicity, the one-sided
support, a global derivative bound, and the error against the literal source slope. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ∧
    Monotone (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) ∧
    (∀ s ≤ 0, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ s = 0) ∧
    (∀ s, |deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) s| ≤ 1 / ε) ∧
    (∀ s, |PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ s - min (max s 0 / ε) 1| ≤ 4 * δ / ε) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) :=
    ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty 0 δ).sub
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty ε δ)).div_const ε
  have hd (s : ℝ) : deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) s =
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ s - PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε δ s) / ε := by
    have h0 : HasDerivAt (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ)
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ s) s := by
      simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox] using
        ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff 0 δ).differentiable (by norm_num) s).hasDerivAt
    have h1 : HasDerivAt (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox ε δ)
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε δ s) s := by
      simpa only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_centeredApprox] using
        ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff ε δ).differentiable (by norm_num) s).hasDerivAt
    exact (h0.sub h1 |>.div_const ε).deriv
  have horder (s : ℝ) : PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep ε δ s ≤
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ s := by
    apply Real.smoothTransition.monotone
    apply sub_le_sub_right
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  have hderiv (s : ℝ) : 0 ≤ deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) s ∧
      deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) s ≤ 1 / ε := by
    rw [hd]
    constructor
    · exact div_nonneg (sub_nonneg.mpr (horder s)) hε.le
    · apply (div_le_div_iff_of_pos_right hε).2
      linarith [PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one 0 δ s,
        PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg ε δ s]
  refine ⟨hsm, monotone_of_deriv_nonneg (hsm.differentiable (by norm_num))
    (fun s => (hderiv s).1), ?_, ?_, ?_⟩
  · intro s hs
    simp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox, Wiener.Resolutivity.Dirichlet.centeredApprox_eq_positive (by norm_num : (0 : ℝ) ≤ 0) hδ,
      Wiener.Resolutivity.Dirichlet.centeredApprox_eq_positive hε.le hδ,
      Wiener.Resolutivity.Dirichlet.positiveApprox_zero_of_le hδ hs,
      Wiener.Resolutivity.Dirichlet.positiveApprox_zero_of_le hδ (hs.trans hε.le), sub_self, zero_div]
  · intro s
    rw [abs_of_nonneg (hderiv s).1]
    exact (hderiv s).2
  · intro s
    have h0 := PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_sub_le (c := 0) hδ s
    have h1 := PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_sub_le (c := ε) hδ s
    have hformula : (max s 0 - max (s-ε) 0) / ε = min (max s 0 / ε) 1 := by
      rcases le_total s 0 with hs | hs
      · simp [max_eq_right hs, max_eq_right (show s-ε ≤ 0 by linarith)]
      · rcases le_total s ε with hse | hes
        · rw [max_eq_left hs, max_eq_right (show s-ε ≤ 0 by linarith), sub_zero,
            min_eq_left ((div_le_one hε).2 hse)]
        · rw [max_eq_left hs, max_eq_left (show 0 ≤ s-ε by linarith),
            min_eq_right ((one_le_div hε).2 hes)]
          field_simp [ne_of_gt hε]
          linarith
    rw [← hformula]
    rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox, Wiener.Resolutivity.Dirichlet.centeredApprox_eq_positive (by norm_num : (0 : ℝ) ≤ 0) hδ,
      Wiener.Resolutivity.Dirichlet.centeredApprox_eq_positive hε.le hδ]
    have heq : (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ s -
        PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s) / ε -
        (max s 0 - max (s-ε) 0) / ε =
        ((PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ s - max (s-0) 0) -
        (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox ε δ s - max (s-ε) 0)) / ε := by ring
    rw [heq, abs_div, abs_of_pos hε]
    apply (div_le_div_iff_of_pos_right hε).2
    exact (abs_sub _ _).trans (by linarith)

/-- The source approximation is globally Lipschitz and converges for every
positive smoothing parameter tending to zero. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_lipschitz_and_limit {ε : ℝ} (hε : 0 < ε) :
    (∀ δ : ℝ, 0 < δ → LipschitzWith (Real.toNNReal (1 / ε))
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ)) ∧
    ∀ s : ℝ, Tendsto (fun δ : ℝ => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ s)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (min (max s 0 / ε) 1)) := by
  constructor
  · intro δ hδ
    have h := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ
    exact PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound
      (h.1.of_le (by norm_num)) h.2.2.2.1
  · intro s
    have hd : Tendsto (fun δ : ℝ => 4 * δ / ε)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ => 4 * δ / ε) := by fun_prop
      simpa only [mul_zero, zero_div] using
        ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    have hb : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
        ‖PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ s - min (max s 0 / ε) 1‖ ≤ 4 * δ / ε := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      simpa only [Real.norm_eq_abs] using (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.2.2.2 s
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    exact squeeze_zero' (Eventually.of_forall fun δ => norm_nonneg _) hb hd

/-- The source convexity sandwich for the primitive of every smooth approximation. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_primitive_sandwich {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (r s : ℝ) :
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r * (s-r) ≤
      (∫ x in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ x) -
        (∫ x in (0 : ℝ)..r, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ x) ∧
    (∫ x in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ x) -
        (∫ x in (0 : ℝ)..r, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ x) ≤
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ s * (s-r) := by
  let h := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
  have hc : Continuous h := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).1.continuous
  have hm : Monotone h := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.1
  have hi (a b : ℝ) : IntervalIntegrable h volume a b := hc.intervalIntegrable a b
  have hI (a b : ℝ) : (∫ x in a..b, h x) =
      (∫ x in (0 : ℝ)..b, h x) - (∫ x in (0 : ℝ)..a, h x) := by
    have hsum := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)
    linarith
  rcases le_total r s with hrs | hsr
  · have hlo := intervalIntegral.integral_mono_on hrs intervalIntegrable_const (hi r s)
      (fun x hx => hm hx.1)
    have hhi := intervalIntegral.integral_mono_on hrs (hi r s) intervalIntegrable_const
      (fun x hx => hm hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    rw [hI r s] at hlo hhi
    constructor <;> dsimp only [h] at * <;> linarith
  · have hlo := intervalIntegral.integral_mono_on hsr intervalIntegrable_const (hi s r)
      (fun x hx => hm hx.1)
    have hhi := intervalIntegral.integral_mono_on hsr (hi s r) intervalIntegrable_const
      (fun x hx => hm hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    rw [hI s r] at hlo hhi
    constructor <;> dsimp only [h] at * <;> nlinarith

/-- The literal slope h_epsilon of the source entropy test. -/
def _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope (ε s : ℝ) : ℝ := min (max s 0 / ε) 1

/-- The source slope inherits the uniform Lipschitz constant of its smooth
one-sided approximations. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_lipschitz {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (1 / ε)) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ∧ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε 0 = 0 := by
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_lipschitz_and_limit hε
    have hlim : Tendsto (fun δ : ℝ => dist (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ x)
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ y)) (nhdsWithin 0 (Ioi 0))
        (𝓝 (dist (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε x) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε y))) := by
      exact (h.2 x).dist (h.2 y)
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (h.1 δ hδ).dist_le_mul x y
  · simp [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope]

end Wiener.Resolutivity.Dirichlet
end


public section
open Set
open scoped Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A single collar works at every lateral boundary point and time in the
fixed compact source cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.smoothLift_uniform_lateral_collar {n : ℕ} {D : Set (PParabolic.Space n)}
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKN : K ⊆ F.neighborhood)
    (k : ℝ) (horder : ∀ z ∈ K, z.1 ∈ frontier D → F.toFun z ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ z ∈ K, ∀ y ∈ K, y.1 ∈ frontier D → dist z y < ρ →
        F.toFun z < k + ε := by
  have hc : ContinuousOn F.toFun K := F.smooth.continuousOn.mono hKN
  have hu := hK.uniformContinuousOn_of_continuous hc
  obtain ⟨ρ, hρ, hclose⟩ := (Metric.uniformContinuousOn_iff.mp hu) ε hε
  refine ⟨ρ, hρ, ?_⟩
  intro z hz y hy hyb hdist
  have h := hclose z hz y hy hdist
  rw [Real.dist_eq] at h
  have hupper := (abs_lt.mp h).2
  have hboundary := horder y hy hyb
  linarith

end Wiener.Resolutivity.Dirichlet


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Multiplication of an actual zero-trace source graph element by a fixed
smooth spatial cutoff, followed by zero extension. The same witness carries
both the product gradient and its supported smooth approximation. -/
private theorem sourceGraph_cutoff_zeroExtension {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.MixedGraph p hD)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction (univ : Set (PParabolic.Space n)) p.q,
      (w.toFun =ᵐ[volume] D.indicator (fun x => χ x * z.val.snd x)) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[volume]
        D.indicator (fun x => χ x * z.val.fst.val.snd x i +
          z.val.snd x * fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x -
        D.indicator (fun y => χ y * z.val.snd y) x) p.q volume) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - D.indicator
          (fun y => χ y * z.val.fst.val.snd y i +
            z.val.snd y * fderiv ℝ χ y (PParabolic.FunctionSpaces.Internal.basisVec i)) x) p.q volume) atTop (𝓝 0)) := by
  obtain ⟨u, huval, hugrad⟩ := z.val.fst.property
  obtain ⟨v, hvval, hvgrad⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_mul_smooth p u χ hχ hc
  let w : PParabolic.FunctionSpaces.W10pFunction (univ : Set (PParabolic.Space n)) p.q :=
    PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness (hoU := hD) (D := univ) (subset_univ D) v
  have hvalue : v.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => χ x * z.val.snd x) := by
    filter_upwards [huval, z.property] with x hx hz
    rw [hvval]
    change χ x * u.toFun x = χ x * z.val.snd x
    rw [← hx, hz]
  have hgradient (i : Fin n) : (fun x => v.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => χ x * z.val.fst.val.snd x i + z.val.snd x * fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    filter_upwards [huval, hugrad, z.property] with x hv hg hz
    rw [hvgrad]
    change χ x * u.grad x i + u.toFun x * fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    have hgi : z.val.fst.val.snd x i = u.grad x i := congrArg (fun q : PParabolic.HilbertVec n => q i) hg
    rw [← hv, hz, ← hgi]
  have hwe : w.toFun =ᵐ[volume] D.indicator (fun x => χ x * z.val.snd x) := by
    simpa only [w, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness, PParabolic.FunctionSpaces.spatialMeasure,
      Measure.restrict_univ] using
      PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := univ) (hoU := hD) hvalue
  have hwg (i : Fin n) : (fun x => w.grad x i) =ᵐ[volume]
      D.indicator (fun x => χ x * z.val.fst.val.snd x i +
        z.val.snd x * fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    simpa only [w, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness, PParabolic.FunctionSpaces.spatialMeasure,
      Measure.restrict_univ] using
      PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := univ) (hoU := hD) (hgradient i)
  refine ⟨w, hwe, hwg, ?_, ?_, ?_⟩
  · intro m
    exact v.approx_support_subset m
  · apply (w.tendsto_approx).congr
    intro m
    simp only [PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_univ]
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hwe)
  · intro i
    apply (w.tendsto_approx_grad i).congr
    intro m
    simp only [PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_univ]
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (hwg i))

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Localize the original lift with one cutoff fixed on the support of the
source test. The localized lift is ordered on the whole lateral boundary and
is exactly F-k wherever the source cutoff is supported. -/
private theorem local_ordered_lift_for_cutoff {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ N) :
    ∃ η : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧
      HasCompactSupport η ∧ tsupport η ⊆ N ∧
      (∀ z, η z ∈ Icc 0 1) ∧
      (∀ z ∈ tsupport χ, η z = 1) ∧
      (∀ᶠ z in 𝓝ˢ (tsupport χ), η z = 1) ∧
      ∃ G : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
        HasCompactSupport G ∧
        (∀ z ∈ closure D ×ˢ Icc a b, G =ᶠ[𝓝 z] F.toFun) ∧
        ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b,
          (∀ z, F₀.toFun z = η z * (G z - k)) ∧
          (∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
          (∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
            F₀.toFun z = F.toFun z - k) ∧
          (∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
            F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) := by
  obtain ⟨η, hη, hcη, hsη, hη01, hηone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcχ hN hsχ
  obtain ⟨G, hG, hcG, hGeq⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  let F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b :=
    { toFun := fun z => η z * (G z-k)
      neighborhood := univ
      isOpen := isOpen_univ
      contains := subset_univ _
      smooth := (hη.mul (hG.sub contDiff_const)).contDiffOn }
  refine ⟨η, hη, hcη, hsη, hη01, ?_, hηone, G, hG, hcG, hGeq, F₀, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hηone.self_of_nhdsSet z hz
  · intro z
    rfl
  · intro t ht x hx
    have hGx : G (x,t) = F.toFun (x,t) :=
      (hGeq (x,t) ⟨frontier_subset_closure hx, ht⟩).self_of_nhds
    by_cases hzero : η (x,t) = 0
    · simp only [F₀, hzero, zero_mul, le_refl]
    · have hNxt : (x,t) ∈ N := hsη (subset_tsupport η hzero)
      have hbound := horder (x,t) hNxt hx ht
      change η (x,t) * (G (x,t)-k) ≤ 0
      rw [hGx]
      exact mul_nonpos_of_nonneg_of_nonpos (hη01 (x,t)).1 (sub_nonpos.mpr hbound)
  · intro z hz hzC
    change η z * (G z-k) = F.toFun z-k
    rw [hηone.self_of_nhdsSet z hz, one_mul, (hGeq z hzC).self_of_nhds]
  · intro z hz hzC
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hηone z hz), hGeq z hzC] with y hy hGy
    change η y * (G y-k) = F.toFun y-k
    rw [hy, one_mul, hGy]

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The ordered-lift graph retains the same value path. -/
private theorem ordered_positive_graph_path {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hb : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ∀ x ∈ frontier D, F.toFun (x,t.val) ≤ 0)
    (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F.toFun (x,t.val))) :
    ∃ zplus : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp zplus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        (zplus t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)) := by
  obtain ⟨zplus, _ℓ, hm, _hsm, hv, _hc, _hl, _C, _hC, _hbound⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_orderedLift_positivePart_graph_export hn hD hDb hab p F u hu hb L hL
  exact ⟨zplus, hm, hv⟩

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The localized lift retains its boundary order and its source germ on the
fixed cutoff support. -/
private theorem local_ordered_lift_exists {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ N) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b,
      (∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
        F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) := by
  obtain ⟨_η, _hη, _hcη, _hsη, _hη01, _hηone, _hηnear, _G, _hG, _hcG, _hGeq,
    F₀, _hF₀, hboundary, _hFvalue, hFnear⟩ :=
      local_ordered_lift_for_cutoff hDb F N hN k horder χ hcχ hsχ
  exact ⟨F₀, hboundary, hFnear⟩

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Local boundary order produces an ordered lift and a single positive-part
path equal to the original truncation on the fixed cutoff support. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_ordered_positive_graph {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ N) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b,
        (∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
        (∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
          F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) ∧
        ∃ L : PParabolic.FunctionSpaces.Evolution.HPath D a b,
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
            (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (fun x => F₀.toFun (x,t.val))) ∧
          ∃ zplus : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
            MemLp zplus p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
            (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
              (zplus t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)) := by
  classical
  let e := Wiener.Resolutivity.Dirichlet.local_ordered_lift_exists hDb F N hN k horder χ hcχ hsχ
  let F₀ := e.choose
  have hb₀ : ∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0 := e.choose_spec.1
  have hf₀ : ∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k) := e.choose_spec.2
  let eL := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb F₀
  let L := eL.choose
  have hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val)) := eL.choose_spec
  have hb' : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ∀ x ∈ frontier D, F₀.toFun (x,t.val) ≤ 0 := by
    intro t x hx
    exact hb₀ t.val t.property x hx
  have hp := Wiener.Resolutivity.Dirichlet.ordered_positive_graph_path hn hD hDb hab p F₀ u hu hb' L hL
  exact ⟨F₀, hb₀, hf₀, L, hL, hp⟩

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The cutoff of the same positive-part graph has the original source value
after zero extension, together with its product gradient and approximants. -/
private theorem source_local_cutoff_extension_slice {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b)
    (u zplus : PParabolic.MixedGraph p hD) (L : PParabolic.FunctionSpaces.ValueLp D)
    (hL : (L : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val)))
    (hzval : zplus.val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u + L))
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ)
    (hnear : ∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction (univ : Set (PParabolic.Space n)) p.q,
      (w.toFun =ᵐ[volume] D.indicator
        (fun x => χ (x,t.val) * max (u.val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[volume]
        D.indicator (fun x => χ (x,t.val) * zplus.val.fst.val.snd x i +
          zplus.val.snd x * fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x - D.indicator
        (fun y => χ (y,t.val) * max (u.val.snd y + F.toFun (y,t.val) - k) 0) x)
          p.q volume) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - D.indicator
          (fun y => χ (y,t.val) * zplus.val.fst.val.snd y i +
            zplus.val.snd y * fderiv ℝ (fun y => χ (y,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i)) x)
            p.q volume) atTop (𝓝 0)) := by
  let χt : PParabolic.Space n → ℝ := fun x => χ (x,t.val)
  have hχt : ContDiff ℝ (⊤ : ℕ∞) χt := hχ.comp (contDiff_id.prodMk contDiff_const)
  let K : Set (PParabolic.Space n) := (tsupport χ).image Prod.fst
  have hK : IsCompact K := hcχ.image continuous_fst
  have hsup : tsupport χt ⊆ K := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    have hnot : χ (x,t.val) ≠ 0 := by simpa only [Function.mem_support, χt] using hx
    exact ⟨(x,t.val), subset_tsupport χ hnot, rfl⟩
  have hct : HasCompactSupport χt := hK.of_isClosed_subset (isClosed_tsupport χt) hsup
  obtain ⟨w, hwval, hwgrad, hws, hwconv, hwgconv⟩ :=
    sourceGraph_cutoff_zeroExtension p hD zplus χt hχt hct
  have hzpoint : zplus.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x + F₀.toFun (x,t.val)) 0) := by
    have hpos := Lp.coeFn_posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u + L)
    have hadd := Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u) L
    filter_upwards [hpos, hadd, hL] with x hp ha hl
    rw [hzval, hp, ha]
    change max (u.val.snd x + L x) 0 = _
    rw [hl]
  have hcut : (fun x => χt x * zplus.val.snd x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => χ (x,t.val) * max (u.val.snd x + F.toFun (x,t.val) - k) 0) := by
    filter_upwards [hzpoint, ae_restrict_mem hD.measurableSet] with x hx hxD
    by_cases hzero : χ (x,t.val) = 0
    · simp [χt, hzero]
    · have hxs : (x,t.val) ∈ tsupport χ := subset_tsupport χ hzero
      have hxC : (x,t.val) ∈ closure D ×ˢ Icc a b := ⟨subset_closure hxD, t.property⟩
      have hloc := (hnear (x,t.val) hxs hxC).self_of_nhds
      dsimp only [χt]
      rw [hx, hloc]
      congr 2
      ring
  have hcutext : D.indicator (fun x => χt x * zplus.val.snd x) =ᵐ[volume]
      D.indicator (fun x => χ (x,t.val) * max (u.val.snd x + F.toFun (x,t.val) - k) 0) := by
    simpa only [PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_univ] using
      PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := univ) (hoU := hD) hcut
  refine ⟨w, hwval.trans hcutext, ?_, hws, ?_, ?_⟩
  · intro i
    simpa only [χt] using hwgrad i
  · apply hwconv.congr
    intro m
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hcutext)
  · intro i
    simpa only [χt] using hwgconv i

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory Wiener.SobolevTruncation
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Identify the gradient of a positive-part graph with the gradient of the
same original correction and smooth lift. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_positive_graph_gradient {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u q : PParabolic.MixedGraph p hD)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hq : (q.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x + g x) 0)) :
    (q.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => if 0 < u.val.snd x + g x then
        u.val.fst.val.snd x + PParabolic.FunctionSpaces.smoothSpatialGradient g x else 0) := by
  let us : PParabolic.Sobolev p hD := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD u
  let qs : PParabolic.Sobolev p hD := PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD q
  let gs : PParabolic.Sobolev p hD := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD g hg hgc
  let full : PParabolic.Sobolev p hD := us + gs
  have hgs := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD g hg hgc
  have hfv : (full.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => u.val.snd x + g x) := by
    filter_upwards [Lp.coeFn_add us.val.fst gs.val.fst, u.property, hgs.1] with x ha hu hx
    change (us.val.fst + gs.val.fst) x = _
    rw [ha, Pi.add_apply]
    change u.val.fst.val.fst x + gs.val.fst x = _
    rw [hu, hx]
  have hfg : (full.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => u.val.fst.val.snd x + PParabolic.FunctionSpaces.smoothSpatialGradient g x) := by
    filter_upwards [Lp.coeFn_add us.val.snd gs.val.snd, hgs.2] with x ha hgx
    change (us.val.snd + gs.val.snd) x = _
    rw [ha, Pi.add_apply]
    change u.val.fst.val.snd x + gs.val.snd x = _
    rw [hgx]
  have heq : qs = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass full := by
    apply PParabolic.Sobolev.value_injective p hD
    apply Lp.ext
    filter_upwards [q.property, hq, hfv,
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae full] with x hqv hq0 hfull hp
    change q.val.fst.val.fst x = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass full).val.fst x
    rw [hqv, hq0, hp, hfull]
  have hpgrad := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae full
  filter_upwards [hpgrad, hfv, hfg] with x hp hv hgrad
  have hqgrad : q.val.fst.val.snd x =
      (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass full).val.snd x := by
    have heq' := congrArg (fun v : PParabolic.Sobolev p hD => v.val.snd) heq
    exact congrFun (congrArg (fun v : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) =>
      (v : PParabolic.Space n → PParabolic.HilbertVec n)) heq') x
  rw [hqgrad, hp]
  simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq, hv, hgrad]

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- On the support of the fixed cutoff, the truncated graph gradient is the
cutoff product of the original correction-plus-lift gradient. -/
private theorem source_cutoff_gradient_identification {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (u q : PParabolic.MixedGraph p hD)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hq : (q.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x + g x) 0))
    (χ : PParabolic.Space n × ℝ → ℝ)
    (hnear : ∀ x ∈ D, (x,t.val) ∈ tsupport χ →
      g =ᶠ[𝓝 x] (fun y => F.toFun (y,t.val) - k)) :
    ∀ i : Fin n, (fun x => χ (x,t.val) * q.val.fst.val.snd x i +
      q.val.snd x * fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => χ (x,t.val) * (if k < u.val.snd x + F.toFun (x,t.val) then
        u.val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
        max (u.val.snd x + F.toFun (x,t.val) - k) 0 *
          fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  have hqg := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_positive_graph_gradient p hD u q g hg hgc hq
  intro i
  filter_upwards [hq, hqg, ae_restrict_mem hD.measurableSet] with x hv hgrad hxD
  by_cases hx : (x,t.val) ∈ tsupport χ
  · have hlocal := hnear x hxD hx
    have hgval : g x = F.toFun (x,t.val) - k := hlocal.self_of_nhds
    have hgd : fderiv ℝ g x = fderiv ℝ (fun y => F.toFun (y,t.val)) x := by
      rw [hlocal.fderiv_eq, fderiv_sub_const]
    have hgi : PParabolic.FunctionSpaces.smoothSpatialGradient g x i =
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      change fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rw [hgd]
    rw [hgrad, hv]
    rw [hgval]
    by_cases hp : k < u.val.snd x + F.toFun (x,t.val)
    · have hp' : 0 < u.val.snd x + (F.toFun (x,t.val)-k) := by linarith
      simp only [hp, hp', ↓reduceIte, PiLp.add_apply, hgi]
      congr 2; ring
    · have hp' : ¬ 0 < u.val.snd x + (F.toFun (x,t.val)-k) := by linarith
      simp only [hp, hp', ↓reduceIte, PiLp.zero_apply]
      congr 2; ring
  · have hzero : χ (x,t.val) = 0 := image_eq_zero_of_notMem_tsupport hx
    have hlocal : (fun y : PParabolic.Space n => χ (y,t.val)) =ᶠ[𝓝 x] (fun _ => 0) := by
      have hglob := notMem_tsupport_iff_eventuallyEq.mp hx
      exact hglob.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto x)
    have hd : fderiv ℝ (fun y : PParabolic.Space n => χ (y,t.val)) x = 0 := by
      simpa using hlocal.fderiv_eq.trans (fderiv_const_apply (x := x) (c := (0 : ℝ)))
    simp only [hzero, zero_mul, hd, zero_apply, mul_zero, add_zero]

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Zero extension of the fixed source cutoff with the original correction and
lift gradient, including convergence of the same supported approximants. -/
private theorem source_cutoff_extension_original_gradient {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (u q : PParabolic.MixedGraph p hD) (L : PParabolic.FunctionSpaces.ValueLp D)
    (hL : (L : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val)))
    (hqL : q.val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u + L))
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hq : (q.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x + g x) 0))
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ)
    (hnear : ∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k))
    (hgnear : ∀ x ∈ D, (x,t.val) ∈ tsupport χ →
      g =ᶠ[𝓝 x] (fun y => F.toFun (y,t.val) - k)) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction (univ : Set (PParabolic.Space n)) p.q,
      (w.toFun =ᵐ[volume] D.indicator
        (fun x => χ (x,t.val) * max (u.val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[volume]
        D.indicator (fun x => χ (x,t.val) * (if k < u.val.snd x + F.toFun (x,t.val) then
          u.val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
            max (u.val.snd x + F.toFun (x,t.val) - k) 0 *
              fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x - D.indicator
        (fun y => χ (y,t.val) * max (u.val.snd y + F.toFun (y,t.val) - k) 0) x)
          p.q volume) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - D.indicator
          (fun y => χ (y,t.val) * (if k < u.val.snd y + F.toFun (y,t.val) then
            u.val.fst.val.snd y i + fderiv ℝ (fun z => F.toFun (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
              max (u.val.snd y + F.toFun (y,t.val) - k) 0 *
                fderiv ℝ (fun z => χ (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i)) x)
                  p.q volume) atTop (𝓝 0)) := by
  obtain ⟨w, hwval, hwgrad, hws, hwconv, hwgconv⟩ :=
    source_local_cutoff_extension_slice p hD F F₀ k t u q L hL hqL χ hχ hcχ hnear
  have hgrad := source_cutoff_gradient_identification p hD F k t u q g hg hgc hq χ hgnear
  have hgradext (i : Fin n) :=
    PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := univ) (hoU := hD) (hgrad i)
  refine ⟨w, hwval, ?_, hws, hwconv, ?_⟩
  · intro i
    exact (hwgrad i).trans (by simpa only [PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_univ] using hgradext i)
  · intro i
    apply (hwgconv i).congr
    intro m
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (by
      simpa only [PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_univ] using hgradext i))

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Recover one smooth spatial lift representing the same graph value and
agreeing locally with the original lift at the fixed cutoff. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_lift_slice_source_data {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (u q : PParabolic.MixedGraph p hD) (L : PParabolic.FunctionSpaces.ValueLp D)
    (hL : (L : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val)))
    (hqL : q.val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u + L))
    (χ : PParabolic.Space n × ℝ → ℝ)
    (hnear : ∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) :
    ∃ g : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      ((q.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (u.val.snd x + g x) 0)) ∧
      (∀ x ∈ D, (x,t.val) ∈ tsupport χ →
        g =ᶠ[𝓝 x] (fun y => F.toFun (y,t.val) - k)) := by
  obtain ⟨G, hG, hcG, hGeq⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F₀
  let g : PParabolic.Space n → ℝ := fun x => G (x,t.val)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hG.comp (contDiff_id.prodMk contDiff_const)
  let K : Set (PParabolic.Space n) := (tsupport G).image Prod.fst
  have hK : IsCompact K := hcG.image continuous_fst
  have hsup : tsupport g ⊆ K := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    have hnot : G (x,t.val) ≠ 0 := by simpa only [Function.mem_support, g] using hx
    exact ⟨(x,t.val), subset_tsupport G hnot, rfl⟩
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hsup
  have hq : (q.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x + g x) 0) := by
    have hpos := Lp.coeFn_posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u + L)
    have hadd := Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u) L
    filter_upwards [hpos, hadd, hL, ae_restrict_mem hD.measurableSet] with x hp ha hl hxD
    have hgval : g x = F₀.toFun (x,t.val) :=
      (hGeq (x,t.val) ⟨subset_closure hxD,t.property⟩).self_of_nhds
    rw [hqL, hp, ha]
    change max (u.val.snd x + L x) 0 = _
    rw [hl, hgval]
  refine ⟨g, hg, hgc, hq, ?_⟩
  intro x hxD hxχ
  have hxC : (x,t.val) ∈ closure D ×ˢ Icc a b := ⟨subset_closure hxD,t.property⟩
  have hmap : Tendsto (fun y : PParabolic.Space n => (y,t.val)) (𝓝 x) (𝓝 (x,t.val)) :=
    (continuous_id.prodMk (continuous_const : Continuous (fun _ : PParabolic.Space n => t.val))).tendsto x
  exact ((hGeq (x,t.val) hxC).comp_tendsto hmap).trans
    ((hnear (x,t.val) hxχ hxC).comp_tendsto hmap)

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Zero extension of the fixed source cutoff with the original correction and
lift gradient, including convergence of the same supported approximants. -/
private theorem source_cutoff_extension_source_slice {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (u q : PParabolic.MixedGraph p hD) (L : PParabolic.FunctionSpaces.ValueLp D)
    (hL : (L : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val)))
    (hqL : q.val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u + L))
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ)
    (hnear : ∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction (univ : Set (PParabolic.Space n)) p.q,
      (w.toFun =ᵐ[volume] D.indicator
        (fun x => χ (x,t.val) * max (u.val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[volume]
        D.indicator (fun x => χ (x,t.val) * (if k < u.val.snd x + F.toFun (x,t.val) then
          u.val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
            max (u.val.snd x + F.toFun (x,t.val) - k) 0 *
              fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x - D.indicator
        (fun y => χ (y,t.val) * max (u.val.snd y + F.toFun (y,t.val) - k) 0) x)
          p.q volume) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - D.indicator
          (fun y => χ (y,t.val) * (if k < u.val.snd y + F.toFun (y,t.val) then
            u.val.fst.val.snd y i + fderiv ℝ (fun z => F.toFun (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
              max (u.val.snd y + F.toFun (y,t.val) - k) 0 *
                fderiv ℝ (fun z => χ (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i)) x)
                  p.q volume) atTop (𝓝 0)) := by
  obtain ⟨g, hg, hgc, hq, hgnear⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_lift_slice_source_data p hD hDb F F₀ k t u q L hL hqL χ hnear
  exact source_cutoff_extension_original_gradient p hD F F₀ k t u q L hL hqL
    g hg hgc hq χ hχ hcχ hnear hgnear

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The cutoff of the original boundary truncation has zero-trace slices and
a zero extension with the original solution gradient and smooth approximants. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_boundary_zeroExtension_slices {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ N) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
    ∃ w : PParabolic.FunctionSpaces.W10pFunction (univ : Set (PParabolic.Space n)) p.q,
      (w.toFun =ᵐ[volume] D.indicator
        (fun x => χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[volume]
        D.indicator (fun x => χ (x,t.val) * (if k < (u t).val.snd x + F.toFun (x,t.val) then
          (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
            max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 *
              fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x - D.indicator
        (fun y => χ (y,t.val) * max ((u t).val.snd y + F.toFun (y,t.val) - k) 0) x)
          p.q volume) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - D.indicator
          (fun y => χ (y,t.val) * (if k < (u t).val.snd y + F.toFun (y,t.val) then
            (u t).val.fst.val.snd y i + fderiv ℝ (fun z => F.toFun (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
              max ((u t).val.snd y + F.toFun (y,t.val) - k) 0 *
                fderiv ℝ (fun z => χ (z,t.val)) y (PParabolic.FunctionSpaces.Internal.basisVec i)) x)
                  p.q volume) atTop (𝓝 0)) := by
  classical
  let e := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_ordered_positive_graph hn hD hDb hab p F u hu N hN k horder χ hcχ hsχ
  let F₀ := e.choose
  have hnear : ∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k) := e.choose_spec.2.1
  let eL := e.choose_spec.2.2
  let L := eL.choose
  have hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val)) := eL.choose_spec.1
  let eqp := eL.choose_spec.2
  let q := eqp.choose
  have hq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t) := eqp.choose_spec.2
  intro t
  exact Wiener.Resolutivity.Dirichlet.source_cutoff_extension_source_slice p hD hDb F F₀ k
    (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (u t) (q t) (L.interior t)
    (hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq t) χ hχ hcχ hnear

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- The entropy slope ignores the negative part. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_positivePart (ε s : ℝ) :
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (max s 0) = PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε s := by
  simp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope, max_assoc, max_self]

/-- Chain-rule algebra for applying the slope to a positive-part gradient. -/
private theorem entropySlope_chain_mask (ε z A φ B : ℝ) :
    φ * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (max z 0) * (if 0 < z then A else 0)) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (max z 0) * B =
      φ * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) z * (if 0 < z then A else 0)) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε z * B := by
  rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_positivePart]
  by_cases hz : 0 < z
  · rw [max_eq_left hz.le]
  · simp only [hz, ↓reduceIte, mul_zero]

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Identifying a localized positive part and its gradient identifies the
entropy-test value and product gradient on the same cutoff support. -/
private theorem entropy_test_field_identification {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (ε k : ℝ) (z v A V f g φ : PParabolic.Space n → ℝ)
    (hv : v =ᵐ[volume.restrict D] (fun x => max (z x + g x) 0))
    (i : Fin n)
    (hVi : V =ᵐ[volume.restrict D] (fun x => if 0 < z x + g x then
      A x + fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0))
    (hnear : ∀ x ∈ D, x ∈ tsupport φ → g =ᶠ[𝓝 x] (fun y => f y-k)) :
    ((fun x => φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x)) =ᵐ[volume.restrict D]
      (fun x => φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (z x + f x-k))) ∧
    ((fun x => φ x * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (v x) * V x) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =ᵐ[volume.restrict D]
      (fun x => φ x * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (z x + f x-k) *
          (if k < z x + f x then A x + fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (z x + f x-k) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
  constructor
  · filter_upwards [hv, ae_restrict_mem hD.measurableSet] with x hx hxD
    by_cases hs : x ∈ tsupport φ
    · have hg := (hnear x hxD hs).self_of_nhds
      rw [hx, hg]
      have he : z x + (f x-k) = z x + f x-k := by ring
      rw [he, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_positivePart]
    · rw [image_eq_zero_of_notMem_tsupport hs]
      simp only [zero_mul]
  · filter_upwards [hv, hVi, ae_restrict_mem hD.measurableSet] with x hx hgx hxD
    by_cases hs : x ∈ tsupport φ
    · have he := hnear x hxD hs
      have hg : g x = f x-k := he.self_of_nhds
      have hgd : fderiv ℝ g x = fderiv ℝ f x := by rw [he.fderiv_eq, fderiv_sub_const]
      rw [hx, hgx, hg, hgd]
      have heq : z x + (f x-k) = z x + f x-k := by ring
      rw [heq]
      have hcmp : (0 < z x + f x-k) ↔ k < z x + f x := by constructor <;> intro h <;> linarith
      simpa only [hcmp] using entropySlope_chain_mask ε (z x+f x-k)
        (A x + fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) (φ x) (fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))
    · have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hs
      have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hs
      simp only [hzero, zero_mul, hd, zero_apply, mul_zero, add_zero]

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The literal entropy slope applied to a zero-trace function, with a fixed
smooth cutoff, has zero trace and the chain and product gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_test_zeroTrace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      w.toFun = (fun x => φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u.toFun x)) ∧
      w.grad = (fun x i => φ x * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u.toFun x) * u.grad x i) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u.toFun x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x -
        φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u.toFun x)) p.q (volume.restrict D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
          (φ x * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u.toFun x) * u.grad x i) +
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u.toFun x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))
          p.q (volume.restrict D)) atTop (𝓝 0) := by
  have h := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_lipschitz hε
  obtain ⟨v, hv, hvg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_comp_lipschitz D hD hDb p u
    (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (Real.toNNReal (1 / ε)) h.1 h.2
  obtain ⟨w, hw, hwg⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_mul_smooth p v φ hφ hcφ
  have hw' : w.toFun = (fun x => φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u.toFun x)) := by rw [hw, hv]
  have hwg' : w.grad = (fun x i => φ x *
      (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u.toFun x) * u.grad x i) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u.toFun x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by rw [hwg, hv, hvg]
  refine ⟨w, hw', hwg', w.approx_support_subset, ?_, ?_⟩
  · simpa only [hw'] using w.tendsto_approx
  · intro i
    simpa only [hwg'] using w.tendsto_approx_grad i

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Every smooth entropy approximation yields a genuine zero-trace test with
its chain and product gradient, for the same spatial cutoff. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_smooth_entropy_test {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      w.toFun = (fun x => φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (u.toFun x)) ∧
      w.grad = (fun x i => φ x * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (u.toFun x) * u.grad x i) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (u.toFun x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x -
        φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (u.toFun x)) p.q (volume.restrict D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
          (φ x * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (u.toFun x) * u.grad x i) +
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (u.toFun x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))
          p.q (volume.restrict D)) atTop (𝓝 0) := by
  have h := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ
  obtain ⟨v, hv, hvg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_comp_smooth p u h.1 (h.2.2.1 0 le_rfl)
    h.2.2.2.1
  obtain ⟨w, hw, hwg⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_mul_smooth p v φ hφ hcφ
  have hw' : w.toFun = (fun x => φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (u.toFun x)) := by
    rw [hw, hv]
  have hwg' : w.grad = (fun x i => φ x *
      (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) (u.toFun x) * u.grad x i) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (u.toFun x) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    rw [hwg, hv, hvg]
  refine ⟨w, hw', hwg', w.approx_support_subset, ?_, ?_⟩
  · simpa only [hw'] using w.tendsto_approx
  · intro i
    simpa only [hwg'] using w.tendsto_approx_grad i

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The fixed entropy test on a localized positive-part graph has the source
value and the source chain and product gradient. -/
private theorem source_entropy_test_slice {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (u q : PParabolic.MixedGraph p hD) (f g : PParabolic.Space n → ℝ) (k : ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hq : (q.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x + g x) 0))
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hnear : ∀ x ∈ D, x ∈ tsupport φ → g =ᶠ[𝓝 x] (fun y => f y - k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (w.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u.val.snd x + f x - k))) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => φ x * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u.val.snd x + f x - k) *
          (if k < u.val.snd x + f x then
            u.val.fst.val.snd x i + fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u.val.snd x + f x - k) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x - w.toFun x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - w.grad x i)
          p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  obtain ⟨v, hv, hvg⟩ := q.val.fst.property
  obtain ⟨w, hw, hwg, hws, _hwconv, _hwgconv⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_test_zeroTrace p hD hDb v φ hφ hcφ hε
  have hqg := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_positive_graph_gradient p hD u q g hg hgc hq
  have hvalue : w.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => φ x * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u.val.snd x + f x - k)) := by
    filter_upwards [hv, q.property, hq, ae_restrict_mem hD.measurableSet] with x hval hqv hq0 hxD
    rw [hw]
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · have hgval : g x = f x - k := (hnear x hxD hx).self_of_nhds
      have hvl : v.toFun x = max (u.val.snd x + f x-k) 0 := by
        calc
          v.toFun x = q.val.fst.val.fst x := hval.symm
          _ = q.val.snd x := hqv
          _ = max (u.val.snd x + g x) 0 := hq0
          _ = max (u.val.snd x + f x-k) 0 := by rw [hgval]; congr 1; ring
      rw [hvl, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_positivePart]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [zero_mul]
  have hvraw : v.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x + g x) 0) := by
    have hqv : (q.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q.val.snd := q.property
    exact hv.symm.trans (hqv.trans hq)
  have hvgrad (i : Fin n) : (fun x => v.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => if 0 < u.val.snd x + g x then
        u.val.fst.val.snd x i + fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) := by
    filter_upwards [hvg, hqg] with x hvgx hqx
    have he : v.grad x i = q.val.fst.val.snd x i :=
      (congrArg (fun z : PParabolic.HilbertVec n => z i) hvgx).symm
    rw [he, hqx]
    by_cases hx : 0 < u.val.snd x + g x
    · simp only [hx, ↓reduceIte, PiLp.add_apply]
      change _ + fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
      rfl
    · simp only [hx, ↓reduceIte, PiLp.zero_apply]
  have hgradient (i : Fin n) : (fun x => w.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => φ x * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u.val.snd x + f x - k) *
        (if k < u.val.snd x + f x then u.val.fst.val.snd x i + fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u.val.snd x + f x - k) * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    have hf := entropy_test_field_identification hD ε k (fun x => u.val.snd x)
      v.toFun (fun x => u.val.fst.val.snd x i) (fun x => v.grad x i) f g φ
      hvraw i (hvgrad i) hnear
    filter_upwards [hf.2] with x hx
    rw [hwg]
    exact hx
  exact ⟨w, hvalue, hgradient, hws, w.tendsto_approx, w.tendsto_approx_grad⟩

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The source entropy test has zero trace on each source slice, with the
original correction and lift gradient and the same smooth cutoff. -/
private theorem source_local_entropy_test_slices {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (w.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k))) ∧
      (∀ i : Fin n, (fun x => w.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((u t).val.snd x + F.toFun (x,t.val)-k) *
          (if k < (u t).val.snd x + F.toFun (x,t.val) then
            (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k) *
            fderiv ℝ (fun y => φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ m, tsupport (w.approx m) ⊆ D) ∧
      Tendsto (fun m => eLpNorm (fun x => w.approx m x - w.toFun x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun m => eLpNorm (fun x =>
        fderiv ℝ (w.approx m) x (PParabolic.FunctionSpaces.Internal.basisVec i) - w.grad x i)
          p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  classical
  let e := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_ordered_positive_graph hn hD hDb hab p F u hu N hN k horder φ hcφ hsφ
  let F₀ := e.choose
  have hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k) := e.choose_spec.2.1
  let eL := e.choose_spec.2.2
  let L := eL.choose
  have hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val)) := eL.choose_spec.1
  let eqp := eL.choose_spec.2
  let q := eqp.choose
  have hq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t) := eqp.choose_spec.2
  intro t
  obtain ⟨g, hg, hgc, hqg, hgnear⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_lift_slice_source_data p hD hDb F F₀ k
    (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (u t) (q t) (L.interior t)
    (hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq t) φ hnear
  let φt : PParabolic.Space n → ℝ := fun x => φ (x,t.val)
  have hφt : ContDiff ℝ (⊤ : ℕ∞) φt := hφ.comp (contDiff_id.prodMk contDiff_const)
  let K : Set (PParabolic.Space n) := (tsupport φ).image Prod.fst
  have hK : IsCompact K := hcφ.image continuous_fst
  have hsup : tsupport φt ⊆ K := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    have hnot : φ (x,t.val) ≠ 0 := by simpa only [Function.mem_support, φt] using hx
    exact ⟨(x,t.val), subset_tsupport φ hnot, rfl⟩
  have hct : HasCompactSupport φt := hK.of_isClosed_subset (isClosed_tsupport φt) hsup
  have hmap (x : PParabolic.Space n) : Tendsto (fun y : PParabolic.Space n => (y,t.val)) (𝓝 x) (𝓝 (x,t.val)) :=
    (continuous_id.prodMk (continuous_const : Continuous (fun _ : PParabolic.Space n => t.val))).tendsto x
  have hsupport : ∀ x ∈ tsupport φt, (x,t.val) ∈ tsupport φ := by
    intro x hx
    by_contra hnot
    have hzero := (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto (hmap x)
    have hnot' : x ∉ tsupport φt := notMem_tsupport_iff_eventuallyEq.mpr hzero
    exact hnot' hx
  have hlocal : ∀ x ∈ D, x ∈ tsupport φt →
      g =ᶠ[𝓝 x] (fun y => F.toFun (y,t.val)-k) := by
    intro x hxD hxφ
    exact hgnear x hxD (hsupport x hxφ)
  simpa only [φt] using source_entropy_test_slice p hD hDb (u t) (q t)
    (fun x => F.toFun (x,t.val)) g k hg hgc hqg φt hφt hct hlocal hε

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- The literal entropy slope is the difference of two positive parts. -/
private theorem entropySlope_eq_positivePart_difference {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε s = (max s 0 - max (s-ε) 0) / ε := by
  symm
  change (max s 0 - max (s-ε) 0) / ε = min (max s 0 / ε) 1
  rcases le_total s 0 with hs | hs
  · simp [max_eq_right hs, max_eq_right (show s-ε ≤ 0 by linarith)]
  · rcases le_total s ε with hse | hes
    · rw [max_eq_left hs, max_eq_right (show s-ε ≤ 0 by linarith), sub_zero,
        min_eq_left ((div_le_one hε).2 hse)]
    · rw [max_eq_left hs, max_eq_left (show 0 ≤ s-ε by linarith),
        min_eq_right ((one_le_div hε).2 hes)]
      field_simp [ne_of_gt hε]
      linarith

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Unpack the actual almost-everywhere value of the ordered positive graph. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_positive_graph_value_ae {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (u q : PParabolic.MixedGraph p hD) (L : PParabolic.FunctionSpaces.ValueLp D)
    (hL : (L : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F.toFun (x,t.val)))
    (hq : q.val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u + L)) :
    (q.val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x + F.toFun (x,t.val)) 0) := by
  have hp := Lp.coeFn_posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u + L)
  have ha := Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u) L
  filter_upwards [hp, ha, hL] with x hp' ha' hl
  rw [hq, hp', ha']
  change max (u.val.snd x + L x) 0 = _
  rw [hl]

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceLinearGraphNAG {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceLinearGraphNS {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

/-- Linear combinations of source graph paths retain the source topology and
Bochner Lp membership. -/
private theorem sourceGraph_memLp_scaled_sub {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q₀ q₁ : α → PParabolic.MixedGraph p hD) (hq₀ : MemLp q₀ p.q μ)
    (hq₁ : MemLp q₁ p.q μ) (c : ℝ) :
    MemLp (fun t => c • (q₀ t - q₁ t)) p.q μ := by
  let P : α → PParabolic.MixedGraph p hD := fun t => c • (q₀ t-q₁ t)
  have hpc : Continuous (fun v : PParabolic.MixedGraph p hD × PParabolic.MixedGraph p hD =>
      c • (v.1-v.2)) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun v : PParabolic.MixedGraph p hD × PParabolic.MixedGraph p hD =>
      c • (v.1.val-v.2.val))
    exact ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).const_smul c
  have hPsm : AEStronglyMeasurable P μ := by
    have hp := hpc.comp_aestronglyMeasurable (hq₀.aestronglyMeasurable.prodMk hq₁.aestronglyMeasurable)
    simpa only [P, Function.comp_def] using hp
  have hcmp : MemLp (fun t => ‖c‖ * (‖q₀ t‖ + ‖q₁ t‖)) p.q μ :=
    (hq₀.norm.add hq₁.norm).const_mul ‖c‖
  have hbound : ∀ᵐ t ∂μ, ‖P t‖ ≤ ‖‖c‖ * (‖q₀ t‖ + ‖q₁ t‖)‖ := by
    filter_upwards with t
    have ht : ‖P t‖ ≤ ‖c‖ * (‖q₀ t‖ + ‖q₁ t‖) := by
      change ‖c • ((q₀ t).val - (q₁ t).val)‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    simpa only [Real.norm_eq_abs] using ht.trans (le_abs_self _)
  exact (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    ((eLpNorm_mono_ae hPsm hbound).trans_lt hcmp.eLpNorm_lt_top)

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceEntropyGraphNormedAddCommGroup {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceEntropyGraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD

/-- The literal entropy slope of an ordered lift is one strongly measurable
Lp path in the zero-trace source graph, chosen before the time variable. -/
private theorem ordered_entropy_graph_path {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ∀ x ∈ frontier D, F.toFun (x,t.val) ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      AEStronglyMeasurable P (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ((P t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val))) := by
  let F₁ : PParabolic.Existence.Replacement.SmoothLifting D a b :=
    { toFun := fun z => F.toFun z - ε
      neighborhood := F.neighborhood
      isOpen := F.isOpen
      contains := F.contains
      smooth := F.smooth.sub contDiffOn_const }
  have hb₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ∀ x ∈ frontier D, F₁.toFun (x,t.val) ≤ 0 := by
    intro t x hx
    change F.toFun (x,t.val) - ε ≤ 0
    linarith [hboundary t x hx]
  classical
  let eL₀ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb F
  let L₀ := eL₀.choose
  have hL₀ := eL₀.choose_spec
  let eL₁ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb F₁
  let L₁ := eL₁.choose
  have hL₁ := eL₁.choose_spec
  let e₀ := ordered_positive_graph_path hn hD hDb hab p F u hu hboundary L₀ hL₀
  let q₀ := e₀.choose
  have hq₀ := e₀.choose_spec.1
  have hv₀ := e₀.choose_spec.2
  let e₁ := ordered_positive_graph_path hn hD hDb hab p F₁ u hu hb₁ L₁ hL₁
  let q₁ := e₁.choose
  have hq₁ := e₁.choose_spec.1
  have hv₁ := e₁.choose_spec.2
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD :=
    fun t => ε⁻¹ • (q₀ t - q₁ t)
  have hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    sourceGraph_memLp_scaled_sub (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p hD q₀ q₁ hq₀ hq₁ ε⁻¹
  refine ⟨P, hP, hP.aestronglyMeasurable, ?_⟩
  intro t
  have h0 := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_positive_graph_value_ae p hD F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    (u t) (q₀ t) (L₀.interior t) (hL₀ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hv₀ t)
  have h1 := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_positive_graph_value_ae p hD F₁ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    (u t) (q₁ t) (L₁.interior t) (hL₁ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hv₁ t)
  have hsm := Lp.coeFn_smul ε⁻¹ ((q₀ t).val.snd - (q₁ t).val.snd)
  have hsub := Lp.coeFn_sub (q₀ t).val.snd (q₁ t).val.snd
  filter_upwards [h0, h1, hsm, hsub] with x hx0 hx1 hxs hxd
  change (ε⁻¹ • ((q₀ t).val.snd - (q₁ t).val.snd) : PParabolic.FunctionSpaces.ValueLp D) x = _
  rw [hxs, Pi.smul_apply, hxd, Pi.sub_apply, hx0, hx1]
  change ε⁻¹ * (max ((u t).val.snd x + F.toFun (x,t.val)) 0 -
    max ((u t).val.snd x + (F.toFun (x,t.val)-ε)) 0) = _
  rw [entropySlope_eq_positivePart_difference hε]
  have heq : (u t).val.snd x + (F.toFun (x,t.val)-ε) =
      (u t).val.snd x + F.toFun (x,t.val)-ε := by ring
  rw [heq, div_eq_mul_inv, mul_comm]

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Local boundary order gives one zero-trace entropy graph path, identified
with the original source slope on the fixed cutoff support. -/
private theorem source_local_entropy_graph_path {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (φ : PParabolic.Space n × ℝ → ℝ) (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b,
      (∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
        F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) ∧
      ∃ P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
        MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        AEStronglyMeasurable P (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ((P t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F₀.toFun (x,t.val)))) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          (fun x => φ (x,t.val) * (P t).val.snd x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) := by
  classical
  let e := local_ordered_lift_exists hDb F N hN k horder φ hcφ hsφ
  let F₀ := e.choose
  have hb : ∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0 := e.choose_spec.1
  have hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y-k) := e.choose_spec.2
  have hb' : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ∀ x ∈ frontier D, F₀.toFun (x,t.val) ≤ 0 := by
    intro t x hx
    exact hb t.val t.property x hx
  let eP := ordered_entropy_graph_path hn hD hDb hab p F₀ u hu hb' hε
  let P := eP.choose
  have hmem := eP.choose_spec.1
  have hmeas := eP.choose_spec.2.1
  have hval := eP.choose_spec.2.2
  refine ⟨F₀, hb, hnear, P, hmem, hmeas, hval, ?_⟩
  intro t
  filter_upwards [hval t, ae_restrict_mem hD.measurableSet] with x hx hxD
  by_cases hzero : φ (x,t.val) = 0
  · simp only [hzero, zero_mul]
  · have hsup : (x,t.val) ∈ tsupport φ := subset_tsupport φ hzero
    have hxC : (x,t.val) ∈ closure D ×ˢ Icc a b :=
      ⟨subset_closure hxD, ⟨t.property.1.le,t.property.2.le⟩⟩
    have hsource := (hnear (x,t.val) hsup hxC).self_of_nhds
    rw [hx, hsource]
    congr 2
    ring

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The primitives of the smooth slopes converge to the source primitive for
all positive smoothing parameters, with the source value fixed. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_primitive_approximation {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    (∀ δ : ℝ, 0 < δ →
      |(∫ r in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
        (∫ r in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)| ≤ (4 * δ / ε) * |s|) ∧
    Tendsto (fun δ : ℝ => ∫ r in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ r in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)) := by
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      |(∫ r in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
        (∫ r in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)| ≤ (4 * δ / ε) * |s| := by
    have ha : IntervalIntegrable (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ) volume 0 s :=
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).1.continuous.intervalIntegrable 0 s
    have hb : IntervalIntegrable (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) volume 0 s :=
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_lipschitz hε).1.continuous.intervalIntegrable 0 s
    rw [← intervalIntegral.integral_sub ha hb]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := s) (C := 4 * δ / ε)
      (f := fun r : ℝ => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)
      (fun r _ => by
        simpa only [Real.norm_eq_abs, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope] using
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.2.2.2 r)
    simpa only [Real.norm_eq_abs, sub_zero] using hnorm
  constructor
  · exact hbound
  · have hlim : Tendsto (fun δ : ℝ => (4 * δ / ε) * |s|)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ => (4 * δ / ε) * |s|) := by fun_prop
      simpa only [mul_zero, zero_div, zero_mul] using
        ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    have hb : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
        ‖(∫ r in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) -
          (∫ r in (0 : ℝ)..s, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)‖ ≤ (4 * δ / ε) * |s| := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      simpa only [Real.norm_eq_abs] using hbound δ hδ
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    exact squeeze_zero' (Eventually.of_forall fun δ => norm_nonneg _) hb hlim

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Local boundary order gives one zero-trace entropy graph path, identified
with the original source slope on the fixed cutoff support. -/
private theorem source_local_entropy_graph_family {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (φ : PParabolic.Space n × ℝ → ℝ) (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N)
    :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b,
      (∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
        F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
        MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        AEStronglyMeasurable P (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ((P t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F₀.toFun (x,t.val)))) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          (fun x => φ (x,t.val) * (P t).val.snd x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) := by
  classical
  let e := local_ordered_lift_exists hDb F N hN k horder φ hcφ hsφ
  let F₀ := e.choose
  have hb : ∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0 := e.choose_spec.1
  have hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y-k) := e.choose_spec.2
  have hb' : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ∀ x ∈ frontier D, F₀.toFun (x,t.val) ≤ 0 := by
    intro t x hx
    exact hb t.val t.property x hx
  refine ⟨F₀, hb, hnear, ?_⟩
  intro ε hε
  let eP := ordered_entropy_graph_path hn hD hDb hab p F₀ u hu hb' hε
  let P := eP.choose
  have hmem := eP.choose_spec.1
  have hmeas := eP.choose_spec.2.1
  have hval := eP.choose_spec.2.2
  refine ⟨P, hmem, hmeas, hval, ?_⟩
  intro t
  filter_upwards [hval t, ae_restrict_mem hD.measurableSet] with x hx hxD
  by_cases hzero : φ (x,t.val) = 0
  · simp only [hzero, zero_mul]
  · have hsup : (x,t.val) ∈ tsupport φ := subset_tsupport φ hzero
    have hxC : (x,t.val) ∈ closure D ×ˢ Icc a b :=
      ⟨subset_closure hxD, ⟨t.property.1.le,t.property.2.le⟩⟩
    have hsource := (hnear (x,t.val) hsup hxC).self_of_nhds
    rw [hx, hsource]
    congr 2
    ring

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A continuous source L2 path has a uniform positive-part L2 bound. -/
private theorem positive_part_hpath_uniform_bound {n : ℕ} {D : Set (PParabolic.Space n)}
    {a b : ℝ} (Z : PParabolic.FunctionSpaces.Evolution.HPath D a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ‖Lp.posPart (Z t)‖ ≤ C := by
  have hcont : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b => ‖Lp.posPart (Z t)‖) :=
    (Lp.continuous_posPart.comp Z.continuous).norm
  have hcompact : IsCompact ((fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b => ‖Lp.posPart (Z t)‖) '' univ) :=
    isCompact_univ.image hcont
  obtain ⟨C, hC⟩ := hcompact.bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t
  exact (hC ⟨t, mem_univ _, rfl⟩).trans (le_max_left _ _)

/-- The same positive-part graph witness inherits the H-path bound almost
 everywhere in time. -/
private theorem positive_part_graph_uniform_bound {n : ℕ} {D : Set (PParabolic.Space n)}
    {a b : ℝ} (p : PParabolic.Exponent) (hD : IsOpen D) (Z : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) = Lp.posPart (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t)‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := positive_part_hpath_uniform_bound Z
  refine ⟨C, hC, ?_⟩
  filter_upwards [hshared] with t ht
  rw [ht]
  exact hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A bounded spatial multiplier of the same positive graph path, extended
by zero, has a uniform L2 bound. -/
private theorem positive_graph_cutoff_zero_extension_L2_bound
    {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ} (p : PParabolic.Exponent)
    (hD : IsOpen D) (Z : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) = Lp.posPart (Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : Continuous χ) (hcχ : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      MemLp (D.indicator (fun x => χ (x,t.val) * (q t).val.snd x)) 2 volume ∧
      (eLpNorm (D.indicator (fun x => χ (x,t.val) * (q t).val.snd x)) 2 volume).toReal ≤ C := by
  obtain ⟨B, hB⟩ := (hcχ.isCompact_range hχ).isBounded.exists_norm_le
  let K := max B 0
  have hK : 0 ≤ K := le_max_right _ _
  have hbound (x : PParabolic.Space n) (t : ℝ) : ‖χ (x,t)‖ ≤ K :=
    (hB (χ (x,t)) (mem_range_self (x,t))).trans (le_max_left _ _)
  obtain ⟨M, hM, hq⟩ := positive_part_graph_uniform_bound p hD Z q hshared
  refine ⟨K*M, mul_nonneg hK hM, ?_⟩
  filter_upwards [hq] with t ht
  let f : PParabolic.Space n → ℝ := fun x => (q t).val.snd x
  let c : PParabolic.Space n → ℝ := fun x => χ (x,t.val)
  have hf : MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D) := Lp.memLp (q t).val.snd
  have hc : MemLp c ∞ (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_top_of_bound
    ((hχ.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) K
      (Eventually.of_forall fun x => hbound x t.val)
  let : ENNReal.HolderTriple ∞ 2 2 := (ENNReal.holderTriple_iff ∞ 2 2).2 (by simp)
  have hcf : MemLp (fun x => c x * f x) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    change MemLp (c * f) 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    exact hc.mul hf
  have hglobal : MemLp (D.indicator (fun x => c x * f x)) 2 volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2 hcf
  refine ⟨hglobal, ?_⟩
  have hmono : eLpNorm (fun x => c x * f x) 2 (PParabolic.FunctionSpaces.spatialMeasure D) ≤
      eLpNorm (fun x => K * ‖f x‖) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply eLpNorm_mono_ae_real hcf.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound x t.val) (norm_nonneg _)
  have hbig : MemLp (fun x => K * ‖f x‖) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    change MemLp (K • (fun x => ‖f x‖)) 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    exact hf.norm.const_smul K
  calc
    (eLpNorm (D.indicator (fun x => c x * f x)) 2 volume).toReal =
      (eLpNorm (fun x => c x * f x) 2 (PParabolic.FunctionSpaces.spatialMeasure D)).toReal := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet.nullMeasurableSet]
    _ ≤ (eLpNorm (fun x => K * ‖f x‖) 2 (PParabolic.FunctionSpaces.spatialMeasure D)).toReal :=
      ENNReal.toReal_mono hbig.eLpNorm_ne_top hmono
    _ = K * ‖(q t).val.snd‖ := by
      rw [show (fun x => K * ‖f x‖) = K • (fun x => ‖f x‖) by funext x; simp only [Pi.smul_apply, smul_eq_mul],
        eLpNorm_const_smul, ENNReal.toReal_mul, eLpNorm_norm f hf.aestronglyMeasurable, ← Lp.norm_def]
      simp [Real.norm_eq_abs, abs_of_nonneg hK]
    _ ≤ K * M := mul_le_mul_of_nonneg_left ht hK

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The fixed localized graph truncation agrees with the original source
truncation after multiplying by the fixed cutoff and extending by zero. -/
private theorem positive_graph_source_cutoff_ae {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (u q : PParabolic.MixedGraph p hD) (L : PParabolic.FunctionSpaces.ValueLp D)
    (hL : (L : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val)))
    (hq : q.val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u + L))
    (χ : PParabolic.Space n × ℝ → ℝ)
    (hnear : ∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) :
    D.indicator (fun x => χ (x,t.val) * q.val.snd x) =ᵐ[volume]
      D.indicator (fun x => χ (x,t.val) * max (u.val.snd x + F.toFun (x,t.val) - k) 0) := by
  have hzpoint : q.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (u.val.snd x + F₀.toFun (x,t.val)) 0) := by
    have hpos := Lp.coeFn_posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u + L)
    have hadd := Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD u) L
    filter_upwards [hpos, hadd, hL] with x hp ha hl
    rw [hq, hp, ha]
    change max (u.val.snd x + L x) 0 = _
    rw [hl]
  have hcut : (fun x => χ (x,t.val) * q.val.snd x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => χ (x,t.val) * max (u.val.snd x + F.toFun (x,t.val) - k) 0) := by
    filter_upwards [hzpoint, ae_restrict_mem hD.measurableSet] with x hx hxD
    by_cases hzero : χ (x,t.val) = 0
    · simp [hzero]
    · have hxs : (x,t.val) ∈ tsupport χ := subset_tsupport χ hzero
      have hxC : (x,t.val) ∈ closure D ×ˢ Icc a b := ⟨subset_closure hxD, t.property⟩
      have hloc := (hnear (x,t.val) hxs hxC).self_of_nhds
      rw [hx, hloc]
      congr 2
      ring
  simpa only [PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_univ] using
    PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := univ) (hoU := hD) hcut

/-- The original localized boundary truncation has an L-infinity-in-time L2
bound after multiplication by the fixed cutoff and extension by zero. -/
private theorem source_cutoff_zero_extension_uniform_L2
    {n : ℕ} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] U.interior)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ N) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b,
      (∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
        F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) ∧
      ∃ L : PParabolic.FunctionSpaces.Evolution.HPath D a b,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
          (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val))) ∧
        ∃ q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
          MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
            MemLp (D.indicator (fun x => χ (x,t.val) *
              max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume ∧
            (eLpNorm (D.indicator (fun x => χ (x,t.val) *
              max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume).toReal ≤ C := by
  classical
  let e := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_ordered_positive_graph hn hD hDb hab p F u hu N hN k horder χ hcχ hsχ
  let F₀ := e.choose
  have hb : ∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0 := e.choose_spec.1
  have hnear : ∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k) := e.choose_spec.2.1
  let eL := e.choose_spec.2.2
  let L := eL.choose
  have hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val)) := eL.choose_spec.1
  let eqp := eL.choose_spec.2
  let q := eqp.choose
  have hqmem : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := eqp.choose_spec.1
  have hq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t) := eqp.choose_spec.2
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t) = Lp.posPart ((U+L) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [hUrep] with t ht
    change (q t).val.snd = Lp.posPart (U.interior t + L.interior t)
    exact (hq t).trans (congrArg Lp.posPart (congrArg (fun z => z + L.interior t) ht))
  obtain ⟨C, hC, hbound⟩ := positive_graph_cutoff_zero_extension_L2_bound p hD (U+L) q hshared χ hχ.continuous hcχ
  refine ⟨F₀, hb, hnear, L, hL, q, hqmem, hq, C, hC, ?_⟩
  filter_upwards [hbound] with t ht
  have heq := positive_graph_source_cutoff_ae p hD F F₀ k
    (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (u t) (q t) (L.interior t)
    (hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq t) χ hnear
  exact ⟨ht.1.ae_eq heq, (eLpNorm_congr_ae heq).symm ▸ ht.2⟩

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- The original graph-valued path has jointly measurable value and gradient
representatives, with its own sections and no choice of new spatial objects. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_joint_value_gradient {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃ (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
      (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n),
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.fst.val.snd) := by
  let V : PParabolic.MixedGraph p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (WithLp.fstL p.q ℝ _ _).comp ((PParabolic.FunctionSpaces.Internal.sobolevGraph p hD).subtypeL.comp
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD))
  let W : PParabolic.MixedGraph p hD →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (WithLp.sndL p.q ℝ _ _).comp ((PParabolic.FunctionSpaces.Internal.sobolevGraph p hD).subtypeL.comp
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD))
  have hv : MemLp (fun t => V (q t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := V.comp_memLp' hq
  have hg : MemLp (fun t => W (q t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := W.comp_memLp' hq
  obtain ⟨ev, _, hev⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hDb a b (E := ℝ) p
  obtain ⟨eg, _, heg⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hDb a b (E := PParabolic.HilbertVec n) p
  let v := ev.symm (hv.toLp (fun t => V (q t)))
  let G := eg.symm (hg.toLp (fun t => W (q t)))
  refine ⟨v, G, Lp.memLp v, Lp.memLp G, ?_, ?_⟩
  · filter_upwards [hev (hv.toLp (fun t => V (q t))), hv.coeFn_toLp] with t ht htv
    rw [htv] at ht
    filter_upwards [ht, (q t).property] with x hx hqv
    exact hx.symm.trans hqv
  · filter_upwards [heg (hg.toLp (fun t => W (q t))), hg.coeFn_toLp] with t ht htg
    rw [htg] at ht
    exact ht.symm

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The fixed smooth space-time cutoff preserves the joint value and product
spatial-gradient Lp fields of the original graph path. -/
private theorem source_graph_joint_cutoff_fields {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) :
    ∃ (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
      (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n),
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.fst.val.snd) ∧
      MemLp (fun z => χ (z.1,z.2.val) * v z) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
      ∀ i : Fin n, MemLp (fun z => χ (z.1,z.2.val) * G z i +
        v z * fderiv ℝ χ (z.1,z.2.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) p.q
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
  obtain ⟨v,G,hv,hG,hvsect,hGsect⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_joint_value_gradient p hD hDb a b q hq
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b
  let lift : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n × ℝ := fun z => (z.1,z.2.val)
  have hlift : Continuous lift := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let c : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun z => χ (lift z)
  have hc : MemLp c ∞ μ := by
    obtain ⟨C, hC⟩ := (hcχ.isCompact_range hχ.continuous).isBounded.exists_norm_le
    apply memLp_top_of_bound ((hχ.continuous.comp hlift).aestronglyMeasurable) C
    exact Eventually.of_forall fun z => hC (χ (lift z)) (mem_range_self (lift z))
  let : ENNReal.HolderTriple ∞ p.q p.q := (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hcv : MemLp (fun z => c z * v z) p.q μ := by
    change MemLp (c * v) p.q μ
    exact hc.mul hv
  refine ⟨v, G, hv, hG, hvsect, hGsect, hcv, ?_⟩
  intro i
  let d : PParabolic.Space n × ℝ → ℝ := fun z => fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hdcont : Continuous d := by
    exact (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdc : HasCompactSupport d := hcχ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hdm : MemLp (fun z => d (lift z)) ∞ μ := by
    obtain ⟨C, hC⟩ := (hdc.isCompact_range hdcont).isBounded.exists_norm_le
    apply memLp_top_of_bound ((hdcont.comp hlift).aestronglyMeasurable) C
    exact Eventually.of_forall fun z => hC (d (lift z)) (mem_range_self (lift z))
  have hGi : MemLp (fun z => G z i) p.q μ := hG.eval_piLp i
  have hfirst : MemLp (fun z => c z * G z i) p.q μ := by
    change MemLp (c * (fun z => G z i)) p.q μ
    exact hc.mul hGi
  have hsecond : MemLp (fun z => v z * d (lift z)) p.q μ := by
    have h : MemLp ((fun z => d (lift z)) * v) p.q μ := hdm.mul hv
    convert h using 1
    funext z
    change v z * d (lift z) = d (lift z) * v z
    ring
  exact hfirst.add hsecond

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The actual fixed space-time cutoff gives Bochner Lp value and gradient
profiles with the product-rule sections of the same graph path. -/
private theorem source_graph_cutoff_Lp_profiles {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) :
    ∃ (V : PParabolic.FunctionSpaces.Evolution.Time a b → Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (H : PParabolic.FunctionSpaces.Evolution.Time a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)),
      MemLp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp H p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => χ (x,t.val) * (q t).val.snd x) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
          H t x i = χ (x,t.val) * (q t).val.fst.val.snd x i +
            (q t).val.snd x * fderiv ℝ χ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
  obtain ⟨v,G,hv,hG,hvs,hGs,hcv,hgrad⟩ :=
    source_graph_joint_cutoff_fields p hD hDb a b q hq χ hχ hcχ
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun z => χ (z.1,z.2.val) * v z
  let g : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n := fun z => PParabolic.HilbertVec.ofVec
    (fun i => χ (z.1,z.2.val) * G z i + v z * fderiv ℝ χ (z.1,z.2.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0))
  have hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := hcv
  have hg : MemLp g p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := MemLp.of_eval_piLp hgrad
  obtain ⟨ev, hev, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hDb a b (E := ℝ) p
  obtain ⟨eg, heg, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hDb a b (E := PParabolic.HilbertVec n) p
  let V0 := ev (hf.toLp f)
  let H0 := eg (hg.toLp g)
  have hfsect : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => (hf.toLp f) (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hf.coeFn_toLp)
  have hgsect : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => (hg.toLp g) (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hg.coeFn_toLp)
  refine ⟨(fun t => V0 t), (fun t => H0 t), Lp.memLp V0, Lp.memLp H0, ?_, ?_⟩
  · filter_upwards [hev (hf.toLp f), hfsect, hvs] with t h1 h2 h3
    filter_upwards [h1, h2, h3] with x hx hy hz
    rw [hx, hy]
    change χ (x,t.val) * v (x,t) = _
    rw [hz]
  · filter_upwards [heg (hg.toLp g), hgsect, hvs, hGs] with t h1 h2 h3 h4
    filter_upwards [h1, h2, h3, h4] with x hx hy hvx hGx
    intro i
    have hv' : v (x,t) = (q t).val.snd x := hvx
    have hG' : G (x,t) = (q t).val.fst.val.snd x := hGx
    change H0 t x i = _
    rw [hx, hy]
    change χ (x,t.val) * G (x,t) i + v (x,t) *
      fderiv ℝ χ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
    rw [hv', hG']

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

private theorem cutoff_slice_derivative {n : ℕ} (χ : PParabolic.Space n × ℝ → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (t : ℝ) (x : PParabolic.Space n) (i : Fin n) :
    fderiv ℝ (fun y : PParabolic.Space n => χ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
      fderiv ℝ χ (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
  have hi : DifferentiableAt ℝ (fun y : PParabolic.Space n => (y,t)) x := by fun_prop
  have ho : DifferentiableAt ℝ χ (x,t) := hχ.differentiable (by norm_num) _
  have hc : fderiv ℝ (χ ∘ (fun y : PParabolic.Space n => (y,t))) x =
      (fderiv ℝ χ (x,t)).comp (fderiv ℝ (fun y : PParabolic.Space n => (y,t)) x) :=
    fderiv_comp x ho hi
  have hid : DifferentiableAt ℝ (fun y : PParabolic.Space n => y) x := by fun_prop
  have hconst : DifferentiableAt ℝ (fun _ : PParabolic.Space n => t) x := by fun_prop
  have hprod : fderiv ℝ (fun y : PParabolic.Space n => (y,t)) x =
      (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ) := by
    simpa using (DifferentiableAt.fderiv_prodMk hid hconst)
  change (fderiv ℝ (χ ∘ (fun y : PParabolic.Space n => (y,t))) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = _
  rw [hc, hprod]
  simp

/-- At each time the cutoff of the original zero-trace graph element remains
zero trace and has the actual product gradient. -/
private theorem source_graph_cutoff_zero_trace_slice {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (q : PParabolic.MixedGraph p hD)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (t : ℝ) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (w.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => χ (x,t) * q.val.snd x) ∧
      ∀ i : Fin n, (fun x => w.grad x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => χ (x,t) * q.val.fst.val.snd x i +
          q.val.snd x * fderiv ℝ χ (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) := by
  let χt : PParabolic.Space n → ℝ := fun x => χ (x,t)
  have hχt : ContDiff ℝ (⊤ : ℕ∞) χt := hχ.comp (contDiff_id.prodMk contDiff_const)
  let K : Set (PParabolic.Space n) := (tsupport χ).image Prod.fst
  have hK : IsCompact K := hcχ.image continuous_fst
  have hsup : tsupport χt ⊆ K := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    have hnot : χ (x,t) ≠ 0 := by simpa only [Function.mem_support, χt] using hx
    exact ⟨(x,t), subset_tsupport χ hnot, rfl⟩
  have hct : HasCompactSupport χt := hK.of_isClosed_subset (isClosed_tsupport χt) hsup
  obtain ⟨u, huval, hugrad⟩ := q.val.fst.property
  obtain ⟨w, hwval, hwgrad⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_mul_smooth p u χt hχt hct
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [huval, q.property] with x hx hq
    rw [hwval]
    change χ (x,t) * u.toFun x = χ (x,t) * q.val.snd x
    rw [← hx, hq]
  · intro i
    filter_upwards [huval, hugrad, q.property] with x hv hg hq
    rw [hwgrad]
    change χ (x,t) * u.grad x i + u.toFun x * fderiv ℝ χt x (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    have hgi : q.val.fst.val.snd x i = u.grad x i := congrArg (fun z : PParabolic.HilbertVec n => z i) hg
    rw [← hv, hq, ← hgi, cutoff_slice_derivative χ hχ t x i]

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The fixed space-time cutoff produces Bochner Lp value and gradient
profiles that belong to the same zero-trace Sobolev slice almost everywhere. -/
private theorem source_graph_cutoff_zero_trace_Lp_profiles {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) :
    ∃ (V : PParabolic.FunctionSpaces.Evolution.Time a b → Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D))
      (H : PParabolic.FunctionSpaces.Evolution.Time a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)),
      MemLp V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp H p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => χ (x,t.val) * (q t).val.snd x) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
          H t x i = χ (x,t.val) * (q t).val.fst.val.snd x i +
            (q t).val.snd x * fderiv ℝ χ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        ((V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toFun) ∧
        ∀ i : Fin n, (fun x => H t x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => w.grad x i := by
  obtain ⟨V,H,hV,hH,hVs,hHs⟩ := source_graph_cutoff_Lp_profiles p hD hDb a b q hq χ hχ hcχ
  refine ⟨V,H,hV,hH,hVs,hHs,?_⟩
  filter_upwards [hVs, hHs] with t htV htH
  obtain ⟨w, hwV, hwH⟩ := source_graph_cutoff_zero_trace_slice p hD (q t) χ hχ hcχ t.val
  refine ⟨w, htV.trans hwV.symm, ?_⟩
  intro i
  filter_upwards [htH, hwH i] with x hx hy
  exact (hx i).trans hy.symm

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Multiplication by the fixed smooth space-time cutoff gives a genuine
zero-trace Bochner graph path with the original path's product-rule fields. -/
private theorem source_graph_cutoff_zeroTrace_path {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) :
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => χ (x,t.val) * (q t).val.snd x) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
          (z t).val.snd x i = χ (x,t.val) * (q t).val.fst.val.snd x i +
            (q t).val.snd x * fderiv ℝ χ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
  obtain ⟨V,H,hV,hH,hVs,hHs,htrace⟩ :=
    source_graph_cutoff_zero_trace_Lp_profiles p hD hDb a b q hq χ hχ hcχ
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.SobolevLpPair p D := fun t => WithLp.toLp p.q (V t,H t)
  have hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := memLp_prodLp_iff.mpr ⟨hV,hH⟩
  have hgraph : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ∃ z : PParabolic.FunctionSpaces.ZeroTraceClass p hD, z.val = P t := by
    filter_upwards [htrace] with t ht
    obtain ⟨w, hw, hwg⟩ := ht
    have hp : PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D (P t) := by
      refine ⟨w, hw, ?_⟩
      filter_upwards [Filter.eventually_all.mpr hwg] with x hx
      apply PiLp.ext
      intro i
      exact hx i
    exact ⟨⟨P t,hp⟩,rfl⟩
  obtain ⟨z,hz⟩ := Filter.skolem.mp hgraph
  have hzval : (fun t => (z t).val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] P := hz
  have hzm : AEStronglyMeasurable z (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      Topology.IsEmbedding.subtypeVal |>.mp (hP.aestronglyMeasurable.congr hzval.symm)
  have hmem : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hP.congr_norm hzm (hzval.symm.fun_comp norm)
  refine ⟨z,hmem,?_,?_⟩
  · filter_upwards [hVs,hz] with t hvt hzt
    rw [hzt]
    exact hvt
  · filter_upwards [hHs,hz] with t hgt hzt
    rw [hzt]
    exact hgt

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The original source truncation, multiplied by its fixed space-time cutoff,
is a zero-trace Bochner graph path with the original solution gradient. -/
private theorem source_original_cutoff_zeroTrace_path {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ N) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b,
      (∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
        F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) ∧
      ∃ L : PParabolic.FunctionSpaces.Evolution.HPath D a b,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
          (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val))) ∧
        ∃ q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
          MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t)) ∧
          ∃ z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
            MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
            (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
              ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
                χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val) - k) 0) ∧
            ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
              ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
                (z t).val.snd x i = χ (x,t.val) *
                  (if k < (u t).val.snd x + F.toFun (x,t.val) then
                    (u t).val.fst.val.snd x i +
                      fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
                max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 *
                  fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
  classical
  let e := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_local_ordered_positive_graph hn hD hDb hab p F u hu N hN k horder χ hcχ hsχ
  let F₀ := e.choose
  have hb : ∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0 := e.choose_spec.1
  have hnear : ∀ z ∈ tsupport χ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k) := e.choose_spec.2.1
  let eL := e.choose_spec.2.2
  let L := eL.choose
  have hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F₀.toFun (x,t.val)) := eL.choose_spec.1
  let eqp := eL.choose_spec.2
  let q := eqp.choose
  have hqmem : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := eqp.choose_spec.1
  have hq : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (q t).val.snd = Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t) := eqp.choose_spec.2
  obtain ⟨z,hz,hzv,hzg⟩ := source_graph_cutoff_zeroTrace_path p hD hDb a b q hqmem χ hχ hcχ
  refine ⟨F₀,hb,hnear,L,hL,q,hqmem,hq,z,hz,?_,?_⟩
  · filter_upwards [hzv] with t ht
    have heq := positive_graph_source_cutoff_ae p hD F F₀ k
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (u t) (q t) (L.interior t)
      (hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq t) χ hnear
    filter_upwards [ht, ae_restrict_of_ae heq, ae_restrict_mem hD.measurableSet] with x hx hy hxD
    rw [hx]
    simp only [indicator_of_mem hxD] at hy
    change χ (x,t.val) * (q t).val.snd x = χ (x,t.val) *
      max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 at hy
    exact hy
  · filter_upwards [hzg] with t ht
    obtain ⟨g,hg,hgc,hqg,hgnear⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.ordered_lift_slice_source_data p hD hDb F F₀ k
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (u t) (q t) (L.interior t)
      (hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq t) χ hnear
    have hgrad := source_cutoff_gradient_identification p hD F k
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) (u t) (q t) g hg hgc hqg χ hgnear
    filter_upwards [ht, Filter.eventually_all.mpr hgrad] with x hx hy
    intro i
    have hd : fderiv ℝ (fun y : PParabolic.Space n => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ χ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0) := cutoff_slice_derivative χ hχ t.val x i
    have hpoint := hx i
    rw [← hd] at hpoint
    exact hpoint.trans (hy i)

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The actual source entropy test is an Lp-in-time zero-trace path; its
spatial value and gradient are identified with the original source data. -/
private theorem source_entropy_weighted_zeroTrace_path {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b,
      (∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
        F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
        MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ((P t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F₀.toFun (x,t.val)))) ∧
        ∃ z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
          MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
            ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
              φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
            (fun x => (z t).val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
              φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((u t).val.snd x + F.toFun (x,t.val)-k) *
                (if k < (u t).val.snd x + F.toFun (x,t.val) then
                  (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
              PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k) *
                fderiv ℝ (fun y => φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
  classical
  let e := source_local_entropy_graph_family hn hD hDb hab p F u hu N hN k horder φ hcφ hsφ
  let F₀ := e.choose
  have hb : ∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0 := e.choose_spec.1
  have hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k) := e.choose_spec.2.1
  refine ⟨F₀,hb,hnear,?_⟩
  intro ε hε
  let eP := e.choose_spec.2.2 ε hε
  let P := eP.choose
  have hPmem : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := eP.choose_spec.1
  have hPval : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ((P t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F₀.toFun (x,t.val))) := eP.choose_spec.2.2.1
  have hPsource : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (fun x => φ (x,t.val) * (P t).val.snd x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) :=
    eP.choose_spec.2.2.2
  obtain ⟨z,hz,hzv,_hzg⟩ := source_graph_cutoff_zeroTrace_path p hD hDb a b P hPmem φ hφ hcφ
  have hzsource : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k) := by
    filter_upwards [hzv] with t ht
    exact ht.trans (hPsource t)
  refine ⟨P,hPmem,hPval,z,hz,hzsource,?_⟩
  filter_upwards [hzsource] with t ht
  obtain ⟨w,hw,hgrad,_hs,_hvalconv,_hgradconv⟩ :=
    source_local_entropy_test_slices hn hD hDb hab p F u hu N hN k horder φ hφ hcφ hsφ hε t
  obtain ⟨wz,hwzv,hwzg⟩ := (z t).property
  have heq : wz.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toFun := hwzv.symm.trans (ht.trans hw.symm)
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn D w.toFun wz.grad :=
    PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae heq (fun _ => EventuallyEq.rfl) wz.toW1pFunction.hasWeakGradient
  have huniq := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD wz.toW1pFunction.gradMemLp
    w.toW1pFunction.gradMemLp hweak w.toW1pFunction.hasWeakGradient
  intro i
  filter_upwards [hwzg, huniq i, hgrad i] with x hzgi huqi hgi
  calc
    (z t).val.snd x i = wz.grad x i := congrArg (fun q : PParabolic.HilbertVec n => q i) hzgi
    _ = w.grad x i := huqi
    _ = _ := hgi

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- The actual zero extension is a linear isometry of the zero-trace graph. -/
private def zeroTraceExtensionLinear {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    PParabolic.FunctionSpaces.ZeroTraceClass p hD →ₗ[ℝ] PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))) where
  toFun := PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD
  map_add' z w := by
    apply PParabolic.Sobolev.value_injective p isOpen_univ
    apply Lp.ext
    simp only [Measure.restrict_univ]
    have hz := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD z _).1 rfl
    have hw := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD w _).1 rfl
    have hzw := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD (z+w) _).1 rfl
    have ha := Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD z).val.fst
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD w).val.fst
    have he := PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := univ) (hoU := hD)
      (Lp.coeFn_add z.val.fst w.val.fst)
    simp only [Measure.restrict_univ] at ha he
    filter_upwards [hzw.1, hz.1, hw.1, ha, he] with x h1 h2 h3 h4 h5
    rw [h1]
    change D.indicator ((z.val.fst + w.val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x =
      ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD z).val.fst +
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD w).val.fst) x
    rw [h4, Pi.add_apply, h2, h3]
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem hx] at h5 ⊢
      exact h5
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' c z := by
    apply PParabolic.Sobolev.value_injective p isOpen_univ
    apply Lp.ext
    simp only [Measure.restrict_univ]
    have hz := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD z _).1 rfl
    have hcz := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD (c • z) _).1 rfl
    have ha := Lp.coeFn_smul c (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD z).val.fst
    have he := PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := univ) (hoU := hD)
      (Lp.coeFn_smul c z.val.fst)
    simp only [Measure.restrict_univ] at ha he
    filter_upwards [hcz.1, hz.1, ha, he] with x h1 h2 h3 h4
    rw [h1]
    change D.indicator ((c • z.val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x =
      (c • (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD z).val.fst) x
    rw [h3, Pi.smul_apply, h2]
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem hx] at h4 ⊢
      exact h4
    · simp only [indicator_of_notMem hx, smul_zero]

/-- The original global zero-extension map is continuous and norm preserving. -/
private def zeroTraceExtensionCLM {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))) :=
  (zeroTraceExtensionLinear p hD).mkContinuous 1 (by
    intro z
    change ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD z‖ ≤ 1 * ‖z‖
    simpa only [one_mul] using (PParabolic.FunctionSpaces.Internal.BoundaryTrace.norm_zeroExtension p hD z).le)

/-- Zero extension preserves the same Lp-in-time graph and its literal
indicator value and gradient on all of space. -/
private theorem zeroTraceExtension_time_profile {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))),
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator ((z t).val.fst : PParabolic.Space n → ℝ)) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
          D.indicator ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
  let Z := fun t => zeroTraceExtensionCLM p hD (z t)
  refine ⟨Z, (zeroTraceExtensionCLM p hD).comp_memLp' hz, ?_, ?_⟩
  · intro t
    exact ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD (z t) (Z t)).1 rfl).1
  · intro t
    exact ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD (z t) (Z t)).1 rfl).2

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The original cutoff boundary truncation is a global Sobolev Bochner path
whose value and gradient are the literal zero extensions. -/
private theorem source_original_cutoff_global_profile {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ N) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))),
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
        (fun x => (Z t).val.snd x i) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * (if k < (u t).val.snd x + F.toFun (x,t.val) then
            (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 *
            fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  obtain ⟨_F₀,_hb,_hnear,_L,_hL,_q,_hqmem,_hq,z,hz,hzv,hzg⟩ :=
    source_original_cutoff_zeroTrace_path hn hD hDb hab p F u hu N hN k horder χ hχ hcχ hsχ
  obtain ⟨Z,hZ,hZv,hZg⟩ := zeroTraceExtension_time_profile p hD z hz
  refine ⟨Z,hZ,?_,?_⟩
  · filter_upwards [hzv] with t ht
    exact (hZv t).trans (by simpa only [Measure.restrict_univ, PParabolic.FunctionSpaces.spatialMeasure] using
      PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := univ) (hoU := hD) ht)
  · filter_upwards [hzg] with t ht
    intro i
    have ht_i : (fun x => (z t).val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        χ (x,t.val) * (if k < (u t).val.snd x + F.toFun (x,t.val) then
          (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
        max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 *
          fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) := ht.mono fun _ hx => hx i
    have he := PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (D := univ) (hoU := hD) ht_i
    have hZi : (fun x => (Z t).val.snd x i) =ᵐ[volume]
        fun x => (D.indicator ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x) i :=
      (hZg t).mono fun _ hx => congrArg (fun z : PParabolic.HilbertVec n => z i) hx
    simp only [Measure.restrict_univ] at he
    filter_upwards [hZi, he] with x hx hy
    rw [hx]
    by_cases hxD : x ∈ D
    · simp only [indicator_of_mem hxD] at hy ⊢
      exact hy
    · simp only [indicator_of_notMem hxD, PiLp.zero_apply]

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Every literal entropy slope is between zero and one. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 ≤ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε s ∧ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε s ≤ 1 ∧ |PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε s| ≤ 1 := by
  have hnonneg : 0 ≤ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε s := by
    dsimp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope]
    exact le_min (div_nonneg (le_max_right _ _) hε.le) (by norm_num)
  have hle : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε s ≤ 1 := min_le_right _ _
  exact ⟨hnonneg, hle, by simpa only [abs_of_nonneg hnonneg] using hle⟩

/-- A graph path whose source value is the fixed entropy slope has a uniform
L2 bound and consequently belongs to every finite-time Bochner Lr class. -/
private theorem entropy_graph_value_time_bound {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hval : ∀ t, ((P t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (v t x)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (P t)‖ ≤ C) ∧
      ∀ r : ℝ≥0∞, MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (P t)) r
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let C0 : ℝ≥0∞ := μ univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hC0 : C0 ≠ (⊤ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg
    (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top μ univ)
  have hbound (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (P t)‖ ≤ C0.toReal := by
    change ‖(P t).val.snd‖ ≤ C0.toReal
    rw [Lp.norm_def]
    apply ENNReal.toReal_mono hC0
    have hb : eLpNorm (fun x => (P t).val.snd x) 2 μ ≤ μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 := by
      apply eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable (P t).val.snd)
      filter_upwards [hval t] with x hx
      rw [hx, Real.norm_eq_abs]
      exact (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds hε (v t x)).2.2
    change eLpNorm (fun x => (P t).val.snd x) 2 μ ≤ C0
    simpa only [ENNReal.ofReal_one, mul_one] using hb
  refine ⟨C0.toReal, ENNReal.toReal_nonneg, hbound, ?_⟩
  intro r
  exact MemLp.of_bound ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous.comp_aestronglyMeasurable hP.aestronglyMeasurable)
    C0.toReal (Eventually.of_forall hbound)

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A uniformly L2-bounded source graph path remains an Lp-in-time L2
profile after multiplication by an arbitrary fixed smooth space-time cutoff. -/
private theorem bounded_graph_cutoff_H_profile {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (B : ℝ)
    (hqbound : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t)‖ ≤ B)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) :
    ∃ H : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D,
      MemLp H p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (H t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => χ (x,t.val) * (q t).val.snd x := by
  let Q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t)
  have hQ : MemLp Q 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    MemLp.of_bound ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous.comp_aestronglyMeasurable hq.aestronglyMeasurable)
      B (Eventually.of_forall hqbound)
  obtain ⟨ev, hev, heinv⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry
    D a b (E := ℝ) (2 : ℝ≥0∞) (by norm_num)
  let V := ev.symm (hQ.toLp Q)
  have hV : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => V z) 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := Lp.memLp V
  have hVs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q t).val.snd := by
    filter_upwards [heinv (hQ.toLp Q),hQ.coeFn_toLp] with t h1 h2
    rw [h2] at h1
    exact h1.symm
  obtain ⟨K0, hK0⟩ := (hcχ.isCompact_range hχ.continuous).isBounded.exists_norm_le
  let K := max K0 0
  have hK : 0 ≤ K := le_max_right _ _
  have hχbound (x : PParabolic.Space n) (t : ℝ) : ‖χ (x,t)‖ ≤ K :=
    (hK0 (χ (x,t)) (mem_range_self (x,t))).trans (le_max_left _ _)
  let c : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun z => χ (z.1,z.2.val)
  have hc : MemLp c ∞ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
    apply memLp_top_of_bound ((hχ.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable) K
    exact Eventually.of_forall fun z => hχbound z.1 z.2.val
  let : ENNReal.HolderTriple ∞ 2 2 := (ENNReal.holderTriple_iff ∞ 2 2).2 (by simp)
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun z => c z * V z
  have hf : MemLp f 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
    change MemLp (c * (fun z => V z)) 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b)
    exact hc.mul hV
  let H0 := ev (hf.toLp f)
  have hfsect : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => (hf.toLp f) (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hf.coeFn_toLp)
  have hsect : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (H0 t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => χ (x,t.val) * (q t).val.snd x := by
    filter_upwards [hev (hf.toLp f), hfsect, hVs] with t h1 h2 h3
    filter_upwards [h1,h2,h3] with x hx hy hz
    rw [hx,hy]
    change χ (x,t.val) * V (x,t) = _
    rw [hz]
  have hHbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ‖H0 t‖ ≤ K*B := by
    filter_upwards [hsect] with t ht
    let f0 : PParabolic.Space n → ℝ := fun x => (q t).val.snd x
    have hf0 : MemLp f0 2 (PParabolic.FunctionSpaces.spatialMeasure D) := Lp.memLp (q t).val.snd
    have hbig : MemLp (fun x => K * ‖f0 x‖) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
      change MemLp (K • (fun x => ‖f0 x‖)) 2 (PParabolic.FunctionSpaces.spatialMeasure D)
      exact hf0.norm.const_smul K
    rw [Lp.norm_def, eLpNorm_congr_ae ht]
    have hmono : eLpNorm (fun x => χ (x,t.val) * f0 x) 2 (PParabolic.FunctionSpaces.spatialMeasure D) ≤
        eLpNorm (fun x => K * ‖f0 x‖) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
      have hm : AEStronglyMeasurable (fun x : PParabolic.Space n => χ (x,t.val))
          (PParabolic.FunctionSpaces.spatialMeasure D) :=
        (hχ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      apply eLpNorm_mono_ae_real (hm.mul hf0.aestronglyMeasurable)
      exact Eventually.of_forall fun x => by
        change ‖χ (x,t.val) * f0 x‖ ≤ K * ‖f0 x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hχbound x t.val) (norm_nonneg _)
    calc
      (eLpNorm (fun x => χ (x,t.val) * f0 x) 2 (PParabolic.FunctionSpaces.spatialMeasure D)).toReal ≤
          (eLpNorm (fun x => K * ‖f0 x‖) 2 (PParabolic.FunctionSpaces.spatialMeasure D)).toReal :=
            ENNReal.toReal_mono hbig.eLpNorm_ne_top hmono
      _ = K * ‖(q t).val.snd‖ := by
        rw [show (fun x => K * ‖f0 x‖) = K • (fun x => ‖f0 x‖) by funext x; simp only [Pi.smul_apply, smul_eq_mul],
          eLpNorm_const_smul, ENNReal.toReal_mul, eLpNorm_norm f0 hf0.aestronglyMeasurable, ← Lp.norm_def]
        simp [Real.norm_eq_abs, abs_of_nonneg hK]
      _ ≤ K * B := mul_le_mul_of_nonneg_left (hqbound t) hK
  refine ⟨(fun t => H0 t), ?_, hsect⟩
  exact MemLp.of_bound (Lp.memLp H0).aestronglyMeasurable (K*B) hHbound

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Compatible zero-trace and L2 paths assemble in the literal mixed graph. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.combine_zeroTrace_and_L2_paths {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (H : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hH : MemLp H p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (H t : PParabolic.Space n → ℝ)) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (w t).val.fst = z t ∧ (w t).val.snd = H t := by
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → WithLp 1 (PParabolic.FunctionSpaces.ZeroTraceClass p hD × PParabolic.FunctionSpaces.ValueLp D) :=
    fun t => WithLp.toLp 1 (z t,H t)
  have hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := memLp_prodLp_iff.mpr ⟨hz,hH⟩
  have hgraph : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ∃ w : PParabolic.MixedGraph p hD, w.val = P t := by
    filter_upwards [hshared] with t ht
    have hp : P t ∈ PParabolic.MixedGraph p hD := ht
    exact ⟨⟨P t,hp⟩,rfl⟩
  obtain ⟨w,hw⟩ := Filter.skolem.mp hgraph
  have hwval : (fun t => (w t).val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] P := hw
  have hwm : AEStronglyMeasurable w (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      Topology.IsEmbedding.subtypeVal |>.mp (hP.aestronglyMeasurable.congr hwval.symm)
  have hmem : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hP.congr_norm hwm (hwval.symm.fun_comp norm)
  refine ⟨w,hmem,?_⟩
  filter_upwards [hw] with t ht
  rw [ht]
  exact ⟨rfl,rfl⟩

/-- The arbitrary fixed space-time cutoff of a uniformly L2-bounded graph
path is itself an Lp-in-time mixed graph path. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.bounded_graph_cutoff_mixed_path {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (B : ℝ) (hqbound : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t)‖ ≤ B)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => χ (x,t.val) * (q t).val.snd x) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
          (w t).val.fst.val.snd x i = χ (x,t.val) * (q t).val.fst.val.snd x i +
            (q t).val.snd x * fderiv ℝ χ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
  let ez := Wiener.Resolutivity.Dirichlet.source_graph_cutoff_zeroTrace_path p hD hDb a b q hq χ hχ hcχ
  let z := ez.choose
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := ez.choose_spec.1
  have hzv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => χ (x,t.val) * (q t).val.snd x := ez.choose_spec.2.1
  have hzg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ i : Fin n,
        (z t).val.snd x i = χ (x,t.val) * (q t).val.fst.val.snd x i +
          (q t).val.snd x * fderiv ℝ χ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0) := ez.choose_spec.2.2
  let eH := Wiener.Resolutivity.Dirichlet.bounded_graph_cutoff_H_profile p hD q hq B hqbound χ hχ hcχ
  let H := eH.choose
  have hH : MemLp H p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := eH.choose_spec.1
  have hHv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (H t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => χ (x,t.val) * (q t).val.snd x := eH.choose_spec.2
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (H t : PParabolic.Space n → ℝ) := by
    filter_upwards [hzv,hHv] with t hv hh
    exact hv.trans hh.symm
  obtain ⟨w,hmem,hw⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.combine_zeroTrace_and_L2_paths p hD z H hz hH hshared
  refine ⟨w,hmem,?_,?_⟩
  · filter_upwards [hHv,hw] with t ht hwt
    rw [hwt.2]
    exact ht
  · filter_upwards [hzg,hw] with t ht hwt
    rw [hwt.1]
    exact ht

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The actual source entropy test is an Lp-in-time zero-trace path; its
spatial value and gradient are identified with the original source data. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_entropy_weighted_mixed_path {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ N) :
    ∃ F₀ : PParabolic.Existence.Replacement.SmoothLifting D a b,
      (∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0) ∧
      (∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
        F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ P : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
        MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ((P t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F₀.toFun (x,t.val)))) ∧
        ∃ z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
          MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
            ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
              φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
            (fun x => (z t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
              φ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) ((u t).val.snd x + F.toFun (x,t.val)-k) *
                (if k < (u t).val.snd x + F.toFun (x,t.val) then
                  (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0)) +
              PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k) *
                fderiv ℝ (fun y => φ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
  classical
  let e := Wiener.Resolutivity.Dirichlet.source_local_entropy_graph_family hn hD hDb hab p F u hu N hN k horder φ hcφ hsφ
  let F₀ := e.choose
  have hb : ∀ t ∈ Icc a b, ∀ x ∈ frontier D, F₀.toFun (x,t) ≤ 0 := e.choose_spec.1
  have hnear : ∀ z ∈ tsupport φ, z ∈ closure D ×ˢ Icc a b →
      F₀.toFun =ᶠ[𝓝 z] (fun y => F.toFun y - k) := e.choose_spec.2.1
  refine ⟨F₀,hb,hnear,?_⟩
  intro ε hε
  let eP := e.choose_spec.2.2 ε hε
  let P := eP.choose
  have hPmem : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := eP.choose_spec.1
  have hPval : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ((P t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F₀.toFun (x,t.val))) := eP.choose_spec.2.2.1
  have hPsource : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (fun x => φ (x,t.val) * (P t).val.snd x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k)) :=
    eP.choose_spec.2.2.2
  let eB := Wiener.Resolutivity.Dirichlet.entropy_graph_value_time_bound p hD hDb P hPmem
    (fun t x => (u t).val.snd x + F₀.toFun (x,t.val)) hε hPval
  let B := eB.choose
  have hPbound : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (P t)‖ ≤ B := eB.choose_spec.2.1
  let ez := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.bounded_graph_cutoff_mixed_path p hD hDb P hPmem B hPbound φ hφ hcφ
  let z := ez.choose
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := ez.choose_spec.1
  have hzv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => φ (x,t.val) * (P t).val.snd x := ez.choose_spec.2.1
  have hzsource : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        φ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε ((u t).val.snd x + F.toFun (x,t.val)-k) := by
    filter_upwards [hzv] with t ht
    exact ht.trans (hPsource t)
  refine ⟨P,hPmem,hPval,z,hz,hzsource,?_⟩
  filter_upwards [hzsource] with t ht
  obtain ⟨w,hw,hgrad,_hs,_hvalconv,_hgradconv⟩ :=
    Wiener.Resolutivity.Dirichlet.source_local_entropy_test_slices hn hD hDb hab p F u hu N hN k horder φ hφ hcφ hsφ hε t
  obtain ⟨wz,hwzv,hwzg⟩ := (z t).val.fst.property
  have hcoh : ((z t).val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((z t).val.snd : PParabolic.Space n → ℝ) := (z t).property
  have heq : wz.toFun =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toFun := hwzv.symm.trans (hcoh.trans (ht.trans hw.symm))
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn D w.toFun wz.grad :=
    PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae heq (fun _ => EventuallyEq.rfl) wz.toW1pFunction.hasWeakGradient
  have huniq := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD wz.toW1pFunction.gradMemLp
    w.toW1pFunction.gradMemLp hweak w.toW1pFunction.hasWeakGradient
  intro i
  filter_upwards [hwzg, huniq i, hgrad i] with x hzgi huqi hgi
  calc
    (z t).val.fst.val.snd x i = wz.grad x i := congrArg (fun q : PParabolic.HilbertVec n => q i) hzgi
    _ = w.grad x i := huqi
    _ = _ := hgi

end Wiener.Resolutivity.Dirichlet
end

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_cutoff_global_energy_and_bound {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] U.interior)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ N) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))),
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
        (fun x => (Z t).val.snd x i) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * (if k < (u t).val.snd x + F.toFun (x,t.val) then
            (u t).val.fst.val.snd x i + fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i) else 0) +
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0 *
            fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        MemLp (D.indicator (fun x => χ (x,t.val) *
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume ∧
        (eLpNorm (D.indicator (fun x => χ (x,t.val) *
          max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume).toReal ≤ C ∧
        MemLp ((Z t).val.fst : PParabolic.Space n → ℝ) 2 volume ∧
        (eLpNorm ((Z t).val.fst : PParabolic.Space n → ℝ) 2 volume).toReal ≤ C := by
  obtain ⟨Z,hZ,hZv,hZg⟩ := Wiener.Resolutivity.Dirichlet.source_original_cutoff_global_profile hn hD hDb hab p F u hu
    N hN k horder χ hχ hcχ hsχ
  obtain ⟨_F₀,_hb,_hnear,_L,_hL,_q,_hqmem,_hq,C,hC,hbound⟩ :=
    Wiener.Resolutivity.Dirichlet.source_cutoff_zero_extension_uniform_L2 hn hD hDb hab p F u hu U hUrep
      N hN k horder χ hχ hcχ hsχ
  refine ⟨Z,hZ,hZv,hZg,C,hC,?_⟩
  filter_upwards [hZv,hbound] with t ht hb
  exact ⟨hb.1,hb.2,hb.1.ae_eq ht.symm,(eLpNorm_congr_ae ht).symm ▸ hb.2⟩

end Wiener.Resolutivity.Dirichlet
end
