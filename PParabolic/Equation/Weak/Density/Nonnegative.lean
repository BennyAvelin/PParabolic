/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Density.Convolution
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Density
end Wiener.LocalEnergy.Weak.Density


/-! Genuine nonnegative joint compact test approximation in value L2 and
physical spatial-gradient Lp. No original temporal derivative is assumed. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution Pointwise
namespace Wiener.LocalEnergy.Weak.Density
open SpatialLpMollification

/-- Literal joint convolution transported through the product/Pi Lebesgue
coordinate equivalence. The same radius smooths time and space. -/
def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth {n : ℕ} (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (f : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.Analysis.Internal.SpatialLpMollification.smooth r (fun y => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)

/-- Nonnegative input gives pointwise nonnegative joint mollification. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_nonneg {n : ℕ} (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) {f : PParabolic.Space n × ℝ → ℝ}
    (hf : ∀ z, 0 ≤ f z) (z : PParabolic.Space n × ℝ) : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f z := by
  apply integral_nonneg
  intro y
  exact mul_nonneg (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg (n + 1) r y) (hf _)

/-- The joint mollification is smooth from the original finite-Lp input. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.contDiff_jointSmooth {n : ℕ} (p : PParabolic.Exponent) {f : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q volume) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f) :=
  (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf) r).comp
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.contDiff

/-- Genuine global value membership of each joint mollification. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_jointSmooth {n : ℕ} (p : PParabolic.Exponent) {f : PParabolic.Space n × ℝ → ℝ}
    (hf : MemLp f p.q volume) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f) p.q volume :=
  (PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf) r).comp_measurePreserving
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving

/-- Each actual physical test gradient belongs to Lp, by the distributional
commutation theorem, without any original time derivative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.memLp_testSpatialGradient_jointSmooth {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f)) p.q volume := by
  have hm := (PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hg) r).comp_measurePreserving PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving
  exact (memLp_congr_ae (Eventually.of_forall fun z =>
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_smooth_pullback p hf hg hweak r z).symm)).1 hm

private theorem tsupport_kernel_subset_closedBall {d : ℕ} (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    tsupport (PParabolic.Analysis.Internal.SpatialLpMollification.kernel d r) ⊆ Metric.closedBall 0 r.val := by
  apply closure_minimal
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hx
  · exact Metric.isClosed_closedBall

private theorem closedBall_add_subset_cthickening {d : ℕ} {K : Set (PParabolic.Space d)}
    {a δ : ℝ} (had : a ≤ δ) :
    Metric.closedBall (0 : PParabolic.Space d) a + K ⊆ Metric.cthickening δ K := by
  rintro x ⟨y, hy, z, hz, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  rw [Metric.mem_cthickening_iff]
  calc
    Metric.infEDist (y + z) K ≤ edist (y + z) z :=
      Metric.infEDist_le_edist_of_mem hz
    _ = ENNReal.ofReal ‖y‖ := by simp [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (hy.trans had)

private theorem support_smooth_subset {d : ℕ}
    {f : PParabolic.Space d → ℝ} {K : Set (PParabolic.Space d)} (hf : Function.support f ⊆ K)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) ⊆ Metric.closedBall 0 r.val + K :=
  (support_convolution_subset (L := lsmul ℝ ℝ)).trans
    (add_subset_add ((subset_tsupport _).trans (tsupport_kernel_subset_closedBall r)) hf)

/-- One sequence of actual smooth nonnegative compact joint tests converges
strongly in value L2 and in the physical spatial-gradient Lp norm. Its supports
are eventually contained in any open neighborhood of the original compact
support. The spatial distribution identity alone produces the derivative
formula; there is no original time derivative premise. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.nonnegativeSpatialL2LpDensity {n : ℕ} (p : PParabolic.Exponent)
    (Ω K : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsupport : Function.support f ⊆ K)
    (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hnonneg : ∀ z, 0 ≤ f z)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) ∧ HasCompactSupport (ψ k) ∧ ∀ z, 0 ≤ ψ k z) ∧
      (∀ᶠ k in atTop, tsupport (ψ k) ⊆ Ω) ∧
      Tendsto (fun k => eLpNorm (fun z => ψ k z - f z) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ k) z - g z) p.q volume) atTop (𝓝 0) := by
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  let fc : PParabolic.Space (n + 1) → ℝ := fun y => f (e.symm y)
  let gc : PParabolic.Space (n + 1) → PParabolic.HilbertVec n := fun y => g (e.symm y)
  let Kc : Set (PParabolic.Space (n + 1)) := e '' K
  let Ωc : Set (PParabolic.Space (n + 1)) := e '' Ω
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hfc : MemLp fc two.q volume := by
    simpa only [fc, e, two, PParabolic.Exponent.q, ENNReal.ofReal_ofNat] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hf
  have hgc : MemLp gc p.q volume := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp hg
  have hKc : IsCompact Kc := hK.image e.continuous
  have hΩc : IsOpen Ωc := e.toHomeomorph.isOpenMap Ω hΩ
  have hKcΩ : Kc ⊆ Ωc := Set.image_mono hKΩ
  have hfcSupport : Function.support fc ⊆ Kc := by
    intro y hy
    exact ⟨e.symm y, hsupport hy, e.apply_symm_apply y⟩
  let ψc (k : ℕ) : PParabolic.Space (n + 1) → ℝ := PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) fc
  let ψ (k : ℕ) : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) f
  have hregularC (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψc k) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth two hfc (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
  have hcompactC (k : ℕ) : HasCompactSupport (ψc k) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel (n + 1) (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).convolution
      (L := lsmul ℝ ℝ) (HasCompactSupport.of_support_subset_isCompact hKc hfcSupport)
  have hregular (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) :=
    (hregularC k).comp e.contDiff
  have hcompact (k : ℕ) : HasCompactSupport (ψ k) :=
    (hcompactC k).comp_homeomorph e.toHomeomorph
  have hvalC : Tendsto (fun k => eLpNorm (fun y => ψc k y - fc y)
      2 volume) atTop (𝓝 0) := by
    simpa only [two, PParabolic.Exponent.q, ENNReal.ofReal_ofNat] using
      PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub two hfc
  have hgradC : Tendsto (fun k => eLpNorm
      (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) gc y - gc y) p.q volume) atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hgc
  have hvalueSupport (k : ℕ) : Function.support (ψc k) ⊆
      Metric.closedBall 0 (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val + Kc :=
    Wiener.LocalEnergy.Weak.Density.support_smooth_subset hfcSupport (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
  obtain ⟨δ, hδpos, hδΩ⟩ := hKc.exists_cthickening_subset_open hΩc hKcΩ
  have hsmall : ∀ᶠ k : ℕ in atTop, (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val < δ :=
    PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.eventually (gt_mem_nhds hδpos)
  have hinsideC : ∀ᶠ k : ℕ in atTop, tsupport (ψc k) ⊆ Ωc := by
    filter_upwards [hsmall] with k hk
    have hsupp : Function.support (ψc k) ⊆ Metric.cthickening δ Kc :=
      (hvalueSupport k).trans (Wiener.LocalEnergy.Weak.Density.closedBall_add_subset_cthickening hk.le)
    exact (closure_minimal hsupp Metric.isClosed_cthickening).trans hδΩ
  have hinside : ∀ᶠ k in atTop, tsupport (ψ k) ⊆ Ω := by
    filter_upwards [hinsideC] with k hk
    have hpreEq : tsupport (ψ k) = e ⁻¹' tsupport (ψc k) :=
      tsupport_comp_eq_preimage (ψc k) e.toHomeomorph
    intro z hz
    rw [hpreEq] at hz
    obtain ⟨z', hzΩ, hzEq⟩ := hk hz
    exact (e.injective hzEq) ▸ hzΩ
  have hvalActual : Tendsto (fun k => eLpNorm (fun z => ψ k z - f z)
      2 volume) atTop (𝓝 0) := by
    have heq (k : ℕ) : eLpNorm (fun z => ψ k z - f z) 2 volume =
        eLpNorm (fun y => ψc k y - fc y) 2 volume := by
      have h := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := 2)
        (f := fun y => ψc k y - fc y)
        ((hregularC k).continuous.aestronglyMeasurable.sub hfc.aestronglyMeasurable)
      simpa only [Pi.sub_apply, ψ, ψc, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth, fc, e,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using h
    exact hvalC.congr (fun k => (heq k).symm)
  have hgradActual : Tendsto (fun k => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ k) z - g z) p.q volume) atTop (𝓝 0) := by
    have heq (k : ℕ) : eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ k) z - g z) p.q volume =
        eLpNorm (fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) gc y - gc y) p.q volume := by
      have h := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate (q := p.q)
        (f := fun y => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) gc y - gc y)
        ((PParabolic.Analysis.Internal.SpatialLpMollification.memLp_smooth p hgc (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).aestronglyMeasurable.sub
          hgc.aestronglyMeasurable)
      have hformula (z : PParabolic.Space n × ℝ) :
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ k) z = PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) gc (e z) :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_smooth_pullback p hf hg hweak (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) z
      change eLpNorm (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) gc (e z) - gc (e z))
        p.q volume = _ at h
      simp_rw [← hformula] at h
      simpa only [gc, e, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm_apply_apply] using h
    exact hgradC.congr (fun k => (heq k).symm)
  exact ⟨ψ, fun k => ⟨hregular k, hcompact k, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth_nonneg _ hnonneg⟩,
    hinside, hvalActual, hgradActual⟩

/-- Assuming `hnonneg` and `hweak`, there are nonnegative smooth compactly
supported approximations converging to `f` in value `L²` and to `g` in the
spatial-gradient `Lᵖ` norm. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.nonnegativeSpatialL2LpDensity_of_ae_nonneg {n : ℕ} (p : PParabolic.Exponent)
    (Ω K : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsupport : Function.support f ⊆ K)
    (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hnonneg : ∀ᵐ z ∂volume, 0 ≤ f z)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    ∃ ψ : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) ∧ HasCompactSupport (ψ k) ∧ ∀ z, 0 ≤ ψ k z) ∧
      (∀ᶠ k in atTop, tsupport (ψ k) ⊆ Ω) ∧
      Tendsto (fun k => eLpNorm (fun z => ψ k z - f z) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ k) z - g z) p.q volume) atTop (𝓝 0) := by
  let f₀ : PParabolic.Space n × ℝ → ℝ := fun z => max (f z) 0
  have hf₀eq : f₀ =ᵐ[volume] f := by
    filter_upwards [hnonneg] with z hz
    exact max_eq_left hz
  have hf₀ : MemLp f₀ 2 volume := (memLp_congr_ae hf₀eq).2 hf
  have hweak₀ : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f₀ g := by
    intro i φ hφ hφc
    calc
      (∫ z, f₀ z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) =
          ∫ z, f z * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) :=
        integral_congr_ae (hf₀eq.mono fun z hz =>
          congrArg (fun v => v * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) hz)
      _ = -(∫ z, g z i * φ z) := hweak i φ hφ hφc
  have hsupport₀ : Function.support f₀ ⊆ K := by
    intro z hz
    apply hsupport
    intro hzero
    exact hz (by simp only [f₀, hzero, max_self])
  obtain ⟨ψ, hψ, hinside, hvalue, hgradient⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.nonnegativeSpatialL2LpDensity p Ω K f₀ g hΩ hK hKΩ hsupport₀ hf₀ hg
      (fun z => le_max_right _ _) hweak₀
  refine ⟨ψ, hψ, hinside, ?_, hgradient⟩
  apply hvalue.congr
  intro k
  exact eLpNorm_congr_ae (hf₀eq.mono fun z hz => congrArg (fun v => ψ k z - v) hz)

end Wiener.LocalEnergy.Weak.Density
