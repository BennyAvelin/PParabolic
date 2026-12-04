/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Analysis.SmoothApproximation.FiniteTimeSmoothing
public import PParabolic.Equation.Weak.WeakMinLimit
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Regularity.Analysis.SmoothApproximation.TimeDerivativeConvolution
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.eLpNorm_joint_time_convolution_sub_le {n : ℕ} (p : PParabolic.Exponent)
    {f g : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.q volume) (hg : MemLp g p.q volume)
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    eLpNorm (fun z : PParabolic.Space n × ℝ => (∫ s : ℝ, κ s*f (z.1,z.2-s))-
      (∫ s : ℝ, κ s*g (z.1,z.2-s))) p.q volume ≤
      eLpNorm (fun z => f z-g z) p.q volume := by
  have hfp : MemLp f p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hf
  have hgp : MemLp g p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hg
  have hx : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ∀ t : ℝ,
      (∫ s : ℝ, κ s*(f (x,t-s)-g (x,t-s))) =
        (∫ s : ℝ, κ s*f (x,t-s))-(∫ s : ℝ, κ s*g (x,t-s)) := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume : Measure (PParabolic.Space n)) p hfp,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume : Measure (PParabolic.Space n)) p hgp] with x hfx hgx
    intro t
    have hIf : Integrable (fun s : ℝ => κ s*f (x,t-s)) volume :=
      hs.convolutionExists_left (lsmul ℝ ℝ) hc (hfx.locallyIntegrable Fact.out) t
    have hIg : Integrable (fun s : ℝ => κ s*g (x,t-s)) volume :=
      hs.convolutionExists_left (lsmul ℝ ℝ) hc (hgx.locallyIntegrable Fact.out) t
    simp_rw [mul_sub]
    exact integral_sub hIf hIg
  have hz := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (PParabolic.Space n))) (ν := (volume : Measure ℝ))).ae hx
  rw [← Measure.volume_eq_prod] at hz
  have he : (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s*(f (z.1,z.2-s)-g (z.1,z.2-s))) =ᵐ[volume]
      (fun z => (∫ s : ℝ, κ s*f (z.1,z.2-s))-(∫ s : ℝ, κ s*g (z.1,z.2-s))) := by
    filter_upwards [hz] with z hz
    exact hz z.2
  have hb := (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution (volume : Measure (PParabolic.Space n)) p
    (hfp.sub hgp) hc hs hn hi).2
  rw [← Measure.volume_eq_prod] at hb
  exact (eLpNorm_congr_ae he).symm.trans_le hb

end Wiener.LocalEnergy.Weak
end
