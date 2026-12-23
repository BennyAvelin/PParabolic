/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Parameters
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.TimeWindow
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
open Classical

set_option linter.dupNamespace false in
/-- In dimension at least one, fix the expansion-of-positivity constants before choosing the source
data. For each cylinder choose one initial radius and a common top-time interval. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_fixed_parameters_and_time_window {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ eta delta epsilon b c lambda sigma : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧
      0 < c ∧ 0 < lambda ∧ lambda < 1 ∧
      c = (if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta) ∧
      lambda = (if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon) ∧
      0 < sigma ∧ sigma ≤ 1/8 ∧
      2*(1-eta)^(2-p.val)*sigma^p.val ≤ 1-lambda ∧
      (∀ (y : PParabolic.Space n) (s M rho : ℝ), 0 < M → 0 < rho →
        ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p U u →
          let T : ℝ := if 2 < p.val then
              b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
            else if p.val = 2 then delta*rho^(2:ℝ)
            else delta*M^(2-p.val)*rho^p.val
          let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Ioo s (s+T)),
            0 ≤ u z) →
          closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Icc s (s+T) ⊆ U →
          Integrable (fun x : PParabolic.Space n => u (x,s))
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
          (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
            ∀ h : ℝ, 0 < h → h < d →
              (∫ t in Ioo s (s+h),
                ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
                  |u (x,t)-u (x,s)|) < e*h) →
          volume.real
              ({x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ∩ {x | M ≤ u (x,s)}) ≥
            (1/2:ℝ)^(n+1) *
              (volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}).toReal →
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
              Ioo (s+lambda*T) (s+T)),
            eta*M ≤ u z) ∧
      ∀ (x : PParabolic.Space n) (t₀ R rstar : ℝ), 0 < R → 0 < rstar →
        ∀ (Q : Set (PParabolic.Space n × ℝ)),
          Q = PParabolic.spaceTimeCylinder (Metric.ball x R) (t₀-R) (t₀+R) →
          ∀ (k M : ℝ), 0 ≤ M →
    ∃ rho₀ : ℝ, 0 < rho₀ ∧ 16*rho₀ < rstar ∧
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
        Ioo (t₀-2*(c*(2*M+|k|+1)^(2-p.val)*rho₀^p.val)) t₀) ⊆
        PParabolic.spaceTimeCylinder (Metric.ball x (R/4)) (t₀-R/4) (t₀+R/4) ∧
      (∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 →
        closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
          Ioo (τ-2*(c*(2*M+|k|+1)^(2-p.val)*rho₀^p.val)) τ) ⊆ Q) ∧
      Tendsto (fun j : ℕ =>
        c*(((1-eta)^j*(2*M+|k|+1))^(2-p.val))*
          ((sigma^j*rho₀)^p.val)) atTop (𝓝 0) := by
  obtain ⟨eta,delta,epsilon,b,c,lambda,sigma,
      heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hb,hc,hlambda,hlambda1,
      hceq,hleq,hsigma,hsigma8,hcond,hPOS⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iteration_parameters hn p
  refine ⟨eta,delta,epsilon,b,c,lambda,sigma,heta,heta1,hdelta,hdelta1,
    hepsilon,hepsilon1,hb,hc,hlambda,hlambda1,hceq,hleq,hsigma,hsigma8,hcond,hPOS,?_⟩
  intro x t₀ R rstar hR hrstar Q hQdef k M hM
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_time_window p x t₀ R rstar hR hrstar Q hQdef k M
    eta c lambda sigma hM heta heta1 hc hlambda hlambda1 hsigma hcond
end Wiener.Resolutivity.Dirichlet
