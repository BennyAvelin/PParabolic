/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Iterate
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.GoodTimeProvider
import Mathlib.Tactic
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

/-- The same source iteration works for every top time in a common interval. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iteration_at_all_top_times {n : ℕ} (p : PParabolic.Exponent) (ι : Type*)
    (Q : Set (PParabolic.Space n × ℝ)) (hQopen : IsOpen Q)
    (x : PParabolic.Space n) (t₀ R rstar : ℝ) (D : Set (PParabolic.Space n)) (k M : ℝ) (hM : 0 ≤ M)
    (sign : Fin n → ℝ) (hsign : ∀ i, sign i = -1 ∨ sign i = 1)
    (horth : ∀ y : PParabolic.Space n,
      (∀ i, 0 < sign i*(y i-x i) ∧ sign i*(y i-x i) < rstar) → y ∉ D)
    (eta delta epsilon b c lambda sigma rho₀ : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hsigma : 0 < sigma)
    (hsigma8 : sigma ≤ 1/8) (hlambda0 : 0 < lambda) (hcpos : 0 < c)
    (hrho₀ : 0 < rho₀) (hrstar : 16*rho₀ < rstar)
    (hcond : 2*(1-eta)^(2-p.val)*sigma^p.val ≤ 1-lambda)
    (hc : c = if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta)
    (hlambda : lambda = if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon)
    (hTau : ∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 →
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
        Ioo (τ-2*(c*(2*M+|k|+1)^(2-p.val)*rho₀^p.val)) τ) ⊆ Q)
    (hPOS : (∀ (y : PParabolic.Space n) (s M rho : ℝ), 0 < M → 0 < rho →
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
            eta*M ≤ u z))
    (u : ι → PParabolic.Space n × ℝ → ℝ)
    (hLocal : ∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k))
    (hLeb : ∀ i, (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
      ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
        Metric.closedBall x' r' ×ˢ Icc a' b' ⊆ Q' →
        ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Ioo a' b'),
          Tendsto (fun h : ℝ => (2*h)⁻¹ * ∫ t in Ioo (s'-h) (s'+h),
            ∫ x : PParabolic.Space n in Metric.closedBall x' r',
              |v' (x,t)-v' (x,s')|) (nhdsWithin 0 (Ioi 0)) (𝓝 0))
      Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k))
    (hsup : ∀ i, ∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
      (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z))
    (hbound : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ M+|k|) :
    let H₀ : ℝ := 2*M+|k|+1
    ∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 → ∀ i : ι,
      (∀ j : ℕ, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ
          Ioo (τ-2*(c*((1-eta)^j*H₀)^(2-p.val)*(sigma^j*rho₀)^p.val)) τ),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ (1-eta)^j*H₀) ∧
      (∀ j : ℕ, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ
          Ioo (τ-2*(c*((1-eta)^j*H₀)^(2-p.val)*(sigma^j*rho₀)^p.val)) τ),
        0 ≤ (1-eta)^j*H₀-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z) := by
  dsimp only
  let H₀ : ℝ := 2*M+|k|+1
  have hH₀ : 0 < H₀ := by dsimp [H₀]; linarith [abs_nonneg k]
  intro τ htlo hthi i
  have hbase : closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
      Ioo (τ-2*(c*H₀^(2-p.val)*rho₀^p.val)) τ) ⊆ Q := by
    simpa [H₀] using hTau τ htlo hthi
  have hbound₀ : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (τ-2*(c*H₀^(2-p.val)*rho₀^p.val)) τ),
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ H₀ := by
    have hsub : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
        Ioo (τ-2*(c*H₀^(2-p.val)*rho₀^p.val)) τ ⊆ Q :=
      subset_closure.trans hbase
    have ha := ae_mono (Measure.restrict_mono hsub le_rfl) (hbound i)
    filter_upwards [ha] with z hz
    dsimp [H₀]
    linarith [hM, abs_nonneg k]
  have hiter := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iterate_from_local p hQopen D (u i) k x τ H₀ rho₀ rstar sign
    eta delta epsilon b c lambda sigma heta heta1 hsigma hsigma8 hlambda0
    hH₀ hrho₀ hcpos hcond hrstar hc hlambda hsign horth (hLocal i) (hLeb i)
    (hsup i) hbase hbound₀ @PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_local_good_DRPOS_times hPOS
  exact ⟨hiter.1,hiter.2.1⟩
end Wiener.Resolutivity.Dirichlet
