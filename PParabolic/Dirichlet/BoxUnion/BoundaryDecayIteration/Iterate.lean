/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Step
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iterate_from_local {n : ℕ} (p : PParabolic.Exponent)
    {Q : Set (PParabolic.Space n × ℝ)} (hQopen : IsOpen Q)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ) (k : ℝ)
    (x : PParabolic.Space n) (t₀ H₀ rho₀ rstar : ℝ) (sign : Fin n → ℝ)
    (eta delta epsilon b c lambda sigma : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hsigma : 0 < sigma)
    (hsigma8 : sigma ≤ 1/8) (hlambda0 : 0 < lambda)
    (hH₀ : 0 < H₀) (hrho₀ : 0 < rho₀) (hcpos : 0 < c)
    (hcond : 2*(1-eta)^(2-p.val)*sigma^p.val ≤ 1-lambda)
    (hrstar : 16*rho₀ < rstar)
    (hc : c = if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta)
    (hlambda : lambda = if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon)
    (hsign : ∀ i, sign i = -1 ∨ sign i = 1)
    (horth : ∀ y : PParabolic.Space n,
      (∀ i, 0 < sign i*(y i-x i) ∧ sign i*(y i-x i) < rstar) → y ∉ D)
    (hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k))
    (hLeb : (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
    ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ *
          ∫ t in Set.Ioo (s'-h) (s'+h),
            ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k))
    (hsup : ∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
      (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z))
    (hQ : closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
      Ioo (t₀-2*(c*H₀^(2-p.val)*rho₀^p.val)) t₀) ⊆ Q)
    (hbound₀ : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (t₀-2*(c*H₀^(2-p.val)*rho₀^p.val)) t₀),
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ H₀)
    (hGood : ∀ {n : ℕ} (p : PParabolic.Exponent) {Q : Set (PParabolic.Space n × ℝ)} (v : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v →
      (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
    ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ *
          ∫ t in Set.Ioo (s'-h) (s'+h),
            ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q v →
      ∀ (x : PParabolic.Space n) {r a b : ℝ}, 0 < r → a < b →
      IsCompact (closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r)) a b)) →
      closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r)) a b) ⊆ Q →
      ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo a b),
        Integrable (fun y : PParabolic.Space n => v (y,s)) (volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)) ∧
        (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo s (s+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r, |v (y,t)-v (y,s)|) < e*h))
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
            eta*M ≤ u z) ) :
    (∀ j : ℕ, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ
        Ioo (t₀-2*(c*((1-eta)^j*H₀)^(2-p.val)*(sigma^j*rho₀)^p.val)) t₀),
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)^j*H₀) ∧
    (∀ j : ℕ, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ
        Ioo (t₀-2*(c*((1-eta)^j*H₀)^(2-p.val)*(sigma^j*rho₀)^p.val)) t₀),
      0 ≤ (1-eta)^j*H₀ - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z) ∧
    (∀ j : ℕ,     let H : ℝ := (1-eta)^j*H₀
    let r : ℝ := sigma^j*rho₀
    let T : ℝ := c*H^(2-p.val)*r^p.val
    let rNext : ℝ := sigma^(j+1)*rho₀
    let TNext : ℝ := c*((1-eta)^(j+1)*H₀)^(2-p.val)*rNext^p.val
    (    (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ {y : PParabolic.Space n |
      ∀ i, 0 < sign i*(y i-x i) ∧ sign i*(y i-x i) < rstar})).toReal =
        (1/2:ℝ)^n * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)).toReal ∧
    ∃ s : ℕ → ℝ, StrictMono s ∧ Tendsto s atTop (𝓝 (t₀-T)) ∧
      (∀ m, t₀-2*T < s m ∧ s m < t₀-T ∧
        closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r)) ×ˢ Icc (s m) (s m+T) ⊆ Q ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r) ×ˢ Ioo (s m) (s m+T)),
          0 ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z) ∧
        Integrable (fun y : PParabolic.Space n => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m))
          (volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)) ∧
        (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo (s m) (s m+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r,
            |(H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,t))-
              (H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m))|) < e*h) ∧
        (1/2:ℝ)^(n+1) * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)).toReal ≤
          volume.real (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ {y | H ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m)}) ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (2*r) ×ˢ Ioo (s m+lambda*T) (s m+T)),
          eta*H ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z)) ∧
      Ioo (t₀-(1-lambda)*T) t₀ ⊆ ⋃ m, Ioo (s m+lambda*T) (s m+T) ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (2*r) ×ˢ Ioo (t₀-(1-lambda)*T) t₀),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)*H)) ∧
    16*rNext ≤ 2*r ∧ 2*TNext ≤ (1-lambda)*T ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rNext) ×ˢ Ioo (t₀-2*TNext) t₀),
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)^(j+1)*H₀)) := by
  have hstep (j : ℕ) (hb : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ
        Ioo (t₀-2*(c*((1-eta)^j*H₀)^(2-p.val)*(sigma^j*rho₀)^p.val)) t₀),
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)^j*H₀) :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_fixed_iteration_step p hQopen D u k x t₀ H₀ rho₀ rstar sign
      eta delta epsilon b c lambda sigma j heta heta1 hsigma hsigma8 hlambda0
      hH₀ hrho₀ hcpos hcond hrstar hc hlambda hsign horth hLocal hLeb hsup hQ hb hGood hPOS
  have hall : ∀ j : ℕ, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ
        Ioo (t₀-2*(c*((1-eta)^j*H₀)^(2-p.val)*(sigma^j*rho₀)^p.val)) t₀),
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)^j*H₀ := by
    intro j
    induction j with
    | zero => simpa using hbound₀
    | succ j ih => exact (hstep j ih).2.2.2
  have hnonneg : ∀ j : ℕ, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ
        Ioo (t₀-2*(c*((1-eta)^j*H₀)^(2-p.val)*(sigma^j*rho₀)^p.val)) t₀),
      0 ≤ (1-eta)^j*H₀ - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z := by
    intro j
    filter_upwards [hall j] with z hz
    linarith
  exact ⟨hall, hnonneg, fun j => hstep j (hall j)⟩
end Wiener.Resolutivity.Dirichlet
