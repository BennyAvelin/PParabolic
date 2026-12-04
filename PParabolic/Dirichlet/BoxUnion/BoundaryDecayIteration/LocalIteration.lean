/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Iterate
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.InitialRadius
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

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_local_iteration {n : ℕ} (p : PParabolic.Exponent)
    {Q : Set (PParabolic.Space n × ℝ)} (hQopen : IsOpen Q)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ) (k : ℝ)
    (x : PParabolic.Space n) (t₀ R M rstar : ℝ) (sign : Fin n → ℝ)
    (eta delta epsilon b c lambda sigma : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hsigma : 0 < sigma)
    (hsigma8 : sigma ≤ 1/8) (hlambda0 : 0 < lambda)
    (hR : 0 < R) (hM : 0 ≤ M) (hrstarpos : 0 < rstar) (hcpos : 0 < c)
    (hcond : 2*(1-eta)^(2-p.val)*sigma^p.val ≤ 1-lambda)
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
    (hQdef : Q = PParabolic.spaceTimeCylinder (Metric.ball x R) (t₀-R) (t₀+R))
    (hbound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ M+|k|)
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
    let H₀ : ℝ := 2*M+|k|+1
    0 < H₀ ∧ ∃ rho₀ : ℝ, 0 < rho₀ ∧ 16*rho₀ < rstar ∧
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (t₀-2*(c*H₀^(2-p.val)*rho₀^p.val)) t₀) ⊆ Q ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (t₀-2*(c*H₀^(2-p.val)*rho₀^p.val)) t₀),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ H₀) ∧ (    (∀ j : ℕ, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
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
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)^(j+1)*H₀))) := by
  let H₀ : ℝ := 2*M+|k|+1
  have hH₀ : 0 < H₀ := by dsimp [H₀]; linarith [abs_nonneg k]
  obtain ⟨rho₀,hrho₀,hrstar,hid,hclosure⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_choose_initial_radius x t₀ R rstar H₀ c p.val hR hrstarpos hH₀ hcpos p.one_lt
  have hQ : closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
      Ioo (t₀-2*(c*H₀^(2-p.val)*rho₀^p.val)) t₀) ⊆ Q := by
    rw [hQdef]
    simpa only [← PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff, ofPred_mem_eq, PParabolic.spaceTimeCylinder] using hclosure
  have hbound₀ : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (t₀-2*(c*H₀^(2-p.val)*rho₀^p.val)) t₀),
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ H₀ := by
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_initial_bound_transfer _ Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) M k hM
      (subset_closure.trans hQ) hbound
  have hiter := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iterate_from_local p hQopen D u k x t₀ H₀ rho₀ rstar sign
    eta delta epsilon b c lambda sigma heta heta1 hsigma hsigma8 hlambda0
    hH₀ hrho₀ hcpos hcond hrstar hc hlambda hsign horth hLocal hLeb hsup hQ hbound₀ hGood hPOS
  exact ⟨hH₀,rho₀,hrho₀,hrstar,hQ,hbound₀,hiter⟩
end Wiener.Resolutivity.Dirichlet
