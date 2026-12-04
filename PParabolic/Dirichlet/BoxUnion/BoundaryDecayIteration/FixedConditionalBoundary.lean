/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.FixedParameters
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.ConditionalBoundary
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

/-- Fix the source positivity witnesses before all data; either local boundary order
then uses the same initial radius, shifted index, and family-uniform radius. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_fixed_conditional_boundary_limits {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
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
      ∀ (ι : Type*) (Q : Set (PParabolic.Space n × ℝ)), IsOpen Q →
        ∀ (x : PParabolic.Space n) (t₀ R rstar : ℝ), 0 < R → 0 < rstar →
          Q = PParabolic.spaceTimeCylinder (Metric.ball x R) (t₀-R) (t₀+R) →
          ∀ (D : Set (PParabolic.Space n)) (k M : ℝ), 0 ≤ M →
            ∀ (sign : Fin n → ℝ), (∀ i, sign i = -1 ∨ sign i = 1) →
              (∀ y : PParabolic.Space n, (∀ i, 0 < sign i*(y i-x i) ∧
                sign i*(y i-x i) < rstar) → y ∉ D) →
              ∀ (u : ι → PParabolic.Space n × ℝ → ℝ) (Pup Pdown : Prop)
    (_hUp : Pup → (∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k)) ∧ (∀ i, (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
      ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
        Metric.closedBall x' r' ×ˢ Icc a' b' ⊆ Q' →
        ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Ioo a' b'),
          Tendsto (fun h : ℝ => (2*h)⁻¹ * ∫ t in Ioo (s'-h) (s'+h),
            ∫ x : PParabolic.Space n in Metric.closedBall x' r',
              |v' (x,t)-v' (x,s')|) (nhdsWithin 0 (Ioi 0)) (𝓝 0))
      Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k)) ∧ (∀ i, ∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
      (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z)) ∧ (∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ M+|k|))
    (_hDown : Pdown → (∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (fun z => -u i z) (-k))) ∧ (∀ i, (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
      ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
        Metric.closedBall x' r' ×ˢ Icc a' b' ⊆ Q' →
        ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Ioo a' b'),
          Tendsto (fun h : ℝ => (2*h)⁻¹ * ∫ t in Ioo (s'-h) (s'+h),
            ∫ x : PParabolic.Space n in Metric.closedBall x' r',
              |v' (x,t)-v' (x,s')|) (nhdsWithin 0 (Ioi 0)) (𝓝 0))
      Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (fun z => -u i z) (-k))) ∧ (∀ i, ∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
      (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (fun z => -u i z) (-k) z)) ∧ (∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (fun z => -u i z) (-k) z ≤ M+|k|)) ,
    ∃ rho₀ : ℝ, 0 < rho₀ ∧ 16*rho₀ < rstar ∧
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
        Ioo (t₀-2*(c*(2*M+|k|+1)^(2-p.val)*rho₀^p.val)) t₀) ⊆
        PParabolic.spaceTimeCylinder (Metric.ball x (R/4)) (t₀-R/4) (t₀+R/4) ∧
      (    let H₀ : ℝ := 2*M+|k|+1
    let Tj : ℕ → ℝ := fun j => c*((((1-eta)^j)*H₀)^(2-p.val))*((sigma^j*rho₀)^p.val)
    (∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 →
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (τ-2*(c*H₀^(2-p.val)*rho₀^p.val)) τ) ⊆ Q) ∧
    Tendsto Tj atTop (𝓝 0) ∧
    (∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 →
      (Pup → ∀ i : ι, ∀ j : ℕ,
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ (1-eta)^j*H₀) ∧
      (Pdown → ∀ i : ι, ∀ j : ℕ,
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ),
          (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ (1-eta)^j*H₀)) ∧
    (∀ e : ℝ, 0 < e → ∃ j : ℕ, ∃ r₀ : ℝ,
      (1-eta)^j*H₀ < e ∧ 0 < Tj j ∧ Tj j/2 < R/4 ∧ 0 < r₀ ∧
      let τ : ℝ := t₀+Tj j/2
      τ ∈ Ioo (t₀-R/4) (t₀+R/4) ∧
      Ioo (τ-2*Tj j) τ = Ioo (t₀-3*Tj j/2) (t₀+Tj j/2) ∧
      (∀ r : ℝ, 0 < r → r < r₀ →
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r) ⊆
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ) ∧
      (Pup → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ e) ∧
      (Pdown → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)),
          (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ e)) ∧
    (Pup → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    (Pdown → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (if z.1 ∈ D then max (k-u i z) 0 else 0))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0))) := by
  obtain ⟨eta,delta,epsilon,b,c,lambda,sigma,
      heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hb,hc,hlambda,hlambda1,
      hceq,hleq,hsigma,hsigma8,hcond,hPOS,hwindow⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_fixed_parameters_and_time_window hn p
  refine ⟨eta,delta,epsilon,b,c,lambda,sigma,heta,heta1,hdelta,hdelta1,
    hepsilon,hepsilon1,hb,hc,hlambda,hlambda1,hceq,hleq,hsigma,hsigma8,hcond,hPOS,?_⟩
  intro ι Q hQopen x t₀ R rstar hR hrstar hQdef D k M hM sign hsign horth u Pup Pdown hUp hDown
  obtain ⟨rho₀,hrho₀,hrstar0,hbase,hTau,hTend⟩ :=
    hwindow x t₀ R rstar hR hrstar Q hQdef k M hM
  refine ⟨rho₀,hrho₀,hrstar0,hbase,?_⟩
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_conditional_boundary_limits_from_local p ι Q hQopen x t₀ R rstar hR D k M hM
    sign hsign horth eta delta epsilon b c lambda sigma rho₀ heta heta1 hsigma hsigma8
    hlambda hc hrho₀ hrstar0 hcond hceq hleq hTau hTend hPOS u Pup Pdown hUp hDown
end Wiener.Resolutivity.Dirichlet
