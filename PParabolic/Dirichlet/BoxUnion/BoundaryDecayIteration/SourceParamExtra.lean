/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalIteration
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.SliceGeometry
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
open Classical

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_iteration_with_slice_geometry {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (eta delta epsilon bpos c lambda sigma : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hsigma : 0 < sigma)
    (hsigma8 : sigma ≤ 1/8) (hlambda0 : 0 < lambda)
    (hcpos : 0 < c)
    (hcond : 2*(1-eta)^(2-p.val)*sigma^p.val ≤ 1-lambda)
    (hc : c = if 2 < p.val then bpos^(p.val-2)*eta^(2-p.val)*delta else delta)
    (hlambda : lambda = if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon)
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
      ∀ (x : PParabolic.Space n) {r a bpos : ℝ}, 0 < r → a < bpos →
      IsCompact (closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r)) a bpos)) →
      closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r)) a bpos) ⊆ Q →
      ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo a bpos),
        Integrable (fun y : PParabolic.Space n => v (y,s)) (volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)) ∧
        (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo s (s+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r, |v (y,t)-v (y,s)|) < e*h))
    (hPOS : (∀ (y : PParabolic.Space n) (s M rho : ℝ), 0 < M → 0 < rho →
        ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p U u →
          let T : ℝ := if 2 < p.val then
              bpos^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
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
      ∀ {N : ℕ}
(_hp : 1 < p.val)
    (lo hi : Fin N → PParabolic.Space n)
    (_hnondeg : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n))
    (_hD : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hDopen : IsOpen D)
    (a b : ℝ) (_hab : a < b)
    (x₀ : PParabolic.Space n) (_hx₀ : x₀ ∈ frontier D)
    (t₀ : ℝ) (_ha₀ : a < t₀) (_ht₀b : t₀ < b)
    (k M : ℝ) (_hM : 0 ≤ M)
    (Nbd : Set (PParabolic.Space n × ℝ)) (_hNopen : IsOpen Nbd)
    (_hcenter : (x₀,t₀) ∈ Nbd)
    (u F : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (w : ℝ → PParabolic.MixedGraph p hDopen)
    (_hwLp : MemLp w p.q (volume.restrict (Set.Ioo a b)))
    (_hwContinuous : ContinuousOn
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t)) (Set.Icc a b))
    (d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hDopen))
    (_hdLp : MemLp d p.dual.q (volume.restrict (Set.Ioo a b)))
    (_hwDerivative : ∀ (v : PParabolic.MixedGraph p hDopen)
        (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        (∫ t in Set.Ioo a b,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
        -(∫ t in Set.Ioo a b, d t v * φ t))
    (_hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b),
      u z = F z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w z.2) z.1)
    (_hFsm : (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
        closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U))
    (_hsource :
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
          (PParabolic.spaceTimeCylinder D a b) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) u G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D a b),
        (∫ z in PParabolic.spaceTimeCylinder D a b,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = 0)
    (_hbound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b), |u z| ≤ M)
    (_hForder : ∀ z ∈
      ((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd,
      F z ≤ k)
    (_hDD36 :
      (hsrc : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
          (PParabolic.spaceTimeCylinder D a b) u ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) u G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D a b),
          (∫ z in PParabolic.spaceTimeCylinder D a b,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = 0) →
      (hbnd : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b), |u z| ≤ M) →
      (hfs : (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
        closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U)) →
      (hwLp' : MemLp w p.q (volume.restrict (Set.Ioo a b))) →
      (hwContinuous' : ContinuousOn
        (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t)) (Set.Icc a b)) →
      (hdLp' : MemLp d p.dual.q (volume.restrict (Set.Ioo a b))) →
      (hwDerivative' : ∀ (v : PParabolic.MixedGraph p hDopen)
          (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          (∫ t in Set.Ioo a b,
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
          -(∫ t in Set.Ioo a b, d t v * φ t)) →
      (hdecomp' : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b),
        u z = F z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w z.2) z.1) →
      (∀ z ∈
        ((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd,
        F z ≤ k) →
      ∀ (Q : Set (PParabolic.Space n × ℝ)), IsOpen Q →
        (∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
          Q = PParabolic.spaceTimeCylinder X l r) →
        IsCompact (closure Q) →
        closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Set.Ioo a b) →
        (∀ z ∈ ((frontier D ×ˢ Set.Ioo a b) ∩ Q), F z ≤ k) →
        PParabolic.IsWeakSubsolution p Q
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k)
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D u k G) ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D u k G z =
            if z.1 ∈ D ∧ k < u z then G z else 0) ∧
        (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
    ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ *
          ∫ t in Set.Ioo (s'-h) (s'+h),
            ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
          (fun z => H - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z))),
      ∃ R : ℝ, 0 < R ∧ ∃ sign : Fin n → ℝ, ∃ rstar : ℝ,
      let Q := PParabolic.spaceTimeCylinder (Metric.ball x₀ R) (t₀-R) (t₀+R)
      0 < rstar ∧ (∀ i, sign i = -1 ∨ sign i = 1) ∧
      (∀ y : PParabolic.Space n, (∀ i, 0 < sign i*(y i-x₀ i) ∧ sign i*(y i-x₀ i) < rstar) → y ∉ D) ∧
      (∀ (H : ℝ) (y : PParabolic.Space n) (t : ℝ),
        (∀ i, 0 < sign i*(y i-x₀ i) ∧ sign i*(y i-x₀ i) < rstar) →
        H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,t) = H) ∧
      IsOpen Q ∧ IsCompact (closure Q) ∧
      closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Ioo a b) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (PParabolic.spaceTimeCylinder D a b) u G ∧
      PParabolic.IsWeakSubsolution p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D u k G) ∧
      (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
    ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ *
          ∫ t in Set.Ioo (s'-h) (s'+h),
            ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
      (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
        (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z)) ∧
      (    let H₀ : ℝ := 2*M+|k|+1
    0 < H₀ ∧ ∃ rho₀ : ℝ, 0 < rho₀ ∧ 16*rho₀ < rstar ∧
      (∀ j : ℕ, closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*(sigma^j*rho₀))) ⊆ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ rstar ∧
        ∀ t : ℝ, (1/2:ℝ)^(n+1) * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (sigma^j*rho₀))).toReal ≤
          volume.real (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (sigma^j*rho₀) ∩ {y |
            (1-eta)^j*H₀ ≤ (1-eta)^j*H₀-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,t)})) ∧
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*rho₀) ×ˢ Ioo (t₀-2*(c*H₀^(2-p.val)*rho₀^p.val)) t₀) ⊆ Q ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*rho₀) ×ˢ Ioo (t₀-2*(c*H₀^(2-p.val)*rho₀^p.val)) t₀),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ H₀) ∧ (    (∀ j : ℕ, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*(sigma^j*rho₀)) ×ˢ
        Ioo (t₀-2*(c*((1-eta)^j*H₀)^(2-p.val)*(sigma^j*rho₀)^p.val)) t₀),
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)^j*H₀) ∧
    (∀ j : ℕ, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*(sigma^j*rho₀)) ×ˢ
        Ioo (t₀-2*(c*((1-eta)^j*H₀)^(2-p.val)*(sigma^j*rho₀)^p.val)) t₀),
      0 ≤ (1-eta)^j*H₀ - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z) ∧
    (∀ j : ℕ,     let H : ℝ := (1-eta)^j*H₀
    let r : ℝ := sigma^j*rho₀
    let T : ℝ := c*H^(2-p.val)*r^p.val
    let rNext : ℝ := sigma^(j+1)*rho₀
    let TNext : ℝ := c*((1-eta)^(j+1)*H₀)^(2-p.val)*rNext^p.val
    (    (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r ∩ {y : PParabolic.Space n |
      ∀ i, 0 < sign i*(y i-x₀ i) ∧ sign i*(y i-x₀ i) < rstar})).toReal =
        (1/2:ℝ)^n * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r)).toReal ∧
    ∃ s : ℕ → ℝ, StrictMono s ∧ Tendsto s atTop (𝓝 (t₀-T)) ∧
      (∀ m, t₀-2*T < s m ∧ s m < t₀-T ∧
        closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*r)) ×ˢ Icc (s m) (s m+T) ⊆ Q ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*r) ×ˢ Ioo (s m) (s m+T)),
          0 ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z) ∧
        Integrable (fun y : PParabolic.Space n => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m))
          (volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r)) ∧
        (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo (s m) (s m+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r,
            |(H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,t))-
              (H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m))|) < e*h) ∧
        (1/2:ℝ)^(n+1) * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r)).toReal ≤
          volume.real (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r ∩ {y | H ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m)}) ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (2*r) ×ˢ Ioo (s m+lambda*T) (s m+T)),
          eta*H ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z)) ∧
      Ioo (t₀-(1-lambda)*T) t₀ ⊆ ⋃ m, Ioo (s m+lambda*T) (s m+T) ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (2*r) ×ˢ Ioo (t₀-(1-lambda)*T) t₀),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)*H)) ∧
    16*rNext ≤ 2*r ∧ 2*TNext ≤ (1-lambda)*T ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*rNext) ×ˢ Ioo (t₀-2*TNext) t₀),
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)^(j+1)*H₀)))) := by
  intro N hp lo hi hnondeg hfaces D hD hDopen a b hab x₀ hx₀ t₀ ha₀ ht₀b k M hM
    Nbd hNopen hcenter u F G w hwLp hwContinuous d hdLp hwDerivative hdecomp hFsm hsource hbound hForder hDD36
  obtain ⟨R,hR,sign,rstar,hrstar,hsign,horth,hcenterQ,hQopen,hcompact,hinside,hbounded,
    hOriginal,hsub,hLocal,hGrad,hGradEq,hLeb,hsup⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_local_cylinder_repaired hn p hp lo hi hnondeg hfaces D hD hDopen a b hab x₀ hx₀
      t₀ ha₀ ht₀b k M hM Nbd hNopen hcenter u F G w hwLp hwContinuous d hdLp
      hwDerivative hdecomp hFsm hsource hbound hForder hDD36
  have hiter := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_local_iteration p hQopen D u k x₀ t₀ R M rstar sign
    eta delta epsilon bpos c lambda sigma heta heta1 hsigma hsigma8 hlambda0
    hR hM hrstar hcpos hcond hc hlambda hsign horth hLocal hLeb hsup rfl hbounded hGood hPOS
  have hzero : ∀ (H : ℝ) (y : PParabolic.Space n) (t : ℝ),
      (∀ i, 0 < sign i*(y i-x₀ i) ∧ sign i*(y i-x₀ i) < rstar) →
      H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,t) = H := by
    intro H y t hy
    simp [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation, horth y hy]
  obtain ⟨hH₀,rho₀,hrho₀,hrstar₀,hclosed,hinit,hall⟩ := hiter
  have hsigma1 : sigma ≤ 1 := by linarith
  have hextra := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_all_slice_donor_and_spatial_inclusion x₀ D u k eta sigma
    (2*M+|k|+1) rho₀ rstar sign hsigma hsigma1 hrho₀ hrstar₀ hsign horth
  exact ⟨R,hR,sign,rstar,hrstar,hsign,horth,hzero,hQopen,hcompact,hinside,hOriginal,
    hsub,hLocal,hGrad,hLeb,hsup,hH₀,rho₀,hrho₀,hrstar₀,hextra,hclosed,hinit,hall⟩
end Wiener.Resolutivity.Dirichlet
