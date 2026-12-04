/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.BoundaryLimitSource
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.SignedLocalJointAE
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.NegDataAE
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.FixedConditionalBoundary
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.SignProduct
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

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_fixed_signed_source_boundary_from_cylinder_joint_ae {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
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
    ∀ (hDopen : IsOpen D) (a b : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ))
    (u F : ι → PParabolic.Space n × ℝ → ℝ)
    (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (w : ι → ℝ → PParabolic.MixedGraph p hDopen)
    (d : ι → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hDopen))
    (rep : ι → PParabolic.Space n × ℝ → ℝ)
    (_hrepmeas : ∀ i, AEStronglyMeasurable (rep i)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b)))
    (_hrepsec : ∀ i, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        rep i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t) x)
    (_hboch : ∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a b) (u i))
    (_hcoherent : ∀ i, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D a b) (u i) (G i))
    (_hweak : ∀ i, ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D a b),
      (∫ z in PParabolic.spaceTimeCylinder D a b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u i) (G i) φ z) = 0)
    (_hbound : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b), |u i z| ≤ M)
    (_hFsm : ∀ i, ∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    (_hwlp : ∀ i, MemLp (w i) p.q (volume.restrict (Set.Ioo a b)))
    (Upath : ι → PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (_hUrep : ∀ i, (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (Upath i).interior)
    (_hdlp : ∀ i, MemLp (d i) p.dual.q (volume.restrict (Set.Ioo a b)))
    (_hderiv : ∀ i, ∀ (v : PParabolic.MixedGraph p hDopen) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      (∫ t in Set.Ioo a b,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
        -(∫ t in Set.Ioo a b, d i t v * φ t))
    (_hdecomp : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b), u i z = F i z + rep i z)
    (_hStageUp : ∀ i : ι,
        (PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
            (PParabolic.spaceTimeCylinder D a b) (u i) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.spaceTimeCylinder D a b) (u i) (G i) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder D a b),
            (∫ z in PParabolic.spaceTimeCylinder D a b,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u i) (G i) φ z) = 0)) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b), |u i z| ≤ M) →
        (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
          closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F i) U) →
        MemLp (w i) p.q (volume.restrict (Set.Ioo a b)) →
        (Ui : PParabolic.FunctionSpaces.Evolution.HPath D a b) →
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t.val)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure a b] Ui.interior →
        MemLp (d i) p.dual.q (volume.restrict (Set.Ioo a b)) →
        (∀ (v : PParabolic.MixedGraph p hDopen) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          (∫ t in Set.Ioo a b,
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
            -(∫ t in Set.Ioo a b, d i t v * φ t)) →
        AEStronglyMeasurable (rep i)
          ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, rep i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t) x) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b),
          u i z = F i z + rep i z) →
        (∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪
          (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) →
        ∀ (Q : Set (PParabolic.Space n × ℝ)), IsOpen Q →
          (∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
            Q = PParabolic.spaceTimeCylinder X l r) →
          IsCompact (closure Q) →
          closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Set.Ioo a b) →
          (∀ z ∈ ((frontier D ×ˢ Set.Ioo a b) ∩ Q), F i z ≤ k) →
          PParabolic.IsWeakSubsolution p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k)
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D (u i) k (G i)) ∧
          (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D (u i) k (G i) z =
              if z.1 ∈ D ∧ k < u i z then G i z else 0) ∧
          (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
            ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
              Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
              ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
                Tendsto (fun h : ℝ => (2*h)⁻¹ *
                  ∫ t in Set.Ioo (s'-h) (s'+h),
                    ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
                  (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
            (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z)))
    (_hStageDown : ∀ i : ι,
        (PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
            (PParabolic.spaceTimeCylinder D a b) ((fun i z => -u i z) i) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.spaceTimeCylinder D a b) ((fun i z => -u i z) i) ((fun i z => -G i z) i) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder D a b),
            (∫ z in PParabolic.spaceTimeCylinder D a b,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p ((fun i z => -u i z) i) ((fun i z => -G i z) i) φ z) = 0)) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b), |(fun i z => -u i z) i z| ≤ M) →
        (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
          closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) ((fun i z => -F i z) i) U) →
        MemLp ((fun i t => -w i t) i) p.q (volume.restrict (Set.Ioo a b)) →
        (Uneg : PParabolic.FunctionSpaces.Evolution.HPath D a b) →
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen ((fun i t => -w i t) i t.val)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure a b] Uneg.interior →
        MemLp ((fun i t => -d i t) i) p.dual.q (volume.restrict (Set.Ioo a b)) →
        (∀ (v : PParabolic.MixedGraph p hDopen) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          (∫ t in Set.Ioo a b,
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen ((fun i t => -w i t) i t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
            -(∫ t in Set.Ioo a b, (fun i t => -d i t) i t v * φ t)) →
        AEStronglyMeasurable (fun z => -rep i z)
          ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, -rep i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (-w i t) x) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b),
          -u i z = -F i z + -rep i z) →
        (∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪
          (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), (fun i z => -F i z) i z ≤ (-k)) →
        ∀ (Q : Set (PParabolic.Space n × ℝ)), IsOpen Q →
          (∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
            Q = PParabolic.spaceTimeCylinder X l r) →
          IsCompact (closure Q) →
          closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Set.Ioo a b) →
          (∀ z ∈ ((frontier D ×ˢ Set.Ioo a b) ∩ Q), (fun i z => -F i z) i z ≤ (-k)) →
          PParabolic.IsWeakSubsolution p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k))
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D ((fun i z => -u i z) i) (-k) ((fun i z => -G i z) i)) ∧
          (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D ((fun i z => -u i z) i) (-k) ((fun i z => -G i z) i) z =
              if z.1 ∈ D ∧ (-k) < (fun i z => -u i z) i z then (fun i z => -G i z) i z else 0) ∧
          (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
            ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
              Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
              ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
                Tendsto (fun h : ℝ => (2*h)⁻¹ *
                  ∫ t in Set.Ioo (s'-h) (s'+h),
                    ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
                  (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
            (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k) z)))
    (_hQcyl : ∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
      Q = PParabolic.spaceTimeCylinder X l r)
    (_hQcompact : IsCompact (closure Q))
    (_hQinside : closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Ioo a b)),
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
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) → ∀ i : ι, ∀ j : ℕ,
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ (1-eta)^j*H₀) ∧
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) → ∀ i : ι, ∀ j : ℕ,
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
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ e) ∧
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)),
          (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ e)) ∧
    ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (if z.1 ∈ D then max (k-u i z) 0 else 0))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0))) := by
  have hglobal := @PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_fixed_conditional_boundary_limits n hn p
  obtain ⟨eta,delta,epsilon,bpos,c,lambda,sigma,
      heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hbpos,hc,hlambda,hlambda1,
      hceq,hleq,hsigma,hsigma8,hcond,hPOS,hfixed⟩ := hglobal
  refine ⟨eta,delta,epsilon,bpos,c,lambda,sigma,heta,heta1,hdelta,hdelta1,
    hepsilon,hepsilon1,hbpos,hc,hlambda,hlambda1,hceq,hleq,hsigma,hsigma8,hcond,hPOS,?_⟩
  intro ι Q hQopen x t₀ R rstar hR hrstar hQdef D k M hM sign hsign horth
    hDopen a b Nbd u F G w d rep _hrepmeas _hrepsec _hboch _hcoherent _hweak _hbound
    hFsm hwlp Upath _hUrep hdlp hderiv hdecomp hStageUp hStageDown hQcyl hQcompact hQinside
  have hlocal := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_signed_local_source_on_fixed_cylinder_joint_ae p D hDopen a b k M Nbd
    u F G w d rep _hrepmeas _hrepsec _hboch _hcoherent _hweak _hbound hFsm hwlp Upath
    _hUrep hdlp hderiv hdecomp hStageUp hStageDown hM Q hQopen hQcyl hQcompact hQinside
  apply hfixed ι Q hQopen x t₀ R rstar hR hrstar hQdef D k M hM sign hsign horth u
  · intro hu
    have hs := hlocal.1 hu
    exact ⟨fun i => (hs.2.1 i).2.1,
      fun i => (hs.2.1 i).2.2.2.2.1,
      fun i => (hs.2.1 i).2.2.2.2.2, hs.2.2⟩
  · intro hd
    have hs := hlocal.2 hd
    refine ⟨fun i => (hs.2.1 i).2.1,
      fun i => (hs.2.1 i).2.2.2.2.1,
      fun i => (hs.2.1 i).2.2.2.2.2, ?_⟩
    intro i
    simpa only [abs_neg] using hs.2.2 i

private theorem dd34_fixed_signed_source_boundary_from_cylinder_joint_ae_compat {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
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
    ∀ (hDopen : IsOpen D) (a b : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ))
    (u F : ι → PParabolic.Space n × ℝ → ℝ)
    (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (w : ι → ℝ → PParabolic.MixedGraph p hDopen)
    (d : ι → ℝ → StrongDual ℝ (PParabolic.MixedGraph p hDopen))
    (_hboch : ∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D a b) (u i))
    (_hcoherent : ∀ i, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D a b) (u i) (G i))
    (_hweak : ∀ i, ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D a b),
      (∫ z in PParabolic.spaceTimeCylinder D a b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u i) (G i) φ z) = 0)
    (_hbound : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b), |u i z| ≤ M)
    (_hFsm : ∀ i, ∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    (_hwlp : ∀ i, MemLp (w i) p.q (volume.restrict (Set.Ioo a b)))
    (Upath : ι → PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (_hUrep : ∀ i, (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (Upath i).interior)
    (_hdlp : ∀ i, MemLp (d i) p.dual.q (volume.restrict (Set.Ioo a b)))
    (_hderiv : ∀ i, ∀ (v : PParabolic.MixedGraph p hDopen) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      (∫ t in Set.Ioo a b,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
        -(∫ t in Set.Ioo a b, d i t v * φ t))
    (_hdecomp : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b),
      u i z = F i z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1)
    (_hStageUp : ∀ i : ι,
        (PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
            (PParabolic.spaceTimeCylinder D a b) (u i) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.spaceTimeCylinder D a b) (u i) (G i) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder D a b),
            (∫ z in PParabolic.spaceTimeCylinder D a b,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u i) (G i) φ z) = 0)) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b), |u i z| ≤ M) →
        (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
          closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F i) U) →
        MemLp (w i) p.q (volume.restrict (Set.Ioo a b)) →
        (Ui : PParabolic.FunctionSpaces.Evolution.HPath D a b) →
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t.val)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure a b] Ui.interior →
        MemLp (d i) p.dual.q (volume.restrict (Set.Ioo a b)) →
        (∀ (v : PParabolic.MixedGraph p hDopen) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          (∫ t in Set.Ioo a b,
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
            -(∫ t in Set.Ioo a b, d i t v * φ t)) →
        AEStronglyMeasurable ((fun i z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i)
          ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (fun i z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t) x) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b),
          u i z = F i z + (fun i z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i z) →
        (∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪
          (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) →
        ∀ (Q : Set (PParabolic.Space n × ℝ)), IsOpen Q →
          (∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
            Q = PParabolic.spaceTimeCylinder X l r) →
          IsCompact (closure Q) →
          closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Set.Ioo a b) →
          (∀ z ∈ ((frontier D ×ˢ Set.Ioo a b) ∩ Q), F i z ≤ k) →
          PParabolic.IsWeakSubsolution p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k)
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D (u i) k (G i)) ∧
          (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D (u i) k (G i) z =
              if z.1 ∈ D ∧ k < u i z then G i z else 0) ∧
          (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
            ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
              Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
              ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
                Tendsto (fun h : ℝ => (2*h)⁻¹ *
                  ∫ t in Set.Ioo (s'-h) (s'+h),
                    ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
                  (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k) ∧
          (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
            (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z)))
    (_hStageDown : ∀ i : ι,
        (PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
            (PParabolic.spaceTimeCylinder D a b) ((fun i z => -u i z) i) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.spaceTimeCylinder D a b) ((fun i z => -u i z) i) ((fun i z => -G i z) i) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder D a b),
            (∫ z in PParabolic.spaceTimeCylinder D a b,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p ((fun i z => -u i z) i) ((fun i z => -G i z) i) φ z) = 0)) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b), |(fun i z => -u i z) i z| ≤ M) →
        (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
          closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) ((fun i z => -F i z) i) U) →
        MemLp ((fun i t => -w i t) i) p.q (volume.restrict (Set.Ioo a b)) →
        (Uneg : PParabolic.FunctionSpaces.Evolution.HPath D a b) →
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen ((fun i t => -w i t) i t.val)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure a b] Uneg.interior →
        MemLp ((fun i t => -d i t) i) p.dual.q (volume.restrict (Set.Ioo a b)) →
        (∀ (v : PParabolic.MixedGraph p hDopen) (φ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          (∫ t in Set.Ioo a b,
            inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen ((fun i t => -w i t) i t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
            -(∫ t in Set.Ioo a b, (fun i t => -d i t) i t v * φ t)) →
        AEStronglyMeasurable ((fun i z => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i)
          ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (fun i z => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen ((fun i t => -w i t) i t) x) →
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder D a b),
          (fun i z => -u i z) i z = (fun i z => -F i z) i z + (fun i z => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1) i z) →
        (∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪
          (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), (fun i z => -F i z) i z ≤ (-k)) →
        ∀ (Q : Set (PParabolic.Space n × ℝ)), IsOpen Q →
          (∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
            Q = PParabolic.spaceTimeCylinder X l r) →
          IsCompact (closure Q) →
          closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Set.Ioo a b) →
          (∀ z ∈ ((frontier D ×ˢ Set.Ioo a b) ∩ Q), (fun i z => -F i z) i z ≤ (-k)) →
          PParabolic.IsWeakSubsolution p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k))
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D ((fun i z => -u i z) i) (-k) ((fun i z => -G i z) i)) ∧
          (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
            PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D ((fun i z => -u i z) i) (-k) ((fun i z => -G i z) i) z =
              if z.1 ∈ D ∧ (-k) < (fun i z => -u i z) i z then (fun i z => -G i z) i z else 0) ∧
          (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
            ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
              Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
              ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
                Tendsto (fun h : ℝ => (2*h)⁻¹ *
                  ∫ t in Set.Ioo (s'-h) (s'+h),
                    ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
                  (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k)) ∧
          (∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
            (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D ((fun i z => -u i z) i) (-k) z)))
    (_hQcyl : ∃ (X : Set (PParabolic.Space n)) (l r : ℝ), IsOpen X ∧ l < r ∧
      Q = PParabolic.spaceTimeCylinder X l r)
    (_hQcompact : IsCompact (closure Q))
    (_hQinside : closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Ioo a b)),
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
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) → ∀ i : ι, ∀ j : ℕ,
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ (1-eta)^j*H₀) ∧
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) → ∀ i : ι, ∀ j : ℕ,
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
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ e) ∧
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)),
          (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ e)) ∧
    ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (if z.1 ∈ D then max (k-u i z) 0 else 0))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0))) := by
  have hglobal := @PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_fixed_conditional_boundary_limits n hn p
  obtain ⟨eta,delta,epsilon,bpos,c,lambda,sigma,
      heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hbpos,hc,hlambda,hlambda1,
      hceq,hleq,hsigma,hsigma8,hcond,hPOS,hfixed⟩ := hglobal
  refine ⟨eta,delta,epsilon,bpos,c,lambda,sigma,heta,heta1,hdelta,hdelta1,
    hepsilon,hepsilon1,hbpos,hc,hlambda,hlambda1,hceq,hleq,hsigma,hsigma8,hcond,hPOS,?_⟩
  intro ι Q hQopen x t₀ R rstar hR hrstar hQdef D k M hM sign hsign horth
    hDopen a b Nbd u F G w d _hboch _hcoherent _hweak _hbound hFsm hwlp Upath _hUrep
    hdlp hderiv hdecomp hStageUp hStageDown hQcyl hQcompact hQinside
  let rep : ι → PParabolic.Space n × ℝ → ℝ := fun i z =>
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1
  have hrepmeas : ∀ i, AEStronglyMeasurable (rep i)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)) := by
    intro i
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_joint_measurable_of_source p hDopen a b
      (u i) (F i) (w i) (_hboch i) (hFsm i) (hdecomp i)
  have hrepsec : ∀ i, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, rep i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t) x := by
    intro i
    filter_upwards with t
    filter_upwards with x
    rfl
  have hdecompRep : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b), u i z = F i z + rep i z := by
    intro i
    simpa only [rep] using hdecomp i
  have hlocal := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_signed_local_source_on_fixed_cylinder_joint_ae p D hDopen a b k M Nbd
    u F G w d rep hrepmeas hrepsec _hboch _hcoherent _hweak _hbound hFsm hwlp Upath
    _hUrep hdlp hderiv hdecompRep hStageUp hStageDown hM Q hQopen hQcyl hQcompact hQinside
  apply hfixed ι Q hQopen x t₀ R rstar hR hrstar hQdef D k M hM sign hsign horth u
  · intro hu
    have hs := hlocal.1 hu
    exact ⟨fun i => (hs.2.1 i).2.1,
      fun i => (hs.2.1 i).2.2.2.2.1,
      fun i => (hs.2.1 i).2.2.2.2.2, hs.2.2⟩
  · intro hd
    have hs := hlocal.2 hd
    refine ⟨fun i => (hs.2.1 i).2.1,
      fun i => (hs.2.1 i).2.2.2.2.1,
      fun i => (hs.2.1 i).2.2.2.2.2, ?_⟩
    intro i
    simpa only [abs_neg] using hs.2.2 i

end Wiener.Resolutivity.Dirichlet
