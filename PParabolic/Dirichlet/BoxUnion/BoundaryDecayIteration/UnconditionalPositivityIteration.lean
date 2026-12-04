/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.BoundaryLimitSource
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.SourceIterationRepaired
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.StageBuilder
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.SingleStage
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
open Classical

/-- Both source boundary limits hold without an additional cylinder hypothesis. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_decay_family_unconditional {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (ι : Type*) (N : ℕ) (lo hi : Fin N → PParabolic.Space n)
        (_hnondeg : ∀ j i, lo j i < hi j i)
        (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
          if q.2 then hi q.1 i else lo q.1 i))
        (D : Set (PParabolic.Space n))
        (_hD : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
        (hDopen : IsOpen D) (a b : ℝ) (_hab : a < b)
        (x₀ : PParabolic.Space n) (_hx₀ : x₀ ∈ frontier D)
        (t₀ : ℝ) (_ha₀ : a < t₀) (_ht₀b : t₀ < b)
        (k M : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ)) (_hNopen : IsOpen Nbd)
    (_hcenter : (x₀,t₀) ∈ Nbd)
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
    (_hwcont : ∀ i, ContinuousOn
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t)) (Set.Icc a b))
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
    
    
 :
    (∀ e : ℝ, 0 < e → ∃ r₀ : ℝ, 0 < r₀ ∧
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) → ∀ i, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r ×ˢ Ioo (t₀-r) (t₀+r)), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ e) ∧
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) → ∀ i, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r ×ˢ Ioo (t₀-r) (t₀+r)),
          (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ e)) ∧
    ((∀ i, ∀ z ∈ (((frontier D ×ˢ Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    ((∀ i, ∀ z ∈ (((frontier D ×ˢ Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (if z.1 ∈ D then max (k-u i z) 0 else 0))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) := by
  have hStageUp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_stage_family_from_source hn p N lo hi _hnondeg _hfaces D _hD hDopen
    a b _hab k (max M 0) Nbd u F G w d
    (fun i z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1)
  have hStageDown := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_stage_family_from_source hn p N lo hi _hnondeg _hfaces D _hD hDopen
    a b _hab (-k) (max M 0) Nbd (fun i z => -u i z) (fun i z => -F i z)
    (fun i z => -G i z) (fun i t => -w i t) (fun i t => -d i t)
    (fun i z => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1)
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_decay_family hn p ι N lo hi _hnondeg _hfaces D _hD hDopen a b _hab
    x₀ _hx₀ t₀ _ha₀ _ht₀b k M Nbd _hNopen _hcenter u F G w d _hboch _hcoherent _hweak
    _hbound _hFsm _hwlp _hwcont _hdlp _hderiv _hdecomp hStageUp hStageDown


/-- The source boundary-limit estimate. -/
private theorem dd34_boundary_limit_source_family_unconditional {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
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
      ∀ (ι : Type*) (N : ℕ) (lo hi : Fin N → PParabolic.Space n)
        (_hnondeg : ∀ j i, lo j i < hi j i)
        (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
          if q.2 then hi q.1 i else lo q.1 i))
        (D : Set (PParabolic.Space n))
        (_hD : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
        (hDopen : IsOpen D) (a b : ℝ) (_hab : a < b)
        (x₀ : PParabolic.Space n) (_hx₀ : x₀ ∈ frontier D)
        (t₀ : ℝ) (_ha₀ : a < t₀) (_ht₀b : t₀ < b)
        (k M : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ)) (_hNopen : IsOpen Nbd)
    (_hcenter : (x₀,t₀) ∈ Nbd)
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
    (_hwcont : ∀ i, ContinuousOn
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t)) (Set.Icc a b))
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
    
    
,
    ∃ (Q : Set (PParabolic.Space n × ℝ)) (R : ℝ) (sign : Fin n → ℝ) (rstar : ℝ),
      (Nonempty ι → max M 0 = M) ∧
      0 < R ∧ 0 < rstar ∧
      Q = PParabolic.spaceTimeCylinder (Metric.ball x₀ R) (t₀-R) (t₀+R) ∧
      IsOpen Q ∧ IsCompact (closure Q) ∧
      closure Q ⊆ Nbd ∩ (Set.univ ×ˢ Ioo a b) ∧
      (∀ i, sign i = -1 ∨ sign i = 1) ∧
      (∀ y : PParabolic.Space n, (∀ i, 0 < sign i*(y i-x₀ i) ∧
        sign i*(y i-x₀ i) < rstar) → y ∉ D) ∧
    ∃ rho₀ : ℝ, 0 < rho₀ ∧ 16*rho₀ < rstar ∧
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*rho₀) ×ˢ
        Ioo (t₀-2*(c*(2*(max M 0)+|k|+1)^(2-p.val)*rho₀^p.val)) t₀) ⊆
        PParabolic.spaceTimeCylinder (Metric.ball x₀ (R/4)) (t₀-R/4) (t₀+R/4) ∧
      (    let H₀ : ℝ := 2*(max M 0)+|k|+1
    let Tj : ℕ → ℝ := fun j => c*((((1-eta)^j)*H₀)^(2-p.val))*((sigma^j*rho₀)^p.val)
    (∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 →
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*rho₀) ×ˢ Ioo (τ-2*(c*H₀^(2-p.val)*rho₀^p.val)) τ) ⊆ Q) ∧
    Tendsto Tj atTop (𝓝 0) ∧
    (∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 →
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) → ∀ i : ι, ∀ j : ℕ,
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ (1-eta)^j*H₀) ∧
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) → ∀ i : ι, ∀ j : ℕ,
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ),
          (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ (1-eta)^j*H₀)) ∧
    (∀ e : ℝ, 0 < e → ∃ j : ℕ, ∃ r₀ : ℝ,
      (1-eta)^j*H₀ < e ∧ 0 < Tj j ∧ Tj j/2 < R/4 ∧ 0 < r₀ ∧
      let τ : ℝ := t₀+Tj j/2
      τ ∈ Ioo (t₀-R/4) (t₀+R/4) ∧
      Ioo (τ-2*Tj j) τ = Ioo (t₀-3*Tj j/2) (t₀+Tj j/2) ∧
      (∀ r : ℝ, 0 < r → r < r₀ →
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r ×ˢ Ioo (t₀-r) (t₀+r) ⊆
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ) ∧
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r ×ˢ Ioo (t₀-r) (t₀+r)),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ e) ∧
      ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r ×ˢ Ioo (t₀-r) (t₀+r)),
          (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ e)) ∧
    ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), F i z ≤ k) → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    ((∀ i, ∀ z ∈ (((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F i z) → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (if z.1 ∈ D then max (k-u i z) 0 else 0))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0))) := by
  have hglobal := @PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_limit_source_family n hn p
  obtain ⟨eta,delta,epsilon,bpos,c,lambda,sigma,
      heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hbpos,hc,hlambda,hlambda1,
      hceq,hleq,hsigma,hsigma8,hcond,hPOS,hfamily⟩ := hglobal
  refine ⟨eta,delta,epsilon,bpos,c,lambda,sigma,heta,heta1,hdelta,hdelta1,
    hepsilon,hepsilon1,hbpos,hc,hlambda,hlambda1,hceq,hleq,hsigma,hsigma8,hcond,hPOS,?_⟩
  intro ι N lo hi hnondeg hfaces D hD hDopen a b hab x₀ hx₀ t₀ ha₀ ht₀b k M
    Nbd hNopen hcenter u F G w d hboch hcoherent hweak hbound hFsm hwlp hwcont
    hdlp hderiv hdecomp
  have hStageUp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_stage_family_from_source hn p N lo hi hnondeg hfaces D hD hDopen
    a b hab k (max M 0) Nbd u F G w d
    (fun i z => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1)
  have hStageDown := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_stage_family_from_source hn p N lo hi hnondeg hfaces D hD hDopen
    a b hab (-k) (max M 0) Nbd (fun i z => -u i z) (fun i z => -F i z)
    (fun i z => -G i z) (fun i t => -w i t) (fun i t => -d i t)
    (fun i z => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1)
  exact hfamily ι N lo hi hnondeg hfaces D hD hDopen a b hab x₀ hx₀ t₀ ha₀ ht₀b
    k M Nbd hNopen hcenter u F G w d hboch hcoherent hweak hbound hFsm hwlp hwcont
    hdlp hderiv hdecomp hStageUp hStageDown

private theorem dd34_local_cylinder_unconditional {n N : ℕ} (_hn : 1 ≤ n)
    (p : PParabolic.Exponent) (_hp : 1 < p.val)
    (lo hi : Fin N → PParabolic.Space n)
    (_hnondeg : ∀ j i, lo j i < hi j i)
    (hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (D : Set (PParabolic.Space n))
    (hD : D = ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j))
    (hDopen : IsOpen D)
    (a b : ℝ) (_hab : a < b)
    (x₀ : PParabolic.Space n) (hx₀ : x₀ ∈ frontier D)
    (t₀ : ℝ) (ha₀ : a < t₀) (ht₀b : t₀ < b)
    (k M : ℝ) (hM : 0 ≤ M)
    (Nbd : Set (PParabolic.Space n × ℝ)) (hNopen : IsOpen Nbd)
    (hcenter : (x₀,t₀) ∈ Nbd)
    (u F : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (w : ℝ → PParabolic.MixedGraph p hDopen)
    (hwLp : MemLp w p.q (volume.restrict (Set.Ioo a b)))
    (hwContinuous : ContinuousOn
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t)) (Set.Icc a b))
    (d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hDopen))
    (hdLp : MemLp d p.dual.q (volume.restrict (Set.Ioo a b)))
    (hwDerivative : ∀ (v : PParabolic.MixedGraph p hDopen)
        (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        (∫ t in Set.Ioo a b,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen v) * deriv φ t) =
        -(∫ t in Set.Ioo a b, d t v * φ t))
    (hdecomp : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b),
      u z = F z + PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w z.2) z.1)
    (hFsm : (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
        closure D ×ˢ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U))
    (hsource :
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
          (PParabolic.spaceTimeCylinder D a b) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) u G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.spaceTimeCylinder D a b),
        (∫ z in PParabolic.spaceTimeCylinder D a b,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = 0)
    (hbound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b), |u z| ≤ M)
    (hForder : ∀ z ∈
      ((frontier D ×ˢ Set.Icc a b) ∪ (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd,
      F z ≤ k)
     :
    ∃ r : ℝ, 0 < r ∧
      ∃ s : Fin n → ℝ, ∃ rstar : ℝ, 0 < rstar ∧
        (∀ i, s i = -1 ∨ s i = 1) ∧
        (∀ y : PParabolic.Space n,
          (∀ i, 0 < s i * (y i - x₀ i) ∧ s i * (y i - x₀ i) < rstar) → y ∉ D) ∧
        (x₀,t₀) ∈ PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r) ∧
        IsOpen (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r)) ∧
        IsCompact (closure (PParabolic.spaceTimeCylinder
          (Metric.ball x₀ r) (t₀-r) (t₀+r))) ∧
        closure (PParabolic.spaceTimeCylinder
          (Metric.ball x₀ r) (t₀-r) (t₀+r)) ⊆
          Nbd ∩ (Set.univ ×ˢ Set.Ioo a b) ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r)),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ M + |k|) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder D a b) u G ∧
        PParabolic.IsWeakSubsolution p
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r))
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r))
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r))
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k)
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D u k G) ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r)),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncationGradient D u k G z =
            if z.1 ∈ D ∧ k < u z then G z else 0) ∧
        (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
    ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ *
          ∫ t in Set.Ioo (s'-h) (s'+h),
            ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0))
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r))
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k) ∧
        (∀ H : ℝ, PParabolic.IsWeakSupersolution p
          (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r))
          (fun z => H - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z))  := by
  have hstage := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_single_stage_from_source _hn p N lo hi _hnondeg hfaces D hD hDopen
    a b _hab k M Nbd u F G w d
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_local_cylinder_repaired _hn p _hp lo hi _hnondeg hfaces D hD hDopen a b _hab
    x₀ hx₀ t₀ ha₀ ht₀b k M hM Nbd hNopen hcenter u F G w hwLp hwContinuous d
    hdLp hwDerivative hdecomp hFsm hsource hbound hForder hstage

private theorem dd34_positivity_iteration_unconditional {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    (∀ {n : ℕ} (p : PParabolic.Exponent)
      {Q : Set (PParabolic.Space n × ℝ)} (v : PParabolic.Space n × ℝ → ℝ)
      (_hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v)
      (x : PParabolic.Space n) {R a b : ℝ} (_hR : 0 < R) (_hab : a < b)
      (_hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder (Metric.ball x R) a b)))
      (_hinside : closure (PParabolic.spaceTimeCylinder (Metric.ball x R) a b) ⊆ Q),
      MemLp v p.q (volume.restrict (PParabolic.spaceTimeCylinder (Metric.ball x R) a b))) ∧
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
    ,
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
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)^(j+1)*H₀))))  := by
  have hglobal := @PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_positivity_iteration_repaired n hn p
  obtain ⟨hproduct,eta,delta,epsilon,bpos,c,lambda,sigma,
    heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hbpos,hc,hlambda,hlambda1,
    hceq,hleq,hsigma,hsigma8,hcond,hPOS,hiter⟩ := hglobal
  refine ⟨hproduct,eta,delta,epsilon,bpos,c,lambda,sigma,
    heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hbpos,hc,hlambda,hlambda1,
    hceq,hleq,hsigma,hsigma8,hcond,hPOS,?_⟩
  intro N hp lo hi hnondeg hfaces D hD hDopen a b hab x₀ hx₀ t₀ ha₀ ht₀b
    k M hM Nbd hNopen hcenter u F G w hwLp hwContinuous d hdLp hwDerivative
    hdecomp hFsm hsource hbound hForder
  have hstage := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_single_stage_from_source hn p N lo hi hnondeg hfaces D hD hDopen
    a b hab k M Nbd u F G w d
  exact hiter hp lo hi hnondeg hfaces D hD hDopen a b hab x₀ hx₀ t₀ ha₀ ht₀b
    k M hM Nbd hNopen hcenter u F G w hwLp hwContinuous d hdLp hwDerivative
    hdecomp hFsm hsource hbound hForder hstage

end Wiener.Resolutivity.Dirichlet
