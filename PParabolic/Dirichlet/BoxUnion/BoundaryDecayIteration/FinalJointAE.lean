/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.BoundaryLimitSourceJointAE
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.StageBuilderAE
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.UnconditionalPositivityIteration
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
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
open Classical

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_decay_family_unconditional_joint {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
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
    (rep : ι → PParabolic.Space n × ℝ → ℝ)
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
    (hUrep : ∀ i, (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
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
    (_hrepmeas : ∀ i, AEStronglyMeasurable (rep i)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)))
    (_hrepsec : ∀ i, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      rep i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t) x)
    (_hdecomp : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b), u i z = F i z + rep i z)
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
  have hStageUp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_stage_family_from_source_ae hn p N lo hi _hnondeg _hfaces D _hD hDopen
    a b _hab k (max M 0) Nbd u F G w d rep
  have hStageDown := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_stage_family_from_source_ae hn p N lo hi _hnondeg _hfaces D _hD hDopen
    a b _hab (-k) (max M 0) Nbd (fun i z => -u i z) (fun i z => -F i z)
    (fun i z => -G i z) (fun i t => -w i t) (fun i t => -d i t)
    (fun i z => -rep i z)
  have hglobal := @PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_limit_source_family_joint_ae n hn p
  obtain ⟨eta,delta,epsilon,bpos,c,lambda,sigma,
      heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hbpos,hc,hlambda,hlambda1,
      hceq,hleq,hsigma,hsigma8,hcond,hPOS,hfamily⟩ := hglobal
  have hnodedata := hfamily ι N lo hi _hnondeg _hfaces D _hD hDopen a b _hab
    x₀ _hx₀ t₀ _ha₀ _ht₀b k M Nbd _hNopen _hcenter u F G w d rep
    _hrepmeas _hrepsec _hboch _hcoherent _hweak _hbound _hFsm _hwlp Upath hUrep
    _hdlp _hderiv _hdecomp hStageUp hStageDown
  obtain ⟨Q,R,sign,rstar,hM,hR,hrstar,hQ,hopen,hcompact,hinside,hsign,horth,
    rho₀,hrho,hsmall,hbase,hwindow,hclock,hiter,hchoose,hupper,hlower⟩ := hnodedata
  refine ⟨?_,hupper,hlower⟩
  intro e he
  obtain ⟨j,r₀,hH,hT,hTR,hr₀,hτ,hends,hcontain,hup,hdown⟩ := hchoose e he
  exact ⟨r₀,hr₀,hup,hdown⟩

private theorem dd34_boundary_decay_family_unconditional_joint_compat {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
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
    (Upath : ι → PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUrep : ∀ i, (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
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
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0))  := by
  let rep : ι → PParabolic.Space n × ℝ → ℝ := fun i z =>
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i z.2) z.1
  have hrepmeas : ∀ i, AEStronglyMeasurable (rep i)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b)) := by
    intro i
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.sourceMixedInclusion_joint_measurable_of_source p hDopen a b
      (u i) (F i) (w i) (_hboch i) (_hFsm i) (_hdecomp i)
  have hrepsec : ∀ i, ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      rep i (x,t) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hDopen (w i t) x := by
    intro i
    exact Filter.Eventually.of_forall fun t =>
      Filter.Eventually.of_forall fun x => rfl
  have hdecompRep : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.spaceTimeCylinder D a b), u i z = F i z + rep i z := by
    exact _hdecomp
  exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_decay_family_unconditional_joint hn p ι N lo hi
    _hnondeg _hfaces D _hD hDopen a b _hab x₀ _hx₀ t₀ _ha₀ _ht₀b k M
    Nbd _hNopen _hcenter u F G w d rep _hboch _hcoherent _hweak _hbound _hFsm
    _hwlp Upath hUrep _hdlp _hderiv hrepmeas hrepsec hdecompRep
end Wiener.Resolutivity.Dirichlet
