/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.ResidualComposition
public import PParabolic.Equation.Weak.AveragedResidual.BackwardAverage
import Mathlib.Tactic
public import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
public import PParabolic.Equation.Analysis.SmoothApproximation.FiniteSelectionRealization
public import PParabolic.Equation.Weak.ResidualSource
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletEhrling
public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTimeCompactness
public import PParabolic.Equation.Analysis.SmoothApproximation.MeasurableSpatialCore
public import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
public import PParabolic.Equation.Analysis.AveragedSuperposition
public import PParabolic.Equation.Weak.WeakMinLimit
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import PParabolic.FunctionSpaces.TimeDependent.InitialApproximation
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import PParabolic.Analysis.FiniteMeasureNormConvergence
public import PParabolic.Analysis.SmoothApproximation.BoundedSpaceTimeL1
public import PParabolic.Equation.Analysis.SmoothApproximation.FiniteTimeSmoothing
public import PParabolic.Equation.Evolution.FluxProductBounds
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.Equation.Operator.MintyIdentification
public import PParabolic.Equation.Weak.RawEnergyAdapters
public import PParabolic.Equation.Weak.Testing.IntegralSections
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
public import PParabolic.FunctionSpaces.Analysis.SmoothApproximation.RadialCutoffs
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.FunctionSpaces.TimeDependent.AffineNormBounds
public import PParabolic.FunctionSpaces.TimeDependent.AffinePrimitive
public import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
public import PParabolic.FunctionSpaces.TimeDependent.TimeTranslationIntegrals
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! A fixed-width backward residual passes from genuine smooth tests to a
bounded capped test and its actual spatial gradient. -/
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Weak.AveragedResidual
open Wiener.LocalEnergy.Weak.Testing

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backward_residual_passes_to_bounded_capped_test
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T h : ℝ}
    (Q : PParabolic.Space n × ℝ → ℝ) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (R : PParabolic.Space n × ℝ → ℝ)
    (hQ : MemLp Q p.q ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hR : MemLp R p.dual.q ((volume.restrict D).prod volume))
    (hh : 0 < h)
    (hback : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (b+h) T),
      (∀ y, 0 ≤ φ.val y) →
      let μ := (volume.restrict D).prod (volume : Measure ℝ)
      let A := fun y : PParabolic.Space n × ℝ => h⁻¹*(Q y-Q (y.1,y.2-h))*φ.val y+
        (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2*
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R (y.1,t)) y.2*φ.val y
      Integrable A μ ∧ (∫ y, A y ∂μ) ≤ 0)
    (f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : MemLp f p.q ((volume.restrict D).prod volume))
    (hfdual : MemLp f p.dual.q ((volume.restrict D).prod volume))
    (hG : MemLp G p.q ((volume.restrict D).prod volume))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
      tsupport (v j) ⊆ PParabolic.spaceTimeCylinder D (b+h) T ∧ ∀ y, 0 ≤ v j y)
    (hvmem : ∀ j, MemLp (v j) p.q ((volume.restrict D).prod volume))
    (hvdual : ∀ j, MemLp (v j) p.dual.q ((volume.restrict D).prod volume))
    (hvt : Tendsto (fun j => eLpNorm (fun y => v j y-f y) p.q
      ((volume.restrict D).prod volume)) atTop (𝓝 0))
    (hvdual_t : Tendsto (fun j => eLpNorm (fun y => v j y-f y) p.dual.q
      ((volume.restrict D).prod volume)) atTop (𝓝 0))
    (hgradmem : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j)) p.q
      ((volume.restrict D).prod volume))
    (hgrad_t : ∀ i : Fin n, Tendsto (fun j => eLpNorm
      (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i-G y i) p.q
      ((volume.restrict D).prod volume)) atTop (𝓝 0)) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    Integrable (fun y => h⁻¹*(Q y-Q (y.1,y.2-h))*f y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
      (fun t => F i (y.1,t)) y.2 * G y i) μ) ∧
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R (y.1,t)) y.2*f y) μ ∧
    (∫ y, h⁻¹*(Q y-Q (y.1,y.2-h))*f y+
      (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2*G y i)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R (y.1,t)) y.2*f y ∂μ) ≤ 0 := by
  dsimp only
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let A : PParabolic.Space n × ℝ → ℝ := fun y => h⁻¹*(Q y-Q (y.1,y.2-h))
  let FH : Fin n → PParabolic.Space n × ℝ → ℝ := fun i y =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2
  let RH : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R (y.1,t)) y.2
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hQshift : MemLp (fun y : PParabolic.Space n × ℝ => Q (y.1,y.2-h)) p.q μ :=
    hQ.comp_measurePreserving
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving (volume.restrict D) (-h))
  have hA : MemLp A p.q μ := by
    exact (hQ.sub hQshift).const_smul h⁻¹
  have hFH : ∀ i, MemLp (FH i) p.dual.q μ := by
    intro i
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p.dual (hF i) hh
  have hRH : MemLp RH p.dual.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p.dual hR hh
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hAconv := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    (by simpa only [PParabolic.Exponent.dual_dual] using hA) hfdual hvdual hvdual_t
  have hRconv := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    hRH hf hvmem hvt
  have hFconv (i : Fin n) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    (hFH i) (hG.eval_piLp i) (fun j => (hgradmem j).eval_piLp i) (hgrad_t i)
  have hsumF := tendsto_finsetSum Finset.univ (fun i _ => hFconv i)
  have htarget : Integrable (fun y => A y*f y) μ := hA.integrable_mul hfdual
  have htargetR : Integrable (fun y => RH y*f y) μ := hRH.integrable_mul hf
  have htargetF (i : Fin n) : Integrable (fun y => FH i y*G y i) μ :=
    (hFH i).integrable_mul (hG.eval_piLp i)
  have hseqA (j : ℕ) : Integrable (fun y => A y*v j y) μ :=
    hA.integrable_mul (hvdual j)
  have hseqR (j : ℕ) : Integrable (fun y => RH y*v j y) μ :=
    hRH.integrable_mul (hvmem j)
  have hseqF (j : ℕ) (i : Fin n) : Integrable
      (fun y => FH i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i) μ :=
    (hFH i).integrable_mul ((hgradmem j).eval_piLp i)
  let htest : ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (b+h) T) :=
    fun j => ⟨v j, (hv j).1, (hv j).2.1, (hv j).2.2.1⟩
  have hbackj (j : ℕ) :
      (∫ y, A y*v j y+(∑ i, FH i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i)-RH y*v j y ∂μ) ≤ 0 := by
    have hφ0 : ∀ y, 0 ≤ (htest j).val y := by
      intro y
      dsimp only [htest]
      exact (hv j).2.2.2 y
    have hbj := hback (htest j) hφ0
    exact hbj.2
  have hsplit (j : ℕ) :
      (∫ y, A y*v j y+(∑ i, FH i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i)-RH y*v j y ∂μ) =
        (∫ y, A y*v j y ∂μ)+
        (∑ i, ∫ y, FH i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i ∂μ)-
        (∫ y, RH y*v j y ∂μ) := by
    have hFint : Integrable (fun y => ∑ i, FH i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i) μ :=
      integrable_finsetSum Finset.univ (fun i _ => hseqF j i)
    rw [integral_sub (f := fun y => A y*v j y+
        ∑ i, FH i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i)
        (g := fun y => RH y*v j y) ((hseqA j).add hFint) (hseqR j),
      integral_add (f := fun y => A y*v j y)
        (g := fun y => ∑ i, FH i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i) (hseqA j) hFint,
      integral_finsetSum Finset.univ (fun i _ => hseqF j i)]
  have hterm : Tendsto (fun j =>
      (∫ y, A y*v j y ∂μ)+
        (∑ i, ∫ y, FH i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i ∂μ)-
        (∫ y, RH y*v j y ∂μ)) atTop
      (𝓝 ((∫ y, A y*f y ∂μ)+
        (∑ i, ∫ y, FH i y*G y i ∂μ)-
        (∫ y, RH y*f y ∂μ))) := by
    simpa only using hAconv.add hsumF |>.sub hRconv
  have hnonpos : ((∫ y, A y*f y ∂μ)+
        (∑ i, ∫ y, FH i y*G y i ∂μ)-
        (∫ y, RH y*f y ∂μ)) ≤ 0 := by
    apply le_of_tendsto hterm
    filter_upwards with j
    rw [← hsplit j]
    exact hbackj j
  have hsplitTarget :
      (∫ y, A y*f y+(∑ i, FH i y*G y i)-RH y*f y ∂μ) =
        (∫ y, A y*f y ∂μ)+
        (∑ i, ∫ y, FH i y*G y i ∂μ)-
        (∫ y, RH y*f y ∂μ) := by
    have hFint : Integrable (fun y => ∑ i, FH i y*G y i) μ :=
      integrable_finsetSum Finset.univ (fun i _ => htargetF i)
    rw [integral_sub (f := fun y => A y*f y+
        ∑ i, FH i y*G y i)
        (g := fun y => RH y*f y) (htarget.add hFint) htargetR,
      integral_add (f := fun y => A y*f y)
        (g := fun y => ∑ i, FH i y*G y i) htarget hFint,
      integral_finsetSum Finset.univ (fun i _ => htargetF i)]
  refine ⟨htarget, htargetF, htargetR, ?_⟩
  rw [hsplitTarget]
  exact hnonpos

end Wiener.LocalEnergy.Weak.AveragedResidual
