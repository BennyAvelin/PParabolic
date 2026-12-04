/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.BackwardResidual
public import PParabolic.Equation.Weak.AveragedResidual.FluxLimit
public import PParabolic.Equation.Weak.Renormalized.MixedResidual
import Mathlib.Tactic

/-! Composition of the original backward finite-difference residual with a
bounded smooth mixed-zero-trace approximation of the capped test. -/
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.LocalEnergy.Weak.Testing
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Weak.AveragedResidual

/-- A backward residual inequality extends to a bounded capped mixed test when
its smooth approximants converge in the actual conjugate pairing classes.
The theorem retains the backward finite-difference coefficients and does not
replace them by a limiting distribution. -/
private theorem backward_residual_passes_to_mixed_capped_test
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T h : ℝ}
    (Q : PParabolic.Space n × ℝ → ℝ) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (R : PParabolic.Space n × ℝ → ℝ)
    (hQ : MemLp Q p.q ((volume.restrict D).prod volume))
    (hQi : Integrable Q ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hR : MemLp R p.dual.q ((volume.restrict D).prod volume))
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
        (∑ i, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-R y*φ.val y
        ∂(volume.restrict D).prod volume) ≤ 0)
    (hh : 0 < h)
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
    Integrable (fun y => h⁻¹*(Q y-Q (y.1,y.2-h))*f y)
      ((volume.restrict D).prod volume) ∧
    (∀ i, Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2 * G y i)
      ((volume.restrict D).prod volume)) ∧
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R (y.1,t)) y.2*f y)
      ((volume.restrict D).prod volume) ∧
    (∫ y, h⁻¹*(Q y-Q (y.1,y.2-h))*f y+
      (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2*G y i)-
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R (y.1,t)) y.2*f y
      ∂(volume.restrict D).prod volume) ≤ 0 := by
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
  have hseqA (j : ℕ) : Integrable (fun y => A y*v j y) μ := hA.integrable_mul (hvdual j)
  have hseqR (j : ℕ) : Integrable (fun y => RH y*v j y) μ := hRH.integrable_mul (hvmem j)
  have hseqF (j : ℕ) (i : Fin n) : Integrable
      (fun y => FH i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i) μ :=
    (hFH i).integrable_mul ((hgradmem j).eval_piLp i)
  let htest : ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (b+h) T) :=
    fun j => ⟨v j, (hv j).1, (hv j).2.1, (hv j).2.2.1⟩
  have hback (j : ℕ) :
      (∫ y, A y*v j y+(∑ i, FH i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i)-RH y*v j y ∂μ) ≤ 0 := by
    have hφ0 : ∀ y, 0 ≤ (htest j).val y := by
      intro y
      dsimp only [htest]
      exact (hv j).2.2.2 y
    have hhj := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backwardDifference_forced_residual p Q F R hQ hQi hF hR hres hh
      (htest j) hφ0
    have hhjle := hhj.2
    dsimp only [A,FH,RH,htest] at hhjle
    exact hhjle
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
    exact hback j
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
  refine ⟨htarget,htargetF,htargetR,?_⟩
  rw [hsplitTarget]
  exact hnonpos

end Wiener.LocalEnergy.Weak.AveragedResidual
end
