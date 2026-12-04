/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.ForwardResidual
public import PParabolic.Equation.Weak.AveragedResidual.JointTimeIdentity
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! Backward averaging of the original forced joint residual. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.AveragedResidual
open Testing

private theorem time_neg_measurePreserving {n : ℕ} (D : Set (PParabolic.Space n)) :
    MeasurePreserving (fun y : PParabolic.Space n × ℝ => (y.1,-y.2))
      ((volume.restrict D).prod volume) ((volume.restrict D).prod volume) :=
  (MeasurePreserving.id (volume.restrict D)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))

private theorem time_neg_measurableEmbedding {n : ℕ} :
    MeasurableEmbedding (fun y : PParabolic.Space n × ℝ => (y.1,-y.2)) :=
  (Homeomorph.prodCongr (Homeomorph.refl (PParabolic.Space n)) (Homeomorph.neg ℝ)).measurableEmbedding

/-- Reflection of an actual compact joint test preserves its spatial support
and changes the open time interval to its literal reflected interval. -/
private theorem time_reflected_test_mem {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
    (fun y : PParabolic.Space n × ℝ => φ.val (y.1,-y.2)) ∈
      PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (-T) (-b)) := by
  let J := Homeomorph.prodCongr (Homeomorph.refl (PParabolic.Space n)) (Homeomorph.neg ℝ)
  refine ⟨φ.property.1.comp (contDiff_fst.prodMk contDiff_snd.neg),?_,?_⟩
  · change HasCompactSupport (φ.val ∘ J)
    exact φ.property.2.1.comp_homeomorph J
  · change tsupport (φ.val ∘ J) ⊆ PParabolic.spaceTimeCylinder D (-T) (-b)
    rw [tsupport_comp_eq_preimage]
    intro y hy
    have ht := φ.property.2.2 hy
    change (y.1,-y.2) ∈ PParabolic.spaceTimeCylinder D b T at ht
    refine ⟨ht.1,?_,?_⟩ <;> linarith only [ht.2.1,ht.2.2]

/-- Literal joint derivatives under time reflection, including the minus sign
on the time derivative and the unchanged physical spatial gradient. -/
private theorem time_reflected_test_derivatives {n : ℕ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => φ (z.1,-z.2)) y =
      -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,-y.2) ∧
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => φ (z.1,-z.2)) y =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,-y.2) := by
  let J : (PParabolic.Space n × ℝ) ≃L[ℝ] (PParabolic.Space n × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ (PParabolic.Space n)).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hd := (((hφ.differentiable (by simp)) (y.1,-y.2)).hasFDerivAt.comp y J.hasFDerivAt).fderiv
  change fderiv ℝ (fun z : PParabolic.Space n × ℝ => φ (z.1,-z.2)) y =
    (fderiv ℝ φ (y.1,-y.2)).comp J.toContinuousLinearMap at hd
  constructor
  · change fderiv ℝ (fun z : PParabolic.Space n × ℝ => φ (z.1,-z.2)) y (0,1) =
      -(fderiv ℝ φ (y.1,-y.2) (0,1))
    rw [hd]
    change fderiv ℝ φ (y.1,-y.2) (J (0,1)) = _
    have hJ : J (0,1) = -(0,1) := by simp [J]
    rw [hJ,map_neg]
  · apply PiLp.ext
    intro i
    change fderiv ℝ (fun z : PParabolic.Space n × ℝ => φ (z.1,-z.2)) y (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
      fderiv ℝ φ (y.1,-y.2) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [hd]
    change fderiv ℝ φ (y.1,-y.2) (J (PParabolic.FunctionSpaces.Internal.basisVec i,0)) = _
    have hJ : J (PParabolic.FunctionSpaces.Internal.basisVec i,0) = (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by simp [J]
    rw [hJ]

/-- Reflect the original distribution inequality. Only the time coefficient
changes sign; this is the original residual on reflected compact tests. -/
private theorem time_reflected_forced_residual
    {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (Q : PParabolic.Space n × ℝ → ℝ) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (R : PParabolic.Space n × ℝ → ℝ)
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
        (∑ i, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-R y*φ.val y
        ∂(volume.restrict D).prod volume) ≤ 0)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (-T) (-b))) (hφ : ∀ y, 0 ≤ φ.val y) :
    (∫ y, -(-Q (y.1,-y.2))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
      (∑ i, F i (y.1,-y.2)*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-R (y.1,-y.2)*φ.val y
      ∂(volume.restrict D).prod volume) ≤ 0 := by
  let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨fun y => φ.val (y.1,-y.2),by simpa only [neg_neg] using time_reflected_test_mem φ⟩
  have hψ0 : ∀ y, 0 ≤ ψ.val y := fun y => hφ (y.1,-y.2)
  let A := fun y : PParabolic.Space n × ℝ => -(-Q (y.1,-y.2))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
    (∑ i, F i (y.1,-y.2)*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-R (y.1,-y.2)*φ.val y
  calc
    (∫ y, A y ∂(volume.restrict D).prod volume) =
        ∫ y, A (y.1,-y.2) ∂(volume.restrict D).prod volume :=
      ((time_neg_measurePreserving D).integral_comp time_neg_measurableEmbedding A).symm
    _ = ∫ y, -Q y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val y+
        (∑ i, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y i)-R y*ψ.val y
        ∂(volume.restrict D).prod volume := by
      apply integral_congr_ae
      filter_upwards [] with y
      have ht := time_reflected_test_derivatives φ.property.1 y
      dsimp only [A,ψ]
      rw [ht.1,ht.2,neg_neg]
      ring_nf
    _ ≤ 0 := hres ψ hψ0

/-- The original forced residual gives the actual backward finite-difference
inequality on every joint test whose support stays after `b+h`. The averaged
flux and reaction are literal averages of the original fields. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backwardDifference_forced_residual
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b T h : ℝ}
    (Q : PParabolic.Space n × ℝ → ℝ) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (R : PParabolic.Space n × ℝ → ℝ)
    (hQ : MemLp Q p.q ((volume.restrict D).prod volume))
    (hQi : Integrable Q ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hR : MemLp R p.dual.q ((volume.restrict D).prod volume))
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y+
        (∑ i, F i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-R y*φ.val y
        ∂(volume.restrict D).prod volume) ≤ 0)
    (hh : 0 < h) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (b+h) T))
    (hφ : ∀ y, 0 ≤ φ.val y) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let A := fun y : PParabolic.Space n × ℝ => h⁻¹*(Q y-Q (y.1,y.2-h))*φ.val y+
      (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2*
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R (y.1,t)) y.2*φ.val y
    Integrable A μ ∧ (∫ y, A y ∂μ) ≤ 0 := by
  dsimp only
  let J := fun y : PParabolic.Space n × ℝ => (y.1,-y.2)
  let Qr := fun y : PParabolic.Space n × ℝ => -Q (J y)
  let Fr := fun i (y : PParabolic.Space n × ℝ) => F i (J y)
  let Rr := fun y : PParabolic.Space n × ℝ => R (J y)
  have hQr : MemLp Qr p.q ((volume.restrict D).prod volume) :=
    (hQ.comp_measurePreserving (Wiener.LocalEnergy.Weak.AveragedResidual.time_neg_measurePreserving D)).neg
  have hQri : Integrable Qr ((volume.restrict D).prod volume) :=
    ((Wiener.LocalEnergy.Weak.AveragedResidual.time_neg_measurePreserving D).integrable_comp_of_integrable hQi).neg
  have hFr : ∀ i, MemLp (Fr i) p.dual.q ((volume.restrict D).prod volume) :=
    fun i => (hF i).comp_measurePreserving (Wiener.LocalEnergy.Weak.AveragedResidual.time_neg_measurePreserving D)
  have hRr : MemLp Rr p.dual.q ((volume.restrict D).prod volume) :=
    hR.comp_measurePreserving (Wiener.LocalEnergy.Weak.AveragedResidual.time_neg_measurePreserving D)
  let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D (-T) (-b-h)) :=
    ⟨fun y => φ.val (J y),by
      simpa only [neg_add,sub_eq_add_neg] using Wiener.LocalEnergy.Weak.AveragedResidual.time_reflected_test_mem φ⟩
  obtain ⟨hA,hB,hL,hi⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifference_forced_residual p Qr Fr Rr hQr hQri hFr hRr
    (Wiener.LocalEnergy.Weak.AveragedResidual.time_reflected_forced_residual Q F R hres) hh ψ (fun y => hφ (J y))
  dsimp only at hB hL hi
  let A := fun y : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h Qr y*ψ.val y+
    (∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => Fr i (y.1,t)) y.2*
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val y i)-PParabolic.Analysis.Internal.movingTimeAverage h (fun t => Rr (y.1,t)) y.2*ψ.val y
  have hAi : Integrable A ((volume.restrict D).prod volume) :=
    (hA.add (integrable_finsetSum Finset.univ (fun i _ => hB i))).sub hL
  have he (y : PParabolic.Space n × ℝ) : A (J y) =
      h⁻¹*(Q y-Q (y.1,y.2-h))*φ.val y+
      (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2*
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)-
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => R (y.1,t)) y.2*φ.val y := by
    have hg := (Wiener.LocalEnergy.Weak.AveragedResidual.time_reflected_test_derivatives φ.property.1 (J y)).2
    dsimp only [ψ,J] at hg
    simp only [neg_neg] at hg
    dsimp only [A,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient,Qr,Fr,Rr,ψ,J]
    rw [hg]
    simp only [neg_neg]
    have hFavg (i : Fin n) : PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,-t)) (-y.2) =
        PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun t => F i (y.1,t)) y.2 :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected h (fun t => F i (y.1,t)) y.2).symm
    rw [(PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected h (fun t => R (y.1,t)) y.2).symm]
    simp_rw [hFavg]
    have ht : -(-y.2+h) = y.2-h := by ring
    rw [ht]
    ring_nf
  constructor
  · exact ((Wiener.LocalEnergy.Weak.AveragedResidual.time_neg_measurePreserving D).integrable_comp_of_integrable hAi).congr
      (Eventually.of_forall he)
  · rw [← integral_congr_ae (Eventually.of_forall he)]
    rw [(Wiener.LocalEnergy.Weak.AveragedResidual.time_neg_measurePreserving D).integral_comp Wiener.LocalEnergy.Weak.AveragedResidual.time_neg_measurableEmbedding A]
    exact hi

end Wiener.LocalEnergy.Weak.AveragedResidual
