/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.JointTimeIdentity
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.CappedTestData
public import PParabolic.Regularity.Analysis.SmoothApproximation.MixedZeroTrace
import Mathlib.Tactic
public import PParabolic.Regularity.Singular.Extinction.BarrierEquation
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.MixedResidual
public import PParabolic.Regularity.Singular.Comparison.OrderedLateral
public import PParabolic.Regularity.Singular.Lower.BallBoundary
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty


/-! The actual bounded capped backward test is approximated by one sequence
of nonnegative smooth tests with the same cap.  -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Evolution.Penalty
open LocalEnergy.Weak LocalEnergy.Weak.Testing

/-- The zero-trace profile w represents the positive part of the actual
backward mean. The same nonnegative capped sequence approximates its value,
physical spatial gradient, and literal joint time derivative. -/
theorem _root_.PParabolic.Regularity.Internal.Evolution.Penalty.exists_smooth_capped_backward_test
    {n : ℕ} {hn : 2 ≤ n} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T a c : ℝ) (hba : b < a) (hac : a < c) (hcT : c < T)
    (V : PParabolic.Space n × ℝ → ℝ) (hV : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (B : ℝ) (hB : 0 ≤ B) (hVB : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖V z‖ ≤ B)
    {h : ℝ} (hh : 0 < h) (w : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hH : MemLp H p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hsec : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (x,s)) t) 0) ∧
      ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t)))
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hsη : tsupport η ⊆ Icc a c)
    (k : ℝ) (hk : 0 ≤ k) :
    let W := fun z : PParabolic.Space n × ℝ =>
      max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (z.1,s)) z.2) 0
    let f := fun z : PParabolic.Space n × ℝ => η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z)
    let g := fun z : PParabolic.Space n × ℝ => η z.2 • (if 0 < W z ∧ W z ≤ k then H z else 0)
    let q := fun z : PParabolic.Space n × ℝ => deriv (fun t => f (z.1,t)) z.2
    ∃ (a' c' : ℝ) (v : ℕ → PParabolic.Space n × ℝ → ℝ), b < a' ∧ a' < c' ∧ c' < T ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
        tsupport (v j) ⊆ D ×ˢ Icc a' c' ∧ ∀ z, |v j z| ≤ k) ∧
      Tendsto (fun j => eLpNorm (fun z => v j z-f z) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun j => eLpNorm
        (fun z => fderiv ℝ (v j) z (PParabolic.FunctionSpaces.Internal.basisVec i,0)-g z i) p.q
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0)) ∧
      Tendsto (fun j => eLpNorm (fun z => fderiv ℝ (v j) z (0,1)-q z) 1
        (volume.restrict (D ×ˢ Ioo b T))) atTop (𝓝 0) ∧
      (∀ j z, 0 ≤ v j z) := by
  dsimp only
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let W := fun z : PParabolic.Space n × ℝ =>
    max (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun s => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T V (z.1,s)) z.2) 0
  let f := fun z : PParabolic.Space n × ℝ => η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z)
  let g := fun z : PParabolic.Space n × ℝ => η z.2 • (if 0 < W z ∧ W z ≤ k then H z else 0)
  let q := fun z : PParabolic.Space n × ℝ => deriv (fun t => f (z.1,t)) z.2
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hVp : MemLp V p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := MemLp.of_bound hV B hVB
  have hWfull := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage (volume.restrict D) p
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp V hVp) hh
  have hmeasure : volume.restrict (D ×ˢ Ioo b T) = μ.restrict (univ ×ˢ Ioo b T) := by
    dsimp only [μ]
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ]
  have hle : volume.restrict (D ×ˢ Ioo b T) ≤ μ := by
    rw [hmeasure]
    exact Measure.restrict_le_self
  have hW : AEStronglyMeasurable W (volume.restrict (D ×ˢ Ioo b T)) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable (hWfull.mono_measure hle).aestronglyMeasurable
  obtain ⟨hf,hg,hfb,hslices,hsupport⟩ := PParabolic.Existence.Internal.Evolution.Penalty.capped_backward_test_spatial_data
    b T a c hba hac hcT w W H hW hH hsec η hη.continuous hη01 hsη k hk
  have ht0 := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.capped_backward_test_joint_time_identity_of_bound hb b T (hba.trans (hac.trans hcT))
    V hV B hB hVB hh k hk η hη hcη hη01
  have ht : Integrable q (volume.restrict (D ×ˢ Ioo b T)) ∧
      ∀ φ : PParabolic.Space n × ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
        (∫ z, f z*fderiv ℝ φ z (0,1) ∂volume.restrict (D ×ˢ Ioo b T)) =
          -(∫ z, q z*φ z ∂volume.restrict (D ×ˢ Ioo b T)) := by
    simpa only [q,f,W,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_assoc,max_self] using ht0
  obtain ⟨hqi,htime⟩ := ht
  have hApprox0 := PParabolic.Regularity.Internal.exists_bounded_smooth_mixed_zeroTrace_approximation p ho hb b T
    (hba.trans (hac.trans hcT)) f g q k hk
  have hApprox1 := hApprox0 hf hg hqi (hfb.mono fun _ hz => hz.2) hslices hsupport htime
  obtain ⟨a',c',v,hba',ha'c',hc'T,hv,hvf,hvg,hvq,hvpos⟩ := hApprox1
  exact ⟨a',c',v,hba',ha'c',hc'T,hv,hvf,hvg,hvq,hvpos (hfb.mono fun _ hz => hz.1)⟩

end Wiener.Evolution.Penalty
