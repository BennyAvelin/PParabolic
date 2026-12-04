/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ExcessL1Contraction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Wiener.Evolution Wiener.BoundaryTrace

/-- The full original-data tested endpoint package, including its comparison
witness, together with the pointwise limit of the sign-test primitives. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.excess_l1_contraction_whole_original_data
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T)
    (c H : ℝ) (hc : 0 ≤ c) (hcH : c < H)
    (u0 : PParabolic.Space n → ℝ) (hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T)
    (zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R))
    (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R))
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (henergy : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp) u zu du)
    (hequ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp) f zu du)
    (hinitial : (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)] u0)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ u.interior t x ∧ u.interior t x ≤ H)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T))
    (hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T, 0 ≤ f y) :
    (let hpH : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
          2 * (n : ℝ) / ((n : ℝ) + 1) :=
        (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
      exact hcmp.trans hp
    ∃ (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T)
      (zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R))
      (dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH v zv dv ∧
      (∃ k : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T,
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH v k ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          k t x = H) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure (PParabolic.euclideanBall (n := n) R),
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
            (zv t) ξ = H) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          c ≤ v t x ∧ v t x ≤ H) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x = max (u0 x) c)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        0 ≤ u t x ∧ u t x ≤ H) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        max (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x - v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) 0 = 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∃ P : PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
          P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zu t - zv t) ∧
          P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) ∧
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) P = 0) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH (u-v) (fun t => du t-dv t) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ φ : PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R),
        (du t-dv t) φ + ∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((zu t).val.snd x) - PParabolic.Equation.pFlux p ((zv t).val.snd x)) (φ.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R) =
        ∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpH φ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH
        (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => 0) zv dv ∧
      ∃ (hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∃ P : PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
          P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zu t-zv t) ∧
          P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)),
        Nonempty (Σ htests : PParabolic.Boundary.Internal.Necessity.SourceSignTestAdmissibility
            (hn := hn) (hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
            (u-v) zu zv hpH hpositive,
          PParabolic.Boundary.Internal.Necessity.SourceSignTestedEndpoint hpH hbt (u-v) zu zv (fun t => du t-dv t) f
            hpositive htests) ∧
        (∀ k : ℕ,
          (∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (u-v) t x)
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T) ∧
        (∫ x, max (((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T)
            (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x) 0 ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) ≤
          ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T) ∧
    (∀ s : ℝ,
      Tendsto (fun k : ℕ => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k s) atTop (𝓝 (max s 0))) := by
  refine ⟨PParabolic.Boundary.Internal.Necessity.excess_choose_nondecreasing_functions_and_fatou n hn p hp hp2 R hR b T hbt
      c H hc hcH u0 hu0 u zu du f henergy hequ hinitial hbound hf hf0, ?_⟩
  exact fun s => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_tendsto_positivePart s

end Wiener.Necessity
