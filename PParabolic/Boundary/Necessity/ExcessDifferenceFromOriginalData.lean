/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ExcessComparisonEquation
public import PParabolic.Equation.Replacement.Order.BoundaryNorm
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TracePositivity
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Wiener.Evolution Wiener.BoundaryTrace Wiener.Replacement
open Wiener.LocalEnergy.Singular.Lower

/-- Assuming `henergy`, `hequ`, `hinitial`, and `hbound`, construct a
comparison solution and derive the closed-time bound, initial order,
positive-part zero trace, and difference equation. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.excess_difference_from_original_data
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T)
    (c H : ℝ) (hc : 0 ≤ c) (hcH : c < H)
    (u0 : PParabolic.Space n → ℝ) (hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
    (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R))
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (henergy : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp) u zu du)
    (hequ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp) f zu du)
    (hinitial : (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] u0)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ u.interior t x ∧ u.interior t x ≤ H) :
    ∃ (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
      (zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
      (dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hp) v zv dv ∧
      (∃ k : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
            have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                2 * (n : ℝ) / ((n : ℝ) + 1) :=
              (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
            exact hcmp.trans hp) v k ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          k t x = H) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure (PParabolic.euclideanBall R),
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zv t) ξ = H) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          c ≤ v t x ∧ v t x ≤ H) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x = max (u0 x) c)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ u t x ∧ u t x ≤ H) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        max (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x - v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) 0 = 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∃ P : PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R),
          P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zu t - zv t) ∧
          P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Analysis.isOpen_euclideanBall R) ∧
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) P = 0) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
              2 * (n : ℝ) / ((n : ℝ) + 1) :=
            (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
          exact hcmp.trans hp) (u - v) (fun t => du t - dv t) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ φ : PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R),
        (du t - dv t) φ +
          (∫ x, inner ℝ
            (PParabolic.Equation.pFlux p ((zu t).val.snd x) - PParabolic.Equation.pFlux p ((zv t).val.snd x))
            (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
          ∫ x, f (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
              have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
              have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
              have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
                  2 * (n : ℝ) / ((n : ℝ) + 1) :=
                (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
              exact hcmp.trans hp) φ) x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
  have hpH : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
        2 * (n : ℝ) / ((n : ℝ) + 1) :=
      (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
    exact hcmp.trans hp
  have hclosed := PParabolic.FunctionSpaces.Evolution.HPath.interval_of_ae hbt (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) u H hbound
  have hinitialBound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ u0 x ∧ u0 x ≤ H := by
    filter_upwards [hclosed (PParabolic.FunctionSpaces.Evolution.initialTime hbt), hinitial] with x hx hi
    rw [← hi]
    exact hx
  obtain ⟨z0, hz0, z, hz, _hzrange, _hzinitial, _hz0range,
      v, k, zv, dv, hkv, hv, hlat, hev, hvrange, hvinitial⟩ :=
    PParabolic.Boundary.Internal.Necessity.exists_excess_comparison_solution n hn p hp hp2 R hR b T hbt c H hc hcH
      u0 hu0 hinitialBound
  have hinitorder : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    filter_upwards [hinitial, hvinitial] with x hu0x hv0x
    rw [hu0x, hv0x]
    exact le_max_left _ _
  have hinitpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      max (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x - v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) 0 = 0 := by
    filter_upwards [hinitorder] with x hx
    simp only [max_eq_right (sub_nonpos.mpr hx)]
  obtain ⟨chi, hchi, hchiC, _hsupport, _hrange, hchi1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).closure)
      isOpen_univ (subset_univ (closure (PParabolic.euclideanBall R)))
  let C : PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R) :=
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p (PParabolic.Analysis.isOpen_euclideanBall R) chi hchi hchiC
  have hCval : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), C.val.fst x = 1 := by
    have hchiOn : ∀ x ∈ closure (PParabolic.euclideanBall R), chi x = 1 :=
      subset_of_mem_nhdsSet hchi1
    filter_upwards [(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p (PParabolic.Analysis.isOpen_euclideanBall R)
      chi hchi hchiC).1, ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet]
      with x hval hx
    exact hval.trans (hchiOn x (subset_closure hx))
  have hCtrace : ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure (PParabolic.euclideanBall R),
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) C ξ = 1 := by
    have hchiOn : ∀ x ∈ closure (PParabolic.euclideanBall R), chi x = 1 :=
      subset_of_mem_nhdsSet hchi1
    filter_upwards [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      chi hchi hchiC, PParabolic.FunctionSpaces.Internal.BoundaryTrace.ae_mem_boundary (PParabolic.euclideanBall R)] with ξ htr hbd
    obtain ⟨x, hxD, rfl⟩ := hbd
    exact htr.trans (hchiOn x (frontier_subset_closure hxD))
  have htraceU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure (PParabolic.euclideanBall R),
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) ξ ≤ H := by
    have hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), (zu t).val.fst x ≤ H := by
      filter_upwards [hbound, henergy.2.2.1] with t ht hprof
      filter_upwards [ht, hprof] with x hx hzx
      rw [hzx]
      exact hx.2
    filter_upwards [hvalue] with t ht
    have hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ (H • C - zu t).val.fst x := by
      filter_upwards [ht, hCval, Lp.coeFn_sub (H • C.val.fst) (zu t).val.fst,
        Lp.coeFn_smul H C.val.fst] with x hx hc hs hm
      change 0 ≤ ((H • C.val.fst - (zu t).val.fst) x)
      calc
        0 ≤ H - (zu t).val.fst x := sub_nonneg.mpr hx
        _ = (H • C.val.fst) x - (zu t).val.fst x := by
          rw [hm, Pi.smul_apply, smul_eq_mul, hc, mul_one]
        _ = ((H • C.val.fst - (zu t).val.fst) x) := by
          exact hs.symm
    have hpos := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_nonneg hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      (H • C - zu t) hnonneg
    rw [map_sub, map_smul] at hpos
    filter_upwards [hpos, hCtrace,
      Lp.coeFn_sub (H • PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) C)
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t)),
      Lp.coeFn_smul H (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) C)] with ξ hp hc hs hm
    have hpexpr : 0 ≤ H * PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) C ξ -
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) ξ := by
      change 0 ≤ (H • PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) C - PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t)) ξ at hp
      rw [hs] at hp
      change 0 ≤ ((H • PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) C) ξ) -
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) ξ at hp
      rw [hm, Pi.smul_apply, smul_eq_mul] at hp
      change 0 ≤ H * PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) C ξ -
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) ξ at hp
      exact hp
    have hpexpr' : 0 ≤ H - PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) ξ := by
      calc
        0 ≤ H * PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) C ξ -
            PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
              (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
              (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) ξ := hpexpr
        _ = H - PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) ξ := by
          rw [hc]
          ring
    exact sub_nonneg.mp hpexpr' 

  have htraceV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure (PParabolic.euclideanBall R),
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zv t) ξ = H := by
    obtain ⟨q, hqmem, hqvalue⟩ := hlat
    have hprofile : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (q t) = zv t - H • C := by
      filter_upwards [hv.2.2.1, hqvalue] with t hzv hq
      have hk : (k.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (fun _ => H) := by
        filter_upwards [hkv (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
        exact hx.1
      have hconst : (H • C).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (k.interior t : PParabolic.Space n → ℝ) := by
        filter_upwards [Lp.coeFn_smul H C.val.fst, hCval, hk] with x hs hc hkx
        change (H • C.val.fst) x = k.interior t x
        change (H • C.val.fst) x = H * C.val.fst x at hs
        calc
          (H • C.val.fst) x = H * C.val.fst x := hs
          _ = H := by rw [hc]; simp
          _ = k.interior t x := hkx.symm
      exact PParabolic.FunctionSpaces.DirichletSpace.toSobolev_eq_sub_of_value_ae hpH (q t) (zv t)
        (H • C) (v.interior t) (k.interior t)
        (by simpa using hzv) hconst hq
    filter_upwards [hprofile] with t hprof
    have hzero : PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (q t)) = 0 := by
      apply (LinearMap.mem_ker.mp ?_)
      rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)]
      exact (q t).toClass.property
    rw [hprof, map_sub] at hzero
    rw [map_smul] at hzero
    have hzero' := sub_eq_zero.mp hzero
    filter_upwards [Lp.ext_iff.mp hzero', Lp.coeFn_smul H
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) C), hCtrace] with ξ hz hs hc
    calc
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zv t) ξ =
        (H • PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) C) ξ := hz
      _ = H := by
        rw [hs]
        change H * PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) C ξ = H
        rw [hc]
        ring

  have htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure (PParabolic.euclideanBall R),
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) ξ ≤
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zv t) ξ := by
    filter_upwards [htraceU, htraceV] with t hu hv
    filter_upwards [hu, hv] with ξ hu hv
    rw [hv]
    exact hu
  have hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ P : PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R),
        P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zu t - zv t) ∧
        P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Analysis.isOpen_euclideanBall R) ∧
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) P = 0 := by
    filter_upwards [htrace] with t ht
    obtain ⟨P,hPv,hPg,hPt,hPzero⟩ :=
      PParabolic.Equation.Internal.Replacement.spatialTrace_shifted_positivePart hn p (PParabolic.euclideanBall R)
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) (zu t) (zv t) 0
    have hP : P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zu t-zv t) := by
      apply PParabolic.Sobolev.value_injective p (PParabolic.Analysis.isOpen_euclideanBall R)
      apply Lp.ext
      filter_upwards [hPv, PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (zu t-zv t),
        Lp.coeFn_sub (zu t).val.fst (zv t).val.fst] with x hx hpv hsub
      change (zu t-zv t).val.fst x = (zu t).val.fst x-(zv t).val.fst x at hsub
      rw [hx, hpv]
      rw [sub_zero, ← hsub]
    have hmember : P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Analysis.isOpen_euclideanBall R) :=
      hPzero.mpr (by filter_upwards [ht] with ξ hξ; simpa using hξ)
    have hker : P ∈ (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)).ker := by
      rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)]
      exact hmember
    exact ⟨P, hP, hmember, LinearMap.mem_ker.mp hker⟩
  have hderiv := PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.sub hpH
    henergy.2.2.2 hv.2.2.2 henergy.2.1 hv.2.1
  have hdiffEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ φ : PParabolic.FunctionSpaces.DirichletSpace hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R),
      (du t-dv t) φ +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x)-PParabolic.Equation.pFlux p ((zv t).val.snd x))
          (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
        ∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpH φ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) := by
    filter_upwards [hequ, hev] with t hU hV
    intro φ
    have hu := hU φ
    have hv := hV φ
    have hiu := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zu t).val.snd)
      (Lp.memLp φ.gradientLp)
    have hiv := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zv t).val.snd)
      (Lp.memLp φ.gradientLp)
    have hflux :
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x) - PParabolic.Equation.pFlux p ((zv t).val.snd x))
          (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x)) (φ.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) -
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x)) (φ.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
      rw [← integral_sub hiu hiv]
      apply integral_congr_ae
      filter_upwards with x
      rw [inner_sub_left]
    change du t φ + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x))
        (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
      ∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpH φ) x
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) at hu
    change dv t φ + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x))
        (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) = 0 at hv
    change du t φ-dv t φ + _ = _
    rw [hflux]
    linarith
  refine ⟨v,zv,dv,hv,⟨k,hlat,(fun t => by
      filter_upwards [hkv t] with x hx
      exact hx.1),htraceV,hvrange,hvinitial⟩,
    hclosed,hinitorder,hinitpos,hpositive,hderiv,hdiffEq⟩

end Wiener.Necessity
end
