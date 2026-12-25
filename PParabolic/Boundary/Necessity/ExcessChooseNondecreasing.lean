/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ExcessSignProfiles
public import PParabolic.Boundary.Necessity.ForcedDifference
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

private noncomputable def sourceSignPositivePartData_of_zeroTrace_local
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {b T : ℝ} (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hzu : MemLp zU p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hzv : MemLp zV p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ P : PParabolic.Sobolev p ho,
        P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU t - zV t) ∧
        P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho) :
    PParabolic.Boundary.Internal.Necessity.SourceSignPositivePartData hn p ho hb hl zU zV := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  have htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (zU t) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (zV t) xi := by
    filter_upwards [hpositive] with t ht
    obtain ⟨P,hP,hPzero⟩ := ht
    obtain ⟨Q,hQv,_hQg,_hQt,hQzeroiff⟩ :=
      PParabolic.Equation.Internal.Replacement.spatialTrace_shifted_positivePart hn p D ho hb hl
        (zU t) (zV t) 0
    have hPval : P.val.fst =ᵐ[μ] fun x =>
        max ((zU t).val.fst x - (zV t).val.fst x) 0 := by
      rw [hP]
      filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (zU t-zV t),
        Lp.coeFn_sub (zU t).val.fst (zV t).val.fst] with x hx hsub
      rw [hx]
      change max (((zU t).val.fst - (zV t).val.fst) x) 0 = _
      rw [hsub, Pi.sub_apply]
    have hQval : Q.val.fst =ᵐ[μ] fun x =>
        max ((zU t).val.fst x - (zV t).val.fst x) 0 := by
      filter_upwards [hQv] with x hx
      simpa using hx
    have hPQ : P = Q :=
      PParabolic.Sobolev.value_injective p ho (Lp.ext (hPval.trans hQval.symm))
    have hQzero : Q ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho := by
      rw [← hPQ]
      exact hPzero
    simpa using hQzeroiff.mp hQzero
  let hbase := PParabolic.Equation.Internal.Replacement.exists_ordered_trace_positivePart_profile
    hn p D ho hb hl b T 0 zU zV hzu hzv (by simpa using htrace)
  let w := Classical.choose hbase
  have hbaseSpec := Classical.choose_spec hbase
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hbaseSpec.1
  have hchar : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂μ,
      (w t).scalarLp x = max ((zU t).val.fst x-(zV t).val.fst x) 0 ∧
      (w t).gradientLp x =
        (if 0 < (zU t).val.fst x-(zV t).val.fst x
          then (zU t).val.snd x-(zV t).val.snd x else 0) := by
    filter_upwards [hbaseSpec.2.1] with t ht
    filter_upwards [ht] with x hx
    simpa only [sub_zero] using hx
  exact ⟨w,hw,hchar,hbaseSpec.2.2⟩


/-- The positive part of an L2 terminal value is integrable on the bounded
source domain. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.source_terminal_positive_part_integrable
    {n : ℕ} (D : Set (PParabolic.Space n))
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] (u : PParabolic.FunctionSpaces.ValueLp D) :
    Integrable (fun x => max (u x) 0) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  have hm : MemLp (fun x => max (u x) 0) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hp := Lp.memLp (Lp.posPart u)
    apply hp.ae_eq
    filter_upwards [Lp.coeFn_posPart u] with x hx
    simpa using hx
  exact (hm.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl

/-- The tested source term is bounded by the original nonnegative source mass.
The joint representative and slice identity identify this integral with the
concrete profile used by the Dirichlet tests. -/
private theorem source_sign_tested_source_integral_bound
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ P : PParabolic.Sobolev p ho,
        P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU t-zV t) ∧
        P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho)
    (htests : PParabolic.Boundary.Internal.Necessity.SourceSignTestAdmissibility (hn := hn) (hb := hb)
      U zU zV hp hpositive) :
    ∀ k : ℕ,
      (∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  intro k
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let Ujoint := htests.jointValue
  have hUjoint := htests.jointValue_stronglyMeasurable
  have hsourceInt : Integrable
      (fun y => f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y)) ν := by
    have hsm : AEStronglyMeasurable
        (fun y => f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y)) ν :=
      hf.aestronglyMeasurable.mul
        ((PParabolic.Boundary.Internal.Necessity.sourceSignProfile_lipschitz k).choose_spec.continuous.comp_stronglyMeasurable
          hUjoint).aestronglyMeasurable
    apply hf.mono' hsm
    filter_upwards [hf0] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (PParabolic.Boundary.Internal.Necessity.sourceSignProfile_bounds k _).1]
    calc
      |f y| * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y) ≤ |f y| :=
        mul_le_of_le_one_right (abs_nonneg (f y)) (PParabolic.Boundary.Internal.Necessity.sourceSignProfile_bounds k _).2
      _ = f y := abs_of_nonneg hy
  have hsourcele :
      (∫ y, f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y) ∂ν) ≤
        ∫ y, f y ∂ν := by
    apply integral_mono_ae hsourceInt hf
    filter_upwards [hf0] with y hy
    calc
      f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y) ≤ f y * 1 :=
        mul_le_mul_of_nonneg_left (PParabolic.Boundary.Internal.Necessity.sourceSignProfile_bounds k _).2 hy
      _ = f y := by ring
  have hsectionEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) ∂μ) =
      ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint (x,t)) ∂μ := by
    filter_upwards [htests.jointValue_slice] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    exact congrArg (fun s => f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s) hx
  have hsourceTimeEq :
      (∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
        ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ y, f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y) ∂ν := by
    calc
      _ = ∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint (x,t))
            ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := integral_congr_ae hsectionEq
      _ = ∫ y, f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y) ∂ν := by
        change _ = ∫ y, f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y)
          ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
        rw [← integral_prod_symm _ hsourceInt]
  rw [hsourceTimeEq]
  exact hsourcele

theorem _root_.PParabolic.Boundary.Internal.Necessity.excess_choose_nondecreasing_functions_and_fatou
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
    let hpH : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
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
          ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T := by
  have hpH : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
        2 * (n : ℝ) / ((n : ℝ) + 1) :=
      (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
    exact hcmp.trans hp
  obtain ⟨v, zv, dv, hvEnergy, hcomparison, hUrange, horder, hinitPos,
      hpositiveFull, hweak, hdifferenceEq⟩ :=
    PParabolic.Boundary.Internal.Necessity.excess_difference_from_original_data n hn p hp hp2 R hR b T hbt c H hc hcH
      u0 hu0 u zu du f henergy hequ hinitial hbound
  have hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ P : PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
        P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zu t - zv t) ∧
        P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) := by
    filter_upwards [hpositiveFull] with t ht
    obtain ⟨P, hP, hzero, _htrace⟩ := ht
    exact ⟨P, hP, hzero⟩
  have hdu : MemLp du p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa using henergy.2.1
  have hdv : MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa using hvEnergy.2.1
  have hd : MemLp (du - dv) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hdu.sub hdv
  have hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Evolution.HPath.interior (u-v) t : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        fun x => (zu t).val.fst x - (zv t).val.fst x := by
    filter_upwards [henergy.2.2.1, hvEnergy.2.2.1] with t hu hv
    filter_upwards [Lp.coeFn_sub (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) (PParabolic.FunctionSpaces.Evolution.HPath.interior v t), hu, hv]
      with x hpath huX hvX
    change (PParabolic.FunctionSpaces.Evolution.HPath.interior u t - PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.FunctionSpaces.ValueLp
      (PParabolic.euclideanBall (n := n) R)) x = _
    rw [hpath, Pi.sub_apply, huX, hvX]
  let pData := Wiener.Necessity.sourceSignPositivePartData_of_zeroTrace_local hn p
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    zu zv henergy.1 hvEnergy.1 hpositive
  let clips := PParabolic.Boundary.Internal.Necessity.sourceSignClipData_of_profiles hn p
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    (u-v) zu zv hpH hvalue pData
  let pair := PParabolic.Boundary.Internal.Necessity.sourceSignDifferenceJointData_of_profiles hn p
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    hbt zu zv henergy.1 hvEnergy.1 pData
  let joint := PParabolic.Boundary.Internal.Necessity.sourceSignJointData_of_profiles hn p
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
    (u-v) zu zv hpH hvalue pair clips
  let htests := PParabolic.Boundary.Internal.Necessity.sourceSignTestAdmissibility_of_profiles hn p
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
    (u-v) zu zv hpH hpositive clips joint
  have hvEquation : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH
      (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => 0) zv dv := by
    filter_upwards [hequ, hdifferenceEq] with t hU hDiff
    intro φ
    have hu := hU φ
    have hdiff := hDiff φ
    have hiu := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zu t).val.snd)
      (Lp.memLp φ.gradientLp)
    have hiv := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zv t).val.snd)
      (Lp.memLp φ.gradientLp)
    have hflux :
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x) - PParabolic.Equation.pFlux p ((zv t).val.snd x))
          (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) =
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x)) (φ.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) -
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x)) (φ.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) := by
      rw [← integral_sub hiu hiv]
      apply integral_congr_ae
      filter_upwards with x
      rw [inner_sub_left]
    change du t φ + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x))
        (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) =
      ∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpH φ) x
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R) at hu
    rw [hflux] at hdiff
    change du t φ - dv t φ + _ = _ at hdiff
    simp only [zero_mul, integral_zero]
    change dv t φ + _ = 0
    linarith
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      (u-v) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ 0 := by
    filter_upwards [horder,
      Lp.coeFn_sub (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt))] with x hx hsub
    change ((u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) - v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.FunctionSpaces.ValueLp
      (PParabolic.euclideanBall (n := n) R)) x) ≤ 0
    rw [hsub]
    exact sub_nonpos.mpr hx
  let endpointPair := PParabolic.Boundary.Internal.Necessity.sourceSignProfileEndpoint_of_test_admissibility hpH hbt
    (u-v) zu zv (du-dv) hweak hd hinit f hf hf0 hpositive hdifferenceEq htests
  let htested := endpointPair.2
  have hμfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) :=
    isFiniteMeasure_restrict.mpr
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
  have hsourceBound := @Wiener.Necessity.source_sign_tested_source_integral_bound n hn p
    (PParabolic.euclideanBall (n := n) R) (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hμfinite b T hpH
    (u-v) zu zv f hf hf0 hpositive htests
  let μ := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)
  let w : PParabolic.Space n → ℝ := fun x => ((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T)
    (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x
  have hw : AEStronglyMeasurable w μ :=
    (Lp.memLp ((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T)
      (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))).aestronglyMeasurable
  have hposInt : Integrable (fun x => max (w x) 0) μ :=
    @PParabolic.Boundary.Internal.Necessity.source_terminal_positive_part_integrable n (PParabolic.euclideanBall (n := n) R)
      hμfinite ((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))
  have hM : 0 ≤ ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T :=
    integral_nonneg_of_ae hf0
  have hprimitive (k : ℕ) :
      Integrable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x)) μ ∧
      (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) ≤
        ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T := by
    have hJcont : Continuous (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_hasDerivAt k x).continuousAt
    let wm := AEStronglyMeasurable.mk w hw
    have hwae : w =ᵐ[μ] wm := hw.ae_eq_mk
    have hwm : Measurable wm := hw.measurable_mk
    have hJm : Measurable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (wm x)) :=
      hJcont.measurable.comp hwm
    have hJsm : AEStronglyMeasurable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x)) μ :=
      hJm.aestronglyMeasurable.congr
        (hwae.mono fun x hx => congrArg (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k) hx.symm)
    have hJint : Integrable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x)) μ := by
      apply hposInt.mono' hJsm
      filter_upwards with x
      calc
        ‖PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x)‖ = PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_nonneg k (w x))]
        _ ≤ max (w x) 0 := PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_le_positivePart k (w x)
    refine ⟨hJint, ?_⟩
    have hterm :
        (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) =
          ∫ t, (du t-dv t) (htests.tests k t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      change (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k
          (((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T)
            (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) = _
      simpa only [Pi.sub_apply] using htested.primitive_identity k
    calc
      (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) =
          ∫ t, (du t-dv t) (htests.tests k t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hterm
      _ ≤ ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T := by
        have htest := htested.tested_endpoint_inequality k
        rw [hterm] at htest
        have hflux := htested.flux_nonnegative k
        have hsrc := hsourceBound k
        linarith
  have hfatou := PParabolic.Boundary.Internal.Necessity.source_sign_primitives_bound_extended_mass μ w hw
    (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T) hM hprimitive
  have hpositivePart : ENNReal.ofReal (∫ x, max (w x) 0 ∂μ) =
      ∫⁻ x, ENNReal.ofReal (max (w x) 0) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hposInt
      (Eventually.of_forall fun x => le_max_right (w x) 0)
  have hreal : (∫ x, max (w x) 0 ∂μ) ≤
      ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T := by
    rw [← hpositivePart] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp hfatou
  refine ⟨v, zv, dv, hvEnergy, hcomparison, hUrange, horder, hinitPos,
    hpositiveFull, hweak, hdifferenceEq, hvEquation, hpositive, ?_⟩
  refine ⟨?_, hsourceBound, hreal⟩
  exact ⟨⟨htests, htested⟩⟩


end Wiener.Necessity
end
