/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
public import PParabolic.Obstacle.Shifted.StrongShiftedFluxConvergence
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.CommonWeakLimitData
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.PhysicalRegularizedClaims
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.BackgroundGraphClosure
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.DegenerateCauchy
import PParabolic.Obstacle.Shifted.SmoothApproximationIndependence.SmoothApprox
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219bBaseModule

private theorem c26_parent_metric_limit_unique {ι α : Type*} [MetricSpace α]
    (l : Filter ι) [NeBot l] (f : ι → α) {a b : α}
    (ha : Tendsto f l (𝓝 a)) (hb : Tendsto f l (𝓝 b)) : a = b := by
  by_contra hab
  have hdist : 0 < dist a b := dist_pos.mpr hab
  let ε : ℝ := dist a b / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have ha' := (Metric.tendsto_nhds.1 ha) ε hε
  have hb' := (Metric.tendsto_nhds.1 hb) ε hε
  obtain ⟨i, hi⟩ := (ha'.and hb').exists
  have hleft : dist a (f i) < ε := by simpa only [dist_comm] using hi.1
  have hright : dist (f i) b < ε := hi.2
  have hlt : dist a b < dist a b := by
    calc
      dist a b ≤ dist a (f i) + dist (f i) b := dist_triangle a (f i) b
      _ < ε + ε := add_lt_add hleft hright
      _ < dist a b := by dsimp [ε]; linarith
  exact (lt_irrefl (dist a b)) hlt


private theorem c26_every_approximation_same_pair {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (ref : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a)
    (out₀ : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hRefU : Tendsto (fun k => (smooth (ref.fields k)).U) atTop (𝓝 out₀.1))
    (hRefG : Tendsto (fun k => (smooth (ref.fields k)).G (smooth (ref.fields k)).u)
      atTop (𝓝 out₀.2))
    (hAll : ∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a,
      ∃ out : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => (smooth (seq.fields k)).U) atTop (𝓝 out.1) ∧
        Tendsto (fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u)
          atTop (𝓝 out.2)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a out₀ := by
  intro seq
  let fields (k : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d := if Even k then ref.fields k else seq.fields k
  have htends : Tendsto (fun k => (fields k).coefficient) atTop (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h₁event := Metric.tendsto_nhds.mp ref.tends ε hε
    have h₂event := Metric.tendsto_nhds.mp seq.tends ε hε
    filter_upwards [h₁event, h₂event] with k hk₁ hk₂
    by_cases hk : Even k
    · simpa only [fields, if_pos hk] using hk₁
    · simpa only [fields, if_neg hk] using hk₂
  let interleaved : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a := ⟨fields, htends⟩
  let out : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Classical.choose (hAll seq)
  have hOut : Tendsto (fun k => (smooth (seq.fields k)).U) atTop (𝓝 out.1) ∧
      Tendsto (fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u)
        atTop (𝓝 out.2) := Classical.choose_spec (hAll seq)
  let mid : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    Classical.choose (hAll interleaved)
  have hMid : Tendsto (fun k => (smooth (interleaved.fields k)).U) atTop (𝓝 mid.1) ∧
      Tendsto (fun k => (smooth (interleaved.fields k)).G (smooth (interleaved.fields k)).u)
        atTop (𝓝 mid.2) := Classical.choose_spec (hAll interleaved)
  clear_value out mid
  have hEven : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨N, fun k hk => by omega⟩
  have hOdd : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨N, fun k hk => by omega⟩
  have evenFields (k : ℕ) : interleaved.fields (2*k) = ref.fields (2*k) := by
    have hk : Even (2*k) := ⟨k, by omega⟩
    exact if_pos hk
  have oddFields (k : ℕ) : interleaved.fields (2*k+1) = seq.fields (2*k+1) := by
    have hk : ¬ Even (2*k+1) := by rintro ⟨j, hj⟩; omega
    exact if_neg hk
  have hEvenU : Tendsto (fun k => (smooth (ref.fields (2*k))).U) atTop (𝓝 mid.1) :=
    (hMid.1.comp hEven).congr (fun k =>
      congrArg (fun b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d => (smooth b).U) (evenFields k))
  have hEvenG : Tendsto (fun k =>
      (smooth (ref.fields (2*k))).G (smooth (ref.fields (2*k))).u)
      atTop (𝓝 mid.2) :=
    (hMid.2.comp hEven).congr (fun k =>
      congrArg (fun b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d => (smooth b).G (smooth b).u) (evenFields k))
  have hOddU : Tendsto (fun k => (smooth (seq.fields (2*k+1))).U) atTop (𝓝 mid.1) :=
    (hMid.1.comp hOdd).congr (fun k =>
      congrArg (fun b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d => (smooth b).U) (oddFields k))
  have hOddG : Tendsto (fun k =>
      (smooth (seq.fields (2*k+1))).G (smooth (seq.fields (2*k+1))).u)
      atTop (𝓝 mid.2) :=
    (hMid.2.comp hOdd).congr (fun k =>
      congrArg (fun b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d => (smooth b).G (smooth b).u) (oddFields k))
  have hRefUeq : out₀.1 = mid.1 :=
    c26_parent_metric_limit_unique atTop _ (hRefU.comp hEven) hEvenU
  have hRefGeq : out₀.2 = mid.2 :=
    c26_parent_metric_limit_unique atTop _ (hRefG.comp hEven) hEvenG
  have hOutUeq : out.1 = mid.1 :=
    c26_parent_metric_limit_unique atTop _ (hOut.1.comp hOdd) hOddU
  have hOutGeq : out.2 = mid.2 :=
    c26_parent_metric_limit_unique atTop _ (hOut.2.comp hOdd) hOddG
  have hUeq : out.1 = out₀.1 := hOutUeq.trans hRefUeq.symm
  have hGeq : out.2 = out₀.2 := hOutGeq.trans hRefGeq.symm
  have hU : Tendsto (fun k => (smooth (seq.fields k)).U) atTop (𝓝 out₀.1) :=
    Eq.mp (congrArg (fun V : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T =>
      Tendsto (fun k => (smooth (seq.fields k)).U) atTop (𝓝 V)) hUeq) hOut.1
  have hG : Tendsto (fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u)
      atTop (𝓝 out₀.2) :=
    Eq.mp (congrArg (fun V : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
      Tendsto (fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u)
        atTop (𝓝 V)) hGeq) hOut.2
  refine ⟨?_, hG⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hU ε hε] with k hk
  intro t
  have hnorm : ‖(smooth (seq.fields k)).U-out₀.1‖ < ε := by
    simpa only [dist_eq_norm] using hk
  exact lt_of_le_of_lt (((smooth (seq.fields k)).U-out₀.1).norm_coe_le_norm t) hnorm

/-- Assuming `pin` identifies each smooth-background limit with its
regularized solutions, every approximation of a source coefficient has a
common path and gradient limit with the stated trace and zero initial value. -/
private theorem c26_approximation_independent_source_limit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b))
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    ∃ w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d w.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d w.u w.U ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a (w.U, w.G w.u) ∧
      (∀ out, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a out → out = (w.U, w.G w.u)) ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairRegularity d (w.U, w.G w.u) := by
  let ref : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a := Classical.choice (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_exists_smooth_approximation d a)
  let result := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_approximation_source_limit d r smooth pin a ref
  let w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d := Classical.choose result
  have hW :
      Tendsto (fun k => (smooth (ref.fields k)).u) atTop (𝓝 w.u) ∧
      Tendsto (fun k => (smooth (ref.fields k)).U) atTop (𝓝 w.U) ∧
      Tendsto (fun k => (smooth (ref.fields k)).G (smooth (ref.fields k)).u)
        atTop (𝓝 (w.G w.u)) ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d w.G ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d w.u w.U ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairRegularity d (w.U, w.G w.u) ∧
      w.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        w.G w.u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.u.1 t) x) :=
    Classical.choose_spec result
  clear_value w
  have hAll : ∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothApprox d a,
      ∃ out : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => (smooth (seq.fields k)).U) atTop (𝓝 out.1) ∧
        Tendsto (fun k => (smooth (seq.fields k)).G (smooth (seq.fields k)).u)
          atTop (𝓝 out.2) := by
    intro seq
    let cauchyResult := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_approximation_cauchy_limits d r smooth pin a seq
    let out := Classical.choose cauchyResult.2.2
    have ho := Classical.choose_spec cauchyResult.2.2
    exact ⟨out, ho.1, ho.2.1⟩
  have hPair : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a (w.U, w.G w.u) :=
    c26_every_approximation_same_pair d smooth a ref (w.U, w.G w.u)
      hW.2.1 hW.2.2.1 hAll
  have hUnique : ∀ out, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.BackgroundPairProperty d smooth a out → out = (w.U, w.G w.u) := by
    intro out hOut
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_step3_interleaved_pair_agreement d smooth a out (w.U, w.G w.u) hOut hPair
  exact ⟨w, hW.2.2.2.1, hW.2.2.2.2.1, hPair, hUnique, hW.2.2.2.2.2.1⟩

/-- Assuming `pin` identifies the smooth-background limits with their
regularized solutions, there is a unique approximation-independent limit for
each source coefficient, with the stated path, gradient, trace, and initial
value properties. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_parent {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (r : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RegFamily d) (smooth : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.Background d → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d)
    (pin : ∀ b, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimitPinned d r b (smooth b)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26ParentStatement d r smooth pin := by
  let existsLimit := fun a => Wiener.Resolutivity.Obstacle.c26_approximation_independent_source_limit d r smooth pin a
  let W : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SmoothLimit d :=
    fun a => Classical.choose (existsLimit a)
  refine ⟨W, ?_⟩
  intro a
  exact Classical.choose_spec (existsLimit a)

end Wiener.Resolutivity.Obstacle
end
