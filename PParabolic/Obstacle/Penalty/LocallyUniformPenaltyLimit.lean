/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Obstacle.Penalty.CrossParameterOrder
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Obstacle.Penalty.SmoothTranslations
public import PParabolic.Obstacle.Penalty.RadialBoundaryCap
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty


public section
noncomputable section

open Filter Set Wiener Wiener.Evolution
open scoped Topology BoundedContinuousFunction

namespace Wiener.Evolution.Penalty

private theorem isCompact_closedSpatialBall {n : ℕ} (R : ℝ) :
    IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} := by
  let E := PParabolic.HilbertVec.continuousLinearEquivVec n
  have hset : {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} =
      E '' Metric.closedBall (0 : PParabolic.HilbertVec n) R := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      refine ⟨PParabolic.HilbertVec.ofVec x, ?_, PParabolic.HilbertVec.toVec_ofVec x⟩
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using hx
    · rintro ⟨y, hy, rfl⟩
      change PParabolic.spatialLength (PParabolic.HilbertVec.toVec y) ≤ R
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec] using hy
  rw [hset]
  exact (isCompact_closedBall (0 : PParabolic.HilbertVec n) R).image E.continuous

/-- The original-data penalty sequence converges uniformly on the compact closed
space-time cylinder. Arzelà--Ascoli gives a uniformly convergent subsequence;
monotonicity and Dini's theorem then give convergence of the full sequence. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_whole_sequence_locally_uniform_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R a r b T : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
    ∃ U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ,
      (∀ i, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
        (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) (u i)) ∧
      (∀ i v, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
        (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) v → v = u i) ∧
      (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ u i t x ∧ u i t x ≤ a) ∧
      (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        u i t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x) ∧
      (∀ i, ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          U i (x,t.val) = u i t x) ∧
        (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → U i (x,t) = 0) ∧
        (∀ x, U i (x,b) = 0) ∧
        (∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) ∧ U i (x,t) ≤ a) ∧
        (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
          |U i (x,t)-U i (y,s)| ≤
            (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
              PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|)) ∧
      (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, x ∈ PParabolic.euclideanBall R →
        U i (x,t.val) ≤ U ⟨i.val+1, by omega⟩ (x,t.val)) ∧
      ∃ V : {z : PParabolic.Space n × ℝ // z ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} → ℝ,
        Continuous V ∧
        (∃ φ : ℕ → ℕ, StrictMono φ ∧
          TendstoUniformly
            (fun k z => U ⟨φ k + 1, by omega⟩ z.1)
            V atTop) ∧
        TendstoUniformly
          (fun k z => U ⟨k + 1, by omega⟩ z.1)
          V atTop ∧
        (∀ z, 0 ≤ V z ∧ V z ≤ a) ∧
        (∀ (x y : PParabolic.Space n) (t s : ℝ) (hx : PParabolic.spatialLength x ≤ R) (ht : t ∈ Icc b T)
            (hy : PParabolic.spatialLength y ≤ R) (hs : s ∈ Icc b T),
          |V ⟨(x,t), ⟨hx,ht⟩⟩ - V ⟨(y,s), ⟨hy,hs⟩⟩| ≤
            (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
              PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|) := by
  classical
  obtain ⟨u, U, hsol, huniq, hbounds, hcap, hprops, horder⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_bounded_evolution_paragraph hn p R a r b T hR ha hr hrR hbt hp
      ψ hψ hcψ hsψ hψbounds
  let K : Set (PParabolic.Space n × ℝ) := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
  have hK : IsCompact K := by
    dsimp [K]
    exact (Wiener.Evolution.Penalty.isCompact_closedSpatialBall R).prod isCompact_Icc
  let Cyl := {z : PParabolic.Space n × ℝ // z ∈ K}
  have : CompactSpace Cyl := isCompact_iff_compactSpace.1 hK
  let idx (k : ℕ) : {N : ℕ // 1 ≤ N} := ⟨k+1, by omega⟩
  let Lx := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
  let Lt := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ
  let op := ‖PParabolic.HilbertVec.ofVecL n‖
  let C := |Lx| * op + |Lt|
  have hC : 0 ≤ C := by positivity
  have hspatial (x y : PParabolic.Space n) :
      PParabolic.spatialLength (x-y) ≤ op * dist x y := by
    have hop := (PParabolic.HilbertVec.ofVecL n).le_opNorm (x-y)
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, dist_eq_norm] using hop
  have hcont (k : ℕ) : Continuous (fun z : Cyl => U (idx k) z.1) :=
    (hprops (idx k)).1.domRestrict
  let F (k : ℕ) : Cyl →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z => U (idx k) z.1, hcont k⟩
  have hrep (k : ℕ) (t : ℝ) (ht : t ∈ Icc b T) (x : PParabolic.Space n) :
      0 ≤ U (idx k) (x,t) ∧ U (idx k) (x,t) ≤ a := by
    exact (hprops (idx k)).2.2.2.2.1 t ht x
  have hjoint (k : ℕ) (s : ℝ) (hs : s ∈ Icc b T)
      (t : ℝ) (ht : t ∈ Icc b T) (x y : PParabolic.Space n) :
      |U (idx k) (x,t)-U (idx k) (y,s)| ≤
        Lx * PParabolic.spatialLength (x-y) + Lt * |t-s| := by
    exact (hprops (idx k)).2.2.2.2.2 s hs t ht x y
  have hzero (k : ℕ) (t : ℝ) (ht : t ∈ Icc b T) (x : PParabolic.Space n)
      (hx : R ≤ PParabolic.spatialLength x) : U (idx k) (x,t) = 0 := by
    exact (hprops (idx k)).2.2.1 t ht x hx
  have hStep (k : ℕ) (z : Cyl) : F k z ≤ F (k+1) z := by
    rcases z.2 with ⟨hx, ht⟩
    by_cases hxin : PParabolic.spatialLength z.1.1 < R
    · have h := horder (idx k) ⟨z.1.2, ht⟩ z.1.1 hxin
      change U (idx k) z.1 ≤ U (idx (k+1)) z.1
      simpa [idx, F] using h
    · have hxout : R ≤ PParabolic.spatialLength z.1.1 := le_of_not_gt hxin
      rw [show F k z = U (idx k) z.1 by rfl,
        show F (k+1) z = U (idx (k+1)) z.1 by rfl]
      rw [hzero k z.1.2 ht z.1.1 hxout,
        hzero (k+1) z.1.2 ht z.1.1 hxout]
  have hmono (z : Cyl) : Monotone (fun k => F k z) := by
    intro k l hkl
    induction l with
    | zero =>
        have hk0 : k = 0 := by omega
        subst k
        exact le_rfl
    | succ l ih =>
        by_cases hk : k ≤ l
        · exact (ih hk).trans (hStep l z)
        · have : k = l+1 := by omega
          subst k
          exact le_rfl
  have hFlipschitz (k : ℕ) (z w : Cyl) :
      dist (F k z) (F k w) ≤ C * dist z w := by
    rw [Real.dist_eq]
    change |U (idx k) z.1 - U (idx k) w.1| ≤ C * dist z w
    rcases z.2 with ⟨hzx, hzt⟩
    rcases w.2 with ⟨hwx, hwt⟩
    have hJ := hjoint k w.1.2 hwt z.1.2 hzt z.1.1 w.1.1
    have hlen0 : 0 ≤ PParabolic.spatialLength (z.1.1-w.1.1) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hdist : dist z w = max (dist z.1.1 w.1.1) (dist z.1.2 w.1.2) := by
      change dist z.1 w.1 = _
      rw [Prod.dist_eq]
    have htime : dist z.1.2 w.1.2 ≤ dist z w := by
      rw [hdist]
      exact le_max_right _ _
    calc
      _ ≤ |Lx| * PParabolic.spatialLength (z.1.1-w.1.1) +
            |Lt| * |z.1.2-w.1.2| := by
        refine hJ.trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_right (le_abs_self Lx) hlen0
        · exact mul_le_mul_of_nonneg_right (le_abs_self Lt) (abs_nonneg _)
      _ ≤ |Lx| * (op * dist z.1.1 w.1.1) + |Lt| * dist z.1.2 w.1.2 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (hspatial z.1.1 w.1.1)
            (abs_nonneg Lx)
        · calc
            |Lt| * |z.1.2-w.1.2| = |Lt| * dist z.1.2 w.1.2 := by
              rw [← Real.dist_eq]
            _ ≤ |Lt| * dist z.1.2 w.1.2 := le_rfl
      _ ≤ |Lx| * op * max (dist z.1.1 w.1.1) (dist z.1.2 w.1.2) +
            |Lt| * max (dist z.1.1 w.1.1) (dist z.1.2 w.1.2) := by
        have hopnonneg : 0 ≤ op := norm_nonneg _
        calc
          _ = |Lx| * (op * dist z.1.1 w.1.1) + |Lt| * dist z.1.2 w.1.2 := by ring
          _ ≤ |Lx| * (op * max (dist z.1.1 w.1.1) (dist z.1.2 w.1.2)) +
                |Lt| * max (dist z.1.1 w.1.1) (dist z.1.2 w.1.2) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (le_max_left _ _) hopnonneg) (abs_nonneg Lx))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg Lt))
          _ = _ := by ring
      _ = C * dist z w := by rw [← hdist]; dsimp [C]; ring
  let A : Set (Cyl →ᵇ ℝ) := Set.range F
  have hmod : Tendsto (fun d : ℝ => C*d) (𝓝 0) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => C) (𝓝 0) (𝓝 C) := tendsto_const_nhds
    have hid : Tendsto (fun d : ℝ => d) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using hconst.mul hid
  have hAscoliEq : Equicontinuous ((↑) : A → Cyl → ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun d : ℝ => C*d) hmod
    intro x y g
    rcases g.2 with ⟨k, hk⟩
    rw [← hk]
    exact hFlipschitz k x y
  have hRange (f : Cyl →ᵇ ℝ) (z : Cyl) (hf : f ∈ A) : f z ∈ Set.Icc (0:ℝ) a := by
    rcases hf with ⟨k, rfl⟩
    exact hrep k z.1.2 z.2.2 z.1.1
  have hAcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (0:ℝ) a) isCompact_Icc A
      hRange hAscoliEq
  have hFclosure (k : ℕ) : F k ∈ closure A :=
    subset_closure ⟨k, rfl⟩
  obtain ⟨f, _hfclosure, φ, hφ, hconv⟩ := hAcompact.tendsto_subseq hFclosure
  have hsubUniform : TendstoUniformly (fun k z => F (φ k) z) f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hevent : ∀ᶠ k in atTop, dist (F (φ k)) f < ε :=
      hconv.eventually (Metric.ball_mem_nhds f hε)
    filter_upwards [hevent] with k hk z
    have hk' : dist f (F (φ k)) < ε := by simpa only [dist_comm] using hk
    calc
      dist (f z) (F (φ k) z) ≤ dist f (F (φ k)) :=
        BoundedContinuousFunction.dist_coe_le_dist z
      _ < ε := hk'
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hpoint (z : Cyl) : Tendsto (fun k => F k z) atTop (𝓝 (f z)) := by
    apply (tendsto_iff_tendsto_subseq_of_monotone (hmono z) hφtop).2
    exact hsubUniform.tendsto_at z
  have hwhole : TendstoUniformly (fun k z => F k z) f atTop :=
    Monotone.tendstoUniformly_of_forall_tendsto
      (fun k => (F k).continuous)
      (fun k l hkl z => hmono z hkl)
      f.continuous hpoint
  have hlimitRange (z : Cyl) : 0 ≤ f z ∧ f z ≤ a := by
    constructor
    · exact ge_of_tendsto (hpoint z) (Eventually.of_forall fun k => (hrep k z.1.2 z.2.2 z.1.1).1)
    · exact le_of_tendsto (hpoint z) (Eventually.of_forall fun k => (hrep k z.1.2 z.2.2 z.1.1).2)
  have hlimitLip (z w : Cyl) :
      |f z-f w| ≤ Lx * PParabolic.spatialLength (z.1.1-w.1.1) + Lt * |z.1.2-w.1.2| := by
    have hz := hwhole.tendsto_at z
    have hw := hwhole.tendsto_at w
    have hlim : Tendsto (fun k => |F k z-F k w|) atTop (𝓝 |f z-f w|) :=
      (hz.sub hw).abs
    apply le_of_tendsto hlim
    exact Eventually.of_forall fun k => hjoint k w.1.2 w.2.2 z.1.2 z.2.2 z.1.1 w.1.1
  refine ⟨u, U, hsol, huniq, hbounds, hcap, hprops, horder, f, f.continuous, ?_, ?_, hlimitRange, ?_⟩
  · refine ⟨φ, hφ, ?_⟩
    change TendstoUniformly (fun k z => F (φ k) z) f atTop
    exact hsubUniform
  · change TendstoUniformly (fun k z => F k z) f atTop
    exact hwhole
  · intro x y t s hx ht hy hs
    let z : Cyl := ⟨(x,t), ⟨hx,ht⟩⟩
    let w : Cyl := ⟨(y,s), ⟨hy,hs⟩⟩
    exact hlimitLip z w

end Wiener.Evolution.Penalty
end
