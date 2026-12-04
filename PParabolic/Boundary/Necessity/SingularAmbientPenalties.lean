/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Limits.FiniteMaxPotentialConvergence
import Mathlib.Tactic
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.Comparison
open scoped Topology ENNReal NNReal

/-- The fixed ambient reference and the source penalties for every finite
subfamily of the once-chosen singular tail. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.necessity_singular_ambient_penalties_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : Bornology.IsBounded Θ)
    (N : ℕ) (sN a : ℝ) (ha : 0 < a)
    (r : ℕ → ℝ) (rmax : ℝ) (hr : ∀ i, N ≤ i → 0 ≤ r i ∧ r i ≤ rmax)
    (O L : ℕ → Set (PParabolic.Space n × ℝ)) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (R0 t0 : ℝ)
    (hband : ∀ i, N ≤ i → O i ∪ L i ⊆ PParabolic.euclideanBall R0 ×ˢ Icc t0 0)
    (hψ : ∀ i, N ≤ i → ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧
      HasCompactSupport (ψi i) ∧ tsupport (ψi i) ⊆ O i ∪ L i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a) :
    ∃ R b c : ℝ, 0 < R ∧ b < c ∧
      (∃ ε : ℝ, 0 < ε ∧
        (∀ z ∈ Θ, PParabolic.spatialLength z.1 ≤ R-ε) ∧
        (∀ i, N ≤ i → ∀ x ∈ closure (PParabolic.euclideanBall (n := n) (64*r i)),
          PParabolic.spatialLength x ≤ R-ε) ∧
        (∀ i, N ≤ i → ∀ z ∈ O i ∪ L i, PParabolic.spatialLength z.1 ≤ R-ε)) ∧
      (∀ z ∈ Θ, PParabolic.spatialLength z.1 < R ∧ b < z.2) ∧ b < -10*sN ∧ 0 < c ∧
      (∀ i, N ≤ i → closure (PParabolic.euclideanBall (n := n) (64*r i)) ⊆ PParabolic.euclideanBall R) ∧
      (∀ i, N ≤ i → O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      ∀ (I : Finset ℕ) (hI : I.Nonempty), (∀ i ∈ I, N ≤ i) →
        let ψ := I.sup' hI ψi
        ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ U : PParabolic.Space n × ℝ → ℝ,
          Continuous ψ ∧ HasCompactSupport ψ ∧
          tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
          (∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) ∧
          (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1),
            PParabolic.balayage p R b ψ z = (U z : EReal)) ∧
          (∀ j T (hT : b < T),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
          (∀ j T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (paths j T hT).interior t) ∧
          (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a) ∧
          (∀ j T (_hT : b < T) (t : PParabolic.FunctionSpaces.Evolution.Time b T) x, x ∈ PParabolic.euclideanBall R →
            PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ x t (u j (x,t.val)) =
              ((j+1:ℕ):ℝ) * max (ψ (x,t.val)-u j (x,t.val)) 0) := by
  classical
  obtain ⟨B,hB⟩ := hΘ.exists_norm_le
  let R := (‖PParabolic.HilbertVec.ofVecL n‖+1)*|B| + |R0| + 64*|rmax| + 2
  let b := -|B| - |t0| - |10*sN| - 2
  let c : ℝ := 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hbc : b < c := by dsimp [b,c]; have := abs_nonneg B; have := abs_nonneg t0; have := abs_nonneg (10*sN); linarith
  have hθmargin (z : PParabolic.Space n × ℝ) (hz : z ∈ Θ) : PParabolic.spatialLength z.1 ≤ R-1 ∧ b < z.2 := by
    have hzB := hB z hz
    have hx : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have ht : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have hl : PParabolic.spatialLength z.1 ≤ (‖PParabolic.HilbertVec.ofVecL n‖+1) * ‖z.1‖ := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, ← PParabolic.HilbertVec.ofVecL_apply]
      exact ((PParabolic.HilbertVec.ofVecL n).le_opNorm z.1).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    rw [Real.norm_eq_abs] at ht
    have hza := neg_abs_le z.2
    constructor
    · have hnorm : ‖z.1‖ ≤ |B| := hx.trans (hzB.trans (le_abs_self B))
      have hm := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ ‖PParabolic.HilbertVec.ofVecL n‖+1)
      dsimp [R]; have := abs_nonneg R0; have := abs_nonneg rmax; linarith
    · dsimp [b]; have := abs_nonneg t0; have := abs_nonneg (10*sN); have := le_abs_self B; linarith
  have hθ (z : PParabolic.Space n × ℝ) (hz : z ∈ Θ) : PParabolic.spatialLength z.1 < R ∧ b < z.2 := by
    have h := hθmargin z hz
    exact ⟨by linarith [h.1],h.2⟩
  have hballmargin (i : ℕ) (hi : N ≤ i) (x : PParabolic.Space n)
      (hx : x ∈ closure (PParabolic.euclideanBall (n := n) (64*r i))) : PParabolic.spatialLength x ≤ R-1 := by
    have hlenc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hcl : closure (PParabolic.euclideanBall (n := n) (64*r i)) ⊆ {x | PParabolic.spatialLength x ≤ 64*r i} :=
      closure_minimal (fun _ hx => (show PParabolic.spatialLength _ < 64*r i from hx).le)
        (isClosed_Iic.preimage hlenc)
    have := (hr i hi).2
    dsimp [R]
    have := abs_nonneg B
    have := abs_nonneg R0
    have := le_abs_self rmax
    have hxl := hcl hx
    change PParabolic.spatialLength x ≤ 64*r i at hxl
    have := mul_nonneg (show (0:ℝ) ≤ ‖PParabolic.HilbertVec.ofVecL n‖+1 by positivity) (abs_nonneg B)
    linarith
  have hball (i : ℕ) (hi : N ≤ i) : closure (PParabolic.euclideanBall (n := n) (64*r i)) ⊆ PParabolic.euclideanBall R := by
    intro x hx
    change PParabolic.spatialLength x < R
    linarith [hballmargin i hi x hx]
  have hOmargin (i : ℕ) (hi : N ≤ i) (z : PParabolic.Space n × ℝ) (hz : z ∈ O i ∪ L i) :
      PParabolic.spatialLength z.1 ≤ R-1 := by
    have h := (hband i hi hz).1
    change PParabolic.spatialLength z.1 < R0 at h
    dsimp [R]
    have := mul_nonneg (show (0:ℝ) ≤ ‖PParabolic.HilbertVec.ofVecL n‖+1 by positivity) (abs_nonneg B)
    have := abs_nonneg rmax
    have := le_abs_self R0
    linarith
  have href (i : ℕ) (hi : N ≤ i) : O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz
    have h := hband i hi hz
    refine ⟨?_,?_,?_⟩
    · change PParabolic.spatialLength z.1 < R
      have hz' : PParabolic.spatialLength z.1 < R0 := h.1
      dsimp [R]; have := mul_nonneg (show (0:ℝ) ≤ ‖PParabolic.HilbertVec.ofVecL n‖+1 by positivity) (abs_nonneg B); have := abs_nonneg rmax; have := le_abs_self R0; linarith
    · dsimp [b]; have := abs_nonneg B; have := abs_nonneg (10*sN); have := neg_abs_le t0; linarith [h.2.1]
    · dsimp [c]; linarith [h.2.2]
  refine ⟨R,b,c,hR,hbc,⟨1,by norm_num,fun z hz => (hθmargin z hz).1,hballmargin,hOmargin⟩,hθ,?_,by dsimp [c]; norm_num,hball,href,?_⟩
  · dsimp [b]; have := abs_nonneg B; have := abs_nonneg t0; have h := le_abs_self (10*sN); linarith
  · intro I hI htail
    obtain ⟨hψc,hψcompact,hsψ,hbounds,hpE,paths,u,f,U,G,H,μ,ν,B0,C0,hall,_⟩ :=
      PParabolic.Capacity.Internal.Necessity.necessity_finite_max_potentials_use_source hn p (Or.inl ⟨hpc,hp2⟩) R hR b c a hbc ha.le I hI ψi O L
        (fun i hi => hψ i (htail i hi)) (fun i hi => href i (htail i hi))
    rcases hall with ⟨hsol,_huniq,_hcont,hrep,hu,_hmono,_hf,_hunif,_hUc,_hUi,hbal,_rest⟩
    refine ⟨hpE,paths,u,U,hψc,hψcompact,hsψ,hbounds,hbal,hsol,?_,hu,?_⟩
    · intro j T hT
      exact (hrep j T hT).2
    · intro j T _hT t x hx
      have hnonneg := (hu j (x,t.val) ⟨hx,t.property.1⟩).1
      simp only [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, max_eq_left hnonneg]
end Wiener.Necessity
