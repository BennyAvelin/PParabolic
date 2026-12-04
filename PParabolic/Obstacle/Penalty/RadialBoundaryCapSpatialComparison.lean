/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.RadialBoundaryCap
public import PParabolic.Obstacle.Penalty.SmoothTranslations
import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Regularity.Power.JointCutoff
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Evolution
open scoped ENNReal Topology NNReal
namespace Wiener.Evolution.Penalty

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap_linear_shell_bound {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) :
    ∀ x : PParabolic.Space n, PParabolic.spatialLength x ≤ R →
      PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (R - PParabolic.spatialLength x) := by
  classical
  let f : ℝ → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R
  let F : PParabolic.Space n → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R
  have hprops := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties (n := n) hn p a r R ha hr hrR
  obtain ⟨_, _, hfr, hfR, hderiv, hderivC, _, _, _, _, _, hinner, _, hbounds, _, _, _, _⟩ := hprops
  obtain ⟨C, hC0, hCderiv⟩ := hderivC
  have hset : BddAbove ((fun s => |deriv f s|) '' Icc r R) := by
    refine ⟨C, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    exact hCderiv s hs
  have hderivL (s : ℝ) (hs : s ∈ Icc r R) :
      |deriv f s| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R := by
    have hs' : (fun t => |deriv f t|) s ∈
        (fun t => |deriv f t|) '' Icc r R := ⟨s, hs, rfl⟩
    change |deriv f s| ≤ sSup ((fun t => |deriv f t|) '' Icc r R)
    exact le_csSup hset hs'
  have hL0 : 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R :=
    (abs_nonneg (deriv f r)).trans (hderivL r ⟨le_rfl, hrR.le⟩)
  have hmv (s : ℝ) (hs : s ∈ Icc r R) :
      |f s - f R| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (R - s) := by
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hderiv t ht).differentiableAt)
      (fun t ht => hderivL t ht)
      (convex_Icc r R) hs (show R ∈ Icc r R by constructor <;> linarith)
    have hmNorm : |f R - f s| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (R-s) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)] using hm
    simpa only [abs_sub_comm] using hmNorm
  have hfr' : f r = a := by simpa only [f] using hfr
  have hfR' : f R = 0 := by simpa only [f] using hfR
  intro x hx
  have hbounds' (y : PParabolic.Space n) (hy : PParabolic.spatialLength y ≤ R) : 0 ≤ F y ∧ F y ≤ a :=
    hbounds y hy
  by_cases hxr : PParabolic.spatialLength x ≤ r
  · have hfr0 : 0 ≤ f r := by rw [hfr']; exact ha
    have hfa : f r ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (R-r) := by
      have hm := hmv r ⟨le_rfl, hrR.le⟩
      rw [hfR', sub_zero, abs_of_nonneg hfr0] at hm
      exact hm
    have hFr : F x = a := hinner x hxr
    change F x ≤ _
    calc
      F x = f r := by rw [hFr, hfr']
      _ ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (R-r) := hfa
      _ ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (R-PParabolic.spatialLength x) :=
        mul_le_mul_of_nonneg_left (by linarith : R-r ≤ R-PParabolic.spatialLength x) hL0
  · have hsr : r < PParabolic.spatialLength x := lt_of_not_ge hxr
    have hfs : f (PParabolic.spatialLength x) = F x := by
      simp [F, PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap, PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapProfile, f, not_le.mpr hsr]
    have hFnonneg : 0 ≤ F x := (hbounds' x hx).1
    have hfrange : PParabolic.spatialLength x ∈ Icc r R := ⟨hsr.le, hx⟩
    have hm := hmv (PParabolic.spatialLength x) hfrange
    have hfn : 0 ≤ f (PParabolic.spatialLength x) := by rw [hfs]; exact hFnonneg
    rw [hfR', sub_zero, abs_of_nonneg hfn] at hm
    change F x ≤ _
    simpa only [hfs] using hm


private theorem spatialLength_add_le_shell {n : ℕ} (x q : PParabolic.Space n) :
    PParabolic.spatialLength (x+q) ≤ PParabolic.spatialLength x + PParabolic.spatialLength q := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  change ‖PParabolic.HilbertVec.ofVecL n (x+q)‖ ≤
    ‖PParabolic.HilbertVec.ofVecL n x‖ + ‖PParabolic.HilbertVec.ofVecL n q‖
  rw [map_add]
  exact norm_add_le _ _

private theorem spatialLength_sub_triangle_shell {n : ℕ} (x q : PParabolic.Space n) :
    PParabolic.spatialLength x ≤ PParabolic.spatialLength (x+q) + PParabolic.spatialLength q := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  change ‖PParabolic.HilbertVec.ofVecL n x‖ ≤
    ‖PParabolic.HilbertVec.ofVecL n (x+q)‖ + ‖PParabolic.HilbertVec.ofVecL n q‖
  have heq : PParabolic.HilbertVec.ofVecL n x =
      PParabolic.HilbertVec.ofVecL n (x+q) - PParabolic.HilbertVec.ofVecL n q := by
    rw [← map_sub]
    congr 1
    abel
  rw [heq]
  exact norm_sub_le _ _

/-- A positive-part level above the source and cap slopes is inactive in a
collar of the actual overlap boundary. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap_collar_difference_bound {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (a r R : ℝ)
    (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (x q : PParabolic.Space n) (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : PParabolic.spatialLength x ≤ R) (hqx : PParabolic.spatialLength (x+q) ≤ R)
    (hcollar : R-PParabolic.spatialLength x ≤ δ ∨ R-PParabolic.spatialLength (x+q) ≤ δ)
    (f g : PParabolic.Space n → ℝ)
    (hf : 0 ≤ f x ∧ f x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x)
    (hg : 0 ≤ g (x+q) ∧ g (x+q) ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R (x+q)) :
    |g (x+q)-f x| ≤
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (PParabolic.spatialLength q+δ) := by
  have hprops := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties (n := n) hn p a r R ha hr hrR
  obtain ⟨_, _, hfr, hfR, hderiv, hderivC, _, _, _, _, _, hinner, _, hbounds, _, _, _, _⟩ := hprops
  have hFnonneg (y : PParabolic.Space n) (hy : PParabolic.spatialLength y ≤ R) :
      0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R y := (hbounds y hy).1
  have hL0 : 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R := by
    obtain ⟨C,_,hCderiv⟩ := hderivC
    have hset : BddAbove
        ((fun s => |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s|) '' Icc r R) := by
      refine ⟨C,?_⟩
      rintro y ⟨s,hs,rfl⟩
      exact hCderiv s hs
    change 0 ≤ sSup
      ((fun s => |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s|) '' Icc r R)
    have hmem : |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) r| ∈
        (fun s => |deriv (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapAnnular n p a r R) s|) '' Icc r R :=
      ⟨r, ⟨le_rfl, hrR.le⟩, rfl⟩
    exact (abs_nonneg _).trans (le_csSup hset hmem)
  have hFx : PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x ≤
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (R-PParabolic.spatialLength x) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap_linear_shell_bound hn p a r R ha hr hrR x hx
  have hFy : PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R (x+q) ≤
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (R-PParabolic.spatialLength (x+q)) :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap_linear_shell_bound hn p a r R ha hr hrR (x+q) hqx
  have hq0 : 0 ≤ PParabolic.spatialLength q := Real.sqrt_nonneg _
  have hM0 : 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (PParabolic.spatialLength q+δ) :=
    mul_nonneg hL0 (add_nonneg hq0 hδ)
  have hFxM : PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x ≤
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (PParabolic.spatialLength q+δ) := by
    rcases hcollar with hnear | hnear
    · exact hFx.trans (mul_le_mul_of_nonneg_left (by linarith) hL0)
    · have htri := Wiener.Evolution.Penalty.spatialLength_add_le_shell x q
      have hslack : R-PParabolic.spatialLength x ≤ PParabolic.spatialLength q+δ := by linarith
      exact hFx.trans (mul_le_mul_of_nonneg_left hslack hL0)
  have hFyM : PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R (x+q) ≤
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R * (PParabolic.spatialLength q+δ) := by
    rcases hcollar with hnear | hnear
    · have htri := Wiener.Evolution.Penalty.spatialLength_sub_triangle_shell x q
      have hslack : R-PParabolic.spatialLength (x+q) ≤ PParabolic.spatialLength q+δ := by linarith
      exact hFy.trans (mul_le_mul_of_nonneg_left hslack hL0)
    · exact hFy.trans (mul_le_mul_of_nonneg_left (by linarith) hL0)
  apply abs_le.mpr
  constructor <;> linarith [hf.1, hf.2, hg.1, hg.2, hFxM, hFyM, hM0]

/-- The cap collar's closed core admits a genuine smooth compact cutoff in
the full translated-ball overlap. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.exists_overlap_core_cutoff {n : ℕ} (R δ : ℝ) (q : PParabolic.Space n)
    (hδ : 0 < δ) :
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R) ∧
      ∀ x : PParabolic.Space n, PParabolic.spatialLength x ≤ R-δ →
        PParabolic.spatialLength (x+q) ≤ R-δ → χ x = 1 := by
  let K : Set (PParabolic.Space n) := {x | PParabolic.spatialLength x ≤ R-δ ∧ PParabolic.spatialLength (x+q) ≤ R-δ}
  let U : Set (PParabolic.Space n) := PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)
  have hlength : Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
    have heq : (PParabolic.spatialLength : PParabolic.Space n → ℝ) = fun x => ‖PParabolic.HilbertVec.ofVec x‖ :=
      funext PParabolic.Analysis.spatialLength_eq_norm
    rw [heq]
    exact (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hKclosed : IsClosed K := by
    change IsClosed {x | PParabolic.spatialLength x ≤ R-δ ∧ PParabolic.spatialLength (x+q) ≤ R-δ}
    exact (isClosed_le hlength continuous_const).inter
      (isClosed_le (hlength.comp (continuous_id.add continuous_const)) continuous_const)
  have hKbox : K ⊆ Set.pi Set.univ (fun _ : Fin n => Icc (-R) R) := by
    intro x hx i _
    have hxi : |x i| ≤ PParabolic.spatialLength x := by
      calc
        |x i| = ‖(PParabolic.HilbertVec.ofVec x) i‖ := by simp
        _ ≤ ‖PParabolic.HilbertVec.ofVec x‖ := PiLp.norm_apply_le _ i
        _ = PParabolic.spatialLength x := (PParabolic.Analysis.spatialLength_eq_norm x).symm
    exact abs_le.mp (hxi.trans (hx.1.trans (by linarith)))
  have hKcompact : IsCompact K :=
    (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).of_isClosed_subset hKclosed hKbox
  have hUopen : IsOpen U := by
    change IsOpen (PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R))
    exact (PParabolic.Analysis.isOpen_euclideanBall R).inter
      ((PParabolic.Analysis.isOpen_euclideanBall R).preimage (continuous_id.add continuous_const))
  have hKU : K ⊆ U := by
    intro x hx
    change x ∈ PParabolic.euclideanBall R ∧ x+q ∈ PParabolic.euclideanBall R
    constructor <;> change PParabolic.spatialLength _ < R <;> linarith [hx.1, hx.2]
  obtain ⟨χ,hχ,hcχ,hsχ,_,hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKcompact hUopen hKU
  refine ⟨χ,hχ,hcχ,?_,?_⟩
  · simpa only [U] using hsχ
  · intro x hx hxq
    exact subset_of_mem_nhdsSet hχ1 ⟨hx,hxq⟩

private theorem smoothObstacleSpatialGradient_continuous {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Continuous (fun z : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => ψ (x,z.2)) z.1) := by
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => ψ (x,z.2)) z.1
  have hG : G = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ := by
    funext z
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
      (y := z) ((hψ.differentiable (by simp)).differentiableAt)
  change Continuous G
  rw [hG]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
    (hψ.of_le (by norm_num))

private theorem smoothObstacleSpatialGradient_hasCompactSupport {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) :
    HasCompactSupport (fun z : PParabolic.Space n × ℝ =>
      PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => ψ (x,z.2)) z.1) := by
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => ψ (x,z.2)) z.1
  have hG : G = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ := by
    funext z
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
      (y := z) ((hψ.differentiable (by simp)).differentiableAt)
  change HasCompactSupport G
  rw [hG]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcψ

private theorem smoothObstacleSpatialSlope_bddAbove {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) :
    BddAbove (Set.range (fun z : PParabolic.Space n × ℝ =>
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => ψ (x,z.2)) z.1‖)) := by
  have hcont := smoothObstacleSpatialGradient_continuous ψ hψ
  have hcompact := smoothObstacleSpatialGradient_hasCompactSupport ψ hψ hcψ
  obtain ⟨C,hC⟩ := hcont.norm.bddAbove_range_of_hasCompactSupport hcompact.norm
  refine ⟨C,?_⟩
  rintro _ ⟨z,rfl⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC (Set.mem_range_self z)

/-- The literal physical-gradient supremum of a compact smooth obstacle is
nonnegative and bounds each of its spatial derivatives. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope_nonneg_and_bound {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) :
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ ∧
      ∀ z : PParabolic.Space n × ℝ,
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => ψ (x,z.2)) z.1‖ ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ := by
  have hb := Wiener.Evolution.Penalty.smoothObstacleSpatialSlope_bddAbove ψ hψ hcψ
  constructor
  · have h := le_csSup hb (Set.mem_range_self (0 : PParabolic.Space n × ℝ))
    exact (norm_nonneg _).trans h
  · intro z
    exact le_csSup hb (Set.mem_range_self z)

/-- The source difference is controlled by the source's literal spatial slope. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope_obstacle_bound {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (x y : PParabolic.Space n) (t : ℝ) :
    |ψ (y,t)-ψ (x,t)| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ * PParabolic.spatialLength (y-x) := by
  let f : PParabolic.Space n → ℝ := fun z => ψ (z,t)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    hψ.comp (contDiff_id.prodMk contDiff_const)
  have hm := PParabolic.FunctionSpaces.Internal.smooth_segment_abs_sub_le_gradient f hf x y
  have hgradCont : Continuous (fun z : PParabolic.Space n =>
      ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i))‖) := by
    exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi fun i => (hf.continuous_fderiv (by simp)).clm_apply continuous_const)).norm
  have hbound (s : ℝ) :
      ‖PParabolic.HilbertVec.ofVec (fun i =>
        fderiv ℝ f (AffineMap.lineMap x y s) (PParabolic.FunctionSpaces.Internal.basisVec i))‖ ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ := by
    have hs := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope_nonneg_and_bound ψ hψ hcψ
    have heq : fderiv ℝ f (AffineMap.lineMap x y s) =
        fderiv ℝ (fun z => ψ (z,(t:ℝ))) (AffineMap.lineMap x y s) := rfl
    have hgradEq : PParabolic.HilbertVec.ofVec (fun i =>
        fderiv ℝ f (AffineMap.lineMap x y s) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        PParabolic.FunctionSpaces.smoothSpatialGradient (fun z => ψ (z,t)) (AffineMap.lineMap x y s) := by
      apply PiLp.ext
      intro i
      rfl
    rw [hgradEq]
    exact hs.2 (AffineMap.lineMap x y s,t)
  have hInt : (∫ s : ℝ in 0..1,
      ‖PParabolic.HilbertVec.ofVec (fun i =>
        fderiv ℝ f (AffineMap.lineMap x y s) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) ≤
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ := by
    calc
      _ ≤ ∫ s : ℝ in 0..1, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ :=
        intervalIntegral.integral_mono (by norm_num) (hgradCont.comp
          AffineMap.lineMap_continuous |>.intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1) hbound
      _ = PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ := by simp
  change |f y-f x| ≤ _
  calc
    |f y-f x| ≤ (∫ s : ℝ in 0..1,
        ‖PParabolic.HilbertVec.ofVec (fun i =>
          fderiv ℝ f (AffineMap.lineMap x y s) (PParabolic.FunctionSpaces.Internal.basisVec i))‖) *
        ‖PParabolic.HilbertVec.ofVec (y-x)‖ := hm
    _ ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ * PParabolic.spatialLength (y-x) := by
      rw [← PParabolic.Analysis.spatialLength_eq_norm]
      exact mul_le_mul_of_nonneg_right hInt (Real.sqrt_nonneg _)

end Wiener.Evolution.Penalty
