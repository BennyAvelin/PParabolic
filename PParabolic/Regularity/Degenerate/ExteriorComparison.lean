/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ExteriorWave
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Equation.Weak.Basic.Profiles
public import PParabolic.Equation.Weak.Basic.Adapters
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceKernel
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TracePositivity
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
public import PParabolic.Analysis.PositivePartEnergy
import PParabolic.Existence.Reaction.ClippedEvolutionBounds
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Equation.Replacement.Order.BoundaryNorm
import PParabolic.Regularity.Singular.Comparison.RestrictedEnergy
import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Singular.RawEnergyComparison
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Regularity.Singular.Extinction.BarrierEquation
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Equation.Weak.OpenDomain
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.BoundaryTrace
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace Wiener.LocalEnergy.Degenerate

/-- The annulus used by the exterior comparison has compact closure and stays
uniformly away from the radial singularity at the origin. -/
private theorem exterior_annulus_geometry_for_exterior_comparison {n : ℕ} (R R1 : ℝ) (hR : 0 < R)
    (_hRR1 : R < R1) :
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    IsOpen A ∧ Bornology.IsBounded A ∧ IsCompact (closure A) ∧
      ∀ x ∈ closure A, 0 < PParabolic.spatialLength x := by
  dsimp only
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hAopen : IsOpen (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}) :=
    (PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_lt continuous_const hlen)
  have hAbounded : Bornology.IsBounded
      (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}) :=
    (PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left
  have hAlower : PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x} ⊆
      {x : PParabolic.Space n | R ≤ PParabolic.spatialLength x} := by
    intro x hx
    rcases hx with ⟨_,hxR⟩
    change R < PParabolic.spatialLength x at hxR
    exact (le_of_lt hxR)
  have hclosedLower : IsClosed {x : PParabolic.Space n | R ≤ PParabolic.spatialLength x} :=
    isClosed_le continuous_const hlen
  have hclosureLower : closure (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}) ⊆
      {x : PParabolic.Space n | R ≤ PParabolic.spatialLength x} := closure_minimal hAlower hclosedLower
  have hclosureBounded : Bornology.IsBounded
      (closure (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x})) := hAbounded.closure
  have hcompact : IsCompact
      (closure (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x})) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hclosureBounded
  refine ⟨hAopen, hAbounded, hcompact, ?_⟩
  intro x hx
  have hxR := hclosureLower hx
  exact lt_of_lt_of_le hR hxR

/-- The radial weak-gradient construction applies on the full annulus, including
its inner boundary in the compact closure. -/
private theorem exterior_wave_annular_weak_gradient_for_exterior_comparison {n : ℕ}
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R R1 a b : ℝ)
    (hR : 0 < R) (hRR1 : R < R1) (ha : 0 < a) (t : ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun u : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (u-b)
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    PParabolic.FunctionSpaces.HasWeakGradientOn A
      (fun x => min a (a * (max 0 (d t - PParabolic.spatialLength x)) ^ q))
      (fun x => (deriv (fun r : ℝ => min a (a * (max 0 (d t-r)) ^ q))
        (PParabolic.spatialLength x) / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x) := by
  intro q d A
  obtain ⟨hoA, _hbA, hcA, hrA⟩ := exterior_annulus_geometry_for_exterior_comparison R R1 hR hRR1
  have hq : 1 < q := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_radial_weak_gradient p.val a q (d t) ha hq A
    hoA hcA hrA

/-- Each time slice of the explicit wave has its Sobolev pair on the annulus,
with the radial gradient given in the statement. -/
private theorem exterior_wave_annular_spatial_profile_for_exterior_comparison {n : ℕ}
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R R1 a b : ℝ)
    (hR : 0 < R) (hRR1 : R < R1) (ha : 0 < a) (t : ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun u : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (u-b)
    let W := fun z : PParabolic.Space n × ℝ => min a (a * (max 0 (d z.2-PParabolic.spatialLength z.1)) ^ q)
    let G := fun z : PParabolic.Space n × ℝ =>
      (deriv (fun r : ℝ => min a (a * (max 0 (d z.2-r)) ^ q))
        (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (exterior_annulus_geometry_for_exterior_comparison R R1 hR hRR1).1
    ∃ z : PParabolic.Sobolev p.val hoA,
      z.val.fst =ᵐ[volume.restrict A] (fun x => W (x,t)) ∧
      z.val.snd =ᵐ[volume.restrict A] (fun x => G (x,t)) := by
  intro q d W G A hoA
  obtain ⟨_ho, hbA, hcA, hrA⟩ := exterior_annulus_geometry_for_exterior_comparison R R1 hR hRR1
  let Wsp : PParabolic.Space n × ℝ → ℝ := fun z => min a (a * (max 0 (d z.2-PParabolic.spatialLength z.1)) ^ q)
  let Gsp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (deriv (fun r : ℝ => min a (a * (max 0 (d z.2-r)) ^ q))
      (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1
  have hfinite : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hcA.measure_lt_top).ne
  have hWcont : Continuous Wsp := by
    dsimp [Wsp, d, q]
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_continuous p a R b
  have hW : MemLp (fun x : PParabolic.Space n => Wsp (x,t)) p.val.q (volume.restrict A) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_spatial_memLp_of_continuous A hoA hcA (fun x => Wsp (x,t))
      (hWcont.comp (continuous_id.prodMk continuous_const)).continuousOn p.val.q
  have hGjoint : Measurable Gsp := by
    dsimp [Gsp, d, q]
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_gradient_measurable p a R b
  have hGmeas : Measurable (fun x : PParabolic.Space n => Gsp (x,t)) :=
    hGjoint.comp (measurable_id.prodMk measurable_const)
  have hG : MemLp (fun x : PParabolic.Space n => Gsp (x,t)) p.val.q (volume.restrict A) := by
    apply MemLp.of_bound hGmeas.aestronglyMeasurable (a*q)
    filter_upwards [ae_restrict_mem hoA.measurableSet] with x hx
    rcases hx with ⟨_, hxR⟩
    change R < PParabolic.spatialLength x at hxR
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_gradient_bound p a R b ha (x,t) (lt_trans hR hxR)
  let gradCoord : PParabolic.Space n × ℝ → PParabolic.Space n := fun z =>
    fun i => (deriv (fun r : ℝ => min a (a * (max 0 (d z.2-r)) ^ q))
      (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) * z.1 i
  have hweak0 := exterior_wave_annular_weak_gradient_for_exterior_comparison (n := n) p R R1 a b hR hRR1 ha t
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn A (fun x => Wsp (x,t)) (fun x => gradCoord (x,t)) := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hweak0))
    · filter_upwards with x
      rfl
    · intro i
      filter_upwards with x
      simp [gradCoord, d, q, smul_eq_mul]
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p.val A :=
    WithLp.toLp p.val.q (hW.toLp (fun x => Wsp (x,t)), hG.toLp (fun x => Gsp (x,t)))
  let wf : PParabolic.FunctionSpaces.W1pFunction A p.val.q := {
    toFun := fun x => Wsp (x,t)
    grad := fun x => gradCoord (x,t)
    memLp := hW
    gradMemLp := fun i => by
      simpa [Gsp, gradCoord, PParabolic.HilbertVec.ofVecL_apply] using (hG.eval_piLp i)
    hasWeakGradient := hweak }
  have hpair : PParabolic.FunctionSpaces.Internal.IsSobolevPair p.val A pair := by
    apply (PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p.val pair).2
    refine ⟨wf, ?_, ?_⟩
    · change (hW.toLp (fun x => Wsp (x,t)) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict A]
        (fun x => Wsp (x,t))
      exact hW.coeFn_toLp
    · filter_upwards [hG.coeFn_toLp] with x hx
      change (hG.toLp (fun x => Gsp (x,t)) : PParabolic.Space n → PParabolic.HilbertVec n) x =
        PParabolic.HilbertVec.ofVec (gradCoord (x,t))
      rw [hx]
      ext i
      simp [Gsp, gradCoord, smul_eq_mul]
  refine ⟨⟨pair,hpair⟩, ?_, ?_⟩
  · change (hW.toLp (fun x => Wsp (x,t)) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict A]
      (fun x => Wsp (x,t))
    exact hW.coeFn_toLp
  · change (hG.toLp (fun x => Gsp (x,t)) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict A]
      (fun x => Gsp (x,t))
    exact hG.coeFn_toLp


/-- The exterior side of a sphere is a strict Lipschitz graph in the outward
normal direction. -/
private theorem exterior_ball_chart_iff_for_exterior_comparison {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : E) (he : ‖e‖ = 1) (R : ℝ) (hR : 0 < R)
    (w : E) (hw : ‖w‖ < R) :
    R < ‖R • e + w‖ ↔
      Real.sqrt (R^2 - ‖w - (inner ℝ e w) • e‖^2) - R < inner ℝ e w := by
  let s := inner ℝ e w
  have hsabs : |s| ≤ ‖w‖ := by
    calc
      |inner ℝ e w| ≤ ‖e‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ = ‖w‖ := by rw [he, one_mul]
  have hs : -R < s ∧ s < R := (abs_lt.mp (lt_of_le_of_lt hsabs hw))
  have hv : ‖w-s•e‖^2 = ‖w‖^2-s^2 := by
    rw [norm_sub_sq_real,inner_smul_right,
      show inner ℝ w e = s from real_inner_comm e w,
      norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
    change ‖w‖^2-2*(s*s)+s^2 = _
    ring
  have hnorm : ‖R•e+w‖^2 = R^2+2*R*s+‖w‖^2 := by
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hR,he,mul_one,
      real_inner_smul_left]
    ring
  have hw2 : ‖w‖^2 < R^2 := (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hw
  have hrad : 0 ≤ R^2-‖w-s•e‖^2 := by
    rw [hv]
    nlinarith [sq_nonneg s]
  rw [← sq_lt_sq₀ hR.le (norm_nonneg _), hnorm]
  rw [sub_lt_iff_lt_add, Real.sqrt_lt hrad (by linarith [hs.1])]
  rw [hv]
  constructor <;> intro h <;> nlinarith [sq_nonneg (R+s)]

/-- Every positive-radius exterior of a coordinate Euclidean ball has
locally Lipschitz boundary with its outward radial orientation. -/
private theorem hasLipschitzBoundary_exteriorBall_for_exterior_comparison {n : ℕ} {R : ℝ} (hR : 0 < R) :
    PParabolic.Analysis.HasLipschitzBoundary {x : PParabolic.Space n | R < PParabolic.spatialLength x} := by
  intro x hx
  have hlenCont : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength y) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hxR' : R = PParabolic.spatialLength x :=
    frontier_lt_subset_eq continuous_const hlenCont hx
  have hxR : PParabolic.spatialLength x = R := hxR'.symm
  let X := PParabolic.HilbertVec.ofVec x
  have hX : ‖X‖ = R := (PParabolic.Analysis.spatialLength_eq_norm x).symm.trans hxR
  let e : PParabolic.HilbertVec n := R⁻¹ • X
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),hX]
    exact inv_mul_cancel₀ hR.ne'
  have hXe : X = R • e := by
    dsimp only [e]
    rw [smul_smul]
    have heq : R*R⁻¹ = 1 := by field_simp
    rw [heq,one_smul]
  let f : PParabolic.HilbertVec n → ℝ := fun v => Real.sqrt (R^2-‖v‖^2)-R
  have hsqrt : ContDiffAt ℝ 1 (fun v : PParabolic.HilbertVec n => Real.sqrt (R^2-‖v‖^2)) 0 := by
    apply (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
    simpa only [norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero] using
      (sq_pos_of_pos hR).ne'
  have hf : ContDiffAt ℝ 1 f 0 := by
    dsimp only [f]
    exact hsqrt.sub contDiffAt_const
  obtain ⟨K,s,hs,hlip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨g,hg,hfg⟩ := hlip.extend_real
  have hg0 : g 0 = 0 := by
    calc
      g 0 = f 0 := (hfg (mem_of_mem_nhds hs)).symm
      _ = 0 := by simp [f, Real.sqrt_sq hR.le]
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
  let r := min (R/2) (ε/4)
  have hr : 0 < r := lt_min (half_pos hR) (div_pos hε (by norm_num))
  refine ⟨r,hr,e,he,K,g,hg,hg0,?_⟩
  intro y hy
  let w := PParabolic.HilbertVec.ofVec (y-x)
  have hwSmall : ‖w‖ < r := hy
  have hwR : ‖w‖ < R := hwSmall.trans_le ((min_le_left _ _).trans (by linarith only [hR]))
  have hinner : |inner ℝ e w| ≤ ‖w‖ := by
    simpa only [he,one_mul] using abs_real_inner_le_norm e w
  have htan : ‖PParabolic.Analysis.Internal.tangentialPart e w‖ ≤ 2*‖w‖ := by
    dsimp only [PParabolic.Analysis.Internal.tangentialPart]
    calc
      _ ≤ ‖w‖+‖(inner ℝ e w) • e‖ := norm_sub_le _ _
      _ = ‖w‖+|inner ℝ e w| := by rw [norm_smul,Real.norm_eq_abs,he,mul_one]
      _ ≤ ‖w‖+‖w‖ := add_le_add_right hinner _
      _ = _ := by ring
  have htanε : PParabolic.Analysis.Internal.tangentialPart e w ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    exact htan.trans_lt (by
      have hrε : r ≤ ε/4 := min_le_right _ _
      linarith only [hwSmall,hrε,hε])
  have hgraph : g (PParabolic.Analysis.Internal.tangentialPart e w) = f (PParabolic.Analysis.Internal.tangentialPart e w) :=
    (hfg (hεs htanε)).symm
  have hsum : PParabolic.HilbertVec.ofVec y = R • e+w := by
    rw [← hXe]
    change PParabolic.HilbertVec.ofVecL n y = PParabolic.HilbertVec.ofVecL n x + PParabolic.HilbertVec.ofVecL n (y-x)
    rw [map_sub,add_sub_cancel]
  change R < PParabolic.spatialLength y ↔
    g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))
  rw [hgraph,PParabolic.Analysis.spatialLength_eq_norm,hsum]
  exact exterior_ball_chart_iff_for_exterior_comparison e he R hR w hwR


/-- An outward graph chart at any point of the radius-R sphere. -/
private theorem exists_exterior_sphere_chart_at_for_exterior_comparison {n : ℕ} (R : ℝ) (hR : 0 < R)
    (x : PParabolic.Space n) (hxR : PParabolic.spatialLength x = R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ e : PParabolic.HilbertVec n, ‖e‖ = 1 ∧
      ∃ K : ℝ≥0, ∃ g : PParabolic.HilbertVec n → ℝ, LipschitzWith K g ∧ g 0 = 0 ∧
        ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < ρ →
          (R < PParabolic.spatialLength y ↔
            g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) <
              inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))) := by
  let X := PParabolic.HilbertVec.ofVec x
  have hX : ‖X‖ = R := (PParabolic.Analysis.spatialLength_eq_norm x).symm.trans hxR
  let e : PParabolic.HilbertVec n := R⁻¹ • X
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),hX]
    exact inv_mul_cancel₀ hR.ne'
  have hXe : X = R • e := by
    dsimp only [e]
    rw [smul_smul]
    have heq : R*R⁻¹ = 1 := by field_simp
    rw [heq,one_smul]
  let f : PParabolic.HilbertVec n → ℝ := fun v => Real.sqrt (R^2-‖v‖^2)-R
  have hsqrt : ContDiffAt ℝ 1 (fun v : PParabolic.HilbertVec n => Real.sqrt (R^2-‖v‖^2)) 0 := by
    apply (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
    simpa only [norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero] using
      (sq_pos_of_pos hR).ne'
  have hf : ContDiffAt ℝ 1 f 0 := by
    dsimp only [f]
    exact hsqrt.sub contDiffAt_const
  obtain ⟨K,s,hs,hlip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨g,hg,hfg⟩ := hlip.extend_real
  have hg0 : g 0 = 0 := by
    calc
      g 0 = f 0 := (hfg (mem_of_mem_nhds hs)).symm
      _ = 0 := by simp [f, Real.sqrt_sq hR.le]
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
  let ρ := min (R/2) (ε/4)
  have hρ : 0 < ρ := lt_min (half_pos hR) (div_pos hε (by norm_num))
  refine ⟨ρ,hρ,e,he,K,g,hg,hg0,?_⟩
  intro y hy
  let w := PParabolic.HilbertVec.ofVec (y-x)
  have hwSmall : ‖w‖ < ρ := hy
  have hwR : ‖w‖ < R := hwSmall.trans_le ((min_le_left _ _).trans (by linarith only [hR]))
  have hinner : |inner ℝ e w| ≤ ‖w‖ := by
    simpa only [he,one_mul] using abs_real_inner_le_norm e w
  have htan : ‖PParabolic.Analysis.Internal.tangentialPart e w‖ ≤ 2*‖w‖ := by
    dsimp only [PParabolic.Analysis.Internal.tangentialPart]
    calc
      _ ≤ ‖w‖+‖(inner ℝ e w) • e‖ := norm_sub_le _ _
      _ = ‖w‖+|inner ℝ e w| := by rw [norm_smul,Real.norm_eq_abs,he,mul_one]
      _ ≤ ‖w‖+‖w‖ := add_le_add_right hinner _
      _ = _ := by ring
  have htanε : PParabolic.Analysis.Internal.tangentialPart e w ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    exact htan.trans_lt (by
      have hρε : ρ ≤ ε/4 := min_le_right _ _
      linarith only [hwSmall,hρε,hε])
  have hgraph : g (PParabolic.Analysis.Internal.tangentialPart e w) = f (PParabolic.Analysis.Internal.tangentialPart e w) :=
    (hfg (hεs htanε)).symm
  have hsum : PParabolic.HilbertVec.ofVec y = R • e+w := by
    rw [← hXe]
    change PParabolic.HilbertVec.ofVecL n y = PParabolic.HilbertVec.ofVecL n x + PParabolic.HilbertVec.ofVecL n (y-x)
    rw [map_sub,add_sub_cancel]
  change R < PParabolic.spatialLength y ↔
    g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))
  rw [hgraph,PParabolic.Analysis.spatialLength_eq_norm,hsum]
  exact exterior_ball_chart_iff_for_exterior_comparison e he R hR w hwR

/-- An inward ball graph chart at a specified point on its sphere. -/
private theorem exists_ball_sphere_chart_at_for_exterior_comparison {n : ℕ} (R : ℝ) (hR : 0 < R)
    (x : PParabolic.Space n) (hxR : PParabolic.spatialLength x = R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ e : PParabolic.HilbertVec n, ‖e‖ = 1 ∧
      ∃ K : ℝ≥0, ∃ g : PParabolic.HilbertVec n → ℝ, LipschitzWith K g ∧ g 0 = 0 ∧
        ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < ρ →
          (PParabolic.spatialLength y < R ↔
            g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) <
              inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))) := by
  let X := PParabolic.HilbertVec.ofVec x
  have hX : ‖X‖ = R := (PParabolic.Analysis.spatialLength_eq_norm x).symm.trans hxR
  let e : PParabolic.HilbertVec n := (-R⁻¹) • X
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hR),hX]
    exact inv_mul_cancel₀ hR.ne'
  have hXe : X = (-R) • e := by
    dsimp only [e]
    rw [smul_smul]
    have heq : (-R)*(-R⁻¹) = 1 := by field_simp
    rw [heq,one_smul]
  let f : PParabolic.HilbertVec n → ℝ := fun v => R-Real.sqrt (R^2-‖v‖^2)
  have hf : ContDiffAt ℝ 1 f 0 := by
    apply contDiffAt_const.sub
    apply (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
    simpa only [norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero] using
      (sq_pos_of_pos hR).ne'
  obtain ⟨K,s,hs,hlip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨g,hg,hfg⟩ := hlip.extend_real
  have hg0 : g 0 = 0 := by
    rw [← hfg (mem_of_mem_nhds hs)]
    dsimp only [f]
    rw [norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero,Real.sqrt_sq hR.le,sub_self]
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
  let ρ := min (R/2) (ε/4)
  have hρ : 0 < ρ := lt_min (half_pos hR) (div_pos hε (by norm_num))
  refine ⟨ρ,hρ,e,he,K,g,hg,hg0,?_⟩
  intro y hy
  let w := PParabolic.HilbertVec.ofVec (y-x)
  have hwSmall : ‖w‖ < ρ := hy
  have hwR : ‖w‖ < R := hwSmall.trans_le ((min_le_left _ _).trans (by linarith only [hR]))
  have hinner : |inner ℝ e w| ≤ ‖w‖ := by
    simpa only [he,one_mul] using abs_real_inner_le_norm e w
  have htan : ‖PParabolic.Analysis.Internal.tangentialPart e w‖ ≤ 2*‖w‖ := by
    dsimp only [PParabolic.Analysis.Internal.tangentialPart]
    calc
      _ ≤ ‖w‖+‖(inner ℝ e w) • e‖ := norm_sub_le _ _
      _ = ‖w‖+|inner ℝ e w| := by rw [norm_smul,Real.norm_eq_abs,he,mul_one]
      _ ≤ ‖w‖+‖w‖ := add_le_add_right hinner _
      _ = _ := by ring
  have htanε : PParabolic.Analysis.Internal.tangentialPart e w ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    exact htan.trans_lt (by
      have hρε : ρ ≤ ε/4 := min_le_right _ _
      linarith only [hwSmall,hρε,hε])
  have hgraph : g (PParabolic.Analysis.Internal.tangentialPart e w) = f (PParabolic.Analysis.Internal.tangentialPart e w) :=
    (hfg (hεs htanε)).symm
  have hsum : PParabolic.HilbertVec.ofVec y = (-R) • e+w := by
    rw [← hXe]
    change PParabolic.HilbertVec.ofVecL n y = PParabolic.HilbertVec.ofVecL n x + PParabolic.HilbertVec.ofVecL n (y-x)
    rw [map_sub,add_sub_cancel]
  change PParabolic.spatialLength y < R ↔
    g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))
  rw [hgraph,PParabolic.Analysis.spatialLength_eq_norm,hsum]
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.inward_ball_chart_iff e he R hR w hwR

/-- The actual annulus has two separated sphere charts, one inward at the outer
sphere and one outward at the inner sphere. -/
private theorem hasLipschitzBoundary_exteriorAnnulus_for_exterior_comparison {n : ℕ} (R R1 : ℝ)
    (hR : 0 < R) (hRR1 : R < R1) :
    PParabolic.Analysis.HasLipschitzBoundary
      (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}) := by
  let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hAopen : IsOpen A := (PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_lt continuous_const hlen)
  have hAlower : A ⊆ {x : PParabolic.Space n | R ≤ PParabolic.spatialLength x} := by
    intro x hx
    rcases hx with ⟨_,hxR⟩
    change R < PParabolic.spatialLength x at hxR
    exact le_of_lt hxR
  have hAupper : A ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R1} := by
    intro x hx
    rcases hx with ⟨hxball,_⟩
    change PParabolic.spatialLength x < R1 at hxball
    exact le_of_lt hxball
  have hlowClosed : IsClosed {x : PParabolic.Space n | R ≤ PParabolic.spatialLength x} :=
    isClosed_le continuous_const hlen
  have huppClosed : IsClosed {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R1} :=
    isClosed_le hlen continuous_const
  intro x hx
  rw [hAopen.frontier_eq] at hx
  rcases hx with ⟨hxcl,hxnot⟩
  have hlow : R ≤ PParabolic.spatialLength x := closure_minimal hAlower hlowClosed hxcl
  have hupp : PParabolic.spatialLength x ≤ R1 := closure_minimal hAupper huppClosed hxcl
  have hdist {y : PParabolic.Space n} (hy : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < (R1-R)/2) :
      |PParabolic.spatialLength y-PParabolic.spatialLength x| < (R1-R)/2 := by
    have hnorm := abs_norm_sub_norm_le (PParabolic.HilbertVec.ofVec y) (PParabolic.HilbertVec.ofVec x)
    have hsub : PParabolic.HilbertVec.ofVec y-PParabolic.HilbertVec.ofVec x = PParabolic.HilbertVec.ofVec (y-x) := by
      change PParabolic.HilbertVec.ofVecL n y-PParabolic.HilbertVec.ofVecL n x = PParabolic.HilbertVec.ofVecL n (y-x)
      rw [map_sub]
    rw [← PParabolic.Analysis.spatialLength_eq_norm y,← PParabolic.Analysis.spatialLength_eq_norm x,hsub] at hnorm
    exact lt_of_le_of_lt hnorm hy
  by_cases hinner : PParabolic.spatialLength x = R
  · obtain ⟨ρ₀,hρ₀,e,he,K,g,hg,hg0,hchart⟩ :=
      exists_exterior_sphere_chart_at_for_exterior_comparison R hR x hinner
    let ρ := min ρ₀ ((R1-R)/2)
    have hρ : 0 < ρ := lt_min hρ₀ (by linarith)
    refine ⟨ρ,hρ,e,he,K,g,hg,hg0,?_⟩
    intro y hy
    have hy₀ : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < ρ₀ := hy.trans_le (min_le_left _ _)
    have hygap : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < (R1-R)/2 := hy.trans_le (min_le_right _ _)
    have hclose := hdist hygap
    have houter : PParabolic.spatialLength y < R1 := by
      rw [hinner] at hclose
      have h := (abs_lt.mp hclose).2
      linarith
    change (PParabolic.spatialLength y < R1 ∧ R < PParabolic.spatialLength y) ↔
      g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))
    constructor
    · intro h
      exact (hchart y hy₀).mp h.2
    · intro h
      exact ⟨houter,(hchart y hy₀).mpr h⟩
  · have hRlt : R < PParabolic.spatialLength x := lt_of_le_of_ne hlow (Ne.symm hinner)
    have houterEq : PParabolic.spatialLength x = R1 := by
      by_contra hneq
      have hlt : PParabolic.spatialLength x < R1 := lt_of_le_of_ne hupp hneq
      exact hxnot ⟨hlt,hRlt⟩
    have hR1 : 0 < R1 := lt_trans hR hRR1
    obtain ⟨ρ₀,hρ₀,e,he,K,g,hg,hg0,hchart⟩ :=
      exists_ball_sphere_chart_at_for_exterior_comparison R1 hR1 x houterEq
    let ρ := min ρ₀ ((R1-R)/2)
    have hρ : 0 < ρ := lt_min hρ₀ (by linarith)
    refine ⟨ρ,hρ,e,he,K,g,hg,hg0,?_⟩
    intro y hy
    have hy₀ : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < ρ₀ := hy.trans_le (min_le_left _ _)
    have hygap : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < (R1-R)/2 := hy.trans_le (min_le_right _ _)
    have hclose := hdist hygap
    have hinnerY : R < PParabolic.spatialLength y := by
      rw [houterEq] at hclose
      have h := (abs_lt.mp hclose).1
      linarith
    change (PParabolic.spatialLength y < R1 ∧ R < PParabolic.spatialLength y) ↔
      g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))
    constructor
    · intro h
      exact (hchart y hy₀).mp h.1
    · intro h
      exact ⟨(hchart y hy₀).mpr h,hinnerY⟩

/-- The wave is nonnegative everywhere and reaches its cap on the inner
sphere at every closed time. -/
private theorem exterior_wave_annular_value_boundary_facts_for_exterior_comparison {n : ℕ}
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R a b T : ℝ)
    (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) *
      a ^ (p.val.val - 2) * (t - b)
    let W := fun y : PParabolic.Space n × ℝ =>
      min a (a * (max 0 (d y.2 - PParabolic.spatialLength y.1)) ^ q)
    (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b T, 0 ≤ W (y.1,y.2.val)) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x : PParabolic.Space n,
      PParabolic.spatialLength x = R → W (x,t.val) = a) := by
  intro q d W
  constructor
  · intro y
    dsimp only [W]
    positivity
  · intro t x hx
    have hq : 1 < q := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
    have hqpos : 0 < q := lt_trans zero_lt_one hq
    have hqpow : 0 ≤ q ^ (p.val.val - 1) := Real.rpow_nonneg hqpos.le _
    have hapow : 0 ≤ a ^ (p.val.val - 2) := Real.rpow_nonneg ha.le _
    have htime : 0 ≤ t.val - b := sub_nonneg.mpr t.property.1
    have hbase : 1 ≤ d t.val - R := by
      dsimp only [d]
      have hprod : 0 ≤ q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t.val - b) :=
        mul_nonneg (mul_nonneg hqpow hapow) htime
      linarith
    have hpow := Real.one_le_rpow hbase (by linarith : 0 ≤ q)
    dsimp only [W]
    rw [hx, max_eq_right (by linarith : (0:ℝ) ≤ d t.val - R)]
    apply min_eq_left
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow ha.le


/-- The explicit wave gives a continuous closed H path on the annulus,
using continuity into the actual spatial L2 classes. -/
private noncomputable def annularBoundedToL2 {n : ℕ}
    (μ : Measure (PParabolic.Space n)) (hμ : IsFiniteMeasure μ) :
    (PParabolic.Space n →ᵇ ℝ) →L[ℝ] Lp ℝ 2 μ := by
  letI : IsFiniteMeasure μ := hμ
  exact BoundedContinuousFunction.toLp 2 μ ℝ

private theorem annularBoundedToL2_coe {n : ℕ}
    (μ : Measure (PParabolic.Space n)) (hμ : IsFiniteMeasure μ) (f : PParabolic.Space n →ᵇ ℝ) :
    (annularBoundedToL2 μ hμ f : PParabolic.Space n → ℝ) =ᵐ[μ] f := by
  exact @BoundedContinuousFunction.coeFn_toLp (PParabolic.Space n) ℝ _ 2 μ _ _ _ _ hμ ℝ _ _ _ _ f

private theorem exists_exterior_wave_annular_H_path_for_exterior_comparison {n : ℕ} (_hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (_hbt : b < T) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    ∃ Q : PParabolic.FunctionSpaces.Evolution.HPath A b T,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => W (x,t.val) := by
  intro q d W A
  obtain ⟨hA,hAb,hAcompact,_⟩ := exterior_annulus_geometry_for_exterior_comparison R R1 hR hRR1
  have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure A) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hAcompact.measure_lt_top).ne
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hspacetime : Continuous (fun z : PParabolic.Space n × ℝ => (z.2,PParabolic.spatialLength z.1)) :=
    continuous_snd.prodMk (hlen.comp continuous_fst)
  have hVcont : Continuous (fun z : PParabolic.Space n × ℝ => W (z.1,z.2)) := by
    dsimp only [W,d,q]
    convert (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_profile_continuous p a R b).comp hspacetime using 1
    ext z
    rfl
  let v : ℝ := q^(p.val.val-1)*a^(p.val.val-2)
  let C : ℝ≥0 := ⟨a*q*|v|, mul_nonneg (mul_nonneg ha.le
      (le_of_lt (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1)))
      (abs_nonneg v)⟩
  have hCval : (C:ℝ) = a*q*|v| := rfl
  let F : ℝ → PParabolic.Space n →ᵇ ℝ := fun t => {
    toFun := fun x => W (x,t)
    continuous_toFun := hVcont.comp (continuous_id.prodMk continuous_const)
    map_bounded' := by
      refine ⟨a, ?_⟩
      intro x y
      change |W (x,t)-W (y,t)| ≤ a
      have hx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_bounds p a R b ha (x,t)
      have hy := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_bounds p a R b ha (y,t)
      exact abs_sub_le_iff.mpr ⟨by linarith [hx.2,hy.1], by linarith [hy.2,hx.1]⟩ }
  have hFlips : LipschitzWith C F := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply (BoundedContinuousFunction.dist_le
      (mul_nonneg (NNReal.coe_nonneg C) dist_nonneg)).2
    intro x
    change |W (x,s)-W (x,t)| ≤ (C:ℝ) * |s-t|
    have he (u : ℝ) : R+1-PParabolic.spatialLength x+v*(u-b) = d u-PParabolic.spatialLength x := by
      dsimp [d,v,q]
      ring
    have htime := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_time_difference a q (R+1-PParabolic.spatialLength x) v b
      s t ha (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
    rw [he s,he t] at htime
    simpa only [W,hCval] using htime
  have hFcont : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => F t.val) :=
    hFlips.continuous.comp continuous_subtype_val
  let I : (PParabolic.Space n →ᵇ ℝ) →L[ℝ] PParabolic.FunctionSpaces.ValueLp A := annularBoundedToL2
    (PParabolic.FunctionSpaces.spatialMeasure A) hfinite
  let Q : PParabolic.FunctionSpaces.Evolution.HPath A b T := ⟨fun t => I (F t.val), I.continuous.comp hFcont⟩

  refine ⟨Q, ?_⟩
  intro t
  have hco := annularBoundedToL2_coe (PParabolic.FunctionSpaces.spatialMeasure A) hfinite (F t.val)
  change ((I (F t.val) : PParabolic.FunctionSpaces.ValueLp A) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
    fun x => W (x,t.val)
  exact hco.trans (Eventually.of_forall fun x => rfl)

/-- The annular wave has full-cylinder energy: its value and gradient have finite
product energy, and its spatial weak gradient holds on the whole annulus at
every time. -/
private theorem exterior_wave_annular_has_energy_for_exterior_comparison {n : ℕ}
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    let G := fun y : PParabolic.Space n × ℝ =>
      (deriv (fun r : ℝ => min a (a*(max 0 (d y.2-r))^q))
        (PParabolic.spatialLength y.1) / PParabolic.spatialLength y.1) • PParabolic.HilbertVec.ofVec y.1
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val A b T W G := by
  intro q d W G A
  obtain ⟨hA,hAb,hAcompact,_⟩ := exterior_annulus_geometry_for_exterior_comparison R R1 hR hRR1
  have hvalue := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_value_memLp p a R b ha A hAcompact b T
  have hDR : ∀ x ∈ A, R < PParabolic.spatialLength x := by
    intro x hx
    exact hx.2
  have hgradient := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_gradient_memLp p a R b ha hR A hA hAcompact hDR b T
  refine ⟨hvalue,hgradient,?_⟩
  exact Eventually.of_forall fun t =>
    exterior_wave_annular_weak_gradient_for_exterior_comparison p R R1 a b hR hRR1 ha t

/-- The annular wave's actual full Sobolev profile is supplied by Fubini from
its product energy. Its H path uses the closed-time continuous slices. -/
private theorem exists_exterior_wave_annular_profile_path_for_exterior_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (hbt : b < T) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    let G := fun y : PParabolic.Space n × ℝ =>
      (deriv (fun r : ℝ => min a (a*(max 0 (d y.2-r))^q))
        (PParabolic.spatialLength y.1) / PParabolic.spatialLength y.1) • PParabolic.HilbertVec.ofVec y.1
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (exterior_annulus_geometry_for_exterior_comparison R R1 hR hRR1).1
    ∃ Q : PParabolic.FunctionSpaces.Evolution.HPath A b T, ∃ zB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val hoA,
      MemLp zB p.val.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => W (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (((zB t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => W (x,t.val)) ∧
        (((zB t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
          fun x => G (x,t.val))) := by
  intro q d W G A hoA
  obtain ⟨Q,hQ⟩ := exists_exterior_wave_annular_H_path_for_exterior_comparison hn p R R1 a b T
    hR hRR1 ha hbt
  obtain ⟨hA,hAb,_,_⟩ := exterior_annulus_geometry_for_exterior_comparison R R1 hR hRR1
  have hE := exterior_wave_annular_has_energy_for_exterior_comparison (n := n) p R R1 a b T hR hRR1 ha
  obtain ⟨z,hz,hshare⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hA hAb)
  let zB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val hA := fun t => z t.val
  refine ⟨Q,zB,?_,hQ,?_⟩
  · exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hz
  · simpa only [zB] using PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hshare

private theorem exists_exterior_wave_scalar_fubini_at_index
    {n : ℕ} {A : Set (PParabolic.Space n)} (hA : Bornology.IsBounded A) (b T : ℝ)
    (r : PParabolic.Exponent) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hr : r.q = q) :
    ∃ e : Lp ℝ q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A b T) ≃ₗᵢ[ℝ]
        Lp (Lp ℝ q (PParabolic.FunctionSpaces.spatialMeasure A)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (e f t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => f (x,t) := by
  subst q
  obtain ⟨e, he, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hA b T (E := ℝ) r
  exact ⟨e, he⟩

/-- The explicit scalar time derivative has a Dirichlet-dual Bochner profile on
the annulus. The construction uses spatial L2 sections, the space-time Fubini
isometry, and the canonical H-to-dual map. -/
private theorem exists_exterior_wave_annular_dual_density {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val)
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (_hbt : b < T) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let H := fun z : PParabolic.Space n × ℝ =>
      if 0 < d z.2-PParabolic.spatialLength z.1 ∧ d z.2-PParabolic.spatialLength z.1 < 1 then
        a^(p.val.val-1)*q^p.val.val *
          (d z.2-PParabolic.spatialLength z.1)^(1/(p.val.val-2)) else 0
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (exterior_annulus_geometry_for_exterior_comparison R R1 hR hRR1).1
    let hbA : Bornology.IsBounded A :=
      (PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left
    ∃ H2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ValueLp A,
      ∃ dB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val hoA hbA,
        MemLp H2 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (H2 t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => H (x,t.val)) ∧
        (dB = fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (H2 t)) ∧
        MemLp dB p.val.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro q d H A hoA hbA
  obtain ⟨hA,hAb,_,_⟩ := exterior_annulus_geometry_for_exterior_comparison R R1 hR hRR1
  let C : ℝ := a^(p.val.val-1)*q^p.val.val
  let gamma : ℝ := 1/(p.val.val-2)
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hq.le _)
  have hgamma : 0 < gamma := one_div_pos.mpr (sub_pos.mpr p.property)
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hy : Continuous (fun z : PParabolic.Space n × ℝ => d z.2-PParabolic.spatialLength z.1) := by
    dsimp only [d]
    exact (continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_const))).sub
      (hlen.comp continuous_fst)
  have hHmeas : Measurable H := by
    dsimp only [H]
    exact Measurable.ite (isOpen_Ioo.preimage hy).measurableSet
      (continuous_const.mul (hy.rpow_const (fun _ => Or.inr hgamma.le))).measurable
      measurable_const
  have hHbound : ∀ z, ‖H z‖ ≤ C := by
    intro z
    dsimp only [H,C]
    rw [Real.norm_eq_abs]
    split_ifs with hz
    · rw [abs_of_nonneg (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hq.le _))
        (Real.rpow_nonneg hz.1.le _))]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hz.1.le hz.2.le hgamma.le)
        (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hq.le _))
    · simp only [abs_zero]
      exact mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hq.le _)
  have hfiniteA : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure A) :=
    isFiniteMeasure_restrict.mpr hAb.measure_lt_top.ne
  let Htime : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun z => H (z.1,z.2.val)
  have hHtimeMeas : Measurable Htime :=
    hHmeas.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hHtimebound : ∀ z, ‖Htime z‖ ≤ C := fun z => hHbound (z.1,z.2.val)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure A) := hfiniteA
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure A).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hHmem : MemLp Htime 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A b T) :=
    MemLp.of_bound hHtimeMeas.aestronglyMeasurable C
      (Eventually.of_forall hHtimebound)
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = (2 : ℝ≥0∞) := by norm_num [two, PParabolic.Exponent.q]
  obtain ⟨e,he⟩ := exists_exterior_wave_scalar_fubini_at_index hAb b T
    two 2 (by norm_num [two, PParabolic.Exponent.q])
  let h2 : Lp ℝ 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A b T) := hHmem.toLp Htime
  let S : Lp (PParabolic.FunctionSpaces.ValueLp A) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := e h2
  let H2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ValueLp A := fun t => S t
  have hS : MemLp H2 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change MemLp S 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    exact Lp.memLp S
  have h2eq : (h2 : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A b T] Htime :=
    hHmem.coeFn_toLp
  have h2sec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A,
      h2 (x,t) = Htime (x,t) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h2eq)
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (H2 t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => H (x,t.val) := by
    filter_upwards [he h2,h2sec] with t ht hs
    filter_upwards [ht,hs] with x hx hx'
    calc
      H2 t x = S t x := rfl
      _ = h2 (x,t) := hx
      _ = Htime (x,t) := hx'
      _ = H (x,t.val) := rfl
  let dB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val hoA hbA :=
    fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (H2 t)
  have hdB₂ : MemLp dB 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (H2 t)) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    exact (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp).comp_memLp' hS
  have hdual' : p.val.dual.q ≤ two.q := by
    have hpdual : p.val.conjugate < 2 := by
      rw [PParabolic.Exponent.conjugate]
      apply (div_lt_iff₀ (by linarith [p.property])).2
      nlinarith [p.property]
    change ENNReal.ofReal p.val.conjugate ≤ ENNReal.ofReal (2 : ℝ)
    exact ENNReal.ofReal_le_ofReal hpdual.le
  have hdual : p.val.dual.q ≤ 2 := by
    simpa only [two, PParabolic.Exponent.q, ENNReal.ofReal_ofNat] using hdual'
  have hdB : MemLp dB p.val.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hdB₂.mono_exponent hdual
  exact ⟨H2,dB,hS,hshare,rfl,hdB⟩

/-- The scalar time-test identity passes to the annular H-to-dual derivative
by multiplying each scalar test by the actual spatial L² representative and
then applying product Fubini. -/
private theorem exterior_wave_annular_distributional_derivative {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val)
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (hbt : b < T)
    (Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}) b T)
    (H2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ValueLp
      (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}))
    (hQ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
        (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x})]
        fun x => min a (a * (max 0 ((R + 1 +
          ((p.val.val - 1) / (p.val.val - 2)) ^ (p.val.val - 1) *
          a ^ (p.val.val - 2) * (t.val - b)) - PParabolic.spatialLength x)) ^
          ((p.val.val - 1) / (p.val.val - 2))))
    (hH2 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (H2 t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
        (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x})]
        fun x => if 0 < (R + 1 + ((p.val.val - 1) / (p.val.val - 2)) ^
            (p.val.val - 1) * a ^ (p.val.val - 2) * (t.val - b)) - PParabolic.spatialLength x ∧
            (R + 1 + ((p.val.val - 1) / (p.val.val - 2)) ^ (p.val.val - 1) *
              a ^ (p.val.val - 2) * (t.val - b)) - PParabolic.spatialLength x < 1 then
          a ^ (p.val.val - 1) * ((p.val.val - 1) / (p.val.val - 2)) ^ p.val.val *
            ((R + 1 + ((p.val.val - 1) / (p.val.val - 2)) ^ (p.val.val - 1) *
              a ^ (p.val.val - 2) * (t.val - b)) - PParabolic.spatialLength x) ^
              (1 / (p.val.val - 2)) else 0) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p.val
      (exterior_annulus_geometry_for_exterior_comparison R R1 hR hRR1).1
      ((PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left) hp Q
      (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (H2 t)) := by
  let q : ℝ := (p.val.val - 1) / (p.val.val - 2)
  let d : ℝ → ℝ := fun t => R + 1 + q ^ (p.val.val - 1) *
    a ^ (p.val.val - 2) * (t-b)
  let A : Set (PParabolic.Space n) := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
  let W : PParabolic.Space n × ℝ → ℝ := fun z =>
    min a (a * (max 0 (d z.2 - PParabolic.spatialLength z.1)) ^ q)
  let H : PParabolic.Space n × ℝ → ℝ := fun z =>
    if 0 < d z.2 - PParabolic.spatialLength z.1 ∧ d z.2 - PParabolic.spatialLength z.1 < 1 then
      a ^ (p.val.val - 1) * q ^ p.val.val *
        (d z.2 - PParabolic.spatialLength z.1) ^ (1 / (p.val.val - 2)) else 0
  let μx := PParabolic.FunctionSpaces.spatialMeasure A
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A b T
  intro v φ hφ hc hs
  let V : PParabolic.Space n → ℝ := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v
  let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun z =>
    V z.1 * (W (z.1,z.2.val) * deriv φ z.2.val)
  let J : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun z =>
    V z.1 * (H (z.1,z.2.val) * φ z.2.val)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr
    ((PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left).measure_lt_top.ne
  have hV₂ : MemLp V 2 μx := Lp.memLp (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v)
  have hV₁ : MemLp V 1 μx := hV₂.mono_exponent (by norm_num)
  have hVint : Integrable V μx := hV₁.integrable le_rfl
  have hVprod : Integrable (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => V z.1) μ := by
    have htimeone : Integrable (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => (1 : ℝ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      integrable_const 1
    have h := hVint.mul_prod htimeone
    simpa only [μ, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure, mul_one] using h
  let φC : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) :=
    ⟨fun t => φ t.val, hφ.continuous.comp continuous_subtype_val⟩
  let dφC : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) :=
    ⟨fun t => deriv φ t.val,
      (hφ.continuous_deriv (by norm_num)).comp continuous_subtype_val⟩
  have hφbound (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖φ t.val‖ ≤ ‖φC‖ :=
    ContinuousMap.norm_coe_le_norm φC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hdφbound (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖deriv φ t.val‖ ≤ ‖dφC‖ :=
    ContinuousMap.norm_coe_le_norm dφC (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  let C : ℝ := a ^ (p.val.val - 1) * q ^ p.val.val
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hq.le _)
  have hgamma : 0 < 1 / (p.val.val - 2) := one_div_pos.mpr (sub_pos.mpr p.property)
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hy : Continuous (fun z : PParabolic.Space n × ℝ => d z.2-PParabolic.spatialLength z.1) := by
    dsimp only [d]
    exact (continuous_const.add (continuous_const.mul
      (continuous_snd.sub continuous_const))).sub (hlen.comp continuous_fst)
  have hHmeas : Measurable H := by
    dsimp only [H]
    exact Measurable.ite (isOpen_Ioo.preimage hy).measurableSet
      (continuous_const.mul (hy.rpow_const (fun _ => Or.inr hgamma.le))).measurable
      measurable_const
  have hHbound : ∀ z, ‖H z‖ ≤ C := by
    intro z
    dsimp only [H,C]
    rw [Real.norm_eq_abs]
    split_ifs with hz
    · rw [abs_of_nonneg (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hq.le _))
        (Real.rpow_nonneg hz.1.le _))]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hz.1.le hz.2.le hgamma.le)
        (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hq.le _))
    · simp only [abs_zero]
      exact mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hq.le _)
  have hWcont : Continuous W := by
    dsimp only [W,d]
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_continuous p a R b
  have hFmultMeas : AEStronglyMeasurable
      (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => W (z.1,z.2.val) * deriv φ z.2.val) μ := by
    apply ((hWcont.measurable.comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).mul
      ((hφ.continuous_deriv (by norm_num)).measurable.comp
        (measurable_subtype_coe.comp measurable_snd))).aestronglyMeasurable
  have hFmultBound : ∀ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖W (z.1,z.2.val) * deriv φ z.2.val‖ ≤ a * ‖dφC‖ := by
    intro z
    have hw : 0 ≤ W (z.1,z.2.val) ∧ W (z.1,z.2.val) ≤ a := by
      simpa [W,d,q] using PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_bounds p a R b ha (z.1,z.2.val)
    calc
      _ = ‖W (z.1,z.2.val)‖ * ‖deriv φ z.2.val‖ := norm_mul _ _
      _ ≤ a * ‖deriv φ z.2.val‖ := mul_le_mul_of_nonneg_right (by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨le_trans (neg_nonpos.mpr ha.le) hw.1,hw.2⟩) (norm_nonneg _)
      _ ≤ a * ‖dφC‖ := mul_le_mul_of_nonneg_left (hdφbound z.2) ha.le
  have hF : Integrable F μ := by
    have h := hVprod.mul_bdd hFmultMeas (Eventually.of_forall hFmultBound)
    apply h.congr
    filter_upwards with z
    simp only [F]
  have hJmultMeas : AEStronglyMeasurable
      (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => H (z.1,z.2.val) * φ z.2.val) μ := by
    exact ((hHmeas.comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).mul
      (hφ.continuous.measurable.comp
        (measurable_subtype_coe.comp measurable_snd))).aestronglyMeasurable
  have hJmultBound : ∀ z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      ‖H (z.1,z.2.val) * φ z.2.val‖ ≤ C * ‖φC‖ := by
    intro z
    calc
      _ = ‖H (z.1,z.2.val)‖ * ‖φ z.2.val‖ := norm_mul _ _
      _ ≤ C * ‖φ z.2.val‖ := mul_le_mul_of_nonneg_right
        (hHbound (z.1,z.2.val)) (norm_nonneg _)
      _ ≤ C * ‖φC‖ := mul_le_mul_of_nonneg_left (hφbound z.2) hC
  have hJ : Integrable J μ := by
    have h := hVprod.mul_bdd hJmultMeas (Eventually.of_forall hJmultBound)
    apply h.congr
    filter_upwards with z
    simp only [J]
  have hpoint (x : PParabolic.Space n) :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, F (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, J (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    let ψ : ℝ → ℝ := fun t => V x * φ t
    have hψ : ContDiff ℝ 1 ψ := contDiff_const.mul (hφ.of_le (by norm_num))
    have hsψ : tsupport ψ ⊆ Ioo b T := by
      change tsupport (fun t => V x • φ t) ⊆ Ioo b T
      exact (tsupport_smul_subset_right (fun _ => V x) φ).trans hs
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_source_time_test p a R b T (PParabolic.spatialLength x) ha hbt
      ψ hψ hsψ
    dsimp only at hh
    have hψderiv : deriv ψ = fun t => V x * deriv φ t := by
      funext t
      dsimp only [ψ]
      exact deriv_const_mul_field (V x)
    rw [hψderiv] at hh
    have hhInt :
        (∫ t in Ioo b T, W (x,t) * deriv ψ t) =
          -(∫ t in Ioo b T, H (x,t) * ψ t) := by
      calc
        _ = ∫ t in Ioo b T,
            min a (a * (max 0 (d t-PParabolic.spatialLength x))^q) *
              (V x * deriv φ t) := by
          apply integral_congr_ae
          filter_upwards with t
          simp [W,d,q,hψderiv]
        _ = _ := hh
    have hhTime :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, W (x,t.val) * deriv ψ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, H (x,t.val) * ψ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      calc
        _ = ∫ t in Ioo b T, W (x,t) * deriv ψ t := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp _
        _ = -(∫ t in Ioo b T, H (x,t) * ψ t) := hhInt
        _ = _ := congrArg Neg.neg (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp _).symm
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, W (x,t.val) * deriv ψ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards with t
        simp [F, ψ, hψderiv]
        ring
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, H (x,t.val) * ψ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hhTime
      _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, J (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
        congr 1
        apply integral_congr_ae
        filter_upwards with t
        simp [J, ψ]
        ring
  have houter :
      (∫ x : PParabolic.Space n, ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, F (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∂μx) =
        -(∫ x : PParabolic.Space n, ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, J (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∂μx) := by
    calc
      _ = ∫ x : PParabolic.Space n, -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, J (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∂μx := by
        apply integral_congr_ae
        exact Eventually.of_forall hpoint
      _ = _ := by rw [integral_neg]
  have hprod : (∫ z, F z ∂μ) = -(∫ z, J z ∂μ) := by
    calc
      _ = ∫ x : PParabolic.Space n, ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, F (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∂μx :=
        integral_prod F hF
      _ = -(∫ x : PParabolic.Space n, ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, J (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∂μx) := houter
      _ = _ := by
        rw [← integral_prod J hJ]
        simp only [μ,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]
  have hleft :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior Q t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x : PParabolic.Space n, F (x,t) ∂μx ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards with t
    have hQt : (PParabolic.FunctionSpaces.Evolution.HPath.interior Q t : PParabolic.Space n → ℝ) =ᵐ[μx]
        fun x => W (x,t.val) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior,PParabolic.FunctionSpaces.Evolution.Time.toClosed,μx,A,W,d,q] using hQ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    calc
      inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior Q t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val
          = (∫ x : PParabolic.Space n, (PParabolic.FunctionSpaces.Evolution.HPath.interior Q t) x * V x ∂μx) * deriv φ t.val := by
              rw [L2.inner_def]
              simp only [RCLike.inner_apply, conj_trivial, mul_comm]
              ring
      _ = (∫ x : PParabolic.Space n, W (x,t.val) * V x ∂μx) * deriv φ t.val := by
              congr 1
              apply integral_congr_ae
              filter_upwards [hQt] with x hx
              rw [hx]
      _ = ∫ x : PParabolic.Space n, F (x,t) ∂μx := by
          calc
            _ = ∫ x : PParabolic.Space n, (W (x,t.val) * V x) * deriv φ t.val ∂μx :=
              (integral_mul_const _ _).symm
            _ = ∫ x : PParabolic.Space n, F (x,t) ∂μx := by
              apply integral_congr_ae
              filter_upwards with x
              simp [F]
              ring
  have hright :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (H2 t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x : PParabolic.Space n, J (x,t) ∂μx ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hH2] with t ht
    calc
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (H2 t) v * φ t.val
          = inner ℝ (H2 t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * φ t.val := by
              rw [PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply]
      _ = (∫ x : PParabolic.Space n, (H2 t : PParabolic.Space n → ℝ) x * V x ∂μx) * φ t.val := by
              rw [L2.inner_def]
              simp only [RCLike.inner_apply, conj_trivial, mul_comm]
              ring
      _ = (∫ x : PParabolic.Space n, H (x,t.val) * V x ∂μx) * φ t.val := by
        congr 1
        apply integral_congr_ae
        filter_upwards [ht] with x hx
        rw [hx]
      _ = ∫ x : PParabolic.Space n, J (x,t) ∂μx := by
        calc
          _ = ∫ x : PParabolic.Space n, (H (x,t.val) * V x) * φ t.val ∂μx :=
            (integral_mul_const _ _).symm
          _ = ∫ x : PParabolic.Space n, J (x,t) ∂μx := by
            apply integral_congr_ae
            filter_upwards with x
            simp [J]
            ring
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x : PParabolic.Space n, F (x,t) ∂μx ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hleft
    _ = ∫ z, F z ∂μ := (integral_prod_symm F hF).symm
    _ = -(∫ z, J z ∂μ) := hprod
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x : PParabolic.Space n, J (x,t) ∂μx ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      congrArg Neg.neg (integral_prod_symm J hJ)
    _ = _ := congrArg Neg.neg hright.symm

private theorem isOpen_exterior_region_for_exterior_comparison {n : ℕ} (R : ℝ) :
    IsOpen {x : PParabolic.Space n | R < PParabolic.spatialLength x} := by
  have hr : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  exact isOpen_lt continuous_const hr

private def restrictLpToSet {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (s : Set α) :
    Lp E q μ →L[ℝ] Lp E q (μ.restrict s) :=
  LinearMap.mkContinuous
    { toFun v := ((Lp.memLp v).mono_measure
            Measure.restrict_le_self).toLp v
      map_add' v w := by
        apply Lp.ext
        filter_upwards [
          ((Lp.memLp (v+w)).mono_measure
            Measure.restrict_le_self).coeFn_toLp,
          ((Lp.memLp v).mono_measure
            Measure.restrict_le_self).coeFn_toLp,
          ((Lp.memLp w).mono_measure
            Measure.restrict_le_self).coeFn_toLp,
          Lp.coeFn_add
            (((Lp.memLp v).mono_measure
              Measure.restrict_le_self).toLp v)
            (((Lp.memLp w).mono_measure
              Measure.restrict_le_self).toLp w),
          ae_mono Measure.restrict_le_self (Lp.coeFn_add v w)]
          with x hsum hv hw hadd hvw
        rw [hadd, Pi.add_apply, hsum, hv, hw, hvw, Pi.add_apply]
      map_smul' c v := by
        apply Lp.ext
        filter_upwards [
          ((Lp.memLp (c • v)).mono_measure
            Measure.restrict_le_self).coeFn_toLp,
          ((Lp.memLp v).mono_measure
            Measure.restrict_le_self).coeFn_toLp,
          Lp.coeFn_smul c
            (((Lp.memLp v).mono_measure
              Measure.restrict_le_self).toLp v),
          ae_mono Measure.restrict_le_self (Lp.coeFn_smul c v)]
          with x hscalar hv hsmul hcv
        simp only [RingHom.id_apply]
        rw [hsmul, Pi.smul_apply, hscalar, hv, hcv, Pi.smul_apply] }
    1 (fun v => by
      change ‖((Lp.memLp v).mono_measure
        Measure.restrict_le_self).toLp v‖ ≤ 1 * ‖v‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
        (eLpNorm_mono_measure _ Measure.restrict_le_self))

private theorem restrictLpToSet_ae {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (s : Set α) (v : Lp E q μ) :
    (restrictLpToSet q s v : α → E) =ᵐ[μ.restrict s] (v : α → E) :=
  ((Lp.memLp v).mono_measure
    Measure.restrict_le_self).coeFn_toLp

/-- The literal restriction of an ambient zero-trace class has zero trace on
the outer sphere.  The proof uses the source compactly supported smooth
approximation and continuity of the actual annular trace. -/
private theorem exterior_annulus_outer_trace_zero {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R R1 : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R1)
      (PParabolic.Analysis.isBounded_euclideanBall R1)) :
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_exterior_region_for_exterior_comparison R)
    let hbA : Bornology.IsBounded A :=
      (PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left
    let hlA : PParabolic.Analysis.HasLipschitzBoundary A :=
      hasLipschitzBoundary_exteriorAnnulus_for_exterior_comparison R R1 hR hRR1
    ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
      PParabolic.spatialLength ξ.toVec = R1 →
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hoA hbA hlA
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p (PParabolic.Analysis.isOpen_euclideanBall R1) hoA
            (inter_subset_left : A ⊆ PParabolic.euclideanBall R1)
            (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap z)) ξ = 0 := by
  intro A hoA hbA hlA
  let hBall : IsOpen (PParabolic.euclideanBall R1) := PParabolic.Analysis.isOpen_euclideanBall (n := n) R1
  let hsub : A ⊆ PParabolic.euclideanBall R1 := inter_subset_left
  let Rmap := PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hBall hoA hsub
  let Tr := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hoA hbA hlA
  let C := Tr.comp Rmap
  let u := PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap z
  let E : Set (PParabolic.HilbertVec n) := {ξ | PParabolic.spatialLength ξ.toVec = R1}
  have hlen : Continuous (fun ξ : PParabolic.HilbertVec n => PParabolic.spatialLength ξ.toVec) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec] using continuous_norm
  have hEmeas : MeasurableSet E :=
    (isClosed_eq hlen continuous_const).measurableSet
  let Res : Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A) →L[ℝ]
      Lp ℝ p.q ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A).restrict E) :=
    restrictLpToSet p.q E
  have hu : u ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hBall := by
    change u.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hBall
    exact z.toClass.property
  have hclosure : u ∈ closure
      {v : PParabolic.Sobolev p hBall | v.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p (PParabolic.euclideanBall R1)} := by
    rw [← PParabolic.FunctionSpaces.Internal.zeroTraceSubspace_eq_closure_supportedSmoothClasses p hBall]
    exact hu
  obtain ⟨zs, hzs, hztend⟩ := mem_closure_iff_seq_limit.mp hclosure
  choose φ hφ hc hsupport hrepr using hzs
  have hreprClass (k : ℕ) : zs k =
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hBall (φ k) (hφ k) (hc k) := by
    apply PParabolic.Sobolev.value_injective p hBall
    change (zs k).val.fst = _
    rw [hrepr k]
    rfl
  have hzeroE (k : ℕ) : Res (C (zs k)) = 0 := by
    apply Lp.ext
    have hrestr : Rmap (zs k) =
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hoA (φ k) (hφ k) (hc k) := by
      rw [hreprClass k]
      apply PParabolic.Sobolev.value_injective p hoA
      apply Lp.ext
      filter_upwards [
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hBall hoA hsub
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hBall (φ k) (hφ k) (hc k)),
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hBall (φ k) (hφ k) (hc k)).1.filter_mono
          (ae_mono (Measure.restrict_mono hsub le_rfl)),
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hoA (φ k) (hφ k) (hc k)).1] with x hr ha hb
      rw [hr, ha, hb]
    have htrace := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p hoA hbA hlA
      (φ k) (hφ k) (hc k)
    have htraceE := htrace.filter_mono
      (ae_mono (show (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A).restrict E ≤
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A from Measure.restrict_le_self))
    have hboundaryE := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.ae_mem_boundary A).filter_mono
      (ae_mono (show (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A).restrict E ≤
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A from Measure.restrict_le_self))
    have hResAE := restrictLpToSet_ae p.q E (C (zs k))
    filter_upwards [hResAE, htraceE, hboundaryE, ae_restrict_mem hEmeas,
      Lp.coeFn_zero ℝ p.q ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A).restrict E)]
      with ξ hRes hξ hbd hE hz0
    rcases hbd with ⟨x, hxfront, rfl⟩
    have hxR : PParabolic.spatialLength x = R1 := by
      change PParabolic.spatialLength (PParabolic.HilbertVec.ofVec x).toVec = R1 at hE
      simpa only [PParabolic.HilbertVec.toVec_ofVec] using hE
    have hxnot : x ∉ PParabolic.euclideanBall R1 := by
      change ¬ PParabolic.spatialLength x < R1
      simpa only [hxR] using (not_lt.mpr le_rfl)
    have hφzero : φ k x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hxnot (hsupport k h))
    rw [hRes]
    dsimp only [C]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hrestr, hξ]
    rw [hz0]
    simpa only [PParabolic.HilbertVec.toVec_ofVec, Pi.zero_apply] using hφzero
  have hconv : Tendsto (fun k => Res (C (zs k))) atTop (𝓝 (Res (C u))) :=
    Res.continuous.tendsto (C u) |>.comp
      ((C.continuous.tendsto u).comp hztend)
  have hseqzero : (fun k => Res (C (zs k))) =
      fun _ : ℕ => (0 : Lp ℝ p.q
        ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A).restrict E)) := funext hzeroE
  rw [hseqzero] at hconv
  have hResCu : Res (C u) = 0 := tendsto_nhds_unique hconv tendsto_const_nhds
  have hzeroE' : ∀ᵐ ξ ∂(PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A).restrict E,
      Res (C u) ξ = 0 := by
    rw [hResCu]
    exact Lp.coeFn_zero ℝ p.q ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A).restrict E)
  have hresAE := restrictLpToSet_ae p.q E (C u)
  have houterAE : ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
      ξ ∈ E → C u ξ = 0 := by
    apply (ae_restrict_iff' hEmeas).mp
    filter_upwards [hzeroE', hresAE] with ξ hzero hres
    exact hres.symm.trans hzero
  filter_upwards [houterAE] with ξ hξ houter
  exact hξ houter

/-- A bounded zero-trace ambient profile has trace at most its scalar upper
bound on the inner sphere of the annulus. -/
private theorem exterior_annulus_inner_trace_le {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R R1 a : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (_ha : 0 < a)
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R1)
      (PParabolic.Analysis.isBounded_euclideanBall R1))
    (hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      0 ≤ z.scalarLp x ∧ z.scalarLp x ≤ a) :
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_exterior_region_for_exterior_comparison R)
    let hbA : Bornology.IsBounded A :=
      (PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left
    let hlA : PParabolic.Analysis.HasLipschitzBoundary A :=
      hasLipschitzBoundary_exteriorAnnulus_for_exterior_comparison R R1 hR hRR1
    ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
      PParabolic.spatialLength ξ.toVec = R →
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hoA hbA hlA
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p (PParabolic.Analysis.isOpen_euclideanBall R1) hoA
            (inter_subset_left : A ⊆ PParabolic.euclideanBall R1)
            (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap z)) ξ ≤ a := by
  intro A hoA hbA hlA
  let hBall : IsOpen (PParabolic.euclideanBall R1) := PParabolic.Analysis.isOpen_euclideanBall (n := n) R1
  let hsub : A ⊆ PParabolic.euclideanBall R1 := inter_subset_left
  let Rmap := PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hBall hoA hsub
  let Tr := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hoA hbA hlA
  let u := PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap z
  obtain ⟨χ, hχ, hcχ, _hχs, _hχ01, hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    (exterior_annulus_geometry_for_exterior_comparison R R1 hR hRR1).2.2.1 isOpen_univ (subset_univ _)
  have hχcl : ∀ x ∈ closure A, χ x = 1 := subset_of_mem_nhdsSet hχ1
  let φ : PParabolic.Space n → ℝ := fun x => a * χ x
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.mul hχ
  have hcφ : HasCompactSupport φ := hcχ.mul_left
  let c : PParabolic.Sobolev p hBall := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hBall φ hφ hcφ
  have hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A, 0 ≤ (c-u).val.fst x := by
    filter_upwards [
      hz.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hBall φ hφ hcφ).1.filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl)),
      (Lp.coeFn_sub c.val.fst u.val.fst).filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl)),
      ae_restrict_mem hoA.measurableSet] with x hx hcval hsub hxA
    have hχx : χ x = 1 := hχcl x (subset_closure hxA)
    have huval : u.val.fst x = z.scalarLp x := by
      change (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap z).val.fst x = _
      rw [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
    change (c.val.fst-u.val.fst) x ≥ 0
    rw [hsub]
    have hcval' : c.val.fst x = φ x := by simpa only [c] using hcval
    change c.val.fst x - u.val.fst x ≥ 0
    rw [hcval', huval]
    dsimp only [φ]
    rw [hχx]
    simpa only [mul_one] using (sub_nonneg.mpr hx.2)
  have htracepos := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_restrict_nonneg hn p hBall
    (PParabolic.Analysis.isBounded_euclideanBall R1)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall
      (lt_trans hR hRR1))
    hoA hlA hsub (c-u) hnonneg
  have htrace_sub : Tr (Rmap (c-u)) = Tr (Rmap c) - Tr (Rmap u) := by
    simp only [map_sub]
  rw [htrace_sub] at htracepos
  have hrestrC : Rmap c = PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hoA φ hφ hcφ := by
    apply PParabolic.Sobolev.value_injective p hoA
    apply Lp.ext
    filter_upwards [
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hBall hoA hsub c,
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hBall φ hφ hcφ).1.filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl)),
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hoA φ hφ hcφ).1] with x hr ha hb
    rw [hr, ha, hb]
  have htracec := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p hoA hbA hlA φ hφ hcφ
  have htracecval : ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
      Tr (Rmap c) ξ = a := by
    rw [hrestrC]
    filter_upwards [htracec, PParabolic.FunctionSpaces.Internal.BoundaryTrace.ae_mem_boundary A] with ξ hξ hbd
    rcases hbd with ⟨x, hxfront, rfl⟩
    have hχx : χ x = 1 := hχcl x (frontier_subset_closure hxfront)
    rw [hξ]
    simp only [PParabolic.HilbertVec.toVec_ofVec, φ, hχx, mul_one]
  filter_upwards [htracepos, htracecval,
    Lp.coeFn_sub (Tr (Rmap c)) (Tr (Rmap u))] with ξ hpos hcval hsubtr hinner
  change Tr (Rmap u) ξ ≤ a
  have hpoint : 0 ≤ Tr (Rmap c) ξ - Tr (Rmap u) ξ := by
    exact hpos.trans_eq hsubtr
  rw [hcval] at hpoint
  exact sub_nonneg.mp hpoint

/-- A smooth compactly supported cutoff below the exterior wave proves its
inner trace is at least `a - ε`. The cutoff is supported in the open set where
the explicit wave lies above that level. -/
private theorem exterior_wave_annular_trace_ge_a_sub_eps {n : ℕ}
    (hn : 2 ≤ n) (p : {p : PParabolic.Exponent // 2 < p.val})
    (R R1 a b T ε : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (_hbt : b < T) (hε : 0 < ε) (hεa : ε < a)
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) (z : PParabolic.Sobolev p.val
      ((PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_exterior_region_for_exterior_comparison R)))
    (hz : z.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
      (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x})]
      fun x => min a (a * (max 0 ((R + 1 +
        ((p.val.val - 1) / (p.val.val - 2)) ^ (p.val.val - 1) *
          a ^ (p.val.val - 2) * (t.val - b)) - PParabolic.spatialLength x)) ^
            ((p.val.val - 1) / (p.val.val - 2)))) :
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (PParabolic.Analysis.isOpen_euclideanBall R1).inter
      (isOpen_exterior_region_for_exterior_comparison R)
    let hbA : Bornology.IsBounded A :=
      (PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left
    let hlA : PParabolic.Analysis.HasLipschitzBoundary A :=
      hasLipschitzBoundary_exteriorAnnulus_for_exterior_comparison R R1 hR hRR1
    ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
      PParabolic.spatialLength ξ.toVec = R → a - ε ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA z ξ := by
  intro A hoA hbA hlA
  let q : ℝ := (p.val.val - 1) / (p.val.val - 2)
  let d : ℝ → ℝ := fun s => R + 1 + q ^ (p.val.val - 1) *
    a ^ (p.val.val - 2) * (s - b)
  let W : PParabolic.Space n × ℝ → ℝ := fun y => min a (a *
    (max 0 (d y.2 - PParabolic.spatialLength y.1)) ^ q)
  let K : Set (PParabolic.Space n) := {x | PParabolic.spatialLength x = R}
  let cε : ℝ := a - ε
  have hcε : 0 < cε := sub_pos.mpr hεa
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hKimage : K = PParabolic.HilbertVec.toVec '' Metric.sphere (0 : PParabolic.HilbertVec n) R := by
    ext x
    constructor
    · intro hx
      refine ⟨PParabolic.HilbertVec.ofVec x, ?_, PParabolic.HilbertVec.toVec_ofVec x⟩
      change dist (PParabolic.HilbertVec.ofVec x) 0 = R
      rw [dist_zero_right, ← PParabolic.Analysis.spatialLength_eq_norm]
      exact hx
    · rintro ⟨v, hv, rfl⟩
      change PParabolic.spatialLength v.toVec = R
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec_toVec,
        Metric.mem_sphere, dist_zero_right] using hv
  have hK : IsCompact K := by
    rw [hKimage]
    exact (isCompact_sphere (0 : PParabolic.HilbertVec n) R).image
      (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  have hWcont : Continuous (fun x : PParabolic.Space n => W (x, t.val)) := by
    dsimp only [W, d, q]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_continuous p a R b).comp
      (continuous_id.prodMk continuous_const)
  let U : Set (PParabolic.Space n) := {x | cε < W (x, t.val)}
  have hU : IsOpen U := isOpen_lt continuous_const hWcont
  rcases exterior_wave_annular_value_boundary_facts_for_exterior_comparison p R a b T ha with
    ⟨hWnonneg, hWinner⟩
  have hKU : K ⊆ U := by
    intro x hx
    change cε < W (x, t.val)
    have hval : W (x,t.val) = a := by
      simpa only [W, d, q, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hWinner (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x hx
    rw [hval]
    exact sub_lt_self a hε
  obtain ⟨χ, hχ, hcχ, hχsupport, hχ01, hχnear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hU hKU
  have hχK : ∀ x ∈ K, χ x = 1 := subset_of_mem_nhdsSet hχnear
  let φ : PParabolic.Space n → ℝ := fun x => cε * χ x
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
    dsimp only [φ]
    exact contDiff_const.mul hχ
  have hcφ : HasCompactSupport φ := hcχ.mul_left
  have hWnonneg_t : ∀ x, 0 ≤ W (x,t.val) := fun x => hWnonneg (x,PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hφle (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall R1 ∩
      {x : PParabolic.Space n | R < PParabolic.spatialLength x}) : φ x ≤ W (x,t.val) := by
    by_cases hχx : χ x = 0
    · simp only [φ, hχx, mul_zero]
      exact hWnonneg_t x
    · have hxU : x ∈ U := hχsupport
        (subset_tsupport χ (by change χ x ≠ 0; exact hχx))
      have hφbound : φ x ≤ cε := by
        dsimp only [φ]
        calc
          cε * χ x ≤ cε * 1 := mul_le_mul_of_nonneg_left (hχ01 x).2 hcε.le
          _ = cε := by ring
      exact hφbound.trans (show cε ≤ W (x,t.val) from hxU.le)
  let c : PParabolic.Sobolev p.val hoA := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p.val hoA φ hφ hcφ
  let Tr := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA
  have hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A, 0 ≤ (z-c).val.fst x := by
    filter_upwards [hz, (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p.val hoA φ hφ hcφ).1,
      (Lp.coeFn_sub z.val.fst c.val.fst).filter_mono
        (ae_mono (show PParabolic.FunctionSpaces.spatialMeasure A ≤ volume.restrict A from le_rfl)),
      ae_restrict_mem hoA.measurableSet] with x hxz hxc hsub hxA
    have hzc : (z-c).val.fst x = z.val.fst x - c.val.fst x := hsub
    have hφval : c.val.fst x = φ x := by simpa only [c] using hxc
    rw [hzc, hxz, hφval]
    exact sub_nonneg.mpr (hφle x hxA)
  have htrpos := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_nonneg hn p.val hoA hbA hlA (z-c) hnonneg
  have htrsub : Tr (z-c) = Tr z - Tr c := by simp only [map_sub]
  rw [htrsub] at htrpos
  have htrsmooth := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p.val hoA hbA hlA φ hφ hcφ
  filter_upwards [htrpos, htrsmooth,
    Lp.coeFn_sub (Tr z) (Tr c)] with ξ hpos hsmooth hsub hξ
  have hcv : Tr c ξ = cε := by
    rw [hsmooth]
    dsimp only [φ]
    rw [hχK ξ.toVec hξ]
    simp only [mul_one]
  rw [hsub] at hpos
  simp only [Pi.sub_apply] at hpos
  rw [hcv] at hpos
  exact sub_nonneg.mp hpos

/-- Letting the smooth lower cutoffs approach the inner wave value gives the
actual trace lower bound for the annular wave profile. -/
private theorem exterior_wave_annular_trace_ge_a {n : ℕ}
    (hn : 2 ≤ n) (p : {p : PParabolic.Exponent // 2 < p.val})
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (hbt : b < T) (t : PParabolic.FunctionSpaces.Evolution.Time b T)
    (z : PParabolic.Sobolev p.val
      ((PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_exterior_region_for_exterior_comparison R)))
    (hz : z.val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
      (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x})]
      fun x => min a (a * (max 0 ((R + 1 +
        ((p.val.val - 1) / (p.val.val - 2)) ^ (p.val.val - 1) *
          a ^ (p.val.val - 2) * (t.val - b)) - PParabolic.spatialLength x)) ^
            ((p.val.val - 1) / (p.val.val - 2)))) :
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (PParabolic.Analysis.isOpen_euclideanBall R1).inter
      (isOpen_exterior_region_for_exterior_comparison R)
    let hbA : Bornology.IsBounded A :=
      (PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left
    let hlA : PParabolic.Analysis.HasLipschitzBoundary A :=
      hasLipschitzBoundary_exteriorAnnulus_for_exterior_comparison R R1 hR hRR1
    ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
      PParabolic.spatialLength ξ.toVec = R → a ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA z ξ := by
  intro A hoA hbA hlA
  have hlimInv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hlimEps : Tendsto (fun k : ℕ => a / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    convert
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).mul hlimInv)
      using 1 <;> simp [div_eq_mul_inv]
  have hlim : Tendsto (fun k : ℕ => a - a / ((k : ℝ) + 2)) atTop (𝓝 a) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlimEps
  have hle (k : ℕ) : ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
      PParabolic.spatialLength ξ.toVec = R →
        a - a / ((k : ℝ) + 2) ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA z ξ := by
    have heps : 0 < a / ((k : ℝ) + 2) := by positivity
    have hepsa : a / ((k : ℝ) + 2) < a := by
      have hden : 1 < ((k : ℝ) + 2) := by
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      exact div_lt_self ha hden
    exact exterior_wave_annular_trace_ge_a_sub_eps hn p R R1 a b T
      (a / ((k : ℝ) + 2)) hR hRR1 ha hbt heps hepsa t z hz
  have hall : ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A, ∀ k : ℕ,
      PParabolic.spatialLength ξ.toVec = R →
        a - a / ((k : ℝ) + 2) ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA z ξ := by
    exact ae_all_iff.mpr hle
  filter_upwards [hall] with ξ hξ
  intro hξR
  exact le_of_tendsto' hlim (fun k => hξ k hξR)

/-- The frontier of the annulus is contained in its two spherical faces. -/
private theorem exterior_annulus_frontier_spheres {n : ℕ}
    (R R1 : ℝ) (_hR : 0 < R) (_hRR1 : R < R1) :
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    ∀ x ∈ frontier A,
      PParabolic.spatialLength x = R ∨ PParabolic.spatialLength x = R1 := by
  intro A x hxfront
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hAlo : A ⊆ {x | R ≤ PParabolic.spatialLength x} := by
    rintro x ⟨_,hxR⟩
    change R < PParabolic.spatialLength x at hxR
    exact hxR.le
  have hAhi : A ⊆ {x | PParabolic.spatialLength x ≤ R1} := by
    rintro x ⟨hxR1,_⟩
    change PParabolic.spatialLength x < R1 at hxR1
    exact hxR1.le
  have hclosureLower : closure A ⊆ {x | R ≤ PParabolic.spatialLength x} :=
    closure_minimal hAlo (isClosed_le continuous_const hlen)
  have hclosureUpper : closure A ⊆ {x | PParabolic.spatialLength x ≤ R1} :=
    closure_minimal hAhi (isClosed_le hlen continuous_const)
  have hnot : x ∉ A := by
    intro hxA
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr
      ((PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_exterior_region_for_exterior_comparison R)))) hxfront hxA
  have hlow := hclosureLower (frontier_subset_closure hxfront)
  have hhigh := hclosureUpper (frontier_subset_closure hxfront)
  by_cases hR' : PParabolic.spatialLength x = R
  · exact Or.inl hR'
  · by_cases hR1' : PParabolic.spatialLength x = R1
    · exact Or.inr hR1'
    · have hneq : R ≠ PParabolic.spatialLength x := by
        intro h
        exact hR' h.symm
      have hgt : R < PParabolic.spatialLength x := lt_of_le_of_ne hlow hneq
      have hlt : PParabolic.spatialLength x < R1 := lt_of_le_of_ne hhigh hR1'
      exact False.elim (hnot ⟨hlt, hgt⟩)

/-- The Euclidean p-flux is injective; equality of fluxes fixes the physical
gradient vector. -/
private theorem pFlux_injective {n : ℕ} (p : PParabolic.Exponent) :
    Function.Injective (PParabolic.Equation.pFlux (n := n) p) := by
  intro x y h
  have hpow : ‖x‖ ^ (p.val - 1) = ‖y‖ ^ (p.val - 1) := by
    have hn := congrArg norm h
    simpa only [PParabolic.Equation.Internal.norm_pFlux] using hn
  have hexp : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hnorm : ‖x‖ = ‖y‖ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hltpow := Real.rpow_lt_rpow (norm_nonneg x) hlt hexp
      linarith
    · have hltpow := Real.rpow_lt_rpow (norm_nonneg y) hlt hexp
      linarith
  by_cases hx : x = 0
  · subst x
    have hy : ‖y‖ = 0 := by rw [← hnorm]; simp
    exact (norm_eq_zero.mp hy).symm
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsmul : ‖x‖ ^ (p.val - 2) • x = ‖x‖ ^ (p.val - 2) • y := by
      simpa only [PParabolic.Equation.pFlux, hnorm] using h
    exact smul_right_injective (M := PParabolic.HilbertVec n)
      (Real.rpow_pos_of_pos hxpos _).ne' hsmul

/-- The annular affine front meets each fixed spatial fiber at a single time;
both levels used by the clipped profile are therefore null in the product
cylinder. -/
private theorem exterior_wave_annular_bad_levels {n : ℕ}
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R R1 a b T : ℝ)
    (ha : 0 < a) (_hbt : b < T) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) *
      a ^ (p.val.val - 2) * (t - b)
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T,
      d y.2 - PParabolic.spatialLength y.1 ≠ 0 ∧ d y.2 - PParabolic.spatialLength y.1 ≠ 1 := by
  intro q d A
  let v : ℝ := q ^ (p.val.val - 1) * a ^ (p.val.val - 2)
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hv : 0 < v := mul_pos
    (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos ha _)
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hfront : Continuous (fun y : PParabolic.Space n × ℝ => d y.2 - PParabolic.spatialLength y.1) := by
    dsimp only [d]
    exact (continuous_const.add (continuous_const.mul
      (continuous_snd.sub continuous_const))).sub (hlen.comp continuous_fst)
  have hlevel (c : ℝ) :
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T, d y.2 - PParabolic.spatialLength y.1 ≠ c := by
    change ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure A).prod (volume.restrict (Ioo b T)),
      d y.2 - PParabolic.spatialLength y.1 ≠ c
    have hmeas : MeasurableSet {y : PParabolic.Space n × ℝ | d y.2-PParabolic.spatialLength y.1 ≠ c} :=
      ((isClosed_eq hfront continuous_const).measurableSet).compl
    apply (Measure.ae_prod_iff_ae_ae (μ := PParabolic.FunctionSpaces.spatialMeasure A)
      (ν := volume.restrict (Ioo b T)) hmeas).2
    filter_upwards with x
    let t₀ : ℝ := b + (PParabolic.spatialLength x + c - (R + 1)) / v
    have htime : ∀ᵐ t ∂volume.restrict (Ioo b T), t ≠ t₀ :=
      ae_mono Measure.restrict_le_self (volume.ae_ne t₀)
    filter_upwards [htime] with t ht hEq
    apply ht
    have hlinear : v * (t - b) = PParabolic.spatialLength x + c - (R + 1) := by
      dsimp only [d, v, q] at hEq
      dsimp only [v, q]
      linarith
    have hmul : v * (t - b) = v * ((PParabolic.spatialLength x + c - (R + 1)) / v) := by
      rw [hlinear]
      field_simp [hv.ne']
    have hratio : t - b = (PParabolic.spatialLength x + c - (R + 1)) / v :=
      mul_left_cancel₀ hv.ne' hmul
    dsimp only [t₀]
    linarith
  filter_upwards [hlevel 0,hlevel 1] with y hy0 hy1
  exact ⟨hy0,hy1⟩
open Wiener.Replacement Wiener.BoundaryTrace

/-- A continuous spatial representative retains the closed support bound of its
almost-everywhere vanishing region, after extension by zero. -/
private theorem continuous_support_indicator_of_ae_exterior_zero {n : ℕ}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {u : PParabolic.Space n → ℝ} {c : ℝ}
    (hu : ContinuousOn u D)
    (hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, c < PParabolic.spatialLength x → u x = 0) :
    closure (Function.support (D.indicator u)) ⊆ {x | PParabolic.spatialLength x ≤ c} := by
  have hr : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  let E := D ∩ {x : PParabolic.Space n | c < PParabolic.spatialLength x}
  have hE : IsOpen E := hD.inter (isOpen_lt continuous_const hr)
  have hez : u =ᵐ[volume.restrict E] (fun _ => 0) := by
    have hsmall : volume.restrict E ≤ PParabolic.FunctionSpaces.spatialMeasure D :=
      Measure.restrict_mono (inter_subset_left : E ⊆ D) le_rfl
    filter_upwards [hz.filter_mono (ae_mono hsmall), ae_restrict_mem hE.measurableSet]
      with x hx hxe
    exact hx hxe.2
  have heq : EqOn u (fun _ => 0) E :=
    Measure.eqOn_open_of_ae_eq hez hE (hu.mono inter_subset_left) continuousOn_const
  apply closure_minimal _ (isClosed_le hr continuous_const)
  intro x hx
  by_contra hxc
  have hcx : c < PParabolic.spatialLength x := lt_of_not_ge hxc
  by_cases hxD : x ∈ D
  · have hx0 := heq ⟨hxD, hcx⟩
    exact hx (by rw [indicator_of_mem hxD, hx0])
  · exact hx (indicator_of_notMem hxD u)

/-- The prescribed front starts beyond the source ball and moves outwards. -/
private theorem exterior_wave_radius_lower (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t : ℝ) (ha : 0 < a) (ht : b ≤ t) :
    R + 1 ≤ R + 1 + ((p.val.val-1)/(p.val.val-2))^(p.val.val-1) *
      a^(p.val.val-2)*(t-b) := by
  have hq : 0 < (p.val.val-1)/(p.val.val-2) :=
    lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg ha.le _))
    (sub_nonneg.mpr ht))

/-- Outside the obstacle's spatial support the clipped reaction is exactly
zero for every state, including negative states. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_reaction_zero {n : ℕ} {R b T N : ℝ}
    {ψ : PParabolic.Space n × ℝ → ℝ} (hs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T)
    (x : PParabolic.Space n) (t z : ℝ) (hx : R ≤ PParabolic.spatialLength x) :
    N * max (ψ (x,t)-max z 0) 0 = 0 := by
  have hψ : ψ (x,t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact (not_lt_of_ge hx) (hs hm).1
  rw [hψ, zero_sub, max_eq_right (neg_nonpos.mpr (le_max_right z 0)), mul_zero]

/-- The literal continuous clipped obstacle law is a bounded nonincreasing
reaction, with its source bound stated before the solution. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_reaction_bounded {n : ℕ} (D : Set (PParabolic.Space n))
    (b T N a : ℝ) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hc : Continuous ψ)
    (hψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T (N*a)
      (fun x t z => N * max (ψ (x,t.val)-max z 0) 0) := by
  have hm : Measurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ψ (y.1,y.2.val)) :=
    hc.measurable.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  constructor
  · constructor
    · intro s
      exact (measurable_const.mul ((hm.sub measurable_const).max measurable_const)).nullMeasurable
    · exact Eventually.of_forall (fun _ => continuous_const.mul
        ((continuous_const.sub (continuous_id.max continuous_const)).max continuous_const))
  · filter_upwards [] with y
    constructor
    · intro s
      rw [abs_of_nonneg (mul_nonneg hN (le_max_right _ _))]
      exact mul_le_mul_of_nonneg_left
        (max_le ((sub_le_self _ (le_max_right s 0)).trans (hψ _).2) ha) hN
    · intro s t hst
      exact mul_le_mul_of_nonneg_left
        (max_le_max (sub_le_sub_left (max_le_max hst le_rfl) _) le_rfl) hN

/-- Assuming `hP` is the supplied zero-data clipped evolution and `hψ` bounds
the obstacle, the solution stays between zero and the ceiling at every closed
time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_evolution_interval {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T N a : ℝ}
    (hbt : b < T) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hc : Continuous ψ)
    (hψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
      (fun x t z => N * max (ψ (x,t.val)-max z 0) 0) P) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P t x ∧ P t x ≤ a := by
  apply hP.interval_invariant hp hbt
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_reaction_bounded D b T N a hN ha ψ hc hψ)
  · filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    rw [hx]
    exact ⟨le_rfl, ha⟩
  · exact Eventually.of_forall (fun _ => mul_nonneg hN (le_max_right _ _))
  · filter_upwards [] with y
    rw [max_eq_left ha, max_eq_right (sub_nonpos.mpr (hψ _).2), mul_zero]

/-- Assuming `hP` is the supplied clipped evolution, its reaction has a jointly
measurable bounded forcing representative on real time that preserves the
original equation and all its test identities. -/
private theorem exists_exterior_clipped_forcing {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {R b T N a : ℝ}
    (hbt : b < T) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hc : Continuous ψ)
    (hψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
      (fun x t z => N * max (ψ (x,t.val)-max z 0) 0) P) :
    ∃ f : PParabolic.Space n × ℝ → ℝ,
      AEStronglyMeasurable f (volume.restrict (D ×ˢ Ioo b T)) ∧
      (∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b T), |f y| ≤ N*a) ∧
      (∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b T), R ≤ PParabolic.spatialLength y.1 → f y = 0) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (fun x t _ => f (x,t.val)) P := by
  classical
  obtain ⟨z,d,hw⟩ := hP.2
  obtain ⟨U,G,hrep,_hU,_hG⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives P z hw.1
  let r : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun y => N * max (ψ (y.1,y.2.val)-max (U y) 0) 0
  have hψm : Measurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ψ (y.1,y.2.val)) :=
    hc.measurable.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hrm : AEStronglyMeasurable r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (aemeasurable_const.mul ((hψm.aemeasurable.sub
      (hrep.1.aemeasurable.max aemeasurable_const)).max aemeasurable_const)).aestronglyMeasurable
  have hrb : ∀ y, |r y| ≤ N*a := by
    intro y
    rw [abs_of_nonneg (mul_nonneg hN (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (le_max_right (U y) 0)).trans (hψ _).2) ha) hN
  let f : PParabolic.Space n × ℝ → ℝ := Function.extend PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime r (fun _ => 0)
  have hfr (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : f (y.1,y.2.val) = r y :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b T).injective.extend_apply _ _ y
  have hmraw : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (D ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hfmem : MemLp f ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp
    exact (memLp_top_of_bound hrm (N*a) (Eventually.of_forall hrb)).ae_eq
      (Eventually.of_forall fun y => (hfr y).symm)
  refine ⟨f, hmraw ▸ hfmem.aestronglyMeasurable, ?_, ?_, hP.1, z, d, ?_⟩
  · rw [← hmraw]
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp
    exact Eventually.of_forall fun y => (hfr y) ▸ hrb y
  · rw [← hmraw]
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp
    filter_upwards [] with y
    intro hy
    rw [hfr]
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_reaction_zero hs y.1 y.2.val (U y) hy
  · refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_⟩
    filter_upwards [hw.2.2.2.2, hrep.2.2] with t ht hrept
    intro v
    rw [ht v]
    apply integral_congr_ae
    filter_upwards [hrept.1] with x hx
    rw [hfr (x,t), show r (x,t) = N * max (ψ (x,t.val)-max (U (x,t)) 0) 0 from rfl, hx]


/-- Assuming `hv` and `he` give full energy for both paths, `hvEq` gives the
homogeneous equation for the lower path, and `hE`, `hPr`, `hGr`, `hraw`, and
`htrace` identify the upper path with the raw supersolution and ordered traces,
order follows from the initial inequality (`hi`). -/
private theorem full_energy_le_raw_supersolution_of_ordered_trace
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (v P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zv z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (dv d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (hvEq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv)
    (U : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo b T) U G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G)
    (hPr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val))
    (hGr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => G (x,t.val))
    (htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (zv t) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z t) xi)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v t x ≤ P t x := by
  obtain ⟨w,hw,hchar,_hcap⟩ := PParabolic.Equation.Internal.Replacement.exists_ordered_trace_positivePart_profile hn p D ho hb hl
    b T 0 zv z hv.1 he.1 (by simpa only [add_zero] using htrace)
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((v-P).interior t-0) := by
    filter_upwards [hchar,hv.2.2.1,he.2.2.1] with t ht hvt hPt
    apply Lp.ext
    filter_upwards [ht,hvt,hPt,(w t).toValueLp_ae hp,
      Lp.coeFn_posPart ((v-P).interior t-0),
      Lp.coeFn_sub ((v-P).interior t) (0 : PParabolic.FunctionSpaces.ValueLp D),
      Lp.coeFn_sub (v.interior t) (P.interior t),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hvx hPx hwx hpos hsub hdif hz
    rw [hwx,hx.1,hpos,hsub]
    change max ((zv t).val.fst x-(z t).val.fst x-0) 0 =
      max ((v.interior t-P.interior t) x-(0 : PParabolic.FunctionSpaces.ValueLp D) x) 0
    rw [hdif,hz,hvx,hPx]
    rfl
  have hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w t).scalarLp x := by
    filter_upwards [hchar] with t ht
    filter_upwards [ht] with x hx
    rw [hx.1]
    exact le_max_right _ _
  have hres := PParabolic.Regularity.Internal.LocalEnergy.Singular.raw_full_energy_residual_nonneg hp hbt he hraw hE hPr hGr w hw hpos
  have hpair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (dv t-d t) (w t) ≤ 0 := by
    filter_upwards [hvEq,hchar,hres] with t hvt ht hrt
    have hflux : 0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x))
        ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
          ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zv t).val.snd) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z t).val.snd) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [ht] with x hx
      rw [← inner_sub_left,hx.2]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [inner_zero_right,Pi.zero_apply,le_refl]
    have hveq := hvt (w t)
    simp only [zero_mul,integral_zero] at hveq
    change dv t (w t)-d t (w t) ≤ 0
    linarith only [hveq,hrt,hflux]
  obtain ⟨_hint,henergy⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (v-P) 0
    (hv.2.1.sub he.2.1) hw
    (hv.2.2.2.sub hp he.2.2.2 hv.2.1 he.2.1) hshared
  have hini : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-P) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hi,Lp.coeFn_sub (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hs hz
    change (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hs,hz]
    exact sub_nonpos.mpr hx
  intro t
  have hEt := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hini,sub_zero] at hEt
  have hI : (∫ τ, (dv τ-d τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  have he0 := le_antisymm (hEt.trans_le hI) (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
  have ho := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp he0
  filter_upwards [ho,Lp.coeFn_sub (v t) (P t),Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)]
    with x hx hs hz
  change (v t-P t) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hs,hz] at hx
  exact sub_nonpos.mp hx

/-- Assuming `h` is an evolution witness and `hf` says its source vanishes on
the open subset, restriction gives a homogeneous full-energy path there. Its
derivative acts on zero extensions of the inner Dirichlet tests. -/
private theorem restrict_source_free_evolution_witness
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {U D : Set (PParabolic.Space n)}
    {hoU : IsOpen U} {hbU : Bornology.IsBounded U}
    {hoD : IsOpen D} {hbD : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hUD : U ⊆ D)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {P : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hoD hbD hp (fun x t _ => f (x,t)) P z d)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure U b T, f y = 0) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoU hbU hp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD P)
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) ∧
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoU hbU hp (fun _ => 0)
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) := by
  open Singular.Comparison in
  constructor
  · refine ⟨(PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD).comp_memLp'
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' h.1),
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD).comp_memLp' h.2.1, ?_, ?_⟩
    · filter_upwards [h.2.2.1] with t ht
      have hval := PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hoD hoU hUD
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t))
      apply hval.trans
      apply EventuallyEq.trans _ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (P.interior t)).symm
      apply ae_mono (Measure.restrict_mono hUD le_rfl)
      rw [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
      exact ((z t).toValueLp_ae hp).symm.trans (by rw [ht])
    · intro v φ hφ hc hs
      have he := h.2.2.2.1 (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v) φ hφ hc hs
      calc
        _ = (∫ t, inner ℝ (P.interior t)
            ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v)) hp)) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun t => congrArg (fun x : ℝ => x * deriv φ t.val)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictValue_inner_zeroExtension hp hUD (P.interior t) v)
        _ = _ := he
  · have hft : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, f (x,t) = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hf
    filter_upwards [h.2.2.2.2,hft] with t ht hftt
    intro v
    have he := ht (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v)
    have hflux := PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.flux_pairing_zeroExtension (hbD := hbD) hUD
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) v
    rw [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] at hflux
    rw [hflux] at he
    have hz : (∫ x, f (x,t) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension
          (hoD := hoD) (hbD := hbD) hUD v)) x ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
      have hind : (fun x => f (x,t) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension
            (hoD := hoD) (hbD := hbD) hUD v)) x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          U.indicator (fun x => f (x,t) * ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) x) := by
        filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_toValueLp_ae hUD hp v] with x hx
        rw [hx]
        by_cases hxu : x ∈ U
        · rw [indicator_of_mem hxu,indicator_of_mem hxu]
        · rw [indicator_of_notMem hxu,indicator_of_notMem hxu,mul_zero]
      rw [PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator hoU hUD hind]
      apply integral_eq_zero_of_ae
      filter_upwards [hftt] with x hx
      rw [hx,zero_mul]
      rfl
    rw [hz] at he
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual_apply,zero_mul,integral_zero] using he

/-- Assuming `hu` is a raw supersolution and `huv` identifies the two values on
the open domain, changing the values preserves the supersolution and its
physical gradient. -/
private theorem raw_supersolution_congr_values {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (huv : ∀ y ∈ U, u y = v y) :
    PParabolic.IsWeakSupersolutionWith p U v G := by
  have heq : u =ᵐ[volume.restrict U] v := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact huv y hy
  refine ⟨⟨hu.1.1.congr heq,hu.1.2.1,?_⟩,?_⟩
  · intro D hD hc a c hac hQ
    have heqD : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c] v := by
      have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c = volume.restrict (D ×ˢ Ioo a c) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rw [hm]
      filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with y hy
      exact huv y (hQ ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩)
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hu.1.2.2 D hD hc a c hac hQ)) heqD EventuallyEq.rfl)
  · intro φ hφ
    have hi : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y ∂volume.restrict U) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂volume.restrict U := by
      apply integral_congr_ae
      filter_upwards [heq] with y hy
      rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hy]
    rw [hi]
    exact hu.2 φ hφ

/-- The explicit exterior wave gives the clipped profile as a raw supersolution
on the bounded annulus, including the favorable corner flux. -/
private theorem exists_exterior_wave_annular_raw_supersolution {n : ℕ} (hn : 1 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R R1 a b T : ℝ)
    (hR : 0 < R) (ha : 0 < a) (hbt : b < T) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let G0 := fun y : PParabolic.Space n × ℝ =>
      (deriv (fun r : ℝ => min a (a*(max 0 (d y.2-r))^q))
        (PParabolic.spatialLength y.1) / PParabolic.spatialLength y.1) • PParabolic.HilbertVec.ofVec y.1
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p.val (A ×ˢ Ioo b T) W G ∧
      G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T] G0 := by
  intro q d W A G0
  have hro : IsOpen {x : PParabolic.Space n | R < PParabolic.spatialLength x} := by
    have hr : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact isOpen_lt continuous_const hr
  obtain ⟨B,G,w,J,_L,hB,_hw,_hr,htrans,hzero,_hcorner,_hc,hflux,_ht,hraw⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_is_weak_supersolution hn p ⟨a,ha⟩ ⟨R,hR⟩ b T hbt
  have hvalue : ∀ y ∈ {x : PParabolic.Space n | R < PParabolic.spatialLength x} ×ˢ Ioo b T, B y = W y := by
    intro y hy
    exact hB y hy
  have hWraw := raw_supersolution_congr_values (hro.prod isOpen_Ioo) hraw hvalue
  have hrawA := hWraw.restrict_open
    (Set.prod_mono inter_subset_right Subset.rfl)
    ((PParabolic.Analysis.isOpen_euclideanBall R1).inter hro |>.prod isOpen_Ioo)
  have hbad := exterior_wave_annular_bad_levels (n := n) p R R1 a b T ha hbt
  have hq : 0 < q := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  have hG0flux (x : PParabolic.Space n) (t : ℝ) (hx : 0 < PParabolic.spatialLength x) :
      PParabolic.Equation.pFlux p.val (G0 (x,t)) =
        if d t - 1 < PParabolic.spatialLength x then
          (-(a*q)^(p.val.val-1) * (max 0 (d t-PParabolic.spatialLength x))^q /
            PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x else 0 := by
    simpa only [G0,d,q] using
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_vector_flux_piecewise p a (d t) ha x hx)
  have hdomain : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T, y ∈ A ×ˢ Ioo b T := by
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T = volume.restrict (A ×ˢ Ioo b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rw [hm]
    exact ae_restrict_mem (((PParabolic.Analysis.isOpen_euclideanBall R1).inter hro).prod
      isOpen_Ioo).measurableSet
  have hGae : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T] G0 := by
    filter_upwards [hbad,hdomain] with y hy hyU
    rcases hyU with ⟨hxA,ht⟩
    have hr : R < PParabolic.spatialLength y.1 := hxA.2
    have hfluxRaw := (hflux y.1 y.2 hr ht).1
    have hfluxExplicit := hG0flux y.1 y.2 (lt_trans hR hr)
    have hfluxEqual : PParabolic.Equation.pFlux p.val (G y) = PParabolic.Equation.pFlux p.val (G0 y) := by
      by_cases hneg : d y.2-PParabolic.spatialLength y.1 < 0
      · have hfront : d y.2-1 < PParabolic.spatialLength y.1 := by linarith
        have hJzero : J (PParabolic.spatialLength y.1,y.2) = 0 :=
          (hzero (PParabolic.spatialLength y.1) y.2 hr ht (Or.inl hneg)).2.2
        have hG0zero : PParabolic.Equation.pFlux p.val (G0 y) = 0 := by
          rw [hfluxExplicit, if_pos hfront]
          rw [max_eq_left (le_of_lt hneg)]
          have hp0 : (0 : ℝ)^q = 0 := Real.zero_rpow (ne_of_gt hq)
          rw [hp0]
          simp
        calc
          PParabolic.Equation.pFlux p.val (G y) =
              (J (PParabolic.spatialLength y.1,y.2) / PParabolic.spatialLength y.1) •
                PParabolic.HilbertVec.ofVec y.1 := hfluxRaw
          _ = 0 := by rw [hJzero]; simp
          _ = PParabolic.Equation.pFlux p.val (G0 y) := hG0zero.symm
      · by_cases hlt : d y.2-PParabolic.spatialLength y.1 < 1
        · have hpos : 0 < d y.2-PParabolic.spatialLength y.1 := by
            exact lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hy.1)
          have htr := htrans (PParabolic.spatialLength y.1) y.2 hr ht hpos hlt
          have hJ := htr.2.2.2.1
          have hfront : d y.2-1 < PParabolic.spatialLength y.1 := by linarith
          have hmax : max 0 (d y.2-PParabolic.spatialLength y.1) =
              d y.2-PParabolic.spatialLength y.1 := max_eq_right hpos.le
          calc
            PParabolic.Equation.pFlux p.val (G y) =
                (J (PParabolic.spatialLength y.1,y.2) / PParabolic.spatialLength y.1) •
                  PParabolic.HilbertVec.ofVec y.1 := hfluxRaw
            _ = (-(a*q)^(p.val.val-1) *
                  (d y.2-PParabolic.spatialLength y.1)^q / PParabolic.spatialLength y.1) •
                  PParabolic.HilbertVec.ofVec y.1 := by rw [hJ]
            _ = PParabolic.Equation.pFlux p.val (G0 y) := by
              rw [hfluxExplicit, if_pos hfront, hmax]
        · have hge : 1 ≤ d y.2-PParabolic.spatialLength y.1 := le_of_not_gt hlt
          have hneq : d y.2-PParabolic.spatialLength y.1 ≠ 1 := hy.2
          have hgt : 1 < d y.2-PParabolic.spatialLength y.1 :=
            lt_of_le_of_ne hge (Ne.symm hneq)
          have hfront : ¬ d y.2-1 < PParabolic.spatialLength y.1 := by linarith
          have hJzero : J (PParabolic.spatialLength y.1,y.2) = 0 :=
            (hzero (PParabolic.spatialLength y.1) y.2 hr ht (Or.inr hgt)).2.2
          have hG0zero : PParabolic.Equation.pFlux p.val (G0 y) = 0 := by
            rw [hfluxExplicit, if_neg hfront]
          calc
            PParabolic.Equation.pFlux p.val (G y) =
                (J (PParabolic.spatialLength y.1,y.2) / PParabolic.spatialLength y.1) •
                  PParabolic.HilbertVec.ofVec y.1 := hfluxRaw
            _ = 0 := by rw [hJzero]; simp
            _ = PParabolic.Equation.pFlux p.val (G0 y) := hG0zero.symm
    exact pFlux_injective p.val hfluxEqual
  exact ⟨G,hrawA,hGae⟩

/-- Openness of the exterior portion of an annulus in coordinate space. -/
private theorem isOpen_exterior_region {n : ℕ} (R : ℝ) :
    IsOpen {x : PParabolic.Space n | R < PParabolic.spatialLength x} := by
  have hr : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  exact isOpen_lt continuous_const hr


/-- The annulus used by the exterior comparison has compact closure and stays
uniformly away from the radial singularity at the origin. -/
private theorem exterior_annulus_geometry {n : ℕ} (R R1 : ℝ) (hR : 0 < R)
    (_hRR1 : R < R1) :
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    IsOpen A ∧ Bornology.IsBounded A ∧ IsCompact (closure A) ∧
      ∀ x ∈ closure A, 0 < PParabolic.spatialLength x := by
  dsimp only
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hAopen : IsOpen (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}) :=
    (PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_lt continuous_const hlen)
  have hAbounded : Bornology.IsBounded
      (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}) :=
    (PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left
  have hAlower : PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x} ⊆
      {x : PParabolic.Space n | R ≤ PParabolic.spatialLength x} := by
    intro x hx
    rcases hx with ⟨_,hxR⟩
    change R < PParabolic.spatialLength x at hxR
    exact (le_of_lt hxR)
  have hclosedLower : IsClosed {x : PParabolic.Space n | R ≤ PParabolic.spatialLength x} :=
    isClosed_le continuous_const hlen
  have hclosureLower : closure (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}) ⊆
      {x : PParabolic.Space n | R ≤ PParabolic.spatialLength x} := closure_minimal hAlower hclosedLower
  have hclosureBounded : Bornology.IsBounded
      (closure (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x})) := hAbounded.closure
  have hcompact : IsCompact
      (closure (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x})) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hclosureBounded
  refine ⟨hAopen, hAbounded, hcompact, ?_⟩
  intro x hx
  have hxR := hclosureLower hx
  exact lt_of_lt_of_le hR hxR

/-- The radial weak-gradient construction applies on the full annulus, including
its inner boundary in the compact closure. -/
private theorem exterior_wave_annular_weak_gradient {n : ℕ}
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R R1 a b : ℝ)
    (hR : 0 < R) (hRR1 : R < R1) (ha : 0 < a) (t : ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun u : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (u-b)
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    PParabolic.FunctionSpaces.HasWeakGradientOn A
      (fun x => min a (a * (max 0 (d t - PParabolic.spatialLength x)) ^ q))
      (fun x => (deriv (fun r : ℝ => min a (a * (max 0 (d t-r)) ^ q))
        (PParabolic.spatialLength x) / PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x) := by
  intro q d A
  obtain ⟨hoA, _hbA, hcA, hrA⟩ := exterior_annulus_geometry R R1 hR hRR1
  have hq : 1 < q := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_radial_weak_gradient p.val a q (d t) ha hq A
    hoA hcA hrA

/-- Each time slice of the explicit wave has its Sobolev pair on the annulus,
with the radial gradient given in the statement. -/
private theorem exterior_wave_annular_spatial_profile {n : ℕ}
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R R1 a b : ℝ)
    (hR : 0 < R) (hRR1 : R < R1) (ha : 0 < a) (t : ℝ) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun u : ℝ => R + 1 + q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (u-b)
    let W := fun z : PParabolic.Space n × ℝ => min a (a * (max 0 (d z.2-PParabolic.spatialLength z.1)) ^ q)
    let G := fun z : PParabolic.Space n × ℝ =>
      (deriv (fun r : ℝ => min a (a * (max 0 (d z.2-r)) ^ q))
        (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (exterior_annulus_geometry R R1 hR hRR1).1
    ∃ z : PParabolic.Sobolev p.val hoA,
      z.val.fst =ᵐ[volume.restrict A] (fun x => W (x,t)) ∧
      z.val.snd =ᵐ[volume.restrict A] (fun x => G (x,t)) := by
  intro q d W G A hoA
  obtain ⟨_ho, hbA, hcA, hrA⟩ := exterior_annulus_geometry R R1 hR hRR1
  let Wsp : PParabolic.Space n × ℝ → ℝ := fun z => min a (a * (max 0 (d z.2-PParabolic.spatialLength z.1)) ^ q)
  let Gsp : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (deriv (fun r : ℝ => min a (a * (max 0 (d z.2-r)) ^ q))
      (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) • PParabolic.HilbertVec.ofVec z.1
  have hfinite : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hcA.measure_lt_top).ne
  have hWcont : Continuous Wsp := by
    dsimp [Wsp, d, q]
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_continuous p a R b
  have hW : MemLp (fun x : PParabolic.Space n => Wsp (x,t)) p.val.q (volume.restrict A) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_spatial_memLp_of_continuous A hoA hcA (fun x => Wsp (x,t))
      (hWcont.comp (continuous_id.prodMk continuous_const)).continuousOn p.val.q
  have hGjoint : Measurable Gsp := by
    dsimp [Gsp, d, q]
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_gradient_measurable p a R b
  have hGmeas : Measurable (fun x : PParabolic.Space n => Gsp (x,t)) :=
    hGjoint.comp (measurable_id.prodMk measurable_const)
  have hG : MemLp (fun x : PParabolic.Space n => Gsp (x,t)) p.val.q (volume.restrict A) := by
    apply MemLp.of_bound hGmeas.aestronglyMeasurable (a*q)
    filter_upwards [ae_restrict_mem hoA.measurableSet] with x hx
    rcases hx with ⟨_, hxR⟩
    change R < PParabolic.spatialLength x at hxR
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_gradient_bound p a R b ha (x,t) (lt_trans hR hxR)
  let gradCoord : PParabolic.Space n × ℝ → PParabolic.Space n := fun z =>
    fun i => (deriv (fun r : ℝ => min a (a * (max 0 (d z.2-r)) ^ q))
      (PParabolic.spatialLength z.1) / PParabolic.spatialLength z.1) * z.1 i
  have hweak0 := exterior_wave_annular_weak_gradient (n := n) p R R1 a b hR hRR1 ha t
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn A (fun x => Wsp (x,t)) (fun x => gradCoord (x,t)) := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hweak0))
    · filter_upwards with x
      rfl
    · intro i
      filter_upwards with x
      simp [gradCoord, d, q, smul_eq_mul]
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p.val A :=
    WithLp.toLp p.val.q (hW.toLp (fun x => Wsp (x,t)), hG.toLp (fun x => Gsp (x,t)))
  let wf : PParabolic.FunctionSpaces.W1pFunction A p.val.q := {
    toFun := fun x => Wsp (x,t)
    grad := fun x => gradCoord (x,t)
    memLp := hW
    gradMemLp := fun i => by
      simpa [Gsp, gradCoord, PParabolic.HilbertVec.ofVecL_apply] using (hG.eval_piLp i)
    hasWeakGradient := hweak }
  have hpair : PParabolic.FunctionSpaces.Internal.IsSobolevPair p.val A pair := by
    apply (PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p.val pair).2
    refine ⟨wf, ?_, ?_⟩
    · change (hW.toLp (fun x => Wsp (x,t)) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict A]
        (fun x => Wsp (x,t))
      exact hW.coeFn_toLp
    · filter_upwards [hG.coeFn_toLp] with x hx
      change (hG.toLp (fun x => Gsp (x,t)) : PParabolic.Space n → PParabolic.HilbertVec n) x =
        PParabolic.HilbertVec.ofVec (gradCoord (x,t))
      rw [hx]
      ext i
      simp [Gsp, gradCoord, smul_eq_mul]
  refine ⟨⟨pair,hpair⟩, ?_, ?_⟩
  · change (hW.toLp (fun x => Wsp (x,t)) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict A]
      (fun x => Wsp (x,t))
    exact hW.coeFn_toLp
  · change (hG.toLp (fun x => Gsp (x,t)) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict A]
      (fun x => Gsp (x,t))
    exact hG.coeFn_toLp

/-- The exterior side of a sphere is a strict Lipschitz graph in the outward
normal direction. -/
private theorem exterior_ball_chart_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : E) (he : ‖e‖ = 1) (R : ℝ) (hR : 0 < R)
    (w : E) (hw : ‖w‖ < R) :
    R < ‖R • e + w‖ ↔
      Real.sqrt (R^2 - ‖w - (inner ℝ e w) • e‖^2) - R < inner ℝ e w := by
  let s := inner ℝ e w
  have hsabs : |s| ≤ ‖w‖ := by
    calc
      |inner ℝ e w| ≤ ‖e‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ = ‖w‖ := by rw [he, one_mul]
  have hs : -R < s ∧ s < R := (abs_lt.mp (lt_of_le_of_lt hsabs hw))
  have hv : ‖w-s•e‖^2 = ‖w‖^2-s^2 := by
    rw [norm_sub_sq_real,inner_smul_right,
      show inner ℝ w e = s from real_inner_comm e w,
      norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
    change ‖w‖^2-2*(s*s)+s^2 = _
    ring
  have hnorm : ‖R•e+w‖^2 = R^2+2*R*s+‖w‖^2 := by
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hR,he,mul_one,
      real_inner_smul_left]
    ring
  have hw2 : ‖w‖^2 < R^2 := (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hw
  have hrad : 0 ≤ R^2-‖w-s•e‖^2 := by
    rw [hv]
    nlinarith [sq_nonneg s]
  rw [← sq_lt_sq₀ hR.le (norm_nonneg _), hnorm]
  rw [sub_lt_iff_lt_add, Real.sqrt_lt hrad (by linarith [hs.1])]
  rw [hv]
  constructor <;> intro h <;> nlinarith [sq_nonneg (R+s)]

/-- Every positive-radius exterior of a coordinate Euclidean ball has
locally Lipschitz boundary with its outward radial orientation. -/
private theorem hasLipschitzBoundary_exteriorBall {n : ℕ} {R : ℝ} (hR : 0 < R) :
    PParabolic.Analysis.HasLipschitzBoundary {x : PParabolic.Space n | R < PParabolic.spatialLength x} := by
  intro x hx
  have hlenCont : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength y) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hxR' : R = PParabolic.spatialLength x :=
    frontier_lt_subset_eq continuous_const hlenCont hx
  have hxR : PParabolic.spatialLength x = R := hxR'.symm
  let X := PParabolic.HilbertVec.ofVec x
  have hX : ‖X‖ = R := (PParabolic.Analysis.spatialLength_eq_norm x).symm.trans hxR
  let e : PParabolic.HilbertVec n := R⁻¹ • X
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),hX]
    exact inv_mul_cancel₀ hR.ne'
  have hXe : X = R • e := by
    dsimp only [e]
    rw [smul_smul]
    have heq : R*R⁻¹ = 1 := by field_simp
    rw [heq,one_smul]
  let f : PParabolic.HilbertVec n → ℝ := fun v => Real.sqrt (R^2-‖v‖^2)-R
  have hsqrt : ContDiffAt ℝ 1 (fun v : PParabolic.HilbertVec n => Real.sqrt (R^2-‖v‖^2)) 0 := by
    apply (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
    simpa only [norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero] using
      (sq_pos_of_pos hR).ne'
  have hf : ContDiffAt ℝ 1 f 0 := by
    dsimp only [f]
    exact hsqrt.sub contDiffAt_const
  obtain ⟨K,s,hs,hlip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨g,hg,hfg⟩ := hlip.extend_real
  have hg0 : g 0 = 0 := by
    calc
      g 0 = f 0 := (hfg (mem_of_mem_nhds hs)).symm
      _ = 0 := by simp [f, Real.sqrt_sq hR.le]
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
  let r := min (R/2) (ε/4)
  have hr : 0 < r := lt_min (half_pos hR) (div_pos hε (by norm_num))
  refine ⟨r,hr,e,he,K,g,hg,hg0,?_⟩
  intro y hy
  let w := PParabolic.HilbertVec.ofVec (y-x)
  have hwSmall : ‖w‖ < r := hy
  have hwR : ‖w‖ < R := hwSmall.trans_le ((min_le_left _ _).trans (by linarith only [hR]))
  have hinner : |inner ℝ e w| ≤ ‖w‖ := by
    simpa only [he,one_mul] using abs_real_inner_le_norm e w
  have htan : ‖PParabolic.Analysis.Internal.tangentialPart e w‖ ≤ 2*‖w‖ := by
    dsimp only [PParabolic.Analysis.Internal.tangentialPart]
    calc
      _ ≤ ‖w‖+‖(inner ℝ e w) • e‖ := norm_sub_le _ _
      _ = ‖w‖+|inner ℝ e w| := by rw [norm_smul,Real.norm_eq_abs,he,mul_one]
      _ ≤ ‖w‖+‖w‖ := add_le_add_right hinner _
      _ = _ := by ring
  have htanε : PParabolic.Analysis.Internal.tangentialPart e w ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    exact htan.trans_lt (by
      have hrε : r ≤ ε/4 := min_le_right _ _
      linarith only [hwSmall,hrε,hε])
  have hgraph : g (PParabolic.Analysis.Internal.tangentialPart e w) = f (PParabolic.Analysis.Internal.tangentialPart e w) :=
    (hfg (hεs htanε)).symm
  have hsum : PParabolic.HilbertVec.ofVec y = R • e+w := by
    rw [← hXe]
    change PParabolic.HilbertVec.ofVecL n y = PParabolic.HilbertVec.ofVecL n x + PParabolic.HilbertVec.ofVecL n (y-x)
    rw [map_sub,add_sub_cancel]
  change R < PParabolic.spatialLength y ↔
    g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))
  rw [hgraph,PParabolic.Analysis.spatialLength_eq_norm,hsum]
  exact exterior_ball_chart_iff e he R hR w hwR


/-- An outward graph chart at any point of the radius-R sphere. -/
private theorem exists_exterior_sphere_chart_at {n : ℕ} (R : ℝ) (hR : 0 < R)
    (x : PParabolic.Space n) (hxR : PParabolic.spatialLength x = R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ e : PParabolic.HilbertVec n, ‖e‖ = 1 ∧
      ∃ K : ℝ≥0, ∃ g : PParabolic.HilbertVec n → ℝ, LipschitzWith K g ∧ g 0 = 0 ∧
        ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < ρ →
          (R < PParabolic.spatialLength y ↔
            g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) <
              inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))) := by
  let X := PParabolic.HilbertVec.ofVec x
  have hX : ‖X‖ = R := (PParabolic.Analysis.spatialLength_eq_norm x).symm.trans hxR
  let e : PParabolic.HilbertVec n := R⁻¹ • X
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),hX]
    exact inv_mul_cancel₀ hR.ne'
  have hXe : X = R • e := by
    dsimp only [e]
    rw [smul_smul]
    have heq : R*R⁻¹ = 1 := by field_simp
    rw [heq,one_smul]
  let f : PParabolic.HilbertVec n → ℝ := fun v => Real.sqrt (R^2-‖v‖^2)-R
  have hsqrt : ContDiffAt ℝ 1 (fun v : PParabolic.HilbertVec n => Real.sqrt (R^2-‖v‖^2)) 0 := by
    apply (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
    simpa only [norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero] using
      (sq_pos_of_pos hR).ne'
  have hf : ContDiffAt ℝ 1 f 0 := by
    dsimp only [f]
    exact hsqrt.sub contDiffAt_const
  obtain ⟨K,s,hs,hlip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨g,hg,hfg⟩ := hlip.extend_real
  have hg0 : g 0 = 0 := by
    calc
      g 0 = f 0 := (hfg (mem_of_mem_nhds hs)).symm
      _ = 0 := by simp [f, Real.sqrt_sq hR.le]
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
  let ρ := min (R/2) (ε/4)
  have hρ : 0 < ρ := lt_min (half_pos hR) (div_pos hε (by norm_num))
  refine ⟨ρ,hρ,e,he,K,g,hg,hg0,?_⟩
  intro y hy
  let w := PParabolic.HilbertVec.ofVec (y-x)
  have hwSmall : ‖w‖ < ρ := hy
  have hwR : ‖w‖ < R := hwSmall.trans_le ((min_le_left _ _).trans (by linarith only [hR]))
  have hinner : |inner ℝ e w| ≤ ‖w‖ := by
    simpa only [he,one_mul] using abs_real_inner_le_norm e w
  have htan : ‖PParabolic.Analysis.Internal.tangentialPart e w‖ ≤ 2*‖w‖ := by
    dsimp only [PParabolic.Analysis.Internal.tangentialPart]
    calc
      _ ≤ ‖w‖+‖(inner ℝ e w) • e‖ := norm_sub_le _ _
      _ = ‖w‖+|inner ℝ e w| := by rw [norm_smul,Real.norm_eq_abs,he,mul_one]
      _ ≤ ‖w‖+‖w‖ := add_le_add_right hinner _
      _ = _ := by ring
  have htanε : PParabolic.Analysis.Internal.tangentialPart e w ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    exact htan.trans_lt (by
      have hρε : ρ ≤ ε/4 := min_le_right _ _
      linarith only [hwSmall,hρε,hε])
  have hgraph : g (PParabolic.Analysis.Internal.tangentialPart e w) = f (PParabolic.Analysis.Internal.tangentialPart e w) :=
    (hfg (hεs htanε)).symm
  have hsum : PParabolic.HilbertVec.ofVec y = R • e+w := by
    rw [← hXe]
    change PParabolic.HilbertVec.ofVecL n y = PParabolic.HilbertVec.ofVecL n x + PParabolic.HilbertVec.ofVecL n (y-x)
    rw [map_sub,add_sub_cancel]
  change R < PParabolic.spatialLength y ↔
    g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))
  rw [hgraph,PParabolic.Analysis.spatialLength_eq_norm,hsum]
  exact exterior_ball_chart_iff e he R hR w hwR

/-- An inward ball graph chart at a specified point on its sphere. -/
private theorem exists_ball_sphere_chart_at {n : ℕ} (R : ℝ) (hR : 0 < R)
    (x : PParabolic.Space n) (hxR : PParabolic.spatialLength x = R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ e : PParabolic.HilbertVec n, ‖e‖ = 1 ∧
      ∃ K : ℝ≥0, ∃ g : PParabolic.HilbertVec n → ℝ, LipschitzWith K g ∧ g 0 = 0 ∧
        ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y-x)‖ < ρ →
          (PParabolic.spatialLength y < R ↔
            g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) <
              inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))) := by
  let X := PParabolic.HilbertVec.ofVec x
  have hX : ‖X‖ = R := (PParabolic.Analysis.spatialLength_eq_norm x).symm.trans hxR
  let e : PParabolic.HilbertVec n := (-R⁻¹) • X
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hR),hX]
    exact inv_mul_cancel₀ hR.ne'
  have hXe : X = (-R) • e := by
    dsimp only [e]
    rw [smul_smul]
    have heq : (-R)*(-R⁻¹) = 1 := by field_simp
    rw [heq,one_smul]
  let f : PParabolic.HilbertVec n → ℝ := fun v => R-Real.sqrt (R^2-‖v‖^2)
  have hf : ContDiffAt ℝ 1 f 0 := by
    apply contDiffAt_const.sub
    apply (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
    simpa only [norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero] using
      (sq_pos_of_pos hR).ne'
  obtain ⟨K,s,hs,hlip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨g,hg,hfg⟩ := hlip.extend_real
  have hg0 : g 0 = 0 := by
    rw [← hfg (mem_of_mem_nhds hs)]
    dsimp only [f]
    rw [norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero,Real.sqrt_sq hR.le,sub_self]
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
  let ρ := min (R/2) (ε/4)
  have hρ : 0 < ρ := lt_min (half_pos hR) (div_pos hε (by norm_num))
  refine ⟨ρ,hρ,e,he,K,g,hg,hg0,?_⟩
  intro y hy
  let w := PParabolic.HilbertVec.ofVec (y-x)
  have hwSmall : ‖w‖ < ρ := hy
  have hwR : ‖w‖ < R := hwSmall.trans_le ((min_le_left _ _).trans (by linarith only [hR]))
  have hinner : |inner ℝ e w| ≤ ‖w‖ := by
    simpa only [he,one_mul] using abs_real_inner_le_norm e w
  have htan : ‖PParabolic.Analysis.Internal.tangentialPart e w‖ ≤ 2*‖w‖ := by
    dsimp only [PParabolic.Analysis.Internal.tangentialPart]
    calc
      _ ≤ ‖w‖+‖(inner ℝ e w) • e‖ := norm_sub_le _ _
      _ = ‖w‖+|inner ℝ e w| := by rw [norm_smul,Real.norm_eq_abs,he,mul_one]
      _ ≤ ‖w‖+‖w‖ := add_le_add_right hinner _
      _ = _ := by ring
  have htanε : PParabolic.Analysis.Internal.tangentialPart e w ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    exact htan.trans_lt (by
      have hρε : ρ ≤ ε/4 := min_le_right _ _
      linarith only [hwSmall,hρε,hε])
  have hgraph : g (PParabolic.Analysis.Internal.tangentialPart e w) = f (PParabolic.Analysis.Internal.tangentialPart e w) :=
    (hfg (hεs htanε)).symm
  have hsum : PParabolic.HilbertVec.ofVec y = (-R) • e+w := by
    rw [← hXe]
    change PParabolic.HilbertVec.ofVecL n y = PParabolic.HilbertVec.ofVecL n x + PParabolic.HilbertVec.ofVecL n (y-x)
    rw [map_sub,add_sub_cancel]
  change PParabolic.spatialLength y < R ↔
    g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))
  rw [hgraph,PParabolic.Analysis.spatialLength_eq_norm,hsum]
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.inward_ball_chart_iff e he R hR w hwR

/-- The actual annulus has two separated sphere charts, one inward at the outer
sphere and one outward at the inner sphere. -/
private theorem hasLipschitzBoundary_exteriorAnnulus {n : ℕ} (R R1 : ℝ)
    (hR : 0 < R) (hRR1 : R < R1) :
    PParabolic.Analysis.HasLipschitzBoundary
      (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}) := by
  let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hAopen : IsOpen A := (PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_lt continuous_const hlen)
  have hAlower : A ⊆ {x : PParabolic.Space n | R ≤ PParabolic.spatialLength x} := by
    intro x hx
    rcases hx with ⟨_,hxR⟩
    change R < PParabolic.spatialLength x at hxR
    exact le_of_lt hxR
  have hAupper : A ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R1} := by
    intro x hx
    rcases hx with ⟨hxball,_⟩
    change PParabolic.spatialLength x < R1 at hxball
    exact le_of_lt hxball
  have hlowClosed : IsClosed {x : PParabolic.Space n | R ≤ PParabolic.spatialLength x} :=
    isClosed_le continuous_const hlen
  have huppClosed : IsClosed {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R1} :=
    isClosed_le hlen continuous_const
  intro x hx
  rw [hAopen.frontier_eq] at hx
  rcases hx with ⟨hxcl,hxnot⟩
  have hlow : R ≤ PParabolic.spatialLength x := closure_minimal hAlower hlowClosed hxcl
  have hupp : PParabolic.spatialLength x ≤ R1 := closure_minimal hAupper huppClosed hxcl
  have hdist {y : PParabolic.Space n} (hy : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < (R1-R)/2) :
      |PParabolic.spatialLength y-PParabolic.spatialLength x| < (R1-R)/2 := by
    have hnorm := abs_norm_sub_norm_le (PParabolic.HilbertVec.ofVec y) (PParabolic.HilbertVec.ofVec x)
    have hsub : PParabolic.HilbertVec.ofVec y-PParabolic.HilbertVec.ofVec x = PParabolic.HilbertVec.ofVec (y-x) := by
      change PParabolic.HilbertVec.ofVecL n y-PParabolic.HilbertVec.ofVecL n x = PParabolic.HilbertVec.ofVecL n (y-x)
      rw [map_sub]
    rw [← PParabolic.Analysis.spatialLength_eq_norm y,← PParabolic.Analysis.spatialLength_eq_norm x,hsub] at hnorm
    exact lt_of_le_of_lt hnorm hy
  by_cases hinner : PParabolic.spatialLength x = R
  · obtain ⟨ρ₀,hρ₀,e,he,K,g,hg,hg0,hchart⟩ :=
      exists_exterior_sphere_chart_at R hR x hinner
    let ρ := min ρ₀ ((R1-R)/2)
    have hρ : 0 < ρ := lt_min hρ₀ (by linarith)
    refine ⟨ρ,hρ,e,he,K,g,hg,hg0,?_⟩
    intro y hy
    have hy₀ : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < ρ₀ := hy.trans_le (min_le_left _ _)
    have hygap : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < (R1-R)/2 := hy.trans_le (min_le_right _ _)
    have hclose := hdist hygap
    have houter : PParabolic.spatialLength y < R1 := by
      rw [hinner] at hclose
      have h := (abs_lt.mp hclose).2
      linarith
    change (PParabolic.spatialLength y < R1 ∧ R < PParabolic.spatialLength y) ↔
      g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))
    constructor
    · intro h
      exact (hchart y hy₀).mp h.2
    · intro h
      exact ⟨houter,(hchart y hy₀).mpr h⟩
  · have hRlt : R < PParabolic.spatialLength x := lt_of_le_of_ne hlow (Ne.symm hinner)
    have houterEq : PParabolic.spatialLength x = R1 := by
      by_contra hneq
      have hlt : PParabolic.spatialLength x < R1 := lt_of_le_of_ne hupp hneq
      exact hxnot ⟨hlt,hRlt⟩
    have hR1 : 0 < R1 := lt_trans hR hRR1
    obtain ⟨ρ₀,hρ₀,e,he,K,g,hg,hg0,hchart⟩ :=
      exists_ball_sphere_chart_at R1 hR1 x houterEq
    let ρ := min ρ₀ ((R1-R)/2)
    have hρ : 0 < ρ := lt_min hρ₀ (by linarith)
    refine ⟨ρ,hρ,e,he,K,g,hg,hg0,?_⟩
    intro y hy
    have hy₀ : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < ρ₀ := hy.trans_le (min_le_left _ _)
    have hygap : ‖PParabolic.HilbertVec.ofVec (y-x)‖ < (R1-R)/2 := hy.trans_le (min_le_right _ _)
    have hclose := hdist hygap
    have hinnerY : R < PParabolic.spatialLength y := by
      rw [houterEq] at hclose
      have h := (abs_lt.mp hclose).1
      linarith
    change (PParabolic.spatialLength y < R1 ∧ R < PParabolic.spatialLength y) ↔
      g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y-x))) < inner ℝ e (PParabolic.HilbertVec.ofVec (y-x))
    constructor
    · intro h
      exact (hchart y hy₀).mp h.1
    · intro h
      exact ⟨(hchart y hy₀).mpr h,hinnerY⟩


/-- The wave is nonnegative everywhere and reaches its cap on the inner
sphere at every closed time. -/
private theorem exterior_wave_annular_value_boundary_facts {n : ℕ}
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R a b T : ℝ)
    (ha : 0 < a) :
    let q := (p.val.val - 1) / (p.val.val - 2)
    let d := fun t : ℝ => R + 1 + q ^ (p.val.val - 1) *
      a ^ (p.val.val - 2) * (t - b)
    let W := fun y : PParabolic.Space n × ℝ =>
      min a (a * (max 0 (d y.2 - PParabolic.spatialLength y.1)) ^ q)
    (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b T, 0 ≤ W (y.1,y.2.val)) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x : PParabolic.Space n,
      PParabolic.spatialLength x = R → W (x,t.val) = a) := by
  intro q d W
  constructor
  · intro y
    dsimp only [W]
    positivity
  · intro t x hx
    have hq : 1 < q := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
    have hqpos : 0 < q := lt_trans zero_lt_one hq
    have hqpow : 0 ≤ q ^ (p.val.val - 1) := Real.rpow_nonneg hqpos.le _
    have hapow : 0 ≤ a ^ (p.val.val - 2) := Real.rpow_nonneg ha.le _
    have htime : 0 ≤ t.val - b := sub_nonneg.mpr t.property.1
    have hbase : 1 ≤ d t.val - R := by
      dsimp only [d]
      have hprod : 0 ≤ q ^ (p.val.val - 1) * a ^ (p.val.val - 2) * (t.val - b) :=
        mul_nonneg (mul_nonneg hqpow hapow) htime
      linarith
    have hpow := Real.one_le_rpow hbase (by linarith : 0 ≤ q)
    dsimp only [W]
    rw [hx, max_eq_right (by linarith : (0:ℝ) ≤ d t.val - R)]
    apply min_eq_left
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow ha.le

/-- The explicit wave gives a continuous closed H path on the annulus,
using continuity into the actual spatial L2 classes. -/


private theorem exists_exterior_wave_annular_H_path {n : ℕ} (_hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (_hbt : b < T) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    ∃ Q : PParabolic.FunctionSpaces.Evolution.HPath A b T,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => W (x,t.val) := by
  intro q d W A
  obtain ⟨hA,hAb,hAcompact,_⟩ := exterior_annulus_geometry R R1 hR hRR1
  have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure A) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hAcompact.measure_lt_top).ne
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hspacetime : Continuous (fun z : PParabolic.Space n × ℝ => (z.2,PParabolic.spatialLength z.1)) :=
    continuous_snd.prodMk (hlen.comp continuous_fst)
  have hVcont : Continuous (fun z : PParabolic.Space n × ℝ => W (z.1,z.2)) := by
    dsimp only [W,d,q]
    convert (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_radial_profile_continuous p a R b).comp hspacetime using 1
    ext z
    rfl
  let v : ℝ := q^(p.val.val-1)*a^(p.val.val-2)
  let C : ℝ≥0 := ⟨a*q*|v|, mul_nonneg (mul_nonneg ha.le
      (le_of_lt (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1)))
      (abs_nonneg v)⟩
  have hCval : (C:ℝ) = a*q*|v| := rfl
  let F : ℝ → PParabolic.Space n →ᵇ ℝ := fun t => {
    toFun := fun x => W (x,t)
    continuous_toFun := hVcont.comp (continuous_id.prodMk continuous_const)
    map_bounded' := by
      refine ⟨a, ?_⟩
      intro x y
      change |W (x,t)-W (y,t)| ≤ a
      have hx := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_bounds p a R b ha (x,t)
      have hy := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_bounds p a R b ha (y,t)
      exact abs_sub_le_iff.mpr ⟨by linarith [hx.2,hy.1], by linarith [hy.2,hx.1]⟩ }
  have hFlips : LipschitzWith C F := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply (BoundedContinuousFunction.dist_le
      (mul_nonneg (NNReal.coe_nonneg C) dist_nonneg)).2
    intro x
    change |W (x,s)-W (x,t)| ≤ (C:ℝ) * |s-t|
    have he (u : ℝ) : R+1-PParabolic.spatialLength x+v*(u-b) = d u-PParabolic.spatialLength x := by
      dsimp [d,v,q]
      ring
    have htime := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_time_difference a q (R+1-PParabolic.spatialLength x) v b
      s t ha (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1
    rw [he s,he t] at htime
    simpa only [W,hCval] using htime
  have hFcont : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => F t.val) :=
    hFlips.continuous.comp continuous_subtype_val
  let I : (PParabolic.Space n →ᵇ ℝ) →L[ℝ] PParabolic.FunctionSpaces.ValueLp A := annularBoundedToL2
    (PParabolic.FunctionSpaces.spatialMeasure A) hfinite
  let Q : PParabolic.FunctionSpaces.Evolution.HPath A b T := ⟨fun t => I (F t.val), I.continuous.comp hFcont⟩

  refine ⟨Q, ?_⟩
  intro t
  have hco := annularBoundedToL2_coe (PParabolic.FunctionSpaces.spatialMeasure A) hfinite (F t.val)
  change ((I (F t.val) : PParabolic.FunctionSpaces.ValueLp A) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
    fun x => W (x,t.val)
  exact hco.trans (Eventually.of_forall fun x => rfl)

/-- The annular wave has full-cylinder energy: its value and gradient have finite
product energy, and its spatial weak gradient holds on the whole annulus at
every time. -/
private theorem exterior_wave_annular_has_energy {n : ℕ}
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    let G := fun y : PParabolic.Space n × ℝ =>
      (deriv (fun r : ℝ => min a (a*(max 0 (d y.2-r))^q))
        (PParabolic.spatialLength y.1) / PParabolic.spatialLength y.1) • PParabolic.HilbertVec.ofVec y.1
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val A b T W G := by
  intro q d W G A
  obtain ⟨hA,hAb,hAcompact,_⟩ := exterior_annulus_geometry R R1 hR hRR1
  have hvalue := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_value_memLp p a R b ha A hAcompact b T
  have hDR : ∀ x ∈ A, R < PParabolic.spatialLength x := by
    intro x hx
    exact hx.2
  have hgradient := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_gradient_memLp p a R b ha hR A hA hAcompact hDR b T
  refine ⟨hvalue,hgradient,?_⟩
  exact Eventually.of_forall fun t =>
    exterior_wave_annular_weak_gradient p R R1 a b hR hRR1 ha t

/-- The annular wave's actual full Sobolev profile is supplied by Fubini from
its product energy. Its H path uses the closed-time continuous slices. -/
private theorem exists_exterior_wave_annular_profile_path {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (hbt : b < T) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    let G := fun y : PParabolic.Space n × ℝ =>
      (deriv (fun r : ℝ => min a (a*(max 0 (d y.2-r))^q))
        (PParabolic.spatialLength y.1) / PParabolic.spatialLength y.1) • PParabolic.HilbertVec.ofVec y.1
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (exterior_annulus_geometry R R1 hR hRR1).1
    ∃ Q : PParabolic.FunctionSpaces.Evolution.HPath A b T, ∃ zB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val hoA,
      MemLp zB p.val.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => W (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (((zB t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => W (x,t.val)) ∧
        (((zB t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
          fun x => G (x,t.val))) := by
  intro q d W G A hoA
  obtain ⟨Q,hQ⟩ := exists_exterior_wave_annular_H_path hn p R R1 a b T
    hR hRR1 ha hbt
  obtain ⟨hA,hAb,_,_⟩ := exterior_annulus_geometry R R1 hR hRR1
  have hE := exterior_wave_annular_has_energy (n := n) p R R1 a b T hR hRR1 ha
  obtain ⟨z,hz,hshare⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hA hAb)
  let zB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val hA := fun t => z t.val
  refine ⟨Q,zB,?_,hQ,?_⟩
  · exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hz
  · simpa only [zB] using PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hshare

/-- (b) The explicit wave admits its Bochner Sobolev profile and closed H
path on the annulus, with the closed path equal to the literal wave. -/
private theorem exterior_wave_annular_profile_path {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val)
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (hbt : b < T) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    let G := fun y : PParabolic.Space n × ℝ =>
      (deriv (fun r : ℝ => min a (a*(max 0 (d y.2-r))^q))
        (PParabolic.spatialLength y.1) / PParabolic.spatialLength y.1) • PParabolic.HilbertVec.ofVec y.1
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_exterior_region R)
    ∃ Q : PParabolic.FunctionSpaces.Evolution.HPath A b T, ∃ zB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val hoA,
      MemLp zB p.val.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => W (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((zB t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
          fun x => G (x,t.val)) := by
  intro q d W G A hoA
  have _hp := hp
  obtain ⟨Q,zB,hz,hQ,hshare⟩ := exists_exterior_wave_annular_profile_path
    (n := n) hn p R R1 a b T hR hRR1 ha hbt
  refine ⟨Q,zB,hz,hQ,?_⟩
  filter_upwards [hshare] with t ht
  exact ht.2

/-- (c) The literal wave has its original Dirichlet-dual time derivative,
full energy witness, and full-cylinder energy, from the original parameters. -/
private theorem exterior_wave_annular_original_dual_energy {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val)
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (hbt : b < T) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    let G := fun y : PParabolic.Space n × ℝ =>
      (deriv (fun r : ℝ => min a (a*(max 0 (d y.2-r))^q))
        (PParabolic.spatialLength y.1) / PParabolic.spatialLength y.1) • PParabolic.HilbertVec.ofVec y.1
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_exterior_region R)
    let hbA : Bornology.IsBounded A :=
      (PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left
    ∃ Q : PParabolic.FunctionSpaces.Evolution.HPath A b T, ∃ zB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val hoA,
      ∃ dB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val hoA hbA,
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val hoA hbA hp Q zB dB ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val A b T W G ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
          (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => W (x,t.val)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ((zB t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
            fun x => W (x,t.val)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ((zB t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
            fun x => G (x,t.val)) := by
  intro q d W G A hoA hbA
  obtain ⟨Q,zB,hzB,hQ,hzshare⟩ :=
    exists_exterior_wave_annular_profile_path hn p R R1 a b T hR hRR1 ha hbt
  obtain ⟨H2,dB,hH2,hH2share,hdBdef,hdBmem⟩ :=
    exists_exterior_wave_annular_dual_density hn p hp R R1 a b T hR hRR1 ha hbt
  subst dB
  have hdist := exterior_wave_annular_distributional_derivative
    hn p hp R R1 a b T hR hRR1 ha hbt Q H2 hQ hH2share
  have hzvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (zB t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] (PParabolic.FunctionSpaces.Evolution.HPath.interior Q t : PParabolic.Space n → ℝ) := by
    filter_upwards [hzshare] with t ht
    exact ht.1.trans (hQ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
  let dB' : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val hoA hbA := fun t =>
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p.val) (D := A)
      (ho := hoA) (hb := hbA) hp (H2 t)
  have hdBfull : MemLp dB'
      (ENNReal.ofReal p.val.conjugate) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [dB', PParabolic.Exponent.q, PParabolic.Exponent.dual_val] using hdBmem
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val hoA hbA hp Q zB dB' :=
    ⟨hzB,hdBfull,hzvalue,hdist⟩
  have henergy := exterior_wave_annular_has_energy
    (n := n) p R R1 a b T hR hRR1 ha
  refine ⟨Q,zB,dB',hfull, ?_, ?_, ?_, ?_⟩
  · simpa only [A,W,G,d,q] using henergy
  · simpa only [A,W,d,q] using hQ
  · filter_upwards [hzshare] with t ht
    simpa only [A,W,d,q] using ht.1
  · filter_upwards [hzshare] with t ht
    simpa only [A,W,G,d,q] using ht.2

/-- (d) The literal restriction of the original ambient profile has the upper
inner trace and zero outer trace; the wave is nonnegative and equals a on the
inner sphere. -/
private theorem exterior_wave_annular_ordered_traces {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val)
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (hbt : b < T)
    (zP : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p.val
      (PParabolic.Analysis.isOpen_euclideanBall R1) (PParabolic.Analysis.isBounded_euclideanBall R1))
    (hzP : MemLp zP p.val.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbnd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      0 ≤ (zP t).scalarLp x ∧ (zP t).scalarLp x ≤ a) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_exterior_region R)
    let hbA : Bornology.IsBounded A :=
      (PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left
    let hlA : PParabolic.Analysis.HasLipschitzBoundary A :=
      hasLipschitzBoundary_exteriorAnnulus R R1 hR hRR1
    let zA := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p.val
      (PParabolic.Analysis.isOpen_euclideanBall R1) hoA (inter_subset_left : A ⊆ PParabolic.euclideanBall R1)
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zP t))
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
      (PParabolic.spatialLength ξ.toVec = R →
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA (zA t) ξ ≤ a) ∧
      (PParabolic.spatialLength ξ.toVec = R1 →
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA (zA t) ξ = 0)) ∧
    (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b T, 0 ≤ W (y.1,y.2.val)) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x : PParabolic.Space n, PParabolic.spatialLength x = R →
      W (x,t.val) = a) := by
  intro q d W A hoA hbA hlA zA
  have _hp_used := hp
  have _hbt_used := hbt
  have _hzP_used := hzP
  rcases exterior_wave_annular_value_boundary_facts p R a b T ha with
    ⟨hWnonneg,hWinner⟩
  have htraces :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
        (PParabolic.spatialLength ξ.toVec = R →
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hoA hbA hlA (zA t) ξ ≤ a) ∧
        (PParabolic.spatialLength ξ.toVec = R1 →
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hoA hbA hlA (zA t) ξ = 0) := by
    filter_upwards [hbnd] with t ht
    have hi := exterior_annulus_inner_trace_le hn p R R1 a hR hRR1 ha
      (zP t) ht
    have ho := exterior_annulus_outer_trace_zero hn p R R1 hR hRR1
      (zP t)
    filter_upwards [hi, ho] with ξ hinner houter
    exact ⟨hinner, houter⟩
  exact ⟨htraces, hWnonneg, hWinner⟩

/-- The remaining explicit-wave construction: full energy on the annulus,
the actual raw supersolution, and ordered inner/outer Sobolev traces against
any bounded zero-lateral profile. No propagated order is assumed. -/
private theorem exists_exterior_wave_annular_energy_frame {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val)
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (hbt : b < T)
    (zP : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p.val
      (PParabolic.Analysis.isOpen_euclideanBall R1) (PParabolic.Analysis.isBounded_euclideanBall R1))
    (hzP : MemLp zP p.val.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hbnd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      0 ≤ (zP t).scalarLp x ∧ (zP t).scalarLp x ≤ a) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
    let hoA : IsOpen A := (PParabolic.Analysis.isOpen_euclideanBall R1).inter (isOpen_exterior_region R)
    let hbA : Bornology.IsBounded A := (PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left
    let zA := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p.val
      (PParabolic.Analysis.isOpen_euclideanBall R1) hoA (inter_subset_left : A ⊆ PParabolic.euclideanBall R1)
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zP t))
    ∃ (hlA : PParabolic.Analysis.HasLipschitzBoundary A) (Q : PParabolic.FunctionSpaces.Evolution.HPath A b T)
      (zB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val hoA)
      (dB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val hoA hbA)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val hoA hbA hp Q zB dB ∧
      PParabolic.IsWeakSupersolutionWith p.val (A ×ˢ Ioo b T) W G ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val A b T W G ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => W (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((zB t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => G (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA (zA t) xi ≤
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA (zB t) xi) := by
  intro q d W A hoA hbA zA
  obtain ⟨G,hraw,hGae⟩ := exists_exterior_wave_annular_raw_supersolution
    (by omega : 1 ≤ n) p R R1 a b T hR ha hbt
  suffices hframe : ∃ (hlA : PParabolic.Analysis.HasLipschitzBoundary A) (Q : PParabolic.FunctionSpaces.Evolution.HPath A b T)
      (zB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p.val hoA)
      (dB : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p.val hoA hbA),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p.val hoA hbA hp Q zB dB ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val A b T W G ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => W (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((zB t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => G (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA (zA t) xi ≤
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA (zB t) xi) by
    obtain ⟨hlA,Q,zB,dB,heB,hEB,hQ,hGr,htrace⟩ := hframe
    exact ⟨hlA,Q,zB,dB,G,heB,hraw,hEB,hQ,hGr,htrace⟩
  have _sliceProfile := fun t : ℝ =>
    exterior_wave_annular_spatial_profile (n := n) p R R1 a b hR hRR1 ha t
  let hlA : PParabolic.Analysis.HasLipschitzBoundary A := hasLipschitzBoundary_exteriorAnnulus R R1 hR hRR1
  refine ⟨hlA, ?_⟩
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    (deriv (fun r : ℝ => min a (a*(max 0 (d y.2-r))^q))
      (PParabolic.spatialLength y.1) / PParabolic.spatialLength y.1) • PParabolic.HilbertVec.ofVec y.1
  have hGae0 : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T] G0 := by
    simpa only [A,G0,d,q] using hGae
  obtain ⟨Q,zB,dB,hfull,henergy,hQ,hscalar,hgrad⟩ :=
    exterior_wave_annular_original_dual_energy hn p hp R R1 a b T hR hRR1 ha hbt
  obtain ⟨hordered,hWnonneg,_hWinner⟩ :=
    exterior_wave_annular_ordered_traces hn p hp R R1 a b T hR hRR1 ha hbt
      zP hzP hbnd
  have htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure A,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA (zA t) xi ≤
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p.val hoA hbA hlA (zB t) xi := by
    filter_upwards [hordered,hscalar] with t ht hvalue
    have hinner := exterior_wave_annular_trace_ge_a hn p R R1 a b T
      hR hRR1 ha hbt t (zB t) hvalue
    have hBnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A, 0 ≤ (zB t).val.fst x := by
      filter_upwards [hvalue,ae_restrict_mem hoA.measurableSet] with x hx hxA
      rw [hx]
      exact hWnonneg (x,PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have houter := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_nonneg hn p.val hoA hbA hlA (zB t) hBnonneg
    filter_upwards [ht,hinner,houter,PParabolic.FunctionSpaces.Internal.BoundaryTrace.ae_mem_boundary A] with xi hxi hin hout hbd
    rcases hbd with ⟨x,hxfront,rfl⟩
    rcases exterior_annulus_frontier_spheres R R1 hR hRR1 x hxfront with hRxi | hR1xi
    · exact (hxi.1 (by simpa only [PParabolic.HilbertVec.toVec_ofVec] using hRxi)).trans
        (hin (by simpa only [PParabolic.HilbertVec.toVec_ofVec] using hRxi))
    · rw [hxi.2 (by simpa only [PParabolic.HilbertVec.toVec_ofVec] using hR1xi)]
      exact hout
  have henergy0 : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val A b T W G0 := by
    simpa only [A,W,G0,d,q] using henergy
  have henergy' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.val A b T W G :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := henergy0) EventuallyEq.rfl hGae0.symm)
  have hgrad0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zB t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
        fun x => G0 (x,t.val) := by
    simpa only [A,G0,d,q] using hgrad
  have hGsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A, G0 (x,t.val) = G (x,t.val) := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hGae0.symm)
  have hgrad' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zB t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
        fun x => G (x,t.val) := by
    filter_upwards [hgrad0,hGsections] with t h1 h2
    exact h1.trans h2
  exact ⟨Q,zB,dB,hfull,henergy',hQ,hgrad',htrace⟩


/-- Assuming `hP` is the bounded zero-data energy solution with source bounds
and support (`hf`, `hfb`, `hfs`, `h0`, `hbnd`), the exterior comparison, trace
bounds, and support conclusion hold for every continuous representative with
the stated slice agreement. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_annular_energy_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val)
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (hbt : b < T)
    (f : PParabolic.Space n × ℝ → ℝ) (M : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (PParabolic.euclideanBall R1 ×ˢ Ioo b T)))
    (hfb : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R1 ×ˢ Ioo b T), |f y| ≤ M)
    (hfs : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R1 ×ˢ Ioo b T),
      R ≤ PParabolic.spatialLength y.1 → f y = 0)
    (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R1))
    (h0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1), R ≤ PParabolic.spatialLength x → u0 x = 0)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R1) b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall R1)
      (PParabolic.Analysis.isBounded_euclideanBall R1) hp hbt u0 (fun x t _ => f (x,t.val)) P)
    (hbnd : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1), 0 ≤ P t x ∧ P t x ≤ a) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    let W := fun y : PParabolic.Space n × ℝ => min a (a*(max 0 (d y.2-PParabolic.spatialLength y.1))^q)
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      R < PParabolic.spatialLength x → P t x ≤ W (x,t.val)) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      d t.val < PParabolic.spatialLength x → P t x = 0) ∧
    (∀ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (PParabolic.euclideanBall R1 ×ˢ Icc b T) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1)] (P t : PParabolic.Space n → ℝ)) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        closure (Function.support ((PParabolic.euclideanBall R1).indicator (fun x => u (x,t.val)))) ⊆
          {x | PParabolic.spatialLength x ≤ d t.val}) := by
  intro q d W
  have _source_measurability := hf
  have _source_bound := hfb
  let A := PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}
  have hoA : IsOpen A := (PParabolic.Analysis.isOpen_euclideanBall R1).inter (Wiener.LocalEnergy.Degenerate.isOpen_exterior_region R)
  have hbA : Bornology.IsBounded A := (PParabolic.Analysis.isBounded_euclideanBall R1).subset inter_subset_left
  have hAD : A ⊆ PParabolic.euclideanBall R1 := inter_subset_left
  obtain ⟨zP,dP,hw⟩ := hP.2
  have hbndz : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      0 ≤ (zP t).scalarLp x ∧ (zP t).scalarLp x ≤ a := by
    filter_upwards [hw.2.2.1] with t ht
    filter_upwards [hbnd (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),(zP t).toValueLp_ae hp] with x hx hzx
    rw [← hzx,ht]
    exact hx
  obtain ⟨hlA,Q,zB,dB,G,heB,hraw,hEB,hQ,hGr,htrace⟩ :=
    Wiener.LocalEnergy.Degenerate.exists_exterior_wave_annular_energy_frame hn p hp R R1 a b T hR hRR1 ha hbt zP hw.1 hbndz
  have hfAraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T, f y = 0 := by
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T = volume.restrict (A ×ˢ Ioo b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rw [hm]
    filter_upwards [hfs.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono hAD (Subset.rfl : Ioo b T ⊆ Ioo b T)) le_rfl)),
      ae_restrict_mem (hoA.prod isOpen_Ioo).measurableSet] with y hy hym
    exact hy hym.1.2.le
  have hfA : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A b T, f (y.1,y.2.val) = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hfAraw
  obtain ⟨hev,heveq⟩ := Wiener.LocalEnergy.Degenerate.restrict_source_free_evolution_witness
    (hoU := hoA) (hbU := hbA) hp hAD hw hfA
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A,
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hAD P) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hAD (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      h0.filter_mono (ae_mono (Measure.restrict_mono hAD le_rfl)),
      hQ (PParabolic.FunctionSpaces.Evolution.initialTime hbt),ae_restrict_mem hoA.measurableSet] with x hx hx0 hQx hxA
    change (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hAD (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt))) x ≤ _
    rw [hx,hP.1,hx0 hxA.2.le,hQx]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_profile_bounds p a R b ha (x,b)).1
  have horderA := Wiener.LocalEnergy.Degenerate.full_energy_le_raw_supersolution_of_ordered_trace hn p.val hoA hbA hlA
    hp hbt _ Q _ zB _ dB hev heB heveq W G hraw hEB
    (Eventually.of_forall fun t => hQ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) hGr htrace hi
  have horder : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      R < PParabolic.spatialLength x → P t x ≤ W (x,t.val) := by
    intro t
    have ho : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A, P t x ≤ W (x,t.val) := by
      filter_upwards [horderA t,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hAD (P t),hQ t]
        with x hx hPx hQx
      change (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hAD (P t)) x ≤ Q t x at hx
      rw [hPx,hQx] at hx
      exact hx
    have hm : PParabolic.FunctionSpaces.spatialMeasure A = (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1)).restrict
        {x : PParabolic.Space n | R < PParabolic.spatialLength x} := by
      change volume.restrict (PParabolic.euclideanBall R1 ∩ {x : PParabolic.Space n | R < PParabolic.spatialLength x}) = _
      rw [Measure.restrict_restrict (Wiener.LocalEnergy.Degenerate.isOpen_exterior_region R).measurableSet,inter_comm]
    rw [hm] at ho
    exact (ae_restrict_iff' (Wiener.LocalEnergy.Degenerate.isOpen_exterior_region R).measurableSet).mp ho
  have hzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      d t.val < PParabolic.spatialLength x → P t x = 0 := by
    intro t
    have hRd : R < d t.val := (by linarith : R < R+1).trans_le
      (Wiener.LocalEnergy.Degenerate.exterior_wave_radius_lower p R a b t.val ha t.property.1)
    filter_upwards [horder t,hbnd t] with x hx hbndx
    intro hdx
    have hwz : W (x,t.val) = 0 := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.clipped_power_eq_zero ha
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_exponent_identities p).1) (sub_neg.mpr hdx)
    exact le_antisymm ((hx (hRd.trans hdx)).trans_eq hwz) hbndx.1
  refine ⟨horder,hzero,?_⟩
  intro u hu hrep t
  apply Wiener.LocalEnergy.Degenerate.continuous_support_indicator_of_ae_exterior_zero (PParabolic.Analysis.isOpen_euclideanBall R1)
  · exact hu.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx,t.property⟩)
  · filter_upwards [hzero t,hrep t] with x hx hrx
    intro hdx
    exact hrx.trans (hx hdx)

/-- Assuming `hP` is the supplied zero-data penalty solution and `hψb` bounds
the obstacle, the exterior reaction vanishes and the wave gives the stated
comparison. The constants are independent of `N` and `R1`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.penalty_exterior_wave_support {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val.val)
    (R R1 a b T : ℝ) (hR : 0 < R) (hRR1 : R < R1)
    (ha : 0 < a) (hbt : b < T)
    (N : ℝ) (hN : 0 ≤ N) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψc : Continuous ψ)
    (hψb : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hψs : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R1) b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p.val (PParabolic.Analysis.isOpen_euclideanBall R1)
      (PParabolic.Analysis.isBounded_euclideanBall R1) hp hbt 0
      (fun x t z => N * max (ψ (x,t.val)-max z 0) 0) P) :
    let q := (p.val.val-1)/(p.val.val-2)
    let d := fun t : ℝ => R+1+q^(p.val.val-1)*a^(p.val.val-2)*(t-b)
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      R ≤ PParabolic.spatialLength x → N * max (ψ (x,t.val)-max (P.interior t x) 0) 0 = 0) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      R < PParabolic.spatialLength x → P t x ≤
        min a (a*(max 0 (d t.val-PParabolic.spatialLength x))^q)) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      d t.val < PParabolic.spatialLength x → P t x = 0) ∧
    (∀ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (PParabolic.euclideanBall R1 ×ˢ Icc b T) →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1)] (P t : PParabolic.Space n → ℝ)) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        closure (Function.support ((PParabolic.euclideanBall R1).indicator (fun x => u (x,t.val)))) ⊆
          {x | PParabolic.spatialLength x ≤ d t.val}) := by
  intro q d
  have hbnd := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_evolution_interval hn p.val (PParabolic.Analysis.isOpen_euclideanBall R1)
    (PParabolic.Analysis.isBounded_euclideanBall R1) hp hbt hN ha.le ψ hψc hψb P hP
  obtain ⟨f,hfm,hfb,hfs,hPf⟩ := Wiener.LocalEnergy.Degenerate.exists_exterior_clipped_forcing hn p.val
    (PParabolic.Analysis.isOpen_euclideanBall R1) (PParabolic.Analysis.isBounded_euclideanBall R1) hp hbt hN ha.le ψ hψc hψb hψs P hP
  have h0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1),
      R ≤ PParabolic.spatialLength x → (0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R1)) x = 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R1))] with x hx
    intro _
    exact hx
  have hc := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_wave_annular_energy_comparison hn p hp R R1 a b T hR hRR1 ha hbt
    f (N*a) hfm hfb hfs 0 h0 P hPf hbnd
  refine ⟨?_,hc⟩
  exact Eventually.of_forall fun t => Eventually.of_forall fun x hx =>
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exterior_clipped_reaction_zero hψs x t.val (P.interior t x) hx
end Wiener.LocalEnergy.Degenerate
