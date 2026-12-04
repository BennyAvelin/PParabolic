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
public import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.SourceFamily
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
local notation "C30Delta" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}
private theorem c30_source_measure_finiteOnCompacts {n : ℕ}
    (geom : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) : IsFiniteMeasureOnCompacts (geom.μ) := by
  dsimp [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry.μ]
  have hsp : IsFiniteMeasureOnCompacts (PParabolic.FunctionSpaces.spatialMeasure geom.D) := by
    dsimp [PParabolic.FunctionSpaces.spatialMeasure]
    infer_instance
  have ht : IsFiniteMeasureOnCompacts (PParabolic.FunctionSpaces.timeMeasure geom.T) := by
    dsimp [PParabolic.FunctionSpaces.timeMeasure]
    infer_instance
  infer_instance

/-- Smooth compactly supported fields on space-time are dense among the actual
background coefficients, and each selected representative is a valid Background. -/
private theorem c30_exists_source_approximation {n : ℕ} (p : PParabolic.Exponent) (geom : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n)
    (a : Lp (PParabolic.HilbertVec n) p.q (geom.μ)) : Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p geom a) := by
  classical
  have hμ : IsFiniteMeasureOnCompacts (geom.μ) :=
    c30_source_measure_finiteOnCompacts geom
  let S : Set (Lp (PParabolic.HilbertVec n) p.q (geom.μ)) :=
    {f | ∃ g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      f =ᵐ[geom.μ] g ∧ HasCompactSupport g ∧
        ContDiff ℝ (⊤ : ℕ∞) g}
  have hpFact : Fact (1 ≤ p.q) := inferInstance
  have hDense : Dense S :=
    Lp.dense_hasCompactSupport_contDiff (p := p.q) (μ := geom.μ)
      (by simp [PParabolic.Exponent.q]) (hp₂ := hpFact)
  have happrox (k : ℕ) : ∃ f ∈ S, f ∈ Metric.ball a (1 / ((k : ℝ) + 1)) :=
    hDense.exists_mem_open Metric.isOpen_ball
      ⟨a, Metric.mem_ball_self (by positivity)⟩
  let chosen (k : ℕ) : Lp (PParabolic.HilbertVec n) p.q (geom.μ) :=
    Classical.choose (happrox k)
  have hchosen (k : ℕ) : chosen k ∈ S ∧ chosen k ∈ Metric.ball a (1 / ((k : ℝ) + 1)) :=
    Classical.choose_spec (happrox k)
  let field (k : ℕ) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    Classical.choose (hchosen k).1
  have hfield (k : ℕ) :
      chosen k =ᵐ[geom.μ] field k ∧ HasCompactSupport (field k) ∧
        ContDiff ℝ (⊤ : ℕ∞) (field k) := Classical.choose_spec (hchosen k).1
  let back (k : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p geom :=
    { neighborhood := Set.univ
      isOpen_neighborhood := isOpen_univ
      field := field k
      smooth := by simpa using (hfield k).2.2.contDiffOn
      covers := Set.subset_univ _
      memLp := (hfield k).2.2.continuous.memLp_of_hasCompactSupport (hfield k).2.1 }
  have hback (k : ℕ) : (back k).coefficient = chosen k := by
    apply Lp.ext
    filter_upwards [(back k).memLp.coeFn_toLp, (hfield k).1] with y hbg hchosen
    calc
      (back k).coefficient y = (back k).field y := hbg
      _ = field k y := rfl
      _ = chosen k y := hchosen.symm
  have hdist (k : ℕ) : dist (chosen k) a < 1 / ((k : ℝ) + 1) := by
    simpa only [Metric.mem_ball] using (hchosen k).2
  have hconv : Tendsto (fun k => (back k).coefficient) atTop (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hbig : (1 : ℝ) < ε * ((k : ℝ) + 1) := by
      have hN' : (1 / ε) < (k : ℝ) + 1 := lt_of_lt_of_le hN (by linarith)
      have hN'' : (1 / ε) < (k : ℝ) + 1 := lt_of_lt_of_le hN (by linarith)
      have hprod : (1 : ℝ) < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).1 hN''
      nlinarith [hprod]
    have hsmall : 1 / ((k : ℝ) + 1) < ε := (div_lt_iff₀ (by positivity)).2 hbig
    rw [hback k]
    exact (hdist k).trans hsmall
  exact ⟨{ fields := back, tends := hconv }⟩


private theorem c30_physical_approximation_unique
    (p : PParabolic.Exponent) (n : ℕ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n)
    (hLimits : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Step1PhysicalLimits p n F)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ)
    (out : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T × Lp (PParabolic.HilbertVec n) p.q g.μ)
    (hout : ∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(F.limit g data (seq.fields k).coefficient).U t - out.1 t‖ < ε) ∧
      Tendsto (fun k =>
        (F.limit g data (seq.fields k).coefficient).G
          (F.limit g data (seq.fields k).coefficient).u) atTop (𝓝 out.2)) :
    out = ((F.limit g data a).U, (F.limit g data a).G (F.limit g data a).u) := by
  let seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a := Classical.choice (c30_exists_source_approximation p g a)
  clear_value seq
  have hbase := (hLimits g data a).2.2.2 seq
  have hother := hout seq
  have hU : out.1 = (F.limit g data a).U := by
    apply ContinuousMap.ext
    intro t
    have h₁ : Tendsto
        (fun k => (F.limit g data (seq.fields k).coefficient).U t)
        atTop (𝓝 (out.1 t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hother.1 ε hε] with k hk
      simpa only [dist_eq_norm] using hk t
    have h₂ : Tendsto
        (fun k => (F.limit g data (seq.fields k).coefficient).U t)
        atTop (𝓝 ((F.limit g data a).U t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hbase.1 ε hε] with k hk
      simpa only [dist_eq_norm] using hk t
    exact tendsto_nhds_unique h₁ h₂
  exact Prod.ext hU (tendsto_nhds_unique hother.2 hbase.2)


private def C30BaseFamilySpec (p : PParabolic.Exponent) (n : ℕ)
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) : Prop :=
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Step1PhysicalLimits p n F ∧
      (∀ (hp : p.val ≤ 2) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
        (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
        Tendsto (fun δ : C30Delta =>
          let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ' (R.solution g data b δ'))
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 (F.limit g data b.coefficient).U) ∧
        Tendsto (fun δ : C30Delta =>
          let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
          (R.solution g data b δ').maps.G (R.solution g data b δ').lim.u)
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 ((F.limit g data b.coefficient).G (F.limit g data b.coefficient).u)))

/-- Identify the physical family and prove uniqueness of every competing approximation limit. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_identification_of_regularized_source_data (p : PParabolic.Exponent) (n : ℕ)
    (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n) :
    ∃ F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Step1PhysicalLimits p n F ∧
      (∀ (hp : p.val ≤ 2) (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
        (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
        Tendsto (fun δ : C30Delta =>
          let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ' (R.solution g data b δ'))
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 (F.limit g data b.coefficient).U) ∧
        Tendsto (fun δ : C30Delta =>
          let δ' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨δ.val, by simpa only [if_pos hp] using δ.property⟩
          (R.solution g data b δ').maps.G (R.solution g data b δ').lim.u)
          (comap (Subtype.val : C30Delta → NNReal) (nhdsWithin 0 (Set.Ioi 0)))
          (𝓝 ((F.limit g data b.coefficient).G (F.limit g data b.coefficient).u))) ∧
      (∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
        (a : Lp (PParabolic.HilbertVec n) p.q g.μ)
        (out : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T × Lp (PParabolic.HilbertVec n) p.q g.μ),
        (∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
              ‖(F.limit g data (seq.fields k).coefficient).U t - out.1 t‖ < ε) ∧
          Tendsto (fun k =>
            (F.limit g data (seq.fields k).coefficient).G
              (F.limit g data (seq.fields k).coefficient).u) atTop (𝓝 out.2)) →
        out = ((F.limit g data a).U, (F.limit g data a).G (F.limit g data a).u)) := by
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_family_of_regularized_source_data p n R
  let F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n := Classical.choose h
  have hF : Wiener.Resolutivity.Obstacle.C30BaseFamilySpec p n R F := Classical.choose_spec h
  clear_value F
  clear h
  refine ⟨F, hF.1, hF.2.1, hF.2.2, ?_⟩
  exact Wiener.Resolutivity.Obstacle.c30_physical_approximation_unique p n F hF.2.1

end Wiener.Resolutivity.Obstacle
end
