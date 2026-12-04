/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PhysicalDiagonalLimits
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.RegSolComparison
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
open MeasureTheory Filter Set Wiener Evolution
open scoped ENNReal Topology

private def c29CommonRegularizationsBody {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p) : Prop :=
    let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k) (R.solution g data (aseq.fields k) (δs k))
    let Ub : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δs k) (R.solution g data (bseq.fields k) (δs k))
    let Ga : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (R.solution g data (aseq.fields k) (δs k)).maps.G
        (R.solution g data (aseq.fields k) (δs k)).lim.u
    let Gb : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (R.solution g data (bseq.fields k) (δs k)).maps.G
        (R.solution g data (bseq.fields k) (δs k)).lim.u
    Antitone (fun k => (δs k).val) ∧
    Tendsto (fun k => (δs k).val) atTop (𝓝 0) ∧
    (2 < p.val → ∀ k, (δs k).val = 0) ∧
    (∀ k,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖Ua k t - (F.limit g data (aseq.fields k).coefficient).U t‖ < ((k:ℝ)+1)⁻¹) ∧
      dist (Ga k) ((F.limit g data (aseq.fields k).coefficient).G
        (F.limit g data (aseq.fields k).coefficient).u) < ((k:ℝ)+1)⁻¹ ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖Ub k t - (F.limit g data (bseq.fields k).coefficient).U t‖ < ((k:ℝ)+1)⁻¹) ∧
      dist (Gb k) ((F.limit g data (bseq.fields k).coefficient).G
        (F.limit g data (bseq.fields k).coefficient).u) < ((k:ℝ)+1)⁻¹) ∧
    Tendsto Ua atTop (𝓝 (F.limit g data a).U) ∧
    Tendsto Ub atTop (𝓝 (F.limit g data b).U) ∧
    Tendsto Ga atTop (𝓝 ((F.limit g data a).G (F.limit g data a).u)) ∧
    Tendsto Gb atTop (𝓝 ((F.limit g data b).G (F.limit g data b).u))

private theorem c29_common_singular {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R) (hp : p.val ≤ 2) :
    ∃ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p, c29CommonRegularizationsBody F R g data aseq bseq δs := by
  let δseq (k : ℕ) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p :=
    ⟨(1 : NNReal) / ((k : NNReal)+1), by
      simp only [if_pos hp]
      constructor
      · positivity
      · exact (div_le_one₀ (by positivity)).2 (by
          exact_mod_cast (show 1 ≤ k+1 by omega))⟩
  have hδ : Tendsto (fun k => (δseq k).val) atTop (𝓝 (0 : NNReal)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_physical_diagonal_limits F R hident g data aseq bseq hp δseq hδ
  rcases hd with ⟨idx,hidx,hδi,hlim⟩
  have ha : Antitone (fun k => (δseq k).val) := by
    intro i j hij
    change (1:NNReal)/((j:NNReal)+1) ≤ 1/((i:NNReal)+1)
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show i+1 ≤ j+1 by omega)
  refine ⟨fun k => δseq (idx k),?_,hδi,?_,hlim.1,
    hlim.2.1,hlim.2.2.1,hlim.2.2.2.1,hlim.2.2.2.2.1⟩
  · intro i j hij
    exact ha (hidx.monotone hij)
  · intro hpgt
    exact False.elim ((not_lt_of_ge hp) hpgt)

private theorem c29_equal_path_error {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (U V : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) (h : U = V) (k : ℕ) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ‖U t-V t‖ < ((k:ℝ)+1)⁻¹ := by
  intro t
  rw [h,sub_self,norm_zero]
  positivity

private theorem c29_equal_dist_error {E : Type*} [PseudoMetricSpace E]
    (u v : E) (h : u = v) (k : ℕ) : dist u v < ((k:ℝ)+1)⁻¹ := by
  rw [h,dist_self]
  positivity

private theorem c29_common_degenerate {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R) (hp : 2 < p.val) :
    ∃ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p, c29CommonRegularizationsBody F R g data aseq bseq δs := by
  let δ0 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p := ⟨0,PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_zero_admissible hp⟩
  have hs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_pair_approximation_limits p F R hident g data a b aseq bseq
  have hUa : (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) δ0
      (R.solution g data (aseq.fields k) δ0)) =
      (fun k => (F.limit g data (aseq.fields k).coefficient).U) :=
    funext (fun k => ((hident.1 g data (aseq.fields k)).2 hp δ0).1)
  have hUb : (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) δ0
      (R.solution g data (bseq.fields k) δ0)) =
      (fun k => (F.limit g data (bseq.fields k).coefficient).U) :=
    funext (fun k => ((hident.1 g data (bseq.fields k)).2 hp δ0).1)
  have hGa : (fun k => (R.solution g data (aseq.fields k) δ0).maps.G
      (R.solution g data (aseq.fields k) δ0).lim.u) =
      (fun k => (F.limit g data (aseq.fields k).coefficient).G
        (F.limit g data (aseq.fields k).coefficient).u) :=
    funext (fun k => ((hident.1 g data (aseq.fields k)).2 hp δ0).2)
  have hGb : (fun k => (R.solution g data (bseq.fields k) δ0).maps.G
      (R.solution g data (bseq.fields k) δ0).lim.u) =
      (fun k => (F.limit g data (bseq.fields k).coefficient).G
        (F.limit g data (bseq.fields k).coefficient).u) :=
    funext (fun k => ((hident.1 g data (bseq.fields k)).2 hp δ0).2)
  have htUa : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) δ0
      (R.solution g data (aseq.fields k) δ0)) atTop (𝓝 (F.limit g data a).U) := by
    exact Eq.mpr (congrArg (fun f : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T =>
      Tendsto f atTop (𝓝 (F.limit g data a).U)) hUa) hs.1
  have htUb : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) δ0
      (R.solution g data (bseq.fields k) δ0)) atTop (𝓝 (F.limit g data b).U) := by
    exact Eq.mpr (congrArg (fun f : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T =>
      Tendsto f atTop (𝓝 (F.limit g data b).U)) hUb) hs.2.1
  have htGa : Tendsto (fun k => (R.solution g data (aseq.fields k) δ0).maps.G
      (R.solution g data (aseq.fields k) δ0).lim.u) atTop
      (𝓝 ((F.limit g data a).G (F.limit g data a).u)) := by
    exact Eq.mpr (congrArg (fun f : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ =>
      Tendsto f atTop (𝓝 ((F.limit g data a).G (F.limit g data a).u))) hGa) hs.2.2.1
  have htGb : Tendsto (fun k => (R.solution g data (bseq.fields k) δ0).maps.G
      (R.solution g data (bseq.fields k) δ0).lim.u) atTop
      (𝓝 ((F.limit g data b).G (F.limit g data b).u)) := by
    exact Eq.mpr (congrArg (fun f : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ =>
      Tendsto f atTop (𝓝 ((F.limit g data b).G (F.limit g data b).u))) hGb) hs.2.2.2.1
  refine ⟨fun _ => δ0,(fun _ _ _ => le_rfl),tendsto_const_nhds,
    (fun _ _ => rfl),?_,htUa,htUb,htGa,htGb⟩
  intro k
  have hPa := congrFun hUa k
  have hPb := congrFun hUb k
  have hga := congrFun hGa k
  have hgb := congrFun hGb k
  exact ⟨c29_equal_path_error _ _ hPa k,
    c29_equal_dist_error (E := Lp (PParabolic.HilbertVec n) p.q g.μ) _ _ hga k,
    c29_equal_path_error _ _ hPb k,
    c29_equal_dist_error (E := Lp (PParabolic.HilbertVec n) p.q g.μ) _ _ hgb k⟩

/-- Given two source approximation sequences and a limit identification `hident`, there
is a common nonincreasing regularization sequence tending to zero, along which
both solution paths and gradients approximate their prescribed limits. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_common_regularizations {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    {a b : Lp (PParabolic.HilbertVec n) p.q g.μ}
    (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) (bseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g b)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R) :
    ∃ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
    let Ua : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k) (R.solution g data (aseq.fields k) (δs k))
    let Ub : ℕ → PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T := fun k =>
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (bseq.fields k) (δs k) (R.solution g data (bseq.fields k) (δs k))
    let Ga : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (R.solution g data (aseq.fields k) (δs k)).maps.G
        (R.solution g data (aseq.fields k) (δs k)).lim.u
    let Gb : ℕ → Lp (PParabolic.HilbertVec n) p.q g.μ := fun k =>
      (R.solution g data (bseq.fields k) (δs k)).maps.G
        (R.solution g data (bseq.fields k) (δs k)).lim.u
    Antitone (fun k => (δs k).val) ∧
    Tendsto (fun k => (δs k).val) atTop (𝓝 0) ∧
    (2 < p.val → ∀ k, (δs k).val = 0) ∧
    (∀ k,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖Ua k t - (F.limit g data (aseq.fields k).coefficient).U t‖ < ((k:ℝ)+1)⁻¹) ∧
      dist (Ga k) ((F.limit g data (aseq.fields k).coefficient).G
        (F.limit g data (aseq.fields k).coefficient).u) < ((k:ℝ)+1)⁻¹ ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
        ‖Ub k t - (F.limit g data (bseq.fields k).coefficient).U t‖ < ((k:ℝ)+1)⁻¹) ∧
      dist (Gb k) ((F.limit g data (bseq.fields k).coefficient).G
        (F.limit g data (bseq.fields k).coefficient).u) < ((k:ℝ)+1)⁻¹) ∧
    Tendsto Ua atTop (𝓝 (F.limit g data a).U) ∧
    Tendsto Ub atTop (𝓝 (F.limit g data b).U) ∧
    Tendsto Ga atTop (𝓝 ((F.limit g data a).G (F.limit g data a).u)) ∧
    Tendsto Gb atTop (𝓝 ((F.limit g data b).G (F.limit g data b).u)) := by
  by_cases hp : p.val ≤ 2
  · exact Wiener.Resolutivity.Obstacle.c29_common_singular F R g data aseq bseq hident hp
  · exact Wiener.Resolutivity.Obstacle.c29_common_degenerate F R g data aseq bseq hident (lt_of_not_ge hp)

end Wiener.Resolutivity.Obstacle
end
