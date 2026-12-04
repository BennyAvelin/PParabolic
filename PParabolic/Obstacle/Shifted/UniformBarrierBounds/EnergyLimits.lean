/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformBarrierBounds.CarrierSupport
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
open MeasureTheory Filter
open scoped ENNReal Topology

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_path_tendsto_of_uniform {K E : Type*} [TopologicalSpace K]
    [CompactSpace K] [NormedAddCommGroup E]
    (Us : ℕ → C(K, E)) (U : C(K, E))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t, ‖Us k t - U t‖ < ε) :
    Tendsto Us atTop (𝓝 U) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with k hk
  have hn : ‖Us k - U‖ ≤ ε / 2 := by
    apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
    intro t
    exact (hk t).le
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hn.trans_lt (half_lt_self hε)

private theorem c28_norm_powers_tendsto {E : Type*} [NormedAddCommGroup E]
    (p : PParabolic.Exponent) (f : ℕ → E) (a : E) (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun k => ‖f k‖ ^ p.val) atTop (𝓝 (‖a‖ ^ p.val)) := by
  exact ((Real.continuous_rpow_const (lt_trans zero_lt_one p.one_lt).le).tendsto ‖a‖).comp hf.norm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_background_energy_convergence {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a) :
    Tendsto (fun k => (F.limit g data (seq.fields k).coefficient).U) atTop
      (𝓝 (F.limit g data a).U) ∧
    Tendsto (fun k => ‖(F.limit g data (seq.fields k).coefficient).U‖ ^ (2 : ℕ))
      atTop (𝓝 (‖(F.limit g data a).U‖ ^ (2 : ℕ))) ∧
    Tendsto (fun k => ‖(F.limit g data (seq.fields k).coefficient).G
      (F.limit g data (seq.fields k).coefficient).u‖ ^ p.val) atTop
      (𝓝 (‖(F.limit g data a).G (F.limit g data a).u‖ ^ p.val)) ∧
    Tendsto (fun k => ‖(seq.fields k).coefficient‖ ^ p.val) atTop
      (𝓝 (‖a‖ ^ p.val)) := by
  have h := (hId.2 g data a).2.2 seq
  have hU := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_path_tendsto_of_uniform _ _ h.1
  exact ⟨hU, hU.norm.pow 2, Wiener.Resolutivity.Obstacle.c28_norm_powers_tendsto p _ _ h.2,
    Wiener.Resolutivity.Obstacle.c28_norm_powers_tendsto p _ _ seq.tends⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_smooth_energy_convergence {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hId : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
    (hp : p.val ≤ 2) (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0)) :
    Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k)))
      atTop (𝓝 (F.limit g data b.coefficient).U) ∧
    Tendsto (fun k => ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k))‖ ^ (2 : ℕ))
      atTop (𝓝 (‖(F.limit g data b.coefficient).U‖ ^ (2 : ℕ))) ∧
    Tendsto (fun k => ‖(R.solution g data b (δs k)).maps.G
      (R.solution g data b (δs k)).lim.u‖ ^ p.val) atTop
      (𝓝 (‖(F.limit g data b.coefficient).G (F.limit g data b.coefficient).u‖ ^ p.val)) := by
  have h := ((hId.1 g data b).1 hp).1 δs hδs
  have hU := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_path_tendsto_of_uniform _ _ h.1
  exact ⟨hU, hU.norm.pow 2, Wiener.Resolutivity.Obstacle.c28_norm_powers_tendsto p _ _ h.2⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_sup_sq_eq_norm_sq {K E : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] [NormedAddCommGroup E] (U : C(K, E)) :
    (⨆ t : K, ‖U t‖ ^ (2 : ℕ)) = ‖U‖ ^ (2 : ℕ) := by
  have hle (t : K) : ‖U t‖ ^ (2 : ℕ) ≤ ‖U‖ ^ (2 : ℕ) :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (U.norm_coe_le_norm t)
  have hbounded : BddAbove (Set.range (fun t : K => ‖U t‖ ^ (2 : ℕ))) := by
    refine ⟨‖U‖ ^ (2 : ℕ), ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hle t
  apply le_antisymm (ciSup_le hle)
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty U.continuous.norm.continuousOn
  have heq : ‖U‖ = ‖U t‖ := by
    apply le_antisymm _ (U.norm_coe_le_norm t)
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    exact ht (Set.mem_univ x)
  rw [heq]
  exact le_ciSup hbounded t

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_delta_energy_vanishes (p : PParabolic.Exponent) (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδs : Tendsto (fun k => (δs k).val) atTop (𝓝 0)) (V : ℝ) :
    Tendsto (fun k => ((δs k).val : ℝ) ^ p.val * V) atTop (𝓝 0) := by
  have hp : 0 < p.val := lt_trans zero_lt_one p.one_lt
  have hc : Tendsto (fun k => ((δs k).val : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    (NNReal.continuous_coe.tendsto 0).comp hδs
  have hr := ((Real.continuous_rpow_const hp.le).tendsto 0).comp hc
  have hzero : (0 : ℝ) ^ p.val = 0 := Real.zero_rpow hp.ne'
  rw [hzero] at hr
  simpa only [Function.comp_def, zero_mul] using hr.mul_const V

private theorem c28_energy_pass_of_tendsto {K E H : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] [NormedAddCommGroup E] [NormedAddCommGroup H]
    (p : PParabolic.Exponent) (Us : ℕ → C(K, E)) (U : C(K, E)) (Gs : ℕ → H) (G : H)
    (rhs : ℕ → ℝ) (B : ℝ) (hU : Tendsto Us atTop (𝓝 U))
    (hG : Tendsto Gs atTop (𝓝 G)) (hR : Tendsto rhs atTop (𝓝 B))
    (hb : ∀ k, (⨆ t : K, ‖Us k t‖ ^ (2 : ℕ)) + ‖Gs k‖ ^ p.val ≤ rhs k) :
    (⨆ t : K, ‖U t‖ ^ (2 : ℕ)) + ‖G‖ ^ p.val ≤ B := by
  rw [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_sup_sq_eq_norm_sq]
  have hl := (hU.norm.pow 2).add (c28_norm_powers_tendsto p Gs G hG)
  apply le_of_tendsto_of_tendsto hl hR
  exact Eventually.of_forall fun k => by
    change ‖Us k‖ ^ (2 : ℕ) + ‖Gs k‖ ^ p.val ≤ rhs k
    rw [← PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c28_sup_sq_eq_norm_sq (Us k)]
    exact hb k

end Wiener.Resolutivity.Obstacle
end
