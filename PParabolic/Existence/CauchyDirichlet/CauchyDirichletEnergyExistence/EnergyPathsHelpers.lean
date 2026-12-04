/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.FiniteBounds
public import PParabolic.Existence.Rothe.Variational.AffineStepIdentity
public import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.Analysis.EpsilonYoung
import PParabolic.FunctionSpaces.TimeDependent.AffineNormBounds
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.FiniteExponentLimits
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Finite-chain consequences for the energy estimate. -/

public section
open MeasureTheory Filter
open scoped Topology BigOperators ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- The Hilbert identity used when an Euler equation is tested at its new knot. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.discrete_hilbert_increment_identity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) :
    2 * inner ℝ (u - v) u = ‖u‖ ^ 2 - ‖v‖ ^ 2 + ‖u - v‖ ^ 2 := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hs := norm_sub_sq_real u v
  have hc := real_inner_comm v u
  linarith only [hs, hc]

/-- A one-step energy inequality controls every knot and the full increment and
energy sums by the same load bound. The inputs are the finite Euler-chain
inequalities. -/
private theorem discrete_energy_knot_and_sums {K : ℕ} (A : Fin (K + 1) → ℝ)
    (J V L : Fin K → ℝ) (M : ℝ)
    (hA : ∀ j, 0 ≤ A j) (hJ : ∀ k, 0 ≤ J k) (hV : ∀ k, 0 ≤ V k)
    (hstep : ∀ k, A k.succ + J k + V k ≤ A k.castSucc + L k)
    (hload : ∀ j, A 0 + ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, L k ≤ M) :
    (∀ j, A j ≤ M) ∧
      (∑ k, J k) + (∑ k, V k) ≤ M := by
  have hp := PParabolic.Existence.Internal.Replacement.finite_energy_prefix A J V L hstep
  constructor
  · intro j
    have hj : 0 ≤ ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, J k :=
      Finset.sum_nonneg fun k _ => hJ k
    have hv : 0 ≤ ∑ k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, V k :=
      Finset.sum_nonneg fun k _ => hV k
    linarith only [hp j, hload j, hj, hv]
  · have hlast := hp (Fin.last K)
    have hbound := hload (Fin.last K)
    rw [PParabolic.Existence.Internal.Replacement.precedingCells_last] at hlast hbound
    linarith only [hlast, hbound, hA (Fin.last K)]

/-- The exact interpolation gap and its limit for the same finite knot family. -/
private theorem discrete_affine_gap_identity_and_limit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (hab : a < b)
    (u : (j : ℕ) → Fin ((j + 1) + 1) → E) (J : ℝ)
    (hjumps : ∀ j, ∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2 ≤ J) :
    (∀ j, (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos j) (u j)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
          (fun k => u j k.succ) t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (j + 1) / 3 *
        ∑ k : Fin (j + 1), ‖u j k.succ - u j k.castSucc‖ ^ 2) ∧
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos j) (u j)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.succ_pos j)
          (fun k => u j k.succ) t‖ ^ 2 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop (𝓝 0) := by
  exact ⟨fun j => PParabolic.Existence.Internal.Evolution.affine_step_squared_integral a b hab (j + 1)
      (Nat.succ_pos j) (u j),
    PParabolic.Existence.Internal.Evolution.affine_step_squared_integral_tendsto a b hab u J hjumps⟩

/-- The tested step plus the source coercivity and forcing bounds yields the
one-cell estimate, with the Young constant fixed by the exponent and coercivity. -/
private theorem discrete_tested_step_estimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (p : PParabolic.Exponent) (c h M Q r B f : ℝ)
    (hc : 0 < c) (hh : 0 < h) (hQ : 0 ≤ Q) (hr : 0 ≤ r)
    (u v : H)
    (heq : h⁻¹ * inner ℝ (u - v) u + B = f)
    (hcoerc : c * r ^ p.val - M ≤ B) (hforce : f ≤ Q * r) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖u - v‖ ^ 2 +
      h * (c / 2) * r ^ p.val ≤
    (1 / 2 : ℝ) * ‖v‖ ^ 2 + h * (M +
      ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) *
        Q ^ p.conjugate) := by
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.val p.conjugate (c / 2) r Q
    (Real.HolderConjugate.conjExponent p.one_lt) (by positivity) hr hQ
  have hid := PParabolic.Existence.Internal.Resolutivity.Dirichlet.discrete_hilbert_increment_identity u v
  have hs : inner ℝ (u - v) u + h * B = h * f := by
    have he := congrArg (fun x : ℝ => h * x) heq
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at he
    exact he
  have hco := mul_le_mul_of_nonneg_left hcoerc hh.le
  have hf := mul_le_mul_of_nonneg_left hforce hh.le
  have hy' := mul_le_mul_of_nonneg_left hy hh.le
  nlinarith only [hid, hs, hco, hf, hy']

/-- Uniform finite-chain estimate after testing every step. The bounds on the
shift and forcing are uniform over the cells. -/
private theorem discrete_tested_chain_estimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (p : PParabolic.Exponent) {K : ℕ} (c h M Q T : ℝ)
    (hc : 0 < c) (hh : 0 < h) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hT : (K : ℝ) * h ≤ T) (u : Fin (K + 1) → H)
    (r B f : Fin K → ℝ) (hr : ∀ k, 0 ≤ r k)
    (heq : ∀ k, h⁻¹ * inner ℝ (u k.succ - u k.castSucc) (u k.succ) + B k = f k)
    (hcoerc : ∀ k, c * (r k) ^ p.val - M ≤ B k)
    (hforce : ∀ k, f k ≤ Q * r k) :
    (∀ j, (1 / 2 : ℝ) * ‖u j‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u 0‖ ^ 2 +
      T * (M + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * Q ^ p.conjugate)) ∧
    (∑ k : Fin K, (1 / 2 : ℝ) * ‖u k.succ - u k.castSucc‖ ^ 2) +
      (∑ k : Fin K, h * (c / 2) * (r k) ^ p.val) ≤ (1 / 2 : ℝ) * ‖u 0‖ ^ 2 +
      T * (M + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * Q ^ p.conjugate) := by
  let C := M + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * Q ^ p.conjugate
  have hpc : 0 < p.conjugate := (Real.HolderConjugate.conjExponent p.one_lt).symm.pos
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg hM (mul_nonneg (div_nonneg (Real.rpow_nonneg (mul_nonneg p.pos.le (div_nonneg hc.le (by norm_num))) _) hpc.le) (Real.rpow_nonneg hQ _))
  have hL : 0 ≤ h * C := mul_nonneg hh.le hC
  have hsum (j : Fin (K + 1)) :
      (∑ _k ∈ PParabolic.Existence.Internal.Replacement.precedingCells j, h * C) ≤ T * C := by
    calc
      _ ≤ ∑ _k : Fin K, h * C := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.subset_univ _
        · intro k _ _
          exact hL
      _ = (K : ℝ) * h * C := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ T * C := mul_le_mul_of_nonneg_right hT hC
  let A : Fin (K + 1) → ℝ := fun j => (1 / 2 : ℝ) * ‖u j‖ ^ 2
  let J : Fin K → ℝ := fun k => (1 / 2 : ℝ) * ‖u k.succ - u k.castSucc‖ ^ 2
  let V : Fin K → ℝ := fun k => h * (c / 2) * (r k) ^ p.val
  let L : Fin K → ℝ := fun _ => h * C
  apply discrete_energy_knot_and_sums A J V L (A 0 + T * C)
  · intro j; dsimp [A]; positivity
  · intro k; dsimp [J]; positivity
  · intro k; dsimp only [V]; exact mul_nonneg (mul_nonneg hh.le (div_nonneg hc.le (by norm_num))) (Real.rpow_nonneg (hr k) _)
  · intro k
    simpa only [A, J, V, L, C] using
      discrete_tested_step_estimate p c h M Q (r k) (B k) (f k) hc hh hQ (hr k)
        (u k.succ) (u k.castSucc) (heq k) (hcoerc k) (hforce k)
  · intro j
    dsimp only [L]
    linarith only [hsum j]

/-- Right-step and affine paths obey the same knot maximum, and their
integrated power bounds use the same positive knots and zero initial value. -/
private theorem discrete_path_knot_and_power_bounds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : PParabolic.Exponent)
    (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → E) (u0 : u 0 = 0) (A : ℝ)
    (hknots : ∀ j, ‖u j‖ ≤ A) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK (fun k => u k.succ) t‖ ≤ A) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK u t‖ ≤ A) ∧
    ((∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK (fun k => u k.succ) t‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K *
        ∑ k : Fin K, ‖u k.succ‖ ^ p.val) ∧
    ((∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (2 : ℝ) ^ (p.val - 1) *
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K * (2 * ∑ k : Fin K, ‖u k.succ‖ ^ p.val)) := by
  refine ⟨?_, PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hab hK u hknots, ?_, ?_⟩
  · intro t
    rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
    exact hknots _
  · exact PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hab hK _ p.val
  · have h := PParabolic.FunctionSpaces.Internal.Evolution.integral_rpow_affineProfile_le_initial p hab hK u
    simpa only [u0, norm_zero, Real.zero_rpow p.pos.ne', zero_add] using h

private theorem pair_norm_le_components {α β : Type*}
    [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (z : WithLp r (α × β)) :
    ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  have hs : z = WithLp.toLp r (z.fst, (0 : β)) +
      WithLp.toLp r ((0 : α), z.snd) := by
    apply WithLp.ofLp_injective r
    rw [WithLp.ofLp_add]
    apply Prod.ext <;> simp
  calc
    ‖z‖ = ‖WithLp.toLp r (z.fst, (0 : β)) +
        WithLp.toLp r ((0 : α), z.snd)‖ := congrArg norm hs
    _ ≤ ‖WithLp.toLp r (z.fst, (0 : β))‖ +
        ‖WithLp.toLp r ((0 : α), z.snd)‖ := norm_add_le _ _
    _ = ‖z.fst‖ + ‖z.snd‖ := by
      simp only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

/-- On the actual bounded-open graph the Sobolev component is controlled by
its source gradient; the full graph norm adds the source Hilbert component. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_sobolev_gradient_bound {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : PParabolic.MixedGraph p hD,
      ‖v.val.fst.val.fst‖ ≤ R * ‖v.val.fst.val.snd‖ ∧
      ‖v.val.fst‖ ≤ (R + 1) * ‖v.val.fst.val.snd‖ ∧
      ‖v‖ ≤ (R + 1) * ‖v.val.fst.val.snd‖ + ‖v.val.snd‖ := by
  obtain ⟨R, hR, _hbox, _hpoint, _hsmooth, hgraph⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_poincare hn p hD hDb
  refine ⟨R, hR, fun v => ?_⟩
  have hv : ‖v.val.fst.val.fst‖ ≤ R * ‖v.val.fst.val.snd‖ := by
    simpa only [MeasureTheory.Lp.norm_def] using hgraph v
  have hpair : ‖v.val.fst.val‖ ≤ ‖v.val.fst.val.fst‖ + ‖v.val.fst.val.snd‖ :=
    Wiener.Resolutivity.Dirichlet.pair_norm_le_components p.q v.val.fst.val
  have hs : ‖v.val.fst‖ ≤ (R + 1) * ‖v.val.fst.val.snd‖ := by
    change ‖v.val.fst.val‖ ≤ _
    linarith only [hpair, hv]
  refine ⟨hv, hs, ?_⟩
  rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm]
  linarith only [hs]

/-- The source finite-volume Lp-to-L2 estimate, on the common value class. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_finite_volume_l2 {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hp : 2 ≤ p.val) (v : PParabolic.MixedGraph p hD) :
    ‖v.val.snd‖ ≤ (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ ^ (1 / 2 - 1 / p.val) *
      ‖v.val.fst.val.fst‖ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let z := v.val.fst.val.fst
  have hpq : (2 : ℝ≥0∞) ≤ p.q := by
    rw [PParabolic.Exponent.q, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp
  have he : 0 ≤ (1 / 2 : ℝ) - 1 / p.val := sub_nonneg.mpr
    (one_div_le_one_div_of_le (by norm_num) hp)
  have hm : μ Set.univ ≠ ⊤ := by
    simpa only [μ, PParabolic.FunctionSpaces.spatialMeasure, Measure.restrict_apply_univ] using hDb.measure_lt_top.ne
  have hmul : eLpNorm (fun x => z x) p.q μ * μ Set.univ ^ (1 / 2 - 1 / p.val) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top z) (ENNReal.rpow_ne_top_of_nonneg he hm)
  have hbound : eLpNorm (fun x => z x) 2 μ ≤
      eLpNorm (fun x => z x) p.q μ * μ Set.univ ^ (1 / 2 - 1 / p.val) := by
    simpa only [ENNReal.toReal_ofNat, PParabolic.Exponent.q_toReal] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) hpq (Lp.aestronglyMeasurable z)
  have hbound' := ENNReal.toReal_mono hmul hbound
  have hcommon0 : (fun x => z x) =ᵐ[μ] (fun x => v.val.snd x) := v.property
  have hcommon := hcommon0.symm
  rw [← eLpNorm_congr_ae hcommon] at hbound'
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hbound'
  rw [Lp.norm_def, Lp.norm_def]
  change (eLpNorm (fun x => v.val.snd x) 2 μ).toReal ≤
    (μ Set.univ).toReal ^ (1 / 2 - 1 / p.val) * (eLpNorm (fun x => z x) p.q μ).toReal
  exact (by simpa only [mul_comm] using hbound')

/-- Both inequalities of the source's p > 2 finite-volume branch hold for
one Poincare constant fixed before the graph element. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_finite_volume_and_poincare {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PParabolic.MixedGraph p hD,
      ‖v.val.snd‖ ≤ (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ ^ (1 / 2 - 1 / p.val) *
        ‖v.val.fst.val.fst‖ ∧
      (PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ ^ (1 / 2 - 1 / p.val) *
        ‖v.val.fst.val.fst‖ ≤ C * ‖v.val.fst.val.snd‖ := by
  obtain ⟨R, hR, hgraph⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_sobolev_gradient_bound hn p hD hDb
  refine ⟨(PParabolic.FunctionSpaces.spatialMeasure D).real Set.univ ^ (1 / 2 - 1 / p.val) * R,
    mul_nonneg (Real.rpow_nonneg (measureReal_nonneg) _) hR.le, fun v => ?_⟩
  refine ⟨PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_finite_volume_l2 p hD hDb hp.le v, ?_⟩
  have h := mul_le_mul_of_nonneg_left (hgraph v).1
    (Real.rpow_nonneg (measureReal_nonneg (μ := PParabolic.FunctionSpaces.spatialMeasure D) (s := Set.univ)) (1 / 2 - 1 / p.val))
  simpa only [mul_assoc] using h

/-- For p > 2, the full source graph norm is bounded by the gradient norm. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_norm_le_gradient_of_gt_two {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PParabolic.MixedGraph p hD,
      ‖v‖ ≤ C * ‖v.val.fst.val.snd‖ := by
  obtain ⟨R, hR, hRbound⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_sobolev_gradient_bound hn p hD hDb
  obtain ⟨C, hC, hCbound⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_finite_volume_and_poincare hn p hD hDb hp
  refine ⟨R + 1 + C, by positivity, fun v => ?_⟩
  have h := (hCbound v).1.trans (hCbound v).2
  have hgraph := (hRbound v).2.2
  nlinarith only [h, hgraph]

/-- Testing graph-space Euler equations by their actual graph knots gives the
energy budget for their own Hilbert values and gradients. -/
private theorem source_graph_tested_chain_estimate {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {K : ℕ} (c h M Q T : ℝ)
    (hc : 0 < c) (hh : 0 < h) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hT : (K : ℝ) * h ≤ T) (u : Fin (K + 1) → PParabolic.MixedGraph p hD)
    (B q : Fin K → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (heq : ∀ k, h⁻¹ * inner ℝ ((u k.succ).val.snd - (u k.castSucc).val.snd)
      (u k.succ).val.snd + B k (u k.succ) = q k (u k.succ))
    (hcoerc : ∀ k, c * ‖(u k.succ).val.fst.val.snd‖ ^ p.val - M ≤ B k (u k.succ))
    (hforce : ∀ k, q k (u k.succ) ≤ Q * ‖(u k.succ).val.fst.val.snd‖) :
    (∀ j, (1 / 2 : ℝ) * ‖(u j).val.snd‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖(u 0).val.snd‖ ^ 2 +
      T * (M + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * Q ^ p.conjugate)) ∧
    (∑ k : Fin K, (1 / 2 : ℝ) * ‖(u k.succ).val.snd - (u k.castSucc).val.snd‖ ^ 2) +
      (∑ k : Fin K, h * (c / 2) * ‖(u k.succ).val.fst.val.snd‖ ^ p.val) ≤
      (1 / 2 : ℝ) * ‖(u 0).val.snd‖ ^ 2 +
      T * (M + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * Q ^ p.conjugate) := by
  exact discrete_tested_chain_estimate p c h M Q T hc hh hM hQ hT
    (fun j => (u j).val.snd) (fun k => ‖(u k.succ).val.fst.val.snd‖)
    (fun k => B k (u k.succ)) (fun k => q k (u k.succ))
    (fun _ => norm_nonneg _) heq hcoerc hforce

/-- In the source p > 2 case, the weighted gradient sum controls the graph
Lp powers of both interpolants of the same zero-initial knot family. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_path_gradient_powers_gt_two {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℝ) (hab : a < b) (K : ℕ) (hK : 0 < K)
      (u : Fin (K + 1) → PParabolic.MixedGraph p hD), u 0 = 0 →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK (fun k => u k.succ) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K * C *
            ∑ k : Fin K, ‖(u k.succ).val.fst.val.snd‖ ^ p.val ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (2 : ℝ) ^ (p.val - 1) *
            PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K * (2 * C *
              ∑ k : Fin K, ‖(u k.succ).val.fst.val.snd‖ ^ p.val) := by
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_norm_le_gradient_of_gt_two hn p hD hDb hp
  refine ⟨C ^ p.val, Real.rpow_nonneg hC _, fun a b hab K hK u u0 => ?_⟩
  have hpow (k : Fin K) : ‖u k.succ‖ ^ p.val ≤
      C ^ p.val * ‖(u k.succ).val.fst.val.snd‖ ^ p.val := by
    have h := Real.rpow_le_rpow (norm_nonneg _) (hbound (u k.succ)) p.pos.le
    rw [Real.mul_rpow hC (norm_nonneg _)] at h
    exact h
  have hsum : (∑ k : Fin K, ‖u k.succ‖ ^ p.val) ≤
      C ^ p.val * ∑ k : Fin K, ‖(u k.succ).val.fst.val.snd‖ ^ p.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hpow k
  constructor
  · rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hab hK (fun k : Fin K => u k.succ) p.val]
    have h := mul_le_mul_of_nonneg_left hsum (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK).le
    simpa only [mul_assoc] using h
  · have ha := PParabolic.FunctionSpaces.Internal.Evolution.integral_rpow_affineProfile_le_initial (E := PParabolic.MixedGraph p hD) p hab hK u
    have hz : ‖(0 : PParabolic.MixedGraph p hD)‖ = (0 : ℝ) := norm_zero
    have hz' : ‖u 0‖ ^ p.val = 0 := by rw [u0, hz, Real.zero_rpow p.pos.ne']
    rw [hz', zero_add] at ha
    calc
      _ ≤ (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K *
          (2 * ∑ k : Fin K, ‖u k.succ‖ ^ p.val) := ha
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
        have hfactor : 0 ≤ (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K :=
          mul_nonneg (Real.rpow_nonneg (by norm_num) _) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK).le
        have hm' := mul_le_mul_of_nonneg_left hm hfactor
        simpa only [mul_assoc] using hm'

/-- A common knot maximum bounds both Hilbert-path power integrals. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.discrete_path_power_bounds_of_knot_max {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : PParabolic.Exponent)
    (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (u : Fin (K + 1) → E) (A : ℝ) (hknots : ∀ j, ‖u j‖ ≤ A) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK (fun k => u k.succ) t‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (b - a) * A ^ p.val ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (b - a) * A ^ p.val := by
  have hmass : (PParabolic.FunctionSpaces.Evolution.timeMeasure a b).real Set.univ = b - a := by
    rw [Measure.real, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  have hconst : (∫ _ : PParabolic.FunctionSpaces.Evolution.Time a b, A ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = (b - a) * A ^ p.val := by
    rw [integral_const, smul_eq_mul, hmass]
  constructor
  · have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_norm_rpow_uniformStepProfile hab hK
      (fun k => u k.succ) p.val
    calc
      _ ≤ ∫ _ : PParabolic.FunctionSpaces.Evolution.Time a b, A ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_mono hi (integrable_const _)
        intro t
        apply Real.rpow_le_rpow (norm_nonneg _) _ p.pos.le
        rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
        exact hknots _
      _ = _ := hconst
  · have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_rpow_affineProfile p hab hK u
    calc
      _ ≤ ∫ _ : PParabolic.FunctionSpaces.Evolution.Time a b, A ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_mono hi (integrable_const _)
        intro t
        exact Real.rpow_le_rpow (norm_nonneg _)
          (PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hab hK u hknots _) p.pos.le
      _ = _ := hconst

/-- In either exponent regime the source graph power is bounded by its
gradient power and its Hilbert value power, with one domain constant. -/
private theorem source_graph_power_le_gradient_and_hilbert {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PParabolic.MixedGraph p hD,
      ‖v‖ ^ p.val ≤ (2 : ℝ) ^ (p.val - 1) *
        (C * ‖v.val.fst.val.snd‖ ^ p.val + ‖v.val.snd‖ ^ p.val) := by
  obtain ⟨R, hR, hgraph⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_sobolev_gradient_bound hn p hD hDb
  have hR1 : 0 ≤ R + 1 := by linarith
  refine ⟨(R + 1) ^ p.val, Real.rpow_nonneg hR1 _, fun v => ?_⟩
  have hg : 0 ≤ (R + 1) * ‖v.val.fst.val.snd‖ := mul_nonneg hR1 (norm_nonneg _)
  have hh : 0 ≤ ‖v.val.snd‖ := norm_nonneg _
  have hpow := Real.rpow_le_rpow (norm_nonneg v) (hgraph v).2.2 p.pos.le
  have hadd : ((R + 1) * ‖v.val.fst.val.snd‖ + ‖v.val.snd‖) ^ p.val ≤
      (2 : ℝ) ^ (p.val - 1) *
        (((R + 1) * ‖v.val.fst.val.snd‖) ^ p.val + ‖v.val.snd‖ ^ p.val) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨(R + 1) * ‖v.val.fst.val.snd‖, hg⟩ : NNReal)
      (⟨‖v.val.snd‖, hh⟩ : NNReal) p.one_lt.le
  rw [Real.mul_rpow hR1 (norm_nonneg _)] at hadd
  exact hpow.trans hadd

/-- Both graph-valued path powers are bounded by the weighted gradient sum
and the common Hilbert knot maximum, uniformly for every finite mesh. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_path_gradient_hilbert_powers {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℝ) (hab : a < b) (K : ℕ) (hK : 0 < K)
      (u : Fin (K + 1) → PParabolic.MixedGraph p hD), u 0 = 0 →
      ∀ A : ℝ, (∀ j, ‖(u j).val.snd‖ ≤ A) →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK (fun k => u k.succ) t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K *
            ((2 : ℝ) ^ (p.val - 1) * (C *
              ∑ k : Fin K, ‖(u k.succ).val.fst.val.snd‖ ^ p.val + (K : ℝ) * A ^ p.val)) ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab hK u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (2 : ℝ) ^ (p.val - 1) *
            PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K * (2 * ((2 : ℝ) ^ (p.val - 1) * (C *
              ∑ k : Fin K, ‖(u k.succ).val.fst.val.snd‖ ^ p.val + (K : ℝ) * A ^ p.val))) := by
  obtain ⟨C, hC, hbound⟩ := Wiener.Resolutivity.Dirichlet.source_graph_power_le_gradient_and_hilbert hn p hD hDb
  refine ⟨C, hC, fun a b hab K hK u u0 A hA => ?_⟩
  have hpow (k : Fin K) : ‖u k.succ‖ ^ p.val ≤ (2 : ℝ) ^ (p.val - 1) *
      (C * ‖(u k.succ).val.fst.val.snd‖ ^ p.val + A ^ p.val) := by
    have hh := Real.rpow_le_rpow (norm_nonneg _) (hA k.succ) p.pos.le
    exact (hbound (u k.succ)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right hh _) (Real.rpow_nonneg (by norm_num) _))
  have hsum : (∑ k : Fin K, ‖u k.succ‖ ^ p.val) ≤ (2 : ℝ) ^ (p.val - 1) *
      (C * ∑ k : Fin K, ‖(u k.succ).val.fst.val.snd‖ ^ p.val + (K : ℝ) * A ^ p.val) := by
    calc
      _ ≤ ∑ k : Fin K, (2 : ℝ) ^ (p.val - 1) *
          (C * ‖(u k.succ).val.fst.val.snd‖ ^ p.val + A ^ p.val) :=
        Finset.sum_le_sum fun k _ => hpow k
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  constructor
  · rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hab hK (fun k : Fin K => u k.succ) p.val]
    exact mul_le_mul_of_nonneg_left hsum (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK).le
  · have ha := PParabolic.FunctionSpaces.Internal.Evolution.integral_rpow_affineProfile_le_initial (E := PParabolic.MixedGraph p hD) p hab hK u
    have hz : ‖(0 : PParabolic.MixedGraph p hD)‖ = (0 : ℝ) := norm_zero
    have hz' : ‖u 0‖ ^ p.val = 0 := by rw [u0, hz, Real.zero_rpow p.pos.ne']
    rw [hz', zero_add] at ha
    refine ha.trans ?_
    have hf : 0 ≤ (2 : ℝ) ^ (p.val - 1) * PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK).le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) hf

/-- Jensen's estimate for the actual uniform-cell Bochner averages. -/
private theorem uniform_cell_average_power_contraction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : PParabolic.Exponent) (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (g : PParabolic.FunctionSpaces.Evolution.Time a b → E)
    (hg : MemLp g q.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (∑ k : Fin K, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K *
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK g k‖ ^ q.val) ≤
      ∫ t, ‖g t‖ ^ q.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  have hcell (k : Fin K) : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K *
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK g k‖ ^ q.val ≤
      ∫ t, ‖g t‖ ^ q.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ) := by
    let s := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ)
    let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b
    have hs : MeasurableSet s := PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice _ _
    have hm : μ.real s = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K := by
      have hm0 := PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ _ _
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hab hK k).le
      rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub] at hm0
      simpa only [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, Measure.real,
        Measure.restrict_apply_univ, μ, s] using hm0
    have hpos : 0 < μ s := by
      have h := (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK)
      rw [← hm] at h
      exact (ENNReal.toReal_pos_iff.mp h).1
    have hfin : μ s < ⊤ := measure_lt_top _ _
    have hj := PParabolic.FunctionSpaces.Internal.SobolevFoundations.norm_average_rpow_le hs hpos hfin q.val q.one_lt.le g
      (hg.mono_measure Measure.restrict_le_self)
    change ‖(μ.real s)⁻¹ • (∫ t in s, g t ∂μ)‖ ^ q.val ≤
      (μ.real s)⁻¹ * (∫ t in s, ‖g t‖ ^ q.val ∂μ) at hj
    rw [hm] at hj
    have he := mul_le_mul_of_nonneg_left hj (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK).le
    rw [← mul_assoc, mul_inv_cancel₀ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK).ne', one_mul] at he
    exact he
  calc
    _ ≤ ∑ k : Fin K, ∫ t, ‖g t‖ ^ q.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ) := Finset.sum_le_sum fun k _ => hcell k
    _ = _ := (PParabolic.FunctionSpaces.Internal.Evolution.integral_eq_sum_timeSlice hab hK _ (by
      simpa only [PParabolic.Exponent.q_toReal] using hg.integrable_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.mpr q.pos) ENNReal.ofReal_ne_top)).symm

/-- Jensen's estimate for the actual right-step path of cell averages. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.uniform_average_profile_power_contraction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : PParabolic.Exponent) (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (g : PParabolic.FunctionSpaces.Evolution.Time a b → E)
    (hg : MemLp g q.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK g t‖ ^ q.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤
      ∫ t, ‖g t‖ ^ q.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  change (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK g) t‖ ^ q.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ _
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hab hK
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK g) q.val, Finset.mul_sum]
  exact Wiener.Resolutivity.Dirichlet.uniform_cell_average_power_contraction q a b hab hK g hg

/-- Euler cell equations identify the derivative profile with the
forcing-average profile minus the operator cell-average profile. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.euler_dual_profile_identity {H V : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : H →L[ℝ] StrongDual ℝ V) (a b : ℝ) (hab : a < b)
    {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → H)
    (B : PParabolic.FunctionSpaces.Evolution.Time a b → Fin K → StrongDual ℝ V)
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (heq : ∀ k : Fin K, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ •
      j (u k.succ - u k.castSucc) +
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (fun t => B t k) k =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK q k) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ • j (u k.succ - u k.castSucc)) t =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK q t -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
          (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (fun s => B s k) k) t := by
  intro t
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply,
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
  exact eq_sub_of_add_eq (heq _)

/-- Growth of the actual cell function bounds its Bochner-average dual power
by the data and the same Euler knot's gradient power. -/
private theorem cell_average_growth_power {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PParabolic.Exponent) (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (g : PParabolic.FunctionSpaces.Evolution.Time a b → E) (k : Fin K) (C G r : ℝ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hr : 0 ≤ r)
    (hgrowth : ∀ t, ‖g t‖ ≤ C * (G + r) ^ (p.val - 1)) :
    ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK g k‖ ^ p.conjugate ≤
      C ^ p.conjugate * (2 : ℝ) ^ (p.val - 1) * (G ^ p.val + r ^ p.val) := by
  have hsum : 0 ≤ G + r := add_nonneg hG hr
  have hpow : 0 ≤ (G + r) ^ (p.val - 1) := Real.rpow_nonneg hsum _
  have hq : 0 ≤ p.conjugate := (Real.HolderConjugate.conjExponent p.one_lt).symm.pos.le
  have havg := PParabolic.FunctionSpaces.Internal.Evolution.norm_uniformTimeAverage_le hab hK hgrowth k
  have hh := Real.rpow_le_rpow (norm_nonneg _) havg hq
  rw [Real.mul_rpow hC hpow, PParabolic.Existence.Internal.Replacement.flux_rpow_conjugate p hsum] at hh
  have hadd : (G + r) ^ p.val ≤ (2 : ℝ) ^ (p.val - 1) * (G ^ p.val + r ^ p.val) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨G, hG⟩ : NNReal) (⟨r, hr⟩ : NNReal) p.one_lt.le
  calc
    _ ≤ C ^ p.conjugate * (G + r) ^ p.val := hh
    _ ≤ C ^ p.conjugate * ((2 : ℝ) ^ (p.val - 1) * (G ^ p.val + r ^ p.val)) :=
      mul_le_mul_of_nonneg_left hadd (Real.rpow_nonneg hC _)
    _ = _ := by ring

/-- The shifted-operator average profile has the expected conjugate-power
bound, in terms of the fixed lift bound and the same knot gradients. -/
private theorem cell_average_growth_profile_power {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PParabolic.Exponent) (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (g : Fin K → PParabolic.FunctionSpaces.Evolution.Time a b → E) (C G : ℝ) (r : Fin K → ℝ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hr : ∀ k, 0 ≤ r k)
    (hgrowth : ∀ k t, ‖g k t‖ ≤ C * (G + r k) ^ (p.val - 1)) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (g k) k) t‖ ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K *
        (C ^ p.conjugate * (2 : ℝ) ^ (p.val - 1) *
          ((K : ℝ) * G ^ p.val + ∑ k : Fin K, r k ^ p.val)) := by
  let F := C ^ p.conjugate * (2 : ℝ) ^ (p.val - 1)
  have hs : (∑ k : Fin K, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (g k) k‖ ^ p.conjugate) ≤
      F * ((K : ℝ) * G ^ p.val + ∑ k : Fin K, r k ^ p.val) := by
    calc
      _ ≤ ∑ k : Fin K, F * (G ^ p.val + r k ^ p.val) :=
        Finset.sum_le_sum fun k _ => cell_average_growth_power p a b hab hK (g k) k C G (r k)
          hC hG (hr k) (hgrowth k)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hab hK
    (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (g k) k) p.conjugate]
  exact mul_le_mul_of_nonneg_left hs (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK).le

/-- The conjugate-power norm of a difference of dual step profiles is
controlled by the two source profiles on the same cells. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.step_profile_difference_power {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : PParabolic.Exponent) (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (f g : Fin K → E) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK f t -
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK g t‖ ^ q.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤
      (2 : ℝ) ^ (q.val - 1) *
        ((∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK f t‖ ^ q.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
         (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK g t‖ ^ q.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  have he : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b =>
      ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK f t -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK g t‖ ^ q.val) =
      (fun t => ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK (fun k => f k - g k) t‖ ^ q.val) := by
    funext t
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
  rw [he, PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hab hK _ q.val,
    PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hab hK f q.val,
    PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile hab hK g q.val]
  have hk (k : Fin K) : ‖f k - g k‖ ^ q.val ≤
      (2 : ℝ) ^ (q.val - 1) * (‖f k‖ ^ q.val + ‖g k‖ ^ q.val) := by
    have hr := Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le (f k) (g k)) q.pos.le
    have hadd : (‖f k‖ + ‖g k‖) ^ q.val ≤
        (2 : ℝ) ^ (q.val - 1) * (‖f k‖ ^ q.val + ‖g k‖ ^ q.val) := by
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
        (⟨‖f k‖, norm_nonneg _⟩ : NNReal)
        (⟨‖g k‖, norm_nonneg _⟩ : NNReal) q.one_lt.le
    exact hr.trans hadd
  have hs : (∑ k : Fin K, ‖f k - g k‖ ^ q.val) ≤
      (2 : ℝ) ^ (q.val - 1) * (∑ k : Fin K, (‖f k‖ ^ q.val + ‖g k‖ ^ q.val)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hk k
  have hm := mul_le_mul_of_nonneg_left hs (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK).le
  rw [Finset.sum_add_distrib] at hm
  nlinarith only [hm]

/-- The cell equations and the shifted-flux growth bound control the dual
slope power in terms of the forcing and the same gradient sum. -/
private theorem euler_dual_profile_growth_power {H V : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : PParabolic.Exponent) (j : H →L[ℝ] StrongDual ℝ V)
    (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → H)
    (B : Fin K → PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hq : MemLp q p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (C G : ℝ) (r : Fin K → ℝ) (hC : 0 ≤ C) (hG : 0 ≤ G) (hr : ∀ k, 0 ≤ r k)
    (hgrowth : ∀ k t, ‖B k t‖ ≤ C * (G + r k) ^ (p.val - 1))
    (heq : ∀ k : Fin K, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ •
      j (u k.succ - u k.castSucc) + PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (B k) k =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK q k) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
      (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ • j (u k.succ - u k.castSucc)) t‖ ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ (2 : ℝ) ^ (p.conjugate - 1) *
      ((∫ t, ‖q t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K * (C ^ p.conjugate * (2 : ℝ) ^ (p.val - 1) *
          ((K : ℝ) * G ^ p.val + ∑ k : Fin K, r k ^ p.val))) := by
  let f : Fin K → StrongDual ℝ V := PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK q
  let g : Fin K → StrongDual ℝ V := fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (B k) k
  have he : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
        (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ • j (u k.succ - u k.castSucc)) t =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK f t - PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK g t := by
    intro t
    simpa only [f, g, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile] using
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.euler_dual_profile_identity j a b hab hK u (fun t k => B k t) q heq t
  have hd := PParabolic.Existence.Internal.Resolutivity.Dirichlet.step_profile_difference_power p.dual a b hab hK f g
  simp only [PParabolic.Exponent.dual_val] at hd
  have hq' := PParabolic.Existence.Internal.Resolutivity.Dirichlet.uniform_average_profile_power_contraction p.dual a b hab hK q hq
  simp only [PParabolic.Exponent.dual_val, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile] at hq'
  have hb' := cell_average_growth_profile_power p a b hab hK B C G r hC hG hr hgrowth
  have hi : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
      (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ • j (u k.succ - u k.castSucc)) t‖ ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK f t -
        PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK g t‖ ^ p.conjugate
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => congrArg (fun x => ‖x‖ ^ p.conjugate) (he t))
  rw [hi]
  refine hd.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _))
  exact add_le_add hq' hb'

/-- Averaging the shifted operator evaluated at the actual step path equals
the step profile of the cell averages at the same positive knots. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.average_operator_of_step_profile {V E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (u : Fin K → V) (B : PParabolic.FunctionSpaces.Evolution.Time a b → V → E) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK
      (fun t => B t (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK u t)) =
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK
      (fun k => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (fun t => B t (u k)) k) := by
  funext t
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply,
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_apply]
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hab hK t
  change PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK
    (fun s => B s (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK u s)) k =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK (fun s => B s (u k)) k
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ))] with s hs
  rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile_eq_on_cell hab hK u k s hs]

/-- The tested graph-chain estimate yields separate uniform knot, jump, and
weighted-gradient budgets, with no division by a knot value. -/
private theorem source_graph_separate_energy_budgets {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {K : ℕ} (c h M Q T : ℝ)
    (hc : 0 < c) (hh : 0 < h) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hT : (K : ℝ) * h ≤ T) (u : Fin (K + 1) → PParabolic.MixedGraph p hD)
    (u0 : u 0 = 0) (B q : Fin K → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (heq : ∀ k, h⁻¹ * inner ℝ ((u k.succ).val.snd - (u k.castSucc).val.snd)
      (u k.succ).val.snd + B k (u k.succ) = q k (u k.succ))
    (hcoerc : ∀ k, c * ‖(u k.succ).val.fst.val.snd‖ ^ p.val - M ≤ B k (u k.succ))
    (hforce : ∀ k, q k (u k.succ) ≤ Q * ‖(u k.succ).val.fst.val.snd‖) :
    let L := M + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * Q ^ p.conjugate
    (∀ j, ‖(u j).val.snd‖ ^ 2 ≤ 2 * T * L) ∧
    (∑ k : Fin K, ‖(u k.succ).val.snd - (u k.castSucc).val.snd‖ ^ 2) ≤ 2 * T * L ∧
    (∑ k : Fin K, h * ‖(u k.succ).val.fst.val.snd‖ ^ p.val) ≤ (2 / c) * T * L := by
  dsimp only
  let L := M + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * Q ^ p.conjugate
  have hb := source_graph_tested_chain_estimate p hD c h M Q T hc hh hM hQ hT u B q heq hcoerc hforce
  have hzero : (u 0).val.snd = 0 := by rw [u0]; rfl
  have hzero' : (1 / 2 : ℝ) * ‖(u 0).val.snd‖ ^ 2 = 0 := by rw [hzero, norm_zero]; norm_num
  rw [hzero', zero_add] at hb
  change (∀ j, (1 / 2 : ℝ) * ‖(u j).val.snd‖ ^ 2 ≤ T * L) ∧ _ at hb
  have hj0 : 0 ≤ ∑ k : Fin K, (1 / 2 : ℝ) * ‖(u k.succ).val.snd - (u k.castSucc).val.snd‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hg0 : 0 ≤ ∑ k : Fin K, h * (c / 2) * ‖(u k.succ).val.fst.val.snd‖ ^ p.val :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg hh.le (by positivity)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hj : (1 / 2 : ℝ) * (∑ k : Fin K, ‖(u k.succ).val.snd - (u k.castSucc).val.snd‖ ^ 2) ≤ T * L := by
    have ht := hb.2
    rw [Finset.mul_sum]
    linarith only [ht, hg0]
  have hg : (c / 2) * (∑ k : Fin K, h * ‖(u k.succ).val.fst.val.snd‖ ^ p.val) ≤ T * L := by
    have ht := hb.2
    have he : (∑ k : Fin K, h * (c / 2) * ‖(u k.succ).val.fst.val.snd‖ ^ p.val) =
        (c / 2) * (∑ k : Fin K, h * ‖(u k.succ).val.fst.val.snd‖ ^ p.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [he] at ht
    linarith only [ht, hj0]
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have ht := hb.1 j
    linarith only [ht]
  · linarith only [hj]
  · have ht : (∑ k : Fin K, h * ‖(u k.succ).val.fst.val.snd‖ ^ p.val) ≤ (2 * T * L) / c := by
      apply (le_div_iff₀ hc).2
      nlinarith only [hg]
    convert ht using 1
    ring

/-- Uniform finite-chain budgets and the exact affine-gap limit for the same
family of graph knots on every mesh. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_graph_mesh_energy_and_gap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    (c M Q : ℝ) (hc : 0 < c) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (u : (m : ℕ) → Fin ((m + 1) + 1) → PParabolic.MixedGraph p hD)
    (u0 : ∀ m, u m 0 = 0)
    (B q : (m : ℕ) → Fin (m + 1) → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (heq : ∀ m k, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1))⁻¹ *
      inner ℝ ((u m k.succ).val.snd - (u m k.castSucc).val.snd) (u m k.succ).val.snd +
        B m k (u m k.succ) = q m k (u m k.succ))
    (hcoerc : ∀ m k, c * ‖(u m k.succ).val.fst.val.snd‖ ^ p.val - M ≤ B m k (u m k.succ))
    (hforce : ∀ m k, q m k (u m k.succ) ≤ Q * ‖(u m k.succ).val.fst.val.snd‖) :
    let L := M + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * Q ^ p.conjugate
    (∀ m j, ‖(u m j).val.snd‖ ^ 2 ≤ 2 * (b - a) * L) ∧
    (∀ m, (∑ k : Fin (m + 1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2)
      ≤ 2 * (b - a) * L) ∧
    (∀ m, (∑ k : Fin (m + 1), PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1) *
      ‖(u m k.succ).val.fst.val.snd‖ ^ p.val) ≤ (2 / c) * (b - a) * L) ∧
    (∀ m, (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab
          (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ 2
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1) / 3 *
          ∑ k : Fin (m + 1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2) ∧
    Tendsto (fun m => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      ‖PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.succ_pos m) (fun k => (u m k).val.snd)
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab
          (Nat.succ_pos m) (fun k => (u m k.succ).val.snd) t‖ ^ 2
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop (𝓝 0) := by
  dsimp only
  let L := M + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * Q ^ p.conjugate
  have hb (m : ℕ) := Wiener.Resolutivity.Dirichlet.source_graph_separate_energy_budgets p hD c
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (m + 1)) M Q (b - a) hc
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab (Nat.succ_pos m)) hM hQ
    (by rw [mul_comm, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_mul_count (Nat.succ_pos m)])
    (u m) (u0 m) (B m) (q m) (heq m) (hcoerc m) (hforce m)
  have hJ : ∀ m, (∑ k : Fin (m + 1), ‖(u m k.succ).val.snd - (u m k.castSucc).val.snd‖ ^ 2)
      ≤ 2 * (b - a) * L := fun m => (hb m).2.1
  have hg := Wiener.Resolutivity.Dirichlet.discrete_affine_gap_identity_and_limit a b hab (fun m k => (u m k).val.snd)
    (2 * (b - a) * L) hJ
  exact ⟨fun m => (hb m).1, hJ, fun m => (hb m).2.2, hg.1, hg.2⟩

/-- The three separate source budgets combine into the displayed energy sum. -/
private theorem source_graph_displayed_energy_sum {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {K : ℕ} (c h M Q T : ℝ)
    (hc : 0 < c) (hh : 0 < h) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hT : (K : ℝ) * h ≤ T) (u : Fin (K + 1) → PParabolic.MixedGraph p hD)
    (u0 : u 0 = 0) (B q : Fin K → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (heq : ∀ k, h⁻¹ * inner ℝ ((u k.succ).val.snd - (u k.castSucc).val.snd)
      (u k.succ).val.snd + B k (u k.succ) = q k (u k.succ))
    (hcoerc : ∀ k, c * ‖(u k.succ).val.fst.val.snd‖ ^ p.val - M ≤ B k (u k.succ))
    (hforce : ∀ k, q k (u k.succ) ≤ Q * ‖(u k.succ).val.fst.val.snd‖) :
    let L := M + ((p.val * (c / 2)) ^ (-p.conjugate / p.val) / p.conjugate) * Q ^ p.conjugate
    ∀ j, ‖(u j).val.snd‖ ^ 2 +
      (∑ k : Fin K, ‖(u k.succ).val.snd - (u k.castSucc).val.snd‖ ^ 2) +
      (∑ k : Fin K, h * ‖(u k.succ).val.fst.val.snd‖ ^ p.val) ≤
      4 * T * L + (2 / c) * T * L := by
  dsimp only
  have hb := source_graph_separate_energy_budgets p hD c h M Q T hc hh hM hQ hT u u0 B q heq hcoerc hforce
  intro j
  have hj := hb.1 j
  have hk := hb.2.1
  have hg := hb.2.2
  linarith only [hj, hk, hg]

/-- The gradient projection of the literal mixed graph. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphGradientMap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    PParabolic.MixedGraph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (WithLp.sndL p.q ℝ _ _).comp ((PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL.comp
    ((WithLp.fstL 1 ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) (PParabolic.FunctionSpaces.ValueLp D)).comp
      (PParabolic.MixedGraph p hD).subtypeL))

/-- The literal shifted p-flux functional on the source graph. The input g
is the Lp class of the lift's spatial gradient. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.MixedGraph p hD) : StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  (PParabolic.Existence.Internal.Replacement.lpShiftedFlux p g (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphGradientMap p hD v)).comp
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphGradientMap p hD)

/-- The functional acts by the exact source shifted-flux integral. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux_apply {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v z : PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD g v z =
      ∫ x, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (g x) (v.val.fst.val.snd x))
        (z.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  change PParabolic.Existence.Internal.Replacement.lpShiftedFlux p g (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphGradientMap p hD v)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphGradientMap p hD z) = _
  rw [PParabolic.Existence.Internal.Replacement.lpShiftedFlux_apply]
  rfl

/-- The mixed graph norm dominates the gradient component. -/
private theorem sourceGraphGradientMap_norm_le {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (v : PParabolic.MixedGraph p hD) :
    ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphGradientMap p hD v‖ ≤ ‖v‖ := by
  change ‖v.val.fst.val.snd‖ ≤ ‖v‖
  have hgrad : ‖v.val.fst.val.snd‖ ≤ ‖v.val.fst‖ := WithLp.norm_snd_le _ v.val.fst.val
  rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm]
  linarith only [hgrad, norm_nonneg v.val.snd]

/-- Source shifted-flux growth on the original graph, for every p > 1. -/
private theorem sourceGraphShiftedFlux_action_growth {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v z : PParabolic.MixedGraph p hD) :
    |PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD g v z| ≤
      2 * (‖g‖ + ‖v.val.fst.val.snd‖) ^ (p.val - 1) * ‖z.val.fst.val.snd‖ := by
  let G := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphGradientMap p hD
  let R := (‖g‖ + ‖G v‖) ^ (p.val - 1)
  have h1 : ‖g + G v‖ ^ (p.val - 1) ≤ R :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (sub_nonneg.mpr p.one_lt.le)
  have h2 : ‖g‖ ^ (p.val - 1) ≤ R :=
    Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
      (sub_nonneg.mpr p.one_lt.le)
  have h := PParabolic.Existence.Internal.Replacement.abs_lpShiftedFlux_apply_le p g (G v) (G z)
  change |PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD g v z| ≤ _ at h
  have hsum : ‖g + G v‖ ^ (p.val - 1) + ‖g‖ ^ (p.val - 1) ≤ 2 * R := by linarith only [h1, h2]
  exact h.trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))

private theorem dual_norm_of_component_bound {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : V →L[ℝ] W) (f : StrongDual ℝ V) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ v, ‖G v‖ ≤ ‖v‖) (hf : ∀ v, |f v| ≤ C * ‖G v‖) : ‖f‖ ≤ C := by
  apply f.opNorm_le_bound hC
  intro v
  rw [Real.norm_eq_abs]
  exact (hf v).trans (mul_le_mul_of_nonneg_left (hG v) hC)

private theorem sourceGraphShiftedFlux_dual_growth {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.MixedGraph p hD) :
    ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD g v‖ ≤
      2 * (‖g‖ + ‖v.val.fst.val.snd‖) ^ (p.val - 1) := by
  let C := 2 * (‖g‖ + ‖v.val.fst.val.snd‖) ^ (p.val - 1)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  exact @dual_norm_of_component_bound (PParabolic.MixedGraph p hD)
    (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance inferInstance
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphGradientMap p hD) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD g v) C hC
    (sourceGraphGradientMap_norm_le p hD) (sourceGraphShiftedFlux_action_growth p hD g v)

/-- The actual shifted operator on the step path has the uniform dual-power
bound implied by its fixed lift-gradient bound. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux_average_power {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    {K : ℕ} (hK : 0 < K) (u : Fin K → PParabolic.MixedGraph p hD)
    (g : PParabolic.FunctionSpaces.Evolution.Time a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (G : ℝ) (hG : 0 ≤ G) (hg : ∀ t, ‖g t‖ ≤ G) :
    (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hab hK
      (fun s => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g s)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab hK u s)) t‖ ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K *
        ((2 : ℝ) ^ p.conjugate * (2 : ℝ) ^ (p.val - 1) *
          ((K : ℝ) * G ^ p.val + ∑ k : Fin K, ‖(u k).val.fst.val.snd‖ ^ p.val)) := by
  have hbound (k : Fin K) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g t) (u k)‖ ≤
        2 * (G + ‖(u k).val.fst.val.snd‖) ^ (p.val - 1) := by
    have hs := Wiener.Resolutivity.Dirichlet.sourceGraphShiftedFlux_dual_growth p hD (g t) (u k)
    have hp : (‖g t‖ + ‖(u k).val.fst.val.snd‖) ^ (p.val - 1) ≤
        (G + ‖(u k).val.fst.val.snd‖) ^ (p.val - 1) :=
      Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (add_le_add_left (hg t) _) (sub_nonneg.mpr p.one_lt.le)
    exact hs.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.average_operator_of_step_profile a b hab hK u (fun t v => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g t) v)]
  exact Wiener.Resolutivity.Dirichlet.cell_average_growth_profile_power p a b hab hK
    (fun k t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD (g t) (u k)) 2 G
    (fun k => ‖(u k).val.fst.val.snd‖) (by norm_num) hG (fun _ => norm_nonneg _) hbound

/-- The source coercivity constants work for the literal graph operator in
all dimensions n >= 1 and all p > 1. -/
private theorem sourceGraphShiftedFlux_coercive {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
        (v : PParabolic.MixedGraph p hD),
        c * ‖v.val.fst.val.snd‖ ^ p.val - C * ‖g‖ ^ p.val ≤
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphShiftedFlux p hD g v v := by
  obtain ⟨c, C, hc, hC, hflux⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_shifted_flux p
  refine ⟨c, C, hc, hC, fun g v => ?_⟩
  let z := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceGraphGradientMap p hD v
  change c * ‖z‖ ^ p.val - C * ‖g‖ ^ p.val ≤
    PParabolic.Existence.Internal.Replacement.lpShiftedFlux p g z z
  rw [PParabolic.Existence.Internal.Replacement.lpShiftedFlux_apply,
    ← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp p z,
    ← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp p g, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub]
  · apply integral_mono
      (((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp z)).const_mul c).sub
        ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp g)).const_mul C))
      (PParabolic.Equation.Internal.Replacement.integrable_shiftedFlux_inner p (Lp.memLp g) (Lp.memLp z) (Lp.memLp z))
    intro x
    simpa only [Pi.sub_apply, PParabolic.Equation.Internal.Replacement.shiftedFlux] using (hflux n hn (g x) (z x) 0).2.2.1
  · exact (PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp z)).const_mul c
  · exact (PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp g)).const_mul C

/-- A uniform lower bound on a dual action survives the literal cell average. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.uniformTimeAverage_dual_action_lower {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : ℝ) (hab : a < b) {K : ℕ} (hK : 0 < K)
    (F : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hF : Integrable F (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (v : V) (L : ℝ) (hL : ∀ t, L ≤ F t v) (k : Fin K) :
    L ≤ PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hK F k v := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hK k.succ)
  let _ : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    infer_instance
  have hi : Integrable F μ := hF.mono_measure Measure.restrict_le_self
  have heval : Integrable (fun t => F t v) μ :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hi
  have hm : μ.real Set.univ = PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ _ _
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hab hK k).le,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]
  have hpos := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hK
  have hh := integral_mono (integrable_const L) heval hL
  rw [integral_const, smul_eq_mul, hm] at hh
  have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hpos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hh'
  change L ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b K)⁻¹ * (∫ t, F t ∂μ) v
  rw [ContinuousLinearMap.integral_apply hi]
  exact hh'

end Wiener.Resolutivity.Dirichlet
