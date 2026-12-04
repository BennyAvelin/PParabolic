/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.IntrinsicGeometry
public import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Analysis.Euclidean
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import PParabolic.Supersolutions.Properties


public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.Sufficiency Set
open scoped Topology

/-- The local graph relation in rotated coordinates. Its binders match the
`hgraph` argument of `lipschitz_graph_regular_degenerate` and
`lipschitz_graph_regular_singular`. -/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation {n : ℕ} (hn : 2 ≤ n) (Θ : Set (PParabolic.Space n × ℝ))
    (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n) (ρ T : ℝ) (f : PParabolic.Space (n - 1) → ℝ → ℝ) : Prop :=
  ∀ (x : PParabolic.Space n) (t : ℝ), PParabolic.spatialLength x < ρ → |t| < T →
    ((O x, t) ∈ Θ ↔ f (fun i => x (Fin.castLE (Nat.sub_le n 1) i)) t <
      x ⟨n - 1, Nat.sub_lt (by omega) (by norm_num)⟩)

/-- The modulus relation with the argument type used by the Lipschitz-graph
regularity theorems. -/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.lipschitzGraphModulus {n : ℕ} (ρ T M γ : ℝ)
    (f : PParabolic.Space (n - 1) → ℝ → ℝ) : Prop :=
  ∀ x' y' : PParabolic.Space (n - 1), ∀ t τ : ℝ,
    PParabolic.spatialLength x' < ρ → PParabolic.spatialLength y' < ρ → |t| < T → |τ| < T →
      |f x' t - f y' τ| ≤ M * (PParabolic.spatialLength (x' - y') + |t - τ| ^ γ)

/-- The graph package is exactly the local set equality in rotated coordinates.
-/
private theorem lipschitz_graph_representation_spec {n : ℕ} (hn : 2 ≤ n)
    (Θ : Set (PParabolic.Space n × ℝ)) (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n) (ρ T : ℝ)
    (f : PParabolic.Space (n - 1) → ℝ → ℝ) :
    PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn Θ O ρ T f ↔
      {z : PParabolic.Space n × ℝ | PParabolic.spatialLength z.1 < ρ ∧ |z.2| < T ∧ (O z.1, z.2) ∈ Θ} =
      {z : PParabolic.Space n × ℝ | PParabolic.spatialLength z.1 < ρ ∧ |z.2| < T ∧
        f (fun i => z.1 (Fin.castLE (Nat.sub_le n 1) i)) z.2 <
          z.1 ⟨n - 1, Nat.sub_lt (by omega) (by norm_num)⟩} := by
  constructor
  · intro h
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, ht, hz⟩
      exact ⟨hx, ht, (h z.1 z.2 hx ht).mp hz⟩
    · rintro ⟨hx, ht, hz⟩
      exact ⟨hx, ht, (h z.1 z.2 hx ht).mpr hz⟩
  · intro h x t hx ht
    have hz := congrArg (fun s : Set (PParabolic.Space n × ℝ) => (x, t) ∈ s) h
    have hiff := Iff.of_eq hz
    simpa only [Set.mem_ofPred_eq, hx, ht, true_and] using hiff

/-- The modulus package records normalization and the stated `Lip(1,γ)` bound.
-/
private theorem lipschitz_graph_modulus_spec {n : ℕ} (ρ T M γ : ℝ)
    (f : PParabolic.Space (n - 1) → ℝ → ℝ) :
    (f 0 0 = 0 ∧ PParabolic.Examples.Internal.Examples.lipschitzGraphModulus ρ T M γ f) ↔
      (f 0 0 = 0 ∧ ∀ x' y' : PParabolic.Space (n - 1), ∀ t τ : ℝ,
        PParabolic.spatialLength x' < ρ → PParabolic.spatialLength y' < ρ → |t| < T → |τ| < T →
          |f x' t - f y' τ| ≤ M * (PParabolic.spatialLength (x' - y') + |t - τ| ^ γ)) := by
  rfl

/-- The intrinsic graph displacement has the radius ratio stated in the manuscript.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_displacement_ratio {n : ℕ} (p : PParabolic.Exponent)
    (_hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      (2 < p.val ∧ p.val < n)) (M γ q : ℝ) (_hM : 0 ≤ M) (_hγ : 0 < γ)
    (j : ℕ) (_hj : 1 ≤ j) (hq : 0 < q) :
    M * (4 * PParabolic.intrinsicTime j) ^ γ / PParabolic.intrinsicRadius p j q hq =
      4 ^ γ * M * q ^ (-(p.val - 2) / p.val) *
        PParabolic.intrinsicTime j ^ (γ - 1 / p.val) := by
  have hs : 0 < PParabolic.intrinsicTime j := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hqbase : 0 < q ^ (p.val - 2) := Real.rpow_pos_of_pos hq _
  have hr : PParabolic.intrinsicRadius p j q hq =
      q ^ ((p.val - 2) / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val) := by
    rw [PParabolic.intrinsicRadius, Real.mul_rpow (le_of_lt hqbase) hs.le,
      ← Real.rpow_mul hq.le]
    congr 1; ring
  rw [hr]
  calc
    M * (4 * PParabolic.intrinsicTime j) ^ γ /
        (q ^ ((p.val - 2) / p.val) * PParabolic.intrinsicTime j ^ (1 / p.val)) =
        4 ^ γ * M * (q ^ ((p.val - 2) / p.val))⁻¹ *
          (PParabolic.intrinsicTime j ^ γ / PParabolic.intrinsicTime j ^ (1 / p.val)) := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hs.le]
            ring
    _ = 4 ^ γ * M * q ^ (-(p.val - 2) / p.val) *
          PParabolic.intrinsicTime j ^ (γ - 1 / p.val) := by
            rw [← Real.rpow_neg hq.le ((p.val - 2) / p.val),
              ← Real.rpow_sub hs]
            congr 2; ring

/-- The `p`-root map is Hölder continuous with exponent `1/p`.
-/
private theorem critical_root_holder (p : ℝ) (hp : 1 < p) (t τ : ℝ) :
    abs ((|t| ^ (1 / p)) - (|τ| ^ (1 / p))) ≤ |t - τ| ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hα : 0 < 1 / p := one_div_pos.mpr hp0
  have hα1 : 1 / p ≤ 1 := by
    rw [one_div]
    exact (inv_le_one₀ hp0).2 (by linarith [hp])
  have hrev := abs_abs_sub_abs_le_abs_sub t τ
  rcases le_total |t| |τ| with hab | hba
  · have hd : 0 ≤ |τ| - |t| := sub_nonneg.mpr hab
    have hd' : |τ| - |t| ≤ |t - τ| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hrev
      linarith
    have hpow := Real.rpow_add_le_add_rpow (abs_nonneg t) hd hα.le hα1
    have hsum : |τ| = |t| + (|τ| - |t|) := by ring
    have hpow' : |τ| ^ (1 / p) ≤ |t| ^ (1 / p) +
        (|τ| - |t|) ^ (1 / p) := by
      have heq : |t| + (|τ| - |t|) = |τ| := by ring
      calc
        |τ| ^ (1 / p) = (|t| + (|τ| - |t|)) ^ (1 / p) := by rw [heq]
        _ ≤ _ := hpow
    have hmono := Real.rpow_le_rpow (abs_nonneg t) hab hα.le
    calc
      abs ((|t| ^ (1 / p)) - (|τ| ^ (1 / p))) =
          |τ| ^ (1 / p) - |t| ^ (1 / p) := by
            rw [abs_of_nonpos (sub_nonpos.mpr hmono)]
            ring
      _ ≤ (|τ| - |t|) ^ (1 / p) := by linarith [hpow']
      _ ≤ |t - τ| ^ (1 / p) := Real.rpow_le_rpow hd hd' hα.le
  · have hd : 0 ≤ |t| - |τ| := sub_nonneg.mpr hba
    have hd' : |t| - |τ| ≤ |t - τ| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hrev
      linarith
    have hpow := Real.rpow_add_le_add_rpow (abs_nonneg τ) hd hα.le hα1
    have hsum : |t| = |τ| + (|t| - |τ|) := by ring
    have hpow' : |t| ^ (1 / p) ≤ |τ| ^ (1 / p) +
        (|t| - |τ|) ^ (1 / p) := by
      have heq : |τ| + (|t| - |τ|) = |t| := by ring
      calc
        |t| ^ (1 / p) = (|τ| + (|t| - |τ|)) ^ (1 / p) := by rw [heq]
        _ ≤ _ := hpow
    have hmono := Real.rpow_le_rpow (abs_nonneg τ) hba hα.le
    calc
      abs ((|t| ^ (1 / p)) - (|τ| ^ (1 / p))) =
          |t| ^ (1 / p) - |τ| ^ (1 / p) := by
            rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
      _ ≤ (|t| - |τ|) ^ (1 / p) := by linarith [hpow']
      _ ≤ |t - τ| ^ (1 / p) := Real.rpow_le_rpow hd hd' hα.le

/-- The defining graph of the critical example has the required intrinsic modulus.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.critical_graph_lipschitz_check {n : ℕ}
    (p : ℝ) (hp : 1 < p) (M : ℝ) (hM : 0 < M) :
    let f : PParabolic.Space (n - 1) → ℝ → ℝ := fun _ t => -M * |t| ^ (1 / p)
    f 0 0 = 0 ∧ 0 < 1 / p ∧ 1 / p ≤ 1 ∧
      PParabolic.Examples.Internal.Examples.lipschitzGraphModulus 1 1 M (1 / p) f := by
  dsimp only
  have hp0 : 0 < p := by linarith
  have hα : 0 < 1 / p := one_div_pos.mpr hp0
  have hzeroPow : |(0 : ℝ)| ^ (1 / p) = 0 := by
    rw [abs_zero, Real.zero_rpow hα.ne']
  refine ⟨?_, hα, ?_, ?_⟩
  · rw [hzeroPow, mul_zero]
  · rw [one_div]
    exact (inv_le_one₀ hp0).2 (by linarith [hp])
  · intro x' y' t τ hx hy ht hτ
    dsimp
    have hroot := Wiener.Examples.critical_root_holder p hp t τ
    have hscale : abs ((-M * |t| ^ (1 / p)) - (-M * |τ| ^ (1 / p))) =
        M * abs ((|t| ^ (1 / p)) - (|τ| ^ (1 / p))) := by
      rw [show (-M * |t| ^ (1 / p)) - (-M * |τ| ^ (1 / p)) =
        (-M) * ((|t| ^ (1 / p)) - (|τ| ^ (1 / p))) by ring,
        abs_mul, abs_neg, abs_of_pos hM]
    rw [hscale]
    have hspace : 0 ≤ PParabolic.spatialLength (x' - y') := Real.sqrt_nonneg _
    calc
      M * abs ((|t| ^ (1 / p)) - (|τ| ^ (1 / p))) ≤ M * |t - τ| ^ (1 / p) :=
        mul_le_mul_of_nonneg_left hroot hM.le
      _ ≤ M * (PParabolic.spatialLength (x' - y') + |t - τ| ^ (1 / p)) := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hspace) hM.le

/-- A graph satisfying the modulus lies above the lower bound on a past time band.
-/
private theorem lipschitz_graph_lower_bound {n : ℕ} (ρ T M γ s : ℝ)
    (f : PParabolic.Space (n - 1) → ℝ → ℝ) (p : PParabolic.Exponent)
    (hs : 0 < s) (h4sT : 4 * s < T) (hρ : 0 < ρ)
    (hf0 : f 0 0 = 0) (hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus ρ T M γ f)
    (hM : 0 ≤ M) (hγ : 1 / p.val ≤ γ) (_hγ1 : γ ≤ 1) :
    ∀ x' : PParabolic.Space (n - 1), PParabolic.spatialLength x' < ρ →
      ∀ t : ℝ, t ∈ Icc (-4 * s) (-2 * s) →
        f x' t ≥ -M * PParabolic.spatialLength x' - M * (4 * s) ^ γ := by
  intro x' hx' t ht
  have htlo : -4 * s ≤ t := ht.1
  have hthi : t ≤ -2 * s := ht.2
  have ht_abs : |t| ≤ 4 * s := by
    rw [abs_of_nonpos (by nlinarith : t ≤ 0)]
    linarith
  have htT : |t| < T := lt_of_le_of_lt ht_abs h4sT
  have hlen0 : PParabolic.spatialLength (0 : PParabolic.Space (n - 1)) = 0 := by simp [PParabolic.spatialLength]
  have hzero : PParabolic.spatialLength (0 : PParabolic.Space (n - 1)) < ρ := hlen0 ▸ hρ
  have hT : 0 < T := by nlinarith
  have hbound := hmod x' 0 t 0 hx' hzero htT (by simpa using hT)
  have hγpos : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr p.pos) hγ
  have hpow : |t| ^ γ ≤ (4 * s) ^ γ := Real.rpow_le_rpow (abs_nonneg t) ht_abs hγpos.le
  have habs : |f x' t| ≤ M * (PParabolic.spatialLength x' + |t| ^ γ) := by
    simpa [hf0] using hbound
  have hfl : -(M * (PParabolic.spatialLength x' + |t| ^ γ)) ≤ f x' t := neg_le_of_abs_le habs
  have hdisp : M * (PParabolic.spatialLength x' + |t| ^ γ) ≤
      M * PParabolic.spatialLength x' + M * (4 * s) ^ γ := by
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hpow)]
  nlinarith


/-- Last spatial coordinate, using the same index convention as the coordinate decomposition.
-/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.graphLastCoordinate {n : ℕ} (hn : 2 ≤ n) (x : PParabolic.Space n) : ℝ :=
  x ⟨n - 1, Nat.sub_lt (by omega) (by norm_num)⟩

/-- The first `n-1` coordinates in the graph-coordinate convention.
-/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.graphSlice {n : ℕ} (_hn : 2 ≤ n) (x : PParabolic.Space n) : PParabolic.Space (n - 1) :=
  fun i => x (Fin.castLE (Nat.sub_le n 1) i)

/-- An open Euclidean ball with an arbitrary center in the coordinate space.
-/
@[expose] def _root_.PParabolic.Examples.euclideanBallAt {n : ℕ} (y : PParabolic.Space n) (r : ℝ) : Set (PParabolic.Space n) :=
  {x | PParabolic.spatialLength (x - y) < r}

@[expose] def _root_.PParabolic.Examples.Internal.Examples.graphLastUnit {n : ℕ} (hn : 2 ≤ n) : PParabolic.Space n :=
  PParabolic.HilbertVec.toVec (PiLp.single (β := fun _ : Fin n => ℝ) 2
    ⟨n - 1, Nat.sub_lt (by omega) (by norm_num)⟩ (1 : ℝ))

private theorem graphLastUnit_length {n : ℕ} (hn : 2 ≤ n) :
    PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.graphLastUnit hn) = 1 := by
  rw [PParabolic.Analysis.spatialLength_eq_norm]
  change ‖PiLp.single (β := fun _ : Fin n => ℝ) 2
    ⟨n - 1, Nat.sub_lt (by omega) (by norm_num)⟩ (1 : ℝ)‖ = 1
  rw [PiLp.norm_single]
  norm_num

private theorem graphLastUnit_last {n : ℕ} (hn : 2 ≤ n) :
    PParabolic.Examples.Internal.Examples.graphLastUnit hn ⟨n - 1, Nat.sub_lt (by omega) (by norm_num)⟩ = 1 := by
  simp [PParabolic.Examples.Internal.Examples.graphLastUnit]

private theorem graphLastUnit_slice_zero {n : ℕ} (hn : 2 ≤ n) :
    PParabolic.Examples.Internal.Examples.graphSlice hn (PParabolic.Examples.Internal.Examples.graphLastUnit hn) = 0 := by
  funext i
  have hne : Fin.castLE (Nat.sub_le n 1) i ≠
      (⟨n - 1, Nat.sub_lt (by omega) (by norm_num)⟩ : Fin n) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castLE] at hv
    omega
  simp [PParabolic.Examples.Internal.Examples.graphSlice, PParabolic.Examples.Internal.Examples.graphLastUnit, hne]

private theorem spatialLength_add_le {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x + y) ≤ PParabolic.spatialLength x + PParabolic.spatialLength y := by
  calc
    PParabolic.spatialLength (x + y) = ‖PParabolic.HilbertVec.ofVecL n (x + y)‖ := by
      rw [PParabolic.HilbertVec.ofVecL_apply, PParabolic.Analysis.spatialLength_eq_norm]
    _ = ‖PParabolic.HilbertVec.ofVecL n x + PParabolic.HilbertVec.ofVecL n y‖ := by rw [map_add]
    _ ≤ _ := by
      simpa only [PParabolic.HilbertVec.ofVecL_apply, PParabolic.Analysis.spatialLength_eq_norm] using
        (norm_add_le (PParabolic.HilbertVec.ofVecL n x) (PParabolic.HilbertVec.ofVecL n y))

private theorem spatialLength_smul {n : ℕ} (c : ℝ) (x : PParabolic.Space n) :
    PParabolic.spatialLength (c • x) = |c| * PParabolic.spatialLength x := by
  exact PParabolic.Analysis.spatialLength_smul c x


private theorem abs_coordinate_le_spatialLength {n : ℕ} (x : PParabolic.Space n) (i : Fin n) :
    |x i| ≤ PParabolic.spatialLength x := by
  have hsum : (x i) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  calc
    |x i| = Real.sqrt ((x i) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (∑ j : Fin n, (x j) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = PParabolic.spatialLength x := rfl

private theorem spatialLength_graphSlice_le {n : ℕ} (hn : 2 ≤ n) (x : PParabolic.Space n) :
    PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.graphSlice hn x) ≤ PParabolic.spatialLength x := by
  let e : Fin (n - 1) → Fin n := Fin.castLE (Nat.sub_le n 1)
  have he : Function.Injective e := Fin.castLE_injective (Nat.sub_le n 1)
  have himage : (Finset.univ.image e).sum (fun i => (x i) ^ 2) =
      ∑ i : Fin (n - 1), (x (e i)) ^ 2 := by
    exact Finset.sum_image (s := Finset.univ) (fun a _ b _ hab => he hab)
  have hsum : (∑ i : Fin (n - 1), (x (e i)) ^ 2) ≤
      ∑ i : Fin n, (x i) ^ 2 := by
    rw [← himage]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sq_nonneg (x i))
  have hsqrt := Real.sqrt_le_sqrt hsum
  simpa only [PParabolic.Examples.Internal.Examples.graphSlice, e, PParabolic.spatialLength] using hsqrt

private theorem closure_euclideanBallAt_distance {n : ℕ} (y : PParabolic.Space n) (r : ℝ) :
    closure (PParabolic.Examples.euclideanBallAt y r) ⊆ {x | PParabolic.spatialLength (x - y) ≤ r} := by
  have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x - y)) := by
    have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
        (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact hlen.comp (continuous_id.sub continuous_const)
  apply closure_minimal
  · intro x hx
    change PParabolic.spatialLength (x - y) < r at hx
    exact hx.le
  · exact isClosed_le hcont continuous_const

/-- Geometry of the rotated Lipschitz test ball, including its coordinate cone bound.
-/
private theorem lipschitz_ball_geometry {n : ℕ} (hn : 2 ≤ n) (M r : ℝ)
    (hM : 0 ≤ M) (hr : 0 < r) (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n)
    (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x) :
    let σ : ℝ := 1 / (8 * (1 + M))
    let y : PParabolic.Space n := (-(r / 2)) • O (PParabolic.Examples.Internal.Examples.graphLastUnit hn)
    PParabolic.spatialLength y + σ * r = (1 / 2 + σ) * r ∧
    (1 / 2 + σ) * r < r ∧
    closure (PParabolic.Examples.euclideanBallAt y (σ * r)) ⊆ PParabolic.euclideanBall r ∧
    ∀ x ∈ closure (PParabolic.Examples.euclideanBallAt y (σ * r)),
      PParabolic.Examples.Internal.Examples.graphLastCoordinate hn (O.symm x) +
        M * PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.graphSlice hn (O.symm x)) ≤
          -(r / 2) + (1 + M) * σ * r ∧
      -(r / 2) + (1 + M) * σ * r = -(3 * r / 8) := by
  dsimp only
  let σ : ℝ := 1 / (8 * (1 + M))
  let e : PParabolic.Space n := PParabolic.Examples.Internal.Examples.graphLastUnit hn
  let y : PParabolic.Space n := (-(r / 2)) • O e
  have he : PParabolic.spatialLength e = 1 := graphLastUnit_length hn
  have hcenter : PParabolic.spatialLength y = r / 2 := by
    calc
      PParabolic.spatialLength y = PParabolic.spatialLength (O ((-(r / 2)) • e)) := by
        dsimp [y]
        rw [← O.map_smul]
      _ = PParabolic.spatialLength ((-(r / 2)) • e) := hO _
      _ = |-(r / 2)| * PParabolic.spatialLength e := PParabolic.Analysis.spatialLength_smul _ _
      _ = r / 2 := by rw [he, abs_of_nonpos (by linarith : -(r / 2) ≤ 0)]; ring
  have hσpos : 0 < σ := by dsimp [σ]; positivity
  have hσle : σ ≤ 1 / 8 := by
    dsimp [σ]
    apply one_div_le_one_div_of_le
    · norm_num
    · nlinarith
  have houter : (1 / 2 + σ) < 1 := by nlinarith
  have hsumSigma : (1 + M) * σ = 1 / 8 := by
    dsimp [σ]
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcenter]
    ring
  · have hsmall := mul_lt_mul_of_pos_right houter hr
    nlinarith
  · intro x hx
    have hdist := closure_euclideanBallAt_distance y (σ * r) hx
    have htriangle : PParabolic.spatialLength x ≤ PParabolic.spatialLength y + PParabolic.spatialLength (x - y) := by
      calc
        PParabolic.spatialLength x = PParabolic.spatialLength (y + (x - y)) := by congr 1; abel
        _ ≤ PParabolic.spatialLength y + PParabolic.spatialLength (x - y) := spatialLength_add_le y (x - y)
    have hdist' : PParabolic.spatialLength (x - y) ≤ σ * r := hdist
    have hbound : PParabolic.spatialLength x ≤ (1 / 2 + σ) * r := by
      calc
        PParabolic.spatialLength x ≤ PParabolic.spatialLength y + PParabolic.spatialLength (x - y) := htriangle
        _ ≤ r / 2 + σ * r := add_le_add hcenter.le hdist'
        _ = (1 / 2 + σ) * r := by ring
    have hsmall := mul_lt_mul_of_pos_right houter hr
    exact lt_of_le_of_lt hbound (by nlinarith)
  · intro x hx
    have hdist := closure_euclideanBallAt_distance y (σ * r) hx
    let z : PParabolic.Space n := O.symm x
    let c : PParabolic.Space n := (-(r / 2)) • e
    have hy : O c = y := by
      dsimp [c, y]
      exact O.map_smul _ _
    have hrot : PParabolic.spatialLength (z - c) = PParabolic.spatialLength (x - y) := by
      calc
        PParabolic.spatialLength (z - c) = PParabolic.spatialLength (O (z - c)) := (hO (z - c)).symm
        _ = PParabolic.spatialLength (x - y) := by simp [z, hy]
    have hdistz : PParabolic.spatialLength (z - c) ≤ σ * r := by rw [hrot]; exact hdist
    have hcslice : PParabolic.Examples.Internal.Examples.graphSlice hn c = 0 := by
      change PParabolic.Examples.Internal.Examples.graphSlice hn ((-(r / 2)) • e) = 0
      have hmap : PParabolic.Examples.Internal.Examples.graphSlice hn ((-(r / 2)) • e) =
          (-(r / 2)) • PParabolic.Examples.Internal.Examples.graphSlice hn e := by
        funext i
        simp [PParabolic.Examples.Internal.Examples.graphSlice]
      rw [hmap, graphLastUnit_slice_zero]
      simp
    have hzslice : PParabolic.Examples.Internal.Examples.graphSlice hn z = PParabolic.Examples.Internal.Examples.graphSlice hn (z - c) := by
      have hsub : PParabolic.Examples.Internal.Examples.graphSlice hn (z - c) = PParabolic.Examples.Internal.Examples.graphSlice hn z - PParabolic.Examples.Internal.Examples.graphSlice hn c := by
        funext i
        simp [PParabolic.Examples.Internal.Examples.graphSlice]
      rw [hsub, hcslice, sub_zero]
    have hzlast : PParabolic.Examples.Internal.Examples.graphLastCoordinate hn (z - c) =
        PParabolic.Examples.Internal.Examples.graphLastCoordinate hn z + r / 2 := by
      simp [PParabolic.Examples.Internal.Examples.graphLastCoordinate, c, e, graphLastUnit_last]
    have hcoord : PParabolic.Examples.Internal.Examples.graphLastCoordinate hn z + r / 2 ≤ σ * r := by
      have hcoordRaw := abs_coordinate_le_spatialLength (z - c)
        ⟨n - 1, Nat.sub_lt (by omega) (by norm_num)⟩
      have hcoord' : |PParabolic.Examples.Internal.Examples.graphLastCoordinate hn (z - c)| ≤ PParabolic.spatialLength (z - c) := by
        simpa only [PParabolic.Examples.Internal.Examples.graphLastCoordinate] using hcoordRaw
      rw [hzlast] at hcoord'
      exact (le_trans (le_abs_self _) (le_trans hcoord' hdistz))
    have hslice : PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.graphSlice hn z) ≤ σ * r := by
      rw [hzslice]
      exact (spatialLength_graphSlice_le hn (z - c)).trans hdistz
    have hcone : PParabolic.Examples.Internal.Examples.graphLastCoordinate hn z + M * PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.graphSlice hn z) ≤
        -(r / 2) + (1 + M) * σ * r := by
      have hM' := mul_le_mul_of_nonneg_left hslice hM
      nlinarith
    have hconstant : -(r / 2) + (1 + M) * σ * r = -(3 * r / 8) := by
      rw [show (1 + M) * σ = 1 / 8 by exact hsumSigma]
      ring
    have hcone' : PParabolic.Examples.Internal.Examples.graphLastCoordinate hn (O.symm x) +
        M * PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.graphSlice hn (O.symm x)) ≤
          -(r / 2) + (1 + M) * (1 / (8 * (1 + M))) * r := by
      simpa [z, σ] using hcone
    exact ⟨hcone', hconstant⟩


/-- The rotated closed test ball times the intrinsic past band lies in the compact
complement test set when the graph displacement is at most one quarter of its radius.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.lipschitz_graph_conductor {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
      (2 < p.val ∧ p.val < n))
    (data : PParabolic.IntrinsicData n p) (O : PParabolic.Space n ≃ₗ[ℝ] PParabolic.Space n)
    (hO : ∀ x, PParabolic.spatialLength (O x) = PParabolic.spatialLength x)
    (ρ duration M γ : ℝ) (hρ : 0 < ρ) (_hDuration : 0 < duration)
    (hM : 0 ≤ M) (hγ : 1 / p.val ≤ γ) (_hγ1 : γ ≤ 1)
    (f : PParabolic.Space (n - 1) → ℝ → ℝ) (hf0 : f 0 0 = 0)
    (hmod : PParabolic.Examples.Internal.Examples.lipschitzGraphModulus ρ duration M γ f)
    (hgraph : PParabolic.Examples.Internal.Examples.lipschitzGraphRepresentation hn data.theta O ρ duration f)
    (j : ℕ) (q : ℝ) (hq : 0 < q)
    (hrρ : PParabolic.intrinsicRadius p j q hq < ρ)
    (h4sDuration : 4 * PParabolic.intrinsicTime j < duration)
    (hdisplacement : M * (4 * PParabolic.intrinsicTime j) ^ γ ≤
      PParabolic.intrinsicRadius p j q hq / 4) :
    let σ : ℝ := 1 / (8 * (1 + M))
    let y : PParabolic.Space n := (-(PParabolic.intrinsicRadius p j q hq / 2)) • O (PParabolic.Examples.Internal.Examples.graphLastUnit hn)
    closure (PParabolic.Examples.euclideanBallAt y (σ * PParabolic.intrinsicRadius p j q hq)) ⊆
      PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq) ∧
    closure (PParabolic.Examples.euclideanBallAt y (σ * PParabolic.intrinsicRadius p j q hq)) ×ˢ
      Icc (-4 * PParabolic.intrinsicTime j) (-2 * PParabolic.intrinsicTime j) ⊆
        PParabolic.intrinsicTestSet data j q hq := by
  let r : ℝ := PParabolic.intrinsicRadius p j q hq
  let s : ℝ := PParabolic.intrinsicTime j
  let σ : ℝ := 1 / (8 * (1 + M))
  let y : PParabolic.Space n := (-(r / 2)) • O (PParabolic.Examples.Internal.Examples.graphLastUnit hn)
  have hr : 0 < r := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hs : 0 < s := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hgeom := Wiener.Examples.lipschitz_ball_geometry hn M r hM hr O hO
  have hsmallgraph : 0 < 1 / p.val := one_div_pos.mpr p.pos
  have hγpos : 0 < γ := lt_of_lt_of_le hsmallgraph hγ
  rcases hgeom with ⟨_, _, hball, hcone⟩
  refine ⟨?_, ?_⟩
  · simpa [r, σ, y] using hball
  · intro z hz
    rcases hz with ⟨hx, ht⟩
    have hxt : z.1 ∈ closure (PParabolic.Examples.euclideanBallAt y (σ * r)) := hx
    have hxBall : PParabolic.spatialLength z.1 < r := by
      exact (hball hx)
    have htlo : -4 * s ≤ z.2 := ht.1
    have hthi : z.2 ≤ -2 * s := ht.2
    have habs : |z.2| ≤ 4 * s := by
      rw [abs_of_nonpos (by nlinarith [hs] : z.2 ≤ 0)]
      linarith
    have htime : |z.2| < duration := lt_of_le_of_lt habs h4sDuration
    let w : PParabolic.Space n := O.symm z.1
    have hwlen : PParabolic.spatialLength w < ρ := by
      have hweq : PParabolic.spatialLength w = PParabolic.spatialLength z.1 := by
        calc
          PParabolic.spatialLength w = PParabolic.spatialLength (O w) := (hO w).symm
          _ = PParabolic.spatialLength z.1 := by simp [w]
      rw [hweq]
      exact lt_trans hxBall hrρ
    have hwSlice : PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.graphSlice hn w) < ρ :=
      lt_of_le_of_lt (Wiener.Examples.spatialLength_graphSlice_le hn w) hwlen
    have hcone' := hcone z.1 hxt
    have hgraphLower := Wiener.Examples.lipschitz_graph_lower_bound ρ duration M γ s f p hs
      h4sDuration hρ hf0 hmod hM hγ _hγ1 (PParabolic.Examples.Internal.Examples.graphSlice hn w) hwSlice z.2 ht
    have hbelow : PParabolic.Examples.Internal.Examples.graphLastCoordinate hn w < f (PParabolic.Examples.Internal.Examples.graphSlice hn w) z.2 := by
      have hgraphUpper :
          -M * PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.graphSlice hn w) - M * (4 * s) ^ γ ≤
            f (PParabolic.Examples.Internal.Examples.graphSlice hn w) z.2 := hgraphLower
      have hgap : PParabolic.Examples.Internal.Examples.graphLastCoordinate hn w +
          M * PParabolic.spatialLength (PParabolic.Examples.Internal.Examples.graphSlice hn w) ≤ -(3 * r / 8) := by
        exact hcone'.1.trans_eq hcone'.2
      have hquarter : M * (4 * s) ^ γ ≤ r / 4 := hdisplacement
      nlinarith
    have hgraphAt := hgraph w z.2 hwlen htime
    have hnotTheta : (z.1, z.2) ∉ data.theta := by
      intro hzTheta
      apply (not_lt_of_ge (le_of_lt hbelow))
      have hzTheta' : (O w, z.2) ∈ data.theta := by simpa [w] using hzTheta
      exact hgraphAt.mp hzTheta'
    change (z.1, z.2) ∈ data.thetaᶜ ∩
      (closure (PParabolic.euclideanBall r) ×ˢ Icc (-4 * s) (-2 * s))
    refine ⟨hnotTheta, ?_⟩
    exact ⟨subset_closure hxBall, ht⟩

end Wiener.Examples
end
