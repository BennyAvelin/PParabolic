/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.NestedSpaceTimeBoxes
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.Supersolutions.Classes
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.ContactEstimate
import Mathlib.Tactic

/-! The barrier oscillation assembly for balayage continuity. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Set Metric
open scoped Topology

namespace PParabolic.Internal.TierC.BalayageContinuousOn

private def contactBarrierDelta (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => min 1 (d 0) / 2
  | j + 1 => min (contactBarrierDelta d j)
      (min (d (j + 1)) ((1 / 2 : ℝ) ^ (j + 1))) / 2

private theorem contactBarrierDelta_pos {d : ℕ → ℝ}
    (hd : ∀ j, 0 < d j) : ∀ j, 0 < contactBarrierDelta d j := by
  intro j
  induction j with
  | zero => simp [contactBarrierDelta, hd]
  | succ j ih => simp [contactBarrierDelta, ih, hd]

private theorem contactBarrierDelta_le {d : ℕ → ℝ}
    (hd : ∀ j, 0 < d j) : ∀ j, contactBarrierDelta d j ≤ d j := by
  intro j
  induction j with
  | zero =>
      simp only [contactBarrierDelta]
      have hmin : min 1 (d 0) ≤ d 0 := min_le_right _ _
      have hpos := hd 0
      nlinarith
  | succ j ih =>
      simp only [contactBarrierDelta]
      have houter : min (contactBarrierDelta d j)
          (min (d (j + 1)) ((1 / 2 : ℝ) ^ (j + 1))) ≤
            min (d (j + 1)) ((1 / 2 : ℝ) ^ (j + 1)) := min_le_right _ _
      have hmin : min (d (j + 1)) ((1 / 2 : ℝ) ^ (j + 1)) ≤ d (j + 1) :=
        min_le_left _ _
      have hpos := hd (j + 1)
      nlinarith

private theorem contactBarrierDelta_succ_le {d : ℕ → ℝ}
    (hd : ∀ j, 0 < d j) (j : ℕ) :
    contactBarrierDelta d (j + 1) ≤ contactBarrierDelta d j := by
  have hpos := contactBarrierDelta_pos hd j
  simp only [contactBarrierDelta]
  have hmin : min (contactBarrierDelta d j)
      (min (d (j + 1)) ((1 / 2 : ℝ) ^ (j + 1))) ≤
        contactBarrierDelta d j := min_le_left _ _
  linarith

private theorem contactBarrierDelta_antitone {d : ℕ → ℝ}
    (hd : ∀ j, 0 < d j) : Antitone (contactBarrierDelta d) := by
  apply antitone_nat_of_succ_le
  intro j
  exact contactBarrierDelta_succ_le hd j

private theorem contactBarrierDelta_le_half_pow (d : ℕ → ℝ) :
    ∀ j, contactBarrierDelta d j ≤ (1 / 2 : ℝ) ^ j := by
  intro j
  induction j with
  | zero =>
      simp only [contactBarrierDelta, pow_zero]
      have hmin : min 1 (d 0) ≤ 1 := min_le_left _ _
      linarith
  | succ j ih =>
      simp only [contactBarrierDelta]
      have hmin₁ : min (contactBarrierDelta d j)
          (min (d (j + 1)) ((1 / 2 : ℝ) ^ (j + 1))) ≤
            min (d (j + 1)) ((1 / 2 : ℝ) ^ (j + 1)) := min_le_right _ _
      have hmin₂ : min (d (j + 1)) ((1 / 2 : ℝ) ^ (j + 1)) ≤
          (1 / 2 : ℝ) ^ (j + 1) := min_le_right _ _
      have hp : 0 ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
      nlinarith

private noncomputable def contactBarrierIndex (δ : ℕ → ℝ) (r : ℝ) : ℕ :=
  by
    classical
    exact if h : ∃ j, δ j ≤ r then Nat.find h - 1 else 0

private theorem contactBarrierIndex_ge {δ : ℕ → ℝ}
    (hanti : Antitone δ)
    (hdrop : ∀ {r}, 0 < r → ∃ j, δ j ≤ r)
    {N : ℕ} {r : ℝ} (hr : 0 < r) (hrN : r < δ N) :
    N ≤ contactBarrierIndex δ r := by
  classical
  let h := hdrop hr
  let k := Nat.find h
  have hk_spec : δ k ≤ r := Nat.find_spec h
  have hr0 : r < δ 0 := lt_of_lt_of_le hrN (hanti (Nat.zero_le N))
  have hk_ne : k ≠ 0 := by
    intro hk
    have : δ 0 ≤ r := by simpa [k, hk] using hk_spec
    exact (not_le_of_gt hr0) this
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
  have hindex : contactBarrierIndex δ r + 1 = k := by
    dsimp [contactBarrierIndex]
    rw [dif_pos h]
    exact Nat.sub_add_cancel hk_pos
  by_contra hN
  have hlt : contactBarrierIndex δ r < N := Nat.lt_of_not_ge hN
  have hkN : k ≤ N := by omega
  have hdeltaN : δ N ≤ δ k := hanti hkN
  have hk_spec' : δ k ≤ r := hk_spec
  linarith

private theorem contactBarrierIndex_tendsto {δ : ℕ → ℝ}
    (hpos : ∀ j, 0 < δ j) (hanti : Antitone δ)
    (hdrop : ∀ {r}, 0 < r → ∃ j, δ j ≤ r) :
    Tendsto (contactBarrierIndex δ) (𝓝[>] (0 : ℝ)) atTop := by
  refine Filter.tendsto_atTop.2 ?_
  intro N
  rw [eventually_nhdsWithin_iff]
  filter_upwards [isOpen_Iio.mem_nhds (mem_Iio.mpr (hpos N))] with r hrN hrpos
  exact contactBarrierIndex_ge hanti hdrop hrpos hrN

private theorem contact_two_neg_nat_eq_half_pow (j : ℕ) :
    (2 : ℝ) ^ (-(j : ℤ)) = (1 / 2 : ℝ) ^ j := by
  rw [zpow_neg, zpow_natCast]
  norm_num [div_pow]

/-- For the same
characterized envelope supplied by the degenerate-limit output, construct a
local upper-oscillation error that vanishes at small scales. The estimate
holds at every point of the compact set, hence in particular at contact points. (manuscript, `lem:penalty`) -/
theorem degenerate_contact_barrier_oscillation {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ)
    (ha : 0 ≤ a) (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function) (hψbound : ∀ z, ψ.function z ≤ a)
    (U : PParabolic.Analysis.Internal.Comparison.SpaceTime n → ℝ)
    (hUbal : ∀ z : PParabolic.GeneralReference.continuation D b,
      (U z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z)
    (hUsuper : PParabolic.IsSuperparabolic p
      (PParabolic.GeneralReference.continuation D b) (fun z => (U z : EReal)))
    (hUbound : ∀ z ∈ PParabolic.GeneralReference.continuation D b,
      0 ≤ U z ∧ U z ≤ a)
    (K₀ : Set (PParabolic.Analysis.Internal.Comparison.SpaceTime n)) (hK₀ : IsCompact K₀)
    (hK₀Ω : K₀ ⊆ PParabolic.GeneralReference.continuation D b) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ ρ β : ℝ → ℝ,
      Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto β (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ r, 0 < r → r < r₀ →
        r < ρ r ∧ 0 ≤ β r ∧
        ∀ z ∈ K₀,
          PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (ρ r) ⊆
            PParabolic.GeneralReference.continuation D b) ∧
      (∀ r, 0 < r → r < r₀ → ∀ z ∈ K₀, U z = ψ.function z →
        ∀ y, PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance y z < r →
          U y - U z ≤
            (sSup (ψ.function '' PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (ρ r)) -
              sInf (ψ.function '' PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (ρ r))) + β r) := by
  classical
  let Ω := PParabolic.GeneralReference.continuation D b
  have hΩopen : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  obtain ⟨G⟩ :=
    PParabolic.Analysis.Internal.Comparison.exists_nestedSpaceTimeBoxCover Ω K₀ hΩopen hK₀ hK₀Ω
  have hUchar : ∀ z ∈ Ω,
      (U z : EReal) = Analysis.Comparison.lowerRegularization Ω
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ.function) z := by
    intro z hz
    have h := hUbal ⟨z, hz⟩
    simpa [PParabolic.GeneralReference.balayage, Ω] using h
  let d : ℕ → ℝ := fun j => Classical.choose
    (PParabolic.Internal.TierC.BalayageContinuousOn.contact_uniform_single_scale_estimate hn p hp D b K₀ G a ha j)
  have hd : ∀ j, 0 < d j ∧ d j ≤ G.q j / 2 := by
    intro j
    have hspec := Classical.choose_spec
      (PParabolic.Internal.TierC.BalayageContinuousOn.contact_uniform_single_scale_estimate hn p hp D b K₀ G a ha j)
    exact ⟨hspec.1, hspec.2.1⟩
  have hscale : ∀ j, ∀ z ∈ K₀, ∀ y,
      PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance y z < d j →
        U y - U z ≤
          (sSup (ψ.function '' PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (G.rho j)) -
            sInf (ψ.function '' PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (G.rho j))) +
              2 ^ (-(j : ℤ)) := by
    intro j
    exact (Classical.choose_spec
      (PParabolic.Internal.TierC.BalayageContinuousOn.contact_uniform_single_scale_estimate hn p hp D b K₀ G a ha j)).2.2
      ψ hψcont hψbound U hUsuper hUbound hUchar
  let δ := contactBarrierDelta d
  have hδpos : ∀ j, 0 < δ j := contactBarrierDelta_pos (fun j => (hd j).1)
  have hδd : ∀ j, δ j ≤ d j := contactBarrierDelta_le (fun j => (hd j).1)
  have hδanti : Antitone δ := contactBarrierDelta_antitone (fun j => (hd j).1)
  have hδhalf : ∀ j, δ j ≤ (1 / 2 : ℝ) ^ j := contactBarrierDelta_le_half_pow d
  have hhalf : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdrop : ∀ {r}, 0 < r → ∃ j, δ j ≤ r := by
    intro r hr
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.1 hhalf r hr).exists
    have hp : (1 / 2 : ℝ) ^ j < r := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ j)] using hj
    exact ⟨j, (hδhalf j).trans hp.le⟩
  let J := contactBarrierIndex δ
  let ρ : ℝ → ℝ := fun r => G.rho (J r)
  let β : ℝ → ℝ := fun r => (1 / 2 : ℝ) ^ (J r)
  have hJtendsto : Tendsto J (𝓝[>] (0 : ℝ)) atTop :=
    contactBarrierIndex_tendsto hδpos hδanti hdrop
  have hβtendsto : Tendsto β (𝓝[>] (0 : ℝ)) (𝓝 0) := hhalf.comp hJtendsto
  have hpow2 : Tendsto (fun j : ℕ => (2 : ℝ) ^ (j + 1)) atTop atTop := by
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  have hrhoInv : Tendsto (fun j : ℕ => ((2 : ℝ) ^ (j + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow2
  have hρseq : Tendsto G.rho atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => G.Rstar) atTop (𝓝 G.Rstar) :=
      tendsto_const_nhds
    have hmul : Tendsto
        (fun j : ℕ => G.Rstar * ((2 : ℝ) ^ (j + 1))⁻¹)
        atTop (𝓝 (G.Rstar * 0)) := hconst.mul hrhoInv
    have heq : G.rho = fun j : ℕ => G.Rstar * ((2 : ℝ) ^ (j + 1))⁻¹ := by
      funext j
      rw [G.rho_formula, div_eq_mul_inv]
    rw [heq]
    simpa using hmul
  have hρtendsto : Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 0) := hρseq.comp hJtendsto
  let r₀ := δ 0
  refine ⟨r₀, hδpos 0, ρ, β, hρtendsto, hβtendsto, ?_, ?_⟩
  · intro r hr hr₀
    have hdropR := hdrop hr
    let k := Nat.find hdropR
    have hk_spec : δ k ≤ r := Nat.find_spec hdropR
    have hrzero : r < δ 0 := hr₀
    have hk_ne : k ≠ 0 := by
      intro hk
      have : δ 0 ≤ r := by simpa [k, hk] using hk_spec
      exact (not_le_of_gt hrzero) this
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
    have hJsucc : J r + 1 = k := by
      dsimp [J, contactBarrierIndex]
      rw [dif_pos hdropR]
      exact Nat.sub_add_cancel hk_pos
    have hJlt : J r < k := by omega
    have hnot : ¬ δ (J r) ≤ r := Nat.find_min hdropR hJlt
    have hrδ : r < δ (J r) := lt_of_not_ge hnot
    have hρcap : G.rho (J r) ≤ G.Rstar := by
      rw [G.rho_formula]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (J r + 1) := one_le_pow₀ (by norm_num)
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg (le_of_lt G.Rstar_pos) (sub_nonneg.mpr hpow)]
    have hrootSq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hrootHalf : (1 / 2 : ℝ) < Real.sqrt ((n : ℝ) + 1) := by
      have hrootnonneg := Real.sqrt_nonneg ((n : ℝ) + 1)
      nlinarith [hrootSq]
    have hqρ : G.q (J r) / 2 < G.rho (J r) := by
      rw [G.q_formula, G.rho_formula]
      have hden : (1 : ℝ) < 10 * Real.sqrt ((n : ℝ) + 1) := by linarith
      have hpowρ : 0 < G.Rstar / (2 : ℝ) ^ (J r + 1) := by
        simpa [G.rho_formula] using G.rho_pos (J r)
      have heq : (G.Rstar / (2 : ℝ) ^ (J r + 1) /
          (5 * Real.sqrt ((n : ℝ) + 1))) / 2 =
          (G.Rstar / (2 : ℝ) ^ (J r + 1)) /
            (10 * Real.sqrt ((n : ℝ) + 1)) := by ring
      rw [heq]
      exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)
    have hrρ : r < ρ r := by
      dsimp [ρ]
      calc
        r < δ (J r) := hrδ
        _ ≤ d (J r) := hδd (J r)
        _ ≤ G.q (J r) / 2 := (hd (J r)).2
        _ < G.rho (J r) := hqρ
    refine ⟨hrρ, ?_, ?_⟩
    · dsimp [β]
      positivity
    · intro z hz y hy
      dsimp [ρ] at hy ⊢
      exact G.euclideanNeighborhood_subset z hz y (le_trans hy hρcap)
  · intro r hr hr₀ z hz hcontact y hy
    have hdropR := hdrop hr
    let k := Nat.find hdropR
    have hk_ne : k ≠ 0 := by
      intro hk
      have : δ 0 ≤ r := by simpa [k, hk] using (Nat.find_spec hdropR)
      exact (not_le_of_gt hr₀) this
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
    have hJsucc : J r + 1 = k := by
      dsimp [J, contactBarrierIndex]
      rw [dif_pos hdropR]
      exact Nat.sub_add_cancel hk_pos
    have hJlt : J r < k := by omega
    have hnot : ¬ δ (J r) ≤ r := Nat.find_min hdropR hJlt
    have hrδ : r < δ (J r) := lt_of_not_ge hnot
    have hrscale : PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance y z < d (J r) :=
      hy.trans (hrδ.trans_le (hδd (J r)))
    have hbound := hscale (J r) z hz y hrscale
    have hpow := contact_two_neg_nat_eq_half_pow (J r)
    simpa only [ρ, β, hpow, hcontact] using hbound

end PParabolic.Internal.TierC.BalayageContinuousOn
end
