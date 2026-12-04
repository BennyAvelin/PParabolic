/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Perron.Perron.ConstantClassMembers
import PParabolic.Perron.Perron.BoundedOpenComparison
import PParabolic.Perron.Perron.UpperMinima
import Mathlib.Data.Set.Defs
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.SetNotation
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Bornology.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.SetNotationForOrder
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section

open Set Filter Wiener
open scoped Topology

namespace Wiener.PotentialTheory

theorem _root_.PParabolic.Perron.Internal.PotentialTheory.upper_perron_dense_minima_selection {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : ContinuousMap (frontier U) ℝ)
    (Q : Set (PParabolic.Space n × ℝ)) (hQne : Q.Nonempty) (_hQopen : IsOpen Q)
    (hQU : Q ⊆ U) :
    ∃ (m M : ℝ),
      (∃ ζ : frontier U, f ζ = m ∧ ∀ ξ : frontier U, m ≤ f ξ) ∧
      (∃ ζ : frontier U, f ζ = M ∧ ∀ ξ : frontier U, f ξ ≤ M) ∧
      ∃ (q r : ℕ → Q) (w u : ℕ → PParabolic.Space n × ℝ → EReal),
        DenseRange q ∧
        (∀ i N, ∃ j, N ≤ j ∧ r j = q i) ∧
        (∀ j, w j ∈ PParabolic.upperPerronClass p U f ∧
          (∀ z ∈ U, (m : EReal) ≤ w j z ∧ w j z ≤ (M : EReal)) ∧
          w j (r j).1 < PParabolic.upperPerronEnvelope p U f (r j).1 +
            ((1 / ((j : ℝ) + 1) : ℝ) : EReal)) ∧
        (∀ j, PParabolic.upperPerronEnvelope p U f (r j).1 ≠ ⊥ ∧
          PParabolic.upperPerronEnvelope p U f (r j).1 ≠ ⊤) ∧
        (∀ z, u 0 z = w 0 z) ∧
        (∀ j z, u (j+1) z = min (u j z) (w (j+1) z)) ∧
        (∀ j z, u j z ≤ w j z) ∧
        (∀ j z, u (j+1) z ≤ u j z) ∧
        (∀ j, u j ∈ PParabolic.upperPerronClass p U f ∧
          ∀ z ∈ U,
            (m : EReal) ≤ u j z ∧ u j z ≤ (M : EReal) ∧
            PParabolic.upperPerronEnvelope p U f z ≤ u j z) ∧
        (∀ z, Antitone (fun j => u j z)) ∧
        ∀ i, Tendsto (fun j => u j (q i).1) atTop
          (𝓝 (PParabolic.upperPerronEnvelope p U f (q i).1)) := by
  classical
  have hCompetitor :=
    PParabolic.Perron.Internal.PotentialTheory.upper_perron_finite_minima_source hn p U hUne hU hUbdd f
  obtain ⟨m, M, hmat, hmle, hMat, hMle, _hMclass, _hLower,
    hmin2, _hlist, _hCap, hD2bounds, henv⟩ := hCompetitor
  have hmin : ∃ ζ : frontier U, f ζ = m ∧ ∀ ξ : frontier U, m ≤ f ξ := by
    obtain ⟨ζ, hζ⟩ := hmat
    exact ⟨ζ, hζ, hmle⟩
  have hmax : ∃ ζ : frontier U, f ζ = M ∧ ∀ ξ : frontier U, f ξ ≤ M := by
    obtain ⟨ζ, hζ⟩ := hMat
    exact ⟨ζ, hζ, hMle⟩
  have hQsub : Q ⊆ U := hQU
  let : Nonempty Q := ⟨⟨hQne.choose, hQne.choose_spec⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Q
  let r : ℕ → Q := fun j => q (Nat.unpair j).1
  have hr (i N : ℕ) : ∃ j, N ≤ j ∧ r j = q i := by
    refine ⟨Nat.pair i N, Nat.right_le_pair i N, ?_⟩
    simp [r, Nat.unpair_pair]
  have hEnvBound (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (m : EReal) ≤ PParabolic.upperPerronEnvelope p U f z ∧
        PParabolic.upperPerronEnvelope p U f z ≤ (M : EReal) := by
    exact ⟨(hD2bounds z hz).1, (hD2bounds z hz).2.1⟩
  have hEnvCoe (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      ((PParabolic.upperPerronEnvelope p U f z).toReal : EReal) =
        PParabolic.upperPerronEnvelope p U f z :=
    EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top M) (hEnvBound z hz).2)
      (ne_of_gt ((EReal.bot_lt_coe m).trans_le (hEnvBound z hz).1))
  let S := {v : PParabolic.upperPerronClass p U f //
    ∀ y ∈ U, (m : EReal) ≤ v.1 y ∧ v.1 y ≤ (M : EReal)}
  have hPick (j : ℕ) : ∃ v : S,
      v.1.1 (r j).1 < PParabolic.upperPerronEnvelope p U f (r j).1 +
        ((1 / ((j : ℝ) + 1) : ℝ) : EReal) := by
    have hz : (r j).1 ∈ U := hQsub (r j).2
    have hδ : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hlt : PParabolic.upperPerronEnvelope p U f (r j).1 <
        PParabolic.upperPerronEnvelope p U f (r j).1 +
          ((1 / ((j : ℝ) + 1) : ℝ) : EReal) := by
      rw [← hEnvCoe _ hz, ← EReal.coe_add]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hInfLt : (⨅ v : S, v.1.1 (r j).1) <
        PParabolic.upperPerronEnvelope p U f (r j).1 +
          ((1 / ((j : ℝ) + 1) : ℝ) : EReal) := by
      rw [← henv _ hz]
      exact hlt
    exact iInf_lt_iff.mp hInfLt
  choose w hw using hPick
  let wfun : ℕ → PParabolic.Space n × ℝ → EReal := fun j => (w j).1.1
  let u : ℕ → PParabolic.Space n × ℝ → EReal :=
    Nat.rec (wfun 0) (fun j prev z => min (prev z) (wfun (j+1) z))
  have hu0 (z : PParabolic.Space n × ℝ) : u 0 z = wfun 0 z := rfl
  have husucc (j : ℕ) (z : PParabolic.Space n × ℝ) :
      u (j+1) z = min (u j z) (wfun (j+1) z) := rfl
  have huClass (j : ℕ) : u j ∈ PParabolic.upperPerronClass p U f := by
    induction j with
    | zero => exact (w 0).1.2
    | succ j ih =>
      change (fun z => min (u j z) (wfun (j+1) z)) ∈ PParabolic.upperPerronClass p U f
      exact (hmin2 (u j) ih (wfun (j+1)) (w (j+1)).1.2).1
  have huBounds (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (m : EReal) ≤ u j z ∧ u j z ≤ (M : EReal) := by
    induction j with
    | zero => exact (w 0).2 z hz
    | succ j ih =>
      rw [husucc]
      exact ⟨le_min ih.1 ((w (j+1)).2 z hz).1,
        (min_le_left _ _).trans ih.2⟩
  have huAnti (z : PParabolic.Space n × ℝ) : Antitone (fun j => u j z) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [husucc]
    exact min_le_left _ _
  have huEntry (j : ℕ) (z : PParabolic.Space n × ℝ) : u j z ≤ wfun j z := by
    cases j with
    | zero => exact le_of_eq (hu0 z)
    | succ j => rw [husucc]; exact min_le_right _ _
  have huEnv (j : ℕ) (z : PParabolic.Space n × ℝ) :
      PParabolic.upperPerronEnvelope p U f z ≤ u j z :=
    iInf_le (fun v : PParabolic.upperPerronClass p U f => v.1 z) ⟨u j, huClass j⟩
  have huCoe (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (((u j z).toReal : ℝ) : EReal) = u j z := EReal.coe_toReal
        (ne_top_of_le_ne_top (EReal.coe_ne_top M) (huBounds j z hz).2)
        (ne_of_gt ((EReal.bot_lt_coe m).trans_le (huBounds j z hz).1))
  have hwCoe (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (((wfun j z).toReal : ℝ) : EReal) = wfun j z := EReal.coe_toReal
        (ne_top_of_le_ne_top (EReal.coe_ne_top M) ((w j).2 z hz).2)
        (ne_of_gt ((EReal.bot_lt_coe m).trans_le ((w j).2 z hz).1))
  have hlimit (i : ℕ) : Tendsto (fun j => u j (q i).1) atTop
      (𝓝 (PParabolic.upperPerronEnvelope p U f (q i).1)) := by
    let z := (q i).1
    have hz : z ∈ U := hQsub (q i).2
    let H : ℝ := (PParabolic.upperPerronEnvelope p U f z).toReal
    let v : ℕ → ℝ := fun j => (u j z).toReal
    have hAnti : Antitone v := by
      intro j k hjk
      apply EReal.coe_le_coe_iff.mp
      simpa only [v, huCoe _ _ hz] using huAnti z hjk
    have hLow (j : ℕ) : H ≤ v j := by
      apply EReal.coe_le_coe_iff.mp
      simpa only [H, v, hEnvCoe _ hz, huCoe _ _ hz] using huEnv j z
    have hbdd : BddBelow (Set.range v) :=
      ⟨H, by rintro x ⟨j, rfl⟩; exact hLow j⟩
    have hInf : (⨅ j, v j) = H := by
      apply le_antisymm
      · apply le_of_forall_pos_le_add
        intro δ hδ
        have hevent : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < δ :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
            (Iio_mem_nhds hδ)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
        obtain ⟨j, hNj, hrj⟩ := hr i N
        have hrval : (r j).1 = z := congrArg Subtype.val hrj
        have hwlt := hw j
        rw [hrval] at hwlt
        have hu_le : v j ≤ (wfun j z).toReal := by
          apply EReal.coe_le_coe_iff.mp
          simpa only [v, hwCoe _ _ hz, huCoe _ _ hz] using huEntry j z
        have hw_lt : (wfun j z).toReal < H + 1 / ((j : ℝ) + 1) := by
          apply EReal.coe_lt_coe_iff.mp
          simpa only [H, EReal.coe_add, hEnvCoe _ hz, hwCoe _ _ hz] using hwlt
        have hi : (⨅ j, v j) ≤ v j := ciInf_le hbdd j
        exact le_trans hi (le_of_lt
          (lt_of_le_of_lt hu_le
            (lt_of_lt_of_le hw_lt (by linarith [hN j hNj]))))
      · exact le_ciInf hLow
    have ht : Tendsto v atTop (𝓝 H) := by
      simpa only [hInf] using tendsto_atTop_ciInf hAnti hbdd
    have htE := EReal.tendsto_coe.mpr ht
    have hconv : (fun j => ((v j : ℝ) : EReal)) = fun j => u j z := by
      funext j
      exact huCoe j z hz
    rw [hconv] at htE
    simpa only [H, hEnvCoe _ hz] using htE
  refine ⟨m, M, hmin, hmax, q, r, wfun, u, hq, hr, ?_, ?_, hu0, ?_, ?_, ?_, ?_, huAnti, hlimit⟩
  · intro j
    exact ⟨(w j).1.2, (w j).2, hw j⟩
  · intro j
    have hz : (r j).1 ∈ U := hQsub (r j).2
    rcases hEnvBound (r j).1 hz with ⟨hlo, hhi⟩
    exact ⟨ne_of_gt ((EReal.bot_lt_coe m).trans_le hlo),
      ne_top_of_le_ne_top (EReal.coe_ne_top M) hhi⟩
  · intro j z
    exact husucc j z
  · intro j z
    exact huEntry j z
  · intro j z
    rw [husucc]
    exact min_le_left _ _
  · intro j
    exact ⟨huClass j, fun z hz => ⟨(huBounds j z hz).1,
      (huBounds j z hz).2, huEnv j z⟩⟩

end Wiener.PotentialTheory
end
