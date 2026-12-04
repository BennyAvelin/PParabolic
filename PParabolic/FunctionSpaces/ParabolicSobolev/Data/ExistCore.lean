/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Existence and uniqueness of the minimizer in the whole-space resolvent class. -/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.GraphDetail
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.WlscDetail
public import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data

public section

noncomputable section

open Filter
open MeasureTheory
open scoped Topology

namespace Wiener.Resolutivity.Data

private theorem convexOn_norm_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : ℝ) (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ q) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
  have hpow_mono : ‖a • x + b • y‖ ^ q ≤
      (a * ‖x‖ + b * ‖y‖) ^ q :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm (le_trans (by norm_num) hq)
  have hpow_convex :=
    (convexOn_rpow hq).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
  have hpow_convex' :
      (a * ‖x‖ + b * ‖y‖) ^ q ≤ a * ‖x‖ ^ q + b * ‖y‖ ^ q := by
    simpa only [smul_eq_mul] using hpow_convex
  exact le_trans hpow_mono hpow_convex'

/-- The whole-space functional has exactly one minimizer in `H_p`. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer {n : ℕ}
    (p : PParabolic.Exponent) (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n))) :
    ∃! z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
      ∀ w : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z ≤
          PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g w := by
  let H := PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p
  let F : H → ℝ := fun z => PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z
  have hFnonneg : ∀ z : H, 0 ≤ F z := by
    intro z
    unfold F PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional
    apply add_nonneg
    · positivity
    · exact mul_nonneg (div_nonneg hlam.le (le_of_lt p.pos)) (by positivity)
  let S : Set ℝ := Set.range F
  have hSne : S.Nonempty := ⟨F 0, ⟨0, rfl⟩⟩
  have hSbelow : BddBelow S := ⟨0, by
    rintro y ⟨z, rfl⟩
    exact hFnonneg z⟩
  let m : ℝ := sInf S
  have hSglb : IsGLB S m := by
    dsimp [m, S]
    exact isGLB_csInf hSne hSbelow
  have hmF : ∀ z : H, m ≤ F z := by
    intro z
    exact hSglb.1 ⟨z, rfl⟩
  have hchoose : ∀ ε : ℝ, 0 < ε → ∃ z : H, F z < m + ε := by
    intro ε hε
    have hlt : sInf S < m + ε := by
      dsimp [m]
      linarith
    obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt hSne hlt
    rcases hy with ⟨z, rfl⟩
    exact ⟨z, by simpa [m, S] using hylt⟩
  let seq : ℕ → H := fun k =>
    Classical.choose (hchoose (1 / ((k : ℝ) + 1)) (by positivity))
  have hseq : ∀ k, F (seq k) < m + 1 / ((k : ℝ) + 1) := by
    intro k
    exact Classical.choose_spec (hchoose (1 / ((k : ℝ) + 1)) (by positivity))
  have hepsle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := by
    intro k
    have hk : 0 < (k : ℝ) + 1 := by positivity
    apply (div_le_one hk).2
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hseqle : ∀ k, F (seq k) ≤ m + 1 := by
    intro k
    exact (hseq k).le.trans (add_le_add_right (hepsle k) m)
  have hsublevel :=
    (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.wholeSpaceResolventFunctional_wlsc_and_sublevels_bounded
      (n := n) p hn lam hlam g).2 (m + 1)
  rw [Metric.isBounded_iff_subset_closedBall (c := (0 : H))] at hsublevel
  obtain ⟨K, hK⟩ := hsublevel
  have hseqBound : ∃ C : ℝ, ∀ k, ‖seq k‖ ≤ C := by
    refine ⟨K, fun k => ?_⟩
    have hmem : seq k ∈ {z : H |
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z ≤ m + 1} := by
      simpa [F] using hseqle k
    have hball := hK hmem
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hball
  rcases PParabolic.FunctionSpaces.Internal.Resolutivity.Data.wholeSpaceHomogeneousGraph_detail (n := n) p hn with
    ⟨_, _, _, hvalueInj, _, _, hweakSeq⟩
  obtain ⟨z, σ, hσ, hweak⟩ := hweakSeq seq hseqBound
  have hvalueTendsto : Tendsto (fun k => F (seq k)) atTop (𝓝 m) := by
    have hu : Tendsto (fun _ : ℕ => m) atTop (𝓝 m) := tendsto_const_nhds
    have hv : Tendsto (fun k : ℕ => m + 1 / ((k : ℝ) + 1)) atTop (𝓝 m) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add m
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hu hv
    · exact fun k => hmF (seq k)
    · exact fun k => (hseq k).le
  let Fweak : WeakSpace ℝ H → ℝ := fun y =>
    PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g
      ((toWeakSpace ℝ H).symm y)
  have hFweakLsc : LowerSemicontinuous Fweak := by
    simpa [Fweak] using
      (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.wholeSpaceResolventFunctional_wlsc_and_sublevels_bounded
        (n := n) p hn lam hlam g).1
  have hpairingInj : Function.Injective ((topDualPairing ℝ H).flip) := by
    intro x y hxy
    by_contra hne
    obtain ⟨L, hL⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    exact hL (DFunLike.congr_fun hxy L)
  have hweakSpace :
      Tendsto (fun k => toWeakSpace ℝ H (seq (σ k))) atTop
        (𝓝 (toWeakSpace ℝ H z)) := by
    apply (WeakBilin.tendsto_iff_forall_eval_tendsto
      (B := (topDualPairing ℝ H).flip) hpairingInj).2
    intro L
    change Tendsto (fun k => L (seq (σ k))) atTop (𝓝 (L z))
    exact hweak L
  have hFweakTendsto :
      Tendsto (fun k => Fweak (toWeakSpace ℝ H (seq (σ k)))) atTop (𝓝 m) := by
    have h := hvalueTendsto.comp hσ.tendsto_atTop
    change Tendsto (fun k => F (seq (σ k))) atTop (𝓝 m) at h
    simpa [Fweak, F] using h
  have hzle : F z ≤ m := by
    by_contra hnot
    have hclose : ∀ ε : ℝ, 0 < ε → F z ≤ m + ε := by
      intro ε hε
      have hlt : m < m + ε := by linarith
      have hclosed : IsClosed (Fweak ⁻¹' Set.Iic (m + ε)) :=
        hFweakLsc.isClosed_preimage (m + ε)
      have hevent : ∀ᶠ k in atTop,
          Fweak (toWeakSpace ℝ H (seq (σ k))) ∈ Set.Iic (m + ε) := by
        filter_upwards [hFweakTendsto.eventually (Iio_mem_nhds hlt)] with k hk
        exact le_of_lt hk
      have hmem := hclosed.mem_of_tendsto hweakSpace hevent
      simpa [Fweak] using hmem
    have hpositive : 0 < F z - m := sub_pos.mpr (lt_of_not_ge hnot)
    have hbound := hclose ((F z - m) / 2) (by linarith)
    linarith
  have hmin : ∀ w : H, F z ≤ F w := by
    intro w
    exact hzle.trans (hmF w)
  refine ⟨z, ?_, ?_⟩
  · intro w
    simpa [F] using hmin w
  · intro w hw
    have hvalues : F z = F w := le_antisymm (hmin w) (hw z)
    let mid : H := (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w
    let A : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) := z.val.fst - g
    let B : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) := w.val.fst - g
    have hmidValue : mid.val.fst - g = (1 / 2 : ℝ) • (A + B) := by
      dsimp [mid, A, B]
      module
    have hpar : ‖A + B‖ ^ 2 + ‖A - B‖ ^ 2 =
        2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := parallelogram_law_with_norm ℝ A B
    have hmidnorm : ‖(1 / 2 : ℝ) • (A + B)‖ =
        (1 / 2 : ℝ) * ‖A + B‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hAB : A - B = z.val.fst - w.val.fst := by
      dsimp [A, B]
      abel
    have hfirst :
        (1 / 2 : ℝ) * ‖mid.val.fst - g‖ ^ 2 =
          ((1 / 4 : ℝ) * ‖z.val.fst - g‖ ^ 2 +
            (1 / 4 : ℝ) * ‖w.val.fst - g‖ ^ 2) -
              (1 / 8 : ℝ) * ‖z.val.fst - w.val.fst‖ ^ 2 := by
      rw [hmidValue, hmidnorm, ← hAB]
      dsimp [A, B]
      nlinarith [hpar]
    have hgradConv :=
      @And.right _ _ (Wiener.Resolutivity.Data.convexOn_norm_rpow (E := Lp (PParabolic.HilbertVec n) p.q
        (volume : Measure (PParabolic.Space n))) p.val (le_of_lt p.one_lt))
        z.val.snd (by trivial) w.val.snd (by trivial)
        (1 / 2 : ℝ) (1 / 2 : ℝ)
        (by norm_num) (by norm_num) (by norm_num)
    have hgradAvg :
        ‖mid.val.snd‖ ^ p.val ≤
          (1 / 2 : ℝ) * ‖z.val.snd‖ ^ p.val +
            (1 / 2 : ℝ) * ‖w.val.snd‖ ^ p.val := by
      simpa [mid] using hgradConv
    have hcoef : 0 ≤ lam / p.val := div_nonneg hlam.le (le_of_lt p.pos)
    have hgradWeighted :
        lam / p.val * ‖mid.val.snd‖ ^ p.val ≤
          lam / p.val *
            ((1 / 2 : ℝ) * ‖z.val.snd‖ ^ p.val +
              (1 / 2 : ℝ) * ‖w.val.snd‖ ^ p.val) :=
      mul_le_mul_of_nonneg_left hgradAvg hcoef
    have hmidEstimate : F mid ≤
        (F z + F w) / 2 -
          (1 / 8 : ℝ) * ‖z.val.fst - w.val.fst‖ ^ 2 := by
      change (1 / 2 : ℝ) * ‖mid.val.fst - g‖ ^ 2 +
          lam / p.val * ‖mid.val.snd‖ ^ p.val ≤
        ((1 / 2 : ℝ) * ‖z.val.fst - g‖ ^ 2 +
            lam / p.val * ‖z.val.snd‖ ^ p.val +
          ((1 / 2 : ℝ) * ‖w.val.fst - g‖ ^ 2 +
            lam / p.val * ‖w.val.snd‖ ^ p.val)) / 2 -
          (1 / 8 : ℝ) * ‖z.val.fst - w.val.fst‖ ^ 2
      nlinarith [hfirst, hgradWeighted]
    have hmidMin := hmin mid
    have hnormsq : ‖z.val.fst - w.val.fst‖ ^ 2 = 0 := by
      nlinarith [hmidMin, hmidEstimate, hvalues,
        sq_nonneg (‖z.val.fst - w.val.fst‖)]
    have hnorm : ‖z.val.fst - w.val.fst‖ = 0 :=
      (sq_eq_zero_iff).1 hnormsq
    have hvalue : z.val.fst = w.val.fst :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    exact hvalueInj hvalue.symm

end Wiener.Resolutivity.Data

end
