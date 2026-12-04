/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.SpatialRepresentative
public import PParabolic.FunctionSpaces.Sobolev.Periodic.SmoothGraph

@[expose] public section

open MeasureTheory
open Set
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

structure ResolventSlab {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent) (T lam : ℝ)
    (G : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ) (M Lx Lt : ℝ) where
  graphAt : Icc (0 : ℝ) T → Graph n ℓ p
  dataAt : Icc (0 : ℝ) T → Graph n ℓ p
  rep : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ
  minimizes : ∀ t, Minimizes lam (value2 (dataAt t)) (graphAt t)
  euler : ∀ t, EulerHolds lam (value2 (dataAt t)) (graphAt t)
  rep_value : ∀ t, (value2 (graphAt t) : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
    (fun z => rep (z,t))
  data_value : ∀ t, (value2 (dataAt t) : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
    (fun z => G (z,t))
  data_gradient : ∀ t,
    (gradient (dataAt t) : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ]
      periodicGradient ℓ (fun z => G (z,t))
  continuous_rep : Continuous rep
  abs_rep_le : ∀ z, |rep z| ≤ M
  spatial_lip : ∀ t z w, dist (rep (z,t)) (rep (w,t)) ≤ Lx * dist z w
  temporal_lip : ∀ z s t, dist (rep (z,s)) (rep (z,t)) ≤ Lt * dist s t

set_option maxHeartbeats 800000 in
theorem exists_torus_resolvent_slab {n : ℕ} {ℓ T : ℝ} [Fact (0 < ℓ)] (p : Exponent)
    {lam : ℝ} (hlam : 0 < lam)
    (G : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ) (M Lx Lt : ℝ)
    (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt)
    (hsm : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => G (quotient ℓ x,t)))
    (hM : ∀ z, |G z| ≤ M)
    (hsp : ∀ t z w, dist (G (z,t)) (G (w,t)) ≤ Lx * dist z w)
    (htime : ∀ z s t, dist (G (z,s)) (G (z,t)) ≤ Lt * dist s t) :
    Nonempty (ResolventSlab p T lam G M Lx Lt) := by
  classical
  let smoothData : Icc (0 : ℝ) T → Graph n ℓ p := fun t =>
    Classical.choose (PParabolic.FunctionSpaces.Internal.Periodic.exists_smooth_graph p
      (f := fun z => G (z,t)) (by simpa [Function.comp_def] using hsm t))
  have hdataSpec (t : Icc (0 : ℝ) T) :=
    Classical.choose_spec (PParabolic.FunctionSpaces.Internal.Periodic.exists_smooth_graph p
      (f := fun z => G (z,t)) (by simpa [Function.comp_def] using hsm t))
  have hdataValue (t : Icc (0 : ℝ) T) :
      (value2 (smoothData t) : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
        (fun z => G (z,t)) := (hdataSpec t).2.2
  let uniqueMinimizer (t : Icc (0 : ℝ) T) :=
    existsUnique_torus_minimizer p hlam (value2 (smoothData t))
  have hminExists (t : Icc (0 : ℝ) T) :
      ∃ u : Graph n ℓ p, Minimizes lam (value2 (smoothData t)) u :=
    (uniqueMinimizer t).exists
  let graphAt : Icc (0 : ℝ) T → Graph n ℓ p := fun t => Classical.choose (hminExists t)
  have hmin (t : Icc (0 : ℝ) T) : Minimizes lam (value2 (smoothData t)) (graphAt t) :=
    Classical.choose_spec (hminExists t)
  have heuler (t : Icc (0 : ℝ) T) : EulerHolds lam (value2 (smoothData t)) (graphAt t) :=
    torus_euler_of_minimizes (hmin t)
  have hdataBound (t : Icc (0 : ℝ) T) :
      ∀ᵐ z ∂torusVolume n ℓ, |value2 (smoothData t) z| ≤ M := by
    filter_upwards [hdataValue t] with z hz
    rw [hz]
    exact hM (z,t)
  have hdataShift (t : Icc (0 : ℝ) T) (y : FlatTorus n ℓ) :
      ∀ᵐ z ∂torusVolume n ℓ,
        |value2 (smoothData t) (z + y) - value2 (smoothData t) z| ≤ Lx * dist y 0 := by
    have htranslated :=
      ((measurePreserving_add_torus y).quasiMeasurePreserving.ae_eq (hdataValue t)).symm
    filter_upwards [hdataValue t, htranslated] with z hz hztranslated
    have hspatial := hsp t (z + y) z
    have hdist : dist (z + y) z = dist y 0 := by
      rw [dist_eq_norm, dist_eq_norm]
      simp [norm_sub_rev]
    have hzshift : value2 (smoothData t) (z + y) = G (z + y,t) := hztranslated.symm
    rw [hzshift, hz]
    simpa only [Real.dist_eq, hdist] using hspatial
  have hgraphShift (t : Icc (0 : ℝ) T) (y : FlatTorus n ℓ) :
      ∀ᵐ z ∂torusVolume n ℓ,
        |value2 (graphAt t) (z + y) - value2 (graphAt t) z| ≤ Lx * dist y 0 :=
    torus_minimizer_translation_bound hlam (hmin t) y (hdataShift t y)
  have hrepExists (t : Icc (0 : ℝ) T) :=
    exists_torus_lipschitz_representative (value2 (graphAt t)) M Lx hLx
      (torus_euler_abs_le hlam (heuler t) (hdataBound t)) (hgraphShift t)
  let repSlice (t : Icc (0 : ℝ) T) : FlatTorus n ℓ → ℝ :=
    Classical.choose (hrepExists t)
  have hrepSpec (t : Icc (0 : ℝ) T) := Classical.choose_spec (hrepExists t)
  have hdataTime (s t : Icc (0 : ℝ) T) :
      ∀ᵐ z ∂torusVolume n ℓ,
        |value2 (smoothData s) z - value2 (smoothData t) z| ≤ Lt * dist s t := by
    filter_upwards [hdataValue s, hdataValue t] with z hs ht
    rw [hs, ht]
    simpa only [Real.dist_eq] using htime z s t
  have hrepTimeAE (s t : Icc (0 : ℝ) T) :
      ∀ᵐ z ∂torusVolume n ℓ,
        dist (repSlice s z) (repSlice t z) ≤ Lt * dist s t := by
    have hcmp := torus_euler_contraction hlam (heuler s) (heuler t) (hdataTime s t)
    filter_upwards [hcmp, (hrepSpec s).1, (hrepSpec t).1] with z hcmp hs ht
    rw [hs, ht] at hcmp
    simpa only [Real.dist_eq] using hcmp
  have hrepTime (s t : Icc (0 : ℝ) T) (z : FlatTorus n ℓ) :
      dist (repSlice s z) (repSlice t z) ≤ Lt * dist s t :=
    continuous_torus_ae_le
      ((hrepSpec s).2.1.dist (hrepSpec t).2.1) continuous_const (hrepTimeAE s t) z
  let q : Icc (0 : ℝ) T → BoundedContinuousFunction (FlatTorus n ℓ) ℝ := fun t =>
    BoundedContinuousFunction.mkOfCompact ⟨repSlice t, (hrepSpec t).2.1⟩
  have hqDist (s t : Icc (0 : ℝ) T) : dist (q s) (q t) ≤ Lt * dist s t := by
    apply (BoundedContinuousFunction.dist_le (mul_nonneg hLt dist_nonneg)).2
    intro z
    simpa [q] using hrepTime s t z
  have hqContinuous : Continuous q := by
    apply Metric.continuous_iff.mpr
    intro t ε hε
    by_cases hLtPos : 0 < Lt
    · refine ⟨ε / Lt, div_pos hε hLtPos, fun s hs => ?_⟩
      exact (hqDist s t).trans_lt (by
        calc
          Lt * dist s t < Lt * (ε / Lt) := mul_lt_mul_of_pos_left hs hLtPos
          _ = ε := by field_simp [ne_of_gt hLtPos])
    · have hLtZero : Lt = 0 := le_antisymm (le_of_not_gt hLtPos) hLt
      refine ⟨1, zero_lt_one, fun s hs => ?_⟩
      have hzero : dist (q s) (q t) = 0 := by
        have h := hqDist s t
        rw [hLtZero, zero_mul] at h
        exact le_antisymm h dist_nonneg
      rw [hzero]
      exact hε
  let rep : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ := fun z => q z.2 z.1
  have hrepContinuous : Continuous rep := by
    exact ContinuousEval.continuous_eval.comp
      ((hqContinuous.comp continuous_snd).prodMk continuous_fst)
  have habsRep (z : FlatTorus n ℓ × Icc (0 : ℝ) T) : |rep z| ≤ M := by
    simpa [rep, q] using (hrepSpec z.2).2.2.1 z.1
  have hspatialRep (t : Icc (0 : ℝ) T) (z w : FlatTorus n ℓ) :
      dist (rep (z,t)) (rep (w,t)) ≤ Lx * dist z w := by
    simpa [rep, q] using (hrepSpec t).2.2.2 z w
  have htemporalRep (z : FlatTorus n ℓ) (s t : Icc (0 : ℝ) T) :
      dist (rep (z,s)) (rep (z,t)) ≤ Lt * dist s t := by
    simpa [rep, q] using hrepTime s t z
  refine ⟨⟨graphAt, smoothData, rep, hmin, heuler, ?_, ?_, ?_, hrepContinuous,
    habsRep, hspatialRep, htemporalRep⟩⟩
  · intro t
    simpa [rep, q] using (hrepSpec t).1
  · intro t
    exact hdataValue t
  · intro t
    exact (hdataSpec t).2.1

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
