/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Third estimate for homogeneous truncations. -/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.TruncatedFieldIntegrability
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Topology.MetricSpace.Bounded
namespace Wiener
end Wiener


@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Wiener

private theorem homtrunc_A3_cutoff {n : ℕ} {K : Set (PParabolic.Space n)} (hK : IsCompact K) :
    ∃ D : Set (PParabolic.Space n), IsOpen D ∧ Bornology.IsBounded D ∧ K ⊆ D ∧
      ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ D ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : PParabolic.Space n)
  let D : Set (PParabolic.Space n) := Metric.ball 0 (R + 1)
  have hDo : IsOpen D := Metric.isOpen_ball
  have hDb : Bornology.IsBounded D := Metric.isBounded_ball
  have hKD : K ⊆ D := hR.trans (Metric.ball_subset_ball (by linarith))
  obtain ⟨χ, hχ, hχc, hχsupp, _, hχ1⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hDo hKD
  exact ⟨D, hDo, hDb, hKD, χ, by simpa using hχ, hχc, hχsupp, hχ1⟩

private theorem homtrunc_A3_cutoff_gradient_zero {n : ℕ} {K : Set (PParabolic.Space n)}
    {χ : PParabolic.Space n → ℝ} (hχ1 : ∀ᶠ x in 𝓝ˢ K, χ x = 1)
    {x : PParabolic.Space n} (hx : x ∈ K) :
    PParabolic.HilbertVec.ofVec (fun i => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
  have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
    eventually_nhdsSet_iff_forall.1 hχ1 x hx
  have hd : fderiv ℝ χ x = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
  apply PiLp.ext
  intro i
  change (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [hd]
  simp

private theorem homtrunc_A3_level_local {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) (c : ℝ)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) :
    ∀ᵐ x ∂volume, x ∈ K → z.val.fst x = c → z.val.snd x = 0 := by
  obtain ⟨D, hDo, hDb, hKD, χ, hχ, hχc, hχsupp, hχ1⟩ := homtrunc_A3_cutoff hK
  let q : PParabolic.Exponent := ⟨min p.val 2, by
    exact (lt_min_iff).2 ⟨p.one_lt, by norm_num⟩⟩
  let dχ : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    PParabolic.HilbertVec.ofVec (fun i => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec i))
  let gχ : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    χ x • z.val.snd x + z.val.fst x • dχ x
  have hA2 := PParabolic.FunctionSpaces.Internal.homtrunc_A2 p z D hDb hDo χ hχ hχc hχsupp
  have hzero := PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_gradient_zero_on_level q
    hA2.1 hA2.2.1 hA2.2.2 c
  have hχone (x : PParabolic.Space n) (hx : x ∈ K) : χ x = 1 :=
    subset_of_mem_nhdsSet hχ1 hx
  have hdχzero (x : PParabolic.Space n) (hx : x ∈ K) : dχ x = 0 := by
    exact homtrunc_A3_cutoff_gradient_zero hχ1 hx
  filter_upwards [hzero] with x hxzero hxK hu
  have hvalue : χ x * z.val.fst x = c := by
    rw [hχone x hxK]
    simpa using hu
  have hgrad : gχ x = z.val.snd x := by
    simp [gχ, hχone x hxK, hdχzero x hxK]
  have hgzero := hxzero hvalue
  calc
    z.val.snd x = gχ x := hgrad.symm
    _ = 0 := by simpa only [gχ, dχ] using hgzero

/-- Centered positive parts have their strict-mask weak gradient on the whole
space; their value and gradient retain the source L2 and Lp bounds. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.homtrunc_A3 {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) (c : ℝ) :
    MemLp (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (z.val.fst x)) 2 volume ∧
    MemLp (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (z.val.fst : PParabolic.Space n → ℝ)
      (fun x => z.val.snd x)) p.q volume ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
      (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (z.val.fst x))
      (fun x => (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c (z.val.fst : PParabolic.Space n → ℝ)
        (fun y => z.val.snd y) x).toVec) ∧
    (∀ᵐ x ∂volume, z.val.fst x = c → z.val.snd x = 0) := by
  classical
  refine ⟨PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart (Lp.memLp z.val.fst) c,
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient (Lp.memLp z.val.fst).aestronglyMeasurable
      (Lp.memLp z.val.snd) c, ?_, ?_⟩
  · intro i φ hφ hcφ _
    let K : Set (PParabolic.Space n) := tsupport φ
    have hK : IsCompact K := hcφ.isCompact
    obtain ⟨D, hDo, hDb, hKD, χ, hχ, hχc, hχsupp, hχ1⟩ := Wiener.homtrunc_A3_cutoff hK
    let q : PParabolic.Exponent := ⟨min p.val 2, by
      exact (lt_min_iff).2 ⟨p.one_lt, by norm_num⟩⟩
    let dχ : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
      PParabolic.HilbertVec.ofVec (fun j => (fderiv ℝ χ x) (PParabolic.FunctionSpaces.Internal.basisVec j))
    let gχ : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
      χ x • z.val.snd x + z.val.fst x • dχ x
    have hA2 := PParabolic.FunctionSpaces.Internal.homtrunc_A2 p z D hDb hDo χ hχ hχc hχsupp
    have htr := PParabolic.FunctionSpaces.Internal.SobolevTruncation.global_centeredPositivePart q
      hA2.1 hA2.2.1 hA2.2.2 c
    have hχone (x : PParabolic.Space n) (hx : x ∈ K) : χ x = 1 :=
      subset_of_mem_nhdsSet hχ1 hx
    have hdχzero (x : PParabolic.Space n) (hx : x ∈ K) : dχ x = 0 :=
      Wiener.homtrunc_A3_cutoff_gradient_zero hχ1 hx
    have hleft :
        (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (χ x * z.val.fst x) *
          (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        (fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (z.val.fst x) *
          (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      funext x
      by_cases hx : x ∈ K
      · simp [hχone x hx]
      · have hnot : x ∉ tsupport (fun y : PParabolic.Space n =>
            (fderiv ℝ φ y) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
          intro hm
          exact hx ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i) (f := φ)) hm)
        have hφi : (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
          change (fun y : PParabolic.Space n => (fderiv ℝ φ y) (PParabolic.FunctionSpaces.Internal.basisVec i)) x = 0
          exact image_eq_zero_of_notMem_tsupport (f := fun y : PParabolic.Space n =>
            (fderiv ℝ φ y) (PParabolic.FunctionSpaces.Internal.basisVec i)) hnot
        simp [hφi]
    have hright :
        (fun x => (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c
          (fun y => χ y * z.val.fst y) gχ x).toVec i * φ x) =
        (fun x => (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c
          (z.val.fst : PParabolic.Space n → ℝ) (fun y => z.val.snd y) x).toVec i * φ x) := by
      funext x
      by_cases hx : x ∈ K
      · have hχx : χ x * z.val.fst x = z.val.fst x := by rw [hχone x hx]; ring
        have hgχx : gχ x = z.val.snd x := by
          simp [gχ, hχone x hx, hdχzero x hx]
        by_cases hlt : c < z.val.fst x <;>
          simp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, hχx, hgχx, hlt]
      · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hφx]
    have hsource := htr.2.2 i φ hφ hcφ (subset_univ _)
    calc
      _ = ∫ x in Set.univ,
          (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart c (χ x * z.val.fst x)) *
            (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume := by rw [hleft]
      _ = -∫ x in Set.univ,
          (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c
            (fun y => χ y * z.val.fst y) gχ x).toVec i * φ x ∂volume := hsource
      _ = -∫ x in Set.univ,
          (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c
            (z.val.fst : PParabolic.Space n → ℝ) (fun y => z.val.snd y) x).toVec i * φ x ∂volume := by
            rw [hright]
  · let K : ℕ → Set (PParabolic.Space n) := fun m => Metric.closedBall 0 (m : ℝ)
    have hlocal (m : ℕ) :
        ∀ᵐ x ∂volume, x ∈ K m → z.val.fst x = c → z.val.snd x = 0 :=
      Wiener.homtrunc_A3_level_local p z c (by
        simpa only [K] using (isCompact_closedBall (0 : PParabolic.Space n) (m : ℝ)))
    have hall : ∀ᵐ x ∂volume, ∀ m : ℕ,
        x ∈ K m → z.val.fst x = c → z.val.snd x = 0 := ae_all_iff.2 hlocal
    filter_upwards [hall] with x hx
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hxK : x ∈ K m := by
      change dist x 0 ≤ (m : ℝ)
      simpa only [dist_zero_right] using hm.le
    exact hx m hxK

end Wiener
