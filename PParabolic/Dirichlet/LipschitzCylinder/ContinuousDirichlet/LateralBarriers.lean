/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
public import PParabolic.Elliptic.PoissonTimeData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.LateralCapData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.BottomBarriers
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.StrictCap
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison


theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_two_sided_lateral_boundary_barriers {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a d t0 : ℝ) (had : a < d) (ht0 : t0 ∈ Ioo a d)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier D)
    (N : Set (PParabolic.Space n × ℝ)) (hN : N ∈ 𝓝 (x0,t0)) (M : ℝ) :
    ∃ (r : ℝ) (g : PParabolic.Space n → ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
      (v : PParabolic.Space n → ℝ) (A L : ℝ),
      0 < r ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-x0) < s → g x = 0) ∧
      (∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1) ∧
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧ (∀ x ∈ D, 0 < v x) ∧
      0 ≤ A ∧ 0 ≤ L ∧ L ≤ A^(p.val-1) ∧
      let B := fun z : PParabolic.Space n × ℝ => A*v z.1+L*|z.2-t0|
      ContinuousOn B (closure D ×ˢ Icc a d) ∧ B (x0,t0) = 0 ∧
      (∀ z ∈ closure D ×ˢ Icc a d, 0 ≤ B z) ∧
      PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun z => -B z) ∧
      (∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N, M ≤ B z) := by
  obtain ⟨ρ,hρ,hρN⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small (x0,t0) hN
  let r : ℝ := ρ/2
  let η : ℝ := min r ((t0-a)/2)
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min hr (by linarith [ht0.1])
  have hηr : η ≤ r := min_le_left _ _
  have hηtime : η ≤ (t0-a)/2 := min_le_right _ _
  obtain ⟨L,hL0,hML,A,hA0,hAL,hMAraw⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_lateral_cap_parameters p 1 η M (by norm_num) hη
  have hMA : M ≤ A := by
    simpa only [mul_one] using hMAraw
  obtain ⟨g,b,v,hg,hg01,hgzero,hgone,htrace,hpoisson,hvae,hvC,hvboundary,
      hvx0,hvnonneg,hvpos,hvfar,hstrict⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_strict_lateral_poisson_cap hn p hp hp2 D hD hDc hDb hDl x0 hx0 r hr
  let B : PParabolic.Space n × ℝ → ℝ := fun z => A*v z.1+L*|z.2-t0|
  have hsign := hstrict a d 0 0 A L t0 had hA0 hL0 hAL
  have hspaceTimeBall (x : PParabolic.Space n) (t : ℝ)
      (hx : PParabolic.spatialLength (x-x0) < r) (ht : |t-t0| < r) :
      (x,t) ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) ρ := by
    change Real.sqrt (PParabolic.spatialLength (x-x0)^2+(t-t0)^2) < ρ
    apply (Real.sqrt_lt' hρ).mpr
    have hx0' : 0 ≤ PParabolic.spatialLength (x-x0) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have ht0' : 0 ≤ |t-t0| := abs_nonneg _
    have hxsq : PParabolic.spatialLength (x-x0)^2 ≤ r^2 :=
      pow_le_pow_left₀ hx0' hx.le 2
    have htsq : |t-t0|^2 ≤ r^2 :=
      pow_le_pow_left₀ ht0' ht.le 2
    rw [sq_abs] at htsq
    dsimp [r] at hxsq htsq
    nlinarith only [hxsq,htsq,sq_pos_of_pos hρ]
  have hvContinuous : ContinuousOn (fun z : PParabolic.Space n × ℝ => v z.1)
      (closure D ×ˢ Icc a d) := by
    exact hvC.comp continuous_fst.continuousOn (by
      intro z hz
      exact hz.1)
  have hspaceContinuous : ContinuousOn (fun z : PParabolic.Space n × ℝ => A*v z.1)
      (closure D ×ˢ Icc a d) := by
    exact continuousOn_const.mul hvContinuous
  have htimeContinuous : Continuous (fun z : PParabolic.Space n × ℝ => L*|z.2-t0|) := by
    fun_prop
  refine ⟨r,g,b,v,A,L,hr,hg,hg01,hgzero,hgone,htrace,hpoisson,hvae,hvC,
    hvboundary,hvpos,hA0,hL0,hAL,?_,?_,?_,?_,?_,?_⟩
  · apply ContinuousOn.congr (hspaceContinuous.add htimeContinuous.continuousOn)
    intro z hz
    rfl
  · simp [hvx0]
  · intro z hz
    change 0 ≤ A*v z.1+L*|z.2-t0|
    exact add_nonneg (mul_nonneg hA0 (hvnonneg z.1 hz.1))
      (mul_nonneg hL0 (abs_nonneg _))
  · simpa [B] using hsign.2.2.1
  · convert hsign.2.2.2.1 using 1
    · ext z
      dsimp [B]
      ring
  · intro z hz
    rcases hz.1 with hzbottom | hzside
    · rcases hzbottom with ⟨hx,hxTime⟩
      have hzTime : z.2 = a := Set.mem_singleton_iff.mp hxTime
      have hηbottom : η ≤ t0-a := by linarith [hηtime]
      have htime : η ≤ |z.2-t0| := by
        rw [hzTime, abs_of_neg (by linarith [ht0.1])]
        linarith [hηbottom]
      change M ≤ A*v z.1+L*|z.2-t0|
      calc
        M ≤ L*η := hML
        _ ≤ L*|z.2-t0| := mul_le_mul_of_nonneg_left htime hL0
        _ ≤ A*v z.1+L*|z.2-t0| :=
          le_add_of_nonneg_left (mul_nonneg hA0 (hvnonneg z.1 hx))
    · rcases hzside with ⟨hx,ht⟩
      by_cases hfar : r ≤ PParabolic.spatialLength (z.1-x0)
      · have hvlarge : 1 ≤ v z.1 := hvfar z.1 hx hfar
        change M ≤ A*v z.1+L*|z.2-t0|
        calc
          M ≤ A := hMA
          _ ≤ A*v z.1 := by
            calc
              A = A*1 := by rw [mul_one]
              _ ≤ A*v z.1 := mul_le_mul_of_nonneg_left hvlarge hA0
          _ ≤ A*v z.1+L*|z.2-t0| :=
            le_add_of_nonneg_right (mul_nonneg hL0 (abs_nonneg _))
      · have hnear : PParabolic.spatialLength (z.1-x0) < r := lt_of_not_ge hfar
        have htime : η ≤ |z.2-t0| := by
          by_contra htime
          have htclose : |z.2-t0| < r :=
            lt_of_lt_of_le (lt_of_not_ge htime) hηr
          exact hz.2 (hρN (hspaceTimeBall z.1 z.2 hnear htclose))
        change M ≤ A*v z.1+L*|z.2-t0|
        calc
          M ≤ L*η := hML
          _ ≤ L*|z.2-t0| := mul_le_mul_of_nonneg_left htime hL0
          _ ≤ A*v z.1+L*|z.2-t0| :=
            le_add_of_nonneg_left
              (mul_nonneg hA0 (hvnonneg z.1 (frontier_subset_closure hx)))

end Wiener.Comparison
