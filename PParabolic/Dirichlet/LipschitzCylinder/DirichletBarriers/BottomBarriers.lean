/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

private theorem weakSupersolution_restrict_univ {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (h : PParabolic.IsWeakSupersolution p Set.univ u) :
    PParabolic.IsWeakSupersolution p U u := by
  rcases h with ⟨hlocal,G,hcoh,hineq⟩
  refine ⟨⟨hlocal.1.mono_measure (Measure.restrict_mono (subset_univ U) le_rfl),?_⟩,
    G,⟨hcoh.1.mono_measure (Measure.restrict_mono (subset_univ U) le_rfl),?_⟩,?_⟩
  · intro D hD b T hbt hc hs
    exact hlocal.2 D hD b T hbt hc (hs.trans (subset_univ _))
  · intro D hD b T hbt hc hs
    exact hcoh.2 D hD b T hbt hc (hs.trans (subset_univ _))
  · intro φ hφ
    let ψ : PParabolic.Analysis.smoothTestSubmodule (Set.univ : Set (PParabolic.Space n × ℝ)) :=
      ⟨φ.val,φ.property.1,φ.property.2.1,subset_univ _⟩
    have hInt : (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hs => hz (φ.property.2.2 hs))
    rw [hInt]
    simpa only [Measure.restrict_univ] using hineq ψ hφ

private theorem weakSubsolution_restrict_univ {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (h : PParabolic.IsWeakSubsolution p Set.univ u) :
    PParabolic.IsWeakSubsolution p U u := by
  rcases h with ⟨hlocal,G,hcoh,hineq⟩
  refine ⟨⟨hlocal.1.mono_measure (Measure.restrict_mono (subset_univ U) le_rfl),?_⟩,
    G,⟨hcoh.1.mono_measure (Measure.restrict_mono (subset_univ U) le_rfl),?_⟩,?_⟩
  · intro D hD b T hbt hc hs
    exact hlocal.2 D hD b T hbt hc (hs.trans (subset_univ _))
  · intro D hD b T hbt hc hs
    exact hcoh.2 D hD b T hbt hc (hs.trans (subset_univ _))
  · intro φ hφ
    let ψ : PParabolic.Analysis.smoothTestSubmodule (Set.univ : Set (PParabolic.Space n × ℝ)) :=
      ⟨φ.val,φ.property.1,φ.property.2.1,subset_univ _⟩
    have hInt : (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hs => hz (φ.property.2.2 hs))
    rw [hInt]
    simpa only [Measure.restrict_univ] using hineq ψ hφ

theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_future_bottom_boundary_barriers {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a d : ℝ) (had : a < d)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ closure D)
    (r η M : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
      let B := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L
      Continuous B ∧ B (x0,a) = 0 ∧
      PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun z => -B z) ∧
      (∀ z, a ≤ z.2 → 0 ≤ B z) ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d),
        (r ≤ PParabolic.spatialLength (z.1-x0) ∨ η ≤ z.2-a) → M ≤ B z) := by
  have _had_ne_d : a ≠ d := ne_of_lt had
  have _hx0_mem : x0 ∈ closure D := hx0
  obtain ⟨K,L,hK,hL,hKr,hflux,hLη⟩ := PParabolic.Equation.Internal.Comparison.exists_bottom_power_parameters n p r η M hr hη
  let B := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L
  have hweak := PParabolic.Equation.Internal.Comparison.bottom_power_barrier_weak_signs hn p x0 a K L hK hflux
  have hSup := Wiener.Comparison.weakSupersolution_restrict_univ p (D ×ˢ Ioo a d) B hweak.1
  have hSub := Wiener.Comparison.weakSubsolution_restrict_univ p (D ×ˢ Ioo a d)
    (fun z => -B z) hweak.2.1
  have hL0 : 0 ≤ L := (mul_nonneg (Nat.cast_nonneg n)
    (Real.rpow_nonneg (mul_nonneg hK (le_of_lt
      (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)))) _)).trans hflux
  refine ⟨K,L,hK,hL,hflux,?_,hweak.2.2.2.1,hSup,hSub,hweak.2.2.2.2,?_⟩
  · exact (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L).continuous
  · intro z hz hsep
    have ha : a ≤ z.2 := by
      rcases hz with hz | hz
      · exact (Set.mem_singleton_iff.mp hz.2).symm ▸ le_rfl
      · exact hz.2.1
    let q : ℝ := p.val/(p.val-1)
    have hq : 1 < q := PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p
    have hx0' : 0 ≤ PParabolic.spatialLength (z.1-x0) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hKterm : 0 ≤ K*PParabolic.spatialLength (z.1-x0)^q :=
      mul_nonneg hK (Real.rpow_nonneg hx0' _)
    change M ≤ K*PParabolic.spatialLength (z.1-x0)^q + L*(z.2-a)
    rcases hsep with hrz | htime
    · have hrad : r^q ≤ PParabolic.spatialLength (z.1-x0)^q :=
        Real.rpow_le_rpow hr.le hrz (le_trans zero_le_one hq.le)
      exact (hKr.trans (mul_le_mul_of_nonneg_left hrad hK)).trans
        (le_add_of_nonneg_right (mul_nonneg hL (sub_nonneg.mpr ha)))
    · exact (hLη.trans (mul_le_mul_of_nonneg_left htime hL)).trans
        (le_add_of_nonneg_left hKterm)

end Wiener.Comparison
