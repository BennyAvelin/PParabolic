/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Harnack.Selection.SourceStatements
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection
namespace Wiener.Selection.Hot
end Wiener.Selection.Hot


/-!
# Source compositions for the hot stopping-cover argument
-/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Wiener.Selection.Hot

private theorem composition_cylinder_volume_scale {n : ℕ} (p ζ : ℝ)
    (hζ : 0 < ζ) (z : PParabolic.HilbertVec n × ℝ) (a r : ℝ)
    (ha : 0 < a) (hr : 0 < r) :
    volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (a*r)) = ENNReal.ofReal (a^((n:ℝ)+p)) *
      volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) := by
  have _ := hζ
  have htime : ENNReal.ofReal
      ((z.2+ζ^(2-p)*(a*r)^p)-(z.2-ζ^(2-p)*(a*r)^p)) =
      ENNReal.ofReal (a^p) * ENNReal.ofReal
        ((z.2+ζ^(2-p)*r^p)-(z.2-ζ^(2-p)*r^p)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
    congr 1
    rw [Real.mul_rpow ha.le hr.le]
    ring
  unfold PParabolic.Regularity.Internal.Selection.Hot.cylinder
  rw [Measure.volume_eq_prod (PParabolic.HilbertVec n) ℝ, Measure.prod_prod,
    Measure.prod_prod, Measure.addHaar_ball_mul_of_pos volume z.1 ha r,
    Measure.addHaar_ball_center volume z.1 r, Real.volume_Ioo,
    Real.volume_Ioo, htime]
  have hdim : Module.finrank ℝ (PParabolic.HilbertVec n) = n := finrank_euclideanSpace_fin
  rw [hdim, Real.rpow_add ha, Real.rpow_natCast,
    ENNReal.ofReal_mul (pow_nonneg ha.le n)]
  ring

private theorem relative_volume_composition {n : ℕ} (_hn : 2 ≤ n) :
    ∃ cQ : ℝ, 0 < cQ ∧ cQ = (2:ℝ)^(-(n:ℝ)-1) ∧
      ∀ (p : ℝ), 1 < p → ∀ (ζ : ℝ), 0 < ζ →
      ∀ (x0 : PParabolic.HilbertVec n) (R0 t0 T0 ρ : ℝ),
        0 < ρ → ρ ≤ R0/20 →
        ρ ≤ ζ ^ ((p-2)/p) * T0 ^ (1/p) / 20 → 0 < T0 →
        ∀ (z : PParabolic.HilbertVec n × ℝ), z ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 →
        ∀ (r : ℝ), 0 < r → r ≤ 5*ρ →
          ENNReal.ofReal cQ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) ≤
            volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) := by
  refine ⟨(2:ℝ)^(-(n:ℝ)-1), PParabolic.Regularity.Internal.Selection.Hot.hot_relative_volume_coefficient_pos n, rfl, ?_⟩
  intro p hp ζ hζ x0 R0 t0 T0 ρ hρ hρR hρT hT z hz r hr hrρ
  rcases PParabolic.Regularity.Internal.Selection.Hot.relative_volume_source p ζ hp hζ x0 R0 t0 T0 ρ hρ hρR hρT hT
      z hz r hr hrρ with ⟨_, _, _, _, _, _, hrelative⟩
  exact hrelative

theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.whitney_paragraph_source {n : ℕ} (_hn : 2 ≤ n)
    (p ζ ρ δ : ℝ) (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (hδ : 0 < δ) (_hδ1 : δ < 1)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hT : 0 < T0)
    (hρbound : ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hne : PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E ≠
      PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hnolarge : ∀ y ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0,
      ¬PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ⊆
        PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) :
    let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
    let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
    let az := fun z : D => sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))
    volume (E \ D) = 0 ∧
      ∃ r : D → ℝ,
        (∀ z, 0 < az z ∧ az z ≤ ρ/4 ∧ az z/5 < r z ∧
          r z < az z/4 ∧ r z < ρ/16) ∧
        D ⊆ ⋃ z : D, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∧
        (∀ z, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q ⊆ D) ∧
        (∀ z, ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) ∧
          PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E η ≤ ENNReal.ofReal δ) ∧
        ∃ I : Set D, I.Countable ∧
          I.PairwiseDisjoint (fun z => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z)) ∧
          D ⊆ ⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) ∧
          (∀ z ∈ I,
            volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) ≤
              ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ∧
            ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ≤
              ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ) *
                volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z))) ∧
          (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val))) ≤
            ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) *
              (∑' z : I,
                volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ∧
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) *
            (∑' z : I,
              volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ≤
            ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) * volume D ∧
          volume E ≤
            ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ) *
              volume D := by
  classical
  intro Q D az
  have h20 : (0:ℝ) < 20 := by norm_num
  have hρ20 : 20*ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p)) := by
    nlinarith [(le_div_iff₀ h20).mp hρbound]
  have hR : 0 < R0 := by
    have hmin : 0 < min R0 (ζ^((p-2)/p)*T0^(1/p)) := by linarith
    exact lt_of_lt_of_le hmin (min_le_left _ _)
  have hmax := PParabolic.Regularity.Internal.Selection.Hot.maximal_set_and_density p ζ hp hζ x0 R0 t0 T0 ρ δ
    hR hT hρ hδ (by linarith) E hE hEQ
  have hED : volume (E \ D) = 0 := hmax.2.2.1
  have hwhit := PParabolic.Regularity.Internal.Selection.Hot.relative_whitney_charge_source p ζ hp hζ x0 R0 t0 T0 ρ δ
    hT hρ hρbound hδ (by linarith) E hE hEQ hne hnolarge
  rcases hwhit with ⟨r, hr, hsub, hboundary, I, hcount, hdisj, hcover,
    hcharges, hsum1, hsum2, hfinal⟩
  have hfull : D ⊆ ⋃ z : D, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) := by
    intro w hw
    let z : D := ⟨w, hw⟩
    refine Set.mem_iUnion.mpr ⟨z, ?_⟩
    have hrz : 0 < r z := by linarith [(hr z).1, (hr z).2.2.1]
    have hwidth : 0 < ζ^(2-p) * (r z)^p :=
      mul_pos (Real.rpow_pos_of_pos hζ _) (Real.rpow_pos_of_pos hrz _)
    change w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z)
    change w.1 ∈ Metric.ball w.1 (r z) ∧
      w.2 ∈ Ioo (w.2 - ζ^(2-p)*(r z)^p) (w.2 + ζ^(2-p)*(r z)^p)
    constructor
    · simpa only [Metric.mem_ball, dist_self] using hrz
    · exact ⟨by linarith, by linarith⟩
  refine ⟨hED, r, ?_, hfull, hsub, hboundary, I, hcount, hdisj, hcover,
    hcharges, hsum1, hsum2, hfinal⟩
  intro z
  rcases hr z with ⟨haz, hazρ, hlow, hupp⟩
  refine ⟨haz, hazρ, hlow, hupp, ?_⟩
  linarith

theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.small_qualifying_chain_source {n : ℕ} (_hn : 2 ≤ n)
    (p ζ ρ δ : ℝ) (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (hδ : 0 < δ) (_hδ1 : δ < 1)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hT : 0 < T0)
    (hρbound : ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (y : PParabolic.HilbertVec n × ℝ) (hy : y ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (z : ((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) :
      Set (PParabolic.HilbertVec n × ℝ)) → PParabolic.HilbertVec n × ℝ)
    (r : ((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) :
      Set (PParabolic.HilbertVec n × ℝ)) → ℝ)
    (hz : ∀ η, z η ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hr : ∀ η, 0 < r η ∧ r η < ρ/8)
    (hη : ∀ η, η.val ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η))
    (hqual : ∀ η,
      ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) <
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η))) :
    let d : ℝ := (n:ℝ)+p
    let cQ : ℝ := (2:ℝ)^(-(n:ℝ)-1)
    let A := PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
    ∃ I : Set A, I.Countable ∧
      I.PairwiseDisjoint (fun η => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) ∧
      I.PairwiseDisjoint (fun η => E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) ∧
      A ⊆ ⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (15*r η) ∧
      (∀ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η) ⊆ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ∧
      ENNReal.ofReal ((15:ℝ)^(-d)*δ) * volume A ≤
        ENNReal.ofReal ((15:ℝ)^(-d)*δ) *
          (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val))) ∧
      ENNReal.ofReal (cQ*(60:ℝ)^(-d)*δ) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ≤
        ENNReal.ofReal ((15:ℝ)^(-d)*δ) * volume A ∧
      ENNReal.ofReal δ *
        (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) <
          ∑' η : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val)) ∧
      ENNReal.ofReal δ *
        (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) =
          ENNReal.ofReal ((15:ℝ)^(-d)*δ) *
            (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val))) ∧
      (∑' η : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val))) ≤
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ∧
      ENNReal.ofReal ((15:ℝ)^(-d)*δ) * volume A ≤
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ∧
      ENNReal.ofReal (cQ*(60:ℝ)^(-d)*δ) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ≤
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
  classical
  intro d cQ A
  obtain ⟨I, hcount, hdisj, hcover, hinside, hstrict, hscale,
    hsumMid, hcharge, hfinal⟩ :=
      PParabolic.Regularity.Internal.Selection.Hot.small_qualifying_charge_source p ζ ρ δ hp hζ hρ hδ x0 R0 t0 T0 hT
        hρbound E hE y hy z r hz hr hη hqual
  have hnumdisj : I.PairwiseDisjoint
      (fun η => E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) := by
    intro η hηI ξ hξI hne
    exact (hdisj hηI hξI hne).mono inter_subset_right inter_subset_right
  have hcoverMeasure : volume A ≤
      ∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val)) := by
    calc
      volume A ≤ volume (⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (15*r η)) :=
        measure_mono hcover
      _ ≤ ∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val)) :=
        measure_biUnion_le volume hcount _
  have hweightedCover :
      ENNReal.ofReal ((15:ℝ)^(-d)*δ) * volume A ≤
        ENNReal.ofReal ((15:ℝ)^(-d)*δ) *
          (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val))) :=
    mul_le_mul_right hcoverMeasure _
  have h20 : (0:ℝ) < 20 := by norm_num
  have hρ20 : 20*ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p)) := by
    nlinarith [(le_div_iff₀ h20).mp hρbound]
  have hρR : ρ ≤ R0/20 := (le_div_iff₀ h20).2
    (by nlinarith [hρ20.trans (min_le_left R0 (ζ^((p-2)/p)*T0^(1/p)))])
  have hρT : ρ ≤ ζ^((p-2)/p)*T0^(1/p)/20 := (le_div_iff₀ h20).2
    (by nlinarith [hρ20.trans (min_le_right R0 (ζ^((p-2)/p)*T0^(1/p)))])
  have hquarterScale :
      volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4)) =
        ENNReal.ofReal ((4:ℝ)^(-d)) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
    have hscale := Wiener.Selection.Hot.composition_cylinder_volume_scale p ζ hζ y (1/4) ρ
      (by norm_num) hρ
    rw [show (1/4:ℝ)*ρ = ρ/4 by ring] at hscale
    simpa only [Real.rpow_neg_eq_inv_rpow, inv_eq_one_div] using hscale
  have hrelative := PParabolic.Regularity.Internal.Selection.Hot.relative_volume_source p ζ hp hζ x0 R0 t0 T0 ρ
    hρ hρR hρT hT y hy (ρ/4) (by linarith) (by linarith)
  rcases hrelative with ⟨_, _, _, _, _, _, hrelative⟩
  have hrelativeA :
      ENNReal.ofReal cQ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4)) ≤ volume A := by
    simpa only [cQ, A] using hrelative
  have hrealCoeff :
      (15:ℝ)^(-d)*δ*(2:ℝ)^(-(n:ℝ)-1)*(4:ℝ)^(-d) =
        (2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-d)*δ := by
    calc
      _ = (2:ℝ)^(-(n:ℝ)-1) *
          ((15:ℝ)^(-d)*(4:ℝ)^(-d))*δ := by ring
      _ = (2:ℝ)^(-(n:ℝ)-1) * ((15:ℝ)*(4:ℝ))^(-d)*δ := by
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 15)
          (by norm_num : (0:ℝ) ≤ 4)]
      _ = (2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-d)*δ := by norm_num
  have hcoeff :
      ENNReal.ofReal ((15:ℝ)^(-d)*δ) * ENNReal.ofReal cQ *
          ENNReal.ofReal ((4:ℝ)^(-d)) =
        ENNReal.ofReal (cQ*(60:ℝ)^(-d)*δ) := by
    have hcoeff' : ENNReal.ofReal (cQ*(60:ℝ)^(-d)*δ) =
        ENNReal.ofReal (((15:ℝ)^(-d)*δ)*cQ*(4:ℝ)^(-d)) := by
      congr 1
      exact hrealCoeff.symm
    have hcoeff'' : ENNReal.ofReal (((15:ℝ)^(-d)*δ)*cQ*(4:ℝ)^(-d)) =
        ENNReal.ofReal ((15:ℝ)^(-d)*δ) * ENNReal.ofReal cQ *
          ENNReal.ofReal ((4:ℝ)^(-d)) := by
      rw [ENNReal.ofReal_mul (by positivity :
        0 ≤ ((15:ℝ)^(-d)*δ)*cQ)]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (15:ℝ)^(-d)*δ)]
    exact hcoeff''.symm.trans hcoeff'.symm
  have hweightedRelative :
      ENNReal.ofReal ((15:ℝ)^(-d)*δ) *
          (ENNReal.ofReal cQ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4))) ≤
        ENNReal.ofReal ((15:ℝ)^(-d)*δ) * volume A :=
    mul_le_mul_right hrelativeA _
  have hsecond :
      ENNReal.ofReal (cQ*(60:ℝ)^(-d)*δ) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ≤
        ENNReal.ofReal ((15:ℝ)^(-d)*δ) * volume A := by
    calc
      _ = (ENNReal.ofReal ((15:ℝ)^(-d)*δ) * ENNReal.ofReal cQ *
          ENNReal.ofReal ((4:ℝ)^(-d))) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
        rw [← hcoeff]
      _ = ENNReal.ofReal ((15:ℝ)^(-d)*δ) *
          (ENNReal.ofReal cQ *
            (ENNReal.ofReal ((4:ℝ)^(-d)) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ))) := by
        ring
      _ = ENNReal.ofReal ((15:ℝ)^(-d)*δ) *
          (ENNReal.ofReal cQ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4))) := by
        rw [← hquarterScale]
      _ ≤ _ := hweightedRelative
  exact ⟨I, hcount, hdisj, hnumdisj, hcover, hinside, hweightedCover,
    hsecond, hstrict, hscale, hsumMid, hcharge, hfinal⟩

end Wiener.Selection.Hot

end
