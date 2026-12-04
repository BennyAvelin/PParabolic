/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Harnack.Selection.Geometry
public import PParabolic.Regularity.Harnack.Selection.Intervals
namespace Wiener
end Wiener
namespace Wiener.Selection
end Wiener.Selection
namespace Wiener.Selection.Hot
end Wiener.Selection.Hot

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Selection.Hot

private theorem source_distance_lt_of_mem_cylinder {n : ℕ} (p ζ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (z w : PParabolic.HilbertVec n × ℝ) (r : ℝ)
    (hr : 0 < r) (hw : w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) :
    PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w < r := by
  have hp0 : 0 < p := by linarith
  have htime : |z.2-w.2| < ζ^(2-p)*r^p := by
    rw [abs_lt]
    constructor <;> linarith [hw.2.1, hw.2.2]
  have hpow : (ζ^((p-2)/p)*|z.2-w.2|^(1/p))^p = ζ^(p-2)*|z.2-w.2| := by
    rw [Real.mul_rpow (Real.rpow_nonneg hζ.le _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hζ.le, ← Real.rpow_mul (abs_nonneg _)]
    have heq : ((p-2)/p)*p = p-2 := by field_simp
    have heq' : (1/p)*p = 1 := by field_simp
    rw [heq, heq', Real.rpow_one]
  have hcancel : ζ^(p-2)*ζ^(2-p)=1 := by rw [← Real.rpow_add hζ]; simp
  have hh := mul_lt_mul_of_pos_left htime (Real.rpow_pos_of_pos hζ (p-2))
  rw [← mul_assoc, hcancel, one_mul, ← hpow] at hh
  have hroot := (Real.rpow_lt_rpow_iff
    (mul_nonneg (Real.rpow_nonneg hζ.le _) (Real.rpow_nonneg (abs_nonneg _) _)) hr.le hp0).mp hh
  apply max_lt_iff.mpr
  exact ⟨by simpa only [Metric.mem_ball, dist_comm] using hw.1, hroot⟩

private theorem source_mem_cylinder_of_distance_lt {n : ℕ} (p ζ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (z w : PParabolic.HilbertVec n × ℝ) (r : ℝ)
    (hr : 0 < r) (hw : PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w < r) :
    w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r := by
  have hp0 : 0 < p := by linarith
  have hpow := (Real.rpow_lt_rpow_iff
    (mul_nonneg (Real.rpow_nonneg hζ.le _) (Real.rpow_nonneg (abs_nonneg _) _)) hr.le hp0).mpr
      (max_lt_iff.mp hw).2
  rw [Real.mul_rpow (Real.rpow_nonneg hζ.le _) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul hζ.le, ← Real.rpow_mul (abs_nonneg _)] at hpow
  have hp_cancel : ((p - 2) / p) * p = p - 2 := by field_simp
  have ht_cancel : (1 / p) * p = 1 := by field_simp
  rw [hp_cancel, ht_cancel, Real.rpow_one] at hpow
  have htime := mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hζ (2-p))
  have hcancel : ζ^(2-p) * ζ^(p-2) = 1 := by
    rw [← Real.rpow_add hζ]
    simp
  rw [← mul_assoc, hcancel, one_mul] at htime
  have htime' := abs_lt.mp htime
  refine ⟨?_, ?_, ?_⟩
  · change dist w.1 z.1 < r
    simpa only [dist_comm] using (max_lt_iff.mp hw).1
  · linarith [htime'.2]
  · linarith [htime'.1]

private theorem source_cylinder_shrinks {n : ℕ} (p ζ : ℝ)
    (hp : 1 < p) (_hζ : 0 < ζ) (z : PParabolic.HilbertVec n × ℝ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ r > 0, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r ⊆ Metric.ball z ε := by
  have hp0 : 0 < p := by linarith
  have hl : Tendsto (fun r : ℝ => ζ^(2-p)*r^p) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => ζ^(2-p)*r^p) 0 :=
      (Real.continuous_rpow_const hp0.le).continuousAt.const_mul _
    simpa only [Real.zero_rpow hp0.ne', mul_zero] using
      (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r < ε ∧ ζ^(2-p)*r^p < ε := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds,
      hl.eventually (eventually_lt_nhds hε)] with r hr hrε htε
    exact ⟨hr, hrε, htε⟩
  obtain ⟨r, hr, hrε, htε⟩ := hev.exists
  refine ⟨r, hr, ?_⟩
  intro w hw
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨lt_trans hw.1 hrε, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hw.2.1, hw.2.2]

private theorem source_cylinder_mono {n : ℕ} (p ζ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (z : PParabolic.HilbertVec n × ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z a ⊆ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z b := by
  have hm := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ha hab (by linarith : 0 ≤ p))
    (Real.rpow_nonneg hζ.le (2-p))
  intro w hw
  refine ⟨Metric.ball_subset_ball hab hw.1, ?_⟩
  constructor <;> linarith [hw.2.1, hw.2.2]

private theorem source_cylinder_symm {n : ℕ} (p ζ : ℝ)
    (z w : PParabolic.HilbertVec n × ℝ) (r : ℝ)
    (hw : w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) : z ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ w r := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Metric.mem_ball, dist_comm] using hw.1
  · linarith [hw.2.2]
  · linarith [hw.2.1]

private theorem source_cylinder_comp {n : ℕ} (p ζ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (z w v : PParabolic.HilbertVec n × ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z a) (hv : v ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ w b) :
    v ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (a+b) := by
  have hm := mul_le_mul_of_nonneg_left
    (Real.add_rpow_le_rpow_add ha hb hp.le)
    (Real.rpow_nonneg hζ.le (2-p))
  refine ⟨?_, ?_, ?_⟩
  · change dist v.1 z.1 < a+b
    have hwa : dist w.1 z.1 < a := by simpa only [Metric.mem_ball] using hw.1
    have hvb : dist v.1 w.1 < b := by simpa only [Metric.mem_ball] using hv.1
    exact lt_of_le_of_lt (dist_triangle v.1 w.1 z.1)
      (by linarith)
  · nlinarith [hw.2.1, hv.2.1]
  · nlinarith [hw.2.2, hv.2.2]

private theorem source_cylinder_center_mem {n : ℕ} (p ζ : ℝ)
    (hζ : 0 < ζ) (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) (hr : 0 < r) :
    z ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r := by
  have ht := mul_pos (Real.rpow_pos_of_pos hζ (2-p)) (Real.rpow_pos_of_pos hr p)
  exact ⟨Metric.mem_ball_self hr, by constructor <;> linarith⟩

private theorem source_cylinder_isOpen {n : ℕ} (p ζ : ℝ)
    (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) :
    IsOpen (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) := by
  simpa [PParabolic.Regularity.Internal.Selection.Hot.cylinder] using
    (Metric.isOpen_ball (x := z.1) (ε := r)).prod
      (isOpen_Ioo (a := z.2 - ζ^(2-p)*r^p) (b := z.2 + ζ^(2-p)*r^p))

private theorem source_cylinder_volume_scale {n : ℕ} (p ζ : ℝ)
    (hζ : 0 < ζ) (z : PParabolic.HilbertVec n × ℝ) (a r : ℝ)
    (ha : 0 < a) (hr : 0 < r) :
    volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (a*r)) =
      ENNReal.ofReal (a^((n:ℝ)+p)) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) := by
  have _ := hζ
  have htime :
      ENNReal.ofReal ((z.2+ζ^(2-p)*(a*r)^p)-(z.2-ζ^(2-p)*(a*r)^p)) =
        ENNReal.ofReal (a^p) *
          ENNReal.ofReal ((z.2+ζ^(2-p)*r^p)-(z.2-ζ^(2-p)*r^p)) := by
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

private theorem source_cylinder_volume_finite {n : ℕ} (p ζ : ℝ)
    (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) :
    volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) ≠ ⊤ := by
  unfold PParabolic.Regularity.Internal.Selection.Hot.cylinder
  rw [Measure.volume_eq_prod (PParabolic.HilbertVec n) ℝ, Measure.prod_prod,
    Real.volume_Ioo]
  exact ENNReal.mul_ne_top measure_ball_ne_top ENNReal.ofReal_ne_top

private theorem source_relative_whitney_radii {n : ℕ} (p ζ ρ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (Q D : Set (PParabolic.HilbertVec n × ℝ)) (hD : IsOpen D) (hDQ : D ⊆ Q)
    (hne : D ≠ Q)
    (hnolarge : ∀ y ∈ Q, ¬PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q ⊆ D) :
    let az := fun z : D => sInf
      ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))
    ∃ r : D → ℝ,
      (∀ z, 0 < az z ∧ az z ≤ ρ/4 ∧ az z/5 < r z ∧ r z < az z/4) ∧
      (∀ z, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q ⊆ D) ∧
      (∀ z, ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) := by
  classical
  dsimp only
  let az := fun z : D => sInf
    ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))
  have hA : (Q \ D).Nonempty := by
    by_contra hA
    apply hne
    apply Subset.antisymm hDQ
    intro z hz
    by_contra hzD
    exact hA ⟨z, hz, hzD⟩
  have hlocal (z : D) :
      0 < az z ∧ az z ≤ ρ/4 ∧ az z/5 < az z*9/40 ∧ az z*9/40 < az z/4 ∧
      PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (az z*9/40) ∩ Q ⊆ D ∧
      ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*(az z*9/40)) := by
    let S := (fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D)
    have hSnonempty : S.Nonempty := hA.image _
    have hSbdd : BddBelow S := ⟨0, by
      rintro d ⟨w, hw, rfl⟩
      dsimp [PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance]
      positivity⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD z.val z.property
    obtain ⟨s, hs, hshrink⟩ := source_cylinder_shrinks p ζ hp hζ z.val ε hε
    have hsinf : s ≤ sInf S := (le_csInf_iff hSbdd hSnonempty).2 (by
      rintro d ⟨w, ⟨hwQ, hwD⟩, rfl⟩
      by_contra hds
      have hlt : PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w < s := lt_of_not_ge hds
      have hwc := source_mem_cylinder_of_distance_lt p ζ hp hζ z.val w s hs hlt
      exact (hwD (hball (hshrink hwc))))
    have hazpos : 0 < az z := by
      dsimp [az, S]
      exact lt_of_lt_of_le hs hsinf
    have hnear := hnolarge z.val (hDQ z.property)
    obtain ⟨w, hw, hwD⟩ := Set.not_subset.mp hnear
    have hdist : PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w < ρ/4 :=
      source_distance_lt_of_mem_cylinder p ζ hp hζ z.val w (ρ/4)
        (by linarith) hw.1
    have hmem : PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w ∈ S :=
      ⟨w, ⟨hw.2, hwD⟩, rfl⟩
    have hazsmall : az z ≤ ρ/4 := by
      dsimp [az, S]
      exact (csInf_le hSbdd hmem).trans hdist.le
    have hratio1 : az z/5 < az z*9/40 := by nlinarith [hazpos]
    have hratio2 : az z*9/40 < az z/4 := by nlinarith [hazpos]
    have hrho : az z*9/40 < ρ/16 := by nlinarith [hazpos, hazsmall, hρ]
    have hsub : PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (az z*9/40) ∩ Q ⊆ D := by
      intro v ⟨hvc, hvQ⟩
      by_contra hvD
      have hdistv := source_distance_lt_of_mem_cylinder p ζ hp hζ z.val v
        (az z*9/40) (by positivity) hvc
      have hmemv : PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val v ∈ S := ⟨v, ⟨hvQ, hvD⟩, rfl⟩
      have hmin := csInf_le hSbdd hmemv
      have hmin' : az z ≤ PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val v := by
        simpa only [az, S] using hmin
      linarith
    have heta : ∃ η ∈ Q \ D,
        η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*(az z*9/40)) := by
      have hlt : az z < 5*(az z*9/40) := by nlinarith [hazpos]
      have hlt' : sInf S < 5*(az z*9/40) := by simpa only [az, S] using hlt
      obtain ⟨d, hd, hds⟩ := (csInf_lt_iff hSbdd hSnonempty).mp hlt'
      obtain ⟨η, hη, rfl⟩ := hd
      exact ⟨η, hη, source_mem_cylinder_of_distance_lt p ζ hp hζ z.val η
        (5*(az z*9/40)) (by positivity) hds⟩
    exact ⟨hazpos, hazsmall, hratio1, hratio2, hsub, heta⟩
  let r : D → ℝ := fun z => az z*9/40
  refine ⟨r, ?_, ?_, ?_⟩
  · intro z
    exact ⟨(hlocal z).1, (hlocal z).2.1,
      by simpa only [r] using (hlocal z).2.2.1,
      by simpa only [r] using (hlocal z).2.2.2.1⟩
  · intro z
    simpa only [r] using (hlocal z).2.2.2.2.1
  · intro z
    simpa only [r] using (hlocal z).2.2.2.2.2

private theorem stopping_trichotomy_source {n : ℕ} (p : ℝ) (hp : 1 < p) :
    ∃ C0 c0 : ℝ, 0 < C0 ∧ 0 < c0 ∧
      ∀ (ζ : ℝ), 0 < ζ → ∀ (x0 : PParabolic.HilbertVec n) (R0 t0 T0 ρ δ : ℝ),
      0 < T0 → 0 < ρ → ρ ≤ min R0 (ζ ^ ((p-2)/p) * T0 ^ (1/p)) / 20 →
      0 < δ → δ < 1 → ∀ E : Set (PParabolic.HilbertVec n × ℝ), MeasurableSet E →
      E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 →
      let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
      let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
      let II := ∃ z w : PParabolic.HilbertVec n × ℝ, w ∈ Q ∧ PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w < 6*ρ ∧
        ENNReal.ofReal (c0*δ) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ)
      let III := D = Q ∧ ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) * volume Q ≤ volume E
      (volume E ≤ ENNReal.ofReal (C0*δ) * volume D ∨ II ∨ III) ∧
      (∀ A : ℝ, 1 ≤ A → δ ≤ (A*C0)⁻¹ →
        ENNReal.ofReal A * volume E ≤ volume D ∨ II ∨ III) := by
  exact PParabolic.Regularity.Internal.Selection.Hot.stopping_trichotomy (n := n) p hp

theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.relative_volume_source {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 ρ : ℝ)
    (hρ : 0 < ρ) (hρR : ρ ≤ R0/20)
    (hρT : ρ ≤ ζ ^ ((p-2)/p) * T0 ^ (1/p) / 20) (hT : 0 < T0)
    (z : PParabolic.HilbertVec n × ℝ) (hz : z ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (r : ℝ) (hr : 0 < r) (hrρ : r ≤ 5*ρ) :
    ∃ c : PParabolic.HilbertVec n,
      dist c z.1 ≤ r/2 ∧
      Metric.ball c (r/2) ⊆ Metric.ball z.1 r ∩ Metric.ball x0 R0 ∧
      volume (Metric.ball c (r/2)) = ENNReal.ofReal ((2:ℝ)^(-(n:ℝ))) *
        volume (Metric.ball z.1 r) ∧
      ζ^(2-p)*r^p ≤ T0/4 ∧
      ENNReal.ofReal (1/2:ℝ) * volume (Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p)) ≤
        volume (Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p) ∩ Ioo t0 (t0+T0)) ∧
      ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) ≤
        volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) := by
  exact PParabolic.Regularity.Internal.Selection.Hot.relative_volume p ζ hp hζ x0 R0 t0 T0 ρ hρ hρR hρT hT z hz r hr hrρ

private theorem delayed_interval_charge_source (J : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hAB : A < B)
    (a b τ : Fin J → ℝ) (hτ : ∀ j, τ j ∈ Ioo (a j) (b j)) :
    let q := fun j => (b j-a j)/2
    let I := fun j => Ioo (a j) (b j)
    let O := fun j => Ioo (τ j+A*q j) (τ j+B*q j)
    ∃ m : ℕ, ∃ α β : Fin m → ℝ, ∃ assignment : Fin J → Fin m,
      (∀ ν, α ν < β ν) ∧
      Pairwise (fun ν μ => Disjoint (Ioo (α ν) (β ν)) (Ioo (α μ) (β μ))) ∧
      (⋃ j, O j) = ⋃ ν, Ioo (α ν) (β ν) ∧
      (∀ j, O j ⊆ Ioo (α (assignment j)) (β (assignment j))) ∧
      (∀ j, (B-A)*q j ≤ β (assignment j)-α (assignment j)) ∧
      (∀ j, I j ⊆ Ioo
        (α (assignment j)-(A+2)*(β (assignment j)-α (assignment j))/(B-A))
        (β (assignment j)+2*(β (assignment j)-α (assignment j))/(B-A))) ∧
      volume (⋃ j, I j) ≤ ENNReal.ofReal ((B+4)/(B-A)) * volume (⋃ j, O j) ∧
      ENNReal.ofReal ((B-A)/(B+4)) * volume (⋃ j, I j) ≤ volume (⋃ j, O j) ∧
      0 < (B-A)/(2*B+4) ∧
      ENNReal.ofReal ((B-A)/(2*B+4)) * volume (⋃ j, I j) ≤ volume (⋃ j, O j) := by
  exact PParabolic.Regularity.Internal.Selection.Hot.delayed_interval_components J A B hA hAB a b τ hτ

private theorem source_whitney_vitali_cover {n : ℕ} (p ζ ρ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (D : Set (PParabolic.HilbertVec n × ℝ))
    (r : D → ℝ) (hr : ∀ z, 0 < r z ∧ r z < ρ/16) :
    ∃ I : Set D, I.Countable ∧
      I.PairwiseDisjoint (fun z => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z)) ∧
      D ⊆ ⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) := by
  classical
  obtain ⟨I, _hI, hdisj, hselect⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun z : D => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z)) Set.univ r 2
      (by norm_num)
      (by intro z _; exact (hr z).1.le)
      (ρ/16)
      (by intro z _; exact (hr z).2.le)
      (by intro z _; exact ⟨z.val,
        source_cylinder_center_mem p ζ hζ z.val (r z) (hr z).1⟩)
  have hIcount : I.Countable :=
    hdisj.countable_of_isOpen
      (by intro z _; exact (Metric.isOpen_ball.prod isOpen_Ioo))
      (by intro z _; exact ⟨z.val,
        source_cylinder_center_mem p ζ hζ z.val (r z) (hr z).1⟩)
  have hDcover : D ⊆ ⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) := by
    intro z hz
    let z' : D := ⟨z, hz⟩
    obtain ⟨w, hwI, hintersection, hrad⟩ := hselect z' (by simp)
    obtain ⟨v, hvz, hvw⟩ := hintersection
    apply Set.mem_iUnion₂.mpr
    refine ⟨w, hwI, ?_⟩
    have hrw : 0 < r w := (hr w).1
    have hrz : 0 < r z' := (hr z').1
    have hvz' := source_cylinder_symm p ζ z'.val v (r z') hvz
    have hwz := source_cylinder_comp p ζ hp hζ w.val v z'.val
      (le_of_lt hrw) (le_of_lt hrz) hvw hvz'
    have hwz5 := source_cylinder_mono p ζ hp hζ w.val
      (a := r w+r z') (b := 5*r w)
      (by linarith [hrw, hrz])
      (by linarith [hrad, hrw]) hwz
    simpa only [z'] using hwz5
  exact ⟨I, hIcount, hdisj, hDcover⟩

private theorem source_maximal_stopping_data {n : ℕ} (p ζ ρ δ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ)
    (hR : 0 < R0) (hT : 0 < T0) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) :
    let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
    let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
    D = Q ∩ {z | ENNReal.ofReal δ < PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E z} ∧
      IsOpen D ∧ volume (E \ D) = 0 := by
  classical
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
  obtain ⟨hDmax, hDopen, hED, _⟩ :=
    PParabolic.Regularity.Internal.Selection.Hot.maximal_set_and_density p ζ hp hζ x0 R0 t0 T0 ρ δ
      hR hT hρ hδ hδ1 E hE hEQ
  exact ⟨hDmax, hDopen, hED⟩

private theorem source_initial_whitney_data {n : ℕ} (p ζ ρ δ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hT : 0 < T0) (hR : 0 < R0)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hne : PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E ≠
      PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hnolarge : ∀ y ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0,
      ¬PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ⊆
        PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) :
    let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
    let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
    ∃ r : D → ℝ,
      (∀ z, 0 < sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D)) ∧
        sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D)) ≤ ρ/4 ∧
        sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))/5 < r z ∧
        r z < sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))/4) ∧
      (∀ z, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q ⊆ D) ∧
      (∀ z, ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) ∧
      (∀ _z : D, ∀ η, η ∈ Q \ D →
        PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E η ≤ ENNReal.ofReal δ) ∧
      D = Q ∩ {z | ENNReal.ofReal δ < PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E z} ∧
      IsOpen D ∧ volume (E \ D) = 0 ∧ D ⊆ Q := by
  classical
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
  obtain ⟨hDmax, hDopen, hED⟩ :=
    source_maximal_stopping_data p ζ ρ δ hp hζ x0 R0 t0 T0 hR hT hρ
      hδ hδ1 E hE hEQ
  have hDQ : D ⊆ Q := by
    change PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E ⊆ Q
    exact inter_subset_left
  obtain ⟨r, hr, hsub, hη⟩ :=
    source_relative_whitney_radii p ζ ρ hp hζ hρ Q D hDopen hDQ hne hnolarge
  have hηmax : ∀ _z : D, ∀ η, η ∈ Q \ D →
      PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E η ≤ ENNReal.ofReal δ := by
    intro z η hηout
    apply le_of_not_gt
    intro hgt
    have hdin : η ∈ D := by
      change η ∈ PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E
      rw [hDmax]
      exact ⟨hηout.1, hgt⟩
    exact hηout.2 hdin
  exact ⟨r, hr, hsub, hη, hηmax, hDmax, hDopen, hED, hDQ⟩


private theorem source_whitney_charge_sums {n : ℕ} (p ζ ρ δ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hT : 0 < T0)
    (hρR : ρ ≤ R0/20)
    (hρT : ρ ≤ ζ^((p-2)/p)*T0^(1/p)/20)
    (E : Set (PParabolic.HilbertVec n × ℝ))
    (Q D : Set (PParabolic.HilbertVec n × ℝ))
    (hQ : Q = PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hDSet : D = PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E)
    (hED : volume (E \ D) = 0) (hDQ : D ⊆ Q)
    (r : D → ℝ) (hr : ∀ z, 0 < r z ∧ r z < ρ/16)
    (hsub : ∀ z, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q ⊆ D)
    (hη : ∀ z, ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z))
    (I : Set D) (hIcount : I.Countable)
    (hdisj : I.PairwiseDisjoint (fun z => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z)))
    (hDcover : D ⊆ ⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) :
    (∀ z ∈ I,
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) ≤
        ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ∧
      ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ≤
        ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ)*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z))) ∧
    (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val))) ≤
      ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) *
        (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ∧
    ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) *
      (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ≤
        ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))*volume D ∧
    volume E ≤ ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ)*volume D := by
  classical
  let B : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))
  have hBcancel : B * ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)) = 1 := by
    dsimp [B]
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  have hinner (z : I) :
      volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val)) ≤
        B * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q) := by
    have hrz : 0 < r z.val := (hr z.val).1
    have hzBase : z.val.val ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 := by
      rw [← hQ]
      exact hDQ z.val.property
    obtain ⟨_, _, _, _, _, _, hrelative⟩ :=
      PParabolic.Regularity.Internal.Selection.Hot.relative_volume p ζ hp hζ x0 R0 t0 T0 ρ hρ hρR hρT hT
        z.val.val hzBase (r z.val) hrz (by nlinarith [(hr z.val).2])
    have hrelativeQ : ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)) *
        volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val)) ≤
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q) := by
      simpa [hQ] using hrelative
    calc
      volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val)) =
          1 * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val)) := by rw [one_mul]
      _ = (B * ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1))) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val)) := by rw [hBcancel]
      _ = B * (ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val))) := by ring
      _ ≤ B * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q) :=
        mul_le_mul_right hrelativeQ B
  have hdisjQ : I.PairwiseDisjoint
      (fun z : D => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q) := by
    intro z hz w hw hzw
    exact (hdisj hz hw hzw).mono inter_subset_left inter_subset_left
  have hinnerMeas (z : D) :
      MeasurableSet (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q) := by
    rw [hQ]
    simpa [PParabolic.Regularity.Internal.Selection.Hot.cylinder, PParabolic.Regularity.Internal.Selection.Hot.baseCylinder] using
      ((Metric.isOpen_ball.prod isOpen_Ioo).measurableSet).inter
        ((Metric.isOpen_ball (x := x0) (ε := R0)).prod
          (isOpen_Ioo (a := t0) (b := t0+T0))).measurableSet
  have hsumInter :
      (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) =
        volume (⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q) :=
    (measure_biUnion hIcount hdisjQ (fun z _ => hinnerMeas z)).symm
  have hinnerUnion :
      (⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q) ⊆ D := by
    intro w hw
    obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp hw
    apply hsub z
    exact hwz
  have hsumOne :
      (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val))) ≤
        B * (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) := by
    calc
      _ ≤ ∑' z : I, B * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q) :=
        ENNReal.tsum_le_tsum hinner
      _ = _ := ENNReal.tsum_mul_left
  have hsumTwo :
      B * (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ≤
        B * volume D := by
    rw [hsumInter]
    exact mul_le_mul_right (measure_mono hinnerUnion) B
  have hpoint (z : I) :
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*r z.val)) ≤
        ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*r z.val/3)) ∧
      ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*r z.val/3)) ≤
        ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val)) := by
    obtain ⟨η, hηout, hηball⟩ := hη z.val
    let R := r z.val
    have hR : 0 < R := (hr z.val).1
    have hRρ : R < ρ/16 := (hr z.val).2
    have hraw : volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*R)) ≤
        ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*R/3)) := by
      apply le_of_not_gt
      intro hqual
      apply hηout.2
      rw [hDSet]
      refine ⟨hηout.1, ?_⟩
      simp only [mem_iUnion]
      refine ⟨z.val.val, hDQ z.val.property, 5*R/3,
        by positivity, by linarith, ?_, ?_⟩
      · simpa only [show 3*(5*R/3)=5*R by ring] using hqual
      · simpa only [show 3*(5*R/3)=5*R by ring] using hηball
    refine ⟨hraw, ?_⟩
    calc
      ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*R/3)) ≤
          ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (2*R)) :=
        mul_le_mul_right (measure_mono (source_cylinder_mono p ζ hp hζ z.val.val
          (by positivity) (by linarith))) _
      _ = ENNReal.ofReal δ *
          (ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)) *
            volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val R)) := by
        rw [source_cylinder_volume_scale p ζ hζ z.val.val 2 R (by norm_num) hR]
      _ = ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val R) := by
        rw [ENNReal.ofReal_mul
          (by positivity : (0:ℝ) ≤ (2:ℝ)^((n:ℝ)+p))]
        ring
  let C := ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ)
  have hcoeff :
      ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ) *
        ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) = C := by
    dsimp [C]
    rw [← ENNReal.ofReal_mul
      (by positivity : (0:ℝ) ≤ (2:ℝ)^((n:ℝ)+p)*δ)]
    congr 1
    ring
  have hpointCharge (z : I) :
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*r z.val)) ≤
        C * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q) := by
    let R := r z.val
    calc
      _ ≤ ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*R/3)) :=
        (hpoint z).1
      _ ≤ ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val R) := (hpoint z).2
      _ ≤ ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ) *
          (B * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val R ∩ Q)) :=
        mul_le_mul_right (hinner z) _
      _ = C * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val R ∩ Q) := by
        rw [← mul_assoc, hcoeff]
  have hnull :
      volume (E \ ⋃ z ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) = 0 := by
    apply measure_mono_null _ hED
    intro w hw
    refine ⟨hw.1, ?_⟩
    intro hwD
    obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp (hDcover hwD)
    exact hw.2 (Set.mem_iUnion₂.mpr ⟨z, hz, hw.1, hwz⟩)
  have hmass : volume E ≤ C * volume D := by
    calc
      volume E ≤
          volume (E \ ⋃ z ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) +
            volume (⋃ z ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) :=
        (measure_mono (subset_sdiff_union E _)).trans (measure_union_le _ _)
      _ = volume (⋃ z ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) := by
        rw [hnull, zero_add]
      _ ≤ ∑' z : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*r z.val)) :=
        measure_biUnion_le volume hIcount _
      _ ≤ ∑' z : I, C * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q) :=
        ENNReal.tsum_le_tsum hpointCharge
      _ = C * (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) :=
        ENNReal.tsum_mul_left
      _ = C * volume (⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q) := by rw [hsumInter]
      _ ≤ C * volume D := mul_le_mul_right (measure_mono hinnerUnion) C
  refine ⟨?_, hsumOne, hsumTwo, hmass⟩
  intro z hz
  exact hpoint ⟨z, hz⟩

private theorem source_whitney_finalize {n : ℕ} (p ζ ρ δ : ℝ)
    (E : Set (PParabolic.HilbertVec n × ℝ))
    (Q D : Set (PParabolic.HilbertVec n × ℝ)) (r : D → ℝ)
    (hr : ∀ z, 0 < sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D)) ∧
      sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D)) ≤ ρ/4 ∧
      sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))/5 < r z ∧
      r z < sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))/4)
    (hsub : ∀ z, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q ⊆ D)
    (hη : ∀ z, ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z))
    (hηmax : ∀ _z : D, ∀ η, η ∈ Q \ D →
      PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E η ≤ ENNReal.ofReal δ)
    (I : Set D) (hIcount : I.Countable)
    (hdisj : I.PairwiseDisjoint (fun z => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z)))
    (hDcover : D ⊆ ⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z))
    (hpoint : ∀ z ∈ I,
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) ≤
        ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ∧
      ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ≤
        ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ)*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z)))
    (hsumOne : (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val))) ≤
      ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) *
        (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)))
    (hsumTwo : ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) *
      (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ≤
        ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))*volume D)
    (hmass : volume E ≤
      ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ)*volume D) :
    let az := fun z : D => sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))
    ∃ r : D → ℝ,
      (∀ z, 0 < az z ∧ az z ≤ ρ/4 ∧ az z/5 < r z ∧ r z < az z/4) ∧
      (∀ z, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q ⊆ D) ∧
      (∀ z, ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) ∧
        PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E η ≤ ENNReal.ofReal δ) ∧
      ∃ I : Set D, I.Countable ∧
        I.PairwiseDisjoint (fun z => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z)) ∧
        D ⊆ ⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) ∧
        (∀ z ∈ I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) ≤
          ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ∧
          ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ≤
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ)*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z))) ∧
        (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val))) ≤
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))*(∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ∧
        ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))*(∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ≤
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))*volume D ∧
        volume E ≤ ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ)*volume D := by
  classical
  refine ⟨r, hr, hsub, ?_, I, hIcount, hdisj, hDcover, hpoint, hsumOne, hsumTwo, hmass⟩
  intro z
  obtain ⟨η, hηout, hηball⟩ := hη z
  refine ⟨η, hηout, ?_⟩
  exact ⟨hηball, hηmax z η hηout⟩

private theorem source_whitney_complete {n : ℕ} (p ζ ρ δ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hT : 0 < T0)
    (hρR : ρ ≤ R0/20)
    (hρT : ρ ≤ ζ^((p-2)/p)*T0^(1/p)/20)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (Q D : Set (PParabolic.HilbertVec n × ℝ))
    (hQ : Q = PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hDSet : D = PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E)
    (hED : volume (E \ D) = 0) (hDQ : D ⊆ Q)
    (az : D → ℝ)
    (hAz : az = fun z : D =>
      sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D)))
    (r : D → ℝ)
    (hr : ∀ z, 0 < sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D)) ∧
      sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D)) ≤ ρ/4 ∧
      sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))/5 < r z ∧
      r z < sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))/4)
    (hsub : ∀ z, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q ⊆ D)
    (hη : ∀ z, ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z))
    (hηmax : ∀ _z : D, ∀ η, η ∈ Q \ D →
      PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E η ≤ ENNReal.ofReal δ) :
    ∃ r : D → ℝ,
      (∀ z, 0 < az z ∧ az z ≤ ρ/4 ∧ az z/5 < r z ∧ r z < az z/4) ∧
      (∀ z, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q ⊆ D) ∧
      (∀ z, ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) ∧
        PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E η ≤ ENNReal.ofReal δ) ∧
      ∃ I : Set D, I.Countable ∧
        I.PairwiseDisjoint (fun z => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z)) ∧
        D ⊆ ⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) ∧
        (∀ z ∈ I,
          volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) ≤
            ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ∧
          ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ≤
            ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ)*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z))) ∧
        (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val))) ≤
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) *
            (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ∧
        ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) *
          (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ≤
            ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))*volume D ∧
        volume E ≤
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ)*volume D := by
  classical
  have hrcharge (z : D) : 0 < r z ∧ r z < ρ/16 := by
    constructor
    · have hapos : 0 < sInf
          ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D)) := (hr z).1
      have hlow : sInf
          ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))/5 < r z :=
        (hr z).2.2.1
      nlinarith
    · have hup := (hr z).2.1
      have hupper := (hr z).2.2.2
      nlinarith
  obtain ⟨I, hIcount, hdisj, hDcover⟩ :=
    source_whitney_vitali_cover p ζ ρ hp hζ D r hrcharge
  obtain ⟨hpoint, hsumOne, hsumTwo, hmass⟩ :=
    source_whitney_charge_sums p ζ ρ δ hp hζ hρ hδ x0 R0 t0 T0 hT hρR hρT
      E Q D hQ hDSet hED hDQ r hrcharge hsub hη I hIcount hdisj hDcover
  have hfinal := @source_whitney_finalize n p ζ ρ δ E Q D r hr hsub hη hηmax
    I hIcount hdisj hDcover hpoint hsumOne hsumTwo hmass
  rw [hAz]
  exact hfinal

private theorem source_whitney_charge_core {n : ℕ} (p ζ ρ δ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hT : 0 < T0) (hR : 0 < R0)
    (hρR : ρ ≤ R0/20)
    (hρT : ρ ≤ ζ^((p-2)/p)*T0^(1/p)/20)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hne : PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E ≠
      PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hnolarge : ∀ y ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0,
      ¬PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ⊆
        PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E)
    (Q D : Set (PParabolic.HilbertVec n × ℝ)) (az : D → ℝ)
    (hQ : Q = PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hDSet : D = PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E)
    (hAz : az = fun z : D =>
      sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))) :
    ∃ r : D → ℝ,
      (∀ z, 0 < az z ∧ az z ≤ ρ/4 ∧ az z/5 < r z ∧ r z < az z/4) ∧
      (∀ z, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q ⊆ D) ∧
      (∀ z, ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) ∧
        PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E η ≤ ENNReal.ofReal δ) ∧
      ∃ I : Set D, I.Countable ∧
        I.PairwiseDisjoint (fun z => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z)) ∧
        D ⊆ ⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) ∧
        (∀ z ∈ I,
          volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) ≤
            ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ∧
          ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ≤
            ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ)*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z))) ∧
        (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val))) ≤
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) *
            (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ∧
        ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1)) *
          (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ≤
            ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))*volume D ∧
        volume E ≤
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ)*volume D := by
  subst Q
  subst D
  subst az
  obtain ⟨r, hr, hsub, hη, hηmax, _, _, hED, hDQ⟩ :=
    source_initial_whitney_data p ζ ρ δ hp hζ hρ hδ hδ1 x0 R0 t0 T0 hT hR
      E hE hEQ hne hnolarge
  exact source_whitney_complete p ζ ρ δ hp hζ hρ hδ x0 R0 t0 T0 hT hρR hρT
    E (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
      (PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E)
      rfl rfl hED hDQ (fun z =>
        sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) ''
          (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 \ PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E)))
      rfl r hr hsub hη hηmax

/-- Relative Whitney selection, including the charge and all cover witnesses. -/
theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.relative_whitney_charge_source {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 ρ δ : ℝ) (hT : 0 < T0) (hρ : 0 < ρ)
    (hρbound : ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20) (hδ : 0 < δ) (hδ1 : δ < 1)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hne : PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E ≠ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hnolarge : ∀ y ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0,
      ¬PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ⊆
        PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) :
    let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
    let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
    let az := fun z : D => sInf ((fun w => PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z.val w) '' (Q \ D))
    ∃ r : D → ℝ,
      (∀ z, 0 < az z ∧ az z ≤ ρ/4 ∧ az z/5 < r z ∧ r z < az z/4) ∧
      (∀ z, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q ⊆ D) ∧
      (∀ z, ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) ∧
        PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E η ≤ ENNReal.ofReal δ) ∧
      ∃ I : Set D, I.Countable ∧
        I.PairwiseDisjoint (fun z => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z)) ∧
        D ⊆ ⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) ∧
        (∀ z ∈ I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) ≤
          ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ∧
          ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z/3)) ≤
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*δ)*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z))) ∧
        (∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val))) ≤
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))*(∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ∧
        ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))*(∑' z : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q)) ≤
          ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))*volume D ∧
        volume E ≤ ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ)*volume D := by
  classical
  intro Q D az
  have h20 : (0:ℝ) < 20 := by norm_num
  have hρ20 : 20*ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p)) := by
    nlinarith [(le_div_iff₀ h20).mp hρbound]
  have hρR : ρ ≤ R0/20 := (le_div_iff₀ h20).2
    (by nlinarith [hρ20.trans (min_le_left R0 (ζ^((p-2)/p)*T0^(1/p)))])
  have hρT : ρ ≤ ζ^((p-2)/p)*T0^(1/p)/20 := (le_div_iff₀ h20).2
    (by nlinarith [hρ20.trans (min_le_right R0 (ζ^((p-2)/p)*T0^(1/p)))])
  have hR : 0 < R0 := by
    have hmin : 0 < min R0 (ζ^((p-2)/p)*T0^(1/p)) := by linarith
    exact lt_of_lt_of_le hmin (min_le_left _ _)
  exact Wiener.Selection.Hot.source_whitney_charge_core p ζ ρ δ hp hζ hρ hδ hδ1
    x0 R0 t0 T0 hT hR hρR hρT E hE hEQ hne hnolarge Q D az rfl rfl rfl

/-- The disjoint qualifying numerator sets and the complete density chain. -/
private theorem source_small_final_coefficient {n : ℕ}
    (p ζ ρ δ : ℝ) (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hT : 0 < T0)
    (hρR : ρ ≤ R0/20)
    (hρT : ρ ≤ ζ^((p-2)/p)*T0^(1/p)/20)
    (E : Set (PParabolic.HilbertVec n × ℝ))
    (y : PParabolic.HilbertVec n × ℝ)
    (hy : y ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (A : Set (PParabolic.HilbertVec n × ℝ))
    (hA : A = PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hcharge :
      ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) * volume A ≤
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ)) :
    ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p))*δ) *
      volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
  have hρquarter :
      volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4)) =
        ENNReal.ofReal ((4:ℝ)^(-((n:ℝ)+p))) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
    have hh := source_cylinder_volume_scale p ζ hζ y (1/4) ρ
      (by norm_num) hρ
    rw [show (1/4:ℝ)*ρ=ρ/4 by ring] at hh
    simpa only [Real.rpow_neg_eq_inv_rpow, inv_eq_one_div] using hh
  have hrel := PParabolic.Regularity.Internal.Selection.Hot.relative_volume p ζ hp hζ x0 R0 t0 T0 ρ hρ hρR hρT hT
    y hy (ρ/4) (by linarith) (by linarith)
  rcases hrel with ⟨c, hdist, hball, hscale, htime, htimecut, hrelative0⟩
  have hrelative :
      ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)) *
        volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4)) ≤ volume A := by
    rw [hA]
    exact hrelative0
  have hrealCoeff :
      ((15:ℝ)^(-((n:ℝ)+p))*δ) *
          (2:ℝ)^(-(n:ℝ)-1) * (4:ℝ)^(-((n:ℝ)+p)) =
        (2:ℝ)^(-(n:ℝ)-1) * (60:ℝ)^(-((n:ℝ)+p)) * δ := by
    calc
      _ = ((15:ℝ)^(-((n:ℝ)+p)) * (4:ℝ)^(-((n:ℝ)+p))) *
          (2:ℝ)^(-(n:ℝ)-1) * δ := by ring
      _ = ((15:ℝ)*(4:ℝ))^(-((n:ℝ)+p)) *
          (2:ℝ)^(-(n:ℝ)-1) * δ := by
        rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤15)
          (by norm_num : (0:ℝ)≤4)]
      _ = (60:ℝ)^(-((n:ℝ)+p)) *
          (2:ℝ)^(-(n:ℝ)-1) * δ := by
        rw [show (15:ℝ)*(4:ℝ)=60 by norm_num]
      _ = _ := by ring
  have hcoeff :
      ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p))*δ) =
        ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
          ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)) *
            ENNReal.ofReal ((4:ℝ)^(-((n:ℝ)+p))) := by
    calc
      _ = ENNReal.ofReal (((15:ℝ)^(-((n:ℝ)+p))*δ) *
          (2:ℝ)^(-(n:ℝ)-1) * (4:ℝ)^(-((n:ℝ)+p))) := by rw [hrealCoeff]
      _ = ENNReal.ofReal (((15:ℝ)^(-((n:ℝ)+p))*δ) *
          (2:ℝ)^(-(n:ℝ)-1)) *
            ENNReal.ofReal ((4:ℝ)^(-((n:ℝ)+p))) := by
        have h15 : 0 < (15:ℝ)^(-((n:ℝ)+p)) :=
          Real.rpow_pos_of_pos (by norm_num) _
        have h2 : 0 < (2:ℝ)^(-(n:ℝ)-1) :=
          Real.rpow_pos_of_pos (by norm_num) _
        rw [ENNReal.ofReal_mul
          (mul_nonneg (mul_nonneg h15.le hδ.le) h2.le)]
      _ = (ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
          ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1))) *
            ENNReal.ofReal ((4:ℝ)^(-((n:ℝ)+p))) := by
        have h15 : 0 < (15:ℝ)^(-((n:ℝ)+p)) :=
          Real.rpow_pos_of_pos (by norm_num) _
        rw [ENNReal.ofReal_mul (mul_nonneg h15.le hδ.le)]
      _ = _ := by ring
  calc
    _ = ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
        (ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)) *
          (ENNReal.ofReal ((4:ℝ)^(-((n:ℝ)+p))) *
            volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ))) := by rw [hcoeff]; ring
    _ = ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
        (ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4))) := by rw [hρquarter]
    _ ≤ ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) * volume A :=
      mul_le_mul_right hrelative _
    _ ≤ _ := hcharge

private theorem source_small_inner_unions {n : ℕ} (p ζ ρ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ)
    (y : PParabolic.HilbertVec n × ℝ)
    (z : (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 : Set _) →
      PParabolic.HilbertVec n × ℝ)
    (r : (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 : Set _) → ℝ)
    (hr : ∀ η, 0 < r η ∧ r η < ρ/8)
    (I : Set (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 : Set _))
    (hcount : I.Countable)
    (hd : I.PairwiseDisjoint (fun η => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)))
    (hinside : ∀ η ∈ I,
      PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η) ⊆ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) :
    I.PairwiseDisjoint (fun η => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) ∧
    (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) =
      volume (⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) ∧
    (⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) ⊆ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ := by
  have hdisjInner : I.PairwiseDisjoint
      (fun η => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) := by
    intro η hηI ξ hξI hne
    exact (hd hηI hξI hne).mono
      (source_cylinder_mono p ζ hp hζ (z η)
        (by nlinarith [(hr η).1]) (by nlinarith [(hr η).1]))
      (source_cylinder_mono p ζ hp hζ (z ξ)
        (by nlinarith [(hr ξ).1]) (by nlinarith [(hr ξ).1]))
  have hinnerMeas (η : (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩
      PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 : Set _)) :
      MeasurableSet (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) :=
    (source_cylinder_isOpen p ζ (z η) (r η)).measurableSet
  have hsumInner :
      (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) =
        volume (⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) :=
    (measure_biUnion hcount hdisjInner (fun η _ => hinnerMeas η)).symm
  have hinnerUnion :
      (⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) ⊆ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ := by
    intro w hw
    obtain ⟨η, hηI, hwη⟩ := Set.mem_iUnion₂.mp hw
    have hmono : PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η) ⊆
        PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η) :=
      source_cylinder_mono p ζ hp hζ (z η)
        (a := r η) (b := 3*r η)
        (by linarith [(hr η).1]) (by linarith [(hr η).1])
    exact hinside η hηI (hmono hwη)
  exact ⟨hdisjInner, hsumInner, hinnerUnion⟩

private theorem source_small_mid_disjoint {n : ℕ}
    (p ζ : ℝ)
    (E : Set (PParabolic.HilbertVec n × ℝ))
    (A : Set (PParabolic.HilbertVec n × ℝ))
    (z : A → PParabolic.HilbertVec n × ℝ) (r : A → ℝ)
    (I : Set A)
    (hd : I.PairwiseDisjoint (fun η => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η))) :
    I.PairwiseDisjoint (fun η => E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) := by
  intro η hηI ξ hξI hne
  exact (hd hηI hξI hne).mono inter_subset_right inter_subset_right

private theorem source_small_mid_sum_eq {n : ℕ} (p ζ _ρ : ℝ)
    (E : Set (PParabolic.HilbertVec n × ℝ))
    (A : Set (PParabolic.HilbertVec n × ℝ))
    (z : A → PParabolic.HilbertVec n × ℝ) (r : A → ℝ)
    (I : Set A) (hcount : I.Countable)
    (hdMid : I.PairwiseDisjoint
      (fun η => E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)))
    (hmidMeas : ∀ η : A,
      MeasurableSet (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η))) :
    (∑' η : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val))) =
      volume (⋃ η ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) :=
  (measure_biUnion hcount hdMid (fun η _ => hmidMeas η)).symm

private theorem source_small_inner_finite {n : ℕ} (p ζ ρ δ : ℝ)
    (y : PParabolic.HilbertVec n × ℝ)
    (A : Set (PParabolic.HilbertVec n × ℝ))
    (z : A → PParabolic.HilbertVec n × ℝ) (r : A → ℝ)
    (I : Set A)
    (hsumInner :
      (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) =
        volume (⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)))
    (hinnerUnion :
      (⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) ⊆ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) :
    ENNReal.ofReal δ *
      (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) ≠ ⊤ := by
  have hbound :
      ENNReal.ofReal δ *
        (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) ≤
        ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
    calc
      _ = ENNReal.ofReal δ *
          volume (⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) := by rw [hsumInner]
      _ ≤ _ := mul_le_mul_right (measure_mono hinnerUnion) _
  have htop : ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (source_cylinder_volume_finite p ζ y ρ)
  by_contra htopInner
  rw [htopInner] at hbound
  exact htop (top_le_iff.mp hbound)

private theorem source_small_strict_sum {n : ℕ} (p ζ δ : ℝ)
    (E A : Set (PParabolic.HilbertVec n × ℝ))
    (z : A → PParabolic.HilbertVec n × ℝ)
    (r : A → ℝ)
    (I : Set A)
    (hqualI : ∀ η : I,
      ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val)) <
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val)))
    (η₀ : I)
    (hinnerFinite : ENNReal.ofReal δ *
      (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) ≠ ⊤) :
    ENNReal.ofReal δ *
        (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) <
      ∑' η : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val)) := by
  calc
    _ = ∑' η : I, ENNReal.ofReal δ *
        volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val)) := by
      rw [ENNReal.tsum_mul_left]
    _ < ∑' η : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val)) :=
      ENNReal.tsum_lt_tsum
        (by simpa only [ENNReal.tsum_mul_left] using hinnerFinite)
        (fun η => (hqualI η).le) (hqualI η₀)

private theorem source_small_scale_sum {n : ℕ} (p ζ δ : ℝ)
    (hζ : 0 < ζ)
    (A : Set (PParabolic.HilbertVec n × ℝ)) (I : Set A)
    (z : A → PParabolic.HilbertVec n × ℝ) (r : A → ℝ)
    (hr : ∀ η, 0 < r η)
    (hδ : 0 < δ) :
    ENNReal.ofReal δ *
        (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) =
      ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
        (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val))) := by
  have hscale (η : I) :
      volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val)) =
        ENNReal.ofReal ((15:ℝ)^((n:ℝ)+p)) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val)) := by
    exact source_cylinder_volume_scale p ζ hζ (z η.val) 15 (r η.val)
      (by norm_num) (hr η.val)
  have hcancel :
      ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
        ENNReal.ofReal ((15:ℝ)^((n:ℝ)+p)) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      (15:ℝ)^(-((n:ℝ)+p))*δ*(15:ℝ)^((n:ℝ)+p) =
          ((15:ℝ)^(-((n:ℝ)+p))*(15:ℝ)^((n:ℝ)+p))*δ := by ring
      _ = δ := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<15)]
        simp
  have hsum15 :
      (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val))) =
        ENNReal.ofReal ((15:ℝ)^((n:ℝ)+p)) *
          (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) := by
    calc
      _ = ∑' η : I, ENNReal.ofReal ((15:ℝ)^((n:ℝ)+p)) *
          volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val)) := by
        apply tsum_congr
        intro η
        exact hscale η
      _ = _ := ENNReal.tsum_mul_left
  calc
    _ = (ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
        ENNReal.ofReal ((15:ℝ)^((n:ℝ)+p))) *
          (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) := by rw [hcancel]
    _ = ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
        (ENNReal.ofReal ((15:ℝ)^((n:ℝ)+p)) *
          (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val)))) := by ring
    _ = _ := by rw [← hsum15]

private theorem source_small_charge {n : ℕ} (p ζ ρ δ : ℝ)
    (E : Set (PParabolic.HilbertVec n × ℝ))
    (y : PParabolic.HilbertVec n × ℝ)
    (A : Set (PParabolic.HilbertVec n × ℝ)) (I : Set A)
    (z : A → PParabolic.HilbertVec n × ℝ) (r : A → ℝ)
    (hcount : I.Countable)
    (hcover : A ⊆ ⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (15*r η))
    (hsumStrict :
      ENNReal.ofReal δ *
          (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) <
        ∑' η : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val)))
    (hsumScale :
      ENNReal.ofReal δ *
          (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) =
        ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
          (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val))))
    (hsumMid :
      (∑' η : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val))) =
        volume (⋃ η ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)))
    (hmidUnion : (⋃ η ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) ⊆
      E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) :
    ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) * volume A ≤
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
  let K := ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ)
  calc
    K * volume A ≤ K * volume (⋃ η ∈ I,
        PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (15*r η)) :=
      mul_le_mul_right (measure_mono hcover) K
    _ ≤ K * (∑' η : I,
        volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val))) :=
      mul_le_mul_right (measure_biUnion_le volume hcount _) K
    _ = ∑' η : I, K * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val)) :=
      ENNReal.tsum_mul_left.symm
    _ = ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ) *
        (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val))) := by
      rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal δ *
        (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) := hsumScale.symm
    _ ≤ _ := hsumStrict.le
    _ = volume (⋃ η ∈ I,
        E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) := hsumMid
    _ ≤ _ := measure_mono hmidUnion

/-- The disjoint qualifying numerator sets and the complete density chain. -/
theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.small_qualifying_charge_source {n : ℕ} (p ζ ρ δ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hT : 0 < T0)
    (hρbound : ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (y : PParabolic.HilbertVec n × ℝ) (hy : y ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (z : ((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) : Set (PParabolic.HilbertVec n × ℝ)) → PParabolic.HilbertVec n × ℝ)
    (r : ((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) : Set (PParabolic.HilbertVec n × ℝ)) → ℝ)
    (hz : ∀ η, z η ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hr : ∀ η, 0 < r η ∧ r η < ρ/8)
    (hη : ∀ η, η.val ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η))
    (hqual : ∀ η, ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) <
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η))) :
    ∃ I : Set ((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) : Set (PParabolic.HilbertVec n × ℝ)), I.Countable ∧
      I.PairwiseDisjoint (fun η => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) ∧
      PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ⊆
        ⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (15*r η) ∧
      (∀ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η) ⊆ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ∧
      ENNReal.ofReal δ*(∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) <
        (∑' η : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val))) ∧
      ENNReal.ofReal δ*(∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val))) =
        ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ)*
          (∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val))) ∧
      (∑' η : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val))) ≤
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ∧
      ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ)*
        volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) ≤
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ∧
      ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p))*δ)*
        volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
  classical
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let A := PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q
  have h20 : (0:ℝ) < 20 := by norm_num
  have hρ20 : 20*ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p)) := by
    nlinarith [(le_div_iff₀ h20).mp hρbound]
  have hρR : ρ ≤ R0/20 := (le_div_iff₀ h20).2
    (by nlinarith [hρ20.trans (min_le_left R0 (ζ^((p-2)/p)*T0^(1/p)))])
  have hρT : ρ ≤ ζ^((p-2)/p)*T0^(1/p)/20 := (le_div_iff₀ h20).2
    (by nlinarith [hρ20.trans (min_le_right R0 (ζ^((p-2)/p)*T0^(1/p)))])
  obtain ⟨I, hcount, hd, hcover, hinside⟩ :=
    PParabolic.Regularity.Internal.Selection.Hot.qualifying_five_cover p ζ ρ δ hp hζ hρ Q E y z r hz hr hη hqual
  have hyc : y ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) :=
    Wiener.Selection.Hot.source_cylinder_center_mem p ζ hζ y (ρ/4) (by linarith)
  have hyA : y ∈ A := ⟨hyc, hy⟩
  obtain ⟨η₀, hη₀I, _⟩ := Set.mem_iUnion₂.mp (hcover hyA)
  obtain ⟨hdisjInner, hsumInner, hinnerUnion⟩ :=
    Wiener.Selection.Hot.source_small_inner_unions p ζ ρ hp hζ x0 R0 t0 T0 y z r hr I hcount hd hinside
  have hdMid := Wiener.Selection.Hot.source_small_mid_disjoint p ζ E A z r I hd
  have hmidMeas (η : A) :
      MeasurableSet (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) :=
    hE.inter (Wiener.Selection.Hot.source_cylinder_isOpen p ζ (z η) (3*r η)).measurableSet
  have hsumMid := Wiener.Selection.Hot.source_small_mid_sum_eq p ζ ρ E A z r I hcount hdMid hmidMeas
  have hmidUnion :
      (⋃ η ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) ⊆
        E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ := by
    intro w hw
    obtain ⟨η, hηI, hwη⟩ := Set.mem_iUnion₂.mp hw
    exact ⟨hwη.1, hinside η hηI hwη.2⟩
  have hinnerFinite := Wiener.Selection.Hot.source_small_inner_finite p ζ ρ δ y A z r I
    hsumInner hinnerUnion
  have hqualI (η : I) :
      ENNReal.ofReal δ*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (r η.val)) <
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val)) := hqual η.val
  let η₀I : I := ⟨η₀, hη₀I⟩
  have hsumStrict := Wiener.Selection.Hot.source_small_strict_sum p ζ δ E A z r I
    hqualI η₀I hinnerFinite
  have hsumScale := Wiener.Selection.Hot.source_small_scale_sum p ζ δ hζ A I z r
    (fun η => (hr η).1) hδ
  have hcharge := Wiener.Selection.Hot.source_small_charge p ζ ρ δ E y A I z r
    hcount hcover hsumStrict hsumScale hsumMid hmidUnion
  have hfinal := Wiener.Selection.Hot.source_small_final_coefficient p ζ ρ δ hp hζ hρ hδ
    x0 R0 t0 T0 hT hρR hρT E y hy A rfl hcharge
  have hsumMidBound :
      (∑' η : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val))) ≤
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
    rw [hsumMid]
    exact measure_mono hmidUnion
  exact ⟨I, hcount, hd, hcover, hinside, hsumStrict, hsumScale, hsumMidBound,
    hcharge, hfinal⟩

theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.hot_relative_volume_coefficient_pos (n : ℕ) :
    0 < (2:ℝ)^(-(n:ℝ)-1) := by
  positivity

end Wiener.Selection.Hot
