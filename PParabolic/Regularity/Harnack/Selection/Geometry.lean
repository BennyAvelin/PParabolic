/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Standard.Measure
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

@[expose] def _root_.PParabolic.Regularity.Internal.Selection.Hot.cylinder {n : ℕ} (p ζ : ℝ) (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) :
    Set (PParabolic.HilbertVec n × ℝ) :=
  Metric.ball z.1 r ×ˢ Ioo (z.2 - ζ ^ (2-p) * r ^ p) (z.2 + ζ ^ (2-p) * r ^ p)

@[expose] def _root_.PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance {n : ℕ} (p ζ : ℝ)
    (z w : PParabolic.HilbertVec n × ℝ) : ℝ :=
  max (dist z.1 w.1) (ζ ^ ((p-2)/p) * |z.2-w.2| ^ (1/p))

@[expose] def _root_.PParabolic.Regularity.Internal.Selection.Hot.baseCylinder {n : ℕ} (x : PParabolic.HilbertVec n) (R t T : ℝ) :
    Set (PParabolic.HilbertVec n × ℝ) := Metric.ball x R ×ˢ Ioo t (t+T)

@[expose] def _root_.PParabolic.Regularity.Internal.Selection.Hot.stoppingSet {n : ℕ} (p ζ ρ δ : ℝ)
    (Q E : Set (PParabolic.HilbertVec n × ℝ)) : Set (PParabolic.HilbertVec n × ℝ) :=
  Q ∩ ⋃ (z : PParabolic.HilbertVec n × ℝ) (_ : z ∈ Q) (r : ℝ) (_ : 0 < r) (_ : r < ρ)
    (_ : ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) <
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r))), PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)

@[expose] def _root_.PParabolic.Regularity.Internal.Selection.Hot.maximalDensity {n : ℕ} (p ζ ρ : ℝ)
    (Q E : Set (PParabolic.HilbertVec n × ℝ)) (w : PParabolic.HilbertVec n × ℝ) : ℝ≥0∞ :=
  ⨆ (z : PParabolic.HilbertVec n × ℝ) (_ : z ∈ Q) (r : ℝ) (_ : 0 < r) (_ : r < ρ)
    (_ : w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)),
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)) / volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r)

private theorem inward_half_ball {n : ℕ} (x0 x : PParabolic.HilbertVec n) (R r : ℝ)
    (hx : x ∈ Metric.ball x0 R) (hr : 0 < r) (hrR : r ≤ R) :
    ∃ c : PParabolic.HilbertVec n, dist c x ≤ r/2 ∧
      Metric.ball c (r/2) ⊆ Metric.ball x r ∩ Metric.ball x0 R := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have ha : 0 ≤ r/(2*R) := by positivity
  have ha1 : r/(2*R) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let c := x0+(1-r/(2*R)) • (x-x0)
  have hcx : dist c x = (r/(2*R))*dist x x0 := by
    rw [dist_eq_norm, dist_eq_norm]
    have hv : c-x = -(r/(2*R)) • (x-x0) := by dsimp [c]; module
    rw [hv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha]
  have hc0 : dist c x0 = (1-r/(2*R))*dist x x0 := by
    rw [dist_eq_norm, dist_eq_norm]
    dsimp [c]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hd : dist x x0 < R := hx
  have hcxle : dist c x ≤ r/2 := by
    rw [hcx]
    calc
      _ ≤ (r/(2*R))*R := mul_le_mul_of_nonneg_left hd.le ha
      _ = r/2 := by field_simp
  have hcR : dist c x0 ≤ R-r/2 := by
    rw [hc0]
    calc
      _ ≤ (1-r/(2*R))*R := mul_le_mul_of_nonneg_left hd.le (by linarith)
      _ = R-r/2 := by field_simp
  refine ⟨c, hcxle, ?_⟩
  intro w hw
  have hwc : dist w c < r/2 := hw
  constructor
  · change dist w x < r
    exact lt_of_le_of_lt (dist_triangle w c x) (by linarith)
  · change dist w x0 < R
    exact lt_of_le_of_lt (dist_triangle w c x0) (by linarith)

private theorem stoppingSet_isOpen {n : ℕ} (p ζ ρ δ : ℝ)
    (Q E : Set (PParabolic.HilbertVec n × ℝ)) (hQ : IsOpen Q) :
    IsOpen (PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E) := by
  unfold PParabolic.Regularity.Internal.Selection.Hot.stoppingSet PParabolic.Regularity.Internal.Selection.Hot.cylinder
  apply hQ.inter
  apply isOpen_iUnion; intro z
  apply isOpen_iUnion; intro hz
  apply isOpen_iUnion; intro r
  apply isOpen_iUnion; intro hr
  apply isOpen_iUnion; intro hrρ
  apply isOpen_iUnion; intro hqual
  exact (Metric.isOpen_ball (x := z.1) (ε := 3*r)).prod
    (isOpen_Ioo (a := z.2-ζ^(2-p)*(3*r)^p) (b := z.2+ζ^(2-p)*(3*r)^p))

private theorem time_half_volume (t0 T t ℓ : ℝ) (ht : t ∈ Ioo t0 (t0+T))
    (hℓ : 0 < ℓ) (hℓT : ℓ ≤ T/2) :
    ENNReal.ofReal (1/2:ℝ) * volume (Ioo (t-ℓ) (t+ℓ)) ≤
      volume (Ioo (t-ℓ) (t+ℓ) ∩ Ioo t0 (t0+T)) := by
  rw [Ioo_inter_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  simp only [min_def, max_def]
  split_ifs <;> linarith [ht.1, ht.2]

private theorem half_ball_volume {n : ℕ} (c x : PParabolic.HilbertVec n) (r : ℝ) :
    volume (Metric.ball c (r/2)) = ENNReal.ofReal ((2:ℝ)^(-(n:ℝ))) *
      volume (Metric.ball x r) := by
  rw [show r/2 = (1/2:ℝ)*r by ring,
    MeasureTheory.Measure.addHaar_ball_mul_of_pos volume c (by norm_num : (0:ℝ)<1/2),
    MeasureTheory.Measure.addHaar_ball_center volume x r]
  congr 2
  simp [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, PParabolic.HilbertVec]

private theorem cylinder_half_length_bound (p ζ T ρ r : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (hT : 0 < T) (hr : 0 < r)
    (hρT : ρ ≤ ζ ^ ((p-2)/p) * T ^ (1/p) / 20) (hrρ : r ≤ 5*ρ) :
    ζ^(2-p)*r^p ≤ T/4 := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hbase : 4*r ≤ ζ ^ ((p-2)/p) * T ^ (1/p) := by linarith
  have hpow := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 4*r) hbase hp0.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le,
    Real.mul_rpow (Real.rpow_nonneg hζ.le _) (Real.rpow_nonneg hT.le _),
    ← Real.rpow_mul hζ.le, ← Real.rpow_mul hT.le] at hpow
  have hcancel : ((p-2)/p)*p = p-2 := by field_simp
  have hcancel' : (1/p)*p = 1 := by field_simp
  rw [hcancel, hcancel', Real.rpow_one] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hζ.le (2-p))
  have hz : ζ^(2-p)*ζ^(p-2) = 1 := by
    rw [← Real.rpow_add hζ]
    simp
  have hfour : (4:ℝ) ≤ (4:ℝ)^p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hp.le
  have hfourmul := mul_le_mul_of_nonneg_left hfour
    (mul_nonneg (Real.rpow_nonneg hζ.le (2-p)) (Real.rpow_nonneg hr.le p))
  have hleft : ζ^(2-p)*((4:ℝ)^p*r^p) = (ζ^(2-p)*r^p)*4^p := by ring
  rw [hleft, ← mul_assoc, hz, one_mul] at hmul
  linarith

private theorem cylinder_mono {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (z : PParabolic.HilbertVec n × ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z a ⊆ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z b := by
  have hm := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab (by linarith : 0 ≤ p))
    (Real.rpow_nonneg hζ.le (2-p))
  intro w hw
  refine ⟨Metric.ball_subset_ball hab hw.1, ?_⟩
  constructor <;> linarith [hw.2.1, hw.2.2]

private theorem cylinder_symm {n : ℕ} (p ζ : ℝ) (z w : PParabolic.HilbertVec n × ℝ) (r : ℝ)
    (hw : w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) : z ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ w r := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Metric.mem_ball, dist_comm] using hw.1
  · linarith [hw.2.2]
  · linarith [hw.2.1]

private theorem cylinder_comp {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (z w v : PParabolic.HilbertVec n × ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z a) (hv : v ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ w b) :
    v ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (a+b) := by
  have hm := mul_le_mul_of_nonneg_left (Real.add_rpow_le_rpow_add ha hb hp.le)
    (Real.rpow_nonneg hζ.le (2-p))
  refine ⟨?_, ?_, ?_⟩
  · change dist v.1 z.1 < a+b
    have hwa : dist w.1 z.1 < a := hw.1
    have hvb : dist v.1 w.1 < b := hv.1
    exact lt_of_le_of_lt (dist_triangle v.1 w.1 z.1) (by linarith)
  · nlinarith [hw.2.1, hv.2.1]
  · nlinarith [hw.2.2, hv.2.2]

private theorem cylinder_isOpen {n : ℕ} (p ζ : ℝ) (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) :
    IsOpen (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) :=
  Metric.isOpen_ball.prod isOpen_Ioo

private theorem cylinder_center_mem {n : ℕ} (p ζ : ℝ) (hζ : 0 < ζ)
    (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) (hr : 0 < r) : z ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r := by
  have ht := mul_pos (Real.rpow_pos_of_pos hζ (2-p)) (Real.rpow_pos_of_pos hr p)
  exact ⟨Metric.mem_ball_self hr, by constructor <;> linarith⟩

private theorem cylinder_five_cover {n : ℕ} {ι : Type*} (p ζ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (t : Set ι) (z : ι → PParabolic.HilbertVec n × ℝ)
    (r : ι → ℝ) (R : ℝ) (hr : ∀ i ∈ t, 0 < r i ∧ r i ≤ R) :
    ∃ I : Set ι, I ⊆ t ∧ I.Countable ∧
      I.PairwiseDisjoint (fun i => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z i) (r i)) ∧
      (⋃ i ∈ t, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z i) (r i)) ⊆ ⋃ i ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z i) (5*r i) := by
  obtain ⟨I, hIt, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun i => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z i) (r i)) t r 2 (by norm_num)
    (fun i hi => (hr i hi).1.le) R (fun i hi => (hr i hi).2)
    (fun i hi => ⟨z i, cylinder_center_mem p ζ hζ (z i) (r i) (hr i hi).1⟩)
  refine ⟨I, hIt, hd.countable_of_isOpen (fun _ _ => cylinder_isOpen _ _ _ _)
    (fun i hi => ⟨z i, cylinder_center_mem p ζ hζ (z i) (r i) (hr i (hIt hi)).1⟩), hd, ?_⟩
  intro v hv
  obtain ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.mp hv
  obtain ⟨j, hj, ⟨w, hwi, hwj⟩, hij⟩ := hc i hi
  have hwiz := cylinder_symm p ζ (z i) w (r i) hwi
  have hvw := cylinder_comp p ζ hp hζ w (z i) v (hr i hi).1.le (hr i hi).1.le hwiz hvi
  have hvj := cylinder_comp p ζ hp hζ (z j) w v (hr j (hIt hj)).1.le
    (by linarith [(hr i hi).1] : 0 ≤ r i+r i) hwj hvw
  exact Set.mem_iUnion₂.mpr ⟨j, hj,
    cylinder_mono p ζ hp hζ (z j) (by linarith [(hr i hi).1, (hr j (hIt hj)).1])
      (by linarith) hvj⟩

private theorem cylinder_volume_scale {n : ℕ} (p ζ : ℝ) (hζ : 0 < ζ)
    (z : PParabolic.HilbertVec n × ℝ) (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (a*r)) = ENNReal.ofReal (a^((n:ℝ)+p)) *
      volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) := by
  have _ := hζ
  have htime : ENNReal.ofReal ((z.2+ζ^(2-p)*(a*r)^p)-(z.2-ζ^(2-p)*(a*r)^p)) =
      ENNReal.ofReal (a^p) * ENNReal.ofReal ((z.2+ζ^(2-p)*r^p)-(z.2-ζ^(2-p)*r^p)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
    congr 1
    rw [Real.mul_rpow ha.le hr.le]
    ring
  unfold PParabolic.Regularity.Internal.Selection.Hot.cylinder
  rw [Measure.volume_eq_prod (PParabolic.HilbertVec n) ℝ, Measure.prod_prod, Measure.prod_prod,
    Measure.addHaar_ball_mul_of_pos volume z.1 ha r,
    Measure.addHaar_ball_center volume z.1 r, Real.volume_Ioo, Real.volume_Ioo, htime]
  have hdim : Module.finrank ℝ (PParabolic.HilbertVec n) = n := finrank_euclideanSpace_fin
  rw [hdim, Real.rpow_add ha, Real.rpow_natCast,
    ENNReal.ofReal_mul (pow_nonneg ha.le n)]
  ring

private theorem cylinder_volume_center {n : ℕ} (p ζ : ℝ)
    (z w : PParabolic.HilbertVec n × ℝ) (r : ℝ) :
    volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) = volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ w r) := by
  unfold PParabolic.Regularity.Internal.Selection.Hot.cylinder
  rw [Measure.volume_eq_prod (PParabolic.HilbertVec n) ℝ, Measure.prod_prod, Measure.prod_prod,
    Measure.addHaar_ball_center volume z.1 r, Measure.addHaar_ball_center volume w.1 r,
    Real.volume_Ioo, Real.volume_Ioo]
  congr 2
  ring

private theorem cylinder_volume_finite {n : ℕ} (p ζ : ℝ)
    (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) : volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) ≠ ⊤ := by
  unfold PParabolic.Regularity.Internal.Selection.Hot.cylinder
  rw [Measure.volume_eq_prod (PParabolic.HilbertVec n) ℝ, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_ne_top measure_ball_ne_top ENNReal.ofReal_ne_top

private theorem finite_cylinder_cover {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) (hr : 0 < r) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ (7:ℝ)^((n:ℝ)+p) ∧
      ∃ w : Fin k → PParabolic.HilbertVec n × ℝ,
        (∀ i, w i ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)) ∧
        PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r) ⊆ ⋃ i, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (w i) r := by
  classical
  let t := PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)
  obtain ⟨I, hIt, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun w => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ w (r/2)) t (fun _ => r/2) 2 (by norm_num)
    (fun _ _ => by linarith) (r/2) (fun _ _ => le_rfl)
    (fun w _ => ⟨w, cylinder_center_mem p ζ hζ w (r/2) (by linarith)⟩)
  have hcount := hd.countable_of_isOpen (fun w _ => cylinder_isOpen p ζ w (r/2))
    (fun w _ => ⟨w, cylinder_center_mem p ζ hζ w (r/2) (by linarith)⟩)
  have hunion : (⋃ w ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ w (r/2)) ⊆ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (7*(r/2)) := by
    apply iUnion₂_subset
    intro w hw v hv
    have hm := cylinder_comp p ζ hp hζ z w v (by linarith : 0 ≤ 3*r)
      (by linarith : 0 ≤ r/2) (hIt hw) hv
    simpa only [show 3*r+r/2=7*(r/2) by ring] using hm
  let c := volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (r/2))
  have hcpos : 0 < c := (cylinder_isOpen p ζ z (r/2)).measure_pos volume
    ⟨z, cylinder_center_mem p ζ hζ z (r/2) (by linarith)⟩
  have hsum : (∑' _ : I, c) ≤ volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (7*(r/2))) := by
    calc
      _ = ∑' w : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ w.val (r/2)) := by
        apply tsum_congr
        intro w
        exact cylinder_volume_center p ζ z w.val (r/2)
      _ = volume (⋃ w ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ w (r/2)) :=
        (measure_biUnion hcount hd (fun w _ => (cylinder_isOpen p ζ w (r/2)).measurableSet)).symm
      _ ≤ _ := measure_mono hunion
  have hfin : I.Finite := by
    by_contra hfin
    have hinf : I.Infinite := hfin
    let := hinf.to_subtype
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hcpos.ne'] at hsum
    exact cylinder_volume_finite p ζ z (7*(r/2)) (top_unique hsum)
  let : Fintype I := hfin.fintype
  have hcard : (Fintype.card I:ℝ) ≤ (7:ℝ)^((n:ℝ)+p) := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      cylinder_volume_scale p ζ hζ z 7 (r/2) (by norm_num) (by linarith)] at hsum
    have hh := (ENNReal.mul_le_mul_iff_left hcpos.ne' (cylinder_volume_finite p ζ z (r/2))).mp hsum
    have htoreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    simpa only [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 7) ((n:ℝ)+p))] using htoreal
  let e := Fintype.equivFin I
  let w := fun i => (e.symm i).val
  have hcover : t ⊆ ⋃ i, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (w i) r := by
    intro v hv
    obtain ⟨u, hu, ⟨a, hav, hau⟩, _⟩ := hc v hv
    have hva := cylinder_symm p ζ v a (r/2) hav
    have hm := cylinder_comp p ζ hp hζ u a v (by linarith : 0 ≤ r/2)
      (by linarith : 0 ≤ r/2) hau hva
    apply mem_iUnion.mpr
    refine ⟨e ⟨u,hu⟩, ?_⟩
    simpa only [w, Equiv.symm_apply_apply, show r/2+r/2=r by ring] using hm
  have hnon : 0 < Fintype.card I := by
    obtain ⟨i, _⟩ := mem_iUnion.mp (hcover (cylinder_center_mem p ζ hζ z (3*r) (by linarith)))
    exact Fin.pos_iff_nonempty.mpr ⟨i⟩
  exact ⟨Fintype.card I, hnon, hcard, w, fun i => hIt (e.symm i).property, hcover⟩

private theorem anisotropicDistance_lt_of_mem {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (z w : PParabolic.HilbertVec n × ℝ) (r : ℝ) (hr : 0 < r) (hw : w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) :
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

private theorem stoppingSet_eq_maximal {n : ℕ} (p ζ ρ δ : ℝ)
    (Q E : Set (PParabolic.HilbertVec n × ℝ)) :
    PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E = Q ∩ {w | ENNReal.ofReal δ < PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E w} := by
  ext w
  constructor
  · intro hw
    refine ⟨hw.1, ?_⟩
    have hm := hw.2
    simp only [mem_iUnion] at hm
    obtain ⟨z, hz, r, hr, hrρ, hqual, hmem⟩ := hm
    change ENNReal.ofReal δ < PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E w
    simp only [PParabolic.Regularity.Internal.Selection.Hot.maximalDensity, lt_iSup_iff]
    refine ⟨z, hz, r, hr, hrρ, hmem, ?_⟩
    exact (ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl (cylinder_volume_finite p ζ z r))).mpr hqual
  · intro hw
    have hm : ENNReal.ofReal δ < PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ Q E w := hw.2
    simp only [PParabolic.Regularity.Internal.Selection.Hot.maximalDensity, lt_iSup_iff] at hm
    obtain ⟨z, hz, r, hr, hrρ, hmem, hratio⟩ := hm
    refine ⟨hw.1, ?_⟩
    simp only [mem_iUnion]
    refine ⟨z, hz, r, hr, hrρ, ?_, hmem⟩
    exact (ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl (cylinder_volume_finite p ζ z r))).mp hratio

private theorem anisotropic_time_power (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ) (t : ℝ) :
    (ζ^((p-2)/p)*|t|^(1/p))^p = ζ^(p-2)*|t| := by
  rw [Real.mul_rpow (Real.rpow_nonneg hζ.le _) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul hζ.le, ← Real.rpow_mul (abs_nonneg _)]
  have hp0 : p ≠ 0 := by linarith
  have heq : ((p-2)/p)*p = p-2 := by field_simp
  have heq' : (1/p)*p = 1 := by field_simp
  rw [heq, heq', Real.rpow_one]

private theorem cylinder_mem_iff_distance_lt {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (z w : PParabolic.HilbertVec n × ℝ) (r : ℝ) (hr : 0 < r) :
    w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r ↔ PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w < r := by
  constructor
  · exact anisotropicDistance_lt_of_mem p ζ hp hζ z w r hr
  · intro hw
    have hh := (max_lt_iff.mp hw).2
    have hp0 : 0 < p := by linarith
    have hpow := (Real.rpow_lt_rpow_iff
      (mul_nonneg (Real.rpow_nonneg hζ.le _) (Real.rpow_nonneg (abs_nonneg _) _)) hr.le hp0).mpr hh
    rw [anisotropic_time_power p ζ hp hζ] at hpow
    have ht := mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hζ (2-p))
    have hcancel : ζ^(2-p)*ζ^(p-2)=1 := by rw [← Real.rpow_add hζ]; simp
    rw [← mul_assoc, hcancel, one_mul] at ht
    have ht' := abs_lt.mp ht
    refine ⟨?_, ?_, ?_⟩
    · change dist w.1 z.1 < r
      simpa only [dist_comm] using (max_lt_iff.mp hw).1
    · linarith [ht'.2]
    · linarith [ht'.1]

private theorem anisotropicDistance_triangle {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (z w v : PParabolic.HilbertVec n × ℝ) :
    PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z v ≤ PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w + PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ w v := by
  have hq0 : 0 ≤ 1/p := by positivity
  have hq1 : 1/p ≤ 1 := (div_le_one (by linarith : 0 < p)).mpr hp.le
  have ht : |z.2-v.2|^(1/p) ≤ |z.2-w.2|^(1/p)+|w.2-v.2|^(1/p) :=
    (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le z.2 w.2 v.2) hq0).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hq0 hq1)
  apply max_le_iff.mpr
  constructor
  · exact (dist_triangle z.1 w.1 v.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · calc
      _ ≤ ζ^((p-2)/p)*(|z.2-w.2|^(1/p)+|w.2-v.2|^(1/p)) :=
        mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hζ.le _)
      _ ≤ _ := by rw [mul_add]; exact add_le_add (le_max_right _ _) (le_max_right _ _)

private theorem cylinder_shrinks {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (z : PParabolic.HilbertVec n × ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r ⊆ Metric.ball z ε := by
  have _ := hζ
  have hp0 : 0 < p := by linarith
  have hl : Tendsto (fun r : ℝ => ζ^(2-p)*r^p) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => ζ^(2-p)*r^p) 0 :=
      (Real.continuous_rpow_const hp0.le).continuousAt.const_mul _
    simpa only [Real.zero_rpow hp0.ne', mul_zero] using
      (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < ε ∧ ζ^(2-p)*r^p < ε := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds, hl.eventually (eventually_lt_nhds hε)] with r hr hrε htε
    exact ⟨hr, hrε, htε⟩
  obtain ⟨r, hr, hrε, htε⟩ := hev.exists
  refine ⟨r, hr, ?_⟩
  intro w hw
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨lt_trans hw.1 hrε, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hw.2.1, hw.2.2]

@[instance_reducible] private def anisotropicMetric {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ) :
    MetricSpace (PParabolic.HilbertVec n × ℝ) :=
  MetricSpace.ofDistTopology (PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ)
    (fun z => by
      have hq : p⁻¹ ≠ 0 := by positivity
      simp [PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance, Real.zero_rpow hq])
    (fun z w => by simp only [PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance, dist_comm, abs_sub_comm])
    (anisotropicDistance_triangle p ζ hp hζ)
    (by
      intro S
      constructor
      · intro hS z hz
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS z hz
        obtain ⟨r, hr, hsub⟩ := cylinder_shrinks p ζ hp hζ z ε hε
        exact ⟨r, hr, fun w hw => hball (hsub ((cylinder_mem_iff_distance_lt p ζ hp hζ z w r hr).mpr hw))⟩
      · intro hS
        rw [isOpen_iff_mem_nhds]
        intro z hz
        obtain ⟨r, hr, hsub⟩ := hS z hz
        exact Filter.mem_of_superset ((cylinder_isOpen p ζ z r).mem_nhds (cylinder_center_mem p ζ hζ z r hr))
          (fun w hw => hsub w ((cylinder_mem_iff_distance_lt p ζ hp hζ z w r hr).mp hw)))
    (by
      intro z w heq
      have hx := le_max_left (dist z.1 w.1) (ζ^((p-2)/p)*|z.2-w.2|^(1/p))
      have ht := le_max_right (dist z.1 w.1) (ζ^((p-2)/p)*|z.2-w.2|^(1/p))
      change max _ _ = 0 at heq
      rw [heq] at hx ht
      have hspace : z.1=w.1 := dist_eq_zero.mp (le_antisymm hx dist_nonneg)
      have htime : z.2=w.2 := by
        by_contra hh
        have hh' : 0 < |z.2-w.2| := abs_pos.mpr (sub_ne_zero.mpr hh)
        have hpos := mul_pos (Real.rpow_pos_of_pos hζ ((p-2)/p)) (Real.rpow_pos_of_pos hh' (1/p))
        exact (not_lt_of_ge ht) hpos
      exact Prod.ext hspace htime)

private theorem ae_cylinder_density_one {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E) :
    ∀ᵐ z ∂volume.restrict E,
      Tendsto (fun r : ℝ => volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) / volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r))
        (𝓝[>] 0) (𝓝 1) := by
  let m := anisotropicMetric (n := n) p ζ hp hζ
  let : MetricSpace (PParabolic.HilbertVec n × ℝ) := m
  let : PseudoMetricSpace (PParabolic.HilbertVec n × ℝ) := m.toPseudoMetricSpace
  let : Dist (PParabolic.HilbertVec n × ℝ) := m.toPseudoMetricSpace.toDist
  have hball (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) (hr : 0 < r) :
      Metric.ball z r = PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r := by
    ext w
    rw [Metric.mem_ball]
    change PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ w z < r ↔ w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r
    simpa only [PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance, dist_comm, abs_sub_comm] using
      (cylinder_mem_iff_distance_lt p ζ hp hζ z w r hr).symm
  have hd : 0 < (n:ℝ)+p := by positivity
  have hclosedvol (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) (hr : 0 < r) :
      volume (Metric.closedBall z r) = volume (Metric.ball z r) := by
    apply le_antisymm _ (measure_mono Metric.ball_subset_closedBall)
    have hlim : Tendsto (fun a : ℝ => ENNReal.ofReal (a^((n:ℝ)+p)))
        (𝓝[>] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun a : ℝ => ENNReal.ofReal (a^((n:ℝ)+p))) 1 :=
        (ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const hd.le)).continuousAt
      simpa only [Real.one_rpow, ENNReal.ofReal_one] using
        (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1))
    have hlim' := ENNReal.Tendsto.mul_const hlim (Or.inl (by norm_num : (1:ℝ≥0∞) ≠ 0) :
      (1:ℝ≥0∞) ≠ 0 ∨ volume (Metric.ball z r) ≠ ⊤)
    rw [one_mul] at hlim'
    apply ge_of_tendsto hlim'
    filter_upwards [self_mem_nhdsWithin] with a ha
    change 1 < a at ha
    have ha0 : 0 < a := lt_trans zero_lt_one ha
    calc
      volume (Metric.closedBall z r) ≤ volume (Metric.ball z (a*r)) :=
        measure_mono (Metric.closedBall_subset_ball (by nlinarith))
      _ = _ := by rw [hball z (a*r) (mul_pos ha0 hr), hball z r hr,
        cylinder_volume_scale p ζ hζ z a r ha0 hr]
  let C : NNReal := Real.toNNReal ((4:ℝ)^((n:ℝ)+p))
  let : IsUnifLocDoublingMeasure (volume : Measure (PParabolic.HilbertVec n × ℝ)) := by
    constructor
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr z
    change 0 < r at hr
    rw [hclosedvol z (2*r) (by linarith), hclosedvol z r hr,
      hball z (2*r) (by linarith), hball z r hr]
    calc
      volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (2*r)) ≤ volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (4*r)) :=
        measure_mono (cylinder_mono p ζ hp hζ z (by linarith) (by linarith))
      _ = _ := cylinder_volume_scale p ζ hζ z 4 r (by norm_num) hr
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume E 0] with z hz
  have hlim := hz (fun _ : ℝ => z) id tendsto_id
    (Filter.Eventually.of_forall (fun _ => Metric.mem_closedBall_self (by simp : (0:ℝ) ≤ 0*_)))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hnum := Measure.measure_inter_eq_of_measure_eq hE (hclosedvol z r hr).symm
    Metric.ball_subset_closedBall (by rw [hball z r hr]; exact cylinder_volume_finite p ζ z r)
  dsimp only [id_eq]
  rw [inter_comm E, ← hnum, hclosedvol z r hr, hball z r hr, inter_comm]


private theorem ae_cylinder_density_three {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E) :
    ∀ᵐ z ∂volume.restrict E,
      Tendsto (fun r : ℝ => volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)) / volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((3:ℝ)^((n:ℝ)+p)))) := by
  have hmul : Tendsto (fun r : ℝ => 3*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun r : ℝ => 3*r) 0 := by fun_prop
      simpa only [mul_zero] using (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      change 0 < 3*r
      exact mul_pos (by norm_num) hr
  let C := ENNReal.ofReal ((3:ℝ)^((n:ℝ)+p))
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  filter_upwards [ae_cylinder_density_one p ζ hp hζ E hE] with z hz
  have hh := ENNReal.Tendsto.const_mul (a := C) (hz.comp hmul) (Or.inl (by norm_num : (1:ℝ≥0∞) ≠ 0))
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp only [Function.comp_apply]
  rw [cylinder_volume_scale p ζ hζ z 3 r (by norm_num) hr]
  change C * (volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)) / (C*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r))) = _
  rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hC0 hCt]

private theorem relative_whitney_radii {n : ℕ} (p ζ ρ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (hρ : 0 < ρ) (Q D : Set (PParabolic.HilbertVec n × ℝ)) (hD : IsOpen D) (hDQ : D ⊆ Q)
    (hne : D ≠ Q) (hnolarge : ∀ y ∈ Q, ¬PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q ⊆ D) :
    ∃ r : D → ℝ, (∀ z, 0 < r z ∧ r z < ρ/16) ∧
      (∀ z, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q ⊆ D) ∧
      (∀ z, ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) := by
  classical
  let m := anisotropicMetric (n := n) p ζ hp hζ
  let : MetricSpace (PParabolic.HilbertVec n × ℝ) := m
  let : PseudoMetricSpace (PParabolic.HilbertVec n × ℝ) := m.toPseudoMetricSpace
  let : Dist (PParabolic.HilbertVec n × ℝ) := m.toDist
  have hball (z : PParabolic.HilbertVec n × ℝ) (r : ℝ) (hr : 0 < r) :
      Metric.ball z r = PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r := by
    ext w
    rw [Metric.mem_ball]
    change PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ w z < r ↔ w ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r
    simpa only [PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance, dist_comm, abs_sub_comm] using
      (cylinder_mem_iff_distance_lt p ζ hp hζ z w r hr).symm
  have hA : (Q \ D).Nonempty := by
    by_contra hA
    apply hne
    apply Subset.antisymm hDQ
    intro z hz
    by_contra hzD
    exact hA ⟨z,hz,hzD⟩
  have hlocal (z : D) : ∃ r : ℝ, (0 < r ∧ r < ρ/16) ∧
      PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val r ∩ Q ⊆ D ∧ ∃ η ∈ Q \ D, η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r) := by
    let a := Metric.infDist z.val (Q \ D)
    have ha0 : 0 < a := by
      apply (Metric.infDist_pos_iff_notMem_closure hA).mp
      intro hz
      have hh := closure_minimal (show Q \ D ⊆ Dᶜ from fun _ h => h.2) hD.isClosed_compl hz
      exact hh z.property
    have haρ : a < ρ/4 := by
      obtain ⟨η, hη, hηD⟩ := Set.not_subset.mp (hnolarge z.val (hDQ z.property))
      have hηball : η ∈ Metric.ball z.val (ρ/4) := by rw [hball _ _ (by linarith)]; exact hη.1
      have hdist : dist z.val η < ρ/4 := by simpa only [Metric.mem_ball, dist_comm] using hηball
      exact (Metric.infDist_le_dist_of_mem (show η ∈ Q \ D from ⟨hη.2,hηD⟩)).trans_lt hdist
    let r := 9*a/40
    have hr0 : 0 < r := by dsimp [r]; positivity
    have hrρ : r < ρ/16 := by dsimp [r]; linarith
    have hra : r < a := by dsimp [r]; linarith
    have ha5 : a < 5*r := by dsimp [r]; linarith
    refine ⟨r, ⟨hr0, hrρ⟩, ?_, ?_⟩
    · intro w hw
      by_contra hwD
      have hwball : w ∈ Metric.ball z.val r := by rw [hball _ _ hr0]; exact hw.1
      have hdist : dist z.val w < r := by simpa only [Metric.mem_ball, dist_comm] using hwball
      have hh : a ≤ dist z.val w := Metric.infDist_le_dist_of_mem (show w ∈ Q \ D from ⟨hw.2,hwD⟩)
      linarith
    · obtain ⟨η, hη, hdist⟩ := (Metric.infDist_lt_iff hA).mp ha5
      refine ⟨η, hη, ?_⟩
      rw [← hball _ _ (by linarith)]
      simpa only [Metric.mem_ball, dist_comm] using hdist
  choose r hr hsub hη using hlocal
  exact ⟨r, hr, hsub, hη⟩

private theorem spatial_segment_list {n : ℕ} (y x : PParabolic.HilbertVec n)
    (hy : y ∈ Metric.closedBall 0 4) (hx : x ∈ Metric.closedBall 0 4) :
    ∃ s : List (PParabolic.HilbertVec n), s.length = 65 ∧ s.head? = some y ∧
      s.getLast? = some x ∧
      (∀ v ∈ s, v ∈ Metric.closedBall 0 4) ∧
      s.IsChain (fun v w => dist v w ≤ (1/8:ℝ)) := by
  let f : Fin 65 → PParabolic.HilbertVec n := fun i => y+((i:ℝ)/64) • (x-y)
  have hn : List.ofFn f ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp only [List.length_ofFn, List.length_nil] at hh
    omega
  have hxy : ‖x-y‖ ≤ 8 := by
    have hy' : ‖y‖ ≤ 4 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    have hx' : ‖x‖ ≤ 4 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    exact (norm_sub_le x y).trans (by linarith)
  refine ⟨List.ofFn f, List.length_ofFn, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_eq_some_head hn, List.head_ofFn]
    simp [f]
  · rw [List.getLast?_eq_some_getLast hn, List.getLast_ofFn]
    norm_num [f]
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    have hi0 : (0:ℝ) ≤ (i:ℝ)/64 := by positivity
    have hi1 : (i:ℝ)/64 ≤ 1 := by
      have hi : (i:ℝ) < 65 := by exact_mod_cast i.isLt
      have hi' : (i:ℝ) ≤ 64 := by exact_mod_cast (show i.val ≤ 64 by omega)
      linarith
    have hcombo := (convex_closedBall (0 : PParabolic.HilbertVec n) 4) hy hx
      (show 0 ≤ 1-(i:ℝ)/64 by linarith) hi0 (show 1-(i:ℝ)/64+(i:ℝ)/64=1 by ring)
    have heq : f i = (1-(i:ℝ)/64) • y+((i:ℝ)/64) • x := by
      dsimp [f]
      module
    rw [heq]
    exact hcombo
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    rw [dist_eq_norm]
    have hv : f ⟨i, by omega⟩-f ⟨i+1, hi⟩ = -(1/64:ℝ) • (x-y) := by
      dsimp [f]
      push_cast
      module
    rw [hv, norm_smul]
    norm_num
    linarith

private theorem spatial_list_walk {n : ℕ} (xs : List (PParabolic.HilbertVec n))
    (hxs : ∀ x ∈ xs, x ∈ Metric.closedBall 0 4) :
    ∀ y ∈ Metric.closedBall (0 : PParabolic.HilbertVec n) 4,
      ∃ s : List (PParabolic.HilbertVec n), s.length = 65*xs.length+1 ∧ s.head? = some y ∧
        (∀ v ∈ s, v ∈ Metric.closedBall 0 4) ∧
        s.IsChain (fun v w => dist v w ≤ (1/8:ℝ)) ∧ xs ⊆ s := by
  induction xs with
  | nil =>
    intro y hy
    exact ⟨[y], by simp, rfl, by simpa using hy, by simp, by simp⟩
  | cons x xs ih =>
    intro y hy
    have hx := hxs x (by simp)
    obtain ⟨t, htl, hth, htt, htball, htchain⟩ := spatial_segment_list y x hy hx
    obtain ⟨s, hsl, hsh, hsball, hschain, hxsS⟩ := ih (fun v hv => hxs v (by simp [hv])) x hx
    refine ⟨t++s, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, htl, hsl, List.length_cons]
      omega
    · rw [List.head?_append, hth]
      rfl
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact htball v hv
      · exact hsball v hv
    · apply htchain.append hschain
      intro v hv w hw
      simp only [htt, Option.mem_def, Option.some.injEq] at hv
      simp only [hsh, Option.mem_def, Option.some.injEq] at hw
      subst v
      subst w
      simp
    · intro v hv
      rcases List.mem_cons.mp hv with hv | hv
      · subst v
        apply List.mem_append.mpr
        right
        exact List.mem_of_mem_head? hsh
      · exact List.mem_append.mpr (Or.inr (hxsS hv))

theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.relative_volume {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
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
  have hz' : z.1 ∈ Metric.ball x0 R0 ∧ z.2 ∈ Ioo t0 (t0+T0) := hz
  have hrR : r ≤ R0 := by linarith
  obtain ⟨c, hcx, hcball⟩ := Wiener.Selection.Hot.inward_half_ball x0 z.1 R0 r hz'.1 hr hrR
  have hhalf : ζ^(2-p)*r^p ≤ T0/4 :=
    Wiener.Selection.Hot.cylinder_half_length_bound p ζ T0 ρ r hp hζ hT hr hρT hrρ
  have hℓ : 0 < ζ^(2-p)*r^p := mul_pos (Real.rpow_pos_of_pos hζ _) (Real.rpow_pos_of_pos hr _)
  have htime := Wiener.Selection.Hot.time_half_volume t0 T0 z.2 (ζ^(2-p)*r^p) hz'.2 hℓ (by linarith)
  have hvol := Wiener.Selection.Hot.half_ball_volume c z.1 r
  refine ⟨c, hcx, hcball, hvol, hhalf, htime, ?_⟩
  have hfac : ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)) =
      ENNReal.ofReal ((2:ℝ)^(-(n:ℝ))) * ENNReal.ofReal (1/2:ℝ) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    congr 1
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one]
    ring
  unfold PParabolic.Regularity.Internal.Selection.Hot.cylinder PParabolic.Regularity.Internal.Selection.Hot.baseCylinder
  rw [prod_inter_prod, Measure.volume_eq_prod (PParabolic.HilbertVec n) ℝ, Measure.prod_prod, Measure.prod_prod, hfac]
  calc
    _ = (ENNReal.ofReal ((2:ℝ)^(-(n:ℝ))) * volume (Metric.ball z.1 r)) *
        (ENNReal.ofReal (1/2:ℝ) * volume (Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p))) := by ring
    _ ≤ volume (Metric.ball c (r/2)) *
        volume (Ioo (z.2-ζ^(2-p)*r^p) (z.2+ζ^(2-p)*r^p) ∩ Ioo t0 (t0+T0)) := by
      rw [← hvol]
      exact mul_le_mul_right htime _
    _ ≤ _ := mul_le_mul_left (measure_mono hcball) _

theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.finite_spatial_walk (n : ℕ) :
    ∃ L : ℕ, ∀ y ∈ Metric.ball (0 : PParabolic.HilbertVec n) 3,
      ∃ z : Fin (L+1) → PParabolic.HilbertVec n,
        z 0 = y ∧ (∀ i, z i ∈ Metric.closedBall 0 4) ∧
        (∀ i : Fin L, dist (z i.castSucc) (z i.succ) ≤ (1/8:ℝ)) ∧
        Metric.ball (0 : PParabolic.HilbertVec n) 4 ⊆ ⋃ i, Metric.ball (z i) (1/8) ∧
        (∀ i, Metric.ball (z i) (4*(1/8:ℝ)) ⊆ Metric.ball 0 (9/2)) ∧
        IsCompact (closure (Metric.ball (0 : PParabolic.HilbertVec n) (9/2))) ∧
        closure (Metric.ball (0 : PParabolic.HilbertVec n) (9/2)) ⊆ Metric.ball 0 8 := by
  classical
  obtain ⟨t, ht, htf, hcover⟩ :=
    (isCompact_closedBall (0 : PParabolic.HilbertVec n) 4).finite_cover_balls
      (by norm_num : (0:ℝ)<1/8)
  let xs := htf.toFinset.toList
  have hxs (x) (hx : x ∈ xs) : x ∈ Metric.closedBall (0 : PParabolic.HilbertVec n) 4 := by
    apply ht
    simpa only [xs, Finset.mem_toList, Set.Finite.mem_toFinset] using hx
  refine ⟨65*xs.length, ?_⟩
  intro y hy
  have hy4 : y ∈ Metric.closedBall (0 : PParabolic.HilbertVec n) 4 := by
    have hy3 : dist y 0 < 3 := hy
    change dist y 0 ≤ 4
    linarith
  obtain ⟨s, hsl, hsh, hsball, hschain, hxsS⟩ := Wiener.Selection.Hot.spatial_list_walk xs hxs y hy4
  let z : Fin (65*xs.length+1) → PParabolic.HilbertVec n := fun i => s[i.val]'(by omega)
  have hz0 : z 0 = y := by
    have heq : s[0]'(by omega) = y :=
      (List.getElem_zero (by omega)).trans (List.head_of_head?_eq_some hsh)
    simpa only [z, Fin.val_zero] using heq
  have hzball (i) : z i ∈ Metric.closedBall (0 : PParabolic.HilbertVec n) 4 :=
    hsball _ (List.getElem_mem (by omega))
  refine ⟨z, hz0, hzball, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact List.isChain_iff_getElem.mp hschain i.val (by omega)
  · intro x hx
    have hx4 : x ∈ Metric.closedBall (0 : PParabolic.HilbertVec n) 4 := Metric.ball_subset_closedBall hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp (hcover hx4)
    have hvxs : v ∈ xs := by simpa only [xs, Finset.mem_toList, Set.Finite.mem_toFinset] using hv
    obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp (hxsS hvxs)
    apply Set.mem_iUnion.mpr
    refine ⟨⟨i, by omega⟩, ?_⟩
    change x ∈ Metric.ball s[i] (1/8)
    rwa [hiv]
  · intro i x hx
    have hxi : dist x (z i) < 4*(1/8:ℝ) := hx
    have hzi : dist (z i) 0 ≤ 4 := hzball i
    change dist x 0 < 9/2
    exact lt_of_le_of_lt (dist_triangle x (z i) 0) (by linarith)
  · exact (isCompact_closedBall (0 : PParabolic.HilbertVec n) (9/2)).of_isClosed_subset
      isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  · intro x hx
    have hxball : x ∈ Metric.closedBall (0 : PParabolic.HilbertVec n) (9/2) :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hx
    change dist x 0 < 8
    have hxd : dist x 0 ≤ 9/2 := hxball
    linarith

theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.maximal_set_and_density {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 ρ δ : ℝ)
    (hR : 0 < R0) (hT : 0 < T0) (hρ : 0 < ρ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) :
    PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E =
      PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ∩
        {z | ENNReal.ofReal δ < PParabolic.Regularity.Internal.Selection.Hot.maximalDensity p ζ ρ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E z} ∧
    IsOpen (PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) ∧
    volume (E \ PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) = 0 ∧
    (∀ᵐ z ∂volume.restrict E,
      Tendsto (fun r : ℝ =>
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)) / volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((3:ℝ)^((n:ℝ)+p))))) := by
  have _ := hR
  have _ := hT
  have _ := hδ
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
  have hopen : IsOpen D := Wiener.Selection.Hot.stoppingSet_isOpen p ζ ρ δ Q E
    ((Metric.isOpen_ball (x := x0) (ε := R0)).prod (isOpen_Ioo (a := t0) (b := t0+T0)))
  have hdensity := Wiener.Selection.Hot.ae_cylinder_density_three p ζ hp hζ E hE
  have hδC : ENNReal.ofReal δ < ENNReal.ofReal ((3:ℝ)^((n:ℝ)+p)) := by
    have hdim : 0 ≤ (n:ℝ)+p := by positivity
    have hpow := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 3) hdim
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) _)).mpr (lt_of_lt_of_le hδ1 hpow)
  have hae : ∀ᵐ z ∂volume.restrict E, z ∈ D := by
    filter_upwards [hdensity, ae_restrict_mem hE] with z hz hzE
    have hevratio := hz.eventually (eventually_gt_nhds hδC)
    have hevrad : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < ρ := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds] with r hr hrρ
      exact ⟨hr, hrρ⟩
    obtain ⟨r, ⟨hr, hrρ⟩, hratio⟩ := (hevrad.and hevratio).exists
    have hzQ : z ∈ Q := hEQ hzE
    have hqual := (ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl (Wiener.Selection.Hot.cylinder_volume_finite p ζ z r))).mp hratio
    refine ⟨hzQ, ?_⟩
    simp only [mem_iUnion]
    exact ⟨z, hzQ, r, hr, hrρ, hqual, Wiener.Selection.Hot.cylinder_center_mem p ζ hζ z (3*r) (by linarith)⟩
  have hzero : volume (E \ D) = 0 := by
    have hz : (volume.restrict E) Dᶜ = 0 := ae_iff.mp hae
    rw [Measure.restrict_apply hopen.measurableSet.compl] at hz
    simpa only [sdiff_eq, inter_comm] using hz
  exact ⟨Wiener.Selection.Hot.stoppingSet_eq_maximal p ζ ρ δ Q E, hopen, hzero, hdensity⟩

theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.qualifying_selection {n : ℕ} (p ζ ρ δ : ℝ)
    (Q E : Set (PParabolic.HilbertVec n × ℝ)) (y : PParabolic.HilbertVec n × ℝ)
    (hlarge : PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q ⊆ PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E) :
    ∀ η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q,
      ∃ z ∈ Q, ∃ r : ℝ, 0 < r ∧ r < ρ ∧ η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r) ∧
        ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) <
          volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)) := by
  intro η hη
  have hm := (hlarge hη).2
  simp only [mem_iUnion] at hm
  obtain ⟨z, hz, r, hr, hrρ, hqual, hmem⟩ := hm
  exact ⟨z, hz, r, hr, hrρ, hmem, hqual⟩


private theorem qualifying_five_cover_subtype {n : ℕ} (p ζ ρ δ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (Q E : Set (PParabolic.HilbertVec n × ℝ)) (y : PParabolic.HilbertVec n × ℝ)
    (z : ((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q) : Set (PParabolic.HilbertVec n × ℝ)) → PParabolic.HilbertVec n × ℝ)
    (r : ((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q) : Set (PParabolic.HilbertVec n × ℝ)) → ℝ)
    (hz : ∀ η, z η ∈ Q)
    (hr : ∀ η, 0 < r η ∧ r η < ρ/8)
    (hη : ∀ η, η.val ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η))
    (hqual : ∀ η, ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) <
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η))) :
    ∃ I : Set (((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q) : Set (PParabolic.HilbertVec n × ℝ))), I.Countable ∧
      I.PairwiseDisjoint (fun η => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) ∧
      PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q ⊆ ⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (15*r η) ∧
      (∀ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η) ⊆ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
  have _ := hρ
  have _ := hz
  have _ := hqual
  obtain ⟨I, _, hcount, hd, hc⟩ := cylinder_five_cover p ζ hp hζ (Set.univ : Set (((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q) : Set (PParabolic.HilbertVec n × ℝ)))) z
    (fun η => 3*r η) (3*ρ/8)
    (fun η _ => ⟨by linarith [(hr η).1], by linarith [(hr η).2]⟩)
  refine ⟨I, hcount, hd, ?_, ?_⟩
  · intro η hmem
    have hm : η ∈ ⋃ a ∈ (Set.univ : Set (((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q) : Set (PParabolic.HilbertVec n × ℝ)))), PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z a) (3*r a) :=
      Set.mem_iUnion₂.mpr ⟨⟨η, hmem⟩, Set.mem_univ _, hη ⟨η, hmem⟩⟩
    have hh := hc hm
    simpa only [show ∀ a, 5*(3*r a)=15*r a by intro a; ring] using hh
  · intro η _ v hv
    have hreverse := cylinder_symm p ζ (z η) η.val (3*r η) (hη η)
    have hvη := cylinder_comp p ζ hp hζ η.val (z η) v
      (by linarith [(hr η).1] : 0 ≤ 3*r η) (by linarith [(hr η).1]) hreverse hv
    have hvy := cylinder_comp p ζ hp hζ y η.val v
      (by linarith : 0 ≤ ρ/4) (by linarith [(hr η).1]) η.property.1 hvη
    exact cylinder_mono p ζ hp hζ y (by linarith [(hr η).1])
      (by linarith [(hr η).2]) hvy


theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.qualifying_five_cover {n : ℕ} (p ζ ρ δ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (Q E : Set (PParabolic.HilbertVec n × ℝ)) (y : PParabolic.HilbertVec n × ℝ)
    (z : ((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q) : Set (PParabolic.HilbertVec n × ℝ)) → PParabolic.HilbertVec n × ℝ)
    (r : ((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q) : Set (PParabolic.HilbertVec n × ℝ)) → ℝ)
    (hz : ∀ η, z η ∈ Q)
    (hr : ∀ η, 0 < r η ∧ r η < ρ/8)
    (hη : ∀ η, η.val ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η))
    (hqual : ∀ η, ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (r η)) <
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η))) :
    ∃ I : Set ((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q) : Set (PParabolic.HilbertVec n × ℝ)), I.Countable ∧
      I.PairwiseDisjoint (fun η => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) ∧
      PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q ⊆ ⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (15*r η) ∧
      (∀ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η) ⊆ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
  have _ := hρ
  have _ := hz
  have _ := hqual
  obtain ⟨I, _, hcount, hd, hc⟩ := Wiener.Selection.Hot.cylinder_five_cover p ζ hp hζ (Set.univ : Set (((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q) : Set (PParabolic.HilbertVec n × ℝ)))) z
    (fun η => 3*r η) (3*ρ/8)
    (fun η _ => ⟨by linarith [(hr η).1], by linarith [(hr η).2]⟩)
  refine ⟨I, hcount, hd, ?_, ?_⟩
  · intro η hmem
    have hm : η ∈ ⋃ a ∈ (Set.univ : Set (((PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q) : Set (PParabolic.HilbertVec n × ℝ)))), PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z a) (3*r a) :=
      Set.mem_iUnion₂.mpr ⟨⟨η, hmem⟩, Set.mem_univ _, hη ⟨η, hmem⟩⟩
    have hh := hc hm
    simpa only [show ∀ a, 5*(3*r a)=15*r a by intro a; ring] using hh
  · intro η _ v hv
    have hreverse := Wiener.Selection.Hot.cylinder_symm p ζ (z η) η.val (3*r η) (hη η)
    have hvη := Wiener.Selection.Hot.cylinder_comp p ζ hp hζ η.val (z η) v
      (by linarith [(hr η).1] : 0 ≤ 3*r η) (by linarith [(hr η).1]) hreverse hv
    have hvy := Wiener.Selection.Hot.cylinder_comp p ζ hp hζ y η.val v
      (by linarith : 0 ≤ ρ/4) (by linarith [(hr η).1]) η.property.1 hvη
    exact Wiener.Selection.Hot.cylinder_mono p ζ hp hζ y (by linarith [(hr η).1])
      (by linarith [(hr η).2]) hvy

theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.large_radius_concentration {n : ℕ} (p ζ ρ δ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (Q E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (z η : PParabolic.HilbertVec n × ℝ) (hη : η ∈ Q) (r : ℝ)
    (hr : ρ/8 ≤ r) (hrρ : r < ρ) (hzη : η ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r))
    (hqual : ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) <
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r))) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ (7:ℝ)^((n:ℝ)+p) ∧
      ∃ w : Fin k → PParabolic.HilbertVec n × ℝ,
        (∀ i, w i ∈ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*ρ)) ∧
        PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*ρ) ⊆ ⋃ i, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (w i) ρ ∧
        ∃ i : Fin k,
          PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ (w i) η < 6*ρ ∧
          ENNReal.ofReal ((k:ℝ)⁻¹ * (8:ℝ)^(-((n:ℝ)+p)) * δ) *
            volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (w i) ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (w i) ρ) := by
  classical
  have _ := hE
  have _ := hη
  have _ := hδ
  obtain ⟨k, hk, hkb, w, hw, hcover⟩ := Wiener.Selection.Hot.finite_cylinder_cover p ζ hp hζ z ρ hρ
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hr0 : 0 < r := by linarith
  have hscale : volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (ρ/8)) =
      ENNReal.ofReal ((8:ℝ)^(-((n:ℝ)+p))) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) := by
    have hh := Wiener.Selection.Hot.cylinder_volume_scale p ζ hζ z (1/8) ρ (by norm_num) hρ
    rw [show (1/8:ℝ)*ρ=ρ/8 by ring] at hh
    simpa only [Real.rpow_neg_eq_inv_rpow, inv_eq_one_div] using hh
  have hlow : ENNReal.ofReal ((8:ℝ)^(-((n:ℝ)+p))*δ) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) <
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)) := by
    calc
      _ = ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (ρ/8)) := by
        rw [hscale, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        ring
      _ ≤ ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z r) :=
        mul_le_mul_right (measure_mono (Wiener.Selection.Hot.cylinder_mono p ζ hp hζ z (by linarith) hr)) _
      _ < _ := hqual
  have hsum : volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z (3*r)) ≤
      ∑ i : Fin k, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (w i) ρ) := by
    calc
      _ ≤ volume (⋃ i, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (w i) ρ) := by
        apply measure_mono
        intro x hx
        have hxρ := Wiener.Selection.Hot.cylinder_mono p ζ hp hζ z (by linarith : 0 ≤ 3*r)
          (by linarith : 3*r ≤ 3*ρ) hx.2
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hxρ)
        exact mem_iUnion.mpr ⟨i, hx.1, hi⟩
      _ ≤ _ := measure_iUnion_fintype_le volume _
  have hcancel : (k:ℝ≥0∞) * ENNReal.ofReal ((k:ℝ)⁻¹*(8:ℝ)^(-((n:ℝ)+p))*δ) =
      ENNReal.ofReal ((8:ℝ)^(-((n:ℝ)+p))*δ) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hkR.le]
    congr 1
    field_simp
  have hsum' : (∑ i : Fin k,
      ENNReal.ofReal ((k:ℝ)⁻¹*(8:ℝ)^(-((n:ℝ)+p))*δ) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (w i) ρ)) <
      ∑ i : Fin k, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (w i) ρ) := by
    have hsame (i : Fin k) := Wiener.Selection.Hot.cylinder_volume_center p ζ (w i) z ρ
    simp_rw [hsame]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, hcancel]
    exact hlow.trans_le hsum
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hsum'
  refine ⟨k, hk, hkb, w, hw, hcover, i, ?_, hi.le⟩
  have hηρ := Wiener.Selection.Hot.cylinder_mono p ζ hp hζ z (by linarith : 0 ≤ 3*r)
    (by linarith : 3*r ≤ 3*ρ) hzη
  have hzi := Wiener.Selection.Hot.cylinder_symm p ζ z (w i) (3*ρ) (hw i)
  have hm := Wiener.Selection.Hot.cylinder_comp p ζ hp hζ (w i) z η
    (by linarith : 0 ≤ 3*ρ) (by linarith : 0 ≤ 3*ρ) hzi hηρ
  exact Wiener.Selection.Hot.anisotropicDistance_lt_of_mem p ζ hp hζ (w i) η (6*ρ)
    (by linarith) (by simpa only [show 3*ρ+3*ρ=6*ρ by ring] using hm)

theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.global_qualifying_charge {n : ℕ} (p ζ ρ δ : ℝ)
    (hp : 1 < p) (hζ : 0 < ζ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 : ℝ) (hR : 0 < R0) (hT : 0 < T0)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hD : PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E = PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) :
    ∃ S : Set ((PParabolic.HilbertVec n × ℝ) × ℝ), S.Countable ∧
      (∀ v ∈ S, v.1 ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ∧ 0 < v.2 ∧ v.2 < ρ ∧
        ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.1 v.2) <
          volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.1 (3*v.2))) ∧
      S.PairwiseDisjoint (fun v => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.1 (3*v.2)) ∧
      PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ⊆ ⋃ v ∈ S, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.1 (15*v.2) ∧
      ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p)) * δ) * volume (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) ≤
        volume E := by
  classical
  have _ := hρ
  have _ := hR
  have _ := hT
  have _ := hEQ
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let t : Set ((PParabolic.HilbertVec n × ℝ) × ℝ) := {v | v.1 ∈ Q ∧ 0 < v.2 ∧ v.2 < ρ ∧
    ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.1 v.2) < volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.1 (3*v.2))}
  obtain ⟨S, hSt, hcount, hd, hc⟩ := Wiener.Selection.Hot.cylinder_five_cover p ζ hp hζ t Prod.fst
    (fun v => 3*v.2) (3*ρ)
    (fun v hv => ⟨by linarith [hv.2.1], by linarith [hv.2.2.1]⟩)
  have hcover : Q ⊆ ⋃ v ∈ S, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.1 (15*v.2) := by
    intro w hw
    have hm : w ∈ PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E := by rw [hD]; exact hw
    have hm' := hm.2
    simp only [mem_iUnion] at hm'
    obtain ⟨z, hz, r, hr, hrρ, hqual, hmem⟩ := hm'
    have hmem' : w ∈ ⋃ v ∈ t, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.1 (3*v.2) :=
      Set.mem_iUnion₂.mpr ⟨(z,r), ⟨hz, hr, hrρ, hqual⟩, hmem⟩
    simpa only [show ∀ v : (PParabolic.HilbertVec n × ℝ) × ℝ, 5*(3*v.2)=15*v.2 by intro v; ring] using hc hmem'
  refine ⟨S, hcount, fun v hv => hSt hv, hd, hcover, ?_⟩
  let K := ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ)
  have hfactor : K * ENNReal.ofReal ((15:ℝ)^((n:ℝ)+p)) = ENNReal.ofReal δ := by
    dsimp [K]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      (15:ℝ)^(-((n:ℝ)+p))*δ*15^((n:ℝ)+p) =
          (15^(-((n:ℝ)+p))*15^((n:ℝ)+p))*δ := by ring
      _ = δ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<15)]; simp
  have hpoint (v : S) : K * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.val.1 (15*v.val.2)) ≤
      volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.val.1 (3*v.val.2)) := by
    rw [Wiener.Selection.Hot.cylinder_volume_scale p ζ hζ v.val.1 15 v.val.2 (by norm_num) (hSt v.property).2.1,
      ← mul_assoc, hfactor]
    exact (hSt v.property).2.2.2.le
  have hdE : S.PairwiseDisjoint (fun v => E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.1 (3*v.2)) := by
    intro v hv w hw hvw
    exact (hd hv hw hvw).mono inter_subset_right inter_subset_right
  calc
    K * volume Q ≤ K * volume (⋃ v ∈ S, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.1 (15*v.2)) :=
      mul_le_mul_right (measure_mono hcover) K
    _ ≤ K * ∑' v : S, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.val.1 (15*v.val.2)) :=
      mul_le_mul_right (measure_biUnion_le volume hcount _) K
    _ = ∑' v : S, K * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.val.1 (15*v.val.2)) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' v : S, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.val.1 (3*v.val.2)) := ENNReal.tsum_le_tsum hpoint
    _ = volume (⋃ v ∈ S, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ v.1 (3*v.2)) :=
      (measure_biUnion hcount hdE (fun v _ => hE.inter (Wiener.Selection.Hot.cylinder_isOpen p ζ v.1 (3*v.2)).measurableSet)).symm
    _ ≤ volume E := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)


private theorem whitney_case_charge {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 ρ δ : ℝ) (hT : 0 < T0) (hρ : 0 < ρ)
    (hρbound : ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20) (hδ : 0 < δ) (hδ1 : δ < 1)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E) (hEQ : E ⊆ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hne : PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E ≠ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hnolarge : ∀ y ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0,
      ¬PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ⊆
        PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) :
    volume E ≤ ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ) *
      volume (PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) := by
  classical
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
  have hρR : ρ ≤ R0/20 := by linarith [min_le_left R0 (ζ^((p-2)/p)*T0^(1/p))]
  have hρT : ρ ≤ ζ^((p-2)/p)*T0^(1/p)/20 := by linarith [min_le_right R0 (ζ^((p-2)/p)*T0^(1/p))]
  have hR : 0 < R0 := by linarith
  obtain ⟨_, hDopen, hED, _⟩ := PParabolic.Regularity.Internal.Selection.Hot.maximal_set_and_density p ζ hp hζ x0 R0 t0 T0 ρ δ
    hR hT hρ hδ hδ1 E hE hEQ
  have hDQ : D ⊆ Q := inter_subset_left
  obtain ⟨r, hr, hsub, hη⟩ := relative_whitney_radii p ζ ρ hp hζ hρ Q D hDopen hDQ hne hnolarge
  obtain ⟨I, _, hcount, hd, hc⟩ := cylinder_five_cover p ζ hp hζ (Set.univ : Set D)
    Subtype.val r (ρ/16) (fun z _ => ⟨(hr z).1,(hr z).2.le⟩)
  have hcover : D ⊆ ⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z) := by
    intro z hz
    exact hc (Set.mem_iUnion₂.mpr ⟨⟨z,hz⟩, Set.mem_univ _, cylinder_center_mem p ζ hζ z (r ⟨z,hz⟩) (hr ⟨z,hz⟩).1⟩)
  let B := ENNReal.ofReal ((2:ℝ)^((n:ℝ)+1))
  have hBcancel : B * ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1)) = 1 := by
    dsimp [B]
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  let K := ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)*δ)
  have hpoint (z : I) : volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*r z.val)) ≤
      K * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q) := by
    let R := r z.val
    have hR0 : 0 < R := (hr z.val).1
    have hRρ : R < ρ/16 := (hr z.val).2
    obtain ⟨η, hηA, hηball⟩ := hη z.val
    have hraw : volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*R)) ≤
        ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*R/3)) := by
      apply le_of_not_gt
      intro hqual
      apply hηA.2
      refine ⟨hηA.1, ?_⟩
      simp only [mem_iUnion]
      refine ⟨z.val.val, hDQ z.val.property, 5*R/3, by linarith, by linarith, ?_, ?_⟩
      · simpa only [show 3*(5*R/3)=5*R by ring] using hqual
      · simpa only [show 3*(5*R/3)=5*R by ring] using hηball
    obtain ⟨_, _, _, _, _, _, hrelative⟩ := PParabolic.Regularity.Internal.Selection.Hot.relative_volume p ζ hp hζ x0 R0 t0 T0 ρ
      hρ hρR hρT hT z.val.val (hDQ z.val.property) R hR0 (by linarith)
    have hballbound : volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val R) ≤
        B * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val R ∩ Q) := by
      have hh := mul_le_mul_right hrelative B
      rw [← mul_assoc, hBcancel, one_mul] at hh
      exact hh
    calc
      _ ≤ ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*R/3)) := hraw
      _ ≤ ENNReal.ofReal δ * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (2*R)) :=
        mul_le_mul_right (measure_mono (cylinder_mono p ζ hp hζ z.val.val (by linarith) (by linarith))) _
      _ = ENNReal.ofReal δ * (ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p))*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val R)) := by
        rw [cylinder_volume_scale p ζ hζ z.val.val 2 R (by norm_num) hR0]
      _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal ((2:ℝ)^((n:ℝ)+p))*
          (B*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val R ∩ Q))) :=
        mul_le_mul_right (mul_le_mul_right hballbound _) _
      _ = _ := by
        dsimp [K, B]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)),
          ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^((n:ℝ)+p))]
        ring
  have hdQ : I.PairwiseDisjoint (fun z => PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q) := by
    intro z hz w hw hzw
    exact (hd hz hw hzw).mono inter_subset_left inter_subset_left
  have hnull : volume (E \ ⋃ z ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) = 0 := by
    apply measure_mono_null _ hED
    intro w hw
    refine ⟨hw.1, ?_⟩
    intro hwD
    obtain ⟨z,hz,hwz⟩ := mem_iUnion₂.mp (hcover hwD)
    exact hw.2 (mem_iUnion₂.mpr ⟨z,hz,hw.1,hwz⟩)
  calc
    volume E ≤ volume (E \ ⋃ z ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) +
        volume (⋃ z ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) :=
      (measure_mono (subset_sdiff_union E _)).trans (measure_union_le _ _)
    _ = volume (⋃ z ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (5*r z)) := by rw [hnull, zero_add]
    _ ≤ ∑' z : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (5*r z.val)) := measure_biUnion_le volume hcount _
    _ ≤ ∑' z : I, K*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val.val (r z.val) ∩ Q) := ENNReal.tsum_le_tsum hpoint
    _ = K * volume (⋃ z ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z.val (r z) ∩ Q) := by
      rw [ENNReal.tsum_mul_left, measure_biUnion hcount hdQ
        (fun z _ => (cylinder_isOpen p ζ z.val (r z)).measurableSet.inter
          ((Metric.isOpen_ball (x := x0) (ε := R0)).prod (isOpen_Ioo (a := t0) (b := t0+T0))).measurableSet)]
    _ ≤ K * volume D := mul_le_mul_right (measure_mono (iUnion₂_subset fun z _ => hsub z)) _


private theorem relative_large_case_concentration {n : ℕ} (p ζ : ℝ) (hp : 1 < p) (hζ : 0 < ζ)
    (x0 : PParabolic.HilbertVec n) (R0 t0 T0 ρ δ : ℝ) (hT : 0 < T0) (hρ : 0 < ρ)
    (hρbound : ρ ≤ min R0 (ζ^((p-2)/p)*T0^(1/p))/20) (hδ : 0 < δ)
    (E : Set (PParabolic.HilbertVec n × ℝ)) (hE : MeasurableSet E)
    (y : PParabolic.HilbertVec n × ℝ) (hy : y ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0)
    (hlarge : PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ⊆
      PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ (PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0) E) :
    ∃ z w : PParabolic.HilbertVec n × ℝ, w ∈ PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0 ∧
      PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w < 6*ρ ∧
      ENNReal.ofReal ((min ((7:ℝ)^(-((n:ℝ)+p))*(8:ℝ)^(-((n:ℝ)+p)))
        ((2:ℝ)^(-(n:ℝ)-1)*(4:ℝ)^(-((n:ℝ)+p))*(15:ℝ)^(-((n:ℝ)+p))))*δ) *
        volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) := by
  classical
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let A := PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q
  have hsel (η : A) := PParabolic.Regularity.Internal.Selection.Hot.qualifying_selection p ζ ρ δ Q E y hlarge η.val η.property
  choose z hz r hr0 hrρ hη hqual using hsel
  let c := min ((7:ℝ)^(-((n:ℝ)+p))*(8:ℝ)^(-((n:ℝ)+p)))
    ((2:ℝ)^(-(n:ℝ)-1)*(4:ℝ)^(-((n:ℝ)+p))*(15:ℝ)^(-((n:ℝ)+p)))
  by_cases hbig : ∃ η : A, ρ/8 ≤ r η
  · obtain ⟨η, hηr⟩ := hbig
    obtain ⟨k, hk, hkb, w, _, _, i, hdist, hcharge⟩ :=
      PParabolic.Regularity.Internal.Selection.Hot.large_radius_concentration p ζ ρ δ hp hζ hρ hδ Q E hE (z η) η.val η.property.2
        (r η) hηr (hrρ η) (hη η) (hqual η)
    have hkR : (0:ℝ) < k := by exact_mod_cast hk
    have hinv : (7:ℝ)^(-((n:ℝ)+p)) ≤ (k:ℝ)⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 7)]
      exact inv_anti₀ hkR hkb
    have hcoef : c*δ ≤ (k:ℝ)⁻¹*(8:ℝ)^(-((n:ℝ)+p))*δ := by
      have hh := mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 8) (-((n:ℝ)+p)))
      exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hh) hδ.le
    exact ⟨w i, η.val, η.property.2, hdist,
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _).trans hcharge⟩
  · have hrsmall (η : A) : r η < ρ/8 := lt_of_not_ge (fun hh => hbig ⟨η,hh⟩)
    obtain ⟨I, hcount, hd, hcover, hinside⟩ := PParabolic.Regularity.Internal.Selection.Hot.qualifying_five_cover p ζ ρ δ hp hζ hρ Q E y z r hz
      (fun η => ⟨hr0 η, hrsmall η⟩) hη hqual
    let K := ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ)
    have hcancel : K * ENNReal.ofReal ((15:ℝ)^((n:ℝ)+p)) = ENNReal.ofReal δ := by
      dsimp [K]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc
        (15:ℝ)^(-((n:ℝ)+p))*δ*15^((n:ℝ)+p) =
            (15^(-((n:ℝ)+p))*15^((n:ℝ)+p))*δ := by ring
        _ = δ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<15)]; simp
    have hpoint (η : I) : K*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val)) ≤
        volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val)) := by
      rw [cylinder_volume_scale p ζ hζ (z η.val) 15 (r η.val) (by norm_num) (hr0 η.val),
        ← mul_assoc, hcancel]
      exact (hqual η.val).le
    have hdE : I.PairwiseDisjoint (fun η => E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) := by
      intro η hη' ξ hξ hne
      exact (hd hη' hξ hne).mono inter_subset_right inter_subset_right
    have hcharge : K * volume A ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
      calc
        _ ≤ K * volume (⋃ η ∈ I, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (15*r η)) := mul_le_mul_right (measure_mono hcover) _
        _ ≤ K * ∑' η : I, volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val)) :=
          mul_le_mul_right (measure_biUnion_le volume hcount _) _
        _ = ∑' η : I, K*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (15*r η.val)) := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' η : I, volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η.val) (3*r η.val)) := ENNReal.tsum_le_tsum hpoint
        _ = volume (⋃ η ∈ I, E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ (z η) (3*r η)) :=
          (measure_biUnion hcount hdE (fun η _ => hE.inter (cylinder_isOpen p ζ (z η) (3*r η)).measurableSet)).symm
        _ ≤ _ := by
          apply measure_mono
          intro w hw
          obtain ⟨η,hη',hw⟩ := mem_iUnion₂.mp hw
          exact ⟨hw.1,hinside η hη' hw.2⟩
    have hρR : ρ ≤ R0/20 := by linarith [min_le_left R0 (ζ^((p-2)/p)*T0^(1/p))]
    have hρT : ρ ≤ ζ^((p-2)/p)*T0^(1/p)/20 := by linarith [min_le_right R0 (ζ^((p-2)/p)*T0^(1/p))]
    obtain ⟨_, _, _, _, _, _, hrelative⟩ := PParabolic.Regularity.Internal.Selection.Hot.relative_volume p ζ hp hζ x0 R0 t0 T0 ρ hρ hρR hρT hT
      y hy (ρ/4) (by linarith) (by linarith)
    have hscale : volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4)) = ENNReal.ofReal ((4:ℝ)^(-((n:ℝ)+p))) * volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
      have hh := cylinder_volume_scale p ζ hζ y (1/4) ρ (by norm_num) hρ
      rw [show (1/4:ℝ)*ρ=ρ/4 by ring] at hh
      simpa only [Real.rpow_neg_eq_inv_rpow, inv_eq_one_div] using hh
    have hsmall : ENNReal.ofReal (((2:ℝ)^(-(n:ℝ)-1)*(4:ℝ)^(-((n:ℝ)+p))*(15:ℝ)^(-((n:ℝ)+p)))*δ) *
        volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y ρ) := by
      calc
        _ = K*(ENNReal.ofReal ((2:ℝ)^(-(n:ℝ)-1))*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4))) := by
          rw [hscale]
          dsimp [K]
          repeat rw [ENNReal.ofReal_mul (by positivity)]
          ring
        _ ≤ K*volume A := mul_le_mul_right hrelative _
        _ ≤ _ := hcharge
    refine ⟨y,y,hy,?_,?_⟩
    · have hzero : PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ y y=0 := by
        have hpinv : p⁻¹ ≠ 0 := by positivity
        simp [PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance, Real.zero_rpow hpinv]
      rw [hzero]
      linarith
    · exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le)) _).trans hsmall


theorem _root_.PParabolic.Regularity.Internal.Selection.Hot.stopping_trichotomy {n : ℕ} (p : ℝ) (hp : 1 < p) :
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
  let C := (2:ℝ)^((n:ℝ)+p)*(2:ℝ)^((n:ℝ)+1)
  let c := min ((7:ℝ)^(-((n:ℝ)+p))*(8:ℝ)^(-((n:ℝ)+p)))
    ((2:ℝ)^(-(n:ℝ)-1)*(4:ℝ)^(-((n:ℝ)+p))*(15:ℝ)^(-((n:ℝ)+p)))
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; apply lt_min <;> positivity
  refine ⟨C,c,hC,hc,?_⟩
  intro ζ hζ x0 R0 t0 T0 ρ δ hT hρ hρbound hδ hδ1 E hE hEQ
  dsimp only
  let Q := PParabolic.Regularity.Internal.Selection.Hot.baseCylinder x0 R0 t0 T0
  let D := PParabolic.Regularity.Internal.Selection.Hot.stoppingSet p ζ ρ δ Q E
  let II := ∃ z w : PParabolic.HilbertVec n × ℝ, w ∈ Q ∧ PParabolic.Regularity.Internal.Selection.Hot.anisotropicDistance p ζ z w < 6*ρ ∧
    ENNReal.ofReal (c*δ)*volume (PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ) ≤ volume (E ∩ PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ z ρ)
  let III := D=Q ∧ ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p))*δ)*volume Q ≤ volume E
  have hbase : volume E ≤ ENNReal.ofReal (C*δ)*volume D ∨ II ∨ III := by
    by_cases hD : D=Q
    · right; right
      refine ⟨hD,?_⟩
      have hR : 0 < R0 := by linarith [min_le_left R0 (ζ^((p-2)/p)*T0^(1/p))]
      obtain ⟨_,_,_,_,_,hh⟩ := PParabolic.Regularity.Internal.Selection.Hot.global_qualifying_charge p ζ ρ δ hp hζ hρ hδ x0 R0 t0 T0 hR hT E hE hEQ hD
      exact hh
    · by_cases hlarge : ∃ y ∈ Q, PParabolic.Regularity.Internal.Selection.Hot.cylinder p ζ y (ρ/4) ∩ Q ⊆ D
      · obtain ⟨y,hy,hyl⟩ := hlarge
        exact Or.inr (Or.inl (Wiener.Selection.Hot.relative_large_case_concentration p ζ hp hζ x0 R0 t0 T0 ρ δ
          hT hρ hρbound hδ E hE y hy hyl))
      · left
        exact Wiener.Selection.Hot.whitney_case_charge p ζ hp hζ x0 R0 t0 T0 ρ δ hT hρ hρbound hδ hδ1 E hE hEQ hD
          (fun y hy hh => hlarge ⟨y,hy,hh⟩)
  refine ⟨hbase,?_⟩
  intro A hA hδA
  rcases hbase with hbound | hrest
  · left
    have hA0 : 0 ≤ A := by linarith
    have hAC : 0 < A*C := mul_pos (by linarith) hC
    have hcoef : A*(C*δ) ≤ 1 := by
      have hh : δ*(A*C) ≤ 1 := (le_div_iff₀ hAC).mp (by simpa only [one_div] using hδA)
      nlinarith
    calc
      ENNReal.ofReal A*volume E ≤ ENNReal.ofReal A*(ENNReal.ofReal (C*δ)*volume D) :=
        mul_le_mul_right hbound _
      _ = ENNReal.ofReal (A*(C*δ))*volume D := by rw [ENNReal.ofReal_mul hA0]; ring
      _ ≤ ENNReal.ofReal (1:ℝ)*volume D := mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _
      _ = volume D := by rw [ENNReal.ofReal_one, one_mul]
  · exact Or.inr hrest

end Wiener.Selection.Hot
