/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData
public import PParabolic.Elliptic.Capacity.ComplementBall
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Capacity.API.ParabolicCapacity

import PParabolic.Capacity.HeightFiniteCapacityScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Stationary product data geometry and height normalization. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open scoped ENNReal

namespace PParabolic.Capacity.Sufficiency

/-- Identifies the stationary intrinsic
capacity datum's closed test slab and finite cylinder, with the spatial
complement ball compactly contained in its reference ball. -/
theorem stationary_intrinsic_capacity_datum_spec {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (a : ℝ) (ha : 0 < a) (j : ℕ) (hj : 3 ≤ j) (q : ℝ) (hq : 0 < q) :
    let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0
    let s := PParabolic.intrinsicTime j
    let r := PParabolic.intrinsicRadius p j q hq
    let H := PParabolic.Elliptic.closedComplementBall D r
    let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
    d.compactSet = H ×ˢ Set.Icc (-4 * s) (-2 * s) ∧
      d.radius = 8 * L * r ∧ d.bottom = -5 * s ∧ d.top = s ∧
      0 < r ∧ 0 < s ∧
      -4 * s ∈ Set.Ioo (-1 : ℝ) 1 ∧ -2 * s ∈ Set.Ioo (-1 : ℝ) 1 ∧
      Set.Icc (-4 * s) (-2 * s) ⊆ Set.Ioo (-5 * s) s ∧
      IsCompact H ∧ H ⊆ PParabolic.euclideanBall d.radius ∧
      2 * r < d.radius ∧ d.compactSet ⊆ PParabolic.Capacity.cylinder d := by
  classical
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0
  let s := PParabolic.intrinsicTime j
  let r := PParabolic.intrinsicRadius p j q hq
  let H := PParabolic.Elliptic.closedComplementBall D r
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  obtain ⟨hs, hr, _⟩ :=
    PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq
  have hs' : 0 < s := by simpa [s] using hs
  have hr' : 0 < r := by simpa [r] using hr
  have hs_small : s ≤ (1 / 8 : ℝ) := by
    have htime : s = (1 / 2 : ℝ) ^ j := by simp [s, PParabolic.intrinsicTime]
    rw [htime]
    calc
      (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ = 1 / 8 := by norm_num
  have hslab : Set.Icc (-4 * s) (-2 * s) ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro t ht
    constructor
    · nlinarith [hs_small, ht.1]
    · nlinarith [hs', ht.2]
  have hslab' : Set.Icc (-4 * PParabolic.intrinsicTime j)
      (-2 * PParabolic.intrinsicTime j) ⊆ Set.Ioo (-1 : ℝ) 1 := by
    simpa [s] using hslab
  have hleft : -4 * s ∈ Set.Ioo (-1 : ℝ) 1 := by
    apply hslab
    exact ⟨le_rfl, by nlinarith [hs']⟩
  have hright : -2 * s ∈ Set.Ioo (-1 : ℝ) 1 := by
    apply hslab
    exact ⟨by nlinarith [hs'], le_rfl⟩
  have htimeCylinder : Set.Icc (-4 * s) (-2 * s) ⊆ Set.Ioo (-5 * s) s := by
    intro t ht
    constructor <;> nlinarith [hs', ht.1, ht.2]
  have hset : PParabolic.intrinsicTestSet T j q hq =
      H ×ˢ Set.Icc (-4 * s) (-2 * s) := by
    ext z
    rcases z with ⟨x, t⟩
    simp only [PParabolic.intrinsicTestSet, T,
      PParabolic.stationaryCylinderIntrinsicData, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_prod, H, PParabolic.Elliptic.closedComplementBall]
    constructor
    · rintro ⟨hnot, hx, ht⟩
      refine ⟨⟨?_, hx⟩, ht⟩
      intro hxD
      exact hnot ⟨hxD, hslab' (by simpa [s] using ht)⟩
    · rintro ⟨⟨hnot, hx⟩, ht⟩
      refine ⟨?_, hx, ht⟩
      rintro ⟨hxD, _⟩
      exact hnot hxD
  have hcompact : IsCompact H :=
    (PParabolic.Elliptic.closed_complement_ball_properties D hD r hr').1
  have hballBound : H ⊆ {x | PParabolic.spatialLength x ≤ r} :=
    (PParabolic.Elliptic.closed_complement_ball_properties D hD r hr').2.1
  have hdRadius : d.radius = 8 * L * r := by
    change 8 * T.scale * PParabolic.intrinsicRadius p j q hq = 8 * L * r
    simp [T, PParabolic.stationaryCylinderIntrinsicData, r]
  have hdBottom : d.bottom = -5 * s := by
    change -5 * PParabolic.intrinsicTime j = -5 * s
    simp [s]
  have hdTop : d.top = s := by
    change PParabolic.intrinsicTime j = s
    simp [s]
  have hradiusLarge : r < d.radius := by
    rw [hdRadius]
    nlinarith [hL, hr']
  have hspace : H ⊆ PParabolic.euclideanBall d.radius := by
    intro x hx
    change PParabolic.spatialLength x < d.radius
    exact (hballBound hx).trans_lt hradiusLarge
  have htwor : 2 * r < d.radius := by
    rw [hdRadius]
    nlinarith [hL, hr']
  have hcompactSet : d.compactSet = H ×ˢ Set.Icc (-4 * s) (-2 * s) := by
    change PParabolic.intrinsicTestSet T j q hq = _
    exact hset
  exact ⟨hcompactSet, hdRadius, hdBottom, hdTop, hr', hs', hleft, hright,
    htimeCylinder, hcompact, hspace, htwor, d.subset⟩

/-- 
Transport a product time slab through the height map and retain the capacity scaling. -/
theorem exists_unit_height_product_slab {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (H : Set (PParabolic.Space n)) (s : ℝ) (_hs : 0 < s)
    (_hbc : d.bottom + 3 * s < d.top)
    (hcompact : d.compactSet = H ×ˢ Icc (d.bottom + s) (d.bottom + 3 * s)) :
    let a : ℝ := d.height
    let b : ℝ := d.bottom
    let c : ℝ := d.top
    let S : ℝ := a ^ (p.val - 2) * s
    ∃ d₁ : PParabolic.CapacityDatum n,
      d₁.radius = d.radius ∧ d₁.bottom = 0 ∧
      d₁.top = a ^ (p.val - 2) * (c - b) ∧ d₁.height = 1 ∧
      d₁.compactSet = H ×ˢ Icc S (3 * S) ∧
      PParabolic.parabolicCapacity hn p (Or.inr hp) d =
        ENNReal.ofReal a * PParabolic.parabolicCapacity hn p (Or.inr hp) d₁ := by
  dsimp only
  let A : ℝ := d.height ^ (p.val - 2)
  let S : ℝ := A * s
  have hA : 0 < A := by
    dsimp [A]
    exact Real.rpow_pos_of_pos d.height_pos _
  have htimeImage :
      (fun z : PParabolic.Space n × ℝ => (z.1, A * (z.2 - d.bottom))) ''
          (H ×ˢ Icc (d.bottom + s) (d.bottom + 3 * s)) =
        H ×ˢ Icc S (3 * S) := by
    ext z
    rcases z with ⟨x, t⟩
    constructor
    · rintro ⟨⟨x', t'⟩, ⟨hx, ht⟩, hmap⟩
      have hfst : x' = x := congrArg Prod.fst hmap
      have hsnd : A * (t' - d.bottom) = t := congrArg Prod.snd hmap
      subst x'
      refine ⟨hx, ?_⟩
      constructor
      · calc
          S = A * s := rfl
          _ ≤ A * (t' - d.bottom) :=
            mul_le_mul_of_nonneg_left (by linarith [ht.1]) hA.le
          _ = t := hsnd
      · calc
          t = A * (t' - d.bottom) := hsnd.symm
          _ ≤ A * (3 * s) :=
            mul_le_mul_of_nonneg_left (by linarith [ht.2]) hA.le
          _ = 3 * S := by dsimp [S]; ring
    · rintro ⟨hx, ht⟩
      let u : ℝ := d.bottom + t / A
      have hu₁ : s ≤ t / A := by
        apply (le_div_iff₀ hA).2
        simpa [S, mul_comm] using ht.1
      have hu₂ : t / A ≤ 3 * s := by
        apply (div_le_iff₀ hA).2
        have hupper : t ≤ A * (3 * s) := by
          calc
            t ≤ 3 * S := ht.2
            _ = A * (3 * s) := by dsimp [S]; ring
        simpa [mul_comm] using hupper
      have hinterval : d.bottom + s ≤ u ∧ u ≤ d.bottom + 3 * s := by
        constructor
        · dsimp [u]
          simpa [add_comm] using add_le_add_left hu₁ d.bottom
        · dsimp [u]
          simpa [add_comm] using add_le_add_left hu₂ d.bottom
      refine ⟨(x, u), ⟨hx, hinterval⟩, ?_⟩
      apply Prod.ext
      · rfl
      · dsimp [u]
        field_simp [ne_of_gt hA]
        ring
  have hscaled := PParabolic.parabolicCapacity_height_scaling hn p (Or.inr hp)
    d d.height d.height_pos
  dsimp only at hscaled
  obtain ⟨d₁, hradius, hbottom, htop, hheight, himage, _hcylinder, hcapacity⟩ := hscaled
  have hcompactImage : d₁.compactSet = H ×ˢ Icc S (3 * S) := by
    rw [hcompact] at himage
    change d₁.compactSet =
      (fun z : PParabolic.Space n × ℝ => (z.1, A * (z.2 - d.bottom))) ''
        (H ×ˢ Icc (d.bottom + s) (d.bottom + 3 * s)) at himage
    rw [htimeImage] at himage
    exact himage
  refine ⟨d₁, hradius, hbottom, ?_, hheight, hcompactImage, ?_⟩
  · simpa [A] using htop
  · have hsame :
        ({ d with height := d.height, height_pos := d.height_pos } : PParabolic.CapacityDatum n) = d := by
      cases d
      simp
    have hcap := hcapacity.1
    change PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
      ({ d with height := d.height, height_pos := d.height_pos }) =
        ENNReal.ofReal d.height *
          PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d₁ at hcap
    rw [hsame] at hcap
    simpa only [PParabolic.parabolicCapacity] using hcap

end PParabolic.Capacity.Sufficiency
