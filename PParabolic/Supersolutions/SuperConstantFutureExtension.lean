/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Classes
public import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Supersolutions.Properties
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! The superparabolic extension of a function across a time slice by its lower limit on the slice and a constant afterwards.
Used for the upper competitor `V⁺` in the proof of `prop:sufficiency`. -/

public section
noncomputable section

open Set Filter
open scoped Topology

namespace Wiener.Comparison

open PParabolic.Supersolutions.Internal.Comparison

/-- The extension of `w` across the slice `t = τ`: the earlier values of `w`, the lower limit of `w` from earlier
times of `Θ` on the slice, and the constant `M` afterwards. This is the upper competitor `V⁺` of the proof of
`prop:sufficiency`. -/
@[expose] def _root_.PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension {n : ℕ}
    (Θ : Set (PParabolic.Space n × ℝ)) (τ : ℝ) (w : PParabolic.Space n × ℝ → EReal) (M : ℝ)
    (z : PParabolic.Space n × ℝ) : EReal :=
  if z.2 < τ then w z else if z.2 = τ then
    Filter.liminf w (𝓝[Θ ∩ {y | y.2 < τ}] z) else (M : EReal)

/-- The extension across `t = τ` is the negative of `constantFutureExtension` of `-w` (slice at `0`) after the time
shift by `-τ`; this reduces the extension in the proof of `prop:sufficiency` to the existing sub/slice-at-`0` lemmas. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension_eq_neg_shift {n : ℕ}
    (Θ : Set (PParabolic.Space n × ℝ)) (τ : ℝ) (w : PParabolic.Space n × ℝ → EReal) (M : ℝ)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension Θ τ w M z =
      -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension
        ((fun y : PParabolic.Space n × ℝ => (y.1, τ + y.2)) ⁻¹' Θ)
        (fun y => -w (y.1, τ + y.2)) (-M) (z.1, z.2 - τ) := by
  rw [superConstantFutureExtension, constantFutureExtension]
  rcases lt_trichotomy z.2 τ with ht | ht | ht
  · rw [if_pos ht, if_pos (sub_neg.mpr ht)]
    rw [add_comm τ, sub_add_cancel, neg_neg]
  · rw [if_neg ht.not_lt, if_pos ht, sub_eq_zero.mpr ht,
      if_neg (lt_irrefl (0 : ℝ)), if_pos (rfl : (0 : ℝ) = 0)]
    let shift : (PParabolic.Space n × ℝ) ≃ₜ (PParabolic.Space n × ℝ) :=
      (Homeomorph.refl _).prodCongr (Homeomorph.addLeft τ)
    let past : Set (PParabolic.Space n × ℝ) := Θ ∩ {y | y.2 < τ}
    have hpreimage : shift ⁻¹' past = negativeTimePart (shift ⁻¹' Θ) := by
      ext y
      change (shift y ∈ Θ ∧ τ + y.2 < τ) ↔ (shift y ∈ Θ ∧ y.2 < 0)
      have htime : τ + y.2 < τ ↔ y.2 < 0 := by
        simpa only [add_zero] using (add_lt_add_iff_left τ : τ + y.2 < τ + 0 ↔ y.2 < 0)
      rw [htime]
    have hmap : map shift (𝓝[shift ⁻¹' past] (z.1, 0)) = 𝓝[past] (shift (z.1, 0)) := by
      rw [map_nhdsWithin shift, ← Filter.map_id (f := 𝓝[past] (shift (z.1, 0))),
        map_nhdsWithin id]
      simp only [Set.image_inter_preimage, Set.image_id]
      apply le_antisymm
      · refine le_iInf₂ fun U hU => ?_
        refine iInf₂_le_of_le (shift ⁻¹' U) ⟨hU.1, hU.2.preimage shift.continuous⟩ ?_
        rw [Set.image_preimage_eq _ shift.surjective]
      · refine le_iInf₂ fun U hU => ?_
        exact iInf₂_le _ ⟨mem_image_of_mem shift hU.1, shift.isOpenMap U hU.2⟩
    have hpoint : shift (z.1, 0) = z := by
      change (z.1, τ + 0) = z
      rw [add_zero, ← ht]
    change liminf w (𝓝[past] z) =
      -limsup ((-w) ∘ shift) (𝓝[negativeTimePart (shift ⁻¹' Θ)] (z.1, 0))
    rw [← hpreimage, limsup_comp, hmap, hpoint, EReal.limsup_neg, neg_neg]
  · have hpos : 0 < z.2 - τ := sub_pos.mpr ht
    rw [if_neg ht.not_gt, if_neg ht.ne', if_neg hpos.not_gt, if_neg hpos.ne']
    rw [EReal.coe_neg, neg_neg]

/-- If `m ≤ w ≤ M` on the open set Θ before the slice and `m ≤ M`, the extension across `t = τ` lies
between m and M on all of Θ. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension_bounds {n : ℕ}
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (τ : ℝ)
    (w : PParabolic.Space n × ℝ → EReal) (m M : ℝ) (hmM : m ≤ M)
    (hb : ∀ z ∈ Θ ∩ {y | y.2 < τ}, (m : EReal) ≤ w z ∧ w z ≤ (M : EReal)) :
    ∀ z ∈ Θ, (m : EReal) ≤ PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension Θ τ w M z ∧
      PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension Θ τ w M z ≤ (M : EReal) := by
  let shift (y : PParabolic.Space n × ℝ) : PParabolic.Space n × ℝ := (y.1, τ + y.2)
  have hshift : Continuous shift := continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hbounds : ∀ y ∈ negativeTimePart (shift ⁻¹' Θ),
      ((-M : ℝ) : EReal) ≤ -w (shift y) ∧ -w (shift y) ≤ ((-m : ℝ) : EReal) := by
    intro y hy
    change shift y ∈ Θ ∧ y.2 < 0 at hy
    have htime : τ + y.2 < τ := by simpa only [add_zero] using add_lt_add_right hy.2 τ
    obtain ⟨hlower, hupper⟩ := hb (shift y) ⟨hy.1, htime⟩
    rw [EReal.coe_neg, EReal.coe_neg]
    exact ⟨EReal.neg_le_neg_iff.mpr hupper, EReal.neg_le_neg_iff.mpr hlower⟩
  intro z hz
  have hzshift : (z.1, z.2 - τ) ∈ shift ⁻¹' Θ := by
    change (z.1, τ + (z.2 - τ)) ∈ Θ
    rwa [add_comm τ, sub_add_cancel]
  obtain ⟨hlower, hupper⟩ :=
    constantFutureExtension_bounds (shift ⁻¹' Θ) (hΘ.preimage hshift)
      (fun y => -w (shift y)) (-M) (-m) hbounds (z.1, z.2 - τ) hzshift
  rw [max_eq_right (neg_le_neg hmM), EReal.coe_neg] at hupper
  rw [EReal.coe_neg] at hlower
  rw [superConstantFutureExtension_eq_neg_shift]
  exact ⟨by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr hupper,
    by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr hlower⟩

/-- If `w = M` at the earlier points of `Θ` in an open set `N`, the extension across `t = τ` equals `M` on `Θ ∩ N`.
The proof of `prop:sufficiency` uses this with `N` the complement of the closed cylinder. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension_eq_const_of_eq_on_open {n : ℕ}
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (τ : ℝ)
    (w : PParabolic.Space n × ℝ → EReal) (M : ℝ)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
    (hwN : ∀ z ∈ Θ ∩ {y | y.2 < τ}, z ∈ N → w z = (M : EReal)) :
    ∀ z ∈ Θ, z ∈ N → PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension Θ τ w M z = (M : EReal) := by
  intro z hz hzN
  rw [superConstantFutureExtension]
  rcases lt_trichotomy z.2 τ with ht | ht | ht
  · rw [if_pos ht]
    exact hwN z ⟨hz, ht⟩ hzN
  · rw [if_neg ht.not_lt, if_pos ht]
    have hclosure : z ∈ closure (Set.univ ×ˢ Iio τ) := by
      simp only [closure_prod_eq, closure_univ, closure_Iio, mem_prod, mem_univ,
        mem_Iic, ht, le_refl, and_self]
    have : (𝓝[Θ ∩ {y | y.2 < τ}] z).NeBot := by
      apply nhdsWithin_neBot.mpr
      intro S hS
      obtain ⟨y, hyS, hyp⟩ := mem_closure_iff_nhds.mp hclosure (S ∩ Θ)
        (inter_mem hS (hΘ.mem_nhds hz))
      exact ⟨y, hyS.1, hyS.2, hyp.2⟩
    have heq : w =ᶠ[𝓝[Θ ∩ {y | y.2 < τ}] z] fun _ => (M : EReal) := by
      have hN' : ∀ᶠ y in 𝓝[Θ ∩ {y | y.2 < τ}] z, y ∈ N :=
        nhdsWithin_le_nhds (hN.mem_nhds hzN)
      filter_upwards [eventually_mem_nhdsWithin, hN'] with y hy hyN
      exact hwN y hy hyN
    rw [Filter.liminf_congr heq, Filter.liminf_const]
  · rw [if_neg ht.not_gt, if_neg ht.ne']

/-- A superparabolic function in `Θ ∩ {t < τ}` with values in `[m, M]` extends across `t = τ` to a superparabolic
function in `Θ` (proof of `prop:sufficiency`). -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension_isSuperparabolic {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (τ : ℝ)
    (w : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hw : PParabolic.IsSuperparabolic p (Θ ∩ {y | y.2 < τ}) w)
    (hb : ∀ z ∈ Θ ∩ {y | y.2 < τ}, (m : EReal) ≤ w z ∧ w z ≤ (M : EReal)) :
    PParabolic.IsSuperparabolic p Θ
      (PParabolic.Supersolutions.Internal.Comparison.superConstantFutureExtension Θ τ w M) := by
  let shift (y : PParabolic.Space n × ℝ) : PParabolic.Space n × ℝ := (y.1, τ + y.2)
  let Θ' := shift ⁻¹' Θ
  have hΘ' : IsOpen Θ' := hΘ.preimage (continuous_fst.prodMk (continuous_const.add continuous_snd))
  have hΘpast : IsOpen (Θ ∩ {y | y.2 < τ}) :=
    hΘ.inter (isOpen_lt continuous_snd continuous_const)
  have hpreimage : shift ⁻¹' (Θ ∩ {y | y.2 < τ}) = negativeTimePart Θ' := by
    ext y
    change (shift y ∈ Θ ∧ τ + y.2 < τ) ↔ (shift y ∈ Θ ∧ y.2 < 0)
    have htime : τ + y.2 < τ ↔ y.2 < 0 := by
      simpa only [add_zero] using (add_lt_add_iff_left τ : τ + y.2 < τ + 0 ↔ y.2 < 0)
    rw [htime]
  have htranslate := (PParabolic.IsSuperparabolic.translate_restrict hn p hp).2.1
  have hwShift : PParabolic.IsSuperparabolic p (negativeTimePart Θ') (fun y => w (shift y)) := by
    rw [← hpreimage]
    exact (htranslate _ hΘpast τ w).mp hw
  let v : PParabolic.Space n × ℝ → EReal := fun y => -w (shift y)
  have hv : PParabolic.IsSubparabolic p (negativeTimePart Θ') v :=
    (PParabolic.isSuperparabolic_iff_isSubparabolic_neg p _ _).mp hwShift
  have hbShift : ∀ y ∈ negativeTimePart Θ', ((-M : ℝ) : EReal) ≤ v y ∧
      v y ≤ ((-m : ℝ) : EReal) := by
    intro y hy
    rw [← hpreimage] at hy
    obtain ⟨hlower, hupper⟩ := hb (shift y) hy
    rw [EReal.coe_neg, EReal.coe_neg]
    exact ⟨EReal.neg_le_neg_iff.mpr hupper, EReal.neg_le_neg_iff.mpr hlower⟩
  have hExtension : PParabolic.IsSubparabolic p Θ' (constantFutureExtension Θ' v (-M)) := by
    obtain ⟨hlsc, hneBot, hdense⟩ :=
      constantFutureExtension_negative_lsc_and_finite p Θ' hΘ' v (-M) (-m) hv hbShift
    refine ⟨hlsc, hneBot, hdense, ?_⟩
    intro a b s t hab hst hbox h hc hpara hbd
    by_cases ht : t < 0
    · exact constantFutureExtension_compare_negative_box p Θ' v (-M) hv a b s t hab hst
        ht hbox h hc hpara hbd
    · by_cases hs : 0 ≤ s
      · exact constantFutureExtension_compare_future_box p Θ' hΘ' v (-M) (-m) hbShift
          a b s t hst hs hbox h hc hpara hbd
      · exact constantFutureExtension_compare_crossing_box p Θ' hΘ' v (-M) (-m) hv hbShift
          a b s t hab (lt_of_not_ge hs) (le_of_not_gt ht) hbox h hc hpara hbd
  have hback : (fun y : PParabolic.Space n × ℝ => (y.1, -τ + y.2)) ⁻¹' Θ' = Θ := by
    ext y
    change (y.1, τ + (-τ + y.2)) ∈ Θ ↔ y ∈ Θ
    rw [← add_assoc, add_neg_cancel, zero_add]
  have hSuper := (htranslate Θ' hΘ' (-τ) (fun y => -constantFutureExtension Θ' v (-M) y)).mp hExtension
  rw [hback] at hSuper
  apply PParabolic.IsSuperparabolic.congr_on hSuper
  intro y _
  simpa only [sub_eq_add_neg, add_comm (-τ)] using
    (superConstantFutureExtension_eq_neg_shift Θ τ w M y).symm

end Wiener.Comparison
