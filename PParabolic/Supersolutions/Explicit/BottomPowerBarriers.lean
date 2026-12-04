/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Supersolutions.Properties
public import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import PParabolic.Equation.ExplicitSolutions.BottomPowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison


/-- Lower semicontinuity supplies the closed future neighborhood used at a bottom point. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_bottom_strict_neighborhood {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : LowerSemicontinuousOn u U)
    (x0 : PParabolic.Space n) (hx : x0 ∈ D) (a b c : ℝ) (hab : a < b)
    (hz : (x0,a) ∈ U) (hc : (c : EReal) < u (x0,a)) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ a+η ≤ b ∧
      closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ⊆ D ∧
      ∀ z ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ×ˢ Icc a (a+η),
        (c : EReal) < u z := by
  have hev : ∀ᶠ z in 𝓝 (x0,a), (c : EReal) < u z := by
    simpa only [hU.nhdsWithin_eq hz] using hu (x0,a) hz (c : EReal) hc
  have hDx : D ×ˢ (univ : Set ℝ) ∈ 𝓝 (x0,a) :=
    (ho.prod isOpen_univ).mem_nhds ⟨hx, mem_univ a⟩
  obtain ⟨ρ,hρ,hsub⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small (x0,a) (Filter.inter_mem hev hDx)
  let r := ρ/4
  let η := min r ((b-a)/2)
  have hr : 0 < r := div_pos hρ (by norm_num)
  have hη : 0 < η := lt_min hr (div_pos (sub_pos.mpr hab) (by norm_num))
  have hηr : η ≤ r := min_le_left _ _
  have hηb : a+η ≤ b := by
    have hh : η ≤ (b-a)/2 := min_le_right _ _
    linarith only [hh,hab]
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-x0)) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_apply, Pi.sub_apply, id_eq, PParabolic.HilbertVec.ofVecL_apply] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hcl : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ⊆
      {x | PParabolic.spatialLength (x-x0) ≤ r} :=
    closure_minimal (fun x (h : PParabolic.spatialLength (x-x0) < r) =>
      show PParabolic.spatialLength (x-x0) ≤ r from h.le) (isClosed_le hlen continuous_const)
  have hsmall (x : PParabolic.Space n) (hx : x ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r})
      (t : ℝ) (ht : t ∈ Icc a (a+η)) : (x,t) ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,a) ρ := by
    change Real.sqrt (PParabolic.spatialLength (x-x0)^2+(t-a)^2) < ρ
    apply (Real.sqrt_lt' hρ).mpr
    have hxr := hcl hx
    have hx0 : 0 ≤ PParabolic.spatialLength (x-x0) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have ht0 : 0 ≤ t-a := sub_nonneg.mpr ht.1
    have htr : t-a ≤ r := by linarith only [ht.2,hηr]
    have hxsq : PParabolic.spatialLength (x-x0)^2 ≤ r^2 := pow_le_pow_left₀ hx0 hxr 2
    have htsq : (t-a)^2 ≤ r^2 := pow_le_pow_left₀ ht0 htr 2
    dsimp only [r] at hxsq htsq
    nlinarith only [hxsq,htsq,sq_pos_of_pos hρ]
  refine ⟨r,η,hr,hη,hηb,?_,?_⟩
  · intro x hx
    exact (hsub (hsmall x hx a ⟨le_rfl,le_add_of_nonneg_right hη.le⟩)).2.1
  · intro z hz
    exact (hsub (hsmall z.1 hz.1 z.2 hz.2)).1

/-- Entire bottom seed: selected parameters, weak PDE, neighborhood and global order. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_bottom_power_seed {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (a b : ℝ) (hab : a < b)
    (hKU : closure D ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ) (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (h z : EReal) ≤ u z)
    (x0 : PParabolic.Space n) (hx : x0 ∈ D) (δ m : ℝ) (hδ : 0 < δ)
    (hm : ∀ z ∈ closure D ×ˢ Icc a b, (m : EReal) < u z) :
    let c := h (x0,a)-δ/2
    ∃ r η A L : ℝ, 0 < r ∧ 0 < η ∧ 0 ≤ A ∧ 0 ≤ L ∧ a+η ≤ b ∧
      closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ⊆ D ∧
      (∀ z ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ×ˢ Icc a (a+η),
        (c : EReal) < u z) ∧
      c-δ/8-m ≤ A*r^(p.val/(p.val-1)) ∧
      (n:ℝ)*(A*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧ c-δ/8-m ≤ L*η ∧
      let v := fun z => c-δ/8-PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a A L z
      Continuous v ∧ PParabolic.IsWeakSubsolution p univ v ∧
      (∀ z ∈ closure D ×ˢ Icc a b, (v z : EReal) ≤ u z) ∧
      (∀ z ∈ (closure D ×ˢ Icc a b) \
        (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ×ˢ Icc a (a+η)), v z ≤ m) ∧
      h (x0,a)-δ < v (x0,a) := by
  have _ := hb
  have _ := hh
  dsimp only
  let c := h (x0,a)-δ/2
  have hzC : (x0,a) ∈ closure D ×ˢ Icc a b := ⟨subset_closure hx,le_rfl,hab.le⟩
  have hc : (c : EReal) < u (x0,a) :=
    (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (half_pos hδ))).trans_le
      (hbd (x0,a) (Or.inl ⟨subset_closure hx,rfl⟩))
  obtain ⟨r,η,hr,hη,hηb,hrD,hnear⟩ := PParabolic.Supersolutions.Internal.Comparison.exists_bottom_strict_neighborhood D ho U hU u hu.1
    x0 hx a b c hab (hKU hzC) hc
  obtain ⟨A,L,hA,hL,hAr,hflux,hLη⟩ := PParabolic.Equation.Internal.Comparison.exists_bottom_power_parameters n p r η
    (c-δ/8-m) hr hη
  let v := fun z => c-δ/8-PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a A L z
  have hout : ∀ z ∈ (closure D ×ˢ Icc a b) \ (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ×ˢ Icc a (a+η)), v z ≤ m := by
    intro z hz
    have hlen0 : 0 ≤ PParabolic.spatialLength (z.1-x0) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hA0 : 0 ≤ A*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1)) :=
      mul_nonneg hA (Real.rpow_nonneg hlen0 _)
    have hL0 : 0 ≤ L*(z.2-a) := mul_nonneg hL (sub_nonneg.mpr hz.1.2.1)
    change c-δ/8-(A*PParabolic.spatialLength (z.1-x0)^(p.val/(p.val-1))+L*(z.2-a)) ≤ m
    by_cases hxball : z.1 ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}
    · have ht : ¬z.2 ∈ Icc a (a+η) := fun ht => hz.2 ⟨hxball,ht⟩
      have hηt : η ≤ z.2-a := by
        have hh : ¬z.2 ≤ a+η := fun h => ht ⟨hz.1.2.1,h⟩
        linarith only [lt_of_not_ge hh]
      have hprod := mul_le_mul_of_nonneg_left hηt hL
      linarith only [hLη,hprod,hA0]
    · have hxr : r ≤ PParabolic.spatialLength (z.1-x0) :=
        le_of_not_gt (fun hh => hxball (subset_closure hh))
      have hpow := Real.rpow_le_rpow hr.le hxr
        (lt_trans zero_lt_one (PParabolic.Equation.Internal.Comparison.bottom_power_exponent_one_lt p)).le
      have hprod := mul_le_mul_of_nonneg_left hpow hA
      linarith only [hAr,hprod,hL0]
  have hord : ∀ z ∈ closure D ×ˢ Icc a b, (v z : EReal) ≤ u z := by
    intro z hz
    by_cases hzin : z ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ×ˢ Icc a (a+η)
    · have hv : v z ≤ c := by
        have hnonneg := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_nonneg p x0 a A L hA hL z hz.2.1
        dsimp only [v]
        linarith only [hnonneg,hδ]
      exact (EReal.coe_le_coe_iff.mpr hv).trans (hnear z hzin).le
    · exact (EReal.coe_le_coe_iff.mpr (hout z ⟨hz,hzin⟩)).trans (hm z hz).le
  refine ⟨r,η,A,L,hr,hη,hA,hL,hηb,hrD,hnear,hAr,hflux,hLη,
    (continuous_const.sub (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a A L).continuous),
    PParabolic.Equation.Internal.Comparison.constant_sub_bottomPowerBarrier_subsolution p x0 a A L (c-δ/8) hA hflux,
    hord,hout,?_⟩
  have hzero := (PParabolic.Equation.Internal.Comparison.bottom_power_barrier_weak_signs hn p x0 a A L hA hflux).2.2.2.1
  change h (x0,a)-δ < c-δ/8-PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a A L (x0,a)
  rw [hzero]
  dsimp only [c]
  linarith only [hδ]
end Wiener.Comparison
