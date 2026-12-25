/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteCubeUnionHeightMass
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.Capacity.Infrastructure.Necessity.FiniteCubeSymmetricAfterCutoffParagraph
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener Wiener.Capacity Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

private theorem symmetric_kernel_exists (h : ℝ) (hh : 0 < h) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      (∀ t, 0 ≤ f t) ∧ (∫ t, f t) = 1 ∧ (∀ t, f (-t) = f t) ∧
      tsupport f ⊆ Ioo (-h) h := by
  let b : ContDiffBump (0 : ℝ) := ⟨h/4,h/2,by linarith,by linarith⟩
  let g : ℝ → ℝ := b.normed volume
  let f : ℝ → ℝ := fun x => (g x + g (-x))/2
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := b.contDiff_normed
  have hgc : HasCompactSupport g := b.hasCompactSupport_normed
  have hgn (x : ℝ) : 0 ≤ g x := by
    exact div_nonneg b.nonneg (b.integral_pos (μ := volume)).le
  have hgs : tsupport g ⊆ Icc (-h/2) (h/2) := by
    rw [b.tsupport_normed_eq]
    simp [b, Real.closedBall_eq_Icc, neg_div]
  have hfn : HasCompactSupport (fun x : ℝ => g (-x)) := hgc.comp_homeomorph (Homeomorph.neg ℝ)
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have hfni : Integrable (fun x : ℝ => g (-x)) := (hg.comp contDiff_id.neg).continuous.integrable_of_hasCompactSupport hfn
  refine ⟨f, (hg.add (hg.comp contDiff_id.neg)).div_const 2, (by
    have heq : f = (g + fun x : ℝ => g (-x)) * (fun _ => (2:ℝ)⁻¹) := by ext x; simp [f, div_eq_mul_inv]
    rw [heq]; exact (hgc.add hfn).mul_right), ?_, ?_, ?_, ?_⟩
  · intro t; exact div_nonneg (add_nonneg (hgn t) (hgn (-t))) (by norm_num)
  · dsimp [f]; rw [integral_div, integral_add hgi hfni, integral_neg_eq_self, b.integral_normed]; norm_num
  · intro t; dsimp [f]; simp only [neg_neg]; rw [add_comm]
  · have hsneg : tsupport (fun x : ℝ => g (-x)) ⊆ Icc (-h/2) (h/2) := by
      apply closure_minimal _ isClosed_Icc
      intro x hx
      have hx' : -x ∈ tsupport g := subset_tsupport g hx
      have hx'' := hgs hx'
      constructor <;> linarith [hx''.1,hx''.2]
    have hs : tsupport f ⊆ tsupport g ∪ tsupport (fun x : ℝ => g (-x)) := by
      exact (by simpa [f, div_eq_mul_inv] using
        (tsupport_mul_subset_left.trans (tsupport_add g (fun x : ℝ => g (-x)))))
    intro x hx
    rcases hs hx with hx | hx
    · have hx' := hgs hx; constructor <;> linarith [hx'.1,hx'.2]
    · have hx' := hsneg hx; constructor <;> linarith [hx'.1,hx'.2]

/-- The box-mass display for the actual compact-potential Riesz measures. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.box_mass_comparison_display {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n)
      (ell : ℝ) (hell : 0 < ell ∧ ell ≤ 1)
      (N : ℕ) (x : Fin N → PParabolic.Space n) (r s t : Fin N → ℝ)
      (_hr : ∀ i, 0 < r i) (_hst : ∀ i, s i < t i),
      d.compactSet = ⋃ i : Fin N,
        (Set.pi univ (fun k : Fin n => Icc (x i k) (x i k+r i)) ×ˢ Icc (s i) (t i)) →
      let d₁ : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
      let dell : PParabolic.CapacityDatum n := { d with height := ell, height_pos := hell.1 }
      let μ₁ := Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) d₁)
      let μell := Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) dell)
      μell univ < ⊤ ∧ μ₁ univ < ⊤ ∧
      (μell univ).toReal ≤ C*(ell^(p.val-1)+ell^(1/(p.val-1)))*(μ₁ univ).toReal := by
  classical
  obtain ⟨C,hC,hcompare⟩ := PParabolic.Capacity.Internal.Necessity.finite_cube_symmetric_height_mass_comparison hn p hp
  refine ⟨C,hC,?_⟩
  intro d ell hell N x r s t hr hst hK
  have hex : ∀ h : ℝ, 0 < h → ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      HasCompactSupport f ∧ (∀ t, 0 ≤ f t) ∧ (∫ t, f t) = 1 ∧
      (∀ t, f (-t) = f t) ∧ tsupport f ⊆ Ioo (-h) h := Wiener.Necessity.symmetric_kernel_exists
  let κ : ℝ → ℝ → ℝ := fun h => if hh : 0 < h then Classical.choose (hex h hh) else 0
  have hk (h : ℝ) (hh : 0 < h) := Classical.choose_spec (hex h hh)
  have hk' (h : ℝ) (hh : 0 < h) : κ h = Classical.choose (hex h hh) := by simp [κ,hh]
  obtain ⟨H1,HL,μ1,μL,hraw1,hloc1,hreg1,hfin1,hrep1,hrawL,hlocL,hregL,hsuppL,hrepL,
    _hm1,_hm2,hbound⟩ := hcompare d ell hell N x r s t hr hst hK κ
      (fun h hh => by rw [hk' h hh]; exact (hk h hh).1)
      (fun h hh => by rw [hk' h hh]; exact (hk h hh).2.1)
      (fun h hh => by rw [hk' h hh]; exact (hk h hh).2.2.1)
      (fun h hh => by rw [hk' h hh]; exact (hk h hh).2.2.2.1)
      (fun h hh => by rw [hk' h hh]; exact (hk h hh).2.2.2.2.1)
      (fun h hh => by rw [hk' h hh]; exact (hk h hh).2.2.2.2.2)
  dsimp only at hraw1 hrep1 hrawL hrepL hsuppL hbound ⊢
  let d1 : PParabolic.CapacityDatum n := { d with height := 1, height_pos := by norm_num }
  let dl : PParabolic.CapacityDatum n := { d with height := ell, height_pos := hell.1 }
  let ν1 := Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) d1)
  let νL := Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) dl)
  have hn1 := (Classical.choose_spec (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) d1)).1
  have hnL := (Classical.choose_spec (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p (Or.inr hp) dl)).1
  have hopen : IsOpen (PParabolic.Capacity.continuation d) := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨hi1,_,_,_,_⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hraw1) hopen)
  obtain ⟨hiL,_,_,_,_⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hrawL) hopen)
  have heq1 : μ1 = ν1 := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp d1 μ1 ν1
    hloc1 hreg1 hn1.1 hn1.2.1 ⟨H1,hraw1.1.hasCoherentSpatialGradient,fun φ => ⟨hi1 φ,hrep1 φ⟩⟩ hn1.2.2.1
  have heqL : μL = νL := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dl μL νL
    hlocL hregL hnL.1 hnL.2.1 ⟨HL,hrawL.1.hasCoherentSpatialGradient,fun φ => ⟨hiL φ,hrepL φ⟩⟩ hnL.2.2.1
  subst μ1
  subst μL
  let : νL.Regular := hnL.2.1
  have hzero : νL (Subtype.val ⁻¹' d.compactSet : Set (PParabolic.Capacity.continuation d))ᶜ = 0 := by
    apply le_antisymm
    · exact (measure_mono (compl_subset_compl.mpr hsuppL)).trans_eq νL.measure_compl_support
    · exact zero_le
  have hae : ∀ᵐ z ∂νL, z ∈ (Subtype.val ⁻¹' d.compactSet : Set (PParabolic.Capacity.continuation d)) := by
    have hh := (measure_eq_zero_iff_ae_notMem).mp hzero
    filter_upwards [hh] with z hz
    exact not_not.mp hz
  have hrestrict : νL.restrict (Subtype.val ⁻¹' d.compactSet) = νL := Measure.restrict_eq_self_of_ae_mem hae
  have hmass : νL (Subtype.val ⁻¹' d.compactSet) = νL univ := by
    have he := congrArg (fun v : Measure (PParabolic.Capacity.continuation d) => v univ) hrestrict
    exact (Measure.restrict_apply_univ (μ := νL) (Subtype.val ⁻¹' d.compactSet)).symm.trans he
  have hfinL : νL univ < ⊤ := by rw [← hmass]; exact hnL.2.2.2
  change νL univ < ⊤ ∧ ν1 univ < ⊤ ∧ _
  refine ⟨hfinL,hfin1,?_⟩
  change (νL univ).toReal ≤ C * (ell ^ (p.val - 1) + ell ^ (1 / (p.val - 1))) * (ν1 univ).toReal
  change (νL (Subtype.val ⁻¹' d.compactSet)).toReal ≤ _ at hbound
  rw [hmass] at hbound
  exact hbound

end Wiener.Necessity
end
