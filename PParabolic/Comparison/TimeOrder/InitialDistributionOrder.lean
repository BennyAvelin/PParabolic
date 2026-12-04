/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import PParabolic.Analysis.SmoothApproximation.TransitionPrimitive
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Weak.Trace.InitialTraceAverages
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Initial distribution order from a zero initial trace.-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Comparison

private theorem height_mass_initial_order_J_zero_of_nonpos {r : ℝ}
    (hr : r ≤ 0) : PParabolic.Analysis.smoothTransitionPrimitive r = 0 := by
  rw [PParabolic.Analysis.smoothTransitionPrimitive, intervalIntegral.integral_of_ge hr]
  have hzero : Real.smoothTransition =ᵐ[volume.restrict (Ioc r 0)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Real.smoothTransition.zero_of_nonpos hs.2
  rw [integral_eq_zero_of_ae hzero, neg_zero]

private theorem height_mass_initial_order_J_nonneg (r : ℝ) :
    0 ≤ PParabolic.Analysis.smoothTransitionPrimitive r := by
  by_cases hr : r ≤ 0
  · rw [height_mass_initial_order_J_zero_of_nonpos hr]
  · exact intervalIntegral.integral_nonneg (μ := volume)
      (le_of_lt (lt_of_not_ge hr))
      (fun s _ => Real.smoothTransition.nonneg s)

private theorem height_mass_initial_order_J_le_pos (r : ℝ) :
    PParabolic.Analysis.smoothTransitionPrimitive r ≤ max r 0 := by
  by_cases hr : r ≤ 0
  · rw [height_mass_initial_order_J_zero_of_nonpos hr]
    exact le_max_right _ _
  · have h0r : 0 ≤ r := le_of_lt (lt_of_not_ge hr)
    have hNint : IntervalIntegrable Real.smoothTransition volume 0 r :=
      Real.smoothTransition.continuous.intervalIntegrable (μ := volume) 0 r
    have h1cont : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
    have h1int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 r :=
      h1cont.intervalIntegrable (μ := volume) 0 r
    have hmono := intervalIntegral.integral_mono_on (μ := volume) h0r hNint h1int
      (fun s _ => Real.smoothTransition.le_one s)
    have hconst : (∫ s in (0 : ℝ)..r, (1 : ℝ)) = r := by
      simp
    calc
      PParabolic.Analysis.smoothTransitionPrimitive r = ∫ s in (0 : ℝ)..r, Real.smoothTransition s := rfl
      _ ≤ ∫ s in (0 : ℝ)..r, (1 : ℝ) := hmono
      _ = r := hconst
      _ = max r 0 := (max_eq_left h0r).symm

private theorem height_mass_initial_order_J_pos {r : ℝ} (hr : 0 < r) :
    0 < PParabolic.Analysis.smoothTransitionPrimitive r := by
  apply intervalIntegral.integral_pos hr
    Real.smoothTransition.continuous.continuousOn
  · intro s hs
    exact Real.smoothTransition.nonneg s
  · exact ⟨r, right_mem_Icc.mpr hr.le, Real.smoothTransition.pos_of_pos hr⟩

private theorem height_mass_initial_order_J_continuous :
    Continuous PParabolic.Analysis.smoothTransitionPrimitive := by
  change Continuous (fun r : ℝ => ∫ s in (0 : ℝ)..r,
    Real.smoothTransition s)
  apply intervalIntegral.continuous_primitive
  intro a b
  exact Real.smoothTransition.continuous.intervalIntegrable a b


private theorem height_mass_initial_order_ae_nonpos_of_smooth_derivative
    {b T : ℝ} {E : ℝ → ℝ}
    (hE : Integrable E (volume.restrict (Ioo b T))) (hE0 : ∀ t, 0 ≤ E t)
    (hbottom : Tendsto (fun δ : ℝ => δ⁻¹ *
      (∫ t in Ioo b (b + δ), E t ∂volume.restrict (Ioo b T)))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hweak : ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t) →
      0 ≤ ∫ t in Ioo b T, E t * deriv θ t) :
    ∀ᵐ t ∂volume.restrict (Ioo b T), E t ≤ 0 := by
  filter_upwards [
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_tendsto_cappedEnergyTimeKernel_upper hE,
    ae_restrict_mem measurableSet_Ioo] with τ hupper hτ
  let d : ℝ := min (τ - b) (T - τ) / 4
  have hd : 0 < d := div_pos
    (lt_min (sub_pos.mpr hτ.1) (sub_pos.mpr hτ.2)) (by norm_num)
  let ε := fun j : ℕ => d / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := div_pos hd (by positivity)
  have hεle (j : ℕ) : ε j ≤ d := div_le_self hd.le (by norm_num)
  have hlim : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    simpa only [ε, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul d)
  have hgap (j : ℕ) : b + ε j ≤ τ := by
    have hh := hεle j
    have hm := min_le_left (τ - b) (T - τ)
    dsimp only [d] at hh
    linarith only [hh, hm, hτ.1]
  have hupperBound (j : ℕ) : τ + ε j < T := by
    have hh := hεle j
    have hm := min_le_right (τ - b) (T - τ)
    dsimp only [d] at hh
    linarith only [hh, hm, hτ.2]
  have hposlim : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hε⟩
  have hbottomlim :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_cappedEnergyTimeKernel_bottom
      hE hE0 hbottom hε hlim
  have hupperlim := hupper.comp hposlim
  have hi (j : ℕ) :
      (∫ t in Ioo b T, E t *
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j)
          (τ - t)) ≤
      ∫ t in Ioo b T, E t *
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (ε j)
          (b + ε j - t) := by
    obtain ⟨_hθ, hcθ, hsθ, hθ01⟩ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible
        (hε j) (hgap j) (hupperBound j)
    let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow
      b τ (ε j)
    have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := by
      dsimp [θ]
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff
        b τ (ε j)
    have hw := hweak θ hθ hcθ hsθ (fun t => (hθ01 t).1)
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv
      (hε j) hE |>.2.2] at hw
    linarith
  have hlimUpper := hupperlim
  have hlimBottom := hbottomlim
  exact le_of_tendsto_of_tendsto hlimUpper hlimBottom (Eventually.of_forall hi)


/-- A vanishing sliced initial `L²` trace and the nonpositive entropy distribution
imply the almost-everywhere order.
-/
theorem ae_le_of_zero_initial_trace_of_distribution_inequality
    {n : ℕ} (p : Exponent) (D : Set (Space n)) (_hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {b T c₀ : ℝ} (hbt : b < T) (hbc₀ : b < c₀)
    (u v : Space n × ℝ → ℝ)
    (huLp : MemLp u p.q (volume.restrict (spaceTimeCylinder D b T)))
    (hvLp : MemLp v p.q (volume.restrict (spaceTimeCylinder D b T)))
    (_huBound : MemLp u ⊤ (volume.restrict (spaceTimeCylinder D b T)))
    (_hvBound : MemLp v ⊤ (volume.restrict (spaceTimeCylinder D b T)))
    (huNonneg : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T), 0 ≤ u z)
    (hvNonneg : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T), 0 ≤ v z)
    (htrace : Tendsto (fun t => eLpNorm (fun x => u (x,t)) 2
      (FunctionSpaces.spatialMeasure D))
      (Equation.LocalEnergy.Weak.initialTraceFilter b c₀) (𝓝 0))
    (hweak : ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t) →
      (∫ z in spaceTimeCylinder D b T,
        -PParabolic.Analysis.smoothTransitionPrimitive (u z - v z) * deriv θ z.2 ∂volume) ≤ 0) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b T), u z ≤ v z := by
  classical
  let μx : Measure (Space n) := volume.restrict D
  let μt : Measure ℝ := volume.restrict (Ioo b T)
  let μ := μx.prod μt
  let Q := spaceTimeCylinder D b T
  let F : Space n × ℝ → ℝ := fun z => PParabolic.Analysis.smoothTransitionPrimitive (u z - v z)
  let E : ℝ → ℝ := fun t => ∫ x, F (x,t) ∂μx
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hμQ : μ = volume.restrict Q := by
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) =
      volume.restrict (D ×ˢ Ioo b T)
    rw [Measure.prod_restrict]
    rfl
  have huμ : MemLp u p.q μ := by
    rw [hμQ]
    exact huLp
  have hvμ : MemLp v p.q μ := by
    rw [hμQ]
    exact hvLp
  have huInt : Integrable u μ := huμ.integrable p.q_one_lt.le
  have hvInt : Integrable v μ := hvμ.integrable p.q_one_lt.le
  have huMeas : AEStronglyMeasurable u μ := huμ.aestronglyMeasurable
  have hvMeas : AEStronglyMeasurable v μ := hvμ.aestronglyMeasurable
  have hpair : ∀ᵐ z ∂μ, 0 ≤ u z ∧ 0 ≤ v z := by
    filter_upwards [show ∀ᵐ z ∂μ, 0 ≤ u z from by rw [hμQ]; exact huNonneg,
      show ∀ᵐ z ∂μ, 0 ≤ v z from by rw [hμQ]; exact hvNonneg] with z hu hv
    exact ⟨hu,hv⟩
  have hFmeas : AEStronglyMeasurable F μ := by
    dsimp [F]
    exact height_mass_initial_order_J_continuous.comp_aestronglyMeasurable
      (huMeas.sub hvMeas)
  have hFbound : ∀ᵐ z ∂μ, ‖F z‖ ≤ ‖u z‖ := by
    filter_upwards [hpair] with z hz
    have hJ0 := height_mass_initial_order_J_nonneg (u z - v z)
    have hJle := height_mass_initial_order_J_le_pos (u z - v z)
    have hpos : 0 ≤ max (u z - v z) 0 := le_max_right _ _
    have hle : max (u z - v z) 0 ≤ u z := max_le (by linarith [hz.2]) hz.1
    rw [Real.norm_eq_abs, abs_of_nonneg hJ0, Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hJle.trans hle
  have hFmem : MemLp F p.q μ := huμ.of_le hFmeas hFbound
  have hFint : Integrable F μ := hFmem.integrable p.q_one_lt.le
  have hFnonneg : ∀ z, 0 ≤ F z := fun z =>
    height_mass_initial_order_J_nonneg (u z - v z)
  have hEint : Integrable E μt := by
    exact hFint.integral_prod_right
  have hE0 : ∀ t, 0 ≤ E t := by
    intro t
    change 0 ≤ ∫ x, F (x,t) ∂μx
    by_cases hI : Integrable (fun x => F (x,t)) μx
    · exact integral_nonneg_of_ae (ae_of_all _ fun x => hFnonneg (x,t))
    · rw [integral_undef hI]
  have hUsliceMeas : ∀ᵐ t ∂μt, AEStronglyMeasurable (fun x => u (x,t)) μx := by
    exact huMeas.prodMk_right
  have hnearT : Ioo b T ∈ 𝓝[Ioo b c₀] b := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨Ioo (b - 1) T, Ioo_mem_nhds (by linarith) hbt, ?_⟩
    rintro t ⟨ht₁, ht₂⟩
    exact ⟨ht₂.1, ht₁.2⟩
  have hUsliceMeasAE : ∀ᵐ t ∂volume, t ∈ Ioo b T →
      AEStronglyMeasurable (fun x => u (x,t)) μx :=
    (ae_restrict_iff' measurableSet_Ioo).mp hUsliceMeas
  have hUsliceMeasTrace : ∀ᶠ t in Equation.LocalEnergy.Weak.initialTraceFilter b c₀,
      AEStronglyMeasurable (fun x => u (x,t)) μx := by
    change {t | AEStronglyMeasurable (fun x => u (x,t)) μx} ∈
      𝓝[Ioo b c₀] b ⊓ ae volume
    refine Filter.eventually_inf.mpr ⟨Ioo b T, hnearT,
      {t | t ∈ Ioo b T → AEStronglyMeasurable (fun x => u (x,t)) μx},
      hUsliceMeasAE, ?_⟩
    intro t ht
    exact ht.2 ht.1
  have hUabsTrace := PParabolic.Equation.Weak.tendsto_integral_abs_of_l2_initial_trace
    (μ := μx) (isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne)
    hUsliceMeasTrace htrace
  have hFslice : ∀ᵐ t ∂μt, Integrable (fun x => F (x,t)) μx := by
    exact hFint.prod_left_ae
  have hUslice : ∀ᵐ t ∂μt, Integrable (fun x => u (x,t)) μx := by
    exact huInt.prod_left_ae
  have hpairSlice : ∀ᵐ t ∂μt, ∀ᵐ x ∂μx, 0 ≤ u (x,t) ∧ 0 ≤ v (x,t) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μt) (ν := μx)).quasiMeasurePreserving.ae hpair)
  have hEupperAE : ∀ᵐ t ∂μt, E t ≤ ∫ x, |u (x,t)| ∂μx := by
    filter_upwards [hFslice, hUslice, hpairSlice] with t hFt hUt hpairt
    have hpoint : (fun x => F (x,t)) ≤ᵐ[μx] fun x => |u (x,t)| := by
      filter_upwards [hpairt] with x hx
      have hJ := height_mass_initial_order_J_le_pos (u (x,t) - v (x,t))
      have hle : max (u (x,t) - v (x,t)) 0 ≤ u (x,t) :=
        max_le (by linarith [hx.2]) hx.1
      change PParabolic.Analysis.smoothTransitionPrimitive (u (x,t) - v (x,t)) ≤ |u (x,t)|
      exact hJ.trans (le_trans hle (le_abs_self _))
    exact integral_mono_ae hFt hUt.norm hpoint
  have hEupperAE' : ∀ᵐ t ∂volume, t ∈ Ioo b T →
      E t ≤ ∫ x, |u (x,t)| ∂μx :=
    (ae_restrict_iff' measurableSet_Ioo).mp hEupperAE
  have hEupperTrace : ∀ᶠ t in Equation.LocalEnergy.Weak.initialTraceFilter b c₀,
      E t ≤ ∫ x, |u (x,t)| ∂μx := by
    change {t | E t ≤ ∫ x, |u (x,t)| ∂μx} ∈ 𝓝[Ioo b c₀] b ⊓ ae volume
    refine Filter.eventually_inf.mpr ⟨Ioo b T, hnearT,
      {t | t ∈ Ioo b T → E t ≤ ∫ x, |u (x,t)| ∂μx}, hEupperAE', ?_⟩
    intro t ht
    exact ht.2 ht.1
  have hElim : Tendsto E (Equation.LocalEnergy.Weak.initialTraceFilter b c₀) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUabsTrace
    · exact Filter.Eventually.of_forall hE0
    · exact hEupperTrace
  let c : ℝ := (b + min T c₀) / 2
  have hbc : b < c := by
    dsimp [c]
    linarith [lt_min hbt hbc₀]
  have hcT : c < T := by
    dsimp [c]
    have hm := min_le_left T c₀
    linarith [lt_min hbt hbc₀]
  have hcc₀ : c < c₀ := by
    dsimp [c]
    have hm := min_le_right T c₀
    linarith [lt_min hbt hbc₀]
  have hEintC : Integrable E (volume.restrict (Ioo b c)) := by
    exact hEint.mono_measure
      (Measure.restrict_mono_set volume (Ioo_subset_Ioo le_rfl hcT.le))
  have hE0C : ∀ᵐ t ∂volume.restrict (Ioo b c), 0 ≤ E t :=
    ae_of_all _ hE0
  have hbottomC := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_normalized_bottom_collar_of_initialTrace hbc hcc₀
    hEintC hE0C hElim
  have hδsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < c - b :=
    (eventually_lt_nhds (sub_pos.mpr hbc)).filter_mono nhdsWithin_le_nhds
  have hbottomEq : (fun δ : ℝ => δ⁻¹ *
      (∫ t in Ioo b (b + δ), E t ∂volume.restrict (Ioo b T))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun δ => δ⁻¹ *
        (∫ t in Ioo b (b + δ), E t ∂volume.restrict (Ioo b c))) := by
    filter_upwards [hδsmall] with δ hδ
    have hJsubT : Ioo b (b + δ) ⊆ Ioo b T := by
      intro t ht
      have hbtδ : b + δ < c := by linarith [hδ]
      exact ⟨ht.1, ht.2.trans (hbtδ.trans hcT)⟩
    have hJsubC : Ioo b (b + δ) ⊆ Ioo b c := by
      intro t ht
      exact ⟨ht.1, by linarith [ht.2, hδ]⟩
    have hrestrictT : (volume.restrict (Ioo b T)).restrict (Ioo b (b + δ)) =
        volume.restrict (Ioo b (b + δ)) := by
      rw [Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr hJsubT]
    have hrestrictC : (volume.restrict (Ioo b c)).restrict (Ioo b (b + δ)) =
        volume.restrict (Ioo b (b + δ)) := by
      rw [Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr hJsubC]
    have hInt : (∫ t in Ioo b (b + δ), E t ∂volume.restrict (Ioo b T)) =
        ∫ t in Ioo b (b + δ), E t ∂volume.restrict (Ioo b c) := by
      rw [hrestrictT, hrestrictC]
    rw [hInt]
  have hbottom : Tendsto (fun δ : ℝ => δ⁻¹ *
      (∫ t in Ioo b (b + δ), E t ∂volume.restrict (Ioo b T)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hbottomC.congr' hbottomEq.symm
  have hweakE : ∀ (θ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t) →
      0 ≤ ∫ t in Ioo b T, E t * deriv θ t := by
    intro θ hθ hcθ hsθ hθ0
    have hsign := hweak θ hθ hcθ hsθ hθ0
    obtain ⟨C,hC⟩ := hcθ.deriv.exists_bound_of_continuous (hθ.continuous_deriv (by simp))
    have hC' : ∀ t, ‖deriv θ t‖ ≤ C := fun t => by
      simpa only [Real.norm_eq_abs] using hC t
    have hspatial := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spatial_profile_mul
      D b T (fun z => -F z) hFint.neg (deriv θ)
      (hθ.continuous_deriv (by simp)).measurable C hC'
    have htime : (∫ t in Ioo b T, -E t * deriv θ t) ≤ 0 := by
      have hEq : (∫ z, -F z * deriv θ z.2 ∂μ) =
          ∫ t in Ioo b T, -E t * deriv θ t := by
        simpa only [μ, μx, μt, Equation.LocalEnergy.Weak.cylinderMeasure,
          E, integral_neg, neg_mul] using hspatial.2.2
      rw [← hμQ] at hsign
      rw [hEq] at hsign
      exact hsign
    have htime' : 0 ≤ ∫ t in Ioo b T, E t * deriv θ t := by
      have hneg : -(∫ t in Ioo b T, E t * deriv θ t) ≤ 0 := by
        simpa only [integral_neg, neg_mul] using htime
      linarith
    exact htime'
  have hEupper0 := height_mass_initial_order_ae_nonpos_of_smooth_derivative
    hEint hE0 hbottom hweakE
  have hEzero : E =ᵐ[μt] 0 := by
    filter_upwards [hEupper0] with t ht
    exact le_antisymm ht (hE0 t)
  have hFzero : F =ᵐ[μ] 0 := by
    have hmass : (∫ z, F z ∂μ) = 0 := by
      change (∫ z, F z ∂(μx.prod μt)) = 0
      rw [integral_prod_symm F hFint]
      simpa only [E] using integral_eq_zero_of_ae hEzero
    exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hFnonneg) hFint).mp hmass
  have hFzeroQ : F =ᵐ[volume.restrict Q] 0 := by
    rw [← hμQ]
    exact hFzero
  filter_upwards [hFzeroQ] with z hz
  by_contra hnot
  have hpos := height_mass_initial_order_J_pos
    (sub_pos.mpr (not_le.mp hnot))
  exact hpos.ne' hz


end PParabolic.Comparison

end
