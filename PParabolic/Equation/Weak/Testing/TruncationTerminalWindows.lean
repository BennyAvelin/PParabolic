/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Obstacle.Reduction.EnergyLocalData
public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.TerminalTruncation
import PParabolic.Equation.Weak.TruncatedEnergySteps

/-! Terminal-window approximation of the original weighted obstacle energy. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.Equation.LocalEnergy.Weak

/-- The original
weighted pairing, with the given weak representative and gradient. -/
def terminalOriginalWeighted {n : ℕ} (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b R ε : ℝ)
    (χ : ℝ → ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) : ℝ :=
  ∫ z in D.carrier ×ˢ Ioo b R,
    -deriv χ z.2 * PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (u z) +
      χ z.2 * (if ε < u z then ‖G z‖ ^ p.val else 0)

private theorem terminalSquarePrimitive_comp_integrable
    {n : ℕ} {p : Exponent} {D : GeneralReference.ReferenceDomain n}
    {b R a ε : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (c : PParabolic.GeneralReference.ObstacleEnergyCore p D b R a ε u G) (hε : 0 < ε) :
    Integrable (fun z => PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (c.f z)) volume := by
  have hpow : Integrable (fun z => ‖c.f z‖ ^ 2) volume :=
    c.f2.integrable_norm_pow (by norm_num)
  have hcont : Continuous (fun r : ℝ => PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε r) := by
    unfold PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun z => PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (c.f z)) volume :=
    hcont.comp_aestronglyMeasurable c.f2.aestronglyMeasurable
  have hbound (z : Space n × ℝ) :
      ‖PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (c.f z)‖ ≤ (1 / 2 : ℝ) * ‖c.f z‖ ^ 2 := by
    have hval := c.range z
    have hm0 : 0 ≤ max (c.f z - ε) 0 := le_max_right _ _
    have hmle : max (c.f z - ε) 0 ≤ c.f z :=
      max_le (by linarith) hval.1
    have hm2 : max (c.f z - ε) 0 * max (c.f z - ε) 0 ≤ c.f z * c.f z :=
      mul_le_mul hmle hmle hm0 hval.1
    change |(1 / 2 : ℝ) * max (c.f z - ε) 0 ^ 2| ≤
      (1 / 2 : ℝ) * |c.f z| ^ 2
    rw [abs_of_nonneg (by positivity), abs_of_nonneg hval.1]
    nlinarith [hm2]
  exact (hpow.const_mul (1 / 2 : ℝ)).mono hmeas (Eventually.of_forall fun z => by
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖c.f z‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hbound z)

/-- For every
positive level, the original weighted pairing has smooth terminal windows
converging to the actual energy at almost every terminal time. -/
theorem obstacle_energy_terminal_windows
    {n : ℕ} (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b a : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hdata : PParabolic.GeneralReference.ObstacleEnergyData p D b a u G) (R ε : ℝ) (hbR : b < R) (hε : 0 < ε)
    (hflux : Integrable (fun z => if ε < u z then ‖G z‖ ^ p.val else 0)
      (volume.restrict (D.carrier ×ˢ Ioo b R))) :
    ∀ᵐ T ∂volume.restrict (Ioo b R),
      ∃ χ : ℕ → ℝ → ℝ, (∀ j, PParabolic.Regularity.LocalEnergy.terminalTruncationCutoff b R (χ j)) ∧
        Tendsto (fun j => terminalOriginalWeighted p D b R ε (χ j) u G) atTop
          (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G)) := by
  classical
  obtain ⟨c⟩ := PParabolic.GeneralReference.obstacle_energy_local_core p D b a u G hdata R ε hbR hε
  obtain ⟨d, hd, hinitial⟩ := hdata.initial
  let s : ℝ := b + d / 2
  let q : Space n × ℝ → ℝ := fun z => PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (c.f z)
  let qU : Space n × ℝ → ℝ := fun z => PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (u z)
  let g : Space n × ℝ → ℝ := fun z => if ε < u z then ‖G z‖ ^ p.val else 0
  let K : ℝ → ℝ := fun t => ∫ x in D.carrier, qU (x, t)
  let L : ℝ → ℝ := fun t => ∫ x in D.carrier, g (x, t)
  have hμ (T : ℝ) :
      Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        (volume : Measure (Space n × ℝ)).restrict (D.carrier ×ˢ Ioo b T) := by
    rw [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have hμle : Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R ≤ volume := by
    rw [hμ R]
    exact Measure.restrict_le_self
  have hqVol : Integrable q volume := by
    simpa only [q] using terminalSquarePrimitive_comp_integrable c hε
  have hqCore : Integrable q (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R) :=
    hqVol.mono_measure hμle
  have htruncAE : q =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R] qU := by
    rw [hμ R]
    filter_upwards [ae_restrict_mem (D.geometry.1.prod isOpen_Ioo).measurableSet] with z hz
    exact congrArg (fun r => (1 / 2 : ℝ) * r ^ 2) (c.truncation z hz)
  have hq : Integrable qU (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R) :=
    hqCore.congr htruncAE
  have hfluxCyl : Integrable g (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R) := by
    rw [hμ R]
    exact hflux
  have hK : Integrable K (volume.restrict (Ioo b R)) := by
    simpa only [K, qU, Equation.LocalEnergy.Weak.cylinderMeasure] using hq.integral_prod_right
  have hL : Integrable L (volume.restrict (Ioo b R)) := by
    simpa only [L, g, Equation.LocalEnergy.Weak.cylinderMeasure] using hfluxCyl.integral_prod_right
  have hKlimit :=
    Equation.Internal.LocalEnergy.Weak.ae_tendsto_cappedEnergyTimeKernel_upper hK
  have hbs : b < s := by
    dsimp [s]
    linarith
  have hsd : s < b + d := by
    dsimp [s]
    linarith
  have hKzero : ∀ t, b < t → t < b + d → K t = 0 := by
    intro t hbt htd
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    have hu0 := hinitial x hx t ⟨hbt, htd⟩
    change PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (u (x, t)) = 0
    rw [hu0, PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive]
    rw [show max ((0 : ℝ) - ε) 0 = 0 from max_eq_right (by linarith [hε])]
    norm_num
  have hLzero : ∀ t, b < t → t < b + d → L t = 0 := by
    intro t hbt htd
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    have hu0 := hinitial x hx t ⟨hbt, htd⟩
    change (if ε < u (x, t) then ‖G (x, t)‖ ^ p.val else 0) = 0
    rw [hu0]
    simp [not_lt_of_ge hε.le]
  have hPairing (χ : ℝ → ℝ) (hcut : PParabolic.Regularity.LocalEnergy.terminalTruncationCutoff b R χ) :
      terminalOriginalWeighted p D b R ε χ u G =
        -(∫ t in Ioo b R, K t * deriv χ t) +
          ∫ t in Ioo b R, L t * χ t := by
    obtain ⟨C, hC⟩ := hcut.2.1.deriv.exists_bound_of_continuous
      (hcut.1.continuous_deriv (by norm_num))
    have hC' : ∀ t, ‖deriv χ t‖ ≤ C := hC
    obtain ⟨hqInt, _, hqFub⟩ :=
      Equation.Internal.LocalEnergy.Weak.integral_spatial_profile_mul
        D.carrier b R qU hq (deriv χ) (measurable_deriv χ) C hC'
    have hχbound : ∀ t, ‖χ t‖ ≤ 1 := by
      intro t
      rw [Real.norm_eq_abs, abs_of_nonneg (hcut.2.2.2 t).1]
      exact (hcut.2.2.2 t).2
    obtain ⟨hgInt, _, hgFub⟩ :=
      Equation.Internal.LocalEnergy.Weak.integral_spatial_profile_mul
        D.carrier b R g hfluxCyl χ hcut.1.continuous.measurable 1 hχbound
    have hqInt' : Integrable (fun z => -deriv χ z.2 * qU z)
        (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R) := by
      apply hqInt.neg.congr
      filter_upwards with z
      simp [mul_comm]
    have hgInt' : Integrable (fun z => χ z.2 * g z)
        (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R) := by
      apply hgInt.congr
      filter_upwards with z
      ring
    unfold terminalOriginalWeighted
    rw [← hμ R, integral_add hqInt' hgInt']
    have hfirst :
        (∫ z, -deriv χ z.2 * qU z
          ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R) =
        -(∫ t in Ioo b R, K t * deriv χ t) := by
      calc
        _ = ∫ z, -(qU z * deriv χ z.2)
            ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R := by
          apply integral_congr_ae
          filter_upwards with z
          ring
        _ = -(∫ z, qU z * deriv χ z.2
            ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R) := by rw [integral_neg]
        _ = _ := by rw [hqFub]
    have hsecond :
        (∫ z, χ z.2 * g z
          ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R) =
        ∫ t in Ioo b R, L t * χ t := by
      calc
        _ = ∫ z, g z * χ z.2
            ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R := by
          apply integral_congr_ae
          filter_upwards with z
          ring
        _ = _ := by simpa only [L, g] using hgFub
    calc
      _ = (∫ z, -deriv χ z.2 * qU z
            ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R) +
          ∫ z, χ z.2 * g z
            ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R := by rfl
      _ = _ := by rw [hfirst, hsecond]
  have hfluxPrefix (T : ℝ) (hTR : T < R) :
      (∫ z in D.carrier ×ˢ Ioo b T, g z) = ∫ t in Ioo b T, L t := by
    have hset : D.carrier ×ˢ Ioo b T ⊆ D.carrier ×ˢ Ioo b R := by
      rintro z ⟨hx, hbt, htT⟩
      exact ⟨hx, hbt, htT.trans hTR⟩
    have hrestrict := Measure.restrict_mono hset (le_rfl : volume ≤ volume)
    have hμTR :
        volume.restrict (D.carrier ×ˢ Ioo b T) ≤
          Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b R := by
      rw [hμ R]
      exact hrestrict
    have hgT : Integrable g (Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) := by
      rw [hμ T]
      exact hfluxCyl.mono_measure hμTR
    rw [← hμ T]
    change (∫ z, g z
        ∂(volume.restrict D.carrier).prod (volume.restrict (Ioo b T))) =
      ∫ t in Ioo b T, L t
    rw [integral_prod_symm g hgT]
  filter_upwards [hKlimit, ae_restrict_mem measurableSet_Ioo] with T hTkernel hT
  by_cases hTs : T ≤ s
  · have hspatial :
        (∫ x, (max (u (x, T) - ε) 0) ^ 2
          ∂FunctionSpaces.spatialMeasure D.carrier) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
      have hu0 := hinitial x hx T ⟨hT.1, lt_of_le_of_lt hTs hsd⟩
      change (max (u (x, T) - ε) 0) ^ 2 = 0
      rw [hu0]
      rw [show max ((0 : ℝ) - ε) 0 = 0 from max_eq_right (by linarith [hε])]
      norm_num
    have hfluxzero :
        (∫ z in D.carrier ×ˢ Ioo b T,
          if ε < u z then ‖G z‖ ^ p.val else 0) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem
        (D.geometry.1.prod isOpen_Ioo).measurableSet] with z hz
      have hu0 := hinitial z.1 hz.1 z.2
        ⟨hz.2.1, lt_trans (lt_of_lt_of_le hz.2.2 hTs) hsd⟩
      change (if ε < u z then ‖G z‖ ^ p.val else 0) = 0
      rw [hu0]
      simp [not_lt_of_ge hε.le]
    have henergy0 : PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G = 0 := by
      simp [PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy, hspatial, hfluxzero]
    have hcut0 : PParabolic.Regularity.LocalEnergy.terminalTruncationCutoff b R (fun _ => 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · fun_prop
      · exact HasCompactSupport.zero
      · simp
      · intro t
        simp
    have hpair0 : terminalOriginalWeighted p D b R ε (fun _ => 0) u G = 0 := by
      simp [terminalOriginalWeighted]
    refine ⟨(fun _ _ => 0), ?_, ?_⟩
    · intro j
      exact hcut0
    · have hconst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      convert hconst using 1 <;> simp [hpair0, henergy0]
  · have hsT : s < T := lt_of_not_ge hTs
    let ρ : ℝ := min (d / 8) (min ((T - s) / 2) ((R - T) / 2))
    have hρ : 0 < ρ := by
      dsimp [ρ]
      exact lt_min (by positivity)
        (lt_min (half_pos (sub_pos.mpr hsT))
          (half_pos (sub_pos.mpr hT.2)))
    let δ : ℕ → ℝ := fun j => (1 / ((j : ℝ) + 1)) * ρ
    have hδpos (j : ℕ) : 0 < δ j := by
      dsimp [δ]
      positivity
    have hδle (j : ℕ) : δ j ≤ ρ := by
      have hj : 0 < (j : ℝ) + 1 := by positivity
      have hfrac : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_iff₀ hj).2 (by nlinarith)
      dsimp [δ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfrac hρ.le
    have hδlim : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
      simpa [δ] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ρ
    have hδwithin : Tendsto δ atTop (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hδlim, Eventually.of_forall hδpos⟩
    have hgap (j : ℕ) : s + δ j ≤ T := by
      have hρT : ρ ≤ (T - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδT : δ j ≤ (T - s) / 2 := (hδle j).trans hρT
      linarith
    have hupper (j : ℕ) : T + δ j < R := by
      have hρR : ρ ≤ (R - T) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hδR : δ j ≤ (R - T) / 2 := (hδle j).trans hρR
      linarith
    let χ : ℕ → ℝ → ℝ := fun j =>
      Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s T (δ j)
    have hcut : ∀ j, PParabolic.Regularity.LocalEnergy.terminalTruncationCutoff b R (χ j) := by
      intro j
      have hsupp :=
        Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support
          (hδpos j) (hgap j)
      have hcompact : HasCompactSupport (χ j) :=
        (isCompact_Icc (a := s + δ j) (b := T + δ j)).of_isClosed_subset
          isClosed_closure hsupp
      have htime : tsupport (χ j) ⊆ Ioo b R := by
        intro t ht
        have ht' := hsupp ht
        have hleft : b < s + δ j := by linarith [hbs, hδpos j]
        exact ⟨hleft.trans_le ht'.1, ht'.2.trans_lt (hupper j)⟩
      exact ⟨
        Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff s T (δ j),
        hcompact, htime,
        Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval
          (hδpos j) (hgap j)⟩
    have hbottom (j : ℕ) :
        (∫ t in Ioo s R, K t *
          Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (δ j)
            (s + δ j - t)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hκ :
          Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (δ j)
            (s + δ j - t) = 0
      · simp [hκ]
      · have hsupp :=
          Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support
            (hδpos j) (Function.mem_support.mpr hκ)
        have htupper : t ≤ s + 2 * δ j := by linarith [hsupp.1]
        have hρd : ρ ≤ d / 8 := min_le_left _ _
        have hδd : δ j ≤ d / 8 := (hδle j).trans hρd
        have htstrip : t < b + d := by
          dsimp [s] at htupper ⊢
          linarith [hδd, hd]
        simp [hKzero t (lt_trans hbs ht.1) htstrip]
    have hsetAfter : Ioo s R ⊆ Ioo b R := Ioo_subset_Ioo hbs.le le_rfl
    have hrestrictAfter := Measure.restrict_mono hsetAfter
      (le_rfl : volume ≤ volume)
    have hKafter : Integrable K (volume.restrict (Ioo s R)) :=
      hK.mono_measure hrestrictAfter
    have hLafter : Integrable L (volume.restrict (Ioo s R)) :=
      hL.mono_measure hrestrictAfter
    have hKafterIntegral (f : ℝ → ℝ) :
        (∫ t in Ioo b R, K t * f t) = ∫ t in Ioo s R, K t * f t := by
      have hind : (Ioo b R).indicator (fun t => K t * f t) =
          (Ioo s R).indicator (fun t => K t * f t) := by
        funext t
        by_cases htB : t ∈ Ioo b R
        · by_cases htS : t ∈ Ioo s R
          · simp [htB, htS]
          · have hts : t ≤ s := le_of_not_gt (fun ht => htS ⟨ht, htB.2⟩)
            have hzero := hKzero t htB.1 (lt_of_le_of_lt hts hsd)
            simp [htB, htS, hzero]
        · have hnotS : t ∉ Ioo s R := fun ht =>
            htB (Ioo_subset_Ioo hbs.le le_rfl ht)
          simp [htB, hnotS]
      rw [← integral_indicator measurableSet_Ioo,
        ← integral_indicator measurableSet_Ioo, hind]
    have htopB : Tendsto (fun j =>
        ∫ t in Ioo b R, K t *
          Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (δ j)
            (T - t)) atTop (𝓝 (K T)) := hTkernel.comp hδwithin
    have htop : Tendsto (fun j =>
        ∫ t in Ioo s R, K t *
          Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (δ j)
            (T - t)) atTop (𝓝 (K T)) := by
      have heq : (fun j => ∫ t in Ioo s R, K t *
          Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (δ j) (T - t)) =
          fun j => ∫ t in Ioo b R, K t *
            Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (δ j) (T - t) :=
        funext fun j => (hKafterIntegral _).symm
      rw [heq]
      exact htopB
    have hKderiv : Tendsto (fun j =>
        -(∫ t in Ioo b R, K t * deriv (χ j) t)) atTop (𝓝 (K T)) := by
      have heq : (fun j =>
          -(∫ t in Ioo b R, K t * deriv (χ j) t)) = fun j =>
          ∫ t in Ioo s R, K t *
            Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (δ j)
              (T - t) := by
        funext j
        have hsplit :=
          Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv
            (a := s) (b := R) (τ := T) (ε := δ j) (hδpos j) hKafter
        have hderiv := hsplit.2.2
        rw [hbottom j] at hderiv
        rw [hKafterIntegral (fun t => deriv (χ j) t)]
        linarith
      rw [heq]
      exact htop
    have hLlimit :=
      Equation.Internal.LocalEnergy.Weak.tendsto_integral_cappedEnergyTimeWindow
        hsT hT.2 hLafter (fun j => hδpos j) hδlim hgap
    have hχzero (j : ℕ) {t : ℝ} (ht : t ≤ s) : χ j t = 0 := by
      apply Function.notMem_support.mp
      intro hmem
      have hsupp :=
        Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support
          (hδpos j) (hgap j) (subset_tsupport (χ j) hmem)
      linarith [hsupp.1, hδpos j]
    have hLpair (j : ℕ) :
        (∫ t in Ioo b R, L t * χ j t) =
          ∫ t in Ioo s R, L t * χ j t := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards with t
      by_cases htB : t ∈ Ioo b R
      · by_cases htS : t ∈ Ioo s R
        · simp [htB, htS]
        · have hts : t ≤ s := le_of_not_gt (fun ht => htS ⟨ht, htB.2⟩)
          simp [htB, htS, hχzero j hts]
      · have hnotS : t ∉ Ioo s R := fun ht => htB (Ioo_subset_Ioo hbs.le le_rfl ht)
        simp [htB, hnotS]
    have hLpairFun :
        (fun j => ∫ t in Ioo b R, L t * χ j t) =
          fun j => ∫ t in Ioo s R, L t * χ j t := funext hLpair
    have hLlimitBig : Tendsto (fun j => ∫ t in Ioo b R, L t * χ j t)
        atTop (𝓝 (∫ t in Ioo s T, L t)) := by
      rw [hLpairFun]
      exact hLlimit
    have hsumlim : Tendsto (fun j =>
        -(∫ t in Ioo b R, K t * deriv (χ j) t) +
          ∫ t in Ioo b R, L t * χ j t) atTop
        (𝓝 (K T + ∫ t in Ioo s T, L t)) := hKderiv.add hLlimitBig
    have hfluxEnd := hfluxPrefix T hT.2
    have hLprefix : (∫ t in Ioo b T, L t) = ∫ t in Ioo s T, L t := by
      have hset : Ioo s T ⊆ Ioo b T := Ioo_subset_Ioo hbs.le le_rfl
      have hind : (Ioo b T).indicator L = (Ioo s T).indicator L := by
        funext t
        by_cases ht : t ∈ Ioo b T
        · by_cases hs' : t ∈ Ioo s T
          · simp [ht, hs']
          · have hts : t ≤ s := le_of_not_gt (fun h => hs' ⟨h, ht.2⟩)
            have hzero := hLzero t ht.1 (lt_of_le_of_lt hts hsd)
            simp [ht, hs', hzero]
        · have hst : t ∉ Ioo s T := fun h => ht (hset h)
          simp [ht, hst]
      rw [← integral_indicator measurableSet_Ioo, hind,
        integral_indicator measurableSet_Ioo]
    have henergyEq :
        PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G = K T + ∫ t in Ioo s T, L t := by
      have hKend : K T = (1 / 2 : ℝ) *
          (∫ x, (max (u (x, T) - ε) 0) ^ 2
            ∂FunctionSpaces.spatialMeasure D.carrier) := by
        simp only [K, qU, PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive]
        rw [integral_const_mul]
      rw [PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy, hfluxPrefix T hT.2, hLprefix, ← hKend]
    have hpairLimit : Tendsto
        (fun j => terminalOriginalWeighted p D b R ε (χ j) u G) atTop
        (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G)) := by
      have heq : (fun j =>
          terminalOriginalWeighted p D b R ε (χ j) u G) = fun j =>
        -(∫ t in Ioo b R, K t * deriv (χ j) t) +
            ∫ t in Ioo b R, L t * χ j t := by
        funext j
        exact hPairing (χ j) (hcut j)
      rw [heq, henergyEq]
      exact hsumlim
    exact ⟨χ, hcut, hpairLimit⟩

end PParabolic.Equation.LocalEnergy.Weak
