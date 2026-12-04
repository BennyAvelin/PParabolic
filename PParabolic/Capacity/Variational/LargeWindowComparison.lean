/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.Capacity.Variational.FiniteEnergyComparison
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ParabolicCapacity
import PParabolic.Capacity.Capacity.SmoothTestDuality
import PParabolic.Capacity.Variational.IntrinsicNormalization
import PParabolic.Capacity.Variational.OuterComparison
import PParabolic.Capacity.Variational.SmoothCompetitors
import PParabolic.Capacity.Variational.TruncatedCost
import PParabolic.GeneralReference.Capacity.ParabolicCapacityTopIndependent

/-! Uniform finite-horizon bounds for the intrinsic variational capacity. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.GeneralReference

/-- Transfer the uniform finite outer estimate to a
larger finite top while retaining the same compact set and canonical measure.
The proof uses the theorem `parabolicCapacity_top_independent`. -/
theorem infinite_horizon_fixed_window_bound {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (C : ℝ) (hfinite : ∀ D : PParabolic.GeneralReference.ReferenceDomain n,
      ∃ T_D : ℝ, 0 < T_D ∧
        ∀ d : PParabolic.GeneralReference.CapacityDatum n, d.domain = D →
          d.bottom = 0 → d.height = 1 → T_D ≤ d.top →
          ∀ lam : ℝ, 0 ≤ lam →
            ENNReal.ofReal (lam ^ 2) =
              finiteVariationalCapacity p d.domain d.top d.compactSet →
            (lam = 0 ∨ d.compactSet ⊆ d.domain.carrier ×ˢ
              Ioo 0 (d.top * Real.rpow lam (2 - p.val))) →
            finiteVariationalCapacity p d.domain d.top d.compactSet ≤
              ENNReal.ofReal C * PParabolic.GeneralReference.parabolicCapacity hn p
                ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d)
    (d : PParabolic.GeneralReference.CapacityDatum n) (hbottom : d.bottom = 0)
    (hheight : d.height = 1) :
    ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → d.top ≤ T →
        ∀ lam : ℝ, 0 ≤ lam →
          ENNReal.ofReal (lam ^ 2) =
            finiteVariationalCapacity p d.domain T d.compactSet →
          (lam = 0 ∨ d.compactSet ⊆ d.domain.carrier ×ˢ
            Ioo 0 (T * Real.rpow lam (2 - p.val))) →
          finiteVariationalCapacity p d.domain T d.compactSet ≤
            ENNReal.ofReal C * PParabolic.GeneralReference.parabolicCapacity hn p
              ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d := by
  obtain ⟨T_D, hTD, hD⟩ := hfinite d.domain
  refine ⟨max T_D d.top, ?_, ?_⟩
  · exact lt_of_lt_of_le hTD (le_max_left _ _)
  · intro T hlarge horizon lam hlam hroot htrans
    have hTpos : 0 < T := by
      have hdpos : 0 < d.top := by rw [← hbottom]; exact d.bottom_lt_top
      exact lt_of_lt_of_le hdpos horizon
    have hK_T : d.compactSet ⊆ d.domain.carrier ×ˢ Ioo d.bottom T := by
      intro z hz
      have hz' := d.subset hz
      change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top at hz'
      exact ⟨hz'.1, ⟨hz'.2.1, lt_of_lt_of_le hz'.2.2 horizon⟩⟩
    have hbt : d.bottom < T := by
      rw [hbottom]
      exact hTpos
    let dT : PParabolic.GeneralReference.CapacityDatum n :=
      { toReferenceCylinder :=
          { domain := d.domain, bottom := d.bottom, top := T,
            bottom_lt_top := hbt }
        height := d.height
        compactSet := d.compactSet
        height_pos := d.height_pos
        isCompact := d.isCompact
        subset := by
          intro z hz
          change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom T
          exact hK_T hz }
    have hdT_domain : dT.domain = d.domain := rfl
    have hdT_bottom : dT.bottom = 0 := by simp [dT, hbottom]
    have hdT_height : dT.height = 1 := by simpa [dT] using hheight
    have hthreshold : T_D ≤ T := le_trans (le_max_left _ _) hlarge
    have hfinite' := hD dT hdT_domain hdT_bottom hdT_height hthreshold
      lam hlam hroot (by
        rcases htrans with hzero | htrans
        · exact Or.inl hzero
        · exact Or.inr (by simpa [dT] using htrans))
    have hmeasure := PParabolic.GeneralReference.parabolicCapacity_top_independent
      hn p ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d T
      (by rw [hbottom]; exact hTpos)
      (by simpa [hbottom, PParabolic.GeneralReference.cylinder,
        PParabolic.spaceTimeCylinder] using hK_T)
    calc
      finiteVariationalCapacity p d.domain T d.compactSet ≤
          ENNReal.ofReal C * PParabolic.GeneralReference.parabolicCapacity hn p
            ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) dT := by
        simpa [dT] using hfinite'
      _ = ENNReal.ofReal C * PParabolic.GeneralReference.parabolicCapacity hn p
            ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d := by
        rw [hmeasure]


/-- The finite outer estimate applies at every sufficiently
large top for the same height-one datum. A single compact cutoff competitor
bounds the intrinsic roots uniformly; the transformed obstacle then lies
inside the increasing horizon. -/
theorem infinite_horizon_finite_outer_bound_eventually {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (C : ℝ) (hfinite : ∀ D : PParabolic.GeneralReference.ReferenceDomain n,
      ∃ T_D : ℝ, 0 < T_D ∧
        ∀ d : PParabolic.GeneralReference.CapacityDatum n, d.domain = D →
          d.bottom = 0 → d.height = 1 → T_D ≤ d.top →
          ∀ lam : ℝ, 0 ≤ lam →
            ENNReal.ofReal (lam ^ 2) =
              finiteVariationalCapacity p d.domain d.top d.compactSet →
            (lam = 0 ∨ d.compactSet ⊆ d.domain.carrier ×ˢ
              Ioo 0 (d.top * Real.rpow lam (2 - p.val))) →
            finiteVariationalCapacity p d.domain d.top d.compactSet ≤
              ENNReal.ofReal C * PParabolic.GeneralReference.parabolicCapacity hn p
                ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d)
    (d : PParabolic.GeneralReference.CapacityDatum n) (hbottom : d.bottom = 0)
    (hheight : d.height = 1) :
    ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        finiteVariationalCapacity p d.domain T d.compactSet ≤
          ENNReal.ofReal C * PParabolic.GeneralReference.parabolicCapacity hn p
            ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d := by
  obtain ⟨T_D, hTD, _hD⟩ := hfinite d.domain
  obtain ⟨Tfix, hTfix, hfixed⟩ :=
    infinite_horizon_fixed_window_bound
      hn p hp C hfinite d hbottom hheight
  have hdtop : 0 < d.top := by rw [← hbottom]; exact d.bottom_lt_top
  obtain ⟨φ, hφnonneg, _hφnear, _hφcost, _hempty⟩ :=
    exists_smooth_variational_competitor hn p hp d.domain 0 d.compactSet d.isCompact
      (by
        intro z hz
        have hz' := d.subset hz
        change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top at hz'
        exact ⟨hz'.1, by simpa [hbottom] using hz'.2.1⟩)
  let v := φ.val
  have hv : ContDiff ℝ (∞ : ℕ∞ω) v := φ.property.1
  have hcv : HasCompactSupport v := φ.property.2.1
  have hspatial : tsupport v ⊆ d.domain.carrier ×ˢ Set.univ := by
    exact φ.property.2.2.1
  have hmajorRay := φ.property.2.2.2
  obtain ⟨S, hS, hSupper⟩ := PParabolic.Capacity.Internal.Capacity.exists_source_horizon 0 v hcv
  have hsv : tsupport v ⊆ d.domain.carrier ×ˢ Iio S := by
    intro z hz
    exact ⟨(hspatial hz).1, (hSupper hz).2⟩
  have hNtop : truncatedWCost p d.domain 0 S v ≠ ⊤ :=
    truncatedWCost_ne_top_of_smooth_compact_support
      hn p d.domain 0 S hS v hv hcv hsv S
  let N : ℝ≥0∞ := truncatedWCost p d.domain 0 S v
  have hNfinite : N ≠ ⊤ := by simpa [N] using hNtop
  let B : ℝ := max 1 (Real.sqrt N.toReal)
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq : 2 - p.val < 0 := by linarith
  have hfactor : 0 < Real.rpow B (2 - p.val) :=
    Real.rpow_pos_of_pos hBpos _
  let T₁ := d.top / Real.rpow B (2 - p.val) + 1
  let T₀ := max T_D (max Tfix (max d.top T₁))
  refine ⟨T₀, ?_, ?_⟩
  · exact lt_of_lt_of_le hTD (le_max_left _ _)
  · intro T hT
    have hTfixed : Tfix ≤ T := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) hT)
    have hTtop : d.top ≤ T := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))
    have hTpos : 0 < T := lt_of_lt_of_le hdtop hTtop
    obtain ⟨μ, hμdata, _hμunique⟩ :=
      (existsUnique_intrinsic_clock_root hn p hp d.domain T S hTpos hS
        v hv hcv hsv).1
    rcases hμdata with ⟨hμnonneg, hμroot⟩
    have hμcost : intrinsicEquationCost p d.domain T S v μ ≤ N := by
      by_cases hμpos : 0 < μ
      · rw [intrinsicEquationCost, if_pos hμpos]
        by_cases hwindow : T * Real.rpow μ (2 - p.val) ≤ S
        · exact truncatedWCost_mono p d.domain 0
            (T * Real.rpow μ (2 - p.val)) S hwindow v
        · rw [truncatedWCost_eventually_constant
            p d.domain 0 S v hcv hsv _ (le_of_not_ge hwindow)]
      · have hμzero : μ = 0 := le_antisymm (le_of_not_gt hμpos) hμnonneg
        simp [intrinsicEquationCost, hμzero, N]
    have hcandidate :
        finiteVariationalCapacity p d.domain T d.compactSet ≤
          ENNReal.ofReal (μ ^ 2) := by
      unfold finiteVariationalCapacity
      apply sInf_le
      refine ⟨v, S, μ, hv, hcv, hsv, hS, ?_, hμnonneg, rfl, hμroot⟩
      intro z
      by_cases hz : z ∈ d.compactSet
      · rw [Set.indicator_of_mem hz]
        simpa [v, hz] using hmajorRay z (by
          have hz' := d.subset hz
          change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top at hz'
          rw [hbottom] at hz'
          exact ⟨hz'.1, hz'.2.1⟩)
      · rw [Set.indicator_of_notMem hz]
        exact hφnonneg z
    have hVbound :
        finiteVariationalCapacity p d.domain T d.compactSet ≤ N := by
      calc
        _ ≤ ENNReal.ofReal (μ ^ 2) := hcandidate
        _ = intrinsicEquationCost p d.domain T S v μ := hμroot
        _ ≤ N := hμcost
    have hVfinite : finiteVariationalCapacity p d.domain T d.compactSet ≠ ⊤ :=
      ne_top_of_le_ne_top hNfinite hVbound
    let lam := Real.sqrt (finiteVariationalCapacity p d.domain T d.compactSet).toReal
    have hlam : 0 ≤ lam := Real.sqrt_nonneg _
    have hroot : ENNReal.ofReal (lam ^ 2) =
        finiteVariationalCapacity p d.domain T d.compactSet := by
      dsimp [lam]
      rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hVfinite]
    have hrealBound :
        (finiteVariationalCapacity p d.domain T d.compactSet).toReal ≤ N.toReal :=
      ENNReal.toReal_mono hNfinite hVbound
    have hlamB : lam ≤ B := by
      dsimp [lam, B]
      exact (Real.sqrt_le_sqrt hrealBound).trans (le_max_right _ _)
    have htrans : lam = 0 ∨ d.compactSet ⊆ d.domain.carrier ×ˢ
        Ioo 0 (T * Real.rpow lam (2 - p.val)) := by
      by_cases hlamzero : lam = 0
      · exact Or.inl hlamzero
      · have hlampos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlamzero)
        have hpow : Real.rpow B (2 - p.val) ≤ Real.rpow lam (2 - p.val) :=
          Real.rpow_le_rpow_of_nonpos hlampos hlamB hq.le
        have hbase : d.top < T * Real.rpow B (2 - p.val) := by
          have hT₁ : T₁ ≤ T := le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))
          have hmul : T₁ * Real.rpow B (2 - p.val) ≤
              T * Real.rpow B (2 - p.val) :=
            mul_le_mul_of_nonneg_right hT₁ hfactor.le
          dsimp [T₁] at hmul ⊢
          have hcalc :
              (d.top / Real.rpow B (2 - p.val) + 1) * Real.rpow B (2 - p.val) > d.top := by
            field_simp [ne_of_gt hfactor]
            nlinarith
          exact lt_of_lt_of_le hcalc hmul
        have hupper : d.top < T * Real.rpow lam (2 - p.val) :=
          lt_of_lt_of_le hbase (mul_le_mul_of_nonneg_left hpow hTpos.le)
        refine Or.inr ?_
        intro z hz
        have hz' := d.subset hz
        change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top at hz'
        exact ⟨hz'.1, by
          rw [hbottom] at hz'
          exact ⟨hz'.2.1, lt_trans hz'.2.2 hupper⟩⟩
    exact hfixed T hTfixed hTtop lam hlam hroot htrans



/-- The finite outer estimate, with its single
dimension/exponent coefficient, holds for the datum at every sufficiently
large finite horizon. -/
theorem infinite_horizon_finite_outer_bound {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 1 < C ∧
      ∀ d : PParabolic.GeneralReference.CapacityDatum n, d.bottom = 0 → d.height = 1 →
        ∃ T₀ : ℝ, 0 < T₀ ∧
          ∀ T : ℝ, T₀ ≤ T →
            finiteVariationalCapacity p d.domain T d.compactSet ≤
              ENNReal.ofReal C * PParabolic.GeneralReference.parabolicCapacity hn p
                ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d := by
  obtain ⟨C, hC, hfinite⟩ := finiteVariationalCapacity_le_parabolicCapacity_of_compact hn p hp
  refine ⟨C, hC, ?_⟩
  intro d hbottom hheight
  exact infinite_horizon_finite_outer_bound_eventually
    hn p hp C hfinite d hbottom hheight

end PParabolic.GeneralReference

end
