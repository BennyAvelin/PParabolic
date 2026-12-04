/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.Supersolutions.Classes

import PParabolic.Supersolutions.Comparison.TimePasting
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolicLsc
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.PoissonConstruction
import PParabolic.Supersolutions.Comparison.Locality

/-! Proof-specific canonical representative for capacity added-time-slice pasting. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

/-- Identify the canonical representative of the weak paste with the literal
old-value/future-representative paste, including its seam and initial profile. -/
theorem canonical_glue_representative {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T a : ℝ}
    (hbT : b < T)
    (v Vg q : PParabolic.Space n × ℝ → ℝ)
    (hv : ContinuousOn v (D.carrier ×ˢ Set.Ioi b))
    (hvb : ∀ z ∈ D.carrier ×ˢ Set.Ioi b, 0 ≤ v z ∧ v z ≤ a)
    (hq : PParabolic.IsPParabolic p (D.carrier ×ˢ Set.Ioi T) q)
    (hqV : q =ᵐ[volume.restrict (D.carrier ×ˢ Set.Ioi T)] Vg)
    (hgb : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Set.Ioi T),
      0 ≤ Vg z ∧ Vg z ≤ a)
    (horder : ∀ c : ℝ, T < c →
      ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Set.Ioo T c), v z ≤ Vg z)
    (hw : ∀ c : ℝ, T < c →
      PParabolic.IsWeakSupersolution p (D.carrier ×ˢ Set.Ioo b c)
        (fun z => if T < z.2 then Vg z else v z))
    (hzero : PParabolic.GeneralReference.HasZeroReferenceValues p D b
      (fun z => if T < z.2 then Vg z else v z)) :
    let W : PParabolic.Space n × ℝ → ℝ :=
      fun z => if T < z.2 then Vg z else v z
    let Ureal : PParabolic.Space n × ℝ → ℝ :=
      fun z => if T < z.2 then q z else v z
    PParabolic.IsSuperparabolic p (D.carrier ×ˢ Set.Ioi b)
        (fun z => (Ureal z : EReal)) ∧
      Ureal =ᵐ[volume.restrict (D.carrier ×ˢ Set.Ioi b)] W ∧
      PParabolic.GeneralReference.HasZeroReferenceValues p D b Ureal ∧
      (∀ z ∈ D.carrier ×ˢ Set.Ioi b,
        0 ≤ v z ∧ v z ≤ Ureal z ∧ Ureal z ≤ a) ∧
      ∀ c (_hc : T < c) (z : D.carrier ×ˢ Set.Ioo b c),
        (Ureal z.val : EReal) = PParabolic.essLiminf
          (D.carrier ×ˢ Set.Ioo b c) W z := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioi b
  let A : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioi T
  let W : PParabolic.Space n × ℝ → ℝ := fun z => if T < z.2 then Vg z else v z
  let Ureal : PParabolic.Space n × ℝ → ℝ := fun z => if T < z.2 then q z else v z
  have hΩopen : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  have hAopen : IsOpen A := D.geometry.1.prod isOpen_Ioi
  have hAΩ : A ⊆ Ω := by
    rintro ⟨x,t⟩ ⟨hx, hTt⟩
    exact ⟨hx, hbT.trans hTt⟩
  have hAmeas : MeasurableSet A := hAopen.measurableSet
  have hqVcond : ∀ᵐ z ∂volume.restrict Ω, z ∈ A → q z = Vg z := by
    have hrestrict : (volume.restrict Ω).restrict A = volume.restrict A := by
      rw [Measure.restrict_restrict hAmeas]
      congr 1
      exact Set.inter_eq_left.mpr hAΩ
    exact (ae_restrict_iff' hAmeas).mp (hrestrict.symm ▸ hqV)
  have hAE : Ureal =ᵐ[volume.restrict Ω] W := by
    filter_upwards [hqVcond, ae_restrict_mem hΩopen.measurableSet] with z hz hzΩ
    by_cases hzt : T < z.2
    · have hzA : z ∈ A := ⟨hzΩ.1, hzt⟩
      simpa [Ureal, W, hzt] using hz hzA
    · simp [Ureal, W, hzt]

  have hqBoundsAE : ∀ᵐ z ∂volume.restrict A,
      0 ≤ q z ∧ q z ≤ a := by
    filter_upwards [hqV, hgb] with z hqz hgz
    rw [hqz]
    exact hgz
  have hqBounds : ∀ z ∈ A, 0 ≤ q z ∧ q z ≤ a := by
    have hqloAE : (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) ≤ᵐ[
        volume.restrict A] q := hqBoundsAE.mono fun _ hz => hz.1
    have hqhiAE : q ≤ᵐ[volume.restrict A] fun _ => a :=
      hqBoundsAE.mono fun _ hz => hz.2
    have hlo := PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime A hAopen
      (fun _ => (0 : ℝ)) q continuousOn_const hq.1 hqloAE
    have hhi := PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime A hAopen
      q (fun _ => a) hq.1 continuousOn_const hqhiAE
    intro z hz
    exact ⟨hlo z hz, hhi z hz⟩

  have hvqOn : ∀ z ∈ A, v z ≤ q z := by
    intro z hz
    let c := z.2 + 1
    have hc : T < c := by
      dsimp [c]
      exact lt_add_of_lt_of_pos hz.2 zero_lt_one
    have hcz : z.2 < c := by dsimp [c]; linarith
    let Ac : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo T c
    have hAcA : Ac ⊆ A := by
      rintro ⟨x,t⟩ ⟨hx, hTt, _⟩
      exact ⟨hx, hTt⟩
    have hqVAc : q =ᵐ[volume.restrict Ac] Vg :=
      ae_mono (Measure.restrict_mono hAcA le_rfl) hqV
    have hvqAE : v ≤ᵐ[volume.restrict Ac] q := by
      filter_upwards [horder c hc, hqVAc] with y hVy hqVy
      exact hVy.trans (hqVy.symm.le)
    have hAcOpen : IsOpen Ac := D.geometry.1.prod isOpen_Ioo
    have hvAc : ContinuousOn v Ac := hv.mono (by
      rintro ⟨x,t⟩ ⟨hx, hTt, htc⟩
      exact ⟨hx, hbT.trans hTt⟩)
    have hqAc : ContinuousOn q Ac := hq.1.mono hAcA
    exact PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spacetime Ac hAcOpen v q
      hvAc hqAc hvqAE z ⟨hz.1, hz.2, hcz⟩

  have hbounds : ∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ Ureal z ∧ Ureal z ≤ a := by
    intro z hz
    have hvz := hvb z hz
    by_cases hzt : T < z.2
    · have hqz := hqBounds z ⟨hz.1, hzt⟩
      have hvqz := hvqOn z ⟨hz.1, hzt⟩
      simpa [Ureal, hzt] using ⟨hvz.1, hvqz, hqz.2⟩
    · simp only [Ureal, if_neg hzt]
      exact ⟨hvz.1, le_rfl, hvz.2⟩

  have hWnonneg : ∀ (c : ℝ) (hc : T < c),
      ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Set.Ioo b c), 0 ≤ W z := by
    intro c hc
    let Bc : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b c
    let Fc : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo T c
    have hFΩ : Fc ⊆ A := by
      rintro ⟨x,t⟩ ⟨hx, hTt, _⟩
      exact ⟨hx, hTt⟩
    have hFcBc : Fc ⊆ Bc := by
      rintro ⟨x,t⟩ ⟨hx, hTt, htc⟩
      exact ⟨hx, hbT.trans hTt, htc⟩
    have hgbc : ∀ᵐ z ∂volume.restrict Fc, 0 ≤ Vg z := by
      filter_upwards [ae_mono (Measure.restrict_mono hFΩ le_rfl) hgb] with z hz
      exact hz.1
    have hfuture : ∀ᵐ z ∂volume.restrict Bc, z ∈ Fc → 0 ≤ Vg z := by
      have hrestr : (volume.restrict Bc).restrict Fc = volume.restrict Fc := by
        rw [Measure.restrict_restrict (D.geometry.1.prod isOpen_Ioo).measurableSet]
        congr 1
        exact Set.inter_eq_left.mpr hFcBc
      exact (ae_restrict_iff' (D.geometry.1.prod isOpen_Ioo).measurableSet).mp
        (hrestr.symm ▸ hgbc)
    have hBcmeas : MeasurableSet Bc := (D.geometry.1.prod isOpen_Ioo).measurableSet
    filter_upwards [hfuture, ae_restrict_mem hBcmeas] with z hzF hzB
    by_cases hzt : T < z.2
    · have hzFc : z ∈ Fc := ⟨hzB.1, hzt, hzB.2.2⟩
      simpa [W, hzt] using hzF hzFc
    · have hzΩ : z ∈ Ω := ⟨hzB.1, hzB.2.1⟩
      simpa [W, hzt] using (hvb z hzΩ).1

  have hcanonicalOn : ∀ c (hc : T < c),
      ∀ z : D.carrier ×ˢ Set.Ioo b c,
        (PParabolic.essLiminf (D.carrier ×ˢ Set.Ioo b c) W z : EReal) =
          (Ureal z.val : EReal) := by
    intro c hc z
    rcases z with ⟨z,hz⟩
    rcases z with ⟨x,t⟩
    let Bc : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b c
    let Fc : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo T c
    have hBcopen : IsOpen Bc := D.geometry.1.prod isOpen_Ioo
    have hFcopen : IsOpen Fc := D.geometry.1.prod isOpen_Ioo
    have hvBc : ContinuousOn v Bc := hv.mono (by
      rintro ⟨x,t⟩ ⟨hx, hbt, htc⟩
      exact ⟨hx, hbt⟩)
    have hzB : (x,t) ∈ Bc := hz
    change PParabolic.essLiminf Bc W ⟨(x,t), hzB⟩ = (Ureal (x,t) : EReal)
    by_cases hzt : t < T
    · have hpast := PParabolic.Supersolutions.Comparison.essLiminf_paste_before_seam
        D.carrier D.geometry.1 (b := b) (T := T) (c := c)
        v Vg hvBc x t hzB hzt
      rw [hpast]
      simp [Ureal, not_lt_of_ge (le_of_lt hzt)]
    · by_cases htz : T < t
      · have hzF : (x,t) ∈ Fc := ⟨hzB.1, htz, hzB.2.2⟩
        have hFsubset : Fc ⊆ Bc := by
          rintro ⟨y,s⟩ ⟨hy, hTs, hsc⟩
          exact ⟨hy, hbT.trans hTs, hsc⟩
        have hFcA : Fc ⊆ A := by
          rintro ⟨y,s⟩ ⟨hy, hTs, hsc⟩
          exact ⟨hy, hTs⟩
        have hqVFc : q =ᵐ[volume.restrict Fc] Vg :=
          ae_mono (Measure.restrict_mono (by
            rintro ⟨y,s⟩ ⟨hy, hTs, hsc⟩
            exact ⟨hy, hTs⟩) le_rfl) hqV
        have hWqFc : W =ᵐ[volume.restrict Fc] q := by
          filter_upwards [hqVFc, ae_restrict_mem hFcopen.measurableSet] with y hy hyF
          have hyt : T < y.2 := hyF.2.1
          change (if T < y.2 then Vg y else v y) = q y
          rw [if_pos hyt, hy]
        have hlocal := PParabolic.Supersolutions.Comparison.essLiminf_restrict_open
          Bc Fc hFcopen hFsubset W (x,t) hzF hzB
        have hcongr :=
          PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae
            Fc hWqFc ⟨(x,t), hzF⟩
        have hqCont : ContinuousAt q (x,t) :=
          (hq.1 (x,t) (hFcA hzF)).continuousAt
            (hAopen.mem_nhds (hFcA hzF))
        have hcont :=
          PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
            Fc hFcopen q ⟨(x,t), hzF⟩ hqCont
        calc
          PParabolic.essLiminf Bc W ⟨(x,t), hzB⟩ =
              PParabolic.essLiminf Fc W ⟨(x,t), hzF⟩ := hlocal.1.symm
          _ = PParabolic.essLiminf Fc q ⟨(x,t), hzF⟩ := hcongr
          _ = (q (x,t) : EReal) := hcont
          _ = (Ureal (x,t) : EReal) := by simp [Ureal, htz]
      · have htime : t = T := le_antisymm (le_of_not_gt htz) (le_of_not_gt hzt)
        subst t
        have hseam := PParabolic.Supersolutions.Comparison.essLiminf_paste_at_seam
          D.carrier D.geometry.1 (b := b) (T := T) (c := c) hbT hc
          v Vg hvBc (horder c hc) x hzB.1
        simpa [W, Ureal, Bc] using hseam

  have hsuperLocal : ∀ c (hc : T < c),
      PParabolic.IsSuperparabolic p (D.carrier ×ˢ Set.Ioo b c)
        (fun z => (Ureal z : EReal)) := by
    intro c hc
    let Bc : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b c
    let Fc : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo T c
    have hBcopen : IsOpen Bc := D.geometry.1.prod isOpen_Ioo
    have hWnonnegc := hWnonneg c hc
    have hlower : ∀ y ∈ Bc,
        ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 y ∧
          ∃ m : ℝ, ∀ᵐ y' ∂(volume.restrict Bc).restrict V, m ≤ W y' := by
      intro y hy
      refine ⟨Bc, hBcopen.mem_nhds hy, 0, ?_⟩
      have hself : (volume.restrict Bc).restrict Bc = volume.restrict Bc := by
        rw [Measure.restrict_restrict hBcopen.measurableSet]
        simp
      rw [hself]
      filter_upwards [hWnonnegc] with y' hy'
      exact hy'
    obtain ⟨u, huRep, huSuper⟩ :=
      PParabolic.Supersolutions.Internal.Comparison.weak_to_superparabolic_lsc_source
        hn p Bc hBcopen W (hw c hc) hlower
    have hEqOn : ∀ z ∈ Bc, u z = (Ureal z : EReal) := by
      intro z hz
      have hcanon := hcanonicalOn c hc ⟨z, hz⟩
      exact (huRep ⟨z,hz⟩).trans hcanon
    exact PParabolic.IsSuperparabolic.of_eq_on huSuper hEqOn

  have hsuper : PParabolic.IsSuperparabolic p Ω (fun z => (Ureal z : EReal)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      let c := max T z.2 + 1
      have hc : T < c := by
        dsimp [c]
        exact lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
      have hzc : z.2 < c := by
        dsimp [c]
        exact lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
      let Bc : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b c
      have hzBc : z ∈ Bc := ⟨hz.1, hz.2, hzc⟩
      have hBcopen : IsOpen Bc := D.geometry.1.prod isOpen_Ioo
      have hBcΩ : Bc ⊆ Ω := by
        rintro ⟨x,t⟩ ⟨hx, hbt, htc⟩
        exact ⟨hx, hbt⟩
      have hlocal := (hsuperLocal c hc).1 z hzBc
      change LowerSemicontinuousWithinAt
        (fun y => (Ureal y : EReal)) (D.carrier ×ˢ Set.Ioo b c) z at hlocal
      change LowerSemicontinuousWithinAt
        (fun y => (Ureal y : EReal)) (D.carrier ×ˢ Set.Ioi b) z
      have hBcN : 𝓝[D.carrier ×ˢ Set.Ioo b c] z = 𝓝 z := by
        have hOpen : IsOpen (D.carrier ×ˢ Set.Ioo b c) := D.geometry.1.prod isOpen_Ioo
        exact nhdsWithin_eq_nhds.2 (hOpen.mem_nhds hzBc)
      have hAt : LowerSemicontinuousAt (fun y => (Ureal y : EReal)) z := by
        simpa only [LowerSemicontinuousWithinAt, SemicontinuousWithinAt,
          LowerSemicontinuousAt, SemicontinuousAt, hBcN] using hlocal
      exact hAt.semicontinuousWithinAt (D.carrier ×ˢ Set.Ioi b)
    · intro z hz
      let c := max T z.2 + 1
      have hc : T < c := by
        dsimp [c]
        exact lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
      have hzc : z.2 < c := by
        dsimp [c]
        exact lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
      exact (hsuperLocal c hc).2.1 z ⟨hz.1, hz.2, hzc⟩
    · intro z hz
      let c := max T z.2 + 1
      have hc : T < c := by
        dsimp [c]
        exact lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
      have hzc : z.2 < c := by
        dsimp [c]
        exact lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
      have hBcΩ : D.carrier ×ˢ Set.Ioo b c ⊆ Ω := by
        rintro ⟨x,t⟩ ⟨hx, hbt, htc⟩
        exact ⟨hx, hbt⟩
      have hfiniteSub :
          {y | y ∈ D.carrier ×ˢ Set.Ioo b c ∧ (Ureal y : EReal) ≠ ⊤} ⊆
            {y | y ∈ Ω ∧ (Ureal y : EReal) ≠ ⊤} := by
        intro y hy
        exact ⟨hBcΩ hy.1, hy.2⟩
      have hclosureSub :
          closure {y | y ∈ D.carrier ×ˢ Set.Ioo b c ∧ (Ureal y : EReal) ≠ ⊤} ⊆
            closure {y | y ∈ Ω ∧ (Ureal y : EReal) ≠ ⊤} := closure_mono hfiniteSub
      have hlocalDense : z ∈
          closure {y | y ∈ D.carrier ×ˢ Set.Ioo b c ∧ (Ureal y : EReal) ≠ ⊤} :=
        (hsuperLocal c hc).2.2.1 ⟨hz.1, hz.2, hzc⟩
      exact hclosureSub hlocalDense
    · intro xlo xhi s t hxlo hst hcl H hHcont hHpara hbd z hz
      let Q : Set (PParabolic.Space n × ℝ) :=
        PParabolic.Analysis.Comparison.comparisonBox xlo xhi s t
      let C := max t T + 1
      have hCt : t < C := by
        dsimp [C]
        exact lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
      have hTC : T < C := by
        dsimp [C]
        exact lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
      let BC : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioo b C
      have hclosureBC : closure Q ⊆ BC := by
        intro y hy
        have hyΩ : y ∈ Ω := hcl hy
        have hybox := hy
        rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure xlo xhi hst] at hybox
        refine ⟨hyΩ.1, hyΩ.2, ?_⟩
        have hyt : y.2 ≤ t := hybox.2.2
        dsimp [C]
        exact lt_of_le_of_lt hyt hCt
      have hbdLocal : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary
          xlo xhi s t, (H y : EReal) ≤ (Ureal y : EReal) := by
        intro y hy
        exact hbd y hy
      exact (hsuperLocal C hTC).2.2.2 xlo xhi s t hxlo hst
        hclosureBC H hHcont hHpara hbdLocal z hz

  have hzeroU : PParabolic.GeneralReference.HasZeroReferenceValues p D b Ureal :=
    PParabolic.GeneralReference.HasZeroReferenceValues.congr_ae p D b W Ureal hzero hAE.symm

  refine ⟨hsuper, hAE, hzeroU, hbounds, ?_⟩
  intro c hc z
  have hcanon := hcanonicalOn c hc z
  exact hcanon.symm


end PParabolic.Internal.TierC.CapacityAddedTimeSlice
