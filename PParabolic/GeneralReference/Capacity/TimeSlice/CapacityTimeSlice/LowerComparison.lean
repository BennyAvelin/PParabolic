/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
import PParabolic.Analysis.Topology.ZeroExtension
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.SmoothFuture
import PParabolic.Dirichlet.Comparison.OpenSetComparison
import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! Proof-specific lower comparison for the pure time-slice potential. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter
open PParabolic.GeneralReference
open PParabolic.Internal.TierC
open PParabolic.FunctionSpaces.Evolution
open scoped Topology ENNReal ContDiff

namespace PParabolic.Internal.TierC.CapacityTimeSlice

/-- The same smooth future started at the slice time lies below every full
continuation majorant, and below the lower-regularized reduction. -/
theorem pure_zero_lower_comparison {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (T : ℝ)
    (hT : T ∈ Ioo d.bottom d.top)
    (F : Set (Space n)) (hK : d.compactSet = F ×ˢ ({T} : Set ℝ))
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ d.domain.carrier)
    (hfBounds : ∀ x, 0 ≤ f x ∧
      f x ≤ d.height * F.indicator (fun _ => (1 : ℝ)) x) :
    ∃ v : Space n × ℝ → ℝ,
      (ContinuousOn v (closure d.domain.carrier ×ˢ Icc T d.top) ∧
        IsWeakSolution p (d.domain.carrier ×ˢ Ioo T d.top) v ∧
        IsSubparabolic p (d.domain.carrier ×ˢ Ioo T d.top)
          (fun z => (v z : EReal)) ∧
        (∀ x ∈ closure d.domain.carrier, v (x, T) = f x) ∧
        (∀ x ∈ frontier d.domain.carrier, ∀ t ∈ Icc T d.top, v (x, t) = 0) ∧
        (∀ z ∈ closure d.domain.carrier ×ˢ Icc T d.top,
          0 ≤ v z ∧ v z ≤ d.height) ∧
        (∀ t : ClosedTime T d.top,
          (fun x => v (x, t.val)) =ᵐ[FunctionSpaces.spatialMeasure d.domain.carrier]
            (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T
              ⟨t.val - T, sub_nonneg.mpr t.property.1⟩
              (((hf.continuous.memLp_of_hasCompactSupport hc).restrict _).toLp f) :
                Space n → ℝ))) ∧
        (∀ w ∈ Supersolutions.Comparison.pointwiseMajorants p
            (continuation d.domain d.bottom) (compactObstacle d).function,
          ∀ z ∈ d.domain.carrier ×ˢ Ioo T d.top,
            (v z : EReal) ≤ w z) ∧
        (∀ z ∈ d.domain.carrier ×ˢ Ioo T d.top,
          (v z : EReal) ≤ Analysis.Comparison.lowerRegularization
            (continuation d.domain d.bottom)
            (Supersolutions.Comparison.pointwiseReduction p
              (continuation d.domain d.bottom) (compactObstacle d).function) z) := by
  classical
  have hfUpper : ∀ x, f x ≤ d.height := by
    intro x
    by_cases hx : x ∈ F
    · have hInd : F.indicator (fun _ : Space n => (1 : ℝ)) x = 1 := by simp [hx]
      have hle := (hfBounds x).2
      rw [hInd] at hle
      nlinarith [d.height_pos.le, hle]
    · have hInd : F.indicator (fun _ : Space n => (1 : ℝ)) x = 0 := by simp [hx]
      have hle := (hfBounds x).2
      rw [hInd] at hle
      norm_num at hle
      linarith [(hfBounds x).1, hle, d.height_pos.le]
  obtain ⟨v, hvcont, hvweak, hvsub, hvbottom, hvside, hvbounds, hvsections⟩ :=
    pure_zero_smooth_future hn p hp d.domain T d.top hT.2
      f hf hc hs d.height d.height_pos.le (fun x => (hfBounds x).1) hfUpper
  let U : Set (Space n × ℝ) := d.domain.carrier ×ˢ Ioo T d.top
  let Ω : Set (Space n × ℝ) := continuation d.domain d.bottom
  let K : Set (Space n × ℝ) := closure d.domain.carrier ×ˢ Icc T d.top
  let ψ : Space n × ℝ → ℝ := (compactObstacle d).function
  let vE : Space n × ℝ → EReal := fun z => (v z : EReal)
  let m : Space n × ℝ → EReal := PParabolic.Analysis.zeroExtensionEReal U v
  have hDopen : IsOpen d.domain.carrier := d.domain.geometry.1
  have hΩopen : IsOpen Ω := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact hDopen.prod isOpen_Ioi
  have hUopen : IsOpen U := by
    dsimp [U]
    exact hDopen.prod isOpen_Ioo
  have hUΩ : U ⊆ Ω := by
    intro z hz
    change z.1 ∈ d.domain.carrier ∧ T < z.2 ∧ z.2 < d.top at hz
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
    exact ⟨hz.1, lt_trans hT.1 hz.2.1⟩
  have hUK : U ⊆ K := by
    intro z hz
    change z.1 ∈ d.domain.carrier ∧ T < z.2 ∧ z.2 < d.top at hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hclosureU : closure U = K := by
    dsimp [U, K]
    rw [closure_prod_eq, closure_Ioo hT.2.ne]
  have hvEcont : ContinuousOn vE K :=
    continuous_coe_real_ereal.comp_continuousOn hvcont
  have hvEusc : UpperSemicontinuousOn vE K := hvEcont.upperSemicontinuousOn
  have hWfutureNonneg : ∀ z ∈ U, 0 ≤ v z := by
    intro z hz
    exact (hvbounds z (hUK hz)).1
  have hWfutureSub : IsSubparabolic p U vE := by
    dsimp [U, vE]
    exact hvsub
  have hFdomain : ∀ x ∈ F, x ∈ d.domain.carrier := by
    intro x hx
    have hcompact : (x, T) ∈ d.compactSet := by
      rw [hK]
      exact ⟨hx, rfl⟩
    exact (d.subset hcompact).1
  have hψbottom (x : Space n) : ψ (x, T) =
      d.height * F.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ F
    · simp [ψ, compactObstacle, hK, hx]
    · simp [ψ, compactObstacle, hK, hx]
  have hAllMajorants :
      ∀ w ∈ Supersolutions.Comparison.pointwiseMajorants p Ω ψ,
        ∀ z ∈ U, vE z ≤ w z := by
    intro w hw z hz
    have hWsuper : IsSuperparabolic p Ω w := hw.1
    have hWsuperU : IsSuperparabolic p U w :=
      ((PParabolic.IsSuperparabolic.translate_restrict hn p
        ((PParabolic.isWienerExponent_iff n p).mp hp)).2.2.1
          Ω U w hWsuper hUopen hUΩ)
    have hbd : ∀ ζ ∈ frontier U, ζ.2 < d.top →
        ⊥ < Filter.liminf w (𝓝[U] ζ) ∧
          Filter.limsup vE (𝓝[U] ζ) < ⊤ ∧
          Filter.limsup vE (𝓝[U] ζ) ≤ Filter.liminf w (𝓝[U] ζ) := by
      intro ζ hζ hζtop
      rcases ζ with ⟨x, t⟩
      rw [hUopen.frontier_eq] at hζ
      have hζK : (x, t) ∈ K := by
        rw [← hclosureU]
        exact hζ.1
      have hxbar : x ∈ closure d.domain.carrier := hζK.1
      have htlo : T ≤ t := hζK.2.1
      have hthi : t ≤ d.top := hζK.2.2
      have hvnonneg : (0 : EReal) ≤ vE (x, t) :=
        EReal.coe_le_coe_iff.mpr (hvbounds (x, t) hζK).1
      have hvLimsup : Filter.limsup vE (𝓝[U] (x, t)) ≤ vE (x, t) :=
        upperSemicontinuousWithinAt_iff_limsup_le.mp
          ((hvEusc (x, t) hζK).mono hUK)
      have hvFinite : Filter.limsup vE (𝓝[U] (x, t)) < ⊤ :=
        hvLimsup.trans_lt (EReal.coe_lt_top (v (x, t)))
      have hwNonneg : ∀ᶠ y in 𝓝[U] (x, t), (0 : EReal) ≤ w y := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hw.2 y (hUΩ hy)).1
      have hzeroLim : (0 : EReal) ≤ Filter.liminf w (𝓝[U] (x, t)) :=
        Filter.le_liminf_of_le (by isBoundedDefault) hwNonneg
      have hvLim : vE (x, t) ≤ Filter.liminf w (𝓝[U] (x, t)) := by
        rcases eq_or_lt_of_le htlo with htEq | htGt
        · subst t
          by_cases hxD : x ∈ d.domain.carrier
          · have hzΩ : (x, T) ∈ Ω := ⟨hxD, hT.1⟩
            have hfW : (f x : EReal) ≤ w (x, T) := by
              by_cases hxF : x ∈ F
              · have hfheight : f x ≤ d.height := hfUpper x
                have hψeq : ψ (x, T) = d.height := by simp [hψbottom, hxF]
                have hmajor := (hw.2 (x, T) hzΩ).2
                rw [hψeq] at hmajor
                exact (EReal.coe_le_coe_iff.mpr hfheight).trans hmajor
              · have hfzero : f x = 0 := by
                  have hI : F.indicator (fun _ : Space n => (1 : ℝ)) x = 0 := by simp [hxF]
                  have hle := hfBounds x |>.2
                  rw [hI] at hle
                  linarith [(hfBounds x).1]
                rw [hfzero]
                exact (hw.2 (x, T) hzΩ).1
            have hinit : v (x, T) = f x := hvbottom x hxbar
            apply le_of_forall_lt_imp_le_of_dense
            intro q hq
            have hqW : q < w (x, T) := lt_of_lt_of_le hq (by simpa [vE, hinit] using hfW)
            have hls := hw.1.1 (x, T) hzΩ q hqW
            have hevent : ∀ᶠ y in 𝓝[U] (x, T), q < w y :=
              hls.filter_mono (nhdsWithin_mono (x, T) hUΩ)
            exact Filter.le_liminf_of_le (by isBoundedDefault)
              (hevent.mono fun _ hy => hy.le)
          · have hxfront : x ∈ frontier d.domain.carrier := by
              rw [hDopen.frontier_eq]
              exact ⟨hxbar, hxD⟩
            have hfzero : f x = 0 := by
              by_contra hfx
              exact hxD (hs (subset_tsupport f hfx))
            have hvzero : v (x, T) = 0 := by rw [hvbottom x hxbar, hfzero]
            simpa [vE, hvzero] using hzeroLim
        · have hxD : x ∉ d.domain.carrier := by
            intro hx
            exact hζ.2 ⟨hx, htGt, hζtop⟩
          have hxfront : x ∈ frontier d.domain.carrier := by
            rw [hDopen.frontier_eq]
            exact ⟨hxbar, hxD⟩
          have hvzero : v (x, t) = 0 := hvside x hxfront t ⟨htlo, hthi⟩
          simpa [vE, hvzero] using hzeroLim
      have hpos : ⊥ < Filter.liminf w (𝓝[U] (x, t)) :=
        (EReal.bot_lt_coe 0).trans_le (hvnonneg.trans hvLim)
      exact ⟨hpos, hvFinite, hvLimsup.trans hvLim⟩
    have hcmp :=
      PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source
        hn p ((PParabolic.isWienerExponent_iff n p).mp hp) U hUopen
        (Bornology.IsBounded.prod d.domain.geometry.2.2.1
          (Metric.isBounded_Ioo T d.top)) w vE hWsuperU hWfutureSub d.top hbd z hz
        hz.2.2
    exact hcmp
  have hExtNonneg : ∀ z, 0 ≤ m z := by
    intro z
    change 0 ≤ PParabolic.Analysis.zeroExtensionEReal U v z
    unfold PParabolic.Analysis.zeroExtensionEReal
    by_cases hz : z ∈ U
    · simp only [if_pos hz]
      exact EReal.coe_le_coe_iff.mpr (hWfutureNonneg z hz)
    · simp only [if_neg hz]
      exact le_rfl
  have hmLsc : LowerSemicontinuous m :=
    PParabolic.Analysis.lowerSemicontinuous_zeroExtensionEReal_of_continuousOn
      U K hUopen hUK v hvcont hWfutureNonneg
  have hmOn : LowerSemicontinuousOn m Ω := hmLsc.lowerSemicontinuousOn Ω
  have hmReduction : ∀ z ∈ Ω,
      m z ≤ Supersolutions.Comparison.pointwiseReduction p Ω ψ z := by
    intro z hz
    change m z ≤ ⨅ w : Supersolutions.Comparison.pointwiseMajorants p Ω ψ, w.val z
    apply le_iInf
    intro w
    by_cases hzU : z ∈ U
    · change PParabolic.Analysis.zeroExtensionEReal U v z ≤ w.val z
      unfold PParabolic.Analysis.zeroExtensionEReal
      simp only [if_pos hzU]
      exact hAllMajorants w w.property z hzU
    · change PParabolic.Analysis.zeroExtensionEReal U v z ≤ w.val z
      unfold PParabolic.Analysis.zeroExtensionEReal
      simp only [if_neg hzU]
      exact (w.property.2 z hz).1
  have henv := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
    Ω hΩopen (Supersolutions.Comparison.pointwiseReduction p Ω ψ)
  have hmEnvelope : ∀ z ∈ Ω,
      m z ≤ Analysis.Comparison.lowerRegularization Ω
        (Supersolutions.Comparison.pointwiseReduction p Ω ψ) z :=
    henv.2.2 m hmOn hmReduction
  refine ⟨v, ⟨hvcont, hvweak, hvsub, hvbottom, hvside, hvbounds, hvsections⟩,
    ?_, ?_⟩
  · exact hAllMajorants
  · intro z hz
    have hzU : z ∈ U := by simpa [U] using hz
    have hzΩ : z ∈ Ω := hUΩ hz
    have hmz := hmEnvelope z hzΩ
    have hmeq : m z = vE z := by
      simp [m, PParabolic.Analysis.zeroExtensionEReal, hzU, vE]
    rw [hmeq] at hmz
    simpa [Ω, ψ] using hmz

end PParabolic.Internal.TierC.CapacityTimeSlice
