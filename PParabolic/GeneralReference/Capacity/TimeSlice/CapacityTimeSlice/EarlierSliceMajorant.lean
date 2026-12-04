/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Supersolutions.Comparison.TranslationRestriction
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.ContractionCoherence
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.BallIndicatorApproximation
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.SmoothFuture
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.ZeroPastPasting
public import PParabolic.GeneralReference.CompactObstacle
import PParabolic.Perron.Comparison.ConstantFutureExtensionTheorem
import PParabolic.Supersolutions.ConstantFutureExtension

/-! Proof-specific estimates for constructing a pure-zero time-slice majorant. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Filter Set
open PParabolic.GeneralReference
open PParabolic.Internal.TierC
open scoped Topology ContDiff

namespace PParabolic.Internal.TierC.CapacityTimeSlice

private noncomputable def pureZeroPastValue {n : ℕ} (T : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : EReal :=
  ((if T < z.2 then v z else 0 : ℝ) : EReal)

private noncomputable def pureZeroTailValue {n : ℕ} (T c M : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : EReal :=
  if z.2 ≤ T then 0 else if z.2 ≤ c then (v z : EReal) else (M : EReal)

private theorem pure_zero_tail_superparabolic_window {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : ReferenceDomain n) (b T c M R : ℝ) (hbc : b < T) (hTc : T < c)
    (hM : 0 ≤ M) (hcR : c < R) (v : PParabolic.Space n × ℝ → ℝ)
    (hvcont : ContinuousOn v (closure D.carrier ×ˢ Icc T c))
    (hvbound : ∀ z ∈ closure D.carrier ×ˢ Icc T c, 0 ≤ v z ∧ v z ≤ M)
    (hglue : PParabolic.IsSuperparabolic p (D.carrier ×ˢ Ioo b c)
      (pureZeroPastValue T v)) :
    PParabolic.IsSuperparabolic p (D.carrier ×ˢ Ioo b R)
      (pureZeroTailValue T c M v) := by
  classical
  let Θ : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo (b - c) (R - c)
  let N := PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ
  let uShift : PParabolic.Space n × ℝ → EReal := fun z =>
    pureZeroPastValue T v (z.1, c + z.2)
  let uNeg : PParabolic.Space n × ℝ → EReal := fun z => -uShift z
  let cfe : PParabolic.Space n × ℝ → EReal :=
    PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ uNeg (-M)
  let originalTail : PParabolic.Space n × ℝ → EReal := fun z => -cfe (z.1, -c + z.2)
  let U₀ : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo (b - c) 0
  have hΘopen : IsOpen Θ := D.geometry.1.prod isOpen_Ioo
  have hN : N = U₀ := by
    ext z
    simp only [N, PParabolic.Supersolutions.Internal.Comparison.negativeTimePart,
      Θ, U₀, mem_inter_iff, mem_prod, mem_Ioo, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, hlo, _hhi⟩, ht⟩
      exact ⟨hx, hlo, ht⟩
    · rintro ⟨hx, hlo, ht⟩
      refine ⟨⟨hx, hlo, ?_⟩, ht⟩
      linarith [hcR, ht]
  have hpre : (fun z : PParabolic.Space n × ℝ => (z.1, c + z.2)) ⁻¹'
      (D.carrier ×ˢ Ioo b c) = U₀ := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Ioo, U₀]
    constructor
    · rintro ⟨hx, hb', hc'⟩
      exact ⟨hx, by linarith, by linarith⟩
    · rintro ⟨hx, hb', hc'⟩
      exact ⟨hx, by linarith, by linarith⟩
  have hTC1 := PParabolic.IsSuperparabolic.translate_restrict hn p hp
  have hshift₀ := (hTC1.2.1 (D.carrier ×ˢ Ioo b c)
    (D.geometry.1.prod isOpen_Ioo) c (pureZeroPastValue T v)).mp hglue
  have hshift : PParabolic.IsSuperparabolic p U₀ uShift := by
    rw [hpre] at hshift₀
    exact hshift₀
  have hsub : PParabolic.IsSubparabolic p N uNeg := by
    rw [hN]
    exact (PParabolic.isSuperparabolic_iff_isSubparabolic_neg p U₀ uShift).mp hshift
  have hbounds : ∀ z ∈ N, (-M : EReal) ≤ uNeg z ∧ uNeg z ≤ (0 : EReal) := by
    intro z hz
    have hz0 : z ∈ U₀ := by rwa [← hN]
    rcases hz0 with ⟨hx, hlo, ht⟩
    have htime : b < c + z.2 ∧ c + z.2 < c := by constructor <;> linarith
    have hreal : 0 ≤ (if T < c + z.2 then v (z.1, c + z.2) else 0 : ℝ) ∧
        (if T < c + z.2 then v (z.1, c + z.2) else 0 : ℝ) ≤ M := by
      by_cases hT : T < c + z.2
      · have hzv : (z.1, c + z.2) ∈ closure D.carrier ×ˢ Icc T c :=
          ⟨subset_closure hx, hT.le, htime.2.le⟩
        simpa only [if_pos hT] using hvbound (z.1, c + z.2) hzv
      · simpa only [if_neg hT] using And.intro (le_rfl : (0 : ℝ) ≤ 0) hM
    constructor
    · change ((-M : ℝ) : EReal) ≤ -((if T < c + z.2 then v (z.1, c + z.2) else 0 : ℝ) : EReal)
      simpa only [← EReal.coe_neg] using
        EReal.coe_le_coe_iff.mpr (neg_le_neg hreal.2)
    · change -((if T < c + z.2 then v (z.1, c + z.2) else 0 : ℝ) : EReal) ≤ (0 : EReal)
      simpa only [← EReal.coe_neg, EReal.coe_zero] using
        EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr hreal.1)
  have hΘbounded : Bornology.IsBounded Θ :=
    D.geometry.2.2.1.prod (Metric.isBounded_Ioo _ _)
  have hext := PParabolic.Perron.Internal.Comparison.constant_future_extension_source
    hn p hp Θ hΘopen hΘbounded uNeg (-M) 0 hsub hbounds
  have hsuperΘ : PParabolic.IsSuperparabolic p Θ (fun z => -cfe z) := by
    apply (PParabolic.isSuperparabolic_iff_isSubparabolic_neg p Θ (fun z => -cfe z)).2
    simpa [cfe] using hext.1
  have hpreBack : (fun z : PParabolic.Space n × ℝ => (z.1, -c + z.2)) ⁻¹' Θ =
      D.carrier ×ˢ Ioo b R := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Ioo, Θ]
    constructor
    · rintro ⟨hx, hb', hR'⟩
      exact ⟨hx, by linarith, by linarith⟩
    · rintro ⟨hx, hb', hR'⟩
      exact ⟨hx, by linarith, by linarith⟩
  have hsuper₀ := (hTC1.2.1 Θ hΘopen (-c) (fun z => -cfe z)).mp hsuperΘ
  have hsuper₁ : PParabolic.IsSuperparabolic p (D.carrier ×ˢ Ioo b R) originalTail := by
    rw [hpreBack] at hsuper₀
    exact hsuper₀
  have hterminal (x : PParabolic.Space n) (hx : x ∈ D.carrier) :
      cfe (x, 0) = ((-v (x,c) : ℝ) : EReal) := by
    have hxS : (x,c) ∈ closure D.carrier ×ˢ Icc T c :=
      ⟨subset_closure hx, hTc.le, le_rfl⟩
    have hzero : (x,0) ∈ Θ := by
      dsimp [Θ]
      exact ⟨hx, by linarith [hbc, hTc], by linarith [hcR]⟩
    have hjoin := PParabolic.Supersolutions.Internal.Comparison.constant_future_extension_joining_and_boundary
      p Θ hΘopen hΘbounded uNeg (-M) 0 hsub hbounds
    have hNne : (𝓝[N] (x,0)).NeBot := (hjoin.1 (x,0) hzero rfl).1
    let Vset : Set (PParabolic.Space n × ℝ) := {y | T - c < y.2}
    have hVopen : IsOpen Vset := isOpen_lt continuous_const continuous_snd
    have hVmem : (x,0) ∈ Vset := by simp [Vset]; linarith [hTc]
    have hfilter : 𝓝[N] (x,0) = 𝓝[N ∩ Vset] (x,0) :=
      nhdsWithin_restrict' N (hVopen.mem_nhds hVmem)
    have hmaps (y : PParabolic.Space n × ℝ) (hy : y ∈ N ∩ Vset) :
        (y.1, c + y.2) ∈ closure D.carrier ×ˢ Icc T c := by
      have hyN : y ∈ U₀ := by
        rw [← hN]
        exact hy.1
      have hty : T - c < y.2 := hy.2
      rcases hyN with ⟨hyD, hylo, hyhi⟩
      exact ⟨subset_closure hyD, by linarith, by linarith⟩
    have hmapC : ContinuousAt (fun y : PParabolic.Space n × ℝ => (y.1, c + y.2)) (x,0) := by
      fun_prop
    have hvwithin : ContinuousWithinAt v (closure D.carrier ×ˢ Icc T c) (x,c) :=
      hvcont (x,c) hxS
    have hmapWithin : ContinuousWithinAt
        (fun y : PParabolic.Space n × ℝ => (y.1,c + y.2))
        (N ∩ Vset) (x,0) := hmapC.continuousWithinAt
    have hmapTendsto : Tendsto (fun y : PParabolic.Space n × ℝ => (y.1,c + y.2))
        (𝓝[N ∩ Vset] (x,0))
        (𝓝[closure D.carrier ×ˢ Icc T c] (x,c)) := by
      simpa using hmapWithin.tendsto_nhdsWithin hmaps
    have hcomp₀ : Tendsto (fun y : PParabolic.Space n × ℝ => v (y.1,c + y.2))
        (𝓝[N ∩ Vset] (x,0)) (𝓝 (v (x,c))) :=
      hvwithin.tendsto.comp hmapTendsto
    have hcomp : Tendsto (fun y : PParabolic.Space n × ℝ => v (y.1,c + y.2))
        (𝓝[N] (x,0)) (𝓝 (v (x,c))) := by
      rw [hfilter]
      exact hcomp₀
    have hcompE : Tendsto (fun y : PParabolic.Space n × ℝ =>
        ((-v (y.1,c + y.2) : ℝ) : EReal))
        (𝓝[N] (x,0)) (𝓝 ((-v (x,c) : ℝ) : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hcomp.neg
    have hEq : ∀ᶠ y in 𝓝[N] (x,0),
        uNeg y = ((-v (y.1,c + y.2) : ℝ) : EReal) := by
      have htime : ∀ᶠ y in 𝓝[N] (x,0), T - c < y.2 := by
        have hev : ∀ᶠ y in 𝓝 (x,0), y ∈ Vset :=
          hVopen.mem_nhds hVmem
        filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with y hy
        exact hy
      filter_upwards [htime] with y hty
      have hT : T < c + y.2 := by linarith
      simp [uNeg, uShift, pureZeroPastValue, hT]
    have hTendsto : Tendsto uNeg (𝓝[N] (x,0))
        (𝓝 ((-v (x,c) : ℝ) : EReal)) :=
      hcompE.congr' (hEq.mono fun _ h => h.symm)
    have hlim : Filter.limsup uNeg (𝓝[N] (x,0)) = ((-v (x,c) : ℝ) : EReal) := by
      let _inst : (𝓝[N] (x,0)).NeBot := hNne
      exact hTendsto.limsup_eq
    change PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension
      Θ uNeg (-M) (x,0) = ((-v (x,c) : ℝ) : EReal)
    rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension,
      if_neg (by norm_num), if_pos (by norm_num)]
    exact hlim
  have hEq : EqOn originalTail (pureZeroTailValue T c M v) (D.carrier ×ˢ Ioo b R) := by
    rintro ⟨x,t⟩ hz
    by_cases htc : t < c
    · have hshiftlt : -c + t < 0 := by linarith
      have htime : c + (-c + t) = t := by ring
      by_cases hT : t ≤ T
      · change -cfe (x, -c + t) = pureZeroTailValue T c M v (x,t)
        simp [cfe, PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension,
          hshiftlt, uNeg, uShift, htime, pureZeroTailValue,
          pureZeroPastValue, hT]
      · have hTt : T < t := lt_of_not_ge hT
        change -cfe (x, -c + t) = pureZeroTailValue T c M v (x,t)
        rw [pureZeroTailValue, if_neg (not_le_of_gt hTt),
          if_pos htc.le]
        simp [cfe, PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension,
          hshiftlt, uNeg, uShift, htime, pureZeroPastValue, hTt]
    · by_cases htcEq : t = c
      · subst t
        have hx : x ∈ D.carrier := hz.1
        change -cfe (x, -c + c) = pureZeroTailValue T c M v (x,c)
        have htime : -c + c = 0 := by ring
        rw [htime, hterminal x hx]
        simp [pureZeroTailValue, hTc]
      · have htc' : c < t := lt_of_le_of_ne (le_of_not_gt htc) (Ne.symm htcEq)
        have hshiftgt : 0 < -c + t := by linarith
        change -cfe (x, -c + t) = pureZeroTailValue T c M v (x,t)
        change -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension
          Θ uNeg (-M) (x, -c + t) = pureZeroTailValue T c M v (x,t)
        rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension,
          if_neg (not_lt_of_gt hshiftgt), if_neg (ne_of_gt hshiftgt)]
        have hTt : T < t := lt_trans hTc htc'
        simp [pureZeroTailValue, not_le_of_gt hTt, not_le_of_gt htc']
  exact PParabolic.IsSuperparabolic.congr_on hsuper₁ hEq

private theorem pure_zero_tail_superparabolic_of_windows {n : ℕ}
    (p : PParabolic.Exponent) (D : ReferenceDomain n) (btime c : ℝ)
    (W : PParabolic.Space n × ℝ → EReal)
    (hlocal : ∀ R, c < R → PParabolic.IsSuperparabolic p
      (D.carrier ×ˢ Ioo btime R) W) :
    PParabolic.IsSuperparabolic p (D.carrier ×ˢ Ioi btime) W := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi btime
  have hΩopen : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz a ha
    let R := max (c + 1) (z.2 + 1)
    have hcR : c < R := lt_max_of_lt_left (by linarith)
    have hzR : z ∈ D.carrier ×ˢ Ioo btime R :=
      ⟨hz.1, hz.2, lt_max_of_lt_right (by linarith)⟩
    let Ulocal : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo btime R
    have hRopen : IsOpen Ulocal := D.geometry.1.prod isOpen_Ioo
    have hlsc : LowerSemicontinuousWithinAt W Ulocal z := (hlocal R hcR).1 z hzR
    have hfilter : 𝓝[Ulocal] z = 𝓝[Ω] z := by
      rw [hRopen.nhdsWithin_eq hzR, hΩopen.nhdsWithin_eq hz]
    change ∀ᶠ y in 𝓝[Ω] z, W y > a
    have hlt : W z > a := ha
    have hlocal' : ∀ᶠ y in 𝓝[Ulocal] z, W y > a := hlsc a hlt
    rw [hfilter] at hlocal'
    exact hlocal'
  · intro z hz
    let R := max (c + 1) (z.2 + 1)
    have hcR : c < R := lt_max_of_lt_left (by linarith)
    exact (hlocal R hcR).2.1 z ⟨hz.1, hz.2, lt_max_of_lt_right (by linarith)⟩
  · intro z hz
    let R := max (c + 1) (z.2 + 1)
    have hcR : c < R := lt_max_of_lt_left (by linarith)
    have hzR : z ∈ D.carrier ×ˢ Ioo btime R :=
      ⟨hz.1, hz.2, lt_max_of_lt_right (by linarith)⟩
    have hsubset : {y | y ∈ D.carrier ×ˢ Ioo btime R ∧ W y ≠ ⊤} ⊆
        {y | y ∈ Ω ∧ W y ≠ ⊤} := by
      rintro y ⟨hy, hfin⟩
      exact ⟨⟨hy.1, hy.2.1⟩, hfin⟩
    exact closure_mono hsubset ((hlocal R hcR).2.2.1 hzR)
  · intro a b s t hab hst hcl h hc hp hbnd z hz
    let R := max (c + 1) (t + 1)
    have hcR : c < R := lt_max_of_lt_left (by linarith)
    have hboxR : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆
        D.carrier ×ˢ Ioo btime R := by
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
      rintro y ⟨hyx, ⟨hys, hyt⟩⟩
      have hybox : y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
        rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
        exact ⟨hyx, ⟨hys, hyt⟩⟩
      have hyΩ := hcl hybox
      have htR : t < R := lt_max_of_lt_right (by linarith)
      exact ⟨hyΩ.1, ⟨hyΩ.2, lt_of_le_of_lt hyt htR⟩⟩
    exact (hlocal R hcR).2.2.2 a b s t hab hst hboxR h hc hp hbnd z hz

/-- For the selected smooth cutoff and its same future and past glue, construct a
pointwise majorant on the full continuation with the translated closed terminal
value. -/

theorem pure_zero_earlier_majorant {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : IsWienerExponent n p)
    (Q : GeneralReference.ReferenceCylinder n) (a : ℝ) (ha : 0 < a) (T : ℝ)
    (hT : T ∈ Ioo Q.bottom Q.top) (x0 : PParabolic.Space n) (ρ : ℝ)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ ⊆ Q.domain.carrier)
    (j : ℕ) (f : PParabolic.Space n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Q.domain.carrier)
    (hfBounds : ∀ x, 0 ≤ f x ∧ f x ≤ a + 1 / ((j : ℝ) + 1))
    (hfPlateau : ∀ x ∈ HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ,
      f x = a + 1 / ((j : ℝ) + 1))
    (v : PParabolic.Space n × ℝ → ℝ)
    (hfuture :
      ContinuousOn v (closure Q.domain.carrier ×ˢ Icc T Q.top) ∧
      PParabolic.IsWeakSolution p (Q.domain.carrier ×ˢ Ioo T Q.top) v ∧
      PParabolic.IsSubparabolic p (Q.domain.carrier ×ˢ Ioo T Q.top)
        (fun z => (v z : EReal)) ∧
      (∀ x ∈ closure Q.domain.carrier, v (x,T) = f x) ∧
      (∀ x ∈ frontier Q.domain.carrier, ∀ t ∈ Icc T Q.top, v (x,t) = 0) ∧
      (∀ z ∈ closure Q.domain.carrier ×ˢ Icc T Q.top, 0 ≤ v z ∧
        v z ≤ a + 1 / ((j : ℝ) + 1)) ∧
      (∀ t : FunctionSpaces.Evolution.ClosedTime T Q.top,
        (fun x => v (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure Q.domain.carrier]
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp Q.domain T
            ⟨t.val - T, sub_nonneg.mpr t.property.1⟩
            (((hf.continuous.memLp_of_hasCompactSupport hc).restrict _).toLp f) :
              PParabolic.Space n → ℝ)))
    (hglue : PParabolic.IsSuperparabolic p
      (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top)
      (fun z => ((if T < z.2 then v z else 0 : ℝ) : EReal)))
    (e : ℝ) (he : 0 < e) :
    let F := HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
    let d : GeneralReference.CapacityDatum n :=
      { Q with
        height := a
        height_pos := ha
        compactSet := F ×ˢ ({T} : Set ℝ)
        isCompact := by
          change IsCompact ((HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ×ˢ
            ({T} : Set ℝ))
          let fLin : HilbertVec n → PParabolic.Space n := HilbertVec.continuousLinearEquivVec n
          have hfLin : fLin = HilbertVec.toVec := by funext y; rfl
          rw [← hfLin]
          exact ((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image (HilbertVec.continuousLinearEquivVec n).continuous).prod
            isCompact_singleton
        subset := by
          rintro ⟨x,t⟩ ⟨hx,ht⟩
          have ht' : t = T := ht
          subst t
          exact ⟨hF hx, hT⟩ }
    ∃ δ : ℝ, 0 < δ ∧ δ < min (T - Q.bottom) (min ((Q.top - T) / 2) e) ∧
      ∃ W ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
          (GeneralReference.continuation d.domain d.bottom) (GeneralReference.compactObstacle d).function,
        ∀ z ∈ GeneralReference.continuation d.domain d.bottom,
          W z = if z.2 + δ ≤ T then 0 else
            if z.2 + δ ≤ Q.top then (v (z.1,z.2 + δ) : EReal) else
              (a + 1 / ((j : ℝ) + 1) : EReal) := by
  classical
  let F : Set (PParabolic.Space n) :=
    HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ
  let M : ℝ := a + 1 / ((j : ℝ) + 1)
  let d : GeneralReference.CapacityDatum n :=
    { Q with
      height := a
      height_pos := ha
      compactSet := F ×ˢ ({T} : Set ℝ)
      isCompact := by
        change IsCompact ((HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x0) ρ) ×ˢ
          ({T} : Set ℝ))
        let fLin : HilbertVec n → PParabolic.Space n := HilbertVec.continuousLinearEquivVec n
        have hfLin : fLin = HilbertVec.toVec := by funext y; rfl
        rw [← hfLin]
        exact ((isCompact_closedBall (HilbertVec.ofVec x0) ρ).image
          (HilbertVec.continuousLinearEquivVec n).continuous).prod isCompact_singleton
      subset := by
        rintro ⟨x,t⟩ ⟨hx,ht⟩
        have ht' : t = T := ht
        subst t
        exact ⟨hF hx, hT⟩ }
  have _hs : tsupport f ⊆ Q.domain.carrier := hs
  have hM : a < M := by
    dsimp [M]
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  have hM0 : 0 ≤ M := by
    simpa [M] using le_trans (hfBounds x0).1 (hfBounds x0).2
  rcases hfuture with ⟨hvcont, _, _, hvinit, _, hvbounds, _⟩
  have hFcompact : IsCompact F := by
    dsimp [F]
    let fLin : HilbertVec n → PParabolic.Space n := HilbertVec.continuousLinearEquivVec n
    have hfLin : fLin = HilbertVec.toVec := by funext y; rfl
    rw [← hfLin]
    exact (isCompact_closedBall (HilbertVec.ofVec x0) ρ).image (HilbertVec.continuousLinearEquivVec n).continuous
  have hKcompact : IsCompact (F ×ˢ Icc T Q.top) := hFcompact.prod isCompact_Icc
  have hKsubset : F ×ˢ Icc T Q.top ⊆ closure Q.domain.carrier ×ˢ Icc T Q.top := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨subset_closure (hF hx), ht⟩
  have hKcont : ContinuousOn v (F ×ˢ Icc T Q.top) := hvcont.mono hKsubset
  have hUC : UniformContinuousOn v (F ×ˢ Icc T Q.top) :=
    hKcompact.uniformContinuousOn_of_continuous hKcont
  let η : ℝ := (M - a) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨r, hr, hclose⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
  have hbT : Q.bottom < T := hT.1
  have hTc : T < Q.top := hT.2
  have hbdiff : 0 < T - Q.bottom := sub_pos.mpr hbT
  have htopdiff : 0 < Q.top - T := sub_pos.mpr hTc
  let δ : ℝ := min (e / 2) (min ((T - Q.bottom) / 2)
    (min ((Q.top - T) / 4) (r / 2)))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδle_e : δ ≤ e / 2 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδle_b : δ ≤ (T - Q.bottom) / 2 := by
    dsimp [δ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδle_top : δ ≤ (Q.top - T) / 4 := by
    dsimp [δ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδle_r : δ ≤ r / 2 := by
    dsimp [δ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδb : δ < T - Q.bottom := by linarith [hδle_b, hbdiff]
  have hδc : δ < (Q.top - T) / 2 := by linarith [hδle_top, htopdiff]
  have hδe : δ < e := by linarith [hδle_e, he]
  have hδr : δ < r := by linarith [hδle_r, hr]
  have hdeltaFuture : ∀ x ∈ F, a < v (x,T + δ) := by
    intro x hx
    have hxD : x ∈ Q.domain.carrier := hF hx
    have hvT : v (x,T) = M := by
      calc
        v (x,T) = f x := hvinit x (subset_closure hxD)
        _ = M := by simpa [M] using hfPlateau x hx
    have hleft : (x,T) ∈ F ×ˢ Icc T Q.top :=
      ⟨hx, by constructor <;> linarith [hTc]⟩
    have hright : (x,T + δ) ∈ F ×ˢ Icc T Q.top :=
      ⟨hx, by constructor <;> linarith [hδ, hδc, hTc]⟩
    have hdist : dist (x,T) (x,T + δ) < r := by
      rw [dist_prod_same_left, Real.dist_eq]
      rw [show T - (T + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
      exact hδr
    have hcloseV := hclose (x,T) hleft (x,T + δ) hright hdist
    have habs : |v (x,T + δ) - M| < η := by
      simpa [Real.dist_eq, abs_sub_comm, hvT] using hcloseV
    have hlow : -η < v (x,T + δ) - M := (abs_lt.mp habs).1
    have hstrict : a < M - η := by
      dsimp [η]
      linarith
    dsimp [η] at hlow
    linarith
  have hpast : PParabolic.IsSuperparabolic p
      (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top) (pureZeroPastValue T v) := by
    change PParabolic.IsSuperparabolic p
      (Q.domain.carrier ×ˢ Ioo Q.bottom Q.top)
      (fun z => ((if T < z.2 then v z else 0 : ℝ) : EReal))
    exact hglue
  have hJlocal : ∀ R, Q.top < R → PParabolic.IsSuperparabolic p
      (Q.domain.carrier ×ˢ Ioo Q.bottom R) (pureZeroTailValue T Q.top M v) := by
    intro R hR
    apply pure_zero_tail_superparabolic_window hn p hp Q.domain Q.bottom T Q.top M R
      hbT hTc hM0 hR v hvcont ?_ hpast
    intro z hz
    simpa [M] using hvbounds z hz
  have hJ := pure_zero_tail_superparabolic_of_windows p Q.domain Q.bottom Q.top
    (pureZeroTailValue T Q.top M v) hJlocal
  have hJnonneg : ∀ z ∈ Q.domain.carrier ×ˢ Ioi Q.bottom,
      0 ≤ pureZeroTailValue T Q.top M v z := by
    intro z hz
    by_cases htT : z.2 ≤ T
    · simp [pureZeroTailValue, htT]
    · by_cases htc : z.2 ≤ Q.top
      · have hzv : z ∈ closure Q.domain.carrier ×ˢ Icc T Q.top :=
          ⟨subset_closure hz.1, le_of_not_ge htT, htc⟩
        rw [pureZeroTailValue, if_neg htT, if_pos htc]
        exact EReal.coe_le_coe_iff.mpr (hvbounds z hzv).1
      · rw [pureZeroTailValue, if_neg htT, if_neg htc]
        exact EReal.coe_le_coe_iff.mpr hM0
  have hTC1 := PParabolic.IsSuperparabolic.translate_restrict hn p hp
  have hshiftJ := (hTC1.2.1 (Q.domain.carrier ×ˢ Ioi Q.bottom)
    (Q.domain.geometry.1.prod isOpen_Ioi) δ (pureZeroTailValue T Q.top M v)).mp hJ
  have hΩexpanded : (fun z : PParabolic.Space n × ℝ => (z.1, δ + z.2)) ⁻¹'
      (Q.domain.carrier ×ˢ Ioi Q.bottom) = Q.domain.carrier ×ˢ Ioi (Q.bottom - δ) := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Ioi]
    constructor
    · rintro ⟨hx, ht⟩
      exact ⟨hx, by linarith⟩
    · rintro ⟨hx, ht⟩
      exact ⟨hx, by linarith⟩
  have hshift : PParabolic.IsSuperparabolic p
      (Q.domain.carrier ×ˢ Ioi (Q.bottom - δ))
      (fun z => pureZeroTailValue T Q.top M v (z.1, δ + z.2)) := by
    rw [hΩexpanded] at hshiftJ
    exact hshiftJ
  have hΩsubset : Q.domain.carrier ×ˢ Ioi Q.bottom ⊆
      Q.domain.carrier ×ˢ Ioi (Q.bottom - δ) := by
    rintro z ⟨hx, ht⟩
    change Q.bottom < z.2 at ht
    have htime : Q.bottom - δ < z.2 := by
      calc
        Q.bottom - δ < Q.bottom := by linarith [hδ]
        _ < z.2 := ht
    exact ⟨hx, htime⟩
  have hWpara := PParabolic.IsSuperparabolic.restrict_open hshift (Q.domain.geometry.1.prod isOpen_Ioi) hΩsubset
  let W : PParabolic.Space n × ℝ → EReal := fun z =>
    pureZeroTailValue T Q.top M v (z.1, z.2 + δ)
  have hWpara' : PParabolic.IsSuperparabolic p (continuation Q.domain Q.bottom) W := by
    have hsame : EqOn (fun z => pureZeroTailValue T Q.top M v (z.1, δ + z.2)) W
        (continuation Q.domain Q.bottom) := by
      intro z hz
      simp [W, add_comm]
    change PParabolic.IsSuperparabolic p
      (Q.domain.carrier ×ˢ Ioi Q.bottom) W
    exact PParabolic.IsSuperparabolic.congr_on hWpara hsame
  have hWnonneg : ∀ z ∈ continuation Q.domain Q.bottom, 0 ≤ W z := by
    intro z hz
    have hzt : Q.bottom < z.2 := by
      simpa [continuation] using hz.2
    have hzShift : (z.1, z.2 + δ) ∈ Q.domain.carrier ×ˢ Ioi Q.bottom :=
      ⟨hz.1, hzt.trans (lt_add_of_pos_right _ hδ)⟩
    simpa [W, add_comm] using hJnonneg (z.1,z.2 + δ) hzShift
  have hWobstacle : ∀ z ∈ continuation Q.domain Q.bottom,
      (compactObstacle d).function z ≤ W z := by
    intro z hz
    rcases z with ⟨x,t⟩
    have hzΩ : x ∈ Q.domain.carrier ∧ Q.bottom < t := by
      simpa [continuation] using hz
    by_cases hcompact : (x,t) ∈ d.compactSet
    · have hcompact' : (x,t) ∈ F ×ˢ ({T} : Set ℝ) := by
        simpa [d] using hcompact
      rcases hcompact' with ⟨hxF, ht⟩
      have htEq : t = T := by simpa using ht
      subst t
      have hobs : (compactObstacle d).function (x,T) = a := by
        simp [compactObstacle, d, hxF]
      rw [hobs]
      change (a : EReal) ≤ pureZeroTailValue T Q.top M v (x,T + δ)
      unfold pureZeroTailValue
      rw [if_neg (by linarith [hδ] : ¬ T + δ ≤ T)]
      rw [if_pos (by linarith [hδc, hTc] : T + δ ≤ Q.top)]
      exact EReal.coe_le_coe_iff.mpr (le_of_lt (hdeltaFuture x hxF))
    · have hobs : (compactObstacle d).function (x,t) = 0 := by
        simp [compactObstacle, d, hcompact]
      rw [hobs]
      simpa [W] using hWnonneg (x,t) hzΩ
  have hWmember : W ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
      (continuation Q.domain Q.bottom) (compactObstacle d).function := by
    refine ⟨hWpara', ?_⟩
    intro z hz
    exact ⟨hWnonneg z hz, hWobstacle z hz⟩
  have hδsmall : δ < min (T - Q.bottom) (min ((Q.top - T) / 2) e) :=
    lt_min hδb (lt_min hδc hδe)
  refine ⟨δ, hδ, hδsmall, W, hWmember, ?_⟩
  intro z hz
  rfl

end PParabolic.Internal.TierC.CapacityTimeSlice
