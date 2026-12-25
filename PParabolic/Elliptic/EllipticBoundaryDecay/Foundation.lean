/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Regularity.Degenerate.GeneralPositiveSetExpansion
public import PParabolic.Regularity.Degenerate.InitialTraceQuarterExpansion
public import PParabolic.Regularity.Hot.DyadicStage
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Singular.RawOscillationSource
public import PParabolic.Regularity.Singular.GoodBottomComparisonSource
public import PParabolic.Equation.Weak.Trace.Profile
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Comparison

/-- Original local elliptic data, with no extension or positivity conclusion. -/
@[expose] def _root_.PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData {n : ℕ} (p : PParabolic.Exponent) (ν : ℝ)
    (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n) : Prop :=
  IsOpen D ∧ PParabolic.Analysis.HasLipschitzBoundary D ∧ x0 ∈ frontier D ∧ 0 < r0 ∧ 0 ≤ F ∧
  (∀ s : ℝ, 0 < s → s ≤ r0 →
    ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s) ≤ volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D)) ∧
  PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 w G F ∧ PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 w ∧
  (∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), 0 ≤ w x) ∧
  (∃ B : ℝ, ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), w x ≤ B)

/-- Literal extended essential maximum on every input, including empty and unbounded balls. -/
@[expose] def _root_.PParabolic.Elliptic.Internal.Comparison.boundaryMaximum {n : ℕ} (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n)
    (w : PParabolic.Space n → ℝ) (r : ℝ) : EReal :=
  essSup (fun x => ((D.indicator w x : ℝ) : EReal))
    (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r))

@[expose] def _root_.PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution {n : ℕ} (D : Set (PParabolic.Space n))
    (w : PParabolic.Space n → ℝ) (F M : ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  M - D.indicator w z.1 + F*z.2

/-- Local strong time differentiation on the actual centered source balls. -/
@[expose] def _root_.PParabolic.Elliptic.Internal.Comparison.IsEllipticGoodTime {n : ℕ} (p : PParabolic.Exponent) (x0 : PParabolic.Space n)
    (r : ℝ) (V : PParabolic.Space n × ℝ → ℝ) (τ : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < r →
    MemLp (fun x => V (x,τ)) p.q (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
      ∫⁻ t in Ioo (τ-h) (τ+h), ∫⁻ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ,
        ENNReal.ofReal (|V (x,t)-V (x,τ)|^p.val)) (𝓝[>] 0) (𝓝 0)

/-- Assuming `hdata` gives the boundary-decay data and `hr`, `hrr` satisfy
`0 < r < r0`, the centered ball has a finite nonnegative real boundary maximum
equal to the extended maximum. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (ν : ℝ) (hν : 0 < ν)
    (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hdata : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0) :
    ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧ 0 ≤ M := by
  obtain ⟨ho,hl,hx,hr0,hF,hdens,hw,ht,hpos,hbd⟩ := hdata
  obtain ⟨M,hM,hM0,_⟩ := PParabolic.Elliptic.Internal.Comparison.elliptic_zero_extension_supersolution hn p D ho hl x0 hx
    r0 F ν hr0 hF hν hdens w G hw ht hpos hbd r hr hrr
  exact ⟨M,hM,hM0⟩

theorem _root_.PParabolic.Elliptic.Internal.Comparison.boundaryMaximum_exact_and_monotone {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ν : ℝ) (hν : 0 < ν)
    (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hdata : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G) :
    (∀ r : ℝ, 0 < r → r < r0 →
      ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧ 0 ≤ M) ∧
    (∀ r s : ℝ, 0 < r → r ≤ s → s < r0 →
      PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ≤ PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w s) := by
  rcases hp with ⟨_, _⟩ | _
  all_goals
    constructor
    · intro r hr hrr
      exact PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source hn p ν hν D x0 r0 F w G hdata r hr hrr
    · intro r s hr hrs hs
      obtain ⟨hDopen, _, _, _, _, _, _, _, hpos, hbd⟩ := hdata
      obtain ⟨B, hB⟩ := hbd
      have hpos0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → 0 ≤ w x :=
        (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hpos
      have hbound0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → w x ≤ B :=
        (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hB
      have hposS : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s),
          0 ≤ D.indicator w x := by
        filter_upwards [ae_mono Measure.restrict_le_self hpos0,
          ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 s).measurableSet] with x hx hxS
        by_cases hxD : x ∈ D
        · simp only [indicator_of_mem hxD]
          exact hx ⟨hxD, hxS.trans hs⟩
        · simp only [indicator_of_notMem hxD, le_rfl]
      have hboundS : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s),
          D.indicator w x ≤ max B 0 := by
        filter_upwards [ae_mono Measure.restrict_le_self hbound0,
          ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 s).measurableSet] with x hx hxS
        by_cases hxD : x ∈ D
        · simp only [indicator_of_mem hxD]
          exact (hx ⟨hxD, hxS.trans hs⟩).trans (le_max_left _ _)
        · simp only [indicator_of_notMem hxD]
          exact le_max_right _ _
      have hsmallLow : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
          (0 : EReal) ≤ ((D.indicator w x : ℝ) : EReal) := by
        have hsubset : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ⊆
            PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s := fun _ hx => hx.trans_le hrs
        filter_upwards [ae_mono (Measure.restrict_mono_set volume hsubset) hposS] with x hx
        exact EReal.coe_le_coe_iff.mpr hx
      have hlargeUp : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s),
          ((D.indicator w x : ℝ) : EReal) ≤ (max B 0 : EReal) := by
        filter_upwards [hboundS] with x hx
        exact EReal.coe_le_coe_iff.mpr hx
      have hball : (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r).Nonempty := by
        refine ⟨x0, ?_⟩
        simpa only [PParabolic.Elliptic.Internal.Comparison.centeredBall, mem_ofPred_eq, sub_self, PParabolic.spatialLength,
          Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
          Real.sqrt_zero] using hr
      have hμ : volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) ≠ 0 := by
        intro hzero
        exact (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measure_pos volume hball |>.ne'
          (Measure.restrict_eq_zero.mp hzero)
      have hnebot : (ae (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r))).NeBot :=
        ae_neBot.mpr hμ
      change essSup (fun x => ((D.indicator w x : ℝ) : EReal))
        (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) ≤
        essSup (fun x => ((D.indicator w x : ℝ) : EReal))
          (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s))
      exact essSup_mono_measure'
        (Measure.restrict_mono_set volume (fun _ hx => hx.trans_le hrs))
        (@IsBoundedUnder.isCoboundedUnder_le _ _ _ _ _ hnebot
          (isBoundedUnder_of_eventually_ge hsmallLow))
        (isBoundedUnder_of_eventually_le hlargeUp)

theorem _root_.PParabolic.Elliptic.Internal.Comparison.elliptic_boundary_masked_test {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ν : ℝ) (hν : 0 < ν)
    (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hdata : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0)
    (hφ0 : ∀ x, 0 ≤ φ x) (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      HasCompactSupport ψ.toFun ∧ tsupport ψ.toFun ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 ∧
      ψ.toFun =ᵐ[volume.restrict D] (fun x => φ x * min (w x / ε) 1) ∧
      (∀ᵐ x ∂volume.restrict D, ψ.grad x = fun i =>
        min (w x / ε) 1 * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) +
        (if 0 < w x ∧ w x < ε then φ x / ε * G x i else 0)) ∧
      Integrable (fun x => min (w x / ε) 1 * inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) (volume.restrict D) ∧
      Integrable (fun x => φ x * ‖G x‖^p.val)
        (volume.restrict {x | x ∈ D ∧ 0 < w x ∧ w x < ε}) ∧
      (∫ x in D, min (w x / ε) 1 * inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) +
      ε⁻¹ * (∫ x in {x | x ∈ D ∧ 0 < w x ∧ w x < ε}, φ x * ‖G x‖^p.val) ≤
      F * ∫ x in D, φ x * min (w x / ε) 1 := by
  have _hn := hn
  have _hp := hp
  have _hν := hν
  obtain ⟨hDopen, _hLip, _hfront, hr0, hF, _hdens, hsub, htrace, hpos, _hbound⟩ := hdata
  obtain ⟨r, hr, hrr, hφr⟩ := PParabolic.Elliptic.Internal.Comparison.exists_smaller_centeredBall_containing_compact
    x0 r0 hr0 (tsupport φ) hcφ.isCompact hsφ
  let B := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r
  let S := D ∩ B
  have hposS : ∀ᵐ x ∂volume.restrict S, 0 ≤ w x := by
    apply ae_mono (Measure.restrict_mono_set volume ?_) hpos
    intro x hx
    exact ⟨hx.1, hx.2.trans hrr⟩
  obtain ⟨v, hv, hvg⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_local_agreement p D hDopen x0 r0 w G
    hsub.1 htrace r hr hrr
  obtain ⟨hwm, hGm, hwgrad⟩ := hsub.1 r hr hrr
  obtain ⟨q, hqv, hqg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_positivePart p v (c := ε) hε.le
  obtain ⟨b, hbv, hbg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_sub hDopen p v q
  have hbval : b.toFun =ᵐ[volume.restrict S] (fun x => min (w x) ε) := by
    filter_upwards [hv] with x hx
    rw [hbv]
    change v.toFun x - q.toFun x = min (w x) ε
    rw [hqv]
    change v.toFun x - max (v.toFun x - ε) 0 = min (w x) ε
    rw [hx]
    by_cases h : w x ≤ ε
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h]
      ring
    · have ht : ε < w x := lt_of_not_ge h
      rw [max_eq_left (sub_nonneg.mpr ht.le), min_eq_right ht.le]
      ring
  have hbgrad (i : Fin n) : (fun x => b.grad x i) =ᵐ[volume.restrict S]
      (fun x => if w x < ε then G x i else 0) := by
    have hzero0 := PParabolic.Elliptic.Internal.Comparison.boundary_sobolev_gradient_zero_on_level p D hDopen x0 r0 w G
      hsub.1 r hr hrr 0
    have hzeroε := PParabolic.Elliptic.Internal.Comparison.boundary_sobolev_gradient_zero_on_level p D hDopen x0 r0 w G
      hsub.1 r hr hrr ε
    filter_upwards [hvg i, hzero0, hzeroε, hposS, hv] with x hx h0 hεx hpw hvx
    rw [hbg]
    change v.grad x i - q.grad x i = _
    rw [hqg]
    change v.grad x i - (if ε < v.toFun x then v.grad x i else 0) = _
    rw [hvx, hx]
    by_cases hw0 : w x = 0
    · have hG0 := h0 hw0
      simp [hw0, hG0]
    · by_cases hwε : w x = ε
      · have hGε := hεx hwε
        simp [hwε, hGε]
      · by_cases hlt : w x < ε
        · have hnot : ¬ ε < w x := not_lt_of_ge (le_of_lt hlt)
          simp [hlt, hnot]
        · have hgt : ε < w x := by
            rcases lt_or_eq_of_le (le_of_not_gt hlt) with h | h
            · exact h
            · exact (hwε h.symm).elim
          simp [hlt, hgt]
  obtain ⟨T, hTv, hTg⟩ := PParabolic.Elliptic.Internal.Comparison.exists_w10p_mul_smooth p b φ hφ hcφ
  obtain ⟨ψ, hψv, hψg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_smul p ε⁻¹ T
  have hcψ : HasCompactSupport ψ.toFun := by
    rw [hψv, hTv]
    exact hcφ.mul_right.smul_left
  have hsT : tsupport T.toFun ⊆ B := by
    rw [hTv]
    exact tsupport_mul_subset_left.trans hφr
  have hsψ : tsupport ψ.toFun ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 := by
    rw [hψv]
    exact (tsupport_smul_subset_right (fun _ : PParabolic.Space n => ε⁻¹) T.toFun).trans
      (hsT.trans (fun _ hx => hx.trans hrr))
  have hφzero (x : PParabolic.Space n) (hx : x ∉ B) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφr h))
  have hgradφzero (x : PParabolic.Space n) (hx : x ∉ B) (i : Fin n) :
      fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i))
      (fun h => hx (hφr ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) h)))
  have hψvalS : ψ.toFun =ᵐ[volume.restrict S]
      (fun x => φ x * min (w x / ε) 1) := by
    filter_upwards [hbval] with x hx
    rw [hψv, hTv]
    change ε⁻¹ * (φ x * b.toFun x) = φ x * min (w x / ε) 1
    rw [hx]
    by_cases h : w x ≤ ε
    · rw [min_eq_left h, min_eq_left ((div_le_one₀ hε).mpr h)]
      field_simp [hε.ne']
    · have ht : ε < w x := lt_of_not_ge h
      rw [min_eq_right ht.le,
        min_eq_right ((le_div_iff₀ hε).mpr (by nlinarith [ht.le]))]
      field_simp [hε.ne']
  have hψgradS : ∀ᵐ x ∂volume.restrict S, ∀ i,
      ψ.grad x i = min (w x / ε) 1 * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) +
        (if 0 < w x ∧ w x < ε then φ x / ε * G x i else 0) := by
    filter_upwards [eventually_all.mpr hbgrad, hbval, hposS,
      PParabolic.Elliptic.Internal.Comparison.boundary_sobolev_gradient_zero_on_level p D hDopen x0 r0 w G hsub.1 r hr hrr 0,
      PParabolic.Elliptic.Internal.Comparison.boundary_sobolev_gradient_zero_on_level p D hDopen x0 r0 w G hsub.1 r hr hrr ε]
      with x hxg hxv hpx hzero0 hzeroε
    intro i
    rw [hψg, hTg]
    change ε⁻¹ * (φ x * b.grad x i + b.toFun x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
    rw [hxg i, hxv]
    by_cases h0 : w x = 0
    · have hG0 := hzero0 h0
      simp [h0, hG0, hε.le]
    · by_cases hεx : w x = ε
      · have hGε := hzeroε hεx
        rw [hεx, hGε]
        simp [hε.ne']
      · by_cases hlt : w x < ε
        · have hposx : 0 < w x := lt_of_le_of_ne hpx (Ne.symm h0)
          simp only [hlt, min_eq_left (le_of_lt hlt),
            min_eq_left ((div_le_one₀ hε).mpr (le_of_lt hlt)), hposx,
            and_true, if_pos]
          field_simp [hε.ne']
          ring
        · have hgt : ε < w x := by
            rcases lt_or_eq_of_le (le_of_not_gt hlt) with h | h
            · exact h
            · exact (hεx h.symm).elim
          have hcond : ¬(0 < w x ∧ w x < ε) := fun h =>
            (not_lt_of_gt hgt) h.2
          rw [if_neg hcond]
          have hdiv : 1 ≤ w x / ε :=
            (le_div_iff₀ hε).mpr (by simpa using hgt.le)
          simp only [hlt, min_eq_right hgt.le, min_eq_right hdiv]
          field_simp [hε.ne']
          simp
  have hψval : ψ.toFun =ᵐ[volume.restrict D]
      (fun x => φ x * min (w x / ε) 1) := by
    have haux : ψ.toFun =ᵐ[(volume.restrict D).restrict B]
        (fun x => φ x * min (w x / ε) 1) := by
      change ψ.toFun =ᵐ[volume.restrict (D ∩ B)] _ at hψvalS
      have hμ : volume.restrict (D ∩ B) = (volume.restrict D).restrict B := by
        rw [Measure.restrict_restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet, inter_comm]
      rw [hμ] at hψvalS
      exact hψvalS
    have hB : ∀ᵐ x ∂volume.restrict D,
        x ∈ B → ψ.toFun x = φ x * min (w x / ε) 1 :=
      (ae_restrict_iff' (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet).mp haux
    filter_upwards [hB] with x hx
    by_cases hxB : x ∈ B
    · exact hx hxB
    · rw [hψv, hTv]
      change ε⁻¹ * (φ x * b.toFun x) = φ x * min (w x / ε) 1
      rw [hφzero x hxB]
      simp
  have hψgrad : ∀ᵐ x ∂volume.restrict D, ∀ i,
      ψ.grad x i = min (w x / ε) 1 * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) +
        (if 0 < w x ∧ w x < ε then φ x / ε * G x i else 0) := by
    have haux : ∀ᵐ x ∂(volume.restrict D).restrict B, ∀ i,
        ψ.grad x i = min (w x / ε) 1 * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) +
          (if 0 < w x ∧ w x < ε then φ x / ε * G x i else 0) := by
      change ∀ᵐ x ∂volume.restrict (D ∩ B), ∀ i,
        ψ.grad x i = min (w x / ε) 1 * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) +
          (if 0 < w x ∧ w x < ε then φ x / ε * G x i else 0) at hψgradS
      have hμ : volume.restrict (D ∩ B) = (volume.restrict D).restrict B := by
        rw [Measure.restrict_restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet, inter_comm]
      rw [hμ] at hψgradS
      filter_upwards [hψgradS] with x hx i
      exact hx i
    have hB : ∀ᵐ x ∂volume.restrict D, x ∈ B → ∀ i,
        ψ.grad x i = min (w x / ε) 1 * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) +
          (if 0 < w x ∧ w x < ε then φ x / ε * G x i else 0) :=
      (ae_restrict_iff' (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet).mp haux
    filter_upwards [hB] with x hx
    by_cases hxB : x ∈ B
    · exact hx hxB
    · intro i
      rw [hψg, hTg]
      change ε⁻¹ * (φ x * b.grad x i + b.toFun x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
      rw [hφzero x hxB, hgradφzero x hxB i]
      simp
  have hBmeas : MeasurableSet B := (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet
  have hμ : volume.restrict S = (volume.restrict D).restrict B := by
    dsimp [S]
    rw [Measure.restrict_restrict hBmeas, inter_comm]
  have hφgradMem : MemLp (fun x => PParabolic.HilbertVec.ofVec
      (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))
      p.q (volume.restrict S) := by
    apply MemLp.of_eval_piLp
    intro i
    exact (((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict S
  have hpairS := PParabolic.Equation.Internal.integrable_pFlux_inner p hGm hφgradMem
  have hmaskMeas : AEStronglyMeasurable (fun x => min (w x / ε) 1)
      (volume.restrict S) := by
    apply (continuous_id.min continuous_const).comp_aestronglyMeasurable
    simpa only [div_eq_mul_inv, mul_comm] using hwm.aestronglyMeasurable.const_mul ε⁻¹
  have hmaskBound : ∀ᵐ x ∂volume.restrict S, ‖min (w x / ε) 1‖ ≤ 1 := by
    filter_upwards [hposS] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (div_nonneg hx hε.le) zero_le_one)]
    exact min_le_right _ _
  have hpairMaskS : Integrable (fun x => min (w x / ε) 1 *
      inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))))
      (volume.restrict S) := by
    exact (hpairS.bdd_mul hmaskMeas hmaskBound).congr
      (ae_of_all _ fun x => by ring)
  have lift_integrable (f : PParabolic.Space n → ℝ)
      (hf : Integrable f (volume.restrict S))
      (hzero : ∀ x ∉ B, f x = 0) : Integrable f (volume.restrict D) := by
    have hi : Integrable (B.indicator f) (volume.restrict D) := by
      apply (integrable_indicator_iff hBmeas).2
      change Integrable f ((volume.restrict D).restrict B)
      rw [← hμ]
      exact hf
    exact hi.congr (ae_of_all _ fun x => by
      by_cases hx : x ∈ B
      · simp [hx]
      · rw [hzero x hx]
        simp [hx])
  have hpairMaskD : Integrable (fun x => min (w x / ε) 1 *
      inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))))
      (volume.restrict D) := by
    apply lift_integrable _ hpairMaskS
    intro x hx
    have hz : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
      apply PiLp.ext
      intro i
      exact hgradφzero x hx i
    rw [hz, inner_zero_right, mul_zero]
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  have hφbound : ∀ᵐ x ∂volume.restrict S, ‖φ x‖ ≤ Cφ :=
    ae_of_all _ fun x => hCφ (mem_range_self x)
  have henergyS : Integrable (fun x => φ x * ‖G x‖ ^ p.val)
      (volume.restrict S) := by
    exact ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hGm).bdd_mul
      hφ.continuous.aestronglyMeasurable hφbound).congr
      (ae_of_all _ fun x => by ring)
  have henergyD : Integrable (fun x => φ x * ‖G x‖ ^ p.val)
      (volume.restrict D) := by
    apply lift_integrable _ henergyS
    intro x hx
    rw [hφzero x hx]
    simp
  have henergyQ : Integrable (fun x => φ x * ‖G x‖ ^ p.val)
      (volume.restrict {x | x ∈ D ∧ 0 < w x ∧ w x < ε}) :=
    henergyD.mono_measure (Measure.restrict_mono_set volume (by intro x hx; exact hx.1))
  have hposD : ∀ᵐ x ∂volume.restrict D, x ∈ B → 0 ≤ w x := by
    have haux : ∀ᵐ x ∂(volume.restrict D).restrict B, 0 ≤ w x := by
      rw [← hμ]
      exact hposS
    exact (ae_restrict_iff' hBmeas).mp haux
  have hψnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ ψ.toFun x := by
    filter_upwards [hψval, hposD] with x hx hpw
    rw [hx]
    by_cases hxB : x ∈ B
    · exact mul_nonneg (hφ0 x) (le_min (div_nonneg (hpw hxB) hε.le) zero_le_one)
    · rw [hφzero x hxB]
      simp
  have hsource := hsub.2 ψ hψnonneg hcψ hsψ
  let Qb := {x | x ∈ B ∧ 0 < w x ∧ w x < ε}
  let Q := {x | x ∈ D ∧ 0 < w x ∧ w x < ε}
  have hcondS : NullMeasurableSet {x | 0 < w x ∧ w x < ε}
      (volume.restrict S) := by
    exact (nullMeasurableSet_lt aemeasurable_const hwm.aestronglyMeasurable.aemeasurable).inter
      (nullMeasurableSet_lt hwm.aestronglyMeasurable.aemeasurable aemeasurable_const)
  have hcondNested : NullMeasurableSet {x | 0 < w x ∧ w x < ε}
      ((volume.restrict D).restrict B) := by
    rw [← hμ]
    exact hcondS
  have hQbNull : NullMeasurableSet Qb (volume.restrict D) := by
    have h := (nullMeasurableSet_restrict hBmeas.nullMeasurableSet).mp hcondNested
    have hEq : Qb = {x | 0 < w x ∧ w x < ε} ∩ B := by
      ext x
      simp [Qb, and_assoc, and_left_comm, and_comm]
    rw [hEq]
    exact h
  have hstripD : Integrable (fun x =>
      if 0 < w x ∧ w x < ε then φ x / ε * ‖G x‖ ^ p.val else 0)
      (volume.restrict D) := by
    have hi : Integrable (Qb.indicator (fun x => φ x * ‖G x‖ ^ p.val))
        (volume.restrict D) := henergyD.indicator₀ hQbNull
    exact (hi.const_mul ε⁻¹).congr (ae_of_all _ fun x => by
      change ε⁻¹ * Qb.indicator (fun y => φ y * ‖G y‖ ^ p.val) x =
        (if 0 < w x ∧ w x < ε then φ x / ε * ‖G x‖ ^ p.val else 0)
      by_cases hxB : x ∈ B
      · by_cases hc : 0 < w x ∧ w x < ε
        · simp [Qb, hxB, hc, div_eq_mul_inv]
          ring
        · simp [Qb, hxB, hc]
      · rw [hφzero x hxB]
        by_cases hc : 0 < w x ∧ w x < ε <;> simp [Qb, hxB, hc])
  have hsrcAE : (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x))
      (PParabolic.HilbertVec.ofVec (ψ.grad x))) =ᵐ[volume.restrict D]
      (fun x => min (w x / ε) 1 *
        inner ℝ (PParabolic.Equation.pFlux p (G x))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) +
        (if 0 < w x ∧ w x < ε then φ x / ε * ‖G x‖ ^ p.val else 0)) := by
    filter_upwards [hψgrad] with x hx
    have hvec : PParabolic.HilbertVec.ofVec (ψ.grad x) =
        min (w x / ε) 1 • PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) +
          (if 0 < w x ∧ w x < ε then φ x / ε else 0) • G x := by
      apply PiLp.ext
      intro i
      have hi := hx i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hi]
      by_cases hc : 0 < w x ∧ w x < ε <;> simp [hc]
    rw [hvec, inner_add_right, inner_smul_right, inner_smul_right,
      PParabolic.Existence.Internal.inner_pFlux_self]
    by_cases hc : 0 < w x ∧ w x < ε <;> simp [hc, div_eq_mul_inv]
  have hQsupport : (∫ x in Q, φ x * ‖G x‖ ^ p.val) =
      (∫ x in Q ∩ B, φ x * ‖G x‖ ^ p.val) := by
    calc
      _ = ∫ x, φ x * ‖G x‖ ^ p.val ∂volume.restrict Q := rfl
      _ = ∫ x in B, φ x * ‖G x‖ ^ p.val ∂volume.restrict Q := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hxB
        rw [hφzero x hxB]
        simp
      _ = ∫ x in Q ∩ B, φ x * ‖G x‖ ^ p.val := by
        rw [Measure.restrict_restrict hBmeas, inter_comm]
  have hstripIntegral :
      (∫ x in D, (if 0 < w x ∧ w x < ε then φ x / ε * ‖G x‖ ^ p.val else 0)) =
        ε⁻¹ * (∫ x in Q, φ x * ‖G x‖ ^ p.val) := by
    calc
      _ = ∫ x in D, ε⁻¹ * Qb.indicator (fun y => φ y * ‖G y‖ ^ p.val) x := by
        apply setIntegral_congr_fun hDopen.measurableSet
        intro x hxD
        change (if 0 < w x ∧ w x < ε then φ x / ε * ‖G x‖ ^ p.val else 0) =
          ε⁻¹ * Qb.indicator (fun y => φ y * ‖G y‖ ^ p.val) x
        by_cases hxB : x ∈ B
        · by_cases hc : 0 < w x ∧ w x < ε
          · simp [Qb, hxB, hc, div_eq_mul_inv]
            ring
          · simp [Qb, hxB, hc]
        · rw [hφzero x hxB]
          by_cases hc : 0 < w x ∧ w x < ε <;> simp [Qb, hxB, hc]
      _ = ε⁻¹ * (∫ x in Qb, φ x * ‖G x‖ ^ p.val ∂volume.restrict D) := by
        rw [integral_const_mul, integral_indicator₀ hQbNull]
      _ = ε⁻¹ * (∫ x in Qb ∩ D, φ x * ‖G x‖ ^ p.val ∂volume) := by
        congr 2
        exact Measure.restrict_restrict₀ hQbNull
      _ = ε⁻¹ * (∫ x in Q ∩ B, φ x * ‖G x‖ ^ p.val) := by
        congr 2
        have hsets : Qb ∩ D = Q ∩ B := by
          ext x
          simp [Qb, Q, and_assoc, and_left_comm, and_comm]
        rw [hsets]
      _ = ε⁻¹ * (∫ x in Q, φ x * ‖G x‖ ^ p.val) := by
        exact congrArg (fun z : ℝ => ε⁻¹ * z) hQsupport.symm
  have hsrcIntegrable : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x))
      (PParabolic.HilbertVec.ofVec (ψ.grad x))) (volume.restrict D) :=
    (hpairMaskD.add hstripD).congr hsrcAE.symm
  have hineq := hsource
  rw [integral_congr_ae hsrcAE, integral_add hpairMaskD hstripD,
    hstripIntegral, integral_congr_ae hψval] at hineq
  refine ⟨ψ, hcψ, hsψ, hψval, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hψgrad] with x hx
    funext i
    exact hx i
  · exact hpairMaskD
  · exact henergyQ
  · exact hineq

theorem _root_.PParabolic.Elliptic.Internal.Comparison.elliptic_boundary_zero_extension_step {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ν : ℝ) (hν : 0 < ν)
    (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hdata : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G) :
    PParabolic.Elliptic.Internal.Comparison.HasBoundarySobolev p univ x0 r0 (D.indicator w) (D.indicator G) ∧
    (∀ r : ℝ, 0 < r → r < r0 → ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
      w x = 0 → G x = 0) ∧
    (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → (∀ x, 0 ≤ φ x) →
      Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (D.indicator G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))))
          (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0)) ∧
      Tendsto (fun ε : ℝ => ∫ x in D, min (w x / ε) 1 *
        inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))))
        (𝓝[>] 0) (𝓝 (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0,
          inner ℝ (PParabolic.Equation.pFlux p (D.indicator G x))
            (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))))) ∧
      (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, inner ℝ (PParabolic.Equation.pFlux p (D.indicator G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) ≤
        F * ∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, φ x) := by
  have _hp := hp
  have _hν := hν
  obtain ⟨hDopen, hLip, hfront, hr0, hF, hdens, hw, ht, hpos, hbd⟩ := hdata
  obtain ⟨hsob, hsource⟩ := PParabolic.Elliptic.Internal.Comparison.local_elliptic_zero_extension hn p D hDopen hLip
    x0 hfront r0 F hr0 hF w G hw ht hpos hbd
  refine ⟨hsob, ?_, ?_⟩
  · intro r hr hrr
    exact PParabolic.Elliptic.Internal.Comparison.boundary_sobolev_gradient_zero_on_level p D hDopen x0 r0 w G hw.1 r hr hrr 0
  · intro φ hφ hcφ hsφ hφpos
    have hpair := PParabolic.Elliptic.Internal.Comparison.local_boundary_flux_pairing_integrable p x0 r0 hr0
      (D.indicator w) (D.indicator G) hsob φ hφ hcφ hsφ
    let H := fun x => inner ℝ (PParabolic.Equation.pFlux p (D.indicator G x))
      (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))
    obtain ⟨r, hr, hrr, hs⟩ := PParabolic.Elliptic.Internal.Comparison.exists_smaller_centeredBall_containing_compact
      x0 r0 hr0 (tsupport φ) hcφ.isCompact hsφ
    have hzero := PParabolic.Elliptic.Internal.Comparison.boundary_sobolev_gradient_zero_on_level p D hDopen x0 r0
      w G hw.1 r hr hrr 0
    have hposR : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), x ∈ D → 0 ≤ w x := by
      have hp := (ae_restrict_iff'
        (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hpos
      filter_upwards [hp.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet] with x hx hxR
      intro hxD
      exact hx ⟨hxD, hxR.trans hrr⟩
    have hzeroR : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
        x ∈ D → w x = 0 → G x = 0 := by
      have hz := (ae_restrict_iff'
        (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r)).measurableSet).mp hzero
      filter_upwards [hz.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet] with x hx hxR
      intro hxD hxw
      exact hx ⟨hxD, hxR⟩ hxw
    have hH0 (x : PParabolic.Space n) (hx : x ∉ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) : H x = 0 := by
      have hz (i : Fin n) : fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i))
          (fun h => hx (hs ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) h)))
      have hzV : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
        apply PiLp.ext
        exact hz
      change inner ℝ (PParabolic.Equation.pFlux p (D.indicator G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) = 0
      rw [hzV, inner_zero_right]
    have hpairR : Integrable H (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) :=
      hpair.mono_measure (Measure.restrict_mono_set volume (fun _ hx => hx.trans hrr))
    have hlimit : Tendsto (fun ε : ℝ => ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
        min ((D.indicator w x)/ε) 1 * H x)
        (𝓝[>] 0) (𝓝 (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, H x)) := by
      apply tendsto_integral_filter_of_dominated_convergence (bound := fun x => ‖H x‖)
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hwm := (hsob r hr hrr).1
        simp only [univ_inter] at hwm
        let : IsFiniteMeasure (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) :=
          isFiniteMeasure_restrict.mpr (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 r).measure_lt_top.ne
        have hdiv : AEStronglyMeasurable (fun x => D.indicator w x / ε)
            (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) := by
          simpa [div_eq_mul_inv, mul_comm] using hwm.aestronglyMeasurable.const_mul ε⁻¹
        have hα : AEStronglyMeasurable (fun x => min ((D.indicator w x)/ε) 1)
            (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) :=
          (continuous_id.min continuous_const).comp_aestronglyMeasurable hdiv
        exact hα.mul hpairR.1
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        filter_upwards [hposR] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        have hα : 0 ≤ min ((D.indicator w x)/ε) 1 := by
          by_cases hxD : x ∈ D
          · rw [indicator_of_mem hxD]
            exact le_min (div_nonneg (hx hxD) hε.le) zero_le_one
          · rw [indicator_of_notMem hxD, zero_div]
            exact le_min (by norm_num) zero_le_one
        rw [abs_of_nonneg hα]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans_eq
          (one_mul _)
      · exact hpairR.norm
      · filter_upwards [ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet,
          hposR, hzeroR] with x hxR hxpos hxzero
        by_cases hxD : x ∈ D
        · have hwx := hxpos hxD
          by_cases hw0 : w x = 0
          · have hG0 := hxzero hxD hw0
            have hHx : H x = 0 := by
              simp only [H, indicator_of_mem hxD, hG0, PParabolic.Equation.Internal.pFlux_zero, inner_zero_left]
            have hwi : D.indicator w x = 0 := by simp [indicator_of_mem hxD, hw0]
            simp only [hwi, zero_div, min_eq_left zero_le_one, hHx, zero_mul]
            exact tendsto_const_nhds
          · have hwpos : 0 < w x := lt_of_le_of_ne hwx (Ne.symm hw0)
            have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < w x :=
              (eventually_lt_nhds hwpos).filter_mono nhdsWithin_le_nhds
            have heq : (fun ε : ℝ => min (w x / ε) 1 * H x) =ᶠ[𝓝[>] 0]
                (fun _ => H x) := by
              filter_upwards [hsmall, self_mem_nhdsWithin] with ε hεsmall hε
              have hle : 1 ≤ w x / ε := (le_div_iff₀ hε).mpr (by linarith)
              rw [min_eq_right hle, one_mul]
            have hconv := (tendsto_const_nhds :
              Tendsto (fun _ : ℝ => H x) (𝓝[>] 0) (𝓝 (H x))).congr' heq.symm
            simpa only [indicator_of_mem hxD] using hconv
        · have hHx : H x = 0 := by
            simp only [H, indicator_of_notMem hxD, PParabolic.Equation.Internal.pFlux_zero, inner_zero_left]
          have hwi : D.indicator w x = 0 := by simp [indicator_of_notMem hxD]
          simp only [hwi, zero_div, min_eq_left zero_le_one, hHx, zero_mul]
          exact tendsto_const_nhds
    have hsourceφ := hsource φ hφ hcφ hsφ hφpos
    have hset (ε : ℝ) :
        (∫ x in D, min (w x/ε) 1 * inner ℝ (PParabolic.Equation.pFlux p (G x))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) =
        ∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
          min (w x/ε) 1 * inner ℝ (PParabolic.Equation.pFlux p (G x))
            (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
      rw [inter_comm D (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)]
      rw [← Measure.restrict_restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hz (i : Fin n) : fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i))
            (fun h => hx (hs ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) h)))
        have hzV : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
          apply PiLp.ext
          exact hz
        rw [hzV, inner_zero_right, mul_zero])).symm
    have hball (ε : ℝ) :
        (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
          min ((D.indicator w x)/ε) 1 * H x) =
        ∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
          min (w x/ε) 1 * inner ℝ (PParabolic.Equation.pFlux p (G x))
            (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
      have hpoint (x : PParabolic.Space n) :
          min ((D.indicator w x)/ε) 1 * H x =
            D.indicator (fun y => min (w y/ε) 1 * inner ℝ (PParabolic.Equation.pFlux p (G y))
              (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i)))) x := by
        by_cases hxD : x ∈ D
        · simp only [H, indicator_of_mem hxD]
        · simp only [H, indicator_of_notMem hxD, PParabolic.Equation.Internal.pFlux_zero, inner_zero_left,
            zero_div, min_eq_left zero_le_one, zero_mul]
      calc
        (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
            min ((D.indicator w x)/ε) 1 * H x) =
          ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
            D.indicator (fun y => min (w y/ε) 1 * inner ℝ (PParabolic.Equation.pFlux p (G y))
              (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i)))) x := by
                apply integral_congr_ae
                exact Eventually.of_forall hpoint
        _ = ∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
              min (w x/ε) 1 * inner ℝ (PParabolic.Equation.pFlux p (G x))
                (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
          rw [inter_comm D (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), ← Measure.restrict_restrict
            (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet]
          rw [integral_indicator hDopen.measurableSet]
          rw [Measure.restrict_restrict hDopen.measurableSet,
            Measure.restrict_restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet,
            inter_comm]
    have hfun : (fun ε : ℝ => ∫ x in D,
        min (w x/ε) 1 * inner ℝ (PParabolic.Equation.pFlux p (G x))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) =ᶠ[𝓝[>] 0]
        (fun ε => ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r,
          min ((D.indicator w x)/ε) 1 * H x) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hset ε, hball ε]
    have hBR : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 := fun _ hx => hx.trans hrr
    have hHfull : (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, H x) = ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, H x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hH0 x (fun h => hx (hBR h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero hH0]
    refine ⟨hpair, ?_, ?_⟩
    · rw [hHfull]
      exact hlimit.congr' hfun.symm
    · exact hsourceφ

theorem _root_.PParabolic.Elliptic.Internal.Comparison.elliptic_boundary_affine_energy_step {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ν : ℝ) (hν : 0 < ν)
    (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hdata : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0) :
    ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
    let V := PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M
    (M = 0 → PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/12) = 0) ∧
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0)
      V (fun z => -D.indicator G z.1) ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0), 0 ≤ V z) ∧
    (∀ T : ℝ, 0 < T → MemLp V ∞ (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 T))) ∧
    (∃ v : ℝ → Lp ℝ 2 (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)), Continuous v ∧
      ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)] (fun x => V (x,t))) ∧
    (∀ x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D, V (x,0) = M) ∧
    ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)) ≤
      volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D) := by
  have hdata0 := hdata
  obtain ⟨hDopen, hLip, hfront, hr0, hF, hdens, hw, ht, hpos, hbd⟩ := hdata
  have hzext := PParabolic.Elliptic.Internal.Comparison.local_elliptic_zero_extension hn p D hDopen hLip x0 hfront r0 F
    hr0 hF w G hw ht hpos hbd
  have hsob := hzext.1
  obtain ⟨M, hM, hM0⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source hn p ν hν D x0 r0 F w G hdata0 r hr hrr
  change (M : EReal) = essSup (fun x => ((D.indicator w x : ℝ) : EReal))
      (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) at hM
  let V := fun z : PParabolic.Space n × ℝ => M - D.indicator w z.1 + F*z.2
  have hsmall := PParabolic.Elliptic.Internal.Comparison.boundaryMaximum_exact_and_monotone hn p hp ν hν D x0 r0 F w G hdata0
  have hzeroSmall : M = 0 → PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/12) = 0 := by
    intro hMz
    obtain ⟨m, hm, hm0⟩ := PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source hn p ν hν
      D x0 r0 F w G hdata0 (r/12) (div_pos hr (by norm_num)) (by linarith)
    have hsmallle := hsmall.2 (r/12) r (div_pos hr (by norm_num)) (by linarith) hrr
    have hroot : PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r = 0 := by
      exact hM.symm.trans (by simp [hMz])
    have hmle : (m : EReal) ≤ 0 := by
      rw [hm]
      exact hsmallle.trans_eq hroot
    have hmEq : m = 0 := EReal.coe_le_coe_iff.mp hmle |>.antisymm hm0
    rw [← hm, hmEq]
    simp
  have hB : ∃ B : ℝ, ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), w x ≤ B := hbd
  obtain ⟨B, hB⟩ := hB
  have hp0 := (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hpos
  have hB0 := (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hB
  have hbounds : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
      0 ≤ D.indicator w x ∧ D.indicator w x ≤ max B 0 := by
    filter_upwards [hp0.filter_mono (ae_mono Measure.restrict_le_self),
      hB0.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet] with x hxP hxB hxR
    by_cases hxD : x ∈ D
    · simp only [indicator_of_mem hxD]
      exact ⟨hxP ⟨hxD, hxR.trans hrr⟩,
        (hxB ⟨hxD, hxR.trans hrr⟩).trans (le_max_left _ _)⟩
    · simp only [indicator_of_notMem hxD, le_refl, true_and]
      exact le_max_right _ _
  have hpositive := hbounds.mono (fun _ h => h.1)
  have hbounded : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
      D.indicator w x ≤ C := ⟨max B 0, hbounds.mono (fun _ h => h.2)⟩
  have hMbound : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), D.indicator w x ≤ M := by
    have hupper : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
        ((D.indicator w x : ℝ) : EReal) ≤ (max B 0 : EReal) :=
      hbounds.mono (fun _ hx => EReal.coe_le_coe_iff.mpr hx.2)
    have hEbound : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
        ((D.indicator w x : ℝ) : EReal) ≤
          essSup (fun x => ((D.indicator w x : ℝ) : EReal))
            (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) :=
      ae_le_essSup (isBoundedUnder_of_eventually_le hupper)
    filter_upwards [hEbound] with x hx
    exact EReal.coe_le_coe_iff.mp (hx.trans_eq hM.symm)
  have hwm := (hsob r hr hrr).1
  have hGm := (hsob r hr hrr).2.1
  have hwgrad := (hsob r hr hrr).2.2
  simp only [univ_inter] at hwm hGm hwgrad
  let : IsFiniteMeasure (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 r).measure_lt_top.ne
  have hpath := PParabolic.Elliptic.Internal.Comparison.exists_affine_L2_path_of_bounded (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r))
    (D.indicator w) hwm.aestronglyMeasurable hpositive hbounded M F
  have hVpositive : ∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0), 0 ≤ V z := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hMbound,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with z hx ht
    exact add_nonneg (sub_nonneg.mpr hx) (mul_nonneg hF ht.le)
  have hcarriers := PParabolic.Elliptic.Internal.Comparison.affine_stationary_local_carriers p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)
    (D.indicator w) (D.indicator G) hwm hGm hwgrad M F
  have hcohExact := hcarriers.2
  have hweak : PParabolic.IsWeakSupersolution p
      (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0) V := by
    refine PParabolic.Elliptic.Internal.Comparison.affine_stationary_weak_supersolution p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)
      (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r) (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 r)
      (D.indicator w) (D.indicator G) hwm hGm hwgrad M F ?_
    intro ψ hψ hcψ hsψ hψpos
    have hBR : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 := fun _ hx => hx.trans hrr
    have hs0 : tsupport ψ ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 := hsψ.trans hBR
    have hsrc := hzext.2 ψ hψ hcψ hs0 hψpos
    let H := fun x => inner ℝ (PParabolic.Equation.pFlux p (D.indicator G x))
      (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)))
    have hH0 (x : PParabolic.Space n) (hx : x ∉ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) : H x = 0 := by
      have hz (i : Fin n) : fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i))
          (fun h => hx (hsψ ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)) h)))
      have hzero : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
        apply PiLp.ext
        exact hz
      simp only [H, hzero, inner_zero_right]
    have hleft : (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, H x) =
        ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, H x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hH0 x (fun h => hx (hBR h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero hH0]
    have hright (S : Set (PParabolic.Space n)) (hS : MeasurableSet S)
        (hsS : tsupport ψ ⊆ S) :
        (∫ x in D ∩ S, ψ x) = ∫ x in D, ψ x := by
      rw [inter_comm D S, ← Measure.restrict_restrict hS]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsS h)))
    change (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, H x) ≤
      F * ∫ x in D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0, ψ x at hsrc
    rw [hleft, hright _ (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0).measurableSet hs0] at hsrc
    have hψi : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hcψ
    have hmono : (∫ x in D, ψ x) ≤ ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r, ψ x := by
      rw [← hright _ (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet hsψ]
      exact setIntegral_mono_set hψi.restrict (Eventually.of_forall hψpos)
        (Eventually.of_forall fun _ hx => hx.2)
    exact hsrc.trans (mul_le_mul_of_nonneg_left hmono hF)
  have hraw : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0) V (fun z => -D.indicator G z.1) := by
    rcases hweak with ⟨hprofile, g, hcohWeak, hsign⟩
    obtain ⟨_, _, _, _, huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p
        ((PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).prod isOpen_Ioi) V hprofile
    have heq := huniq (fun z => -D.indicator G z.1) hcohExact.1 hcohExact.2
    have heg := huniq g hcohWeak.1 hcohWeak.2
    have hrawEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
        (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0) V (fun z => -D.indicator G z.1) := by
      refine ⟨hprofile.1, hcohExact.1, ?_⟩
      intro E hE hEc a b hab hsub
      have hcl : closure (PParabolic.spaceTimeCylinder E a b) ⊆ closure E ×ˢ Icc a b := by
        apply closure_minimal _ (isClosed_closure.prod isClosed_Icc)
        rintro z ⟨hz, hza, hzb⟩
        exact ⟨subset_closure hz, hza.le, hzb.le⟩
      have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder E a b)) :=
        (hEc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hcl
      exact hcohExact.2 E hE a b hab hcompact (hcl.trans hsub)
    refine ⟨hrawEnergy, ?_⟩
    intro φ hφ
    have hs := hsign φ hφ
    have hiH := (heq.2 φ φ.property.1 φ.property.2.1 φ.property.2.2).2.2
    have hiG := (heg.2 φ φ.property.1 φ.property.2.1 φ.property.2.2).2.2
    rw [← hiH, hiG]
    exact hs
  refine ⟨M, hM, ?_⟩
  dsimp only [PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution]
  refine ⟨hzeroSmall, hraw, hVpositive, ?_, hpath, ?_, ?_⟩
  · intro T hT
    have hVbound : ∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 T),
        V z ≤ M+F*T := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpositive,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with z hx ht
      have hFt := mul_le_mul_of_nonneg_left ht.2.le hF
      change M-D.indicator w z.1+F*z.2 ≤ M+F*T
      linarith only [hx, hFt]
    have hVtop : MemLp V ∞ (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 T)) := by
      have hsub : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 T ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0 :=
        fun _ hz => ⟨hz.1, hz.2.1⟩
      have hVmeas : AEStronglyMeasurable V
          (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 T)) :=
        hraw.1.1.mono_measure (Measure.restrict_mono_set volume hsub)
      apply memLp_top_of_bound hVmeas (max (M+F*T) 0)
      have hVbound' := hVbound
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hVbound'
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hMbound,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo), hVbound']
        with z hx ht hVb
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact hVb.trans (le_max_left _ _)
      · exact add_nonneg (sub_nonneg.mpr hx) (mul_nonneg hF ht.1.le)
    exact hVtop
  · intro x hx
    simp only [indicator_of_notMem hx.2, mul_zero, add_zero, sub_zero]
  · exact hdens (r/12) (div_pos hr (by norm_num)) (by linarith)

theorem _root_.PParabolic.Elliptic.Internal.Comparison.elliptic_boundary_source_energy_paths {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ν : ℝ) (hν : 0 < ν)
    (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hdata : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0)
    (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (T : ℝ) (hT : 0 < T) :
    ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpE
      (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) 0 T (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M)
      (fun z => -D.indicator G z.1) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < r →
      MemLp (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
        (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) ∧
      Tendsto (fun t => eLpNorm (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t) -
        PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
          (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0) := by
  have _hp := hp
  have _hT := hT
  let W := D.indicator w
  have hdata0 := hdata
  obtain ⟨hDopen, _hLip, _hfront, _hr0, _hF, _hdens, hsub, htrace, hpos, hbound⟩ := hdata
  obtain ⟨M, hM, _hzero, _hraw, _hVpos, _hVbound, _hVpath, _hinitial, _hdensity⟩ :=
    PParabolic.Elliptic.Internal.Comparison.elliptic_boundary_affine_energy_step hn p hp ν hν D x0 r0 F w G hdata0 r hr hrr
  refine ⟨M, hM, ?_, ?_⟩
  · intro U hU hUb hUc hUA a c h0a hac hcT
    let B := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r
    let WG := D.indicator G
    have hUB : U ⊆ B := fun x hx => hUA (subset_closure hx)
    have hsubB := hsub.1 r hr hrr
    have hSob := PParabolic.Elliptic.Internal.Comparison.local_zero_trace_zero_extension_sobolev p D hDopen x0 r0 w G
      hsub.1 htrace
    have hWmemB : MemLp W p.q (volume.restrict B) := by
      simpa only [univ_inter] using (hSob r hr hrr).1
    have hWGmemB : MemLp WG p.q (volume.restrict B) := by
      simpa only [univ_inter] using (hSob r hr hrr).2.1
    have hgradB : PParabolic.FunctionSpaces.HasWeakGradientOn B W (fun x i => WG x i) := by
      simpa only [univ_inter] using (hSob r hr hrr).2.2
    have hWmem : MemLp W p.q (volume.restrict U) :=
      hWmemB.mono_measure (Measure.restrict_mono_set volume hUB)
    have hWGmem : MemLp WG p.q (volume.restrict U) :=
      hWGmemB.mono_measure (Measure.restrict_mono_set volume hUB)
    have hgradU : PParabolic.FunctionSpaces.HasWeakGradientOn U W (fun x i => WG x i) :=
      PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hUB hgradB
    have henergy := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p U hU hUb W WG hWmem hWGmem
      hgradU M F a c
    obtain ⟨z₀, hz₀, hshare₀⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := henergy) hU hUb)
    let z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p hU := fun t => z₀ t.val
    have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hz₀
    have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict U]
          (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t.val)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict U]
          (fun x => -D.indicator G (x)) := by
      have hshare' := (ae_restrict_iff_subtype measurableSet_Ioo).mp hshare₀
      filter_upwards [hshare'] with t ht
      exact ⟨ht.1, ht.2⟩
    let μU : Measure (PParabolic.Space n) := volume.restrict U
    have hμU : IsFiniteMeasure μU := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
    have hposB : ∀ᵐ x ∂volume.restrict B, 0 ≤ W x := by
      have hpos0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → 0 ≤ w x :=
        (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hpos
      filter_upwards [ae_mono Measure.restrict_le_self hpos0,
        ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet] with x hx hxB
      by_cases hxD : x ∈ D
      · change 0 ≤ D.indicator w x
        simp only [indicator_of_mem hxD]
        exact hx ⟨hxD, hxB.trans hrr⟩
      · change 0 ≤ D.indicator w x
        simp only [indicator_of_notMem hxD, le_rfl]
    obtain ⟨B₀, hbound₀⟩ := hbound
    have hbound0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → w x ≤ B₀ :=
      (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hbound₀
    have hboundB : ∀ᵐ x ∂volume.restrict B, W x ≤ max B₀ 0 := by
      filter_upwards [ae_mono Measure.restrict_le_self hbound0,
        ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet] with x hx hxB
      by_cases hxD : x ∈ D
      · change D.indicator w x ≤ max B₀ 0
        simp only [indicator_of_mem hxD]
        exact (hx ⟨hxD, hxB.trans hrr⟩).trans (le_max_left _ _)
      · change D.indicator w x ≤ max B₀ 0
        simp only [indicator_of_notMem hxD]
        exact le_max_right _ _
    have hposU : ∀ᵐ x ∂μU, 0 ≤ W x :=
      ae_mono (Measure.restrict_mono_set volume hUB) hposB
    have hboundU : ∀ᵐ x ∂μU, W x ≤ max B₀ 0 :=
      ae_mono (Measure.restrict_mono_set volume hUB) hboundB
    have hpath := @PParabolic.Elliptic.Internal.Comparison.exists_affine_L2_path_of_bounded (PParabolic.Space n) _ μU hμU W hWmem.aestronglyMeasurable hposU
      ⟨max B₀ 0, hboundU⟩ M F
    obtain ⟨v, hvcont, hv⟩ := hpath
    let knots : Fin 2 → PParabolic.FunctionSpaces.ValueLp U := Fin.cases (v a) (fun _ => v c)
    let K : ℕ := 1
    have hK : 0 < K := by norm_num [K]
    let P : PParabolic.FunctionSpaces.Evolution.HPath U a c := PParabolic.FunctionSpaces.Internal.Evolution.affinePath hac hK knots
    have hPformula (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
        (P t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict U]
          (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t.val)) := by
      have hl : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hac hK (0 : Fin (K+1))).val ≤ t.val := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_zero hac hK, PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val]
        exact t.property.1
      have hr : t.val ≤ (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hac hK (Fin.last K)).val := by
        rw [PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_last hac hK, PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val]
        exact t.property.2
      have hcell := PParabolic.FunctionSpaces.Internal.Evolution.affinePath_eq_on_cell hac hK knots
        (⟨0, by simp [K]⟩ : Fin K) t hl hr
      have hstep : PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a c K = c-a := by
        simp [K, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep]
      let θ := (t.val-a)/(c-a)
      have hstart : (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hac hK
          (⟨0, by simp [K]⟩ : Fin K).castSucc).val = a := by
        simp
      have hknots0 : knots 0 = v a := by
        change Fin.cases (v a) (fun _ => v c) 0 = v a
        rfl
      have hknots1 : knots 1 = v c := by
        change Fin.cases (v a) (fun _ => v c) (Fin.succ 0) = v c
        rfl
      rw [hcell, hstart]
      rw [hstep]
      change (((1-θ) • knots (0 : Fin 2) + θ • knots (1 : Fin 2) : PParabolic.FunctionSpaces.ValueLp U) :
        PParabolic.Space n → ℝ) =ᵐ[volume.restrict U]
        (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t.val))
      rw [hknots0, hknots1]
      filter_upwards [Lp.coeFn_add ((1-θ) • v a) (θ • v c),
        Lp.coeFn_smul (1-θ) (v a), Lp.coeFn_smul θ (v c), hv a, hv c]
        with x hadd hmul0 hmul1 ha hc
      have hformula : (1-θ)*(M-W x+F*a)+θ*(M-W x+F*c) = M-W x+F*t.val := by
        dsimp [θ]
        field_simp [ne_of_gt (sub_pos.mpr hac)]
        ring_nf
      calc
        _ = (((1-θ) • v a : PParabolic.FunctionSpaces.ValueLp U) : PParabolic.Space n → ℝ) x +
            ((θ • v c : PParabolic.FunctionSpaces.ValueLp U) : PParabolic.Space n → ℝ) x := hadd
        _ = (1-θ) * ((v a : PParabolic.FunctionSpaces.ValueLp U) : PParabolic.Space n → ℝ) x +
            θ * ((v c : PParabolic.FunctionSpaces.ValueLp U) : PParabolic.Space n → ℝ) x := by
          rw [hmul0, hmul1]
          simp only [Pi.smul_apply, smul_eq_mul]
        _ = (1-θ)*(M-W x+F*a)+θ*(M-W x+F*c) := by rw [ha, hc]
        _ = M-W x+F*t.val := hformula
        _ = PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t.val) := by
          simp [PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution, W]
    let d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hU hUb :=
      PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p hU hUb hpE hac hK knots
    have hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
      PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative_conjugate hn p hU hUb hpE hac hK knots
    have hder : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hU hUb hpE P d :=
      PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath hn p hU hUb hpE hac hK knots
    have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hU hUb hpE P z d := by
      refine ⟨hz, hd, ?_, hder⟩
      filter_upwards [hshare] with t ht
      exact ht.1.trans (hPformula (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
    refine ⟨P, z, d, hfull, ?_⟩
    filter_upwards [hshare] with t ht
    exact ⟨(hPformula (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm, ht.2.symm⟩
  · intro ρ hρ hρr
    let Bρ := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ
    have hρB : Bρ ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
      intro x hx
      exact hx.trans hρr
    have hWmemρ : MemLp W p.q (volume.restrict Bρ) := by
      have hWmemB : MemLp W p.q (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) := by
        simpa only [univ_inter] using
          (PParabolic.Elliptic.Internal.Comparison.local_zero_trace_zero_extension_sobolev p D hDopen x0 r0 w G hsub.1 htrace r hr hrr).1
      exact hWmemB.mono_measure (Measure.restrict_mono_set volume hρB)
    have hposρ : ∀ᵐ x ∂volume.restrict Bρ, 0 ≤ W x := by
      have hposB : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), 0 ≤ W x := by
        have hpos0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → 0 ≤ w x :=
          (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hpos
        filter_upwards [ae_mono Measure.restrict_le_self hpos0,
          ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet] with x hx hxB
        by_cases hxD : x ∈ D
        · change 0 ≤ D.indicator w x
          simp only [indicator_of_mem hxD]
          exact hx ⟨hxD, hxB.trans hrr⟩
        · change 0 ≤ D.indicator w x
          simp only [indicator_of_notMem hxD, le_rfl]
      exact ae_mono (Measure.restrict_mono_set volume hρB) hposB
    obtain ⟨B₀, hbound₀⟩ := hbound
    have hboundρ : ∀ᵐ x ∂volume.restrict Bρ, W x ≤ max B₀ 0 := by
      have hboundB : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r), W x ≤ max B₀ 0 := by
        have hbound0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → w x ≤ B₀ :=
          (ae_restrict_iff' (hDopen.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hbound₀
        filter_upwards [ae_mono Measure.restrict_le_self hbound0,
          ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet] with x hx hxB
        by_cases hxD : x ∈ D
        · change D.indicator w x ≤ max B₀ 0
          simp only [indicator_of_mem hxD]
          exact (hx ⟨hxD, hxB.trans hrr⟩).trans (le_max_left _ _)
        · change D.indicator w x ≤ max B₀ 0
          simp only [indicator_of_notMem hxD]
          exact le_max_right _ _
      exact ae_mono (Measure.restrict_mono_set volume hρB) hboundB
    let μρ : Measure (PParabolic.Space n) := volume.restrict Bρ
    have hμρ : IsFiniteMeasure μρ :=
      isFiniteMeasure_restrict.mpr (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 ρ).measure_lt_top.ne
    obtain ⟨vρ, _hvρcont, hvρ⟩ := @PParabolic.Elliptic.Internal.Comparison.exists_affine_L2_path_of_bounded (PParabolic.Space n) _ μρ hμρ (D.indicator w)
      hWmemρ.aestronglyMeasurable hposρ ⟨max B₀ 0, hboundρ⟩ M F
    have hV0 : MemLp (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2 μρ := by
      exact (Lp.memLp (vρ 0)).ae_eq (by
        filter_upwards [hvρ 0] with x hx
        simpa [PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution] using hx)
    refine ⟨hV0, ?_⟩
    have hzero (t : ℝ) : (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t) -
        PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) = (F*t) • (fun _ : PParabolic.Space n => (1:ℝ)) := by
      funext x
      simp [PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution]
    have hbase : Tendsto (fun t : ℝ => ENNReal.ofReal |F*t|)
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0) := by
      have habs : Tendsto (fun t : ℝ => |F*t|)
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => |F*t|) :=
          continuous_abs.comp (continuous_const.mul continuous_id)
        have hnear := (hc.continuousAt (x := 0)).tendsto.mono_left
          ((PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin 0 T).trans nhdsWithin_le_nhds)
        simpa only [mul_zero, abs_zero] using hnear
      have hcomp : Tendsto (ENNReal.ofReal ∘ (fun t : ℝ => |F*t|))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp habs
      have hcomp0 : Tendsto (ENNReal.ofReal ∘ (fun t : ℝ => |F*t|))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero] using hcomp
      exact hcomp0.congr' (Eventually.of_forall fun _ => rfl)
    have hconst : MemLp (fun _ : PParabolic.Space n => (1:ℝ)) 2 μρ := memLp_const 1
    have hconstTop : eLpNorm (fun _ : PParabolic.Space n => (1:ℝ)) 2 μρ ≠ ∞ := hconst.eLpNorm_lt_top.ne
    have heq (t : ℝ) : eLpNorm
        (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t) -
          PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2 μρ =
        ENNReal.ofReal |F*t| * eLpNorm (fun _ : PParabolic.Space n => (1:ℝ)) 2 μρ := by
      rw [hzero, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
    have hlim := ENNReal.Tendsto.const_mul hbase (Or.inr hconstTop)
    have hlim0 : Tendsto
        (fun t => eLpNorm (fun _ : PParabolic.Space n => (1:ℝ)) 2 μρ * ENNReal.ofReal |F*t|)
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0) := by
      simpa only [mul_zero] using hlim
    have hlim1 : Tendsto
        (fun t => ENNReal.ofReal |F*t| * eLpNorm (fun _ : PParabolic.Space n => (1:ℝ)) 2 μρ)
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 T) (𝓝 0) :=
      hlim0.congr' (Eventually.of_forall fun t => mul_comm _ _)
    exact hlim1.congr' (Eventually.of_forall fun t => (heq t).symm)

end Wiener.Comparison
end
