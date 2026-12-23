/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Coefficient.Continuity.Positivity
public import PParabolic.Regularity.Continuity.IntrinsicOscillationContraction
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.Tactic
import Mathlib.Data.Nat.Nth

/-! # Structural intrinsic oscillation contraction -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Continuity

namespace Internal

/-- The contraction property for a structural weak solution bounded almost everywhere in an
interval of positive width on a buffered intrinsic cylinder, yielding a smaller interval
containing the value almost everywhere on the open terminal cylinder. -/
def ContractionEstimate (n : ℕ) (p : Exponent) (ν Λ K β θ : ℝ) : Prop :=
  ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
    ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
    IsWeakSolutionWith p A U u G →
    ∀ (y : Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
      let H : ℝ := K * ω^(2-p.val) * r^p.val
      closure (cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m+ω) →
      ∃ l : ℝ, ∀ᵐ z ∂volume.restrict (cube (2*r) y ×ˢ Ioo (e-β*H) e),
        l ≤ u z ∧ u z ≤ l+θ*ω

/-- Spatial L¹ norm for the initial trace used in oscillation reduction. -/
private theorem norm_Lp_one_eq_integral {n : ℕ} (D : Set (PParabolic.Space n))
    (f : Lp ℝ 1 (volume.restrict D)) :
    ‖f‖ = ∫ x in D, |(f : PParabolic.Space n → ℝ) x| := by
  have hq0 : (1 : ℝ≥0∞) ≠ 0 := by norm_num
  have hqtop : (1 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable f)]
  rw [lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one, Real.norm_eq_abs]

/-- Restrict the Bochner differentiation estimate to the right half of the
averaging interval. -/
private theorem rightTrace_of_bochner_average {n : ℕ}
    (D : Set (PParabolic.Space n))
    (F : ℝ → Lp ℝ 1 (volume.restrict D)) (a b : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hFint : IntegrableOn F (Ioo a b) volume)
    (hFsec : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (F t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t))
    (s : ℝ) (hs : s ∈ Ioo a b)
    (hFs : (F s : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,s))
    (J : Set ℝ) (hJ : Ioo a b ⊆ J)
    (hLeb : Tendsto
      (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
        ‖J.indicator F t - F s‖)
      (𝓝[>] 0) (𝓝 0)) :
    ∀ eps : ℝ, 0 < eps → ∃ d : ℝ, 0 < d ∧
      ∀ h : ℝ, 0 < h → h < d →
        (∫ t in Ioo s (s+h), ∫ x in D,
          |u (x,t)-u (x,s)|) < eps*h := by
  have hFdiffInt : Integrable (fun t : ℝ => F t-F s)
      (volume.restrict (Ioo a b)) := by
    exact hFint.sub (integrable_const _)
  have hgInt : Integrable (fun t : ℝ => ‖F t-F s‖)
      (volume.restrict (Ioo a b)) := hFdiffInt.norm
  intro eps heps
  have hnear : ∀ᶠ rho : ℝ in 𝓝[>] 0,
      (⨍ t in Metric.closedBall s rho, ‖J.indicator F t-F s‖) < eps/4 := by
    have hball := (Metric.tendsto_nhds.1 hLeb (eps/4) (by positivity))
    filter_upwards [hball] with rho hrho
    have hdist : |(⨍ t in Metric.closedBall s rho,
        ‖J.indicator F t-F s‖) - 0| < eps/4 := by
      simpa only [Real.dist_eq, sub_zero] using hrho
    simpa using (abs_lt.mp hdist).2
  rcases Metric.nhdsWithin_basis_ball.mem_iff.mp hnear with
    ⟨d0,hd0,hd0spec⟩
  let d : ℝ := min d0 (min (s-a) (b-s))
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min hd0 (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
  refine ⟨d,hd,?_⟩
  intro h hh hhd
  have hhd0 : h < d0 := lt_of_lt_of_le hhd (min_le_left _ _)
  have hleft : h < s-a := lt_of_lt_of_le hhd
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hright : h < b-s := lt_of_lt_of_le hhd
    (le_trans (min_le_right _ _) (min_le_right _ _))
  have hmeanIndicator :
      (⨍ t in Metric.closedBall s h, ‖J.indicator F t-F s‖) < eps/4 := by
    apply hd0spec
    constructor
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh]
      exact hhd0
    · exact hh
  let B : Set ℝ := Metric.closedBall s h
  have hBsub : B ⊆ Ioo a b := by
    intro t ht
    change t ∈ Metric.closedBall s h at ht
    rw [Real.closedBall_eq_Icc] at ht
    constructor <;> nlinarith [ht.1,ht.2,hleft,hright,hs.1,hs.2]
  have hIooSub : Ioo s (s+h) ⊆ B := by
    intro t ht
    change t ∈ Metric.closedBall s h
    rw [Real.closedBall_eq_Icc]
    rcases ht with ⟨hst,hth⟩
    constructor <;> linarith
  have hFIndicatorAE : (fun t : ℝ => ‖J.indicator F t-F s‖) =ᵐ[
      volume.restrict B] fun t => ‖F t-F s‖ := by
    filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet)]
      with t ht
    have hJt : t ∈ J := hJ (hBsub ht)
    simp only [Set.indicator_of_mem hJt]
  have hmeanEq : (⨍ t in B, ‖J.indicator F t-F s‖) =
      (⨍ t in B, ‖F t-F s‖) := by
    rw [MeasureTheory.average_eq, MeasureTheory.average_eq]
    congr 1
    exact integral_congr_ae hFIndicatorAE
  have hvol : (volume.restrict B).real Set.univ = 2*h := by
    dsimp [B]
    rw [Measure.real_def, Measure.restrict_apply_univ,
      Real.closedBall_eq_Icc, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ (s+h)-(s-h))]
    ring
  have hmeanFormula : (⨍ t in B, ‖F t-F s‖) =
      (2*h)⁻¹ * ∫ t in B, ‖F t-F s‖ := by
    rw [MeasureTheory.average_eq]
    simp only [smul_eq_mul]
    rw [hvol]
  have hmean : (⨍ t in B, ‖F t-F s‖) < eps/4 := by
    rw [← hmeanEq]
    exact hmeanIndicator
  have hIntegralB : (∫ t in B, ‖F t-F s‖) < eps*h/2 := by
    have hmul := mul_lt_mul_of_pos_left hmean (by positivity : 0 < 2*h)
    rw [hmeanFormula] at hmul
    field_simp [ne_of_gt (by positivity : 0 < 2*h)] at hmul
    nlinarith
  have hBint : IntegrableOn (fun t : ℝ => ‖F t-F s‖) B volume :=
    hgInt.mono_measure (Measure.restrict_mono hBsub le_rfl)
  have hclosedControl : ∫ t in Ioo s (s+h), ‖F t-F s‖ ≤
      ∫ t in B, ‖F t-F s‖ := by
    apply MeasureTheory.setIntegral_mono_set hBint
    · exact ae_of_all _ (fun t => norm_nonneg _)
    · exact Filter.Eventually.of_forall hIooSub
  have hsmallSub : Ioo s (s+h) ⊆ Ioo a b := hIooSub.trans hBsub
  have hFsecSub : ∀ᵐ t ∂volume.restrict (Ioo s (s+h)),
      (F t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t) :=
    hFsec.filter_mono (ae_mono (Measure.restrict_mono hsmallSub le_rfl))
  have hinnerEq : (fun t : ℝ => ∫ x in D, |u (x,t)-u (x,s)|) =ᵐ[
      volume.restrict (Ioo s (s+h))] fun t => ‖F t-F s‖ := by
    filter_upwards [hFsecSub] with t hFt
    have hdiff : (F t-F s : Lp ℝ 1 (volume.restrict D)) =ᵐ[
        volume.restrict D] fun x => u (x,t)-u (x,s) := by
      filter_upwards [Lp.coeFn_sub (F t) (F s),hFt,hFs] with x hsub ht hsx
      simp only [hsub,Pi.sub_apply,ht,hsx]
    symm
    rw [norm_Lp_one_eq_integral D (F t-F s)]
    apply integral_congr_ae
    filter_upwards [hdiff] with x hx
    simp only [hx]
  have htimeEq : (∫ t in Ioo s (s+h),
      ∫ x in D, |u (x,t)-u (x,s)|) =
      ∫ t in Ioo s (s+h), ‖F t-F s‖ := by
    exact integral_congr_ae hinnerEq
  calc
    (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-u (x,s)|) =
        ∫ t in Ioo s (s+h), ‖F t-F s‖ := htimeEq
    _ ≤ ∫ t in B, ‖F t-F s‖ := hclosedControl
    _ < eps*h := by nlinarith [hIntegralB,heps,hh]

/-- If two sets cover the space almost everywhere, one has at least half its real-valued measure. -/
private theorem measureReal_half_of_ae_union {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (A B : Set α)
    (hcover : ∀ᵐ x ∂μ, x ∈ A ∨ x ∈ B) :
    μ.real A ≥ μ.real univ / 2 ∨ μ.real B ≥ μ.real univ / 2 := by
  have hUnionAE : Set.union A B =ᵐ[μ] univ := by
    filter_upwards [hcover] with x hx
    apply propext
    change (x ∈ A ∨ x ∈ B) ↔ True
    simpa using hx
  have hUnionMeasure : μ (Set.union A B) = μ univ := measure_congr hUnionAE
  have hUnion : μ.real (Set.union A B) = μ.real univ :=
    congrArg ENNReal.toReal hUnionMeasure
  have hle := measureReal_union_le (μ := μ) A B
  by_contra hn
  push Not at hn
  have hltA : μ.real A < μ.real univ / 2 := hn.1
  have hltB : μ.real B < μ.real univ / 2 := hn.2
  have hsum : μ.real univ ≤ μ.real A + μ.real B := by
    rw [← hUnion]
    exact hle
  linarith

/-- Approach the fixed top through good time slices. -/
private theorem exists_strictMono_tendsto_of_ae
    {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo a b), P t) :
    ∃ s : ℕ → ℝ, StrictMono s ∧ Tendsto s atTop (𝓝 b) ∧
      ∀ j, s j ∈ Ioo a b ∧ P (s j) := by
  let S : Set ℝ := {t | t ∈ Ioo a b ∧ P t}
  have hcofinal : ∀ c : ℝ, c < b → ∃ t ∈ S, c < t := by
    intro c hcb
    let J : Set ℝ := Ioo (max a c) b
    have hleft : max a c < b := max_lt hab hcb
    have hJ : J ⊆ Ioo a b := by
      intro t ht
      exact ⟨lt_of_le_of_lt (le_max_left a c) ht.1, ht.2⟩
    have hPj : ∀ᵐ t ∂volume.restrict J, P t :=
      hP.filter_mono (ae_mono (Measure.restrict_mono hJ le_rfl))
    obtain ⟨t, htJ, hPt⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae
        (μ := volume) (s := J)
        (ne_of_gt ((Measure.measure_Ioo_pos volume).2 hleft)) hPj
    refine ⟨t, ?_, ?_⟩
    · exact ⟨hJ htJ, hPt⟩
    · exact lt_of_le_of_lt (le_max_right a c) htJ.1
  have hSupper : b ∈ upperBounds S := by
    intro t htS
    exact htS.1.2.le
  have hSnonempty : S.Nonempty := by
    obtain ⟨t, htS, _⟩ := hcofinal a hab
    exact ⟨t, htS⟩
  have hSleast : b ∈ lowerBounds (upperBounds S) := by
    intro y hy
    by_contra hnot
    have hyb : y < b := lt_of_not_ge hnot
    obtain ⟨t, htS, hyt⟩ := hcofinal y hyb
    exact (not_lt_of_ge (hy htS)) hyt
  have hLUB : IsLUB S b := ⟨hSupper, hSleast⟩
  have hbnot : b ∉ S := by
    rintro ⟨ht, _⟩
    exact (lt_irrefl b ht.2)
  obtain ⟨s, hsStrict, hslt, hsTendsto, hsMem⟩ :=
    hLUB.exists_seq_strictMono_tendsto_of_notMem hbnot hSnonempty
  refine ⟨s, hsStrict, hsTendsto, ?_⟩
  intro j
  exact hsMem j

/-- In dimension at least one, a weak solution with a coherent gradient and two-sided
almost-everywhere bounds on a fitted cube slab has integrable initial slices with a raw right
trace and the same bounds at almost every time. -/
private theorem ae_donor_slices {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSolutionWith p A U u G) (hn : 1 ≤ n)
    (y : Space n) (r a b l h : ℝ) (hr : 0 < r) (hab : a < b)
    (hcover : closure (cube r y) ×ˢ Icc a b ⊆ U)
    (hbound : ∀ᵐ z ∂volume.restrict (cube r y ×ˢ Ioo a b), l ≤ u z ∧ u z ≤ h) :
    ∀ᵐ s ∂volume.restrict (Ioo a b),
      Integrable (fun x => u (x,s)) (volume.restrict (cube r y)) ∧
      RawRightTrace (cube r y) s u ∧
      (∀ᵐ x ∂volume.restrict (cube r y), l ≤ u (x,s) ∧ u (x,s) ≤ h) := by
  have hball : cube r y = Metric.ball y r :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hr y
  rw [hball] at hbound hcover ⊢
  let D := Metric.ball y r
  have hclosure : closure (spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  have hcompact : IsCompact (closure (spaceTimeCylinder D a b)) := by
    rw [hclosure]
    exact Metric.isBounded_ball.isCompact_closure.prod isCompact_Icc
  have henergy := hu.1.coherent.2 D Metric.isOpen_ball a b hab hcompact (hclosure ▸ hcover)
  obtain ⟨F, hF, hsec, hleb, hFb, _⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.dr86_local_energy_bochner_trace
      p D Metric.isBounded_ball a b u G henergy
  have hbounds := hFb l h (by
    simpa only [Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
      ← Measure.volume_eq_prod] using hbound)
  filter_upwards [hsec, hleb, hbounds, ae_restrict_mem measurableSet_Ioo] with s hFs hsLeb hsBounds hs
  refine ⟨(memLp_one_iff_integrable.mp (Lp.memLp (F s))).congr hFs, ?_, ?_⟩
  · exact rightTrace_of_bochner_average D F a b u hF hsec s hs hFs _ Subset.rfl hsLeb.1
  · filter_upwards [hFs, hsBounds] with x hx hxBounds
    simpa only [← hx] using hxBounds

/-- The right trace of the height complements. -/
private theorem rightTrace_signed_height {n : ℕ} {D : Set (Space n)} {s : ℝ}
    {u : Space n × ℝ → ℝ} (h : RawRightTrace D s u) (v : Space n × ℝ → ℝ) (m ω : ℝ)
    (hv : v = (fun z => u z - m) ∨ v = (fun z => m + ω - u z)) :
    RawRightTrace D s v := by
  rcases hv with rfl | rfl
  · simpa only [RawRightTrace, sub_sub_sub_cancel_right] using h
  · simpa only [RawRightTrace, sub_sub_sub_cancel_left, abs_sub_comm] using h

/-- In dimension at least one, a physical positivity estimate with positive clock coefficient,
interior lag, and gain in (0, 1) gives a structural oscillation contraction estimate. The proof
uses a fixed sign along a sequence of initial slices and a countable cover of the terminal
window. -/
private theorem exists_contraction_of_positivityEstimate {n : ℕ} (hn : 1 ≤ n)
    {p : Exponent} {ν Λ η c lag : ℝ}
    (hη : η ∈ Ioo 0 1) (hc : 0 < c) (hlag : lag ∈ Ioo 0 1)
    (hpos : PositivityEstimate n p ν Λ (1/2) η c lag) :
    ∃ K β θ : ℝ, 0 < K ∧ β ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧
      ContractionEstimate n p ν Λ K β θ := by
  classical
  let K : ℝ := 2*c*4^(p.val-2)
  let β : ℝ := (1-lag)/2
  let θ : ℝ := 1-η/4
  have hK : 0 < K := by dsimp [K]; positivity
  have hβ : β ∈ Ioo 0 1 := ⟨by dsimp [β]; linarith [hlag.2], by dsimp [β]; linarith [hlag.1]⟩
  have hθ : θ ∈ Ioo 0 1 := ⟨by dsimp [θ]; linarith [hη.2], by dsimp [θ]; linarith [hη.1]⟩
  refine ⟨K, β, θ, hK, hβ, hθ, ?_⟩
  intro A hA U u G hu y e m r ω hr hω H hcover hbounds
  let : IsPStructure p ν Λ A := hA
  have hH : 0 < H := by dsimp [H]; positivity
  have hT : c * (ω/4)^(2-p.val) * r^p.val = H/2 := by
    rw [Real.div_rpow hω.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), show -(2-p.val) = p.val-2 by ring]
    dsimp [H,K]
    ring
  let D := cube r y
  let D16 := cube (16*r) y
  let D2 := cube (2*r) y
  have hDBall : D = Metric.ball y r :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hr y
  have hD2Ball : D2 = Metric.ball y (2*r) :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity) y
  have hD : IsOpen D := by rw [hDBall]; exact Metric.isOpen_ball
  have hD2 : IsOpen D2 := by rw [hD2Ball]; exact Metric.isOpen_ball
  let : IsFiniteMeasure (volume.restrict D) := by
    apply isFiniteMeasure_restrict.mpr
    rw [hDBall]
    exact Metric.isBounded_ball.measure_lt_top.ne
  have hsmall : D ⊆ D16 := fun x hx i => (hx i).trans_le (by linarith)
  have hsmall2 : D2 ⊆ D16 := fun x hx i => (hx i).trans_le (by linarith)
  have hhalfTime : Ioo (e-H) (e-H/2) ⊆ Ioo (e-H) e :=
    Ioo_subset_Ioo le_rfl (by linarith)
  have hhalfClosed : Icc (e-H) (e-H/2) ⊆ Icc (e-H) e :=
    Icc_subset_Icc le_rfl (by linarith)
  have hDonorCover : closure D ×ˢ Icc (e-H) (e-H/2) ⊆ U :=
    (Set.prod_mono (closure_mono hsmall) hhalfClosed).trans hcover
  have hDonorBound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (e-H) (e-H/2)),
      m ≤ u z ∧ u z ≤ m+ω :=
    hbounds.filter_mono (ae_mono (Measure.restrict_mono (Set.prod_mono hsmall hhalfTime) le_rfl))
  have hGood := ae_donor_slices hu hn y r (e-H) (e-H/2) m (m+ω) hr
    (by linarith) hDonorCover hDonorBound
  let plus := fun z => u z-m
  let minus := fun z => m+ω-u z
  let Donates (v : Space n × ℝ → ℝ) (s : ℝ) : Prop :=
    (1/2:ℝ) * (volume D).toReal ≤ volume.real (D ∩ {x | ω/4 ≤ v (x,s)})
  have hGood' : ∀ᵐ s ∂volume.restrict (Ioo (e-H) (e-H/2)),
      (Integrable (fun x => u (x,s)) (volume.restrict D) ∧ RawRightTrace D s u) ∧
      (Donates plus s ∨ Donates minus s) := by
    filter_upwards [hGood] with s hs
    refine ⟨⟨hs.1, hs.2.1⟩, ?_⟩
    let P := {x | ω/2 ≤ plus (x,s)}
    let M := {x | ω/2 ≤ minus (x,s)}
    have hUnion : ∀ᵐ x ∂volume.restrict D, x ∈ P ∨ x ∈ M := by
      refine Eventually.of_forall fun x => ?_
      change ω/2 ≤ plus (x,s) ∨ ω/2 ≤ minus (x,s)
      dsimp only [plus, minus]
      rcases le_or_gt (ω/2) (u (x,s)-m) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hDonates (v : Space n × ℝ → ℝ)
        (hv : (volume.restrict D).real univ / 2 ≤
          (volume.restrict D).real {x | ω/2 ≤ v (x,s)}) : Donates v s := by
      have hsub : {x | ω/2 ≤ v (x,s)} ⊆ {x | ω/4 ≤ v (x,s)} :=
        fun x hx => (show ω/4 ≤ ω/2 by linarith).trans hx
      have hquarter := hv.trans (measureReal_mono (μ := volume.restrict D) hsub (measure_ne_top _ _))
      simp only [Donates, Measure.real_def] at hquarter ⊢
      rw [Measure.restrict_apply_univ, Measure.restrict_apply' hD.measurableSet, inter_comm _ D]
        at hquarter
      linarith only [hquarter]
    rcases measureReal_half_of_ae_union (volume.restrict D) P M hUnion with hp | hm
    · exact Or.inl (hDonates plus hp)
    · exact Or.inr (hDonates minus hm)
  obtain ⟨s₀, _hs₀, hlim₀, hAt⟩ :=
    exists_strictMono_tendsto_of_ae (by linarith : e-H < e-H/2) hGood'
  have hSigned (v : Space n × ℝ → ℝ) (Gv : Space n × ℝ → HilbertVec n)
      (hv : v = plus ∨ v = minus)
      (hvWeak : IsWeakSupersolutionWith p A U v Gv)
      (hk : (Set.ofPred (fun j => Donates v (s₀ j))).Infinite) :
      ∀ᵐ z ∂volume.restrict (D2 ×ˢ Ioo (e-β*H) e), η*(ω/4) ≤ v z := by
    let k := Nat.nth (fun j => Donates v (s₀ j))
    have hkMono : StrictMono k := Nat.nth_strictMono hk
    let s := s₀ ∘ k
    have hsLim : Tendsto s atTop (𝓝 (e-H/2)) := hlim₀.comp hkMono.tendsto_atTop
    have hs (j : ℕ) : s j ∈ Ioo (e-H) (e-H/2) := (hAt (k j)).1
    have hReceivers (j : ℕ) :
        ∀ᵐ z ∂volume.restrict (D2 ×ˢ Ioo (s j+lag*(H/2)) (s j+H/2)), η*(ω/4) ≤ v z := by
      have hTime : Icc (s j) (s j+H/2) ⊆ Icc (e-H) e :=
        Icc_subset_Icc (hs j).1.le (by linarith [(hs j).2])
      have hTimeOpen : Ioo (s j) (s j+H/2) ⊆ Ioo (e-H) e :=
        Ioo_subset_Ioo (hs j).1.le (by linarith [(hs j).2])
      have hCoverJ : closure D16 ×ˢ Icc (s j) (s j+H/2) ⊆ U :=
        (Set.prod_mono Subset.rfl hTime).trans hcover
      have hBoundsJ := hbounds.filter_mono (ae_mono
        (Measure.restrict_mono (Set.prod_mono (Subset.rfl : D16 ⊆ D16) hTimeOpen) le_rfl))
      have hNonneg : ∀ᵐ z ∂volume.restrict (D16 ×ˢ Ioo (s j) (s j+H/2)), 0 ≤ v z := by
        filter_upwards [hBoundsJ] with z hz
        rcases hv with rfl | rfl
        · exact sub_nonneg.mpr hz.1
        · exact sub_nonneg.mpr hz.2
      have hInt : Integrable (fun x => v (x,s j)) (volume.restrict D) := by
        rcases hv with rfl | rfl
        · exact (hAt (k j)).2.1.1.sub (integrable_const m)
        · exact (integrable_const (m+ω)).sub (hAt (k j)).2.1.1
      have hTrace := rightTrace_signed_height (hAt (k j)).2.1.2 v m ω hv
      have hDonate : Donates v (s j) := by
        have hmem : k j ∈ Set.ofPred (fun i => Donates v (s₀ i)) := by
          rw [← Nat.range_nth_of_infinite hk]
          exact ⟨j, rfl⟩
        exact hmem
      have hApply := hpos A hA y (s j) (ω/4) r (by positivity) hr U v Gv hvWeak
      dsimp only at hApply
      rw [hT] at hApply
      exact hApply hCoverJ hNonneg hInt hTrace hDonate
    have hAll : ∀ᵐ z ∂volume, ∀ j,
        z ∈ D2 ×ˢ Ioo (s j+lag*(H/2)) (s j+H/2) → η*(ω/4) ≤ v z := by
      apply ae_all_iff.mpr
      intro j
      exact (ae_restrict_iff' (hD2.prod isOpen_Ioo).measurableSet).mp (hReceivers j)
    apply (ae_restrict_iff' (hD2.prod isOpen_Ioo).measurableSet).mpr
    filter_upwards [hAll] with z hz hmem
    have hlo : z.2 - H/2 < e-H/2 := by linarith [hmem.2.2]
    obtain ⟨j, hj⟩ := (hsLim.eventually (eventually_gt_nhds hlo)).exists
    have hLeft : s j+lag*(H/2) < z.2 := by
      have hs' := (hs j).2
      have hmem' := hmem.2.1
      dsimp [β] at hmem'
      linarith
    exact hz j ⟨hmem.1, hLeft, by linarith⟩
  have hTargetTime : Ioo (e-β*H) e ⊆ Ioo (e-H) e :=
    Ioo_subset_Ioo (by nlinarith [hβ.2]) le_rfl
  have hTargetBound := hbounds.filter_mono
    (ae_mono (Measure.restrict_mono (Set.prod_mono hsmall2 hTargetTime) le_rfl))
  by_cases hPlus : (Set.ofPred (fun j => Donates plus (s₀ j))).Infinite
  · have hWeak : IsWeakSupersolutionWith p A U plus G := by
      simpa only [plus, sub_eq_add_neg] using (hu.add_const (-m)).to_super_and_sub.1
    have hFloor := hSigned plus G (Or.inl rfl) hWeak hPlus
    refine ⟨m+η*ω/4, ?_⟩
    filter_upwards [hTargetBound, hFloor] with z hz hf
    dsimp [plus] at hf
    dsimp [θ]
    constructor <;> nlinarith [hz.2, hf]
  · have hMinus : (Set.ofPred (fun j => Donates minus (s₀ j))).Infinite := by
      by_contra hnMinus
      have hunion : Set.ofPred (fun j => Donates plus (s₀ j)) ∪
          Set.ofPred (fun j => Donates minus (s₀ j)) = Set.univ := by
        ext j
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (hAt j).2.2
      exact Set.infinite_univ (hunion ▸ (Set.not_infinite.mp hPlus).union (Set.not_infinite.mp hnMinus))
    have hWeak : IsWeakSupersolutionWith p A U minus (-G) := by
      simpa only [minus, neg_zero] using
        (hu.const_sub (ν := ν) (Λ := Λ) (m+ω)).to_super_and_sub.1
    have hFloor := hSigned minus (-G) (Or.inr rfl) hWeak hMinus
    refine ⟨m, ?_⟩
    filter_upwards [hTargetBound, hFloor] with z hz hf
    dsimp [minus] at hf
    dsimp [θ]
    exact ⟨hz.1, by nlinarith⟩

/-- In dimension at least one, the forward positivity estimates for the three exponent ranges give a
structural oscillation contraction estimate. -/
theorem exists_contraction_of_providers {n : ℕ} (hn : 1 ≤ n)
    {p : Exponent} {ν Λ : ℝ} (h : PositivityProviders n p ν Λ (1/2)) :
    ∃ K β θ : ℝ, 0 < K ∧ β ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧
      ContractionEstimate n p ν Λ K β θ := by
  obtain ⟨η, c, lag, hη, hc, hlag, hpos⟩ := h.exists_positivityEstimate
  exact exists_contraction_of_positivityEstimate hn hη hc hlag hpos

/-- In dimension at least one, degenerate positivity from a set occupying at least half the
initial slice gives the structural oscillation contraction estimate. -/
private theorem exists_contraction_of_degeneratePositivity {n : ℕ} (hn : 1 ≤ n)
    {p : Exponent} {ν Λ : ℝ} (h : DegeneratePositivity n p ν Λ (1/2)) :
    ∃ K β θ : ℝ, 0 < K ∧ β ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧
      ContractionEstimate n p ν Λ K β θ := by
  obtain ⟨η, c, lag, hη, hc, hlag, hpos⟩ := h.exists_positivityEstimate
  exact exists_contraction_of_positivityEstimate hn hη hc hlag hpos

end Internal

/-- An almost-everywhere bound of zero width transfers by inclusion. -/
theorem ae_eq_of_zero_width {n : ℕ} {S T : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} {m : ℝ} (hTS : T ⊆ S)
    (h : ∀ᵐ z ∂volume.restrict S, m ≤ u z ∧ u z ≤ m) :
    ∀ᵐ z ∂volume.restrict T, u z = m := by
  filter_upwards [h.filter_mono (ae_mono (Measure.restrict_mono hTS le_rfl))] with z hz
  exact le_antisymm hz.2 hz.1

/-- In dimension at least two and for p > 2, the structural oscillation contraction includes the
case of zero initial width, where the value is constant almost everywhere on the smaller
terminal cylinder. -/
theorem exists_degenerate_contraction (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ K β θ : ℝ, 0 < K ∧ β ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧
      (∀ (A : StructureOperator n), IsPStructure p ν Λ A →
         ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
         IsWeakSolutionWith p A U u G →
         ∀ (y : Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
           let H : ℝ := K * ω^(2-p.val) * r^p.val
           closure (cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U →
           (∀ᵐ z ∂volume.restrict (cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m+ω) →
           ∃ l : ℝ, ∀ᵐ z ∂volume.restrict (cube (2*r) y ×ˢ Ioo (e-β*H) e),
             l ≤ u z ∧ u z ≤ l+θ*ω) ∧
      ∀ (u : Space n × ℝ → ℝ) (y : Space n) (e m r H : ℝ), 0 < r → 0 < H →
        (∀ᵐ z ∂volume.restrict (cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m) →
        ∀ᵐ z ∂volume.restrict (cube (2*r) y ×ˢ Ioo (e-β*H) e), u z = m := by
  have hPos : Internal.DegeneratePositivity n p ν Λ (1/2) := by
    obtain ⟨η, δ, ε, b, hη, hδ, _, _, hb, hP⟩ :=
      exists_degeneratePositivity n hn p hp hν hΛ (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    refine ⟨η, δ, b, hη, hδ, hb, ?_⟩
    intro A hA y s M r hM hr U u G hu T hCover hNonneg hInt hTrace hDonor
    have hTime : b^(p.val-2)*(η*M)^(2-p.val)*δ*r^p.val = T := by
      dsimp only [T]
      rw [Real.mul_rpow hη.1.le hM.le]
      ring
    have hT : 0 < T := by
      rw [← hTime]
      exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _)
        (Real.rpow_pos_of_pos (mul_pos hη.1 hM) _)) hδ.1) (Real.rpow_pos_of_pos hr _)
    have hFinite := (Internal.rightTrace_iff_rawRightTrace hu (by omega) y hr hT hCover hInt).mpr hTrace
    have hApply := hP A hA y s M r hM hr U u G hu
    dsimp only at hApply
    rw [hTime] at hApply
    simpa only [one_div, inv_mul_eq_div] using hApply hCover hNonneg hFinite hDonor
  obtain ⟨K, β, θ, hK, hβ, hθ, hC⟩ :=
    Internal.exists_contraction_of_degeneratePositivity (by omega) hPos
  refine ⟨K, β, θ, hK, hβ, hθ, hC, ?_⟩
  intro u y e m r H hr hH hBound
  refine ae_eq_of_zero_width (Set.prod_mono ?_ (Ioo_subset_Ioo ?_ le_rfl)) hBound
  · intro x hx i
    exact (hx i).trans_le (by linarith)
  · linarith [mul_le_of_le_one_left hH.le hβ.2.le]

/-- Oscillation reduction at the p-Laplace field for degenerate exponents in dimensions at least
two, including its zero-width clause. -/
example {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) :
    type_of% (Regularity.Internal.Resolutivity.Regularity.dr9_intrinsic_oscillation_contraction
      (show 1 ≤ n by omega) p) := by
  obtain ⟨K, β, θ, hK, hβ, hθ, hC, hZero⟩ :=
    exists_degenerate_contraction n hn p hp (ν := 1) (Λ := 1) zero_lt_one zero_lt_one
  refine ⟨K, β, θ, hK, hβ.1, hβ.2, hθ.1, hθ.2, ?_, hZero⟩
  intro U hU u hu y e m r ω hr hω H hCover hBound
  obtain ⟨G, hG⟩ := (isWeakSolution_pLaplace_of_isOpen hU).2 hu
  obtain ⟨l, hl⟩ := hC _ (isPStructure_pLaplace p) U u G hG y e m r ω hr hω hCover hBound
  exact ⟨l, l+θ*ω, by ring, hl⟩

end PParabolic.Coefficient.Continuity
