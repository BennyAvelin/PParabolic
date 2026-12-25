/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Coefficient.Continuity.Clocks
public import PParabolic.Regularity.Coefficient.Harnack.Plateau
public import PParabolic.Regularity.Continuity.ReceiverClock
public import PParabolic.Regularity.Continuity.IntrinsicTimeChange
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Regularity.Continuity.IntrinsicAffineEnergyTransport
public import PParabolic.Equation.Scaling.Norms
public import Mathlib.Tactic

/-! # Forward positivity estimates -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Continuity

/-- A right-averaged initial trace consists of an integrable initial slice, an integrable
deviation on a right-hand cylinder, and vanishing right averages of its L¹ norm. -/
def RightTrace {n : ℕ} (D : Set (Space n)) (s : ℝ) (u : Space n × ℝ → ℝ) : Prop :=
  Integrable (fun x => u (x,s)) (volume.restrict D) ∧
  (∃ d > 0,
    Integrable (fun z : Space n × ℝ => u z - u (z.1,s))
      ((volume.restrict D).prod (volume.restrict (Ioo s (s+d))))) ∧
  ∀ ε > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
    (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-u (x,s)|) < ε*h

namespace Internal

/-- The iterated real integral of the absolute deviation from the initial slice is less than
`ε * h` for every sufficiently small `h > 0` and each `ε > 0`. If the deviation is integrable
on a right-hand product window, this is the vanishing right-averaged L¹ error. -/
abbrev RawRightTrace {n : ℕ} (D : Set (Space n)) (s : ℝ) (u : Space n × ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ d > 0, ∀ h : ℝ, 0 < h → h < d →
    (∫ t in Ioo s (s+h), ∫ x in D, |u (x,t)-u (x,s)|) < ε*h

/-- In dimension at least one, when a weak supersolution is defined on a domain containing the
closed buffered cylinder and the initial slice is integrable, the raw right trace and
right-averaged L¹ trace on the initial cube are equivalent. -/
theorem rightTrace_iff_rawRightTrace {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : IsWeakSupersolutionWith p A U u G) (hn : 1 ≤ n) (y : Space n)
    {r s T : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hcover : closure (cube (16*r) y) ×ˢ Icc s (s+T) ⊆ U)
    (hInt : Integrable (fun x => u (x,s)) (volume.restrict (cube r y))) :
    RightTrace (cube r y) s u ↔ RawRightTrace (cube r y) s u := by
  refine ⟨fun h => h.2.2, fun h => ⟨hInt, ?_, h⟩⟩
  let D := Metric.ball y r
  have hball : cube r y = D :=
    Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hr y
  rw [hball] at hInt ⊢
  have hroom : closure D ×ˢ Icc s (s+T) ⊆ U := by
    refine (Set.prod_mono (closure_mono ?_) Subset.rfl).trans hcover
    rw [← hball]
    exact fun x hx i => (hx i).trans_le (by linarith)
  have hs : s < s+T := by linarith
  have hclosure : closure (spaceTimeCylinder D s (s+T)) = closure D ×ˢ Icc s (s+T) := by
    rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hs.ne]
  have hcompact : IsCompact (closure (spaceTimeCylinder D s (s+T))) := by
    rw [hclosure]
    exact Metric.isBounded_ball.isCompact_closure.prod isCompact_Icc
  have henergy := hu.1.coherent.2 D Metric.isOpen_ball s (s+T) hs hcompact (hclosure ▸ hroom)
  let μ : Measure (Space n) := volume.restrict D
  let τ : Measure ℝ := volume.restrict (Ioo s (s+T))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have huLp : MemLp u p.q (μ.prod τ) := henergy.value_memLp
  have huInt := huLp.integrable (Fact.out : 1 ≤ p.q)
  have hDev := huInt.sub (hInt.comp_fst τ)
  exact ⟨T, hT, hDev⟩

/-- The forward positivity property for structural weak supersolutions on domains containing the
closed radius-16r cylinder, nonnegative almost everywhere on its interior. An integrable initial
slice with raw right trace and initial fraction α at height M > 0 on the radius-r cube yields
η*M ≤ u almost everywhere on the radius-2r cube over (s + lag*T, s + T), with `T = c * M^(2-p) *
r^p`. -/
def PositivityEstimate (n : ℕ) (p : Exponent) (ν Λ α η c lag : ℝ) : Prop :=
  ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
    ∀ (y : Space n) (s M r : ℝ), 0 < M → 0 < r →
    ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      let T : ℝ := c * M^(2-p.val) * r^p.val
      closure (cube (16*r) y) ×ˢ Icc s (s+T) ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube (16*r) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
      Integrable (fun x => u (x,s)) (volume.restrict (cube r y)) →
      RawRightTrace (cube r y) s u →
      α * (volume (cube r y)).toReal ≤
        volume.real (cube r y ∩ {x | M ≤ u (x,s)}) →
      ∀ᵐ z ∂volume.restrict (cube (2*r) y ×ˢ Ioo (s+lag*T) (s+T)), η*M ≤ u z

/-- The forward positivity property at initial time zero, unit radius, and unit height, for a
nonnegative structural weak supersolution on the buffered cylinder with an integrable initial
slice, raw right trace, and prescribed initial superlevel fraction. -/
def UnitPositivityEstimate (n : ℕ) (p : Exponent) (ν Λ α η c lag : ℝ) : Prop :=
  ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
    ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p A U u G →
      closure (cube 16 0) ×ˢ Icc 0 c ⊆ U →
      (∀ᵐ z ∂volume.restrict (cube 16 0 ×ˢ Ioo 0 c), 0 ≤ u z) →
      Integrable (fun x => u (x,0)) (volume.restrict (cube 1 0)) →
      RawRightTrace (cube 1 0) 0 u →
      α * (volume (cube (n := n) 1 0)).toReal ≤
        volume.real (cube 1 0 ∩ {x | 1 ≤ u (x,0)}) →
      ∀ᵐ z ∂volume.restrict (cube 2 0 ×ˢ Ioo (lag*c) c), η ≤ u z

open Equation.LocalEnergy.Scaling (affineSpace affineSpaceTime affineSpaceHomeomorph)
open Equation.Internal.LocalEnergy.Scaling (scaledValue affineTime_preimage_Ioo ae_affineSpaceTime_iff)
open Regularity.Internal.LocalEnergy.Weak (affine_l1_trace_limit affineSpace_volume_image)

/-- Change of variables on the raw right trace in `eq:coefficient-scaling` (forthcoming revision of
arXiv:2610.26466). -/
private theorem rightTrace_scaledValue {n : ℕ} (y : Space n) (s : ℝ) {r τ M : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (hM : 0 < M) {D : Set (Space n)}
    {u : Space n × ℝ → ℝ} (h : RawRightTrace D s u) :
    RawRightTrace (affineSpace y r ⁻¹' D) 0 (scaledValue y s r τ M u) := by
  have h' := affine_l1_trace_limit y s r τ M hr hτ hM D u (fun x => u (x,s)) h
  simpa only [RawRightTrace, scaledValue, affineSpaceTime,
    Equation.LocalEnergy.Scaling.affineTime, affineSpace, mul_zero, add_zero, zero_add] using h'

/-- The positivity bound on the unit cylinder transfers to the physical cylinder with the
same structural constants and the rescaled right trace. -/
private theorem UnitPositivityEstimate.to_positivityEstimate {n : ℕ} {p : Exponent}
    {ν Λ α η c lag : ℝ} (hUnit : UnitPositivityEstimate n p ν Λ α η c lag) :
    PositivityEstimate n p ν Λ α η c lag := by
  intro A hA y s M r hM hr U u G hu T hClosed hNonneg hDonorInt hTrace hDonor
  let : IsPStructure p ν Λ A := hA
  let τ : ℝ := M^(2-p.val)*r^p.val
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hr _)
  let F := affineSpaceTime y s r τ
  let V := F ⁻¹' U
  let v := scaledValue y s r τ M u
  let H := Equation.LocalEnergy.Scaling.scaledGradient y s r τ M G
  let B := rescaledOperator p A (y,s) r M hr hM
  have hScale : T = τ*c := by dsimp only [T, τ]; ring
  obtain ⟨hB,hv⟩ := isWeakSupersolutionWith_rescaled (ν := ν) (Λ := Λ) hu (y,s) hr hM
  have hPre (R : ℝ) : affineSpace y r ⁻¹' cube (R*r) y = cube R 0 := by
    ext x
    change (∀ i, |(affineSpace y r x) i-y i| < R*r) ↔ ∀ i, |x i-(0:Space n) i| < R
    have hcoord (i : Fin n) : (affineSpace y r x) i-y i = r*x i := by
      simp [affineSpace]
    simp only [hcoord, abs_mul, abs_of_pos hr, Pi.zero_apply, sub_zero, mul_comm R r,
      mul_lt_mul_iff_right₀ hr]
  have hImg (R : ℝ) : affineSpace y r '' cube R 0 = cube (R*r) y := by
    rw [← hPre R]
    exact (affineSpaceHomeomorph y hr).image_preimage _
  have hPreOne : affineSpace y r ⁻¹' cube r y = cube 1 0 := by
    simpa only [one_mul] using hPre 1
  have hClosedV : closure (cube 16 0) ×ˢ Icc 0 c ⊆ V := by
    intro z hz
    apply hClosed
    refine ⟨?_, ?_, ?_⟩
    · change affineSpace y r z.1 ∈ closure (cube (16*r) y)
      rw [← hImg 16]
      exact image_closure_subset_closure_image (affineSpaceHomeomorph y hr).continuous
        (mem_image_of_mem _ hz.1)
    · change s ≤ s+τ*z.2
      linarith [mul_nonneg hτ.le hz.2.1]
    · change s+τ*z.2 ≤ s+T
      rw [hScale]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hz.2.2 hτ.le) s
  have hTime : Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' Ioo s (s+T) = Ioo 0 c := by
    simpa only [hScale, zero_mul, mul_zero, add_zero] using affineTime_preimage_Ioo s hτ 0 c
  have hNonnegV : ∀ᵐ z ∂volume.restrict (cube 16 0 ×ˢ Ioo 0 c), 0 ≤ v z := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hNonneg
    have hh := (ae_affineSpaceTime_iff y s hr hτ _ _ (fun z => 0 ≤ u z)).mpr hNonneg
    rw [hPre 16,hTime,Measure.prod_restrict,← Measure.volume_eq_prod] at hh
    exact hh.mono fun z hz => mul_nonneg (inv_nonneg.mpr hM.le) hz
  have hIntV : Integrable (fun x => v (x,0)) (volume.restrict (cube 1 0)) := by
    have hp := (Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff y hr (cube r y)
      (fun x => u (x,s)) 1).mpr (memLp_one_iff_integrable.mpr hDonorInt)
    have hh := (memLp_one_iff_integrable.mp hp).const_mul M⁻¹
    rw [hPreOne] at hh
    simpa only [IntegrableOn, v, scaledValue, affineSpaceTime, Equation.LocalEnergy.Scaling.affineTime,
      affineSpace, Function.comp_apply, mul_zero, add_zero] using hh
  have hTraceV : RawRightTrace (cube 1 0) 0 v :=
    hPreOne ▸ rightTrace_scaledValue y s hr hτ hM hTrace
  let E := cube 1 0 ∩ {x | 1 ≤ v (x,0)}
  have hLevel (x : Space n) : 1 ≤ v (x,0) ↔ M ≤ u (affineSpace y r x,s) := by
    change 1 ≤ M⁻¹*u (affineSpace y r x,s+τ*0) ↔ _
    rw [mul_zero,add_zero,← div_eq_inv_mul,le_div_iff₀ hM,one_mul]
  have hImgE : affineSpace y r '' E = cube r y ∩ {x | M ≤ u (x,s)} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, (hLevel a).mp ha.2⟩
      change a ∈ affineSpace y r ⁻¹' cube r y
      rw [hPreOne]
      exact ha.1
    · intro hx
      obtain ⟨a,ha,rfl⟩ : x ∈ affineSpace y r '' cube 1 0 := by
        simpa only [hImg 1,one_mul] using hx.1
      exact ⟨a,⟨ha,(hLevel a).mpr hx.2⟩,rfl⟩
  have hImgOne : affineSpace y r '' cube 1 0 = cube r y := by simpa only [one_mul] using hImg 1
  have hDonorV : α * (volume (cube (n := n) 1 0)).toReal ≤ volume.real E := by
    rw [← hImgE, ← hImgOne, Measure.real_def, affineSpace_volume_image y r hr (cube 1 0),
      affineSpace_volume_image y r hr E,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n)] at hDonor
    rw [Measure.real_def]
    apply (mul_le_mul_iff_right₀ (pow_pos hr n)).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hDonor
  have hResult := hUnit B hB V v H hv hClosedV hNonnegV hIntV hTraceV hDonorV
  have hTime' : Equation.LocalEnergy.Scaling.affineTime s τ ⁻¹' Ioo (s+lag*T) (s+T) =
      Ioo (lag*c) c := by
    rw [show s+lag*T = s+τ*(lag*c) by rw [hScale]; ring, hScale]
    exact affineTime_preimage_Ioo s hτ _ _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  apply (ae_affineSpaceTime_iff y s hr hτ _ _ (fun z => η*M ≤ u z)).mp
  rw [hPre 2,hTime',Measure.prod_restrict,← Measure.volume_eq_prod]
  filter_upwards [hResult] with z hz
  change η ≤ M⁻¹ * u (F z) at hz
  rw [← div_eq_inv_mul, le_div_iff₀ hM] at hz
  exact hz

/-- Expansion of positivity with the degenerate clock. -/
def DegeneratePositivity (n : ℕ) (p : Exponent) (ν Λ α : ℝ) : Prop :=
  ∃ η δ b : ℝ, η ∈ Ioo 0 1 ∧ δ ∈ Ioo 0 1 ∧ 1 < b ∧
    PositivityEstimate n p ν Λ α η (b^(p.val-2)*η^(2-p.val)*δ) (1/2)

/-- The positivity property with a gain and clock coefficient in (0, 1) and lag one half. -/
def QuadraticPositivity (n : ℕ) (p : Exponent) (ν Λ α : ℝ) : Prop :=
  ∃ η δ : ℝ, η ∈ Ioo 0 1 ∧ δ ∈ Ioo 0 1 ∧
    PositivityEstimate n p ν Λ α η δ (1/2)

/-- The positivity property with gain and clock coefficient in (0, 1) and lag 1 - ε for ε in (0, 1). -/
def SingularPositivity (n : ℕ) (p : Exponent) (ν Λ α : ℝ) : Prop :=
  ∃ η δ ε : ℝ, η ∈ Ioo 0 1 ∧ δ ∈ Ioo 0 1 ∧ ε ∈ Ioo 0 1 ∧
    PositivityEstimate n p ν Λ α η δ (1-ε)

/-- Expansion-of-positivity estimates for the three exponent ranges of the shared oscillation argument. -/
structure PositivityProviders (n : ℕ) (p : Exponent) (ν Λ α : ℝ) : Prop where
  /-- Expansion of positivity when `2 < p.val`. -/
  degenerate : 2 < p.val → DegeneratePositivity n p ν Λ α
  /-- Expansion of positivity when `p.val = 2`. -/
  quadratic : p.val = 2 → QuadraticPositivity n p ν Λ α
  /-- Expansion of positivity when `p.val < 2`. -/
  singular : p.val < 2 → SingularPositivity n p ν Λ α

/-- The degenerate positivity property gives a physical positivity estimate with gain and lag in (0,
1) and a positive clock coefficient. -/
theorem DegeneratePositivity.exists_positivityEstimate {n : ℕ} {p : Exponent}
    {ν Λ α : ℝ} (h : DegeneratePositivity n p ν Λ α) :
    ∃ η c lag : ℝ, η ∈ Ioo 0 1 ∧ 0 < c ∧ lag ∈ Ioo 0 1 ∧
      PositivityEstimate n p ν Λ α η c lag := by
  obtain ⟨η, δ, b, hη, hδ, hb, hEst⟩ := h
  refine ⟨η, _, 1/2, hη, ?_, by norm_num, hEst⟩
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _)
    (Real.rpow_pos_of_pos hη.1 _)) hδ.1

/-- Obtain one forward positivity estimate by selecting the estimate for the exponent range. -/
theorem PositivityProviders.exists_positivityEstimate {n : ℕ} {p : Exponent} {ν Λ α : ℝ}
    (h : PositivityProviders n p ν Λ α) :
    ∃ η c lag : ℝ, η ∈ Ioo 0 1 ∧ 0 < c ∧ lag ∈ Ioo 0 1 ∧
      PositivityEstimate n p ν Λ α η c lag := by
  rcases lt_trichotomy p.val 2 with hp | hp | hp
  · obtain ⟨η, δ, ε, hη, hδ, hε, hEst⟩ := h.singular hp
    exact ⟨η, δ, 1-ε, hη, hδ.1, ⟨sub_pos.mpr hε.2, sub_lt_self _ hε.1⟩, hEst⟩
  · obtain ⟨η, δ, hη, hδ, hEst⟩ := h.quadratic hp
    exact ⟨η, δ, 1/2, hη, hδ.1, by norm_num, hEst⟩
  · exact (h.degenerate hp).exists_positivityEstimate

/-- The derivative of the degenerate clock. -/
private theorem hasDerivAt_degenerateClock {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ => c * Real.exp (σ/c)) (Real.exp (τ/c)) τ := by
  have h := ((Real.hasDerivAt_exp (τ/c)).comp τ
    ((hasDerivAt_id τ).div_const c)).const_mul c
  have hderiv : c*(Real.exp (τ/c)*(1/c)) = Real.exp (τ/c) := by
    field_simp [hc.ne']
  rw [hderiv] at h
  simpa only [Function.comp_apply, id_eq] using h

/-- Equivalence of null sets under the exponential time change. -/
private theorem degenerateClock_map {c : ℝ} (hc : 0 < c) (l r : ℝ) :
    let q (τ : ℝ) := c * Real.exp (τ/c)
    let μ := volume.restrict (Ioo l r)
    let target := volume.restrict (Ioo (q l) (q r))
    MeasurableEmbedding q ∧ (Measure.map q μ ≪ target) ∧ (target ≪ Measure.map q μ) := by
  intro q μ target
  let d (τ : ℝ) := ENNReal.ofReal (Real.exp (τ/c))
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hd : Measurable d := by dsimp only [d]; fun_prop
  have hmono : StrictMono q := fun _ _ hab =>
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hab hc)) hc
  have hmap : Measure.map q (μ.withDensity d) = target := by
    change _ = volume.restrict (Ioo (q l) (q r))
    rw [← hq.image_Ioo_of_strictMono hmono]
    simpa only [μ, d, ContinuousLinearMap.det_toSpanSingleton, abs_of_pos (Real.exp_pos _)] using
      map_withDensity_abs_det_fderiv_eq_addHaar (f := q) volume
        (measurableSet_Ioo (a := l) (b := r)).nullMeasurableSet
        (fun τ _ => (hasDerivAt_degenerateClock hc τ).hasDerivWithinAt.hasFDerivWithinAt)
        hmono.injective.injOn
  refine ⟨hq.measurableEmbedding hmono.injective, ?_, ?_⟩
  · rw [← hmap]
    exact (withDensity_absolutelyContinuous' hd.aemeasurable
      (Eventually.of_forall fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')).map hq.measurable
  · rw [← hmap]
    exact (withDensity_absolutelyContinuous μ d).map hq.measurable

/-- In the degenerate range, persistence at scale-dependent levels gives the same superlevel
fraction at a fixed level for the rescaled value at almost every time in the exponential window. -/
private theorem ae_exponential_donor_fraction {n : ℕ} {p : Exponent} (hp : 2 < p.val)
    {c L β S : ℝ} (hc : 0 < c) (hL : 0 < L)
    {u : Space n × ℝ → ℝ}
    (hPersist : ∀ q : ℚ, c < (q : ℝ) → (q : ℝ) < c * Real.exp (S/c) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 (q : ℝ)),
        ENNReal.ofReal β * volume (Metric.ball (0 : Space n) 4) ≤
          volume {x | x ∈ Metric.ball (0 : Space n) 4 ∧
            L * (c/(q : ℝ))^((p.val-2)⁻¹) < u (x,t)}) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 S),
      ENNReal.ofReal β * volume (Metric.ball (0 : Space n) 4) ≤
        volume {x | x ∈ Metric.ball (0 : Space n) 4 ∧
          L * (2:ℝ)^(-(p.val-2)⁻¹) <
            Real.exp (τ/(c*(p.val-2))) * u (x,c * Real.exp (τ/c))} := by
  let T := c * Real.exp (S/c)
  let a := (p.val-2)⁻¹
  let D := Metric.ball (0 : Space n) 4
  let P (t : ℝ) := ENNReal.ofReal β * volume D ≤
    volume {x | x ∈ D ∧ L * (c/(2*t))^a < u (x,t)}
  have ha : 0 < a := inv_pos.mpr (sub_pos.mpr hp)
  have hGlobal : ∀ᵐ t ∂volume, ∀ q : ℚ, c < (q : ℝ) → (q : ℝ) < T →
      t ∈ Ioo 0 (q : ℝ) → ENNReal.ofReal β * volume D ≤
        volume {x | x ∈ D ∧ L * (c/(q : ℝ))^a < u (x,t)} := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : c < (q : ℝ) ∧ (q : ℝ) < T
    · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (hPersist q hq.1 hq.2)]
        with t ht _ _ htq
      exact ht htq
    · exact Eventually.of_forall fun _ h₁ h₂ _ => (hq ⟨h₁,h₂⟩).elim
  have hSource : ∀ᵐ t ∂volume.restrict (Ioo c T), P t := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hGlobal] with t ht hct
    have ht₀ := hc.trans hct.1
    obtain ⟨q, htq, hq⟩ := exists_rat_btwn
      (lt_min (show t < 2*t by linarith) hct.2)
    have hqT := hq.trans_le (min_le_right (2*t) T)
    have hq₂ := hq.trans_le (min_le_left (2*t) T)
    have hpow : (c/(2*t))^a ≤ (c/(q : ℝ))^a :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hc.le (ht₀.trans htq) hq₂.le) ha.le
    exact (ht q (hct.1.trans htq) hqT ⟨ht₀,htq⟩).trans
      (measure_mono fun x hx => ⟨hx.1, (mul_le_mul_of_nonneg_left hpow hL.le).trans_lt hx.2⟩)
  let clock (τ : ℝ) := c * Real.exp (τ/c)
  obtain ⟨hEmb,hMap,_⟩ := degenerateClock_map hc 0 S
  have hqmp : QuasiMeasurePreserving clock (volume.restrict (Ioo 0 S))
      (volume.restrict (Ioo c T)) := by
    refine ⟨hEmb.measurable.aemeasurable, ?_⟩
    simpa only [clock, T, zero_div, Real.exp_zero, mul_one] using hMap
  filter_upwards [hqmp.ae hSource] with τ hτ
  let E := Real.exp (τ/c)
  have hE : 0 < E := Real.exp_pos _
  have hbase : E * (c/(2*(c*E))) = 1/2 := by field_simp
  have hamp : Real.exp (τ/(c*(p.val-2))) = E^a := by
    rw [Real.rpow_def_of_pos hE, show Real.log E = τ/c from Real.log_exp _]
    simp only [a, div_eq_mul_inv, mul_inv_rev, mul_comm (p.val-2)⁻¹, mul_assoc]
  have hlevel : Real.exp (τ/(c*(p.val-2))) * (L * (c/(2*(c*E)))^a) =
      L * (2:ℝ)^(-a) := by
    rw [hamp, mul_left_comm, ← Real.mul_rpow hE.le (by positivity), hbase, one_div,
      Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact hτ.trans (measure_mono fun x hx => ⟨hx.1, by
    change L * (2:ℝ)^(-a) < Real.exp (τ/(c*(p.val-2))) * u (x,c*E)
    rw [← hlevel]
    exact mul_lt_mul_of_pos_left hx.2 (Real.exp_pos _)⟩)

/-- In dimension at least two, degenerate expansion of positivity for a nonnegative structural weak
supersolution on the buffered cube cylinder with an integrable initial slice, raw right trace
and a positive initial superlevel fraction gives an almost-everywhere lower bound in the final
half-window. -/
private theorem exists_degeneratePositivity_raw (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ α : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hα : 0 < α) (hα₁ : α ≤ 1) :
    DegeneratePositivity n p ν Λ α := by
  obtain ⟨c,L,β,hc,hc₁,hL,hβ,hβ₂,hPersist⟩ :=
    Harnack.exists_donor_persistence_of_right_l1_trace n hn p hp hν hΛ α hα hα₁
  let a := (p.val-2)⁻¹
  let L₀ := L * (2:ℝ)^(-a)
  have hL₀ : 0 < L₀ := mul_pos hL (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨m₀,_,hBand⟩ := Harnack.exists_forward_strict_band_receiver n hn p hp hν hΛ
    β hβ (hβ₂.trans (by norm_num))
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt L₀ (by norm_num : (1:ℝ) < 2)
  let m := max m₀ j
  obtain ⟨k,S,hkEq,hSEq,hk,hS,hReceive⟩ := hBand m (le_max_left _ _) L₀ hL₀
  have hk₁ : k ≤ 1 := by
    rw [hkEq, div_le_one₀ (pow_pos (by norm_num) _)]
    exact hj.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right m₀ j))
  have hS₈ : 8 ≤ S := by
    have hkpow : 1 ≤ k^(2-p.val) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hk hk₁ (sub_nonpos.mpr hp.le)
    rw [hSEq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hkpow (by norm_num : (0:ℝ) ≤ 8)
  have hlog₂ : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hcLog : c * Real.log 2 ≤ c := by
    simpa using mul_le_mul_of_nonneg_left hlog₂ hc.le
  let T := c * Real.exp (S/c)
  let μ := (k/2) * Real.exp (-S/(c*(p.val-2)))
  have hcT : c < T := by
    simpa only [T, mul_one] using
      mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr (div_pos hS hc)) hc
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  obtain ⟨η,δ,b,hη,hη₁,_,hημ,hδ,hδ₁,hb,_,_,hClock,_,_⟩ :=
    Regularity.Internal.Resolutivity.exists_receiver_clock p.val T μ hp (hc.trans hcT) hμ
  refine ⟨η,δ,b,⟨hη,hη₁⟩,⟨hδ,hδ₁⟩,hb,?_⟩
  apply UnitPositivityEstimate.to_positivityEstimate
  rw [← hClock]
  intro A hA U u G hu hClosed hNonneg hInt hTrace hDonor
  let : IsPStructure p ν Λ A := hA
  have hcube {r : ℝ} (hr : 0 < r) : cube r (0 : Space n) = Metric.ball 0 r :=
    Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball (by omega) hr 0
  rw [hcube (by norm_num : (0:ℝ) < 16)] at hClosed hNonneg
  rw [hcube one_pos] at hInt hTrace hDonor
  rw [hcube (by norm_num : (0:ℝ) < 2)]
  let D₁ := Metric.ball (0 : Space n) 1
  let D₄ := Metric.ball (0 : Space n) 4
  let D₁₆ := Metric.ball (0 : Space n) 16
  have hBox : D₁₆ ×ˢ Ioo 0 T ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hClosed
  have hDonor₁ : ENNReal.ofReal α * volume D₁ ≤
      (volume.restrict D₁) {x | 1 ≤ u (x,0)} := by
    rw [Measure.restrict_apply' (show MeasurableSet D₁ from Metric.isOpen_ball.measurableSet),
      inter_comm]
    have hD₁f : volume D₁ ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    calc
      ENNReal.ofReal α * volume D₁ = ENNReal.ofReal (α * (volume D₁).toReal) := by
        rw [ENNReal.ofReal_mul hα.le, ENNReal.ofReal_toReal hD₁f]
      _ ≤ ENNReal.ofReal (volume.real (D₁ ∩ {x | 1 ≤ u (x,0)})) :=
        ENNReal.ofReal_le_ofReal hDonor
      _ ≤ _ := ENNReal.ofReal_toReal_le
  have hRat (q : ℚ) (hcq : c < (q : ℝ)) (hqT : (q : ℝ) < T) :
      ∀ᵐ t ∂volume.restrict (Ioo 0 (q : ℝ)),
        ENNReal.ofReal β * volume D₄ ≤
          volume {x | x ∈ D₄ ∧ L*(c/(q : ℝ))^a < u (x,t)} := by
    have hq : 0 < (q : ℝ) := hc.trans hcq
    let M := (c/(q : ℝ))^a
    have hM : 0 < M := Real.rpow_pos_of_pos (div_pos hc hq) _
    have hM₁ : M ≤ 1 := by
      rw [← Real.one_rpow a]
      exact Real.rpow_le_rpow (div_nonneg hc.le hq.le) ((div_le_one₀ hq).mpr hcq.le)
        (inv_nonneg.mpr (sub_nonneg.mpr hp.le))
    have hTime : 0+c*M^(2-p.val) = (q : ℝ) := by
      dsimp only [M]
      rw [← Real.rpow_mul (div_nonneg hc.le hq.le), show a*(2-p.val) = -1 by
        dsimp only [a]
        field_simp [(sub_pos.mpr hp).ne']
        ring, Real.rpow_neg_one]
      rw [zero_add]
      field_simp
    have hClosed₁ : closure D₁ ×ˢ Icc 0 (q : ℝ) ⊆ U :=
      (Set.prod_mono (closure_mono (Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 16)))
        (Icc_subset_Icc le_rfl hqT.le)).trans hClosed
    have hNonneg₁ : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D₁ 0 (q : ℝ)), 0 ≤ u z :=
      ae_mono (Measure.restrict_mono
        (Set.prod_mono (Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 16))
          (Ioo_subset_Ioo le_rfl hqT.le)) le_rfl) hNonneg
    have hMDonor : ENNReal.ofReal α * volume D₁ ≤ (volume.restrict D₁) {x | M ≤ u (x,0)} :=
      hDonor₁.trans (measure_mono fun _ hx => hM₁.trans hx)
    have hApply := hPersist M 0 hM U A u G (fun x => u (x,0))
    rw [hTime] at hApply
    exact hApply hClosed₁ hu hNonneg₁ hInt hTrace hMDonor
  have hEnd : c * Real.log (T/c) = S := by
    rw [show T/c = Real.exp (S/c) by dsimp only [T]; field_simp, Real.log_exp]
    field_simp
  obtain ⟨B,hB,_,hWeak,hNonnegW⟩ :=
    exists_isWeakSupersolutionWith_exponential (ν := ν) (Λ := Λ) A hp hc hcT Metric.isOpen_ball hBox hu hNonneg
  rw [hEnd] at hWeak hNonnegW
  let : IsPStructure p ν Λ B := hB
  let q (τ : ℝ) := c * Real.exp (τ/c)
  let w (z : Space n × ℝ) := Real.exp (z.2/(c*(p.val-2))) * u (z.1,q z.2)
  have hFrac : ∀ᵐ t ∂volume.restrict (Ioo 0 S), β * (volume D₄).toReal ≤
      (volume {x | x ∈ D₄ ∧ L₀ < w (x,t)}).toReal := by
    filter_upwards [ae_exponential_donor_fraction hp hc hL hRat] with t ht
    have hf : volume {x | x ∈ D₄ ∧ L₀ < w (x,t)} ≠ ⊤ :=
      ne_top_of_le_ne_top Metric.isBounded_ball.measure_lt_top.ne
        (measure_mono fun _ hx => hx.1)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ.le] using ENNReal.toReal_mono hf ht
  have hFloor := hReceive (D₁₆ ×ˢ Ioo 0 S) B w _ Subset.rfl hWeak hNonnegW hFrac
  let D₂ := Metric.ball (0 : Space n) 2
  have hFloor' : ∀ᵐ z ∂volume.restrict (D₂ ×ˢ Ioo (3*S/4) S), η ≤ u (z.1,q z.2) := by
    filter_upwards [hFloor, ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo)]
      with z hz hmem
    have hden : 0 < c*(p.val-2) := mul_pos hc (sub_pos.mpr hp)
    have hAmp : Real.exp (-S/(c*(p.val-2))) ≤ Real.exp (-(z.2/(c*(p.val-2)))) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; gcongr; exact hmem.2.2.le)
    calc
      η ≤ μ := hημ
      _ ≤ Real.exp (-(z.2/(c*(p.val-2)))) * (k/2) := by
        simpa only [μ, mul_comm (k/2)] using
          mul_le_mul_of_nonneg_right hAmp (div_nonneg hk.le (by norm_num : (0:ℝ) ≤ 2))
      _ ≤ Real.exp (-(z.2/(c*(p.val-2)))) * w z :=
        mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
      _ = u (z.1,q z.2) := by simp only [w, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul]
  obtain ⟨hEmb,_,hInv⟩ := degenerateClock_map hc (3*S/4) S
  have hBack : ∀ᵐ z ∂volume.restrict (D₂ ×ˢ Ioo (q (3*S/4)) (q S)), η ≤ u z := by
    let F : Space n × ℝ → Space n × ℝ := Prod.map id q
    have hF : MeasurableEmbedding F := MeasurableEmbedding.id.prodMap hEmb
    have hMap := (hF.ae_map_iff (p := fun z => η ≤ u z)).mpr hFloor'
    dsimp only [F] at hMap
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.map_prod_map
      _ _ measurable_id hEmb.measurable, Measure.map_id] at hMap
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (Measure.AbsolutelyContinuous.rfl.prod hInv).ae_le hMap
  have hLeft : q (3*S/4) ≤ T/2 := by
    have hArg : (3*S/4)/c ≤ S/c - Real.log 2 := by
      rw [div_le_iff₀ hc, sub_mul, div_mul_cancel₀ _ hc.ne', mul_comm (Real.log 2)]
      linarith
    have hExp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hArg) hc.le
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2), ← mul_div_assoc] at hExp
    exact hExp
  exact ae_mono (Measure.restrict_mono
    (Set.prod_mono Subset.rfl (Ioo_subset_Ioo (by simpa only [mul_comm (1/2:ℝ), mul_one_div] using hLeft)
      (show T ≤ q S from le_rfl))) le_rfl) hBack

end Internal

/-- In dimension at least two, degenerate expansion of positivity for a nonnegative structural weak
supersolution on the buffered cube cylinder with an integrable right-averaged trace and a
positive initial superlevel fraction gives an almost-everywhere lower bound in the final
half-window. -/
theorem exists_degeneratePositivity (n : ℕ) (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {ν Λ α : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ η δ ε b : ℝ, η ∈ Ioo 0 1 ∧ δ ∈ Ioo 0 1 ∧ ε ∈ Ioo 0 1 ∧ ε = 1/2 ∧ 1 < b ∧
      ∀ (A : StructureOperator n), IsPStructure p ν Λ A →
        ∀ (y : Space n) (s M r : ℝ), 0 < M → 0 < r →
        ∀ (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
          IsWeakSupersolutionWith p A U u G →
          let T : ℝ := b^(p.val-2)*(η*M)^(2-p.val)*δ*r^p.val
          closure (cube (16*r) y) ×ˢ Icc s (s+T) ⊆ U →
          (∀ᵐ z ∂volume.restrict (cube (16*r) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
          RightTrace (cube r y) s u →
          α * (volume (cube r y)).toReal ≤
            volume.real (cube r y ∩ {x | M ≤ u (x,s)}) →
          ∀ᵐ z ∂volume.restrict (cube (2*r) y ×ˢ Ioo (s+T/2) (s+T)), η*M ≤ u z := by
  obtain ⟨η, δ, b, hη, hδ, hb, hP⟩ :=
    Internal.exists_degeneratePositivity_raw n hn p hp hν hΛ hα hα₁
  refine ⟨η, δ, 1/2, b, hη, hδ, by norm_num, rfl, hb, ?_⟩
  intro A hA y s M r hM hr U u G hu T hCover hNonneg hTrace hDonor
  have hT : T = (b^(p.val-2)*η^(2-p.val)*δ)*M^(2-p.val)*r^p.val := by
    dsimp only [T]
    rw [Real.mul_rpow hη.1.le hM.le]
    ring
  have hApply := hP A hA y s M r hM hr U u G hu
  dsimp only at hApply
  rw [← hT, one_div, inv_mul_eq_div] at hApply
  exact hApply hCover hNonneg hTrace.1 hTrace.2.2 hDonor

/-- For p > 2 in dimension at least two and initial share α in (0, 1), specialize the expansion of
positivity to the p-Laplacian. -/
example {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (α : ℝ) (hα : 0 < α) (hα₁ : α < 1) :
    type_of% (Regularity.Internal.Resolutivity.Regularity.dr6_parent
      (show 1 ≤ n by omega) p hp α hα hα₁) := by
  obtain ⟨η, δ, ε, b, hη, hδ, hε, _, hb, hP⟩ :=
    exists_degeneratePositivity n hn p hp (ν := 1) (Λ := 1) zero_lt_one zero_lt_one hα hα₁.le
  refine ⟨η, δ, ε, b, hη.1, hη.2, hδ.1, hδ.2, hε.1, hε.2, hb, ?_⟩
  intro y s M r hM hr U u hU T hu hCover hN hI hTrace hDonor
  obtain ⟨G, hG⟩ := (isWeakSupersolution_pLaplace_of_isOpen hU).2 hu
  let D := cube r y
  have hBall : D = Metric.ball y r :=
    Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball (by omega) hr y
  have hD : MeasurableSet D := hBall ▸ Metric.isOpen_ball.measurableSet
  have hDF : volume D ≠ ⊤ := by
    rw [hBall]
    exact Metric.isBounded_ball.measure_lt_top.ne
  change ENNReal.ofReal α * volume D ≤ volume.restrict D {x | M ≤ u (x,s)} at hDonor
  rw [Measure.restrict_apply' hD, inter_comm] at hDonor
  have hFin : volume (D ∩ {x | M ≤ u (x,s)}) ≠ ⊤ :=
    ne_top_of_le_ne_top hDF (measure_mono inter_subset_left)
  have hReal := ENNReal.toReal_mono hFin hDonor
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le] at hReal
  have hT : 0 < T :=
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _)
      (Real.rpow_pos_of_pos (mul_pos hη.1 hM) _)) hδ.1) (Real.rpow_pos_of_pos hr _)
  have hFinite := (Internal.rightTrace_iff_rawRightTrace hG (by omega) y hr hT hCover hI).mpr hTrace
  exact hP _ (isPStructure_pLaplace p) y s M r hM hr U u G hG hCover hN hFinite hReal

/-- At the capped lower-level test, coercivity bounds the actual self-pairing with the sign from the
negative gradient, using `eq:coefficient-growth` (forthcoming revision of arXiv:2610.26466). -/
theorem capped_spatial_pairing_le {n : ℕ} (p : Exponent) (ν k M r η : ℝ)
    (F G B : HilbertVec n) (hη : 0 ≤ η) (hcoercive : ν*‖G‖^p.val ≤ inner ℝ F G) :
    inner ℝ F (η • (if k-M < r ∧ r < k then -G else 0) +
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r) • B) ≤
      -η*(if k-M < r ∧ r < k then ν*‖G‖^p.val else 0) +
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r) * inner ℝ F B := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  split_ifs with h
  · rw [inner_neg_right, mul_neg]
    simpa only [neg_mul] using
      add_le_add_left (neg_le_neg (mul_le_mul_of_nonneg_left hcoercive hη))
        (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r) * inner ℝ F B)
  · simp only [inner_zero_right, mul_zero, zero_add, le_refl]

/-- Structural active-band Young absorption. The inactive-cap term keeps the actual flux norm for
the subsequent dominated limit. The constant uses the bounds in `eq:coefficient-growth` (forthcoming
revision of arXiv:2610.26466). -/
theorem exists_capped_flux_absorption_constant (p : Exponent) (q ν Λ : ℝ)
    (hq : p.val ≤ q) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F G d : HilbertVec n) (k r M z θ : ℝ),
      ‖F‖ ≤ Λ*‖G‖^(p.val-1) → 0 < M → 0 ≤ z → 0 ≤ θ → θ ≤ 1 →
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)*(θ*q*z^(q-1))*inner ℝ F d ≤
        (ν/2)*(if k-M < r ∧ r < k then ‖G‖^p.val else 0)*(z^q*θ)+
        C*(max (k-r) 0)^p.val*z^(q-p.val)*‖d‖^p.val*θ+
        (if M ≤ max (k-r) 0 then M*‖F‖*‖q*z^(q-1)*‖d‖‖ else 0) := by
  obtain ⟨C₀,hC₀,hY⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_cutoff_young_constant p q hq
  let C := ν*C₀*(Λ/ν)^p.val
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n F G d k r M z θ hF hM hz hθ hθ1
  have hq0 : 0 ≤ q := (p.pos.trans_le hq).le
  have hzpow := Real.rpow_nonneg hz (q-1)
  have hw : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r) := le_min hM.le (le_max_right _ _)
  have hcross := mul_le_mul_of_nonneg_left (real_inner_le_norm F d)
    (mul_nonneg hw (mul_nonneg (mul_nonneg hθ hq0) hzpow))
  have herror : 0 ≤ C*(max (k-r) 0)^p.val*z^(q-p.val)*‖d‖^p.val*θ := by positivity
  by_cases hband : k-M < r ∧ r < k
  · have hkw : 0 < k-r := sub_pos.mpr hband.2
    have hkm : k-r < M := by linarith only [hband.1]
    have hnotail : ¬ M ≤ max (k-r) 0 := by rw [max_eq_left hkw.le]; exact not_le.mpr hkm
    rw [if_pos hband,if_neg hnotail,add_zero]
    have hcap : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)=max (k-r) 0 :=
      min_eq_right (by rw [max_eq_left hkw.le]; exact hkm.le)
    rw [hcap]
    rw [hcap] at hcross
    have hscale : 0 < Λ/ν := div_pos hΛ hν
    have hy := hY ((Λ/ν)*max (k-r) 0) ‖G‖ z ‖d‖
      (mul_nonneg hscale.le (le_max_right _ _)) (norm_nonneg _) hz (norm_nonneg _)
    rw [Real.mul_rpow hscale.le (le_max_right _ _)] at hy
    have hy' := mul_le_mul_of_nonneg_right hy (mul_nonneg hν.le hθ)
    have hCoeff : ν * (Λ/ν) = Λ := by field_simp
    calc
      _ ≤ max (k-r) 0*(θ*q*z^(q-1))*(‖F‖*‖d‖) := hcross
      _ ≤ max (k-r) 0*(θ*q*z^(q-1))*((Λ*‖G‖^(p.val-1))*‖d‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF (norm_nonneg _)) (by positivity)
      _ = (q*((Λ/ν)*max (k-r) 0)*‖G‖^(p.val-1)*z^(q-1)*‖d‖)*(ν*θ) := by
        calc
          _ = (ν*(Λ/ν)) * (max (k-r) 0*(θ*q*z^(q-1))*(‖G‖^(p.val-1)*‖d‖)) := by
            rw [hCoeff]; ring
          _ = _ := by ring
      _ ≤ ((1/2:ℝ)*z^q*‖G‖^p.val+
          C₀*((Λ/ν)^p.val*(max (k-r) 0)^p.val)*z^(q-p.val)*‖d‖^p.val)*(ν*θ) := hy'
      _ = _ := by dsimp [C]; ring
  · rw [if_neg hband, mul_zero,zero_mul,zero_add]
    by_cases ht : M ≤ max (k-r) 0
    · rw [if_pos ht]
      have hc : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)=M := min_eq_left ht
      have hb0 : 0 ≤ q*z^(q-1)*‖d‖ := by positivity
      have heq : M*(θ*q*z^(q-1))*(‖F‖*‖d‖)=
          θ*(M*‖F‖*‖q*z^(q-1)*‖d‖‖) := by
        rw [Real.norm_eq_abs,abs_of_nonneg hb0]; ring
      rw [hc]
      rw [hc,heq] at hcross
      exact hcross.trans ((mul_le_of_le_one_left (by positivity) hθ1).trans (le_add_of_nonneg_left herror))
    · rw [if_neg ht,add_zero]
      have hz0 : max (k-r) 0=0 := by
        by_contra hne
        have hp : 0 < max (k-r) 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
        have hkr : r < k := by
          by_contra hr
          rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hr))] at hp
          exact (lt_irrefl 0) hp
        have hlt : k-r < M := (le_max_left _ _).trans_lt (lt_of_not_ge ht)
        exact hband ⟨by linarith only [hlt],hkr⟩
      have hc : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-r)=0 := by
        change min M (max (k-r) 0)=0
        rw [hz0,min_eq_right hM.le]
      rw [hc,zero_mul,zero_mul]
      exact herror

end PParabolic.Coefficient.Continuity
