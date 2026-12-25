/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Equation.Weak.WeakMinLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PParabolic.Equation.Scaling.Equation
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
public import PParabolic.Equation.Weak.AveragedResidual.Quotient
public import PParabolic.Equation.Weak.Renormalized.RawAverages
import PParabolic.Regularity.Caccioppoli.Young
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Weak.Renormalized.StateBounds
import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
import PParabolic.Equation.Weak.Renormalized.GradientLimits
import Mathlib.MeasureTheory.Integral.Average
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import PParabolic.Analysis.LpSections
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate
namespace Wiener.LocalEnergy.Degenerate.Raw
end Wiener.LocalEnergy.Degenerate.Raw
namespace Wiener.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen
end Wiener.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff NNReal
namespace Wiener.LocalEnergy.Degenerate

/-- The source persistence time gives the positive prefactor for the
exponential time transport. -/
private theorem exists_exponential_transport_persistence_constant {n : ℕ}
    (_hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp : 2 < p.val) :
    ∃ cp : ℝ, 0 < cp := by
  obtain ⟨C,hC,_hPersistence⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_persistence_constant n _hn p _hp
  exact ⟨C⁻¹, inv_pos.mpr hC⟩

/-- The logarithmic time chart in the exponential supersolution transform has
the stated inverse, Jacobian, and nonlinear amplitude balance. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities (p N κ : ℝ) (hp : 2 < p)
    (hN : 0 < N) (hκ : 0 < κ) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
    let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    (∀ s : ℝ, HasDerivAt q (N^(2-p)*Real.exp (κ*(p-2)*s)) s ∧ Θ (q s)=s ∧
      N⁻¹*Real.exp (κ*s)*(N^(2-p)*Real.exp (κ*(p-2)*s)) =
        (N⁻¹*Real.exp (κ*s))^(p-1) ∧
      1+(κ*(p-2))*N^(p-2)*q s=Real.exp (κ*(p-2)*s)) ∧
    (∀ t : ℝ, 0 < t → q (Θ t)=t) := by
  let α := κ*(p-2)
  let Θ := fun t : ℝ => Real.log (1+α*N^(p-2)*t)/α
  let q := fun s : ℝ => (Real.exp (α*s)-1)/(α*N^(p-2))
  have hp2 : 0 < p-2 := by linarith
  have hα : 0 < α := by dsimp [α]; exact mul_pos hκ hp2
  have hNpow : 0 < N^(p-2) := Real.rpow_pos_of_pos hN _
  have hden : 0 < α*N^(p-2) := mul_pos hα hNpow
  have hnexp : N^(2-p) = (N^(p-2))⁻¹ := by
    rw [show 2-p = -(p-2) by ring, Real.rpow_neg hN.le]
  have hqder (s : ℝ) : HasDerivAt q (N^(2-p)*Real.exp (α*s)) s := by
    have hlin : HasDerivAt (fun t : ℝ => α*t) α s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul α
    have he := (Real.hasDerivAt_exp (α*s)).comp s hlin
    have hraw := (he.sub_const 1).mul_const (α*N^(p-2))⁻¹
    have hder : Real.exp (α*s)*α*(α*N^(p-2))⁻¹ = N^(2-p)*Real.exp (α*s) := by
      rw [hnexp]
      field_simp [ne_of_gt hα, ne_of_gt hNpow]
    rw [hder] at hraw
    simpa only [Function.comp_apply, id_eq, q, div_eq_mul_inv] using hraw
  have htheta (s : ℝ) : Θ (q s)=s := by
    have harg : 1+α*N^(p-2)*q s=Real.exp (α*s) := by
      dsimp [q]
      field_simp [ne_of_gt hden]
      ring
    change Real.log (1+α*N^(p-2)*q s)/α=s
    rw [harg, Real.log_exp]
    field_simp [ne_of_gt hα]
  have hprod (s : ℝ) :
      N⁻¹*Real.exp (κ*s)*(N^(2-p)*Real.exp (α*s)) =
        (N⁻¹*Real.exp (κ*s))^(p-1) := by
    let a := N⁻¹*Real.exp (κ*s)
    have ha : 0 < a := by dsimp [a]; positivity
    have hlog : Real.log a = -Real.log N+κ*s := by
      dsimp [a]
      rw [Real.log_mul (inv_ne_zero hN.ne') (Real.exp_ne_zero _), Real.log_inv,
        Real.log_exp]
    have hinv : N⁻¹ = Real.exp (-Real.log N) := by
      rw [Real.exp_neg, Real.exp_log hN]
    have hpower : a^(p-1)=Real.exp ((-Real.log N+κ*s)*(p-1)) := by
      rw [Real.rpow_def_of_pos ha, hlog]
    have hscale : a*(N^(2-p)*Real.exp (α*s)) =
        Real.exp ((-Real.log N+κ*s)*(p-1)) := by
      rw [show N^(2-p)=Real.exp (Real.log N*(2-p)) by
        rw [Real.rpow_def_of_pos hN]]
      dsimp [a]
      rw [hinv]
      calc
        _ = Real.exp (-Real.log N+κ*s + (Real.log N*(2-p)+α*s)) := by
          simp only [← Real.exp_add]
        _ = Real.exp ((-Real.log N+κ*s)*(p-1)) := by
          congr 1
          dsimp [α]
          ring
    rw [show N⁻¹*Real.exp (κ*s)=a by rfl, hpower]
    exact hscale
  refine ⟨?_ , ?_⟩
  · intro s
    refine ⟨hqder s, htheta s, hprod s, ?_⟩
    dsimp [q, α]
    field_simp [ne_of_gt hden]
    ring
  · intro t ht
    have harg : 1+α*N^(p-2)*t>0 := by
      have : 0 < α*N^(p-2)*t := mul_pos hden ht
      linarith
    have hlog : Real.exp (Real.log (1+α*N^(p-2)*t))=1+α*N^(p-2)*t :=
      Real.exp_log harg
    change (Real.exp (α*(Real.log (1+α*N^(p-2)*t)/α))-1)/(α*N^(p-2))=t
    rw [show α*(Real.log (1+α*N^(p-2)*t)/α)=
      Real.log (1+α*N^(p-2)*t) by field_simp [ne_of_gt hα]]
    rw [hlog]
    field_simp [ne_of_gt hden]
    ring

/-- Multiplying a smooth factor supported in the smoothness region extends a
smooth-on-that-region factor by zero without losing global smoothness. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_mul_of_supported_factor_all {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set X} (hS : IsOpen S) {f q : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) (hq : ContDiff ℝ ∞ q)
    (hsq : tsupport q ⊆ S) : ContDiff ℝ ∞ (fun x => q x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ S
  · exact hq.contDiffAt.mul (hf.contDiffAt (hS.mem_nhds hx))
  · have hnx : x ∉ tsupport q := fun h => hx (hsq h)
    have heq : (fun y => q y * f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- A compact smooth factor localizes a function smooth only on an open
neighborhood of its support, producing a literal smooth test. -/
private theorem smoothTest_of_supported_product {n : ℕ}
    {U S : Set (PParabolic.Space n × ℝ)} (hS : IsOpen S) {f q : PParabolic.Space n × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) (hq : ContDiff ℝ ∞ q)
    (hqs : tsupport q ⊆ S) (hqc : HasCompactSupport q)
    (hqu : tsupport q ⊆ U) :
    (fun x => q x * f x) ∈ PParabolic.Analysis.smoothTestSubmodule U := by
  change ContDiff ℝ ∞ (fun x => q x * f x) ∧
    HasCompactSupport (fun x => q x * f x) ∧ tsupport (fun x => q x * f x) ⊆ U
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_mul_of_supported_factor_all hS hf hq hqs, hqc.mul_right, ?_⟩
  exact tsupport_mul_subset_left.trans hqu

/-- Compact-test weak integrands are integrable on the arbitrary original open
domain from the literal local-energy component of the raw carrier. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen.integrable_weakIntegrand_compact_test {n : ℕ}
    {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hK : IsCompact (tsupport φ))
    (hφU : tsupport φ ⊆ U) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) := by
  let K := tsupport φ
  let μ := volume.restrict K
  have hKU : K ⊆ U := hφU
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨huK, hFK⟩ := hu.integrableOn_compact hU hK hKU
  have hdt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) ∞ μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hcφ ∞ volume).restrict K
  have hgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) ∞ μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hφ hcφ ∞ volume).restrict K
  have hGm : AEStronglyMeasurable G μ :=
    hu.2.1.mono_measure (Measure.restrict_mono hKU le_rfl)
  have hum : AEStronglyMeasurable u μ :=
    hu.1.mono_measure (Measure.restrict_mono hKU le_rfl)
  have hdtm : AEStronglyMeasurable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) μ := hdt.aestronglyMeasurable
  have hgradm : AEStronglyMeasurable (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ) μ := hgrad.aestronglyMeasurable
  have htimeM : AEStronglyMeasurable
      (fun y => -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) μ := hum.neg.mul hdtm
  have htimeI : Integrable
      (fun y => -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) μ := by
    apply (huK.norm.mul_of_top_right hdt.norm).mono' htimeM
    filter_upwards with y
    rw [norm_mul, norm_neg]
    exact le_of_eq (mul_comm _ _)
  have hfluxM : AEStronglyMeasurable
      (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) μ :=
    ((PParabolic.Equation.Internal.continuous_pFlux p).comp_aestronglyMeasurable hGm).inner hgradm
  have hfluxI : Integrable
      (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) μ := by
    apply (hFK.mul_of_top_right hgrad.norm).mono' hfluxM
    filter_upwards with y
    exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  have hiK : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) μ := by
    change Integrable
      (fun y => -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) μ
    exact htimeI.add hfluxI
  have hs : Function.support (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) ⊆ K := by
    intro y hy
    by_contra hny
    exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ hny)
  have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) volume := by
    apply (integrableOn_iff_integrable_of_support_subset hs).mp
    simpa only [IntegrableOn, μ, K] using hiK
  exact hglobal.mono_measure Measure.restrict_le_self

/-- Pointwise algebra for the exponential transport of the literal weak
integrand. The hypotheses are the chain-rule identities for its pulled-back
test; the conclusion records the reaction term and the exact Jacobian. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_weakIntegrand_balance_pointwise {n : ℕ}
    (p : PParabolic.Exponent) (κ a jac : ℝ) (ha : 0 < a)
    (hjac : jac = a ^ (p.val - 2))
    (u : ℝ) (G : PParabolic.HilbertVec n)
    (φ ψ : PParabolic.Space n × ℝ → ℝ) (x : PParabolic.Space n) (s t : ℝ)
    (hdt : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t) =
      (a / jac) * (κ * φ (x,s) + PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,s)))
    (hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ (x,t) =
      a • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,s)) :
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun _ => a * u) (fun _ => a • G) φ (x,s) =
      jac * PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun _ => u) (fun _ => G) ψ (x,t) +
        κ * (a * u) * φ (x,s) := by
  have hscale : jac * a = a ^ (p.val - 1) := by
    calc
      jac * a = a ^ (p.val - 2) * a := by rw [hjac]
      _ = a ^ (p.val - 2) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ ((p.val - 2) + 1) := (Real.rpow_add ha _ _).symm
      _ = a ^ (p.val - 1) := by congr 1; ring
  have hjacpos : 0 < jac := by rw [hjac]; exact Real.rpow_pos_of_pos ha _
  rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hdt, hgrad,
    PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p ha]
  rw [real_inner_smul_left, real_inner_smul_right, ← hscale]
  field_simp [ne_of_gt hjacpos]
  ring

/-- The identity for the weak integral gives the raw transformed supersolution
sign and the advertised upper bound for the reaction contribution. -/
private theorem exponential_transport_reaction_signs {I₀ Iᵥ R : ℝ}
    (hbalance : Iᵥ = I₀ + R) (hsource : 0 ≤ I₀) (hreaction : 0 ≤ R) :
    0 ≤ Iᵥ ∧ R ≤ Iᵥ := by
  rw [hbalance]
  constructor <;> linarith

/-- The normalized height threshold is exactly the original positive level. -/
private theorem exponential_transport_height_level_iff {c v : ℝ} (hc : 0 < c) :
    c < v ↔ 1 < c⁻¹ * v := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h (inv_pos.mpr hc)
    simpa [hc.ne'] using this
  · intro h
    have := mul_lt_mul_of_pos_left h hc
    simpa [hc.ne', mul_assoc] using this

/-- Multiplication by a pointwise nonnegative amplitude preserves an AE
nonnegative representative; map nonsingularity is isolated in the input AE fact. -/
private theorem ae_nonneg_mul_amplitude {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a f : α → ℝ) (ha : ∀ x, 0 ≤ a x) (hf : 0 ≤ᵐ[μ] f) :
    0 ≤ᵐ[μ] fun x => a x * f x := by
  filter_upwards [hf] with x hx
  exact mul_nonneg (ha x) hx

/-- One-dimensional nonlinear time substitution on the exact image interval.
The formula is valid for integrable or nonintegrable functions, with the
Lebesgue integral convention on both sides. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integral_nonlinear_time_change {a b c d : ℝ} {f f' g : ℝ → ℝ}
    (himage : f '' Ioo a b = Ioo c d)
    (hderiv : ∀ s ∈ Ioo a b, HasDerivWithinAt f (f' s) (Ioo a b) s)
    (hinj : Set.InjOn f (Ioo a b))
    (hpos : ∀ s ∈ Ioo a b, 0 < f' s) :
    (∫ t in Ioo c d, g t) = ∫ s in Ioo a b, f' s * g (f s) := by
  rw [← himage]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hderiv hinj g]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro s hs
  change |f' s| • g (f s) = f' s * g (f s)
  rw [abs_of_pos (hpos s hs), smul_eq_mul]

/-- The exponential chart maps the precise transformed open time interval onto
the source interval and is strictly increasing there. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_interval_image (p N κ L : ℝ)
    (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) (hL : 0 < L) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
    let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    let b := Θ L
    0 < b ∧ q '' Ioo 0 b = Ioo 0 L ∧ StrictMono q := by
  let α := κ*(p-2)
  let Θ := fun t : ℝ => Real.log (1+α*N^(p-2)*t)/α
  let q := fun s : ℝ => (Real.exp (α*s)-1)/(α*N^(p-2))
  have hclock := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p N κ hp hN hκ
  have hderiv (s : ℝ) : HasDerivAt q (N^(2-p)*Real.exp (α*s)) s := by
    exact (hclock.1 s).1
  have hqt (t : ℝ) (ht : 0 < t) : q (Θ t) = t := by
    simpa [q, Θ, α] using hclock.2 t ht
  have hstrict : StrictMono q := strictMono_of_deriv_pos fun s => by
    rw [(hderiv s).deriv]
    exact mul_pos (Real.rpow_pos_of_pos hN _) (Real.exp_pos _)
  have hq0 : q 0 = 0 := by simp [q]
  have hqb : q (Θ L) = L := hqt L hL
  have hb : 0 < Θ L := by
    by_contra hnot
    have hle : Θ L ≤ 0 := le_of_not_gt hnot
    have hmono := hstrict.monotone hle
    rw [hqb, hq0] at hmono
    linarith
  have himage : q '' Ioo 0 (Θ L) = Ioo 0 L := by
    apply Set.Subset.antisymm
    · have hsub := hstrict.image_Ioo_subset (a := 0) (b := Θ L)
      simpa only [hq0, hqb] using hsub
    · intro y hy
      rcases hy with ⟨hy0, hyL⟩
      refine ⟨Θ y, ?_, hqt y hy0⟩
      constructor
      · by_contra hnot
        have hle : Θ y ≤ 0 := le_of_not_gt hnot
        have hmono := hstrict.monotone hle
        rw [hqt y hy0, hq0] at hmono
        linarith
      · by_contra hnot
        have hle : Θ L ≤ Θ y := le_of_not_gt hnot
        have hmono := hstrict.monotone hle
        rw [hqb, hqt y hy0] at hmono
        linarith
  refine ⟨?_, ?_, hstrict⟩
  · change 0 < Θ L
    exact hb
  · change q '' Ioo 0 (Θ L) = Ioo 0 L
    exact himage

/-- Exact one-dimensional Lebesgue change of variables for the nonlinear
exponential time clock, with `dt = N^(2-p) exp(κ(p-2)s) ds`. -/
private theorem exponential_transport_time_integral_change (p N κ S L : ℝ)
    (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) (hL : 0 < L)
    (g : ℝ → ℝ) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
    let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    let b := Θ L
    (∫ t in Ioo S (S+L), g t) =
      ∫ s in Ioo 0 b, N^(2-p)*Real.exp (κ*(p-2)*s) * g (S+q s) := by
  let α := κ*(p-2)
  let Θ := fun t : ℝ => Real.log (1+α*N^(p-2)*t)/α
  let q := fun s : ℝ => (Real.exp (α*s)-1)/(α*N^(p-2))
  let b := Θ L
  obtain ⟨hb, hqimage, hqstrict⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_interval_image p N κ L hp hN hκ hL
  let f := fun s : ℝ => S+q s
  have himage : f '' Ioo 0 b = Ioo S (S+L) := by
    change (fun s => S+q s) '' Ioo 0 b = Ioo S (S+L)
    have hqimage' : q '' Ioo 0 b = Ioo 0 L := by
      simpa [q, b, Θ, α] using hqimage
    calc
      (fun s => S+q s) '' Ioo 0 b = (fun y => S+y) '' (q '' Ioo 0 b) := by
        rw [image_image]
      _ = (fun y => S+y) '' Ioo 0 L := by rw [hqimage']
      _ = Ioo S (S+L) := by
        ext t
        simp only [mem_image, mem_Ioo]
        constructor
        · rintro ⟨y, ⟨hyS, hyL⟩, rfl⟩
          constructor
          · linarith
          · linarith
        · rintro ⟨htS, htL⟩
          refine ⟨t-S, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  have hderiv (s : ℝ) : HasDerivAt f (N^(2-p)*Real.exp (α*s)) s := by
    exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p N κ hp hN hκ).1 s |>.1 |>.const_add S
  have hinj : Set.InjOn f (Ioo 0 b) := by
    intro x hx y hy hxy
    apply hqstrict.injective
    exact add_left_cancel hxy
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integral_nonlinear_time_change himage
      (fun s hs => (hderiv s).hasDerivWithinAt) hinj
      (fun s hs => mul_pos (Real.rpow_pos_of_pos hN _) (Real.exp_pos _))

/-- Product-measure version of the exponential time substitution. The two
integrability premises are the exact source and transformed compact-support
integrability obligations; Fubini reduces the identity to the scalar chart. -/
private theorem exponential_transport_product_time_integral_change {n : ℕ}
    (p N κ S L : ℝ) (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) (hL : 0 < L)
    (F : PParabolic.Space n × ℝ → ℝ)
    (hsource : Integrable F (volume.prod (volume.restrict (Ioo S (S+L)))))
    (htransformed : Integrable
      (fun z => N^(2-p)*Real.exp (κ*(p-2)*z.2)*F (z.1,
        S+(Real.exp (κ*(p-2)*z.2)-1)/(κ*(p-2)*N^(p-2))))
      (volume.prod (volume.restrict (Ioo 0
        (Real.log (1+κ*(p-2)*N^(p-2)*L)/(κ*(p-2))))))) :
    (∫ z, F z ∂(volume.prod (volume.restrict (Ioo S (S+L))))) =
      ∫ z, N^(2-p)*Real.exp (κ*(p-2)*z.2)*F (z.1,
        S+(Real.exp (κ*(p-2)*z.2)-1)/(κ*(p-2)*N^(p-2)))
        ∂(volume.prod (volume.restrict (Ioo 0
          (Real.log (1+κ*(p-2)*N^(p-2)*L)/(κ*(p-2)))))) := by
  rw [integral_prod F hsource, integral_prod _ htransformed]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [Function.comp_apply] using
    exponential_transport_time_integral_change p N κ S L hp hN hκ hL
      (fun t => F (x,t))

/-- Chain rule for a scalar amplitude times a scalar time-chart pullback.
The two evaluations are the actual time and spatial directions used by the
weak-test definitions. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.scalar_time_chart_product_fderiv {n : ℕ}
    (a θ : ℝ → ℝ) (φ : PParabolic.Space n × ℝ → ℝ) (x : PParabolic.Space n) (t : ℝ)
    (ha : DifferentiableAt ℝ a t) (hθ : DifferentiableAt ℝ θ t)
    (hφ : DifferentiableAt ℝ φ (x,θ t)) :
    fderiv ℝ (fun z : PParabolic.Space n × ℝ => a z.2 * φ (z.1,θ z.2)) (x,t) (0,1) =
      deriv a t * φ (x,θ t) +
        a t * (deriv θ t * fderiv ℝ φ (x,θ t) (0,1)) ∧
    (∀ i : Fin n,
      fderiv ℝ (fun z : PParabolic.Space n × ℝ => a z.2 * φ (z.1,θ z.2)) (x,t)
          (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
        a t * fderiv ℝ φ (x,θ t) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) := by
  let m : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,θ z.2)
  let A : PParabolic.Space n × ℝ → ℝ := fun z => a z.2
  let P : PParabolic.Space n × ℝ → ℝ := fun z => φ (m z)
  have hm : DifferentiableAt ℝ m (x,t) :=
    differentiableAt_fst.prodMk (hθ.comp (x,t)
      (differentiableAt_snd : DifferentiableAt ℝ (fun z : PParabolic.Space n × ℝ => z.2) (x,t)))
  have hA : DifferentiableAt ℝ A (x,t) := ha.comp (x,t)
    (differentiableAt_snd : DifferentiableAt ℝ (fun z : PParabolic.Space n × ℝ => z.2) (x,t))
  have hP : DifferentiableAt ℝ P (x,t) := hφ.comp (x,t) hm
  have hmder (v : PParabolic.Space n × ℝ) :
      fderiv ℝ m (x,t) v = (v.1, deriv θ t * v.2) := by
    dsimp [m]
    rw [show (fun z : PParabolic.Space n × ℝ => (z.1,θ z.2)) =
      (fun z => (z.1,(θ ∘ Prod.snd) z)) by rfl]
    rw [DifferentiableAt.fderiv_prodMk differentiableAt_fst
      (hθ.comp (x,t)
        (differentiableAt_snd : DifferentiableAt ℝ (fun z : PParabolic.Space n × ℝ => z.2) (x,t)))]
    simp only [ContinuousLinearMap.prod_apply, fderiv_fst]
    have hθsnd : fderiv ℝ (θ ∘ Prod.snd) (x,t) =
        (fderiv ℝ θ t).comp (fderiv ℝ Prod.snd (x,t)) :=
      (hθ.hasFDerivAt.comp (x,t)
        (differentiableAt_snd : DifferentiableAt ℝ (fun z : PParabolic.Space n × ℝ => z.2) (x,t)).hasFDerivAt).fderiv
    rw [hθsnd]
    simp only [ContinuousLinearMap.comp_apply, fderiv_snd]
    rw [fderiv_eq_smul_deriv]
    simp [smul_eq_mul, mul_comm]
  have hAder (v : PParabolic.Space n × ℝ) :
      fderiv ℝ A (x,t) v = deriv a t * v.2 := by
    dsimp [A]
    rw [show (fun z : PParabolic.Space n × ℝ => a z.2) = (a ∘ Prod.snd) by rfl]
    have hasnd : fderiv ℝ (a ∘ Prod.snd) (x,t) =
        (fderiv ℝ a t).comp (fderiv ℝ Prod.snd (x,t)) :=
      (ha.hasFDerivAt.comp (x,t)
        (differentiableAt_snd : DifferentiableAt ℝ (fun z : PParabolic.Space n × ℝ => z.2) (x,t)).hasFDerivAt).fderiv
    rw [hasnd]
    simp only [ContinuousLinearMap.comp_apply, fderiv_snd]
    rw [fderiv_eq_smul_deriv]
    simp [smul_eq_mul, mul_comm]
  have hPder (v : PParabolic.Space n × ℝ) :
      fderiv ℝ P (x,t) v =
        fderiv ℝ φ (x,θ t) (v.1,deriv θ t*v.2) := by
    dsimp [P,m]
    have hcomp : fderiv ℝ (φ ∘ (fun z : PParabolic.Space n × ℝ => (z.1,θ z.2))) (x,t) =
        (fderiv ℝ φ (x,θ t)).comp
          (fderiv ℝ (fun z : PParabolic.Space n × ℝ => (z.1,θ z.2)) (x,t)) :=
      (hφ.hasFDerivAt.comp (x,t) hm.hasFDerivAt).fderiv
    change fderiv ℝ (φ ∘ m) (x,t) v = _
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hmder]
  have hprod (v : PParabolic.Space n × ℝ) :
      fderiv ℝ (fun z : PParabolic.Space n × ℝ => A z * P z) (x,t) v =
        A (x,t) * fderiv ℝ P (x,t) v + P (x,t) * fderiv ℝ A (x,t) v := by
    rw [fderiv_fun_mul hA hP]
    simp only [add_apply, smul_apply, smul_eq_mul]
  constructor
  · have h := hprod (0,1)
    rw [hAder, hPder] at h
    dsimp [A,P,m] at h
    have hlin : fderiv ℝ φ (x,θ t) (0,deriv θ t) =
        deriv θ t * fderiv ℝ φ (x,θ t) (0,1) := by
      have hv : ((0 : PParabolic.Space n),deriv θ t) =
          deriv θ t • ((0 : PParabolic.Space n),(1 : ℝ)) := by
        ext <;> simp [smul_eq_mul]
      rw [hv, map_smul]
      simp [smul_eq_mul]
    simp only [mul_one] at h
    rw [hlin] at h
    linear_combination h
  · intro i
    have h := hprod (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [hAder, hPder] at h
    dsimp [A,P,m] at h
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h

/-- The actual logarithmic pullback of a compact transformed test has a
globally smooth, compactly supported zero extension in the original open
domain. The time cutoff is identically one on the pulled-back test support,
so the pointwise formula is unchanged. -/
private theorem exists_exponential_transport_compact_test {n : ℕ}
    (p N κ S H : ℝ) (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H)
    {U : Set (PParabolic.Space n × ℝ)} (_hU : IsOpen U)
    (hUbox : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U)
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0
        (Real.log (1+κ*(p-2)*N^(p-2)*(H-S))/(κ*(p-2))))) :
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z, ψ.val z = if S < z.2 then
        N⁻¹*Real.exp (κ*(Real.log (1+κ*(p-2)*N^(p-2)*(z.2-S))/(κ*(p-2)))) *
          φ.val (z.1,Real.log (1+κ*(p-2)*N^(p-2)*(z.2-S))/(κ*(p-2))) else 0) ∧
      (∀ z, S < z.2 →
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z =
          fderiv ℝ (fun y : PParabolic.Space n × ℝ =>
            (N⁻¹*Real.exp (κ*(Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2))))) *
              φ.val (y.1,Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2)))) z (0,1) ∧
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z =
          PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ (fun y : PParabolic.Space n × ℝ =>
            (N⁻¹*Real.exp (κ*(Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2))))) *
              φ.val (y.1,Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2)))) z
                (PParabolic.FunctionSpaces.Internal.basisVec i,0))) := by
  let α := κ*(p-2)
  let β := N^(p-2)
  let Θ := fun t : ℝ => Real.log (1+α*β*t)/α
  let q := fun s : ℝ => (Real.exp (α*s)-1)/(α*β)
  let L := H-S
  let b := Θ L
  let UV := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 b
  have hα : 0 < α := by dsimp [α]; exact mul_pos hκ (by linarith)
  have hβ : 0 < β := by dsimp [β]; exact Real.rpow_pos_of_pos hN _
  have hL : 0 < L := by dsimp [L]; linarith
  have hclock := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p N κ hp hN hκ
  have himageClock := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_interval_image p N κ L hp hN hκ hL
  have hb : 0 < b := by simpa [b, Θ, L, α, β] using himageClock.1
  have hqimage : q '' Ioo 0 b = Ioo 0 L := by
    simpa [q, b, Θ, L, α, β] using himageClock.2.1
  have hqTheta (t : ℝ) (ht : 0 < t) : q (Θ t) = t := by
    simpa [q, Θ, α, β] using hclock.2 t ht
  have hThetaq (s : ℝ) : Θ (q s) = s := by
    simpa [q, Θ, α, β] using (hclock.1 s).2.1
  have hUVU : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo S H ⊆ U := by
    intro z hz
    exact hUbox ⟨hz.1, ⟨lt_trans hS hz.2.1, hz.2.2⟩⟩
  let K := tsupport φ.val
  have hK : IsCompact K := φ.property.2.1
  have hKUV : K ⊆ UV := φ.property.2.2
  let toSource : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,S+q z.2)
  let Ksource := toSource '' K
  have htoSource : Continuous toSource := by fun_prop
  have hKsource : IsCompact Ksource := hK.image htoSource
  have hKsourceUV : Ksource ⊆ PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo S H := by
    rintro z ⟨y,hy,rfl⟩
    have hyUV := hKUV hy
    have hqy : q y.2 ∈ Ioo 0 L := by
      exact hqimage ▸ ⟨y.2, hyUV.2, rfl⟩
    refine ⟨hyUV.1, ?_⟩
    constructor <;> linarith [hqy.1, hqy.2]
  have hKsourceU : Ksource ⊆ U := hKsourceUV.trans hUVU
  let Ktime := Prod.snd '' Ksource
  have hKtime : IsCompact Ktime := hKsource.image continuous_snd
  have hKtimeS : Ktime ⊆ Ioi S := by
    rintro t ⟨z,hz,rfl⟩
    exact (hKsourceUV hz).2.1
  obtain ⟨χ,hχsmooth,hχcompact,hχsupport,_hχrange,hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKtime isOpen_Ioi hKtimeS
  have hχone' : ∀ t ∈ Ktime, χ t = 1 := hχone.self_of_nhdsSet
  let St : Set (PParabolic.Space n × ℝ) := Set.univ ×ˢ Ioi S
  have hArg0Cont : ContDiff ℝ ∞ (fun t : ℝ => 1+α*β*t) := by fun_prop
  have hTheta0 : ContDiffOn ℝ ∞ Θ (Ioi 0) := by
    have hlog : ContDiffOn ℝ ∞ (fun t : ℝ => Real.log (1+α*β*t)) (Ioi 0) :=
      hArg0Cont.contDiffOn.log (fun t ht => by
        have : 0 < α*β*t := mul_pos (mul_pos hα hβ) ht
        linarith)
    simpa [Θ] using hlog.div_const α
  have hshift : ContDiff ℝ ∞ (fun t : ℝ => t-S) := by fun_prop
  have hThetaTime : ContDiffOn ℝ ∞ (fun t : ℝ => Θ (t-S)) (Ioi S) :=
    hTheta0.comp hshift.contDiffOn (by intro t ht; change S < t at ht; change 0 < t-S; linarith)
  have hthetaProd : ContDiffOn ℝ ∞ (fun z : PParabolic.Space n × ℝ => Θ (z.2-S)) St :=
    hThetaTime.comp contDiffOn_snd (by intro z hz; exact hz.2)
  have hF : ContDiffOn ℝ ∞
      (fun z : PParabolic.Space n × ℝ => (z.1,Θ (z.2-S))) St :=
    contDiffOn_fst.prodMk hthetaProd
  have hPhiComp : ContDiffOn ℝ ∞
      (fun z : PParabolic.Space n × ℝ => φ.val (z.1,Θ (z.2-S))) St :=
    φ.property.1.contDiffOn.comp hF (fun _ _ => Set.mem_univ _)
  have hAmpScalar : ContDiff ℝ ∞ (fun s : ℝ => N⁻¹*Real.exp (κ*s)) := by fun_prop
  have hAmpTime : ContDiffOn ℝ ∞
      (fun t : ℝ => N⁻¹*Real.exp (κ*Θ (t-S))) (Ioi S) := by
    change ContDiffOn ℝ ∞
      ((fun s : ℝ => N⁻¹*Real.exp (κ*s)) ∘ fun t : ℝ => Θ (t-S)) (Ioi S)
    exact hAmpScalar.comp_contDiffOn hThetaTime
  have hAmpProd : ContDiffOn ℝ ∞
      (fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*Θ (z.2-S))) St :=
    hAmpTime.comp contDiffOn_snd (by intro z hz; exact hz.2)
  let body : PParabolic.Space n × ℝ → ℝ := fun z =>
    (N⁻¹*Real.exp (κ*Θ (z.2-S)))*φ.val (z.1,Θ (z.2-S))
  have hbody : ContDiffOn ℝ ∞ body St := by
    change ContDiffOn ℝ ∞
      (fun z : PParabolic.Space n × ℝ =>
        (N⁻¹*Real.exp (κ*Θ (z.2-S)))*φ.val (z.1,Θ (z.2-S))) St
    exact hAmpProd.mul hPhiComp
  let χlift : PParabolic.Space n × ℝ → ℝ := fun z => χ z.2
  have hχlift : ContDiff ℝ ∞ χlift := hχsmooth.snd'
  have hχliftSupport : tsupport χlift ⊆ St := by
    have hpre : tsupport χlift ⊆ (fun z : PParabolic.Space n × ℝ => z.2) ⁻¹' tsupport χ :=
      tsupport_comp_subset_preimage χ
        (continuous_snd : Continuous (fun z : PParabolic.Space n × ℝ => z.2))
    change tsupport (χ ∘ Prod.snd) ⊆ Set.univ ×ˢ Ioi S
    intro z hz
    exact ⟨Set.mem_univ _, hχsupport (hpre hz)⟩
  let ψfun : PParabolic.Space n × ℝ → ℝ := fun z => χlift z * body z
  have hψsmooth : ContDiff ℝ ∞ ψfun := by
    simpa only [ψfun, χlift] using
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_mul_of_supported_factor_all (S := St) (isOpen_univ.prod isOpen_Ioi)
        hbody hχlift hχliftSupport
  have hsupport : Function.support ψfun ⊆ Ksource := by
    intro z hz
    by_contra hnot
    apply hz
    by_cases ht : S < z.2
    · by_cases hzero : φ.val (z.1,Θ (z.2-S)) = 0
      · simp [ψfun, χlift, body, hzero]
      · have hmemK : (z.1,Θ (z.2-S)) ∈ K := subset_tsupport _ hzero
        have hqt := hqTheta (z.2-S) (by linarith)
        have hzsource : z ∈ Ksource := by
          refine ⟨(z.1,Θ (z.2-S)),hmemK,?_⟩
          apply Prod.ext
          · rfl
          · dsimp [toSource]
            rw [hqt]
            ring
        exact False.elim (hnot hzsource)
    · have htχ : z.2 ∉ tsupport χ := by
        intro hmem
        exact (not_lt_of_ge (le_of_not_gt ht)) (hχsupport hmem)
      have hχz : χ z.2 = 0 := image_eq_zero_of_notMem_tsupport htχ
      simp [ψfun, χlift, hχz]
  have htsupport : tsupport ψfun ⊆ Ksource :=
    hKsource.isClosed.closure_subset_iff.mpr hsupport
  have hψcompact : HasCompactSupport ψfun :=
    hKsource.of_isClosed_subset (isClosed_tsupport ψfun) htsupport
  have hψU : tsupport ψfun ⊆ U := htsupport.trans hKsourceU
  have hψmem : ψfun ∈ PParabolic.Analysis.smoothTestSubmodule U := by
    change ContDiff ℝ ∞ ψfun ∧ HasCompactSupport ψfun ∧ tsupport ψfun ⊆ U
    exact ⟨hψsmooth,hψcompact,hψU⟩
  have hformula (z : PParabolic.Space n × ℝ) : ψfun z = if S < z.2 then
      N⁻¹*Real.exp (κ*(Real.log (1+κ*(p-2)*N^(p-2)*(z.2-S))/(κ*(p-2)))) *
        φ.val (z.1,Real.log (1+κ*(p-2)*N^(p-2)*(z.2-S))/(κ*(p-2))) else 0 := by
    by_cases ht : S < z.2
    · by_cases hzero : φ.val
        (z.1,Real.log (1+α*β*(z.2-S))/α) = 0
      · simp [ψfun, χlift, body, Θ, α, β, ht, hzero]
      · have hmemK : (z.1,Θ (z.2-S)) ∈ K := by
          apply subset_tsupport
          simpa [Θ, α, β] using hzero
        have hzKtime : z.2 ∈ Ktime := by
          refine ⟨(z.1,S+q (Θ (z.2-S))),?_,?_⟩
          · exact ⟨(z.1,Θ (z.2-S)),hmemK,rfl⟩
          · change S+q (Θ (z.2-S)) = z.2
            rw [hqTheta (z.2-S) (by linarith)]
            ring
        simp only [if_pos ht]
        simp only [ψfun, χlift, body, Θ, α, β]
        rw [hχone' z.2 hzKtime]
        simp
    · have htχ : z.2 ∉ tsupport χ := by
        intro hmem
        exact (not_lt_of_ge (le_of_not_gt ht)) (hχsupport hmem)
      have hχz : χ z.2 = 0 := image_eq_zero_of_notMem_tsupport htχ
      simp only [if_neg ht]
      simp [ψfun, χlift, body, hχz]
  refine ⟨⟨ψfun,hψmem⟩,hformula,?_⟩
  intro z hz
  let bodyRaw : PParabolic.Space n × ℝ → ℝ := fun y =>
    (N⁻¹*Real.exp (κ*(Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2))))) *
      φ.val (y.1,Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2)))
  have hbodyEq : body = bodyRaw := by
    funext y
    simp [body, bodyRaw, Θ, α, β]
  have hzSt : z ∈ St := ⟨Set.mem_univ _,hz⟩
  have hbodyAt : ContDiffWithinAt ℝ ∞ bodyRaw St z := by
    simpa [hbodyEq] using hbody z hzSt
  have hbodyDiff : DifferentiableAt ℝ bodyRaw z :=
    (hbodyAt.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds hzSt)).differentiableAt
      (by simp)
  have hevent : ψfun =ᶠ[𝓝 z] bodyRaw := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds
      hzSt] with y hy
    have hys : S < y.2 := hy.2
    simpa [bodyRaw, body, Θ, α, β, hys] using hformula y
  have hfd : HasFDerivAt ψfun (fderiv ℝ bodyRaw z) z :=
    hbodyDiff.hasFDerivAt.congr_of_eventuallyEq hevent
  constructor
  · simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using congrArg (fun f : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => f (0,1)) hfd.fderiv
  · apply congrArg PParabolic.HilbertVec.ofVec
    funext i
    simpa only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient] using congrArg
      (fun f : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => f (PParabolic.FunctionSpaces.Internal.basisVec i,0)) hfd.fderiv

/-- Exact derivatives of the source time chart and amplitude at a transported time. -/
private theorem exponential_transport_source_scalar_derivatives (p N κ S : ℝ)
    (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
    let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
    let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
    ∀ s, HasDerivAt (fun t => Θ (t-S)) (J s)⁻¹ (S+q s) ∧
      HasDerivAt (fun t => a (Θ (t-S))) (κ*a s/J s) (S+q s) := by
  let α := κ*(p-2)
  let β := N^(p-2)
  let Θ := fun t : ℝ => Real.log (1+α*β*t)/α
  let q := fun s : ℝ => (Real.exp (α*s)-1)/(α*β)
  let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
  let J := fun s : ℝ => N^(2-p)*Real.exp (α*s)
  have hα : 0 < α := mul_pos hκ (sub_pos.mpr hp)
  have hβ : 0 < β := Real.rpow_pos_of_pos hN _
  have hpow : N^(2-p) = β⁻¹ := by
    dsimp [β]
    rw [show 2-p = -(p-2) by ring, Real.rpow_neg hN.le]
  have hclock := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p N κ hp hN hκ
  dsimp only
  intro s
  have harg : 1+α*β*((S+q s)-S) = Real.exp (α*s) := by
    simpa only [add_sub_cancel_left] using (hclock.1 s).2.2.2
  have hval : Θ ((S+q s)-S) = s := by
    simpa only [add_sub_cancel_left] using (hclock.1 s).2.1
  have hlin : HasDerivAt (fun t : ℝ => 1+α*β*(t-S)) (α*β) (S+q s) := by
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id (S+q s)).sub_const S).const_mul (α*β)).const_add 1
  have hraw := (hlin.log (by rw [harg]; exact Real.exp_ne_zero _)).div_const α
  have hcoef : (α*β/(1+α*β*((S+q s)-S)))/α = (J s)⁻¹ := by
    rw [harg]
    dsimp [J]
    rw [hpow]
    field_simp
  have hθ : HasDerivAt (fun t => Θ (t-S)) (J s)⁻¹ (S+q s) := by
    rw [hcoef] at hraw
    exact hraw
  have ha : HasDerivAt a (κ*a s) s := by
    have h := (((hasDerivAt_id s).const_mul κ).exp).const_mul N⁻¹
    simpa only [a, id_eq, mul_one, mul_assoc, mul_left_comm, mul_comm] using h
  have ha' : HasDerivAt a (κ*a s) (Θ ((S+q s)-S)) := by
    rw [hval]
    exact ha
  refine ⟨hθ, ?_⟩
  change HasDerivAt (fun t => a (Θ (t-S))) (κ*a s/J s) (S+q s)
  simpa only [Function.comp_def, div_eq_mul_inv] using ha'.comp (S+q s) hθ

/-- The actual logarithmic pullback body has the exponential weak-test derivatives. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_body_derivatives {n : ℕ} (p N κ S : ℝ)
    (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
    let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
    let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
    let B := fun z : PParabolic.Space n × ℝ => a (Θ (z.2-S))*φ (z.1,Θ (z.2-S))
    ∀ x s,
      fderiv ℝ B (x,S+q s) (0,1) =
        (a s/J s)*(κ*φ (x,s)+PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,s)) ∧
      (∀ i : Fin n, fderiv ℝ B (x,S+q s) (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
        a s*fderiv ℝ φ (x,s) (PParabolic.FunctionSpaces.Internal.basisVec i,0)) := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
  let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
  let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
  let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
  dsimp only
  intro x s
  obtain ⟨hθ,ha⟩ := Wiener.LocalEnergy.Degenerate.exponential_transport_source_scalar_derivatives p N κ S hp hN hκ s
  have hval : Θ ((S+q s)-S) = s := by
    simpa only [add_sub_cancel_left] using
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p N κ hp hN hκ).1 s |>.2.1
  have hφdiff : DifferentiableAt ℝ φ (x,Θ ((S+q s)-S)) :=
    hφ.differentiable (by simp) _
  have hchain := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.scalar_time_chart_product_fderiv
    (fun t => a (Θ (t-S))) (fun t => Θ (t-S)) φ x (S+q s)
      ha.differentiableAt hθ.differentiableAt hφdiff
  rw [ha.deriv, hθ.deriv, hval] at hchain
  change (fderiv ℝ (fun z : PParabolic.Space n × ℝ => a (Θ (z.2-S))*φ (z.1,Θ (z.2-S)))
      (x,S+q s) (0,1) = (a s/J s)*(κ*φ (x,s)+PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,s))) ∧ _
  constructor
  · calc
      _ = (κ*a s/J s)*φ (x,s) + a s*((J s)⁻¹*fderiv ℝ φ (x,s) (0,1)) := hchain.1
      _ = _ := by dsimp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative]; ring
  · exact hchain.2

/-- Every transformed compact test admits the actual source pullback and the
exact weak-test derivatives used in the nonlinear transport. -/
private theorem exists_exponential_transport_test_derivatives {n : ℕ}
    (p N κ S H : ℝ) (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hUbox : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0
      (Real.log (1+κ*(p-2)*N^(p-2)*(H-S))/(κ*(p-2))))) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
    let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
    let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z, ψ.val z = if S < z.2 then a (Θ (z.2-S))*φ.val (z.1,Θ (z.2-S)) else 0) ∧
      (∀ x s, 0 < s →
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (x,S+q s) =
          (a s/J s)*(κ*φ.val (x,s)+PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,s)) ∧
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (x,S+q s) =
          a s • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,s)) := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
  let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
  let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
  let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
  obtain ⟨ψ,hformula,htransfer⟩ :=
    exists_exponential_transport_compact_test p N κ S H hp hN hκ hS hSH hU hUbox φ
  refine ⟨ψ,hformula,?_⟩
  intro x s hs
  have hα : 0 < κ*(p-2) := mul_pos hκ (sub_pos.mpr hp)
  have hqs : 0 < q s := by
    dsimp [q]
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα hs)))
      (mul_pos hα (Real.rpow_pos_of_pos hN _))
  have ht : S < (x,S+q s).2 := by dsimp; linarith only [hqs]
  have htr := htransfer (x,S+q s) ht
  have hbody := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_body_derivatives p N κ S hp hN hκ
    φ.val φ.property.1 x s
  constructor
  · exact htr.1.trans hbody.1
  · rw [htr.2]
    apply PiLp.ext
    intro i
    change fderiv ℝ _ (x,S+q s) (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
      a s*fderiv ℝ φ.val (x,s) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    exact hbody.2 i

/-- The source compact test is integrable, preserves the nonnegative test cone,
and gives the actual pointwise exponential weak-integrand balance. -/
private theorem exists_exponential_transport_pointwise_balance {n : ℕ}
    (p : PParabolic.Exponent) (N κ S H : ℝ) (hp : 2 < p.val) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hUbox : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0
      (Real.log (1+κ*(p.val-2)*N^(p.val-2)*(H-S))/(κ*(p.val-2))))) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
    let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
    let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
    let J := fun s : ℝ => N^(2-p.val)*Real.exp (κ*(p.val-2)*s)
    let V := fun z : PParabolic.Space n × ℝ => a z.2*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => a z.2 • G (z.1,S+q z.2)
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z, ψ.val z = if S < z.2 then a (Θ (z.2-S))*φ.val (z.1,Θ (z.2-S)) else 0) ∧
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val) (volume.restrict U) ∧
      ((∀ z, 0 ≤ φ.val z) → (∀ z, 0 ≤ ψ.val z) ∧
        0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂volume.restrict U) ∧
      (∀ x s, 0 < s → PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val (x,s) =
        J s*PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val (x,S+q s) + κ*V (x,s)*φ.val (x,s)) := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
  let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
  let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
  let J := fun s : ℝ => N^(2-p.val)*Real.exp (κ*(p.val-2)*s)
  obtain ⟨ψ,hformula,hderivs⟩ := exists_exponential_transport_test_derivatives
    p.val N κ S H hp hN hκ hS hSH hU hUbox φ
  refine ⟨ψ,hformula,?_,?_,?_⟩
  · exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen.integrable_weakIntegrand_compact_test hU hu.1
      ψ.property.1 ψ.property.2.1 ψ.property.2.1 ψ.property.2.2
  · intro hφ
    have hψ : ∀ z, 0 ≤ ψ.val z := by
      intro z
      rw [hformula z]
      split_ifs
      · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hN.le) (Real.exp_pos _).le) (hφ _)
      · exact le_rfl
    exact ⟨hψ,hu.2 ψ hψ⟩
  · intro x s hs
    have ha : 0 < a s := mul_pos (inv_pos.mpr hN) (Real.exp_pos _)
    have hclock := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p.val N κ hp hN hκ).1 s
    have hpower : a s * J s = a s * (a s)^(p.val-2) := by
      calc
        _ = (a s)^(p.val-1) := hclock.2.2.1
        _ = (a s)^((1 : ℝ)+(p.val-2)) := by congr 1; ring
        _ = a s * (a s)^(p.val-2) := by rw [Real.rpow_add ha,Real.rpow_one]
    have hJ : J s = (a s)^(p.val-2) := mul_left_cancel₀ ha.ne' hpower
    obtain ⟨hdt,hgrad⟩ := hderivs x s hs
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_weakIntegrand_balance_pointwise p κ (a s) (J s)
      ha hJ (u (x,S+q s)) (G (x,S+q s)) φ.val ψ.val x s (S+q s) hdt hgrad

/-- Exact pushforward of the Jacobian-weighted source time measure. -/
private theorem exponential_transport_time_measure_map (p N κ S l r : ℝ)
    (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) :
    let f := fun s : ℝ => S+(Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
    Measure.map f ((volume.restrict (Ioo l r)).withDensity (fun s => ENNReal.ofReal (J s))) =
      volume.restrict (Ioo (f l) (f r)) := by
  let f := fun s : ℝ => S+(Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
  let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
  have hder (s : ℝ) : HasDerivAt f (J s) s :=
    ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p N κ hp hN hκ).1 s).1.const_add S
  have hpos (s : ℝ) : 0 < J s :=
    mul_pos (Real.rpow_pos_of_pos hN _) (Real.exp_pos _)
  have hmono : StrictMono f := strictMono_of_deriv_pos fun s => by
    rw [(hder s).deriv]
    exact hpos s
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hder s).continuousAt
  have hm : Measure.map f
      ((volume.restrict (Ioo l r)).withDensity (fun s => ENNReal.ofReal |J s|)) =
      volume.restrict (f '' Ioo l r) := by
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using
      MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar volume
        measurableSet_Ioo.nullMeasurableSet
        (fun s (_hs : s ∈ Ioo l r) => (hder s).hasDerivWithinAt.hasFDerivWithinAt)
        hmono.injective.injOn
  have heq : (fun s => ENNReal.ofReal |J s|) = (fun s => ENNReal.ofReal (J s)) := by
    funext s
    rw [abs_of_pos (hpos s)]
  rw [heq,hcont.image_Ioo_of_strictMono hmono] at hm
  exact hm

/-- The actual exponential time map preserves null sets under preimages. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_time_quasiMeasurePreserving (p N κ S l r : ℝ)
    (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) :
    let f := fun s : ℝ => S+(Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    Measure.QuasiMeasurePreserving f (volume.restrict (Ioo l r))
      (volume.restrict (Ioo (f l) (f r))) := by
  let f := fun s : ℝ => S+(Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
  let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
  have hf : Measurable f := by fun_prop
  have hJ : Measurable (fun s => ENNReal.ofReal (J s)) := by fun_prop
  have hJpos : ∀ᵐ s ∂volume.restrict (Ioo l r), ENNReal.ofReal (J s) ≠ 0 :=
    Eventually.of_forall fun s => (ENNReal.ofReal_pos.mpr
      (mul_pos (Real.rpow_pos_of_pos hN _) (Real.exp_pos _))).ne'
  have hAC := (withDensity_absolutelyContinuous' hJ.aemeasurable hJpos).map hf
  rw [Wiener.LocalEnergy.Degenerate.exponential_transport_time_measure_map p N κ S l r hp hN hκ] at hAC
  exact ⟨hf.aemeasurable, hAC⟩

/-- Product null-set transport on the actual source and transformed cylinders. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_cylinder_quasiMeasurePreserving {n : ℕ}
    (p N κ S H : ℝ) (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) (hSH : S < H)
    (D : Set (PParabolic.Space n)) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
    let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    Measure.QuasiMeasurePreserving (fun z : PParabolic.Space n × ℝ => (z.1,S+q z.2))
      (volume.restrict (D ×ˢ Ioo 0 (Θ (H-S))))
      (volume.restrict (D ×ˢ Ioo S H)) := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
  let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
  let f := fun s : ℝ => S+q s
  have hq0 : f 0 = S := by simp [f,q]
  have hqb : f (Θ (H-S)) = H := by
    dsimp [f]
    have hi : q (Θ (H-S)) = H-S :=
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p N κ hp hN hκ).2 (H-S) (sub_pos.mpr hSH)
    rw [hi]
    ring
  have ht := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_time_quasiMeasurePreserving p N κ S 0 (Θ (H-S)) hp hN hκ
  change Measure.QuasiMeasurePreserving f (volume.restrict (Ioo 0 (Θ (H-S))))
    (volume.restrict (Ioo (f 0) (f (Θ (H-S))))) at ht
  rw [hq0,hqb] at ht
  have hprod := MeasureTheory.QuasiMeasurePreserving.prodMap
    (Measure.QuasiMeasurePreserving.id (volume.restrict D)) ht
  change Measure.QuasiMeasurePreserving (Prod.map id f)
    (volume.restrict (D ×ˢ Ioo 0 (Θ (H-S)))) (volume.restrict (D ×ˢ Ioo S H))
  rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
  exact hprod

/-- Actual AE nonnegativity and joint measurability of the transported pair. -/
private theorem exponential_transport_ae_pair {n : ℕ}
    (p N κ S H : ℝ) (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (PParabolic.Space n × ℝ)}
    (hUbox : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hum : AEStronglyMeasurable u (volume.restrict U))
    (hGm : AEStronglyMeasurable G (volume.restrict U))
    (hun : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
    let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    let UV := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (Θ (H-S))
    let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
    AEStronglyMeasurable V (volume.restrict UV) ∧
      AEStronglyMeasurable GV (volume.restrict UV) ∧
      (∀ᵐ z ∂volume.restrict UV, 0 ≤ V z) := by
  let D := PParabolic.euclideanBall (n := n) 4
  let C := D ×ˢ Ioo S H
  have hCU : C ⊆ U := by
    intro z hz
    exact hUbox ⟨hz.1,⟨hS.trans hz.2.1,hz.2.2⟩⟩
  have hm : volume.restrict C ≤ volume.restrict U := Measure.restrict_mono hCU le_rfl
  have hq := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_cylinder_quasiMeasurePreserving p N κ S H hp hN hκ hSH D
  have hum' := (hum.mono_measure hm).comp_quasiMeasurePreserving hq
  have hGm' := (hGm.mono_measure hm).comp_quasiMeasurePreserving hq
  have hun' := MeasureTheory.QuasiMeasurePreserving.ae hq (ae_mono hm hun)
  have ham : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2))
      (volume.restrict (D ×ˢ Ioo 0
        (Real.log (1+κ*(p-2)*N^(p-2)*(H-S))/(κ*(p-2))))) :=
    (by fun_prop : Continuous (fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2))).aestronglyMeasurable
  refine ⟨ham.mul hum',ham.smul hGm',?_⟩
  filter_upwards [hun'] with z hz
  exact mul_nonneg (mul_pos (inv_pos.mpr hN) (Real.exp_pos _)).le hz

/-- A quantitative bound for the actual unweighted time pushforward on each
finite window; the lower Jacobian is evaluated at the left endpoint. -/
private theorem exponential_transport_time_map_le (p N κ S l r : ℝ)
    (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) :
    let f := fun s : ℝ => S+(Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
    Measure.map f (volume.restrict (Ioo l r)) ≤
      (ENNReal.ofReal (J l))⁻¹ • volume.restrict (Ioo (f l) (f r)) := by
  let f := fun s : ℝ => S+(Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
  let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
  let c := ENNReal.ofReal (J l)
  have hf : Measurable f := by fun_prop
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr
    (mul_pos (Real.rpow_pos_of_pos hN _) (Real.exp_pos _))).ne'
  have hden : (fun _ : ℝ => c) ≤ᵐ[volume.restrict (Ioo l r)]
      (fun s => ENNReal.ofReal (J s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply ENNReal.ofReal_le_ofReal
    dsimp [J]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.1.le
        (mul_pos hκ (sub_pos.mpr hp)).le)) (Real.rpow_pos_of_pos hN _).le
  have hle := Measure.map_mono (withDensity_mono hden) hf
  rw [withDensity_const,Measure.map_smul _ hf.aemeasurable,
    exponential_transport_time_measure_map p N κ S l r hp hN hκ] at hle
  change Measure.map f (volume.restrict (Ioo l r)) ≤
    c⁻¹ • volume.restrict (Ioo (f l) (f r))
  refine Measure.le_iff.mpr fun t ht => ?_
  have hi := Measure.le_iff.mp hle t ht
  simp only [Measure.smul_apply,smul_eq_mul] at hi ⊢
  have hinv := mul_le_mul_right hi c⁻¹
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top,one_mul] using hinv

/-- The actual exponential time/amplitude pullback preserves finite-window Lp
membership for both scalar values and physical vector gradients. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_memLp {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p N κ S l r : ℝ) (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ)
    (D : Set (PParabolic.Space n)) (hD : MeasurableSet D) (e : ℝ≥0∞)
    (F : PParabolic.Space n × ℝ → E) :
    let f := fun s : ℝ => S+(Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    MemLp F e (volume.restrict (D ×ˢ Ioo (f l) (f r))) →
      MemLp (fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • F (z.1,f z.2)) e
        (volume.restrict (D ×ˢ Ioo l r)) := by
  let f := fun s : ℝ => S+(Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
  let T := Prod.map (id : PParabolic.Space n → PParabolic.Space n) f
  let c := (ENNReal.ofReal (N^(2-p)*Real.exp (κ*(p-2)*l)))⁻¹
  have hf : Measurable f := by fun_prop
  have hT : Measurable T := measurable_id.prodMap hf
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
    (mul_pos (Real.rpow_pos_of_pos hN _) (Real.exp_pos _))).ne'
  have hmap : Measure.map T (volume.restrict (D ×ˢ Ioo l r)) ≤
      c • volume.restrict (D ×ˢ Ioo (f l) (f r)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.map_prod_map _ _ measurable_id hf,Measure.map_id]
    have h := Measure.prod_mono (μ := volume.restrict D) le_rfl
      (Wiener.LocalEnergy.Degenerate.exponential_transport_time_map_le p N κ S l r hp hN hκ)
    rw [Measure.prod_smul_right,Measure.prod_restrict] at h
    exact h
  dsimp only
  intro hF
  have hFc := (hF.of_measure_le_smul hc hmap).comp_of_map hT.aemeasurable
  have hAmp : MemLp (fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)) (∞ : ℝ≥0∞)
      (volume.restrict (D ×ˢ Ioo l r)) := by
    apply memLp_top_of_bound (by fun_prop) (N⁻¹*Real.exp (κ*r))
    filter_upwards [ae_restrict_mem (hD.prod measurableSet_Ioo)] with z hz
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (inv_pos.mpr hN) (Real.exp_pos _))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2.2.le hκ.le))
      (inv_nonneg.mpr hN.le)
  exact hAmp.smul hFc

/-- Full actual local-energy transport on the transformed arbitrary-open raw
carrier. No additional time regularity of the source pair is assumed. -/
private theorem exponential_transport_local_energy {n : ℕ}
    (p : PParabolic.Exponent) (N κ S H : ℝ) (hp : 2 < p.val) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (PParabolic.Space n × ℝ)}
    (hUbox : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
    let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
    let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (Θ (H-S))) V GV := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
  let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
  let f := fun s : ℝ => S+q s
  let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
  let UV := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (Θ (H-S))
  have hCU : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo S H ⊆ U := by
    intro z hz
    exact hUbox ⟨hz.1,⟨hS.trans hz.2.1,hz.2.2⟩⟩
  have hm : volume.restrict (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo S H) ≤ volume.restrict U :=
    Measure.restrict_mono hCU le_rfl
  have hq := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_cylinder_quasiMeasurePreserving p.val N κ S H
    hp hN hκ hSH (PParabolic.euclideanBall (n := n) 4)
  have ham : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => a z.2) (volume.restrict UV) :=
    (by fun_prop : Continuous (fun z : PParabolic.Space n × ℝ => a z.2)).aestronglyMeasurable
  refine ⟨ham.mul ((hu.1.mono_measure hm).comp_quasiMeasurePreserving hq),
    ham.smul ((hu.2.1.mono_measure hm).comp_quasiMeasurePreserving hq),?_⟩
  intro D hD hDc l r hlr hbox
  have hfder (s : ℝ) : HasDerivAt f (N^(2-p.val)*Real.exp (κ*(p.val-2)*s)) s :=
    ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p.val N κ hp hN hκ).1 s).1.const_add S
  have hfmono : StrictMono f := strictMono_of_deriv_pos fun s => by
    rw [(hfder s).deriv]
    exact mul_pos (Real.rpow_pos_of_pos hN _) (Real.exp_pos _)
  have hf0 : f 0 = S := by simp [f,q]
  have hftop : f (Θ (H-S)) = H := by
    have hqt : q (Θ (H-S)) = H-S :=
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p.val N κ hp hN hκ).2 (H-S) (sub_pos.mpr hSH)
    change S+q (Θ (H-S)) = H
    rw [hqt]
    ring
  have hsource : closure D ×ˢ Icc (f l) (f r) ⊆ U := by
    intro z hz
    have hlo : (z.1,l) ∈ UV := hbox ⟨hz.1,⟨le_rfl,hlr.le⟩⟩
    have hhi : (z.1,r) ∈ UV := hbox ⟨hz.1,⟨hlr.le,le_rfl⟩⟩
    have hfl : S < f l := by simpa only [hf0] using hfmono hlo.2.1
    have hfr : f r < H := by simpa only [hftop] using hfmono hhi.2.2
    exact hUbox ⟨hlo.1,⟨hS.trans (hfl.trans_le hz.2.1),hz.2.2.trans_lt hfr⟩⟩
  have he := hu.2.2 D hD hDc (f l) (f r) (hfmono hlr) hsource
  have hev : MemLp u p.q (volume.restrict (D ×ˢ Ioo (f l) (f r))) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using he.value_memLp
  have heg : MemLp G p.q (volume.restrict (D ×ˢ Ioo (f l) (f r))) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using he.gradient_memLp
  refine ⟨?_,?_,?_⟩
  · simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod,smul_eq_mul] using
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_memLp p.val N κ S l r hp hN hκ D hD.measurableSet p.q u hev
  · simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_memLp p.val N κ S l r hp hN hκ D hD.measurableSet p.q G heg
  · have ht := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_time_quasiMeasurePreserving p.val N κ S l r hp hN hκ
    have hw := MeasureTheory.QuasiMeasurePreserving.ae ht he.weakGradient
    filter_upwards [hw] with s hs
    exact PParabolic.FunctionSpaces.Internal.weakGradient_smul (a s) hs

/-- The exact pullback formula has compact support in the source strip,
including its full topological support. -/
private theorem exponential_transport_test_support {n : ℕ}
    (p N κ S H : ℝ) (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) (hSH : S < H)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0
      (Real.log (1+κ*(p-2)*N^(p-2)*(H-S))/(κ*(p-2)))))
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hformula : ∀ z, ψ z = if S < z.2 then
      N⁻¹*Real.exp (κ*(Real.log (1+κ*(p-2)*N^(p-2)*(z.2-S))/(κ*(p-2)))) *
        φ.val (z.1,Real.log (1+κ*(p-2)*N^(p-2)*(z.2-S))/(κ*(p-2))) else 0) :
    tsupport ψ ⊆ PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo S H := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
  let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,S+q z.2)
  let K := T '' tsupport φ.val
  have hTK : IsCompact K := φ.property.2.1.image (by fun_prop : Continuous T)
  have hclock := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p N κ hp hN hκ
  have himage : q '' Ioo 0 (Θ (H-S)) = Ioo 0 (H-S) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_interval_image p N κ (H-S) hp hN hκ (sub_pos.mpr hSH)).2.1
  have hKC : K ⊆ PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo S H := by
    rintro z ⟨y,hy,rfl⟩
    have hy' := φ.property.2.2 hy
    have hqt : q y.2 ∈ Ioo 0 (H-S) := himage ▸ ⟨y.2,hy'.2,rfl⟩
    exact ⟨hy'.1,⟨by dsimp [T]; linarith only [hqt.1],by dsimp [T]; linarith only [hqt.2]⟩⟩
  have hsupp : Function.support ψ ⊆ K := by
    intro z hz
    have ht : S < z.2 := by
      by_contra hn
      exact hz (by rw [hformula z,if_neg hn])
    have hφnz : φ.val (z.1,Θ (z.2-S)) ≠ 0 := by
      intro hn
      apply hz
      rw [hformula z,if_pos ht]
      change N⁻¹*Real.exp (κ*Θ (z.2-S))*φ.val (z.1,Θ (z.2-S)) = 0
      rw [hn,mul_zero]
    have hqt : q (Θ (z.2-S)) = z.2-S := hclock.2 _ (sub_pos.mpr ht)
    refine ⟨(z.1,Θ (z.2-S)),subset_tsupport _ hφnz,?_⟩
    apply Prod.ext
    · rfl
    · dsimp [T]
      rw [hqt]
      ring
  exact (hTK.isClosed.closure_subset_iff.mpr hsupp).trans hKC

/-- The value of a raw local-energy representative times a compact smooth
test is genuinely integrable on its full arbitrary open domain. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen.integrable_value_mul_test {n : ℕ}
    {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (φ : PParabolic.Analysis.smoothTestSubmodule U) :
    Integrable (fun z => u z*φ.val z) (volume.restrict U) := by
  obtain ⟨hI,_⟩ := hu.integrableOn_compact hU φ.property.2.1 φ.property.2.2
  have hIK := hI.mul_continuousOn φ.property.1.continuous.continuousOn φ.property.2.1
  have hs : Function.support (fun z => u z*φ.val z) ⊆ tsupport φ.val := by
    intro z hz
    by_contra hn
    exact hz (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn,mul_zero])
  have hi : Integrable (fun z => u z*φ.val z) volume :=
    (integrableOn_iff_integrable_of_support_subset hs).mp hIK
  exact hi.mono_measure Measure.restrict_le_self

/-- Exact nonlinear time substitution on a spatially restricted cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_cylinder_integral_change {n : ℕ}
    (p N κ S L : ℝ) (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) (hL : 0 < L)
    (D : Set (PParabolic.Space n)) (F : PParabolic.Space n × ℝ → ℝ)
    (hsource : Integrable F (volume.restrict (D ×ˢ Ioo S (S+L))))
    (htransformed : Integrable (fun z : PParabolic.Space n × ℝ =>
      N^(2-p)*Real.exp (κ*(p-2)*z.2)*F (z.1,
        S+(Real.exp (κ*(p-2)*z.2)-1)/(κ*(p-2)*N^(p-2))))
      (volume.restrict (D ×ˢ Ioo 0 (Real.log (1+κ*(p-2)*N^(p-2)*L)/(κ*(p-2)))))) :
    (∫ z, F z ∂volume.restrict (D ×ˢ Ioo S (S+L))) =
      ∫ z, N^(2-p)*Real.exp (κ*(p-2)*z.2)*F (z.1,
        S+(Real.exp (κ*(p-2)*z.2)-1)/(κ*(p-2)*N^(p-2)))
        ∂volume.restrict (D ×ˢ Ioo 0 (Real.log (1+κ*(p-2)*N^(p-2)*L)/(κ*(p-2)))) := by
  simp only [Measure.volume_eq_prod,← Measure.prod_restrict] at hsource htransformed ⊢
  rw [integral_prod F hsource,integral_prod _ htransformed]
  apply integral_congr_ae
  filter_upwards with x
  exact Wiener.LocalEnergy.Degenerate.exponential_transport_time_integral_change p N κ S L hp hN hκ hL (fun t => F (x,t))

/-- The actual restricted-domain exponential weak balance with all three
integrability assertions and the source/reaction signs. -/
private theorem exists_exponential_transport_weak_balance {n : ℕ}
    (p : PParabolic.Exponent) (N κ S H : ℝ) (hp : 2 < p.val) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hUbox : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hun : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
    let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
    let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
    let UV := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (Θ (H-S))
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule UV, ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z, ψ.val z = if S < z.2 then N⁻¹*Real.exp (κ*Θ (z.2-S))*φ.val (z.1,Θ (z.2-S)) else 0) ∧
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val) (volume.restrict U) ∧
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val) (volume.restrict UV) ∧
      Integrable (fun z => V z*φ.val z) (volume.restrict UV) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z ∂volume.restrict UV) =
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂volume.restrict U) +
          κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
      ((∀ z, 0 ≤ φ.val z) → (∀ z, 0 ≤ ψ.val z) ∧
        0 ≤ κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
        κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ≤
          ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z ∂volume.restrict UV) := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
  let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
  let J := fun s : ℝ => N^(2-p.val)*Real.exp (κ*(p.val-2)*s)
  let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
  let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
  let UV := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (Θ (H-S))
  let C := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo S H
  have hUV : IsOpen UV := (PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioo
  have hC : IsOpen C := (PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioo
  have hCU : C ⊆ U := by
    intro z hz
    exact hUbox ⟨hz.1,⟨hS.trans hz.2.1,hz.2.2⟩⟩
  have henergy := exponential_transport_local_energy p N κ S H hp hN hκ hS hSH hUbox u G hu.1
  have hnonneg := (exponential_transport_ae_pair p.val N κ S H hp hN hκ hS hSH
    hUbox u G hu.1.1 hu.1.2.1 hun).2.2
  dsimp only
  intro φ
  obtain ⟨ψ,hformula,hIu,hsign,hpoint⟩ := exists_exponential_transport_pointwise_balance
    p N κ S H hp hN hκ hS hSH hU hUbox u G hu φ
  have hψC := exponential_transport_test_support p.val N κ S H hp hN hκ hSH φ ψ.val hformula
  have hIv : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val) (volume.restrict UV) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen.integrable_weakIntegrand_compact_test hUV henergy
      φ.property.1 φ.property.2.1 φ.property.2.1 φ.property.2.2
  have hIR : Integrable (fun z => V z*φ.val z) (volume.restrict UV) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen.integrable_value_mul_test hUV henergy φ
  let F := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val
  let B := fun z : PParabolic.Space n × ℝ => J z.2*F (z.1,S+q z.2)
  have hIweighted : Integrable B (volume.restrict UV) := by
    apply (hIv.sub (hIR.const_mul κ)).congr
    filter_upwards [ae_restrict_mem hUV.measurableSet] with z hz
    have h := hpoint z.1 z.2 hz.2.1
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z - κ*(V z*φ.val z) = B z
    dsimp only [B,F]
    linarith only [h]
  have hFC : Function.support F ⊆ C := by
    intro z hz
    by_contra hn
    have hzt : z ∉ tsupport ψ.val := fun h => hn (hψC h)
    exact hz (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G ψ.val hzt)
  have hsourceEq : (∫ z, F z ∂volume.restrict U) = ∫ z, F z ∂volume.restrict C := by
    rw [← integral_indicator hU.measurableSet,← integral_indicator hC.measurableSet]
    rw [Set.indicator_eq_self.mpr (hFC.trans hCU),Set.indicator_eq_self.mpr hFC]
  have hsourceI : Integrable F (volume.restrict C) :=
    hIu.mono_measure (Measure.restrict_mono hCU le_rfl)
  have hchange : (∫ z, F z ∂volume.restrict C) = ∫ z, B z ∂volume.restrict UV := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_cylinder_integral_change p.val N κ S (H-S) hp hN hκ
      (sub_pos.mpr hSH) (PParabolic.euclideanBall (n := n) 4) F
    rw [show S+(H-S)=H by ring] at h
    exact h hsourceI hIweighted
  have hbalance : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z ∂volume.restrict UV) =
      (∫ z, F z ∂volume.restrict U) + κ*(∫ z, V z*φ.val z ∂volume.restrict UV) := by
    calc
      _ = ∫ z, B z+κ*(V z*φ.val z) ∂volume.restrict UV := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hUV.measurableSet] with z hz
        have h := hpoint z.1 z.2 hz.2.1
        dsimp only [B,F]
        linarith only [h]
      _ = (∫ z, B z ∂volume.restrict UV) + κ*(∫ z, V z*φ.val z ∂volume.restrict UV) := by
        rw [integral_add hIweighted (hIR.const_mul κ),integral_const_mul]
      _ = _ := by rw [← hchange,← hsourceEq]
  refine ⟨ψ,hformula,hIu,hIv,hIR,hbalance,?_⟩
  intro hφ
  obtain ⟨hψ,hI0⟩ := hsign hφ
  have hR : 0 ≤ κ*(∫ z, V z*φ.val z ∂volume.restrict UV) := by
    apply mul_nonneg hκ.le
    apply integral_nonneg_of_ae
    filter_upwards [hnonneg] with z hz
    exact mul_nonneg hz (hφ z)
  exact ⟨hψ,hR,by linarith only [hbalance,hI0]⟩

/-- The actual exponential transform is a raw supersolution on its full open
transformed cylinder and is AE nonnegative. -/
private theorem exponential_transport_raw_supersolution {n : ℕ}
    (p : PParabolic.Exponent) (N κ S H : ℝ) (hp : 2 < p.val) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hUbox : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hun : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
    let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
    let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
    let UV := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (Θ (H-S))
    PParabolic.IsWeakSupersolutionWith p UV V GV ∧
      (∀ᵐ z ∂volume.restrict UV, 0 ≤ V z) := by
  refine ⟨⟨exponential_transport_local_energy p N κ S H hp hN hκ hS hSH hUbox u G hu.1,?_⟩,?_⟩
  · intro φ hφ
    obtain ⟨ψ,_hform,_hIu,_hIv,_hIR,hbalance,hsign⟩ :=
      exists_exponential_transport_weak_balance p N κ S H hp hN hκ hS hSH hU hUbox u G hu hun φ
    obtain ⟨_hψ,hR,hRle⟩ := hsign hφ
    exact hR.trans hRle
  · exact (exponential_transport_ae_pair p.val N κ S H hp hN hκ hS hSH hUbox
      u G hu.1.1 hu.1.2.1 hun).2.2

/-- Height and intrinsic-time normalization of the full arbitrary-open raw
supersolution carrier under affine scaling. -/
private theorem raw_height_time_normalization {n : ℕ} (p : PParabolic.Exponent) (c b : ℝ) (hc : 0 < c)
    (D : Set (PParabolic.Space n))
    (V : PParabolic.Space n × ℝ → ℝ) (GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hV : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo 0 b) V GV)
    (hn : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo 0 b), 0 ≤ V z) :
    let W := fun z : PParabolic.Space n × ℝ => c⁻¹*V (z.1,c^(2-p.val)*z.2)
    let GW := fun z : PParabolic.Space n × ℝ => c⁻¹ • GV (z.1,c^(2-p.val)*z.2)
    let UW := D ×ˢ Ioo 0 (c^(p.val-2)*b)
    PParabolic.IsWeakSupersolutionWith p UW W GW ∧ (∀ᵐ z ∂volume.restrict UW, 0 ≤ W z) := by
  let τscale := c^(2-p.val)
  let B := c^(p.val-2)*b
  have hτscale : 0 < τscale := Real.rpow_pos_of_pos hc _
  have hτscalepow : τscale = (c^(p.val-2))⁻¹ := by
    dsimp [τscale]
    rw [show 2-p.val = -(p.val-2) by ring,Real.rpow_neg hc.le]
  have htop : b/τscale = B := by rw [hτscalepow,div_inv_eq_mul]; exact mul_comm _ _
  have hτscaleB : τscale*B = b := by
    dsimp [B]
    rw [hτscalepow,← mul_assoc,inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne',one_mul]
  have hDpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' D = D := by
    ext x
    simp only [Set.mem_preimage,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,one_smul,zero_add]
  have hIpre : PParabolic.Equation.LocalEnergy.Scaling.affineTime 0 τscale ⁻¹' Ioo 0 b = Ioo 0 B := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv 0 hτscale]
    simp only [sub_self,zero_div,sub_zero,htop]
  have hvsrc : AEStronglyMeasurable V ((volume.restrict D).prod (volume.restrict (Ioo 0 b))) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hV.1.1
  have hgsrc : AEStronglyMeasurable GV ((volume.restrict D).prod (volume.restrict (Ioo 0 b))) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hV.1.2.1
  have hv := (PParabolic.Equation.Internal.LocalEnergy.Scaling.aestronglyMeasurable_affineSpaceTime_iff (0 : PParabolic.Space n) 0
    zero_lt_one hτscale D (Ioo 0 b) V).2 hvsrc
  have hg := (PParabolic.Equation.Internal.LocalEnergy.Scaling.aestronglyMeasurable_affineSpaceTime_iff (0 : PParabolic.Space n) 0
    zero_lt_one hτscale D (Ioo 0 b) GV).2 hgsrc
  rw [hDpre,hIpre,Measure.prod_restrict,← Measure.volume_eq_prod] at hv hg
  have hcompV : V ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 τscale =
      (fun z : PParabolic.Space n × ℝ => V (z.1,τscale*z.2)) := by
    funext z
    simp only [Function.comp_apply,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime,zero_add,one_smul]
  have hcompG : GV ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) 0 1 τscale =
      (fun z : PParabolic.Space n × ℝ => GV (z.1,τscale*z.2)) := by
    funext z
    simp only [Function.comp_apply,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime,zero_add,one_smul]
  rw [hcompV] at hv
  rw [hcompG] at hg
  have hscaledV : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue (0 : PParabolic.Space n) 0 1 τscale c V =
      (fun z : PParabolic.Space n × ℝ => c⁻¹*V (z.1,τscale*z.2)) := by
    funext z
    simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,zero_add,one_smul]
  have hscaledG : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient (0 : PParabolic.Space n) 0 1 τscale c GV =
      (fun z : PParabolic.Space n × ℝ => c⁻¹ • GV (z.1,τscale*z.2)) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient,zero_add,one_smul,one_div]
  have hEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo 0 B)
      (fun z : PParabolic.Space n × ℝ => c⁻¹*V (z.1,τscale*z.2))
      (fun z : PParabolic.Space n × ℝ => c⁻¹ • GV (z.1,τscale*z.2)) := by
    refine ⟨?_,?_,?_⟩
    · exact hv.const_smul c⁻¹
    · exact hg.const_smul c⁻¹
    · intro E hE hEc l r hlr hbox
      have hsource : closure E ×ˢ Icc (τscale*l) (τscale*r) ⊆ D ×ˢ Ioo 0 b := by
        intro z hz
        have hlo : (z.1,l) ∈ D ×ˢ Ioo 0 B := hbox ⟨hz.1,⟨le_rfl,hlr.le⟩⟩
        have hhi : (z.1,r) ∈ D ×ˢ Ioo 0 B := hbox ⟨hz.1,⟨hlr.le,le_rfl⟩⟩
        refine ⟨hlo.1,⟨(mul_pos hτscale hlo.2.1).trans_le hz.2.1,?_⟩⟩
        have hb := mul_lt_mul_of_pos_left hhi.2.2 hτscale
        rw [hτscaleB] at hb
        exact hz.2.2.trans_lt hb
      have he := hV.1.2.2 E hE hEc (τscale*l) (τscale*r)
        (mul_lt_mul_of_pos_left hlr hτscale) hsource
      have he' := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled he (0 : PParabolic.Space n) 0 zero_lt_one hτscale hc
      have hEpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' E = E := by
        ext x
        simp only [Set.mem_preimage,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,one_smul,zero_add]
      rw [hEpre,hscaledV,hscaledG] at he'
      simpa only [sub_zero,mul_div_cancel_left₀ _ hτscale.ne'] using he'
  have hscale : τscale*c^(p.val-2)/(1 : ℝ)^p.val = 1 := by
    rw [Real.one_rpow,div_one,hτscalepow,inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne']
  refine ⟨⟨hEnergy,?_⟩,?_⟩
  · intro φ hφ
    have hφ' : φ.val ∈ PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (0 : PParabolic.Space n) 1 ⁻¹' D)
          ((0-0)/τscale) ((b-0)/τscale)) := by
      simpa only [PParabolic.spaceTimeCylinder,hDpre,sub_self,zero_div,sub_zero,htop] using φ.property
    let ψ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo 0 b) :=
      ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest (0 : PParabolic.Space n) 0 1 τscale φ.val,
        PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedTest_mem (0 : PParabolic.Space n) 0 zero_lt_one hτscale D 0 b ⟨φ.val,hφ'⟩⟩
    have hψ : ∀ z, 0 ≤ ψ.val z := fun z => hφ _
    have hsourceSign := hV.2 ψ hψ
    have hI := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_weakIntegrand_scaled p (0 : PParabolic.Space n) 0
      zero_lt_one hτscale hc hscale D 0 b V GV φ.property.1
    rw [hDpre] at hI
    simp only [sub_self,zero_div,sub_zero,htop,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict,← Measure.volume_eq_prod] at hI
    have hc0 : 0 ≤ (τscale/c)*((1 : ℝ)^n*τscale)⁻¹ := by positivity
    have hsign := mul_nonneg hc0 hsourceSign
    rw [← hI] at hsign
    rw [hscaledV,hscaledG] at hsign
    exact hsign
  · have hn' : ∀ᵐ z ∂((volume.restrict D).prod (volume.restrict (Ioo 0 b))), 0 ≤ V z := by
      simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hn
    have hn'' := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff (0 : PParabolic.Space n) 0 zero_lt_one hτscale D
      (Ioo 0 b) (fun z => 0 ≤ V z)).2 hn'
    rw [hDpre,hIpre,Measure.prod_restrict,← Measure.volume_eq_prod] at hn''
    filter_upwards [hn''] with z hz
    have hz' : 0 ≤ V (z.1,τscale*z.2) := by
      simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,
        zero_add,one_smul] using hz
    exact mul_nonneg (inv_pos.mpr hc).le hz' 

/-- Exact removal of the source's deterministic decay threshold, at every
point of the actual exponential chart. -/
private theorem exponential_transport_decaying_level_iff (p N κ c : ℝ)
    (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) (u : ℝ) (s : ℝ) :
    let q := (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    c*N*(1+κ*(p-2)*N^(p-2)*q)^(-1/(p-2)) < u ↔
      c < N⁻¹*Real.exp (κ*s)*u := by
  let a := N⁻¹*Real.exp (κ*s)
  let q := (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
  have ha : 0 < a := mul_pos (inv_pos.mpr hN) (Real.exp_pos _)
  have harg : 1+κ*(p-2)*N^(p-2)*q = Real.exp (κ*(p-2)*s) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p N κ hp hN hκ).1 s |>.2.2.2
  have hprod : a*(c*N*(1+κ*(p-2)*N^(p-2)*q)^(-1/(p-2))) = c := by
    rw [harg,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    have hexp : κ*(p-2)*s*(-1/(p-2)) = -(κ*s) := by
      field_simp [(sub_pos.mpr hp).ne']
    rw [hexp,Real.exp_neg]
    dsimp [a]
    field_simp
  change c*N*(1+κ*(p-2)*N^(p-2)*q)^(-1/(p-2)) < u ↔ c < a*u
  calc
    _ ↔ a*(c*N*(1+κ*(p-2)*N^(p-2)*q)^(-1/(p-2))) < a*u :=
      (mul_lt_mul_iff_right₀ ha).symm
    _ ↔ _ := by rw [hprod]

/-- AE statements on the actual source time strip pull back to the complete
transformed time interval, including arbitrary source null sets. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_ae_time (p N κ S H : ℝ)
    (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ) (hSH : S < H)
    (P : ℝ → Prop) (hP : ∀ᵐ t ∂volume.restrict (Ioo S H), P t) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
    let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    ∀ᵐ s ∂volume.restrict (Ioo 0 (Θ (H-S))), P (S+q s) := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
  let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
  let f := fun s : ℝ => S+q s
  have hf0 : f 0 = S := by simp [f,q]
  have hfb : f (Θ (H-S)) = H := by
    have hq : q (Θ (H-S)) = H-S :=
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p N κ hp hN hκ).2 (H-S) (sub_pos.mpr hSH)
    change S+q (Θ (H-S)) = H
    rw [hq]
    ring
  have ht := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_time_quasiMeasurePreserving p N κ S 0 (Θ (H-S)) hp hN hκ
  change Measure.QuasiMeasurePreserving f (volume.restrict (Ioo 0 (Θ (H-S))))
    (volume.restrict (Ioo (f 0) (f (Θ (H-S))))) at ht
  rw [hf0,hfb] at ht
  exact MeasureTheory.QuasiMeasurePreserving.ae ht hP

/-- AE statements pull back along the exact intrinsic time normalization. -/
private theorem height_time_normalization_ae (p c b : ℝ) (hc : 0 < c)
    (P : ℝ → Prop) (hP : ∀ᵐ s ∂volume.restrict (Ioo 0 b), P s) :
    ∀ᵐ σ ∂volume.restrict (Ioo 0 (c^(p-2)*b)), P (c^(2-p)*σ) := by
  have hT : 0 < c^(2-p) := Real.rpow_pos_of_pos hc _
  have hpw : c^(2-p) = (c^(p-2))⁻¹ := by
    rw [show 2-p = -(p-2) by ring,Real.rpow_neg hc.le]
  have htop : b/c^(2-p) = c^(p-2)*b := by rw [hpw,div_inv_eq_mul]; ring
  have h := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff 0 hT (Ioo 0 b) P).2 hP
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv 0 hT] at h
  simpa only [sub_self,zero_div,sub_zero,htop,PParabolic.Equation.LocalEnergy.Scaling.affineTime,zero_add] using h

open Wiener.Evolution

/-- The literal negative-power test and its time primitive on the nonnegative
state range; the regularization is strictly positive. -/
private theorem regularized_negative_power_derivatives (p ρ x : ℝ) (hp : 2 < p)
    (hρ : 0 < ρ) (hx : 0 ≤ x) :
    HasDerivAt (fun s : ℝ => (s+ρ)^(1-p)) ((1-p)*(x+ρ)^(-p)) x ∧
    HasDerivAt (fun s : ℝ => (s+ρ)^(2-p)/(2-p)) ((x+ρ)^(1-p)) x := by
  have hv : 0 < x+ρ := add_pos_of_nonneg_of_pos hx hρ
  have hd : HasDerivAt (fun s : ℝ => s+ρ) 1 x := (hasDerivAt_id x).add_const ρ
  constructor
  · have h := (Real.hasDerivAt_rpow_const (p := 1-p) (Or.inl hv.ne')).comp x hd
    simpa only [show 1-p-1 = -p by ring, mul_one] using! h
  · have h := ((Real.hasDerivAt_rpow_const (p := 2-p) (Or.inl hv.ne')).comp x hd).div_const (2-p)
    have hn : 2-p ≠ 0 := (sub_neg.mpr hp).ne
    simpa only [show 2-p-1 = 1-p by ring, mul_one, mul_div_cancel_left₀ _ hn] using! h

/-- A genuine globally C1 test and C2 primitive, constructed by integrating
the clamped second derivative. On the actual bounded state range they agree
with the source negative powers, without replacing the source state. -/
private theorem exists_regularized_negative_power_extension (p ρ M : ℝ) (hp : 2 < p)
    (hρ : 0 < ρ) (hM : 0 ≤ M) :
    ∃ (J N : ℝ → ℝ) (A : ℝ),
      (∀ x, HasDerivAt J (N x) x) ∧ ContDiff ℝ 1 J ∧ ContDiff ℝ 1 N ∧
      0 ≤ A ∧ (∀ x, |deriv N x| ≤ A) ∧
      ∀ x ∈ Icc 0 M,
        J x = (x+ρ)^(2-p)/(2-p) ∧ N x = (x+ρ)^(1-p) ∧
        deriv N x = (1-p)*(x+ρ)^(-p) := by
  let clip : ℝ → ℝ := fun x => max 0 (min M x)
  have hclip (x : ℝ) : clip x ∈ Icc 0 M :=
    ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩
  have hclip_eq {x : ℝ} (hx : x ∈ Icc 0 M) : clip x = x := by
    dsimp only [clip]
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let K : ℝ → ℝ := fun x => (1-p)*(clip x+ρ)^(-p)
  have hK : Continuous K := continuous_const.mul
    (((continuous_const.max (continuous_const.min continuous_id)).add continuous_const).rpow_const
      (fun x => Or.inl (add_pos_of_nonneg_of_pos (hclip x).1 hρ).ne'))
  let N : ℝ → ℝ := fun x => ρ^(1-p)+∫ s in (0 : ℝ)..x, K s
  have hN (x : ℝ) : HasDerivAt N (K x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hK.intervalIntegrable 0 x)
      hK.aestronglyMeasurable.stronglyMeasurableAtFilter hK.continuousAt).const_add _
  have hNd : deriv N = K := funext fun x => (hN x).deriv
  have hNc : ContDiff ℝ 1 N := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hN x).differentiableAt,hNd.symm ▸ hK⟩
  have hNeq {x : ℝ} (hx : x ∈ Icc 0 M) : N x = (x+ρ)^(1-p) := by
    have hint : (∫ s in (0 : ℝ)..x, K s) = (x+ρ)^(1-p)-ρ^(1-p) := by
      have hd (s : ℝ) (hs : s ∈ uIcc 0 x) :
          HasDerivAt (fun s : ℝ => (s+ρ)^(1-p)) (K s) s := by
        rw [uIcc_of_le hx.1] at hs
        simpa only [K,hclip_eq ⟨hs.1,hs.2.trans hx.2⟩] using
          (regularized_negative_power_derivatives p ρ s hp hρ hs.1).1
      simpa only [zero_add] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hK.intervalIntegrable 0 x)
    dsimp only [N]
    rw [hint]
    ring
  let J : ℝ → ℝ := fun x => ρ^(2-p)/(2-p)+∫ s in (0 : ℝ)..x, N s
  have hJ (x : ℝ) : HasDerivAt J (N x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hNc.continuous.intervalIntegrable 0 x)
      hNc.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hNc.continuous.continuousAt).const_add _
  have hJc : ContDiff ℝ 1 J := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hJ x).differentiableAt,(funext fun x => (hJ x).deriv).symm ▸ hNc.continuous⟩
  have hJeq {x : ℝ} (hx : x ∈ Icc 0 M) : J x = (x+ρ)^(2-p)/(2-p) := by
    have hint : (∫ s in (0 : ℝ)..x, N s) = (x+ρ)^(2-p)/(2-p)-ρ^(2-p)/(2-p) := by
      have hd (s : ℝ) (hs : s ∈ uIcc 0 x) :
          HasDerivAt (fun s : ℝ => (s+ρ)^(2-p)/(2-p)) (N s) s := by
        rw [uIcc_of_le hx.1] at hs
        rw [hNeq ⟨hs.1,hs.2.trans hx.2⟩]
        exact (regularized_negative_power_derivatives p ρ s hp hρ hs.1).2
      simpa only [zero_add] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hNc.continuous.intervalIntegrable 0 x)
    dsimp only [J]
    rw [hint]
    ring
  have hcurv : ContinuousOn (fun s : ℝ => |(1-p)*(s+ρ)^(-p)|) (Icc 0 M) :=
    (continuousOn_const.mul ((continuousOn_id.add (s := Icc 0 M) continuousOn_const).rpow_const
      (fun s hs => Or.inl (add_pos_of_nonneg_of_pos hs.1 hρ).ne'))).abs
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hM) hcurv
  refine ⟨J,N,|(1-p)*(z+ρ)^(-p)|,hJ,hJc,hNc,abs_nonneg _,?_,?_⟩
  · intro x
    rw [hNd]
    exact hmax (hclip x)
  · intro x hx
    refine ⟨hJeq hx,hNeq hx,?_⟩
    rw [hNd]
    exact congrArg (fun s : ℝ => (1-p)*(s+ρ)^(-p)) (hclip_eq hx)

/-- The actual regularized negative-power Dirichlet test for a compact smooth
cutoff and an arbitrary nonnegative bounded Sobolev state. -/
private theorem exists_regularized_negative_power_test {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (z : PParabolic.Sobolev p ho) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hrange : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.val.fst x ∧ z.val.fst x ≤ M)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ D) (hχ0 : ∀ x, 0 ≤ χ x) :
    ∃ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      ((w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (z.val.fst x+ρ)^(1-p.val)*(χ x)^p.val) ∧
      ((w.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => ((1-p.val)*(z.val.fst x+ρ)^(-p.val)*(χ x)^p.val) • z.val.snd x +
          (p.val*(z.val.fst x+ρ)^(1-p.val)*(χ x)^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient χ x) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x) := by
  obtain ⟨J,N,A,_hJ,_hJc,hNc,_hA0,hA,hagree⟩ :=
    exists_regularized_negative_power_extension p.val ρ M hp hρ hM
  let q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ
  have hq := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hχ
  have hcq := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff p hcχ
  have hsq := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p χ).trans hsχ
  let w := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq N hNc hA z
  have hv := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb q hq hcq hsq N hNc hA z
  have hg := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae hn hb q hq hcq hsq N hNc hA z
  have hval : (w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (z.val.fst x+ρ)^(1-p.val)*(χ x)^p.val := by
    filter_upwards [hv,hrange] with x hx hxr
    change w.scalarLp x = _ at hx
    rw [hx,(hagree _ hxr).2.1]
    exact mul_comm _ _
  refine ⟨w,hval,?_,?_⟩
  · filter_upwards [hg,hrange] with x hx hxr
    change w.gradientLp x = _ at hx
    rw [hx,(hagree _ hxr).2.1,(hagree _ hxr).2.2]
    change ((χ x)^p.val*((1-p.val)*(z.val.fst x+ρ)^(-p.val))) • z.val.snd x +
      (z.val.fst x+ρ)^(1-p.val) • PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p χ) x = _
    rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff p hχ,smul_smul]
    congr 1 <;> congr 1 <;> ring
  · filter_upwards [hval,hrange] with x hx hxr
    rw [hx]
    exact mul_nonneg (Real.rpow_nonneg (add_nonneg hxr.1 hρ.le) _) (Real.rpow_nonneg (hχ0 x) _)

/-- Young absorption of the actual negative-power test's spatial pairing.
The error has no power of the state or regularization. -/
private theorem exists_negative_power_flux_upper_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g d : PParabolic.HilbertVec n) (v c : ℝ), 0 < v → 0 ≤ c →
      inner ℝ (PParabolic.Equation.pFlux p g)
        (((1-p.val)*v^(-p.val)*c^p.val) • g +
          (p.val*v^(1-p.val)*c^(p.val-1)) • d) ≤
      -((p.val-1)/2)*v^(-p.val)*‖g‖^p.val*c^p.val + C*‖d‖^p.val := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.exists_cutoff_young_constant p
  refine ⟨C,hC,?_⟩
  intro n g d v c hv hc
  have hy := hY (‖g‖/v) 1 c ‖d‖ 1 (div_nonneg (norm_nonneg _) hv.le)
    zero_le_one hc (norm_nonneg _) zero_le_one
  simp only [Real.one_rpow,mul_one] at hy
  have hpow : (‖g‖/v)^p.val = v^(-p.val)*‖g‖^p.val := by
    rw [Real.div_rpow (norm_nonneg _) hv.le,Real.rpow_neg hv.le]
    ring
  have hpow' : (‖g‖/v)^(p.val-1) = v^(1-p.val)*‖g‖^(p.val-1) := by
    rw [Real.div_rpow (norm_nonneg _) hv.le,show 1-p.val = -(p.val-1) by ring,Real.rpow_neg hv.le]
    ring
  rw [hpow,hpow'] at hy
  have hcross : (p.val*v^(1-p.val)*c^(p.val-1))*inner ℝ (PParabolic.Equation.pFlux p g) d ≤
      p.val*(v^(1-p.val)*‖g‖^(p.val-1))*c^(p.val-1)*‖d‖ := by
    have hi : inner ℝ (PParabolic.Equation.pFlux p g) d ≤ ‖g‖^(p.val-1)*‖d‖ := by
      simpa only [PParabolic.Equation.Internal.norm_pFlux] using real_inner_le_norm (PParabolic.Equation.pFlux p g) d
    have hcoeff : 0 ≤ p.val*v^(1-p.val)*c^(p.val-1) := by positivity
    have hh := mul_le_mul_of_nonneg_left hi hcoeff
    calc
      _ ≤ (p.val*v^(1-p.val)*c^(p.val-1))*(‖g‖^(p.val-1)*‖d‖) := hh
      _ = _ := by ring
  have henergy : 0 ≤ v^(-p.val)*‖g‖^p.val*c^p.val := by positivity
  have hself : inner ℝ (PParabolic.Equation.pFlux p g) g = ‖g‖^p.val := by
    rw [real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
  rw [inner_add_right,inner_smul_right,inner_smul_right,hself]
  nlinarith only [hy,hcross,henergy,hp]

/-- Range preservation for the scalar profile actually used in the time test. -/
private theorem negative_power_movingTimeAverage_range {f : ℝ → ℝ} {a b h M t : ℝ}
    (hf : LocallyIntegrable f volume) (hh : 0 < h)
    (hbounds : ∀ᵐ s ∂volume.restrict (Icc a (b+h)), 0 ≤ f s ∧ f s ≤ M)
    (ht : t ∈ Icc a b) : PParabolic.Analysis.Internal.movingTimeAverage h f t ∈ Icc 0 M := by
  have him : IntervalIntegrable f volume t (t+h) := intervalIntegrable_iff.mpr
    ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hset : Icc t (t+h) ⊆ Icc a (b+h) :=
    fun s hs => ⟨ht.1.trans hs.1,hs.2.trans (add_le_add ht.2 le_rfl)⟩
  have hw : ∀ᵐ s ∂volume.restrict (Icc t (t+h)), 0 ≤ f s ∧ f s ≤ M :=
    ae_mono (Measure.restrict_mono hset le_rfl) hbounds
  have hl := intervalIntegral.integral_mono_ae_restrict (le_add_of_nonneg_right hh.le)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume t (t+h))
    him (hw.mono fun _ hx => hx.1)
  have hu := intervalIntegral.integral_mono_ae_restrict (le_add_of_nonneg_right hh.le)
    him (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => M) volume t (t+h))
    (hw.mono fun _ hx => hx.2)
  simp only [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,mul_zero] at hl hu
  have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_eq_primitive_increment hf hh t t
  simp only [intervalIntegral.integral_same,sub_zero,smul_eq_mul] at heq
  rw [heq]
  refine ⟨mul_nonneg (inv_pos.mpr hh).le hl,?_⟩
  calc
    _ ≤ h⁻¹*(h*M) := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hh.le)
    _ = M := by rw [← mul_assoc,inv_mul_cancel₀ hh.ne',one_mul]

/-- Exact negative-power time term for the actual forward average, with both
endpoints and an arbitrary absolutely continuous time weight retained. -/
private theorem integral_steklov_negative_power_time {f q : ℝ → ℝ} {a b h M ρ p : ℝ}
    (hf : LocallyIntegrable f volume) (hab : a ≤ b) (hh : 0 < h)
    (hp : 2 < p) (hρ : 0 < ρ)
    (hbounds : ∀ᵐ s ∂volume.restrict (Icc a (b+h)), 0 ≤ f s ∧ f s ≤ M)
    (hq : AbsolutelyContinuousOnInterval q a b) :
    IntervalIntegrable (fun t => (h⁻¹*(f (t+h)-f t))*
      (PParabolic.Analysis.Internal.movingTimeAverage h f t+ρ)^(1-p)*q t) volume a b ∧
    (∫ t in a..b, (h⁻¹*(f (t+h)-f t))*(PParabolic.Analysis.Internal.movingTimeAverage h f t+ρ)^(1-p)*q t) =
      ((PParabolic.Analysis.Internal.movingTimeAverage h f b+ρ)^(2-p)/(2-p))*q b -
      ((PParabolic.Analysis.Internal.movingTimeAverage h f a+ρ)^(2-p)/(2-p))*q a -
      ∫ t in a..b, ((PParabolic.Analysis.Internal.movingTimeAverage h f t+ρ)^(2-p)/(2-p))*deriv q t := by
  have hrange {t : ℝ} (ht : t ∈ Icc a b) := negative_power_movingTimeAverage_range hf hh hbounds ht
  have hM : 0 ≤ M := (hrange (left_mem_Icc.mpr hab)).1.trans (hrange (left_mem_Icc.mpr hab)).2
  obtain ⟨J,N,A,hJ,hJc,_hNc,_hA0,_hA,hagree⟩ :=
    exists_regularized_negative_power_extension p ρ M hp hρ hM
  have hJeq {t : ℝ} (ht : t ∈ Icc a b) :
      J (PParabolic.Analysis.Internal.movingTimeAverage h f t) = (PParabolic.Analysis.Internal.movingTimeAverage h f t+ρ)^(2-p)/(2-p) :=
    (hagree _ (hrange ht)).1
  have hdeq {t : ℝ} (ht : t ∈ Icc a b) :
      deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t) = (PParabolic.Analysis.Internal.movingTimeAverage h f t+ρ)^(1-p) :=
    ((hJ _).deriv).trans (hagree _ (hrange ht)).2.1
  have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.intervalIntegrable_steklov_nonlinear_time hf hJc hh hq
  have hid := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time hf hJc hh hq
  have hleft : (∫ t in a..b, (h⁻¹*(f (t+h)-f t))*deriv J (PParabolic.Analysis.Internal.movingTimeAverage h f t)*q t) =
      ∫ t in a..b, (h⁻¹*(f (t+h)-f t))*(PParabolic.Analysis.Internal.movingTimeAverage h f t+ρ)^(1-p)*q t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    rw [hdeq ht]
  have hright : (∫ t in a..b, J (PParabolic.Analysis.Internal.movingTimeAverage h f t)*deriv q t) =
      ∫ t in a..b, ((PParabolic.Analysis.Internal.movingTimeAverage h f t+ρ)^(2-p)/(2-p))*deriv q t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    rw [hJeq ht]
  refine ⟨?_,?_⟩
  · apply hi.congr
    intro t ht
    have ht := uIoc_subset_uIcc ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    rw [hdeq ht]
  · rwa [hleft,hright,hJeq (right_mem_Icc.mpr hab),hJeq (left_mem_Icc.mpr hab)] at hid

/-- The full extended negative moment is the monotone limit of the literal
regularized real integrals. In particular, zero states have infinite inverse
power before multiplication by the cutoff weight, so no real-integral zero
convention discards them. -/
private theorem tendsto_regularized_negative_moment {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u ψ : α → ℝ} {p : ℝ} (hp : 2 < p)
    (hu : AEStronglyMeasurable u μ) (hψ : AEStronglyMeasurable ψ μ)
    (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) (hψ0 : ∀ᵐ x ∂μ, 0 ≤ ψ x)
    {ρ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (hρanti : Antitone ρ)
    (hρlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ x, ENNReal.ofReal ((u x+ρ k)^(2-p)*(ψ x)^p) ∂μ)
      atTop (𝓝 (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p) ∂μ)) := by
  let f : ℕ → α → ℝ≥0∞ := fun k x =>
    (ENNReal.ofReal (u x+ρ k))^(2-p)*ENNReal.ofReal ((ψ x)^p)
  have hψm : AEMeasurable (fun x => ENNReal.ofReal ((ψ x)^p)) μ :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_aestronglyMeasurable hψ).aemeasurable.ennreal_ofReal
  have hfm (k : ℕ) : AEMeasurable (f k) μ :=
    (((ENNReal.continuous_rpow_const.measurable).comp_aemeasurable
      ((hu.add_const (ρ k)).aemeasurable.ennreal_ofReal))).mul hψm
  have hmono : ∀ᵐ x ∂μ, Monotone fun k => f k x := by
    filter_upwards [hu0,hψ0] with x hx _hψx
    intro i j hij
    dsimp only [f]
    apply mul_le_mul_left
    rw [ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos hx (hρ i)),
      ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos hx (hρ j))]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (add_pos_of_nonneg_of_pos hx (hρ j)) (add_le_add le_rfl (hρanti hij)) (by linarith))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop
      (𝓝 ((ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p))) := by
    filter_upwards with x
    have ht := (ENNReal.tendsto_ofReal (hρlim.const_add (u x))).ennrpow_const (2-p)
    simpa only [add_zero] using ENNReal.Tendsto.mul_const (b := ENNReal.ofReal ((ψ x)^p)) ht (Or.inr ENNReal.ofReal_ne_top)
  have ht := lintegral_tendsto_of_tendsto_of_monotone hfm hmono hlim
  have heq (k : ℕ) : (∫⁻ x, ENNReal.ofReal ((u x+ρ k)^(2-p)*(ψ x)^p) ∂μ) = ∫⁻ x, f k x ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hu0,hψ0] with x hx hψx
    dsimp only [f]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (add_nonneg hx (hρ k).le) _),
      ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos hx (hρ k))]
  simpa only [← heq] using ht

/-- Original Raw data on the unchanged open carrier produce genuine negative
power tests of every interior forward average. The bounded state profile and
its range bounds are constructed from the original data. -/
private theorem exists_raw_regularized_negative_power_tests {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hraw : PParabolic.IsWeakSupersolutionWith p U u G)
    (hu0 : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z) (hub : MemLp u ∞ (volume.restrict U))
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hc : IsCompact (closure D))
    {a b : ℝ} (hab : a < b) (hcl : closure D ×ˢ Icc a b ⊆ U)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ D) (hχ0 : ∀ x, 0 ≤ χ x) :
    ∃ (M : ℝ) (z : ℝ → PParabolic.Sobolev p ho), 0 ≤ M ∧ MemLp z p.q volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t))) ∧
      ∀ ρ h t : ℝ, 0 < ρ → 0 < h → a < t → t+h < b →
        ∃ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho (hc.isBounded.subset subset_closure),
          ((w.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => ((PParabolic.Analysis.Internal.movingTimeAverage h z t).val.fst x+ρ)^(1-p.val)*(χ x)^p.val) ∧
          ((w.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => ((1-p.val)*((PParabolic.Analysis.Internal.movingTimeAverage h z t).val.fst x+ρ)^(-p.val)*(χ x)^p.val) •
                (PParabolic.Analysis.Internal.movingTimeAverage h z t).val.snd x +
              (p.val*((PParabolic.Analysis.Internal.movingTimeAverage h z t).val.fst x+ρ)^(1-p.val)*(χ x)^(p.val-1)) •
                PParabolic.FunctionSpaces.smoothSpatialGradient χ x) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x) := by
  let M := (eLpNorm u ∞ (volume.restrict U)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hbound : ∀ᵐ z ∂volume.restrict U, u z ≤ M := by
    have ht : eLpNormEssSup u (volume.restrict U) ≠ ⊤ := by
      simpa only [eLpNorm_exponent_top hub.aestronglyMeasurable] using hub.eLpNorm_ne_top
    filter_upwards [enorm_ae_le_eLpNormEssSup u (volume.restrict U)] with z hz
    have hh : ‖u z‖ ≤ M := by
      simpa only [M,eLpNorm_exponent_top hub.aestronglyMeasurable,toReal_enorm] using ENNReal.toReal_mono ht hz
    exact (le_abs_self _).trans hh
  have hsub : D ×ˢ Ioo a b ⊆ U := fun z hz =>
    hcl ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    exact Measure.restrict_mono hsub le_rfl
  have hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M := by
    filter_upwards [ae_mono hm hu0,ae_mono hm hbound] with y hy hb
    exact ⟨hy,hb⟩
  have hE := hraw.1.2.2 D ho hc a b hab hcl
  obtain ⟨z,hz,hsections,havg⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_energy_steklov_range ho
    (hc.isBounded.subset subset_closure) hE hrange
  refine ⟨M,z,hM,hz,hsections,?_⟩
  intro ρ h t hρ hh hat hthb
  exact exists_regularized_negative_power_test hn p hp ho
    (hc.isBounded.subset subset_closure) (PParabolic.Analysis.Internal.movingTimeAverage h z t) hρ hM
    (havg h t hh hat hthb) χ hχ hcχ hsχ hχ0

/-- Extended inverse powers are antitone even at zero. -/
private theorem extended_negative_power_antitone (p : ℝ) (hp : 2 < p) {x y : ℝ≥0∞} (hxy : x ≤ y) :
    y^(2-p) ≤ x^(2-p) := by
  rw [show 2-p = -(p-2) by ring,ENNReal.rpow_neg,ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hxy (sub_pos.mpr hp).le)

/-- For p > 2 and almost-everywhere strongly measurable value and separator, Chebyshev bounds the
sublevel measure on a set where the separator equals one, using the extended negative moment at
a positive level. -/
private theorem negative_moment_level_measure_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u ψ : α → ℝ} {A : Set α} {p l : ℝ}
    (hp : 2 < p) (hl : 0 < l) (hu : AEStronglyMeasurable u μ)
    (hψ : AEStronglyMeasurable ψ μ) (hA : ∀ x ∈ A, ψ x = 1) :
    μ (A ∩ {x | u x ≤ l}) ≤
      (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p) ∂μ) /
        ENNReal.ofReal (l^(2-p)) := by
  let f : α → ℝ≥0∞ := fun x => (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p)
  have hfm : AEMeasurable f μ :=
    ((ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hu.aemeasurable.ennreal_ofReal)).mul
      (((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_aestronglyMeasurable hψ).aemeasurable.ennreal_ofReal)
  have hsub : A ∩ {x | u x ≤ l} ⊆ {x | ENNReal.ofReal (l^(2-p)) ≤ f x} := by
    intro x hx
    change ENNReal.ofReal (l^(2-p)) ≤ (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p)
    rw [hA x hx.1,Real.one_rpow,ENNReal.ofReal_one,mul_one,← ENNReal.ofReal_rpow_of_pos hl]
    exact extended_negative_power_antitone p hp (ENNReal.ofReal_le_ofReal hx.2)
  exact (measure_mono hsub).trans (meas_ge_le_lintegral_div hfm
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hl _)) ENNReal.ofReal_ne_top)

/-- The exact Chebyshev level has the inverse moment used by the half-mass
estimate, with no asserted identity for the later deterministic threshold. -/
private theorem negative_moment_level_identity (p D m : ℝ) (hp : 2 < p)
    (hD : 0 < D) (hm : 0 < m) :
    ((2*D/m)^(-1/(p-2)))^(2-p) = 2*D/m := by
  have hb : 0 < 2*D/m := div_pos (mul_pos zero_lt_two hD) hm
  rw [← Real.rpow_mul hb.le,show (-1/(p-2))*(2-p) = 1 by field_simp [(sub_pos.mpr hp).ne']; ring,
    Real.rpow_one]

/-- For p > 2, a positive bound on the negative moment with an almost-everywhere strongly measurable
value and separator gives an explicit level exceeded on at least half the set of positive finite
measure where the separator equals one. -/
private theorem negative_moment_half_mass {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u ψ : α → ℝ} {A : Set α} {p D : ℝ}
    (hp : 2 < p) (hD : 0 < D) (hu : AEStronglyMeasurable u μ)
    (hψ : AEStronglyMeasurable ψ μ) (hA : ∀ x ∈ A, ψ x = 1)
    (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤)
    (hmoment : (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p) ∂μ) ≤ ENNReal.ofReal D) :
    let l := (2*D/(μ A).toReal)^(-1/(p-2))
    μ (A ∩ {x | u x ≤ l}) ≤ μ A/2 ∧ μ A/2 ≤ μ (A ∩ {x | l < u x}) := by
  let l := (2*D/(μ A).toReal)^(-1/(p-2))
  have hma : 0 < (μ A).toReal := ENNReal.toReal_pos hA0 hAtop
  have hl : 0 < l := Real.rpow_pos_of_pos (div_pos (mul_pos zero_lt_two hD) hma) _
  have hlow := negative_moment_level_measure_bound hp hl hu hψ hA
  have hdiv : ENNReal.ofReal D/ENNReal.ofReal (l^(2-p)) = μ A/2 := by
    rw [negative_moment_level_identity p D (μ A).toReal hp hD hma,
      ← ENNReal.ofReal_div_of_pos (div_pos (mul_pos zero_lt_two hD) hma),
      show D/(2*D/(μ A).toReal) = (μ A).toReal/2 by field_simp [hD.ne',hma.ne'],
      ENNReal.ofReal_div_of_pos zero_lt_two,ENNReal.ofReal_toReal hAtop]
    norm_num
  have hb : μ (A ∩ {x | u x ≤ l}) ≤ μ A/2 := by
    apply hlow.trans
    rw [← hdiv]
    exact ENNReal.div_le_div_right hmoment _
  refine ⟨hb,?_⟩
  have hcover : A ⊆ (A ∩ {x | l < u x}) ∪ (A ∩ {x | u x ≤ l}) := by
    intro x hx
    by_cases hxl : l < u x
    · exact Or.inl ⟨hx,hxl⟩
    · exact Or.inr ⟨hx,le_of_not_gt hxl⟩
  have hsum : μ A ≤ μ (A ∩ {x | l < u x})+μ (A ∩ {x | u x ≤ l}) :=
    (measure_mono hcover).trans (measure_union_le _ _)
  have hsum' : μ A ≤ μ (A ∩ {x | l < u x})+μ A/2 :=
    hsum.trans (add_le_add le_rfl hb)
  have hh : μ A/2+μ A/2 ≤ μ (A ∩ {x | l < u x})+μ A/2 := by
    simpa only [ENNReal.add_halves] using hsum'
  exact ENNReal.le_of_add_le_add_right (ENNReal.div_ne_top hAtop (by norm_num)) hh

/-- Deterministic intrinsic decay below the Chebyshev level. The constants
C,m are chosen before N, the elapsed time, the actual moment, and mass of the initial slice. -/
private theorem negative_moment_deterministic_threshold (p C m N q D A : ℝ)
    (hp : 2 < p) (hC : 0 < C) (hm : 0 < m) (hN : 0 < N)
    (hq : 0 ≤ q) (hD : 0 < D) (hmA : m ≤ A)
    (hbound : D ≤ C*(N^(2-p)+q)) :
    (2*C/m)^(-1/(p-2))*N*(1+N^(p-2)*q)^(-1/(p-2)) ≤
      (2*D/A)^(-1/(p-2)) := by
  have hA : 0 < A := hm.trans_le hmA
  have hnp : 0 < N^(2-p) := Real.rpow_pos_of_pos hN _
  have hsum : 0 < N^(2-p)+q := add_pos_of_pos_of_nonneg hnp hq
  have harg : 0 < 1+N^(p-2)*q := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (Real.rpow_pos_of_pos hN _).le hq)
  have hbase : 2*D/A ≤ (2*C/m)*(N^(2-p)+q) := by
    calc
      _ ≤ (2*(C*(N^(2-p)+q)))/A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound zero_le_two) hA.le
      _ ≤ (2*(C*(N^(2-p)+q)))/m :=
        div_le_div_of_nonneg_left (by positivity) hm hmA
      _ = _ := by ring
  have hinv : N^(2-p)*N^(p-2) = 1 := by
    rw [← Real.rpow_add hN,show 2-p+(p-2) = 0 by ring,Real.rpow_zero]
  have hfactor : N^(2-p)+q = N^(2-p)*(1+N^(p-2)*q) := by
    rw [mul_add,mul_one,← mul_assoc,hinv,one_mul]
  have hpower : (N^(2-p))^(-1/(p-2)) = N := by
    rw [← Real.rpow_mul hN.le,
      show (2-p)*(-1/(p-2)) = 1 by field_simp [(sub_pos.mpr hp).ne']; ring,
      Real.rpow_one]
  have heq : ((2*C/m)*(N^(2-p)+q))^(-1/(p-2)) =
      (2*C/m)^(-1/(p-2))*N*(1+N^(p-2)*q)^(-1/(p-2)) := by
    rw [hfactor,Real.mul_rpow (div_pos (mul_pos zero_lt_two hC) hm).le (mul_pos hnp harg).le,
      Real.mul_rpow hnp.le harg.le,hpower]
    ring
  rw [← heq]
  exact Real.rpow_le_rpow_of_nonpos (div_pos (mul_pos zero_lt_two hD) hA) hbase
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_pos.mpr hp).le)

/-- Discarding the favorable spatial term and removing the regularization is
valid in the extended integral. The inverse moment is the limit of the regularized moments
in `ℝ≥0∞`. -/
private theorem negative_moment_bound_of_regularized_bounds {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u ψ : α → ℝ} {p : ℝ} {D : ℝ≥0∞}
    (hp : 2 < p) (hu : AEStronglyMeasurable u μ) (hψ : AEStronglyMeasurable ψ μ)
    (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) (hψ0 : ∀ᵐ x ∂μ, 0 ≤ ψ x)
    {ρ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (hρanti : Antitone ρ)
    (hρlim : Tendsto ρ atTop (𝓝 0)) {E : ℕ → ℝ≥0∞}
    (hbound : ∀ k, (∫⁻ x, ENNReal.ofReal ((u x+ρ k)^(2-p)*(ψ x)^p) ∂μ)+E k ≤ D) :
    (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p) ∂μ) ≤ D := by
  apply le_of_tendsto (tendsto_regularized_negative_moment hp hu hψ hu0 hψ0 hρ hρanti hρlim)
  exact Eventually.of_forall fun k => (le_add_right le_rfl).trans (hbound k)

/-- The separator's actual positive-state support bounds the regularized
initial inverse moment uniformly in rho, including the zero-cutoff region. -/
private theorem regularized_initial_negative_moment_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u ψ : α → ℝ} {p L ρ : ℝ} (hp : 2 < p)
    (hL : 0 < L) (hρ : 0 < ρ)
    (hψ : ∀ᵐ x ∂μ, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hsupport : ∀ᵐ x ∂μ, ψ x ≠ 0 → L/2 ≤ u x) :
    (∫⁻ x, ENNReal.ofReal ((u x+ρ)^(2-p)*(ψ x)^p) ∂μ) ≤
      ENNReal.ofReal ((L/2)^(2-p))*μ univ := by
  calc
    _ ≤ ∫⁻ _ : α, ENNReal.ofReal ((L/2)^(2-p)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hψ,hsupport] with x hψx hs
      by_cases hx : ψ x = 0
      · simp only [hx,Real.zero_rpow (by linarith : p ≠ 0),mul_zero,ENNReal.ofReal_zero]
        exact zero_le
      · have hstate : L/2 ≤ u x := hs hx
        have hpos : 0 < L/2 := div_pos hL zero_lt_two
        have hpower := Real.rpow_le_rpow_of_nonpos hpos
          (hstate.trans (le_add_of_nonneg_right hρ.le)) (by linarith : 2-p ≤ 0)
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (u x+ρ)^(2-p)*1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one hψx.1 hψx.2 (by linarith : 0 ≤ p)) (Real.rpow_nonneg (by linarith) _)
          _ = (u x+ρ)^(2-p) := mul_one _
          _ ≤ _ := hpower
    _ = _ := lintegral_const _

/-- Full right-hand regularization limit, not merely a chosen subsequence.
This is the source's rho-down-to-zero assertion on the extended moment. -/
private theorem tendsto_regularized_negative_moment_right {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u ψ : α → ℝ} {p : ℝ} (hp : 2 < p)
    (hu : AEStronglyMeasurable u μ) (hψ : AEStronglyMeasurable ψ μ)
    (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) (hψ0 : ∀ᵐ x ∂μ, 0 ≤ ψ x) :
    Tendsto (fun ρ : ℝ => ∫⁻ x, ENNReal.ofReal ((u x+ρ)^(2-p)*(ψ x)^p) ∂μ)
      (𝓝[>] 0) (𝓝 (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p) ∂μ)) := by
  let f := fun ρ : ℝ => ∫⁻ x, ENNReal.ofReal ((u x+ρ)^(2-p)*(ψ x)^p) ∂μ
  have hanti : AntitoneOn f (Ioi 0) := by
    intro r hr s _hs hrs
    apply lintegral_mono_ae
    filter_upwards [hu0,hψ0] with x hx hψx
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
      (add_pos_of_nonneg_of_pos hx hr) (add_le_add le_rfl hrs) (by linarith))
      (Real.rpow_nonneg hψx _)
  have ht := hanti.tendsto_nhdsGT (OrderTop.bddAbove _)
  let ρ := fun k : ℕ => 1/((k : ℝ)+1)
  have hρ (k : ℕ) : 0 < ρ k := by dsimp only [ρ]; positivity
  have hρanti : Antitone ρ := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl)
  have hρlim : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hρright : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hρlim,Eventually.of_forall hρ⟩
  have hseq := tendsto_regularized_negative_moment hp hu hψ hu0 hψ0 hρ hρanti hρlim
  have heq := tendsto_nhds_unique (ht.comp hρright) hseq
  rw [heq] at ht
  exact ht

/-- For p > 2 and almost-everywhere strongly measurable value and separator on a finite measure
space, take a subset of measure at least m > 0 where the separator equals one. The bounded
negative moment gives a fixed positive fraction of the ambient measure strictly above the
intrinsic threshold. -/
private theorem negative_moment_positive_fraction {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {u ψ : α → ℝ} {A : Set α}
    {p C m N q D : ℝ} (hp : 2 < p) (hC : 0 < C) (hm : 0 < m)
    (hN : 0 < N) (hq : 0 ≤ q) (hD : 0 < D) (hmA : m ≤ (μ A).toReal)
    (hbound : D ≤ C*(N^(2-p)+q)) (hu : AEStronglyMeasurable u μ)
    (hψ : AEStronglyMeasurable ψ μ) (hA : ∀ x ∈ A, ψ x = 1)
    (hmoment : (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal ((ψ x)^p) ∂μ) ≤ ENNReal.ofReal D) :
    let c := (2*C/m)^(-1/(p-2))
    let ν := min (1/2) (m/(2*(μ univ).toReal))
    0 < c ∧ ν ∈ Ioo 0 1 ∧
      ENNReal.ofReal ν*μ univ ≤ μ {x | c*N*(1+N^(p-2)*q)^(-1/(p-2)) < u x} := by
  let c := (2*C/m)^(-1/(p-2))
  let ν := min (1/2) (m/(2*(μ univ).toReal))
  have hma : 0 < (μ A).toReal := hm.trans_le hmA
  have hA0 : μ A ≠ 0 := (ENNReal.toReal_pos_iff.mp hma).1.ne'
  have hAtop : μ A ≠ ⊤ := measure_ne_top μ A
  have htotal : 0 < (μ univ).toReal := hma.trans_le
    (ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ A)))
  have hν : ν ∈ Ioo 0 1 := by
    refine ⟨lt_min (by norm_num) (div_pos hm (mul_pos zero_lt_two htotal)),?_⟩
    exact (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨Real.rpow_pos_of_pos (div_pos (mul_pos zero_lt_two hC) hm) _,hν,?_⟩
  have hhalf := (negative_moment_half_mass hp hD hu hψ hA hA0 hAtop hmoment).2
  have hthreshold := negative_moment_deterministic_threshold p C m N q D (μ A).toReal
    hp hC hm hN hq hD hmA hbound
  have hνm : ν*(μ univ).toReal ≤ m/2 := by
    have hh := (le_div_iff₀ (mul_pos zero_lt_two htotal)).mp (min_le_right (1/2) (m/(2*(μ univ).toReal)))
    change ν*(2*(μ univ).toReal) ≤ m at hh
    linarith only [hh]
  calc
    ENNReal.ofReal ν*μ univ = ENNReal.ofReal (ν*(μ univ).toReal) := by
      rw [ENNReal.ofReal_mul hν.1.le,ENNReal.ofReal_toReal (measure_ne_top μ univ)]
    _ ≤ ENNReal.ofReal (m/2) := ENNReal.ofReal_le_ofReal hνm
    _ ≤ μ A/2 := by
      calc
        _ ≤ ENNReal.ofReal ((μ A).toReal/2) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmA zero_le_two)
        _ = μ A/2 := by
          rw [ENNReal.ofReal_div_of_pos zero_lt_two,ENNReal.ofReal_toReal hAtop]
          norm_num
    _ ≤ μ (A ∩ {x | (2*D/(μ A).toReal)^(-1/(p-2)) < u x}) := hhalf
    _ ≤ _ := measure_mono (fun x hx => lt_of_le_of_lt hthreshold hx.2)


open Wiener.Evolution

/-- The original Raw supersolution admits the literal negative-power test of
its actual forward average. Every mixed membership and the distribution
identity are produced internally. No averaged residual inequality is assumed. -/
private theorem raw_forward_negative_power_test {n : ℕ} {p : PParabolic.Exponent}
    (hp : 2 < p.val) {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (M : ℝ) (hM : 0 ≤ M)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M)
    (ρ h : ℝ) (hρ : 0 < ρ) (hh : 0 < h)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-h))
    (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
    let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
      (fun y => PParabolic.Equation.pFlux p (G y) i)
    let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
    let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b G
    let f := fun y => η y*(vh y+ρ)^(1-p.val)
    let g := fun y => (η y*((1-p.val)*(vh y+ρ)^(-p.val))) • Gh y +
      (vh y+ρ)^(1-p.val) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y*f y) μ ∧
    (∀ i, Integrable (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*g y i) μ) ∧
    0 ≤ (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y*f y +
      ∑ i, PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2*g y i ∂μ) := by
  let hb := hc.isBounded.subset subset_closure
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let Ω := PParabolic.spaceTimeCylinder D a (b-h)
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
  let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b G
  have hE := hu.1.2.2 D hD hc a b hab hQ
  have hEh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh a (b-h)
  have havg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h), vh y ∈ Icc 0 M :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue_range hb hE hrange hh le_rfl (sub_add_cancel b h).le
  have hB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h), ‖vh y‖ ≤ M := by
    filter_upwards [havg] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg hy.1]
    exact hy.2
  obtain ⟨J,N,A,_hJ,_hJc,hN,_hA0,hA,hagree⟩ :=
    exists_regularized_negative_power_extension p.val ρ M hp hρ hM
  let fN := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue η N vh
  let gN := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient η N vh Gh
  obtain ⟨hfN,hgN⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp hD hb hEh M hB
    η hη hcη hsη N hN hA
  have hweak := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_spatialDistribution hD hb hEh M hB
    η hη hcη hsη N hN hA
  have hΩ : MeasurableSet Ω := hD.measurableSet.prod measurableSet_Ioo
  have havg' : ∀ᵐ y ∂volume, y ∈ Ω → vh y ∈ Icc 0 M := by
    have heq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h) = volume.restrict Ω := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    rw [heq] at havg
    exact (ae_restrict_iff' hΩ).mp havg
  let B := ρ^(1-p.val)
  have hBpos : 0 < B := Real.rpow_pos_of_pos hρ _
  have hfNB : ∀ᵐ y ∂volume, 0 ≤ fN y ∧ fN y ≤ B := by
    filter_upwards [havg'] with y hy
    by_cases hs : y ∈ tsupport η
    · have hr := hy (hsη hs)
      have hstate : 0 < vh y+ρ := add_pos_of_nonneg_of_pos hr.1 hρ
      change 0 ≤ η y*N (vh y) ∧ η y*N (vh y) ≤ B
      rw [(hagree _ hr).2.1]
      refine ⟨mul_nonneg (hη01 y).1 (Real.rpow_nonneg hstate.le _),?_⟩
      calc
        _ ≤ (vh y+ρ)^(1-p.val) :=
          mul_le_of_le_one_left (Real.rpow_nonneg hstate.le _) (hη01 y).2
        _ ≤ B := Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_left hr.1) (by linarith)
    · change 0 ≤ η y*N (vh y) ∧ η y*N (vh y) ≤ B
      rw [image_eq_zero_of_notMem_tsupport hs,zero_mul]
      exact ⟨le_rfl,hBpos.le⟩
  let fclip := fun y => max 0 (min B (fN y))
  have hfclip : fclip =ᵐ[volume] fN := by
    filter_upwards [hfNB] with y hy
    change max 0 (min B (fN y)) = fN y
    rw [min_eq_right hy.2,max_eq_right hy.1]
  have hfcm : AEStronglyMeasurable fclip volume := by
    have hclipc : Continuous (fun r : ℝ => max 0 (min B r)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact hclipc.comp_aestronglyMeasurable hfN.aestronglyMeasurable
  have hfcs : Function.support fclip ⊆ tsupport η := by
    intro y hy
    by_contra hs
    apply hy
    change max 0 (min B (η y*N (vh y))) = 0
    rw [image_eq_zero_of_notMem_tsupport hs,zero_mul,min_eq_right hBpos.le,max_self]
  have hfc0 (y : PParabolic.Space n × ℝ) : 0 ≤ fclip y := le_max_left _ _
  have hfcB (y : PParabolic.Space n × ℝ) : ‖fclip y‖ ≤ B := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hfc0 y)]
    exact max_le hBpos.le (min_le_left _ _)
  have hwc : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient fclip gN := by
    intro i φ hφ hcφ
    calc
      _ = ∫ y, fN y*fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i,0) :=
        integral_congr_ae (hfclip.mono fun y hy => congrArg (fun r : ℝ => r*fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i,0)) hy)
      _ = _ := hweak i φ hφ hcφ
  have hres := (PParabolic.IsWeakSupersolutionWith.Internal.forward_bounded_test (hu := hu) D hD hc a b hab hQ h hh (tsupport η) hcη hsη
    fclip gN hfcs hfcm B hfcB hfc0 hgN hwc)
  have hμ : μ ≤ (volume : Measure (PParabolic.Space n × ℝ)) := by
    have heq := Measure.prod_restrict (μ := (volume : Measure (PParabolic.Space n)))
      (ν := (volume : Measure ℝ)) D (univ : Set ℝ)
    simp only [Measure.restrict_univ,← Measure.volume_eq_prod] at heq
    change (volume.restrict D).prod (volume : Measure ℝ) ≤ (volume : Measure (PParabolic.Space n × ℝ))
    rw [heq]
    exact Measure.restrict_le_self
  have hval : fclip =ᵐ[μ] (fun y => η y*(vh y+ρ)^(1-p.val)) := by
    filter_upwards [ae_mono hμ hfclip,ae_mono hμ havg'] with y hc hy
    rw [hc]
    by_cases hs : y ∈ tsupport η
    · change η y*N (vh y) = _
      rw [(hagree _ (hy (hsη hs))).2.1]
    · change η y*N (vh y) = _
      rw [image_eq_zero_of_notMem_tsupport hs,zero_mul,zero_mul]
  have hgrad : gN =ᵐ[μ] (fun y => (η y*((1-p.val)*(vh y+ρ)^(-p.val))) • Gh y +
      (vh y+ρ)^(1-p.val) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) := by
    filter_upwards [ae_mono hμ havg'] with y hy
    by_cases hs : y ∈ tsupport η
    · change (η y*deriv N (vh y)) • Gh y + N (vh y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = _
      rw [(hagree _ (hy (hsη hs))).2.1,(hagree _ (hy (hsη hs))).2.2]
    · dsimp only [gN]
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero η N vh Gh hs]
      have hd : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ η y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
        rw [fderiv_of_notMem_tsupport ℝ hs,zero_apply]
      rw [image_eq_zero_of_notMem_tsupport hs,zero_mul,zero_smul,hd,smul_zero,add_zero]
  refine ⟨?_,?_,?_⟩
  · exact hres.1.congr (hval.mono fun y hy => congrArg (fun r : ℝ =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u) y*r) hy)
  · intro i
    exact (hres.2.1 i).congr (hgrad.mono fun y hy => congrArg (fun r : PParabolic.HilbertVec n =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b
        (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2*r i) hy)
  · apply hres.2.2.trans_eq
    apply integral_congr_ae
    filter_upwards [hval,hgrad] with y hy hg
    rw [hy,hg]



/-- The literal separator factor is a scaled capped lower truncation. -/
private theorem separator_factor_eq_capped (L r : ℝ) (hL : 0 < L) :
    1-min 1 (2*max (L-r) 0/L) = 1-(2/L)*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (L/2) (L-r) := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart
  rw [mul_min_of_nonneg _ _ (div_pos zero_lt_two hL).le,
    show (2/L)*(L/2) = 1 by field_simp,
    show (2/L)*max (L-r) 0 = 2*max (L-r) 0/L by ring]

/-- For L > 0, the separator factor lies in the unit interval. It vanishes at levels at most L/2 and
equals one at levels at least L. -/
private theorem separator_factor_properties (L r : ℝ) (hL : 0 < L) :
    let f := 1-min 1 (2*max (L-r) 0/L)
    0 ≤ f ∧ f ≤ 1 ∧ (L ≤ r → f=1) ∧ (r ≤ L/2 → f=0) ∧ (f ≠ 0 → L/2 < r) := by
  have hc : 0 ≤ 2*max (L-r) 0/L := div_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) hL.le
  have hmin : 0 ≤ min 1 (2*max (L-r) 0/L) := le_min zero_le_one hc
  refine ⟨sub_nonneg.mpr (min_le_left _ _),sub_le_self _ hmin,?_,?_,?_⟩
  · intro hr
    rw [max_eq_right (sub_nonpos.mpr hr),mul_zero,zero_div,min_eq_right zero_le_one,sub_zero]
  · intro hr
    have hh : 1 ≤ 2*max (L-r) 0/L := (le_div_iff₀ hL).mpr (by
      have hm := le_max_left (L-r) 0
      linarith only [hr,hm])
    rw [min_eq_left hh,sub_self]
  · intro hf
    by_contra hle
    have hr : r ≤ L/2 := le_of_not_gt hle
    have hh : 1 ≤ 2*max (L-r) 0/L := (le_div_iff₀ hL).mpr (by
      have hm := le_max_left (L-r) 0
      linarith only [hr,hm])
    exact hf (by rw [min_eq_left hh,sub_self])

/-- Construct the source's nonsmooth separator at any genuine Sobolev slice,
with its explicit physical gradient and original source-level support. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_at_sobolev_slice {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {u : PParabolic.Space n → ℝ} {G : PParabolic.Space n → PParabolic.HilbertVec n}
    (hu : MemLp u p.q (volume.restrict D)) (hG : MemLp G p.q (volume.restrict D))
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn D u (fun x => (G x).toVec))
    (L : ℝ) (hL : 0 < L) (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D)
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    let f := fun x => 1-min 1 (2*max (L-u x) 0/L)
    let ψ := fun x => φ x*f x
    let Ψ := fun x => f x • PParabolic.FunctionSpaces.smoothSpatialGradient φ x +
      (2*φ x/L) • (if L/2 < u x ∧ u x < L then G x else 0)
    HasCompactSupport ψ ∧ tsupport ψ ⊆ tsupport φ ∧
    MemLp ψ p.q (volume.restrict D) ∧ MemLp Ψ p.q (volume.restrict D) ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn D ψ (fun x => (Ψ x).toVec) ∧
    (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
    (∀ x, φ x=1 → L ≤ u x → ψ x=1) ∧
    (∀ x, u x ≤ L/2 → ψ x=0) ∧ (∀ x, ψ x ≠ 0 → L/2 < u x) := by
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let f := fun x => 1-min 1 (2*max (L-u x) 0/L)
  let mask := fun x => if L/2 < u x ∧ u x < L then G x else 0
  let ψ := fun x => φ x*f x
  let Ψ := fun x => f x • PParabolic.FunctionSpaces.smoothSpatialGradient φ x + (2*φ x/L) • mask x
  have hfm : AEStronglyMeasurable f μ :=
    (show Continuous (fun r : ℝ => 1-min 1 (2*max (L-r) 0/L)) by fun_prop).comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hf01 (x : PParabolic.Space n) : 0 ≤ f x ∧ f x ≤ 1 :=
    ⟨(Wiener.LocalEnergy.Degenerate.separator_factor_properties L (u x) hL).1,(Wiener.LocalEnergy.Degenerate.separator_factor_properties L (u x) hL).2.1⟩
  have hf : MemLp f ∞ μ := MemLp.of_bound hfm 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf01 x).1]; exact (hf01 x).2)
  have hmaskm : MemLp mask p.q μ := by
    have hs : NullMeasurableSet {x | L/2 < u x ∧ u x < L} μ :=
      (nullMeasurableSet_lt aemeasurable_const hu.aestronglyMeasurable.aemeasurable).inter
        (nullMeasurableSet_lt hu.aestronglyMeasurable.aemeasurable aemeasurable_const)
    have hm : AEStronglyMeasurable mask μ := by
      apply (hG.aestronglyMeasurable.indicator₀ hs).congr
      filter_upwards with x
      change {x | L/2 < u x ∧ u x < L}.indicator G x =
        (if L/2 < u x ∧ u x < L then G x else 0)
      by_cases hx : L/2 < u x ∧ u x < L
      · exact (Set.indicator_of_mem (s := {y : PParabolic.Space n | L/2 < u y ∧ u y < L}) (a := x) hx G).trans (if_pos hx).symm
      · exact (Set.indicator_of_notMem (s := {y : PParabolic.Space n | L/2 < u y ∧ u y < L}) (a := x) hx G).trans (if_neg hx).symm
    have hG' : MemLp G p.q μ := by simpa only [μ] using! hG
    apply hG'.mono hm
    filter_upwards with x
    dsimp only [mask]
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (G x)
  have hgradφ : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) p.q μ :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hφ).memLp_of_hasCompactSupport (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcφ)
  have hφm : MemLp φ ∞ μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
  have hcoef : MemLp (fun x => 2*φ x/L) ∞ μ := by
    have hh := hφm.const_mul (2/L)
    apply hh.ae_eq
    filter_upwards with x
    ring
  have hΨ : MemLp Ψ p.q μ := (hf.smul hgradφ).add (hcoef.smul hmaskm)
  have hψ : MemLp ψ p.q μ := by
    simpa only [ψ,mul_comm] using!
      (hφ.continuous.memLp_of_hasCompactSupport hcφ : MemLp φ p.q μ).mul hf
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := u
      grad := fun x => (G x).toVec
      memLp := hu
      gradMemLp := fun i => hG.eval_piLp i
      hasWeakGradient := hw }
  let cap := fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (L/2) (L-u x)
  have hcapm : MemLp cap p.q μ := by
    apply MemLp.of_bound
      (((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz (L/2)).continuous.comp
        (continuous_const.sub continuous_id)).comp_aestronglyMeasurable hu.aestronglyMeasurable) (L/2)
    filter_upwards with x
    change ‖min (L/2) (max (L-u x) 0)‖ ≤ L/2
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (div_pos hL zero_lt_two).le (le_max_right _ _))]
    exact min_le_left _ _
  have hcapw := PParabolic.Equation.Internal.LocalEnergy.Weak.capped_lower_weakGradient p D ho hb w L (L/2) (div_pos hL zero_lt_two)
  have hscaled := PParabolic.FunctionSpaces.Internal.weakGradient_smul (-(2/L)) hcapw
  have hconst : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun _ => (1 : ℝ)) (fun _ _ => 0) := by
    have ht := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D)
      (fun i => PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i)
        (contDiff_const : ContDiff ℝ 1 (fun _ : PParabolic.Space n => (1 : ℝ))))
    simpa only [fderiv_const_apply,zero_apply] using ht
  have hscaledg (i : Fin n) : MemLp (fun x => -(2/L) •
      (if L-L/2 < w x ∧ w x < L then -w.grad x i else 0)) p.q μ := by
    have heq : (fun x => -(2/L) • (if L-L/2 < w x ∧ w x < L then -w.grad x i else 0)) =
        fun x => (2/L)*mask x i := by
      funext x
      simp only [w,show L-L/2 = L/2 by ring,mask,smul_eq_mul]
      split_ifs <;> simp only [PiLp.zero_apply,neg_mul_neg,mul_zero,PParabolic.HilbertVec.toVec]
    rw [heq]
    exact (hmaskm.eval_piLp i).const_mul _
  have hfw : PParabolic.FunctionSpaces.HasWeakGradientOn D f (fun x i => (2/L)*mask x i) := by
    have hh := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p (memLp_const 1) (hcapm.const_smul (-(2/L)))
      (fun _ => MemLp.zero) hscaledg hconst hscaled
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hh))
    · filter_upwards with x
      change 1+(-(2/L))*cap x = f x
      rw [show f x = 1-(2/L)*cap x from Wiener.LocalEnergy.Degenerate.separator_factor_eq_capped L (u x) hL]
      ring
    · intro i
      filter_upwards with x
      change 0+(-(2/L)) • (if L-L/2 < w x ∧ w x < L then -w.grad x i else 0) = _
      simp only [show L-L/2 = L/2 by ring,w,mask,zero_add,smul_eq_mul,PParabolic.HilbertVec.toVec]
      split_ifs <;> simp only [PiLp.zero_apply,neg_mul_neg,mul_zero]
  let v : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := f
      grad := fun x i => (2/L)*mask x i
      memLp := hf.mono_exponent (le_top : p.q ≤ (∞ : ℝ≥0∞))
      gradMemLp := fun i => (hmaskm.eval_piLp i).const_mul _
      hasWeakGradient := hfw }
  have hweak := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.local_weakGradient_mul_C1 p ho v hφ hcφ hsφ
  have hψw : PParabolic.FunctionSpaces.HasWeakGradientOn D ψ (fun x => (Ψ x).toVec) := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hweak) EventuallyEq.rfl)
    intro i
    filter_upwards with x
    change φ x*((2/L)*mask x i)+f x*fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) =
      (f x • PParabolic.FunctionSpaces.smoothSpatialGradient φ x+(2*φ x/L) • mask x) i
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PParabolic.FunctionSpaces.smoothSpatialGradient]
    ring
  have hsψ : tsupport ψ ⊆ tsupport φ := by
    apply closure_mono
    intro x hx
    exact left_ne_zero_of_mul hx
  refine ⟨hcφ.isCompact.of_isClosed_subset isClosed_closure hsψ,hsψ,hψ,hΨ,hψw,?_,?_,?_,?_⟩
  · intro x
    exact ⟨mul_nonneg (hφ01 x).1 (hf01 x).1,
      (mul_le_mul_of_nonneg_left (hf01 x).2 (hφ01 x).1).trans (by simpa only [mul_one] using (hφ01 x).2)⟩
  · intro x hx huL
    change φ x*f x = 1
    dsimp only [f]
    rw [hx,(Wiener.LocalEnergy.Degenerate.separator_factor_properties L (u x) hL).2.2.1 huL,one_mul]
  · intro x hx
    change φ x*f x = 0
    dsimp only [f]
    rw [(Wiener.LocalEnergy.Degenerate.separator_factor_properties L (u x) hL).2.2.2.1 hx,mul_zero]
  · intro x hx
    exact (Wiener.LocalEnergy.Degenerate.separator_factor_properties L (u x) hL).2.2.2.2 (right_ne_zero_of_mul hx)



/-- The explicit source separator has controlled energy in terms of precisely
the weighted lower-truncation gradient selected by the energy averaging step. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_gradient_energy_bound {n : ℕ} (p : PParabolic.Exponent)
    (μ : Measure (PParabolic.Space n)) (L K : ℝ) (hL : 0 < L) (_hK : 0 ≤ K)
    (u φ : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hφ0 : ∀ x, 0 ≤ φ x) (hgradφ : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ≤ K) :
    let f := fun x => 1-min 1 (2*max (L-u x) 0/L)
    let Ψ := fun x => f x • PParabolic.FunctionSpaces.smoothSpatialGradient φ x+
      (2*φ x/L) • (if L/2 < u x ∧ u x < L then G x else 0)
    (∫⁻ x, ENNReal.ofReal (‖Ψ x‖^p.val) ∂μ) ≤
      (2 : ℝ≥0∞)^p.val*((ENNReal.ofReal K)^p.val*μ univ+
        (ENNReal.ofReal (2/L))^p.val*(∫⁻ x, ENNReal.ofReal ((φ x)^p.val*
          ‖if u x < L then -G x else 0‖^p.val) ∂μ)) := by
  let f := fun x => 1-min 1 (2*max (L-u x) 0/L)
  let A := fun x => f x • PParabolic.FunctionSpaces.smoothSpatialGradient φ x
  let B := fun x => (2*φ x/L) • (if L/2 < u x ∧ u x < L then G x else 0)
  let w := fun x => ENNReal.ofReal ((φ x)^p.val*‖if u x < L then -G x else 0‖^p.val)
  have hA (x : PParabolic.Space n) : ‖A x‖ₑ^p.val ≤ (ENNReal.ofReal K)^p.val := by
    apply ENNReal.rpow_le_rpow _ p.pos.le
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    change ‖f x • PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ≤ K
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Wiener.LocalEnergy.Degenerate.separator_factor_properties L (u x) hL).1]
    calc
      _ ≤ 1*‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ := mul_le_mul_of_nonneg_right
        (Wiener.LocalEnergy.Degenerate.separator_factor_properties L (u x) hL).2.1 (norm_nonneg _)
      _ ≤ K := by simpa only [one_mul] using hgradφ x
  have hB (x : PParabolic.Space n) : ‖B x‖ₑ^p.val ≤ (ENNReal.ofReal (2/L))^p.val*w x := by
    have hm : ‖if L/2 < u x ∧ u x < L then G x else 0‖^p.val ≤
        ‖if u x < L then -G x else 0‖^p.val := by
      by_cases hx : L/2 < u x ∧ u x < L
      · rw [if_pos hx,if_pos hx.2,norm_neg]
      · rw [if_neg hx,norm_zero,Real.zero_rpow p.pos.ne']
        exact Real.rpow_nonneg (norm_nonneg _) _
    rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
    have hnorm : ‖B x‖^p.val = (2/L)^p.val*(φ x)^p.val*
        ‖if L/2 < u x ∧ u x < L then G x else 0‖^p.val := by
      change ‖(2*φ x/L) • (if L/2 < u x ∧ u x < L then G x else 0)‖^p.val = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two (hφ0 x)) hL.le),
        show 2*φ x/L = (2/L)*φ x by ring,Real.mul_rpow (mul_nonneg (div_pos zero_lt_two hL).le (hφ0 x)) (norm_nonneg _),
        Real.mul_rpow (div_pos zero_lt_two hL).le (hφ0 x)]
    rw [hnorm]
    calc
      _ ≤ ENNReal.ofReal ((2/L)^p.val*(φ x)^p.val*‖if u x < L then -G x else 0‖^p.val) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm (mul_nonneg (Real.rpow_nonneg (div_pos zero_lt_two hL).le _) (Real.rpow_nonneg (hφ0 x) _)))
      _ = _ := by
        rw [mul_assoc,ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos zero_lt_two hL).le _),
          ← ENNReal.ofReal_rpow_of_nonneg (div_pos zero_lt_two hL).le p.pos.le]
  have hpoint (x : PParabolic.Space n) : ENNReal.ofReal (‖A x+B x‖^p.val) ≤
      (2 : ℝ≥0∞)^p.val*((ENNReal.ofReal K)^p.val+(ENNReal.ofReal (2/L))^p.val*w x) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,ofReal_norm]
    calc
      _ ≤ (‖A x‖ₑ+‖B x‖ₑ)^p.val := ENNReal.rpow_le_rpow (enorm_add_le _ _) p.pos.le
      _ ≤ (2 : ℝ≥0∞)^p.val*(‖A x‖ₑ^p.val+‖B x‖ₑ^p.val) :=
        ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ p.pos.le
      _ ≤ _ := mul_le_mul_right (add_le_add (hA x) (hB x)) _
  have htwo : (2 : ℝ≥0∞)^p.val ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg p.pos.le (by norm_num)
  have hcoef : (ENNReal.ofReal (2/L))^p.val ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ x, (2 : ℝ≥0∞)^p.val*((ENNReal.ofReal K)^p.val+(ENNReal.ofReal (2/L))^p.val*w x) ∂μ :=
      lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_const_mul' _ _ htwo,lintegral_add_left measurable_const,lintegral_const,
        lintegral_const_mul' _ _ hcoef]

/-- Averaging selects an actual good source slice, while avoiding an arbitrary
source null set. The threshold is exactly twice the total bound divided by S. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_energy_selected_good_slice (S : ℝ) (hS : 0 < S)
    (F : ℝ → ℝ≥0∞) (P : ℝ → Prop)
    (hF : AEMeasurable F (volume.restrict (Ioo (S/2) S)))
    (hP : ∀ᵐ t ∂volume.restrict (Ioo (S/2) S), P t) :
    ∃ t ∈ Ioo (S/2) S, P t ∧
      F t ≤ (∫⁻ s in Ioo (S/2) S, F s)/ENNReal.ofReal (S/2) := by
  let μ := volume.restrict (Ioo (S/2) S)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmass : μ univ = ENNReal.ofReal (S/2) := by
    rw [Measure.restrict_apply_univ,Real.volume_Ioo,show S-S/2 = S/2 by ring]
  have hμ : μ ≠ 0 := by
    intro hz
    have hm : μ univ = 0 := by rw [hz]; rfl
    rw [hmass] at hm
    exact (ENNReal.ofReal_ne_zero_iff.mpr (div_pos hS zero_lt_two)) hm
  have hnull : μ {t | ¬(t ∈ Ioo (S/2) S ∧ P t)} = 0 := by
    apply ae_iff.mp
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hP] with t ht hp
    exact ⟨ht,hp⟩
  obtain ⟨t,ht,hFt⟩ := exists_notMem_null_le_laverage hμ hF hnull
  have ht' : t ∈ Ioo (S/2) S ∧ P t := by simpa only [mem_ofPred_eq,not_not] using ht
  refine ⟨t,ht'.1,ht'.2,?_⟩
  simpa only [laverage_eq,hmass] using hFt


open Wiener.Evolution

/-- The actual forward averages produce strongly convergent nonlinear test
gradients, including the nonzero constant of a negative-power extension. -/
private theorem nonlinear_gradient_averages_tendsto {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (_hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (N : ℝ → ℝ) (hN : ContDiff ℝ 1 N) {A : ℝ} (hA : ∀ r, |deriv N r| ≤ A)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let us := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u
    let Gs := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G
    let g := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient η N u G
    let gs := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient η N (us j) (Gs j)
    MemLp g p.q μ ∧ (∀ j, MemLp (gs j) p.q μ) ∧
    Tendsto (fun j => eLpNorm (fun y => gs j y-g y) p.q μ) atTop (𝓝 0) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let us := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u
  let Gs := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G
  have hEs (j : ℕ) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE (hs j) a b
  have hq : MemLp η ∞ μ := hη.continuous.memLp_of_hasCompactSupport hcη
  have hdq : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) ∞ μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hη hcη ∞ μ
  have hmem (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (hv : MemLp v p.q μ) (hg : MemLp g p.q μ) :
      MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient η N v g) p.q μ := by
    have hmain := PParabolic.FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hv.aestronglyMeasurable hg hN hA
    have hNv := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hv hN hA
    have h₁ : MemLp (fun y => η y • (deriv N (v y) • g y)) p.q μ := hq.smul hmain
    have h₂ : MemLp (fun y => N (v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) p.q μ := hNv.smul hdq
    have hh := h₁.add h₂
    simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient,Pi.add_apply,Pi.smul_apply,smul_smul] using! hh
  have hgm := hmem u G hE.value_memLp hE.gradient_memLp
  have hgsm (j : ℕ) := hmem (us j) (Gs j) (hEs j).value_memLp (hEs j).gradient_memLp
  refine ⟨hgm,hgsm,?_⟩
  have hactual := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto (hE := hE) hs hst)
  have hpt := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.tendsto_deriv_smul p
    (fun j => (hEs j).value_memLp.aestronglyMeasurable) hE.value_memLp.aestronglyMeasurable
    (fun j => (hEs j).gradient_memLp) hE.gradient_memLp hactual.1 hactual.2.1 hN hA
  obtain ⟨C,hC⟩ := hη.continuous.norm.bddAbove_range_of_hasCompactSupport hcη.norm
  obtain ⟨B,hB⟩ := (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hη).norm.bddAbove_range_of_hasCompactSupport
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcη).norm
  have hdc := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hη
  have hderc := hN.continuous_deriv (by norm_num)
  have h₁ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hpt (C := C)
    (f := fun j y => η y • (deriv N (us j y) • Gs j y-deriv N (u y) • G y))
    (fun j => Eventually.of_forall fun y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC (mem_range_self y)) (norm_nonneg _))
    (fun j => hη.continuous.aestronglyMeasurable.smul
      (((hderc.comp_aestronglyMeasurable (hEs j).value_memLp.aestronglyMeasurable).smul
        (hEs j).gradient_memLp.aestronglyMeasurable).sub
        ((hderc.comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable).smul
          hE.gradient_memLp.aestronglyMeasurable)))
  have hA0 := PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA
  have h₂ : Tendsto (fun j => eLpNorm (fun y => (N (us j y)-N (u y)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
      p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hactual.1 (C := A*B)
    · intro j
      filter_upwards with y
      have hLip := (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hN hA).dist_le_mul (us j y) (u y)
      have hLip' : ‖N (us j y)-N (u y)‖ ≤ A*‖us j y-u y‖ := by
        simpa only [Real.dist_eq,Real.norm_eq_abs,Real.coe_toNNReal _ hA0] using hLip
      rw [norm_smul]
      calc
        _ ≤ (A*‖us j y-u y‖)*B := mul_le_mul hLip' (hB (mem_range_self y))
          (norm_nonneg _) (mul_nonneg hA0 (norm_nonneg _))
        _ = _ := by ring
    · intro j
      exact ((hN.continuous.comp_aestronglyMeasurable (hEs j).value_memLp.aestronglyMeasurable).sub
        (hN.continuous.comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable)).smul
        hdc.aestronglyMeasurable
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using h₁.add h₂) (fun _ => zero_le)
  intro j
  have heq : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient η N (us j) (Gs j) y-
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient η N u G y) = fun y =>
      η y • (deriv N (us j y) • Gs j y-deriv N (u y) • G y) +
      (N (us j y)-N (u y)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y := by
    funext y
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient,mul_smul,smul_sub,sub_smul]
    abel
  dsimp only
  rw [heq]
  exact eLpNorm_add_le Fact.out

/-- Strong spatial-flux passage for the actual averaged nonlinear test. The
limiting pairing retains the exact principal and cutoff terms. -/
private theorem nonlinear_spatial_pairing_averages_tendsto {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (N : ℝ → ℝ) (hN : ContDiff ℝ 1 N) {A : ℝ} (hA : ∀ r, |deriv N r| ≤ A)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let gs := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient η N
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G)
    let Fs := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
    let P := fun y => η y*deriv N (u y)*‖G y‖^p.val +
      N (u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
    (∀ j i, Integrable (fun y => Fs j i y*gs j y i) μ) ∧ Integrable P μ ∧
    Tendsto (fun j => ∫ y, ∑ i, Fs j i y*gs j y i ∂μ) atTop (𝓝 (∫ y, P y ∂μ)) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let g := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient η N u G
  let gs := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient η N
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u) (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G)
  let Fs := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
  obtain ⟨hgm,hgsm,hgt⟩ := nonlinear_gradient_averages_tendsto hD hb hE η hη hcη N hN hA hs hst
  have hFt := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto (hE := hE) hs hst)).2.2
  have hF : MemLp (fun y => PParabolic.Equation.pFlux p (G y)) p.dual.q μ := PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp
  have hFs (j : ℕ) (i : Fin n) : MemLp (Fs j i) p.dual.q μ := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)) (hs j)).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hsi (j : ℕ) (i : Fin n) : Integrable (fun y => Fs j i y*gs j y i) μ := (hFs j i).integrable_mul ((hgsm j).eval_piLp i)
  have hi (i : Fin n) : Integrable (fun y => PParabolic.Equation.pFlux p (G y) i*g y i) μ := (hF.eval_piLp i).integrable_mul (hgm.eval_piLp i)
  have ht (i : Fin n) : Tendsto (fun j => ∫ y, Fs j i y*gs j y i ∂μ) atTop
      (𝓝 (∫ y, PParabolic.Equation.pFlux p (G y) i*g y i ∂μ)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_mul_of_strong_pair p (hF.eval_piLp i) (hgm.eval_piLp i)
      (fun j => hFs j i) (fun j => (hgsm j).eval_piLp i) (hFt i)
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hgt (C := 1)
    · intro j
      filter_upwards with y
      simpa only [one_mul,PiLp.sub_apply] using! PiLp.norm_apply_le (gs j y-g y) i
    · exact fun j => (((hgsm j).sub hgm).eval_piLp i).aestronglyMeasurable
  have hid (y : PParabolic.Space n × ℝ) : (∑ i, PParabolic.Equation.pFlux p (G y) i*g y i) =
      η y*deriv N (u y)*‖G y‖^p.val + N (u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.sum_coordinates_eq_inner]
    dsimp only [g,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient]
    rw [inner_add_right,inner_smul_right,inner_smul_right,real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
  refine ⟨hsi,?_,?_⟩
  · exact (integrable_finsetSum Finset.univ (fun i _ => hi i)).congr (Eventually.of_forall hid)
  · have htSum := tendsto_finsetSum Finset.univ (fun i _ => ht i)
    have heq (j : ℕ) : (∑ i, ∫ y, Fs j i y*gs j y i ∂μ) =
        ∫ y, ∑ i, Fs j i y*gs j y i ∂μ :=
      (integral_finsetSum Finset.univ (fun i _ => hsi j i)).symm
    have heq0 : (∑ i, ∫ y, PParabolic.Equation.pFlux p (G y) i*g y i ∂μ) =
        ∫ y, η y*deriv N (u y)*‖G y‖^p.val +
          N (u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ := by
      rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
      exact integral_congr_ae (Eventually.of_forall hid)
    simpa only [heq,heq0] using htSum


open Wiener.Evolution

/-- The actual zero-extended source has range [0,M], so all its forward
averages have that range, uniformly over every time on almost every fiber. -/
private theorem source_average_range_all_times {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hb : Bornology.IsBounded D) {a b M : ℝ} (hM : 0 ≤ M)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M) :
    ∀ᵐ x ∂volume.restrict D, ∀ h t : ℝ, 0 < h →
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u (x,t) ∈ Icc 0 M := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
  have hvi : Integrable v ((volume.restrict D).prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp u
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  filter_upwards [hvi.prod_right_ae,Measure.ae_ae_of_ae_prod hrange] with x hx hxr
  have hvrange : ∀ᵐ t ∂volume, 0 ≤ v (x,t) ∧ v (x,t) ≤ M := by
    have ht := (ae_restrict_iff' measurableSet_Ioo).mp hxr
    filter_upwards [ht] with t ht
    by_cases hm : t ∈ Ioo a b
    · simpa only [v,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,
        Set.indicator_of_mem (show (x,t) ∈ univ ×ˢ Ioo a b from ⟨mem_univ x,hm⟩)] using ht hm
    · have hn : (x,t) ∉ univ ×ˢ Ioo a b := fun h => hm h.2
      simp only [v,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,Set.indicator_of_notMem hn]
      exact ⟨le_rfl,hM⟩
  intro h t hh
  exact negative_power_movingTimeAverage_range hx.locallyIntegrable hh
    (ae_restrict_of_ae hvrange) ⟨le_rfl,le_rfl⟩

/-- Joint nonlinear time integration by parts from the original bounded
energy data. All joint integrabilities and all endpoint pairings are proved,
and the unregularized source is not assumed to have a time derivative. -/
private theorem integral_source_nonlinear_steklov_time {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) {a b M : ℝ} (hM : 0 ≤ M)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M)
    (J : ℝ → ℝ) (hJ : ContDiff ℝ 1 J) (h : ℝ) (hh : 0 < h)
    (c d : ℝ) (hcd : c ≤ d) (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η) :
    let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
    let E := fun y => J (vh y)
    let T := fun y => A y*deriv J (vh y)*η y
    Integrable T (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) ∧
    Integrable (fun y => E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) ∧
    (∀ t, Integrable (fun x => E (x,t)*η (x,t)) (volume.restrict D)) ∧
    (∫ y, T y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) =
      (∫ x in D, E (x,d)*η (x,d))-(∫ x in D, E (x,c)*η (x,c))-
        ∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d := by
  let μ := volume.restrict D
  let ν := volume.restrict (Ioo c d)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (μ.prod ν) := inferInstance
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D c d) := inferInstanceAs (IsFiniteMeasure (μ.prod ν))
  let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
  let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v
  let E := fun y => J (vh y)
  let T := fun y => A y*deriv J (vh y)*η y
  have hvi : Integrable v (μ.prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp u
      (memLp_one_iff_integrable.mpr (hE.value_memLp.integrable p.q_one_lt.le)))
  have hAi : Integrable A (μ.prod volume) := memLp_one_iff_integrable.mp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_forwardDifferenceQuotient (memLp_one_iff_integrable.mpr hvi) h)
  have hAvg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE hh c d
  have hr := source_average_range_all_times hb hM hE hrange
  have hrjoint : ∀ᵐ y ∂μ.prod ν, vh y ∈ Icc 0 M := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.ae_prod_mem_Icc_of_fibers hAvg.value_memLp.aestronglyMeasurable
    filter_upwards [hr] with x hx
    exact Eventually.of_forall fun t => hx h t hh
  obtain ⟨zJ,_hzJ,hBJ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hM)
    hJ.continuous.norm.continuousOn
  obtain ⟨zN,_hzN,hBN⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hM)
    (hJ.continuous_deriv (by norm_num)).norm.continuousOn
  have hEc : Integrable E (μ.prod ν) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (hJ.continuous.comp_aestronglyMeasurable hAvg.value_memLp.aestronglyMeasurable) ‖J zJ‖
    exact hrjoint.mono fun _ hy => hBJ hy
  have hNtop : MemLp (fun y => deriv J (vh y)) ∞ (μ.prod ν) := by
    apply MemLp.of_bound ((hJ.continuous_deriv (by norm_num)).comp_aestronglyMeasurable hAvg.value_memLp.aestronglyMeasurable) ‖deriv J zN‖
    exact hrjoint.mono fun _ hy => hBN hy
  have hηtop : MemLp η ∞ (μ.prod ν) := hη.continuous.memLp_of_hasCompactSupport hcη
  have hdη : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) :=
    (hη.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdηtop : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) ∞ (μ.prod ν) :=
    hdη.memLp_of_hasCompactSupport (hcη.fderiv_apply ℝ (0,1))
  have hEi : Integrable (fun y => E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (μ.prod ν) := by
    apply (hEc.smul_of_top_right hdηtop).congr
    filter_upwards with y
    exact mul_comm _ _
  have hTi : Integrable T (μ.prod ν) := by
    have hAc : Integrable A (μ.prod ν) := hAi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hAN : Integrable (fun y => A y*deriv J (vh y)) (μ.prod ν) := by
      apply (hAc.smul_of_top_right hNtop).congr
      filter_upwards with y
      exact mul_comm _ _
    apply (hAN.smul_of_top_right hηtop).congr
    filter_upwards with y
    exact mul_comm _ _
  have hend (t : ℝ) : Integrable (fun x => E (x,t)*η (x,t)) μ := by
    have hEt : Integrable (fun x => E (x,t)) μ := by
      apply memLp_one_iff_integrable.mp
      apply MemLp.of_bound (hJ.continuous.comp_aestronglyMeasurable
        ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_averagedValue_section (hE := hE) hb h t)).1) ‖J zJ‖
      exact hr.mono fun _ hx => hBJ (hx h t hh)
    have hηt : MemLp (fun x => η (x,t)) ∞ μ :=
      (hη.continuous.comp (continuous_id.prodMk continuous_const)).memLp_of_hasCompactSupport
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hcη t)
    apply (hEt.smul_of_top_right hηt).congr
    filter_upwards with x
    exact mul_comm _ _
  refine ⟨hTi,hEi,hend,?_⟩
  have hscalar : ∀ᵐ x ∂μ, (∫ t in Ioo c d, T (x,t)) = E (x,d)*η (x,d)-E (x,c)*η (x,c)-
      ∫ t in Ioo c d, E (x,t)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t) := by
    filter_upwards [hvi.prod_right_ae] with x hx
    have hqx : ContDiff ℝ 1 (fun t => η (x,t)) := hη.comp (contDiff_const.prodMk contDiff_id)
    have hder (t : ℝ) : deriv (fun r => η (x,r)) t = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t) := by
      exact (((hη.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))).deriv
    have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_steklov_nonlinear_time
      (f := fun t => v (x,t)) (q := fun t => η (x,t)) (a := c) (b := d) hx.locallyIntegrable hJ hh
      hqx.contDiffOn.absolutelyContinuousOnInterval
    simpa only [intervalIntegral.integral_of_le hcd,← restrict_Ioo_eq_restrict_Ioc,
      T,A,E,vh,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient,hder] using heq
  change (∫ y, T y ∂μ.prod ν) = (∫ x, E (x,d)*η (x,d) ∂μ)-
    (∫ x, E (x,c)*η (x,c) ∂μ)-(∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ.prod ν)
  rw [integral_prod _ hTi,integral_prod _ hEi]
  calc
    _ = ∫ x, E (x,d)*η (x,d)-E (x,c)*η (x,c)-
        ∫ t, E (x,t)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t) ∂ν ∂μ := integral_congr_ae hscalar
    _ = _ := by
      have hsub := integral_sub ((hend d).sub (hend c)) hEi.integral_prod_left
      have hendSub := integral_sub (hend d) (hend c)
      simp only [Pi.sub_apply] at hsub hendSub
      rw [hsub,hendSub]

/-- The primitive time pairing converges for the original bounded source.
Only local Lipschitz control on its actual state range is used. -/
private theorem primitive_pairing_averages_tendsto {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hb : Bornology.IsBounded D) {a b M : ℝ} (hM : 0 ≤ M)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M)
    (J : ℝ → ℝ) (hJ : ContDiff ℝ 1 J) (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    Integrable (fun y => J (u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) μ ∧
    Tendsto (fun j => ∫ y, J (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)
      atTop (𝓝 (∫ y, J (u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let us := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u
  have hEs (j : ℕ) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hE (hs j) a b
  have hrt := source_average_range_all_times hb hM hE hrange
  have hrs (j : ℕ) : ∀ᵐ y ∂μ, us j y ∈ Icc 0 M := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.ae_prod_mem_Icc_of_fibers (hEs j).value_memLp.aestronglyMeasurable
    filter_upwards [hrt] with x hx
    exact Eventually.of_forall fun t => hx (s j) t (hs j)
  obtain ⟨z,_hz,hBJ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hM) hJ.continuous.norm.continuousOn
  have hJu : MemLp (fun y => J (u y)) p.q μ := MemLp.of_bound
    (hJ.continuous.comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable) ‖J z‖
    (hrange.mono fun _ hy => hBJ hy)
  have hJs (j : ℕ) : MemLp (fun y => J (us j y)) p.q μ := MemLp.of_bound
    (hJ.continuous.comp_aestronglyMeasurable (hEs j).value_memLp.aestronglyMeasurable) ‖J z‖
    ((hrs j).mono fun _ hy => hBJ hy)
  have hdη := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative hη
  have hdηtop : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) ∞ μ :=
    hdη.memLp_of_hasCompactSupport (hcη.fderiv_apply ℝ (0,1))
  have hfu : MemLp (fun y => J (u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) p.q μ := by
    have hh : MemLp (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y*J (u y)) p.q μ := hdηtop.mul hJu
    simpa only [mul_comm] using! hh
  have hfs (j : ℕ) : MemLp (fun y => J (us j y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) p.q μ := by
    have hh : MemLp (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y*J (us j y)) p.q μ := hdηtop.mul (hJs j)
    simpa only [mul_comm] using! hh
  obtain ⟨K,hK⟩ := hJ.contDiffOn.exists_lipschitzOnWith (by decide) (convex_Icc 0 M) isCompact_Icc
  obtain ⟨B,hB⟩ := hdη.norm.bddAbove_range_of_hasCompactSupport (hcη.fderiv_apply ℝ (0,1)).norm
  have ht : Tendsto (fun j => eLpNorm (fun y =>
      J (us j y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y-J (u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto (hE := hE) hs hst)).1
      (C := (K : ℝ)*B)
    · intro j
      filter_upwards [hrs j,hrange] with y hsy huy
      have hh := hK.dist_le_mul (us j y) hsy (u y) huy
      have hnorm : ‖J (us j y)-J (u y)‖ ≤ (K : ℝ)*‖us j y-u y‖ := by
        simpa only [Real.dist_eq,Real.norm_eq_abs] using hh
      rw [← sub_mul,norm_mul]
      calc
        _ ≤ ((K : ℝ)*‖us j y-u y‖)*B := mul_le_mul hnorm (hB (mem_range_self y))
          (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))
        _ = _ := by ring
    · exact fun j => ((hfs j).sub hfu).aestronglyMeasurable
  have hconst : MemLp (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) p.dual.q μ := memLp_const _
  have hct : Tendsto (fun _ : ℕ => eLpNorm (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)-1) p.dual.q μ)
      atTop (𝓝 0) := by
    have hz : (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)-1) = 0 := funext fun _ => sub_self 1
    rw [hz]
    simpa only [eLpNorm_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_mul_of_strong_pair p hconst hfu (fun _ => hconst) hfs hct ht
  refine ⟨hfu.integrable p.q_one_lt.le,?_⟩
  simpa only [one_mul] using hi


open Wiener.Evolution

/-- The actual negative-power renormalized inequality on an original Raw
source patch. Both the time and spatial h-passages are proved internally;
no nonlinear identity, temporal derivative, or energy inequality is an input. -/
private theorem exponential_transport_raw_negative_power_distribution {n : ℕ} {p : PParabolic.Exponent} (hp : 2 < p.val)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (M : ℝ) (hM : 0 ≤ M)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M)
    (ρ : ℝ) (hρ : 0 < ρ) (c : ℝ) (hcb : c < b)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let E := fun y => (u y+ρ)^(2-p.val)/(2-p.val)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
    let P := fun y => η y*((1-p.val)*(u y+ρ)^(-p.val))*‖G y‖^p.val +
      (u y+ρ)^(1-p.val)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
    Integrable E μ ∧ Integrable P μ ∧ 0 ≤ -(∫ y, E y ∂μ)+(∫ y, P y ∂μ) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let μall := (volume.restrict D).prod (volume : Measure ℝ)
  let hb := hc.isBounded.subset subset_closure
  let s := fun j : ℕ => 1/((j : ℝ)+1)
  have hs (j : ℕ) : 0 < s j := by dsimp only [s]; positivity
  have hst : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hE := hu.1.2.2 D hD hc a b hab hQ
  have hsηb : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b := fun y hy =>
    ⟨(hsη hy).1,(hsη hy).2.1,(hsη hy).2.2.trans hcb⟩
  obtain ⟨J,N,A,hJ,hJc,hN,_hA0,hA,hagree⟩ :=
    exists_regularized_negative_power_extension p.val ρ M hp hρ hM
  have hJder : deriv J = N := funext fun x => (hJ x).deriv
  let us := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b u
  let Gs := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b G
  let As := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
  let Fs := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
  let gs := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient η N (us j) (Gs j)
  let R := fun j y => As j y*N (us j y)*η y
  let S := fun j y => ∑ i, Fs j i y*gs j y i
  let PN := fun y => η y*deriv N (u y)*‖G y‖^p.val+
    N (u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  have hRangeFib := source_average_range_all_times hb hM hE hrange
  have hRangeAll (j : ℕ) : ∀ᵐ y ∂μall, us j y ∈ Icc 0 M := by
    have hAvg : MemLp (us j) p.q μall :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ hE.value_memLp) (hs j)
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.ae_prod_mem_Icc_of_fibers hAvg.aestronglyMeasurable
    filter_upwards [hRangeFib] with x hx
    exact Eventually.of_forall fun t => hx (s j) t (hs j)
  have hmeasure : μ = μall.restrict (univ ×ˢ Ioo a b) := by
    simpa only [μ,μall,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_univ] using
      (Measure.prod_restrict (μ := volume.restrict D) (ν := (volume : Measure ℝ)) univ (Ioo a b))
  have htransport (f : PParabolic.Space n × ℝ → ℝ) (hz : ∀ y, y ∉ tsupport η → f y=0) :
      (Integrable f μ ↔ Integrable f μall) ∧ (∫ y, f y ∂μall) = ∫ y, f y ∂μ := by
    have hz' (y : PParabolic.Space n × ℝ) (hy : y ∉ univ ×ˢ Ioo a b) : f y=0 :=
      hz y (fun hs => hy ⟨mem_univ _,(hsηb hs).2⟩)
    rw [hmeasure]
    exact ⟨⟨fun hi => IntegrableOn.integrable_of_forall_notMem_eq_zero hi hz',fun hi => hi.integrableOn⟩,
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz').symm⟩
  have ht (j : ℕ) := integral_source_nonlinear_steklov_time hb hM hE hrange J hJc
    (s j) (hs j) a b hab.le η hη hcη
  have hRi (j : ℕ) : Integrable (R j) μ := by
    simpa only [hJder] using (ht j).1
  have hRt (j : ℕ) := htransport (R j) (fun y hy => by
    change As j y*N (us j y)*η y=0
    rw [image_eq_zero_of_notMem_tsupport hy,mul_zero])
  have hI (j : ℕ) : (∫ y, R j y ∂μall) = -(∫ y, J (us j y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ) := by
    rw [(hRt j).2]
    have hid := (ht j).2.2.2
    rw [hJder] at hid
    have hbottom (x : PParabolic.Space n) : η (x,a)=0 := image_eq_zero_of_notMem_tsupport
      (fun hy => (hsηb hy).2.1.false)
    have htop (x : PParabolic.Space n) : η (x,b)=0 := image_eq_zero_of_notMem_tsupport
      (fun hy => (hsηb hy).2.2.false)
    simpa only [hbottom,htop,mul_zero,integral_zero,sub_self,zero_sub] using hid
  obtain ⟨hsi,hPi,hsp⟩ := nonlinear_spatial_pairing_averages_tendsto hD hb hE η hη hcη N hN hA hs hst
  have hSt (j : ℕ) := htransport (S j) (fun y hy => by
    have hg : gs j y=0 := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient_eq_zero η N (us j) (Gs j) hy
    simp only [S,hg,PiLp.zero_apply,mul_zero,Finset.sum_const_zero])
  have hSi (j : ℕ) : Integrable (S j) μ := integrable_finsetSum Finset.univ (fun i _ => hsi j i)
  have hJt := primitive_pairing_averages_tendsto hb hM hE hrange J hJc η hη hcη hs hst
  have htotal := hJt.2.neg.add hsp
  have hnonneg : 0 ≤ -(∫ y, J (u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)+(∫ y, PN y ∂μ) := by
    apply ge_of_tendsto htotal
    filter_upwards [hst.eventually (gt_mem_nhds (sub_pos.mpr hcb))] with j hj
    have hsηj : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-s j) := fun y hy =>
      ⟨(hsη hy).1,(hsη hy).2.1,by linarith only [(hsη hy).2.2,hj]⟩
    have hraw := (raw_forward_negative_power_test hp hu D hD hc a b hab hQ M hM hrange ρ
      (s j) hρ (hs j) η hη hcη hsηj hη01).2.2
    have heq : (fun y => As j y*(η y*(us j y+ρ)^(1-p.val))+
        ∑ i, Fs j i y*((η y*((1-p.val)*(us j y+ρ)^(-p.val))) • Gs j y+
          (us j y+ρ)^(1-p.val) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) i) =ᵐ[μall]
        (fun y => R j y+S j y) := by
      filter_upwards [hRangeAll j] with y hy
      dsimp only [R,S,gs,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient]
      rw [(hagree _ hy).2.1,(hagree _ hy).2.2]
      congr 1
      ring
    change 0 ≤ ∫ y, As j y*(η y*(us j y+ρ)^(1-p.val))+
      ∑ i, Fs j i y*((η y*((1-p.val)*(us j y+ρ)^(-p.val))) • Gs j y+
        (us j y+ρ)^(1-p.val) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) i ∂μall at hraw
    rw [integral_congr_ae heq,integral_add ((hRt j).1.mp (hRi j)) ((hSt j).1.mp (hSi j)),hI j,(hSt j).2] at hraw
    exact hraw
  have hJeq : (fun y => J (u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) =ᵐ[μ]
      (fun y => (u y+ρ)^(2-p.val)/(2-p.val)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) :=
    hrange.mono fun y hy => congrArg (fun r : ℝ => r*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (hagree _ hy).1
  have hPeq : PN =ᵐ[μ] (fun y => η y*((1-p.val)*(u y+ρ)^(-p.val))*‖G y‖^p.val+
      (u y+ρ)^(1-p.val)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) := by
    filter_upwards [hrange] with y hy
    dsimp only [PN]
    rw [(hagree _ hy).2.1,(hagree _ hy).2.2]
  refine ⟨hJt.1.congr hJeq,hPi.congr hPeq,?_⟩
  rwa [integral_congr_ae hJeq,integral_congr_ae hPeq] at hnonneg



/-- The original strong L2 Lebesgue-slice property restricts to a smaller
spatial set, without changing the representative or its one-sided time limit. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono {n : ℕ} {D E : Set (PParabolic.Space n)} (hDE : D ⊆ E)
    {u : PParabolic.Space n × ℝ → ℝ} {t direction : ℝ}
    (hs : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice E u t direction) : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t direction := by
  refine ⟨hs.1.mono_measure (Measure.restrict_mono hDE le_rfl),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs.2 (fun _ => zero_le)
  intro h
  apply mul_le_mul_right
  apply lintegral_mono
  intro r
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hDE le_rfl)

/-- There are structural constants for the intrinsic time and fraction of the initial region above the level
on the unit balls, with `cp` chosen before `δ`. -/
private theorem exists_unit_positive_level_persistence {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ cp : ℝ, 0 < cp ∧ ∀ δ : ℝ, δ ∈ Ioo 0 1 →
      let S0 := cp*δ^(p.val+1)
      ∀ N H : ℝ, 0 < N → N^(2-p.val)*S0 < H →
      let S := N^(2-p.val)*S0
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen U → PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 →
      ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
      ∀ t ∈ Ioo 0 S, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u t (-1) →
      ENNReal.ofReal (δ/8)*volume (PParabolic.euclideanBall (n := n) 1) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ δ*N/8 < u (x,t)} := by
  obtain ⟨C,hC,hpers⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_persistence_constant n hn p hp
  refine ⟨C⁻¹,inv_pos.mpr hC,?_⟩
  intro δ hδ
  dsimp only
  intro N H hN hH U u G hU hsub hsuper hnon hbottom hlevel t ht hterminal
  have hball (r : ℝ) : PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) r = PParabolic.euclideanBall (n := n) r := by
    ext x
    simp only [PParabolic.FunctionSpaces.quantitativePhysicalBall,PParabolic.euclideanBall,sub_zero,mem_ofPred_eq]
  have hballsub : PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (3*1/2) ⊆ PParabolic.euclideanBall (n := n) 3 := by
    rw [hball]
    intro x hx
    change PParabolic.spatialLength x < 3
    change PParabolic.spatialLength x < 3*1/2 at hx
    linarith only [hx]
  have htime : 0+N^(2-p.val)*δ^(p.val+1)*(1 : ℝ)^p.val/C =
      N^(2-p.val)*(C⁻¹*δ^(p.val+1)) := by rw [Real.one_rpow]; ring
  have hdomain : PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) (2*1) ×ˢ
      Ioo 0 (0+N^(2-p.val)*δ^(p.val+1)*(1 : ℝ)^p.val/C) ⊆ U := by
    rw [htime,hball]
    intro z hz
    apply hsub
    refine ⟨?_,hz.2.1,hz.2.2.trans hH⟩
    change PParabolic.spatialLength z.1 < 4
    have hx : PParabolic.spatialLength z.1 < 2*1 := hz.1
    linarith only [hx]
  have hlevel' : ENNReal.ofReal δ*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall 0 1 ∧ N < u (x,0)} := by
    simpa only [hball] using hlevel
  have hresult := hpers 1 N δ 0 0 zero_lt_one hN hδ.1 hδ.2.le U u G hU hdomain hsuper hnon
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono hballsub hbottom) hlevel' t (by simpa only [htime] using ht)
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.l2_lebesgue_slice_mono hballsub hterminal)
  simpa only [hball] using hresult



/-- The bounded inverse-power energy profile is globally Lipschitz after the
ordinary nonnegative-state truncation, and equals the source profile on r>=0. -/
private theorem negative_moment_profile_lipschitz (p ρ : ℝ) (hp : 2 < p) (hρ : 0 < ρ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun r : ℝ => (max r 0+ρ)^(2-p)) ∧
      (∀ r : ℝ, |(max r 0+ρ)^(2-p)| ≤ ρ^(2-p)) ∧
      (∀ r : ℝ, 0 ≤ r → (max r 0+ρ)^(2-p)=(r+ρ)^(2-p)) := by
  let K : ℝ≥0 := ⟨(p-2)*ρ^(1-p),mul_nonneg (sub_pos.mpr hp).le (Real.rpow_nonneg hρ.le _)⟩
  have hd (r : ℝ) (hr : r ∈ Ici ρ) : HasDerivAt (fun s : ℝ => s^(2-p)) ((2-p)*r^(1-p)) r := by
    simpa only [show 2-p-1 = 1-p by ring] using
      Real.hasDerivAt_rpow_const (p := 2-p) (Or.inl (hρ.trans_le hr).ne')
  have hbound (r : ℝ) (hr : r ∈ Ici ρ) : ‖deriv (fun s : ℝ => s^(2-p)) r‖ ≤ (K : ℝ) := by
    rw [(hd r hr).deriv,Real.norm_eq_abs,abs_mul,abs_of_neg (sub_neg.mpr hp),
      abs_of_nonneg (Real.rpow_nonneg (hρ.trans_le hr).le _)]
    rw [show -(2-p) = p-2 by ring]
    change (p-2)*r^(1-p) ≤ (p-2)*ρ^(1-p)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ hr (by linarith)) (sub_pos.mpr hp).le
  have hclip : LipschitzWith 1 (fun r : ℝ => max r 0+ρ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).max_const 0).dist_le_mul x y
    simpa only [Real.dist_eq,add_sub_add_right_eq_sub,id_eq] using hh
  refine ⟨K,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hx : max x 0+ρ ∈ Ici ρ := by
      change ρ ≤ max x 0+ρ
      exact le_add_of_nonneg_left (le_max_right x 0)
    have hy : max y 0+ρ ∈ Ici ρ := by
      change ρ ≤ max y 0+ρ
      exact le_add_of_nonneg_left (le_max_right y 0)
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun r hr => (hd r hr).differentiableAt)
      hbound (convex_Ici ρ) hy hx
    have hc := hclip.dist_le_mul x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,← Real.norm_eq_abs] at hc ⊢
    exact hh.trans (mul_le_mul_of_nonneg_left hc K.coe_nonneg)
  · intro r
    rw [abs_of_nonneg (Real.rpow_nonneg (add_pos_of_nonneg_of_pos (le_max_right _ _) hρ).le _)]
    exact Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_left (le_max_right _ _)) (by linarith)
  · intro r hr
    rw [max_eq_left hr]

/-- A bounded Lipschitz energy profile inherits the genuine weighted integral
trace from the L2 spatial distance, including nonsmooth Sobolev weights. -/
private theorem exponential_transport_bounded_lipschitz_integral_l2_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f g w : α → ℝ)
    (Q : ℝ → ℝ) {K : ℝ≥0} (hQ : LipschitzWith K Q) {B : ℝ}
    (hB : ∀ r, |Q r| ≤ B)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hw : AEStronglyMeasurable w μ) (hw01 : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1) :
    ENNReal.ofReal |(∫ x, Q (f x)*w x ∂μ)-(∫ x, Q (g x)*w x ∂μ)| ≤
      ENNReal.ofReal (K : ℝ)*(μ univ)^((1 : ℝ)/2)*eLpNorm (fun x => f x-g x) 2 μ := by
  have hi (v : α → ℝ) (hv : AEStronglyMeasurable v μ) : Integrable (fun x => Q (v x)*w x) μ := by
    apply (integrable_const B).mono' ((hQ.continuous.comp_aestronglyMeasurable hv).mul hw)
    filter_upwards [hw01] with x hx
    change ‖Q (v x)*w x‖ ≤ B
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hx.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans (hB _)
  have hd : ∀ᵐ x ∂μ, ‖Q (f x)*w x-Q (g x)*w x‖ₑ ≤ ENNReal.ofReal (K : ℝ)*‖f x-g x‖ₑ := by
    filter_upwards [hw01] with x hx
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul K.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [← sub_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hx.1]
    have hh := hQ.dist_le_mul (f x) (g x)
    rw [Real.dist_eq,Real.dist_eq] at hh
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans hh
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hf.sub hg)
  have hpowers : (1 : ℝ)/ENNReal.toReal 1-1/ENNReal.toReal 2 = (1 : ℝ)/2 := by norm_num
  rw [hpowers] at hcomp
  rw [← integral_sub (hi f hf) (hi g hg),← Real.norm_eq_abs,ofReal_norm]
  calc
    _ ≤ ∫⁻ x, ‖Q (f x)*w x-Q (g x)*w x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, ENNReal.ofReal (K : ℝ)*‖f x-g x‖ₑ ∂μ := lintegral_mono_ae hd
    _ = ENNReal.ofReal (K : ℝ)*eLpNorm (fun x => f x-g x) 1 μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact congrArg (ENNReal.ofReal (K : ℝ) * ·) (eLpNorm_one_eq_lintegral_eNorm (hf.sub hg)).symm
    _ ≤ ENNReal.ofReal (K : ℝ)*(eLpNorm (fun x => f x-g x) 2 μ*(μ univ)^((1 : ℝ)/2)) := by
      apply mul_le_mul_right
      exact hcomp
    _ = _ := by ac_rfl

/-- Actual averaged L2 trace implies the weighted bounded Lipschitz energy
trace used at the initial and terminal source slices. -/
private theorem exponential_transport_bounded_lipschitz_averaged_trace {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α × ℝ → ℝ) (g w : α → ℝ)
    (Q : ℝ → ℝ) {K : ℝ≥0} (hQ : LipschitzWith K Q) {B δ : ℝ} (hB : ∀ r, |Q r| ≤ B)
    (hδ : 0 < δ) (hg : AEStronglyMeasurable g μ) (hw : AEStronglyMeasurable w μ)
    (hw01 : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1)
    (hf : ∀ᵐ a ∂volume.restrict (Ioo 0 δ), AEStronglyMeasurable (fun x => f (x,a)) μ)
    (htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ a in Ioo 0 h,
      eLpNorm (fun x => f (x,a)-g x) 2 μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ a in Ioo 0 h,
      ENNReal.ofReal |(∫ x, Q (f (x,a))*w x ∂μ)-(∫ x, Q (g x)*w x ∂μ)|) (𝓝[>] 0) (𝓝 0) := by
  let C := ENNReal.ofReal (K : ℝ)*(μ univ)^((1 : ℝ)/2)
  have hC : C ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  have hlim := ENNReal.Tendsto.const_mul (a := C) htrace (Or.inr hC)
  simp only [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le)
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall] with h hh
  have hfm : ∀ᵐ a ∂volume.restrict (Ioo 0 h), AEStronglyMeasurable (fun x => f (x,a)) μ :=
    hf.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hh.le) le_rfl))
  have hbnd : (∫⁻ a in Ioo 0 h, ENNReal.ofReal |(∫ x, Q (f (x,a))*w x ∂μ)-
      (∫ x, Q (g x)*w x ∂μ)|) ≤ ∫⁻ a in Ioo 0 h, C*eLpNorm (fun x => f (x,a)-g x) 2 μ := by
    apply lintegral_mono_ae
    filter_upwards [hfm] with a ha
    exact exponential_transport_bounded_lipschitz_integral_l2_bound μ (fun x => f (x,a)) g w Q hQ hB ha hg hw hw01
  calc
    _ ≤ ENNReal.ofReal h⁻¹*(∫⁻ a in Ioo 0 h, C*eLpNorm (fun x => f (x,a)-g x) 2 μ) :=
      mul_le_mul' le_rfl hbnd
    _ = _ := by rw [lintegral_const_mul' _ _ hC]; ac_rfl




/-- Bounded Lipschitz scalar energies retain both original averaged L2 traces,
with arbitrary measurable spatial weights in [0,1]. -/
private theorem bounded_profile_source_traces {n : ℕ} (D : Set (PParabolic.Space n))
    (hDf : volume D ≠ (∞ : ℝ≥0∞)) {s t : ℝ} (hst : s < t)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s t)))
    (hs : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1) (ht : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1))
    (w : PParabolic.Space n → ℝ) (hw : AEStronglyMeasurable w (volume.restrict D))
    (hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x ∧ w x ≤ 1)
    (Q : ℝ → ℝ) {K : ℝ≥0} (hQ : LipschitzWith K Q)
    {B : ℝ} (hB : ∀ r, |Q r| ≤ B) :
    let F := fun a => ∫ x in D, Q (u (x,a))*w x
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ a in Ioo 0 h,
      ENNReal.ofReal |F (s+a)-F s|) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ a in Ioo 0 h,
      ENNReal.ofReal |F (t-a)-F t|) (𝓝[>] 0) (𝓝 0) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hp : AEStronglyMeasurable u ((volume.restrict D).prod (volume.restrict (Ioo s t))) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hu
  have hmR := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_right_collar s t
  have hmL := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_left_collar s t
  constructor
  · apply exponential_transport_bounded_lipschitz_averaged_trace (volume.restrict D) (fun z => u (z.1,s+z.2))
      (fun x => u (x,s)) w Q hQ hB (sub_pos.mpr hst) hs.1.aestronglyMeasurable hw hw01
      (hmR.quasiMeasurePreserving.ae hp.prodMk_right)
    simpa only [one_mul] using hs.2
  · apply exponential_transport_bounded_lipschitz_averaged_trace (volume.restrict D) (fun z => u (z.1,t-z.2))
      (fun x => u (x,t)) w Q hQ hB (sub_pos.mpr hst) ht.1.aestronglyMeasurable hw hw01
      (hmL.quasiMeasurePreserving.ae hp.prodMk_right)
    simpa only [neg_one_mul,← sub_eq_add_neg] using ht.2

/-- Physical first derivatives of the literal smooth spatial-power/time test. -/
private theorem smooth_power_time_test_derivatives {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n → ℝ} (hf : ContDiff ℝ ∞ f)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z : PParabolic.Space n × ℝ => f z.1^p.val*θ z.2) y =
      (θ y.2*p.val*f y.1^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient f y.1 ∧
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z : PParabolic.Space n × ℝ => f z.1^p.val*θ z.2) y =
      f y.1^p.val*deriv θ y.2 := by
  have hfst := ((hf.differentiable (by simp)) y.1).hasFDerivAt.comp y hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : PParabolic.Space n × ℝ => θ z.2)
      ((deriv θ y.2) • ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) y :=
    ((hθ.differentiable one_ne_zero) y.2).hasDerivAt.comp_hasFDerivAt y hasFDerivAt_snd
  have hd := (hfst.rpow_const (Or.inr p.one_lt.le)).mul hsnd
  change HasFDerivAt (fun z : PParabolic.Space n × ℝ => f z.1^p.val*θ z.2) _ y at hd
  constructor
  · apply PiLp.ext
    intro i
    change fderiv ℝ (fun z : PParabolic.Space n × ℝ => f z.1^p.val*θ z.2) y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
    rw [hd.fderiv]
    simp only [add_apply,smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
      smul_eq_mul,mul_zero,zero_add,PiLp.smul_apply,Function.comp_apply]
    change _ = (θ y.2*p.val*f y.1^(p.val-1))*fderiv ℝ f y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)
    ring
  · change fderiv ℝ (fun z : PParabolic.Space n × ℝ => f z.1^p.val*θ z.2) y (0,1) = _
    rw [hd.fderiv]
    simp only [add_apply,smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
      smul_eq_mul,map_zero,mul_zero,add_zero,mul_one,Function.comp_apply]

/-- The original Raw inequality yields the absorbed negative-moment
inequality for a genuine compact smooth spatial weight. -/
private theorem exists_smooth_negative_moment_distribution_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ a b c : ℝ, a < b → c < b → closure D ×ˢ Icc a b ⊆ U →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M) →
      ∀ ρ : ℝ, 0 < ρ →
      ∀ (f : PParabolic.Space n → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ D →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a c → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      0 ≤ (∫ y, (u y+ρ)^(2-p.val)*f y.1^p.val*deriv θ y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
        C*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val)*(∫ t in Ioo a b, θ t) := by
  obtain ⟨A,hA,hYoung⟩ := exists_negative_power_flux_upper_constant p hp
  let C := (p.val-2)*(A+1)
  refine ⟨C,mul_pos (sub_pos.mpr hp) (by linarith only [hA]),?_⟩
  intro n U u G hu D hD hc a b c hab hcb hQ M hM hrange ρ hρ f hf hcf hsf hf01 θ hθ hcθ hsθ hθ01
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let η := fun y : PParabolic.Space n × ℝ => f y.1^p.val*θ y.2
  have hη : ContDiff ℝ 1 η :=
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hf).comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hsη : tsupport η ⊆ tsupport f ×ˢ tsupport θ := by
    apply closure_minimal _ ((isClosed_tsupport f).prod (isClosed_tsupport θ))
    intro y hy
    refine ⟨subset_tsupport f ?_,subset_tsupport θ (right_ne_zero_of_mul hy)⟩
    intro hz
    exact hy (by dsimp only [η]; rw [hz,Real.zero_rpow p.pos.ne',zero_mul])
  have hcη : HasCompactSupport η := (hcf.isCompact.prod hcθ.isCompact).of_isClosed_subset
    isClosed_closure hsη
  have hη01 (y : PParabolic.Space n × ℝ) : 0 ≤ η y ∧ η y ≤ 1 :=
    ⟨mul_nonneg (Real.rpow_nonneg (hf01 y.1).1 _) (hθ01 y.2).1,
      mul_le_one₀ (Real.rpow_le_one (hf01 y.1).1 (hf01 y.1).2 p.pos.le)
        (hθ01 y.2).1 (hθ01 y.2).2⟩
  obtain ⟨hE,hP,hsign⟩ := exponential_transport_raw_negative_power_distribution hp hu D hD hc a b hab hQ M hM hrange
    ρ hρ c hcb η hη hcη (hsη.trans (Set.prod_mono hsf hsθ)) hη01
  let P := fun y => η y*((1-p.val)*(u y+ρ)^(-p.val))*‖G y‖^p.val+
    (u y+ρ)^(1-p.val)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  let R := fun y : PParabolic.Space n × ℝ => (A+1)*‖PParabolic.FunctionSpaces.smoothSpatialGradient f y.1‖^p.val*θ y.2
  have hgrad : Integrable (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val) (volume.restrict D) :=
    by
    simpa only [p.q_toReal] using
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hf hcf).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hθi : Integrable θ (volume.restrict (Ioo a b)) :=
    (hθ.continuous.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hR : Integrable R μ := by
    exact ((hgrad.const_mul (A+1)).mul_prod hθi)
  have hPbound : ∀ᵐ y ∂μ, P y ≤ R y := by
    filter_upwards [hrange] with y hy
    have hh := hYoung n (G y) (PParabolic.FunctionSpaces.smoothSpatialGradient f y.1) (u y+ρ) (f y.1)
      (add_pos_of_nonneg_of_pos hy.1 hρ) (hf01 y.1).1
    have heq : P y = θ y.2*inner ℝ (PParabolic.Equation.pFlux p (G y))
      (((1-p.val)*(u y+ρ)^(-p.val)*f y.1^p.val) • G y+
      (p.val*(u y+ρ)^(1-p.val)*f y.1^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient f y.1) := by
      dsimp only [P,η]
      rw [(smooth_power_time_test_derivatives p hf hθ y).1,
        inner_add_right]
      simp only [inner_smul_right]
      have hself : inner ℝ (PParabolic.Equation.pFlux p (G y)) (G y) = ‖G y‖^p.val := by
        rw [real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
      rw [hself]
      ring
    rw [heq]
    have hneg : 0 ≤ ((p.val-1)/2)*(u y+ρ)^(-p.val)*‖G y‖^p.val*f y.1^p.val := mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hp])
      (Real.rpow_nonneg (add_pos_of_nonneg_of_pos hy.1 hρ).le _))
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (hf01 y.1).1 _)
    have hh' := mul_le_mul_of_nonneg_left hh (hθ01 y.2).1
    dsimp only [R]
    nlinarith only [hh',mul_nonneg (hθ01 y.2).1 hneg,
      mul_nonneg (hθ01 y.2).1 (Real.rpow_nonneg (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient f y.1)) p.val)]
  have hle := integral_mono_ae hP hR hPbound
  have hReq : (∫ y, R y ∂μ) = (A+1)*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val)*(∫ t in Ioo a b, θ t) := by
    change (∫ y, R y ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
    rw [integral_prod _ hR]
    simp only [R,integral_const_mul,integral_mul_const]
  have hEe : (fun y => (u y+ρ)^(2-p.val)/(2-p.val)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) =
      fun y => ((u y+ρ)^(2-p.val)*f y.1^p.val*deriv θ y.2)/(2-p.val) := by
    funext y
    rw [(smooth_power_time_test_derivatives p hf hθ y).2]
    ring
  rw [hEe,integral_div] at hsign
  rw [hReq] at hle
  have hpos : 0 < p.val-2 := sub_pos.mpr hp
  have hh := mul_nonneg hpos.le (hsign.trans (add_le_add le_rfl hle))
  have hcancel (r : ℝ) : (p.val-2)*(-(r/(2-p.val)))=r := by
    field_simp [show 2-p.val ≠ 0 by linarith only [hp]]
    ring
  rw [mul_add,hcancel] at hh
  dsimp only [C]
  simpa only [mul_assoc] using hh


open ContinuousLinearMap
open scoped Convolution

/-- Actual compact Sobolev weights in [0,1] admit literal kernel
mollifications in [0,1], with their designated physical gradient retained. -/
private theorem exists_unit_interval_sobolev_approximation {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    {ψ : PParabolic.Space n → ℝ} {Ψ : PParabolic.Space n → PParabolic.HilbertVec n}
    (hψ : MemLp ψ p.q (volume.restrict D)) (hΨ : MemLp Ψ p.q (volume.restrict D))
    (hw : PParabolic.FunctionSpaces.HasWeakGradientOn D ψ (fun x => (Ψ x).toVec))
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ D)
    (h01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) :
    ∃ f : ℕ → PParabolic.Space n → ℝ,
      (∀ k, ContDiff ℝ ∞ (f k)) ∧ (∀ k, HasCompactSupport (f k)) ∧
      (∀ k, tsupport (f k) ⊆ D) ∧ (∀ k x, 0 ≤ f k x ∧ f k x ≤ 1) ∧
      Tendsto (fun k => eLpNorm (fun x => f k x-ψ x) p.q (volume.restrict D)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (f k) x-Ψ x)
        p.q (volume.restrict D)) atTop (𝓝 0) := by
  let K := tsupport ψ
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := ψ
      grad := fun x => (Ψ x).toVec
      memLp := hψ
      gradMemLp := fun i => hΨ.eval_piLp i
      hasWeakGradient := hw }
  have hzero : ∀ᵐ x ∂volume.restrict D, x ∉ K → u.toFun x=0 :=
    Eventually.of_forall fun _ hx => image_eq_zero_of_notMem_tsupport hx
  have heq : D.indicator ψ = ψ := by
    funext x
    by_cases hx : x ∈ D
    · exact indicator_of_mem hx ψ
    · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (fun hh => hx (hs hh))]
  have hglob : MemLp ψ p.q volume := by
    rw [← heq]
    exact (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hψ
  let g := fun x i => D.indicator (fun y => Ψ y i) x
  have hg (i : Fin n) : MemLp (fun x => g x i) p.q volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr (hΨ.eval_piLp i)
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn univ ψ g := by
    have hh := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zeroExtension p ho hc.isCompact hs u hzero
    change PParabolic.FunctionSpaces.HasWeakGradientOn univ (D.indicator ψ) g at hh
    rwa [heq] at hh
  obtain ⟨δ,hδ,hbuffer⟩ := hc.isCompact.exists_cthickening_subset_open ho hs
  let r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius := fun k =>
    ⟨min δ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).val,
      lt_min hδ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k).property⟩
  have hr : Tendsto (fun k => (r k).val) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ)).min
      PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius
    simpa only [min_eq_right hδ.le] using ht
  let f := fun k => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) ψ
  have hf (k : ℕ) : ContDiff ℝ ∞ (f k) := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hglob _
  have hcf (k : ℕ) : HasCompactSupport (f k) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k)).convolution (lsmul ℝ ℝ) hc
  have hsf (k : ℕ) : tsupport (f k) ⊆ D :=
    (PParabolic.FunctionSpaces.Internal.CompactSobolev.tsupport_smooth_subset_cthickening (subset_tsupport ψ) (r k)).trans
      ((Metric.cthickening_mono (min_le_left _ _) K).trans hbuffer)
  have hunit (k : ℕ) (x : PParabolic.Space n) : 0 ≤ f k x ∧ f k x ≤ 1 := by
    have hi := PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hglob
      (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (r k)).continuous
      (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k)) x
    have hki : Integrable (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n (r k)) volume :=
      (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (r k)).continuous.integrable_of_hasCompactSupport
        (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k))
    change 0 ≤ ∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n (r k) y*ψ (x-y) ∧
      (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n (r k) y*ψ (x-y)) ≤ 1
    constructor
    · exact integral_nonneg fun y => mul_nonneg (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg _ _ _) (h01 _).1
    · calc
        _ ≤ ∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n (r k) y := integral_mono hi hki
          (fun y => mul_le_of_le_one_right (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg _ _ _) (h01 _).2)
        _ = 1 := PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel _ _
  have hconv {v : PParabolic.Space n → ℝ} (hv : MemLp v p.q volume) :
      Tendsto (fun k => eLpNorm (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) v x-v x)
        p.q volume) atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub p hv
      (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (r k)).continuous)
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n (r k))
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n (r k)) hr
      (fun k _ hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (r k) hx)
  have hval : Tendsto (fun k => eLpNorm (fun x => f k x-ψ x) p.q (volume.restrict D)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv hglob)
      (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ _)
  have hcoord (i : Fin n) : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (f k) x i-Ψ x i) p.q (volume.restrict D)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k => eLpNorm (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k)
        (fun y => g y i) x-g x i) p.q (volume.restrict D)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv (hg i))
        (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ _)
    apply ht.congr
    intro k
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    change PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r k) (fun y => g y i) x-g x i =
      fderiv ℝ (f k) x (PParabolic.FunctionSpaces.Internal.basisVec i)-Ψ x i
    rw [PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hglob (hweak i)]
    rw [show g x i=Ψ x i from indicator_of_mem hx _]
  exact ⟨f,hf,hcf,hsf,hunit,hval,PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
    (fun k => ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hf k) (hcf k)).sub hΨ).aestronglyMeasurable) hcoord⟩


/-- A bounded measurable scalar state profile and spatial weight have an
integrable time profile on the entire original open interval. -/
private theorem integrable_bounded_weighted_profile {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDf : volume D ≠ (∞ : ℝ≥0∞)) (s t : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t))
    (w : PParabolic.Space n → ℝ) (hw : AEStronglyMeasurable w (volume.restrict D))
    (hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x ∧ w x ≤ 1)
    (Q : ℝ → ℝ) (hQ : Continuous Q) {B : ℝ} (hB : ∀ r, |Q r| ≤ B) :
    Integrable (fun y : PParabolic.Space n × ℝ => Q (u y)*w y.1) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) ∧
    Integrable (fun a => ∫ x in D, Q (u (x,a))*w x) (volume.restrict (Ioo s t)) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo s t)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo s t))))
  have hm : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => Q (u y)*w y.1) μ :=
    (hQ.comp_aestronglyMeasurable hu).mul hw.comp_fst
  have hi : Integrable (fun y : PParabolic.Space n × ℝ => Q (u y)*w y.1) μ := by
    apply (integrable_const B).mono' hm
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw01] with y hy
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hy.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy.2).trans (hB _)
  exact ⟨hi,hi.integral_prod_right⟩

/-- Endpoint negative-moment comparison for actual original L2 slices and
compact smooth spatial weights. Only open-cylinder source data are assumed. -/
private theorem exists_smooth_negative_moment_endpoint_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Ioo s t ⊆ U →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      ∀ ρ : ℝ, 0 < ρ →
      ∀ (f : PParabolic.Space n → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ D →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∫ x in D, (u (x,t)+ρ)^(2-p.val)*f x^p.val) ≤
      (∫ x in D, (u (x,s)+ρ)^(2-p.val)*f x^p.val)+
        C*(t-s)*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val) := by
  obtain ⟨C,hC,hdistribution⟩ := exists_smooth_negative_moment_distribution_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hc s t hst hQ M hM hrange hs ht ρ hρ f hf hcf hsf hf01
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hDU : D ×ˢ Ioo s t ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
  have humeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s t)) :=
    hu.1.1.mono_measure (Measure.restrict_mono hDU le_rfl)
  have hum : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using humeas
  let Q := fun r : ℝ => (max r 0+ρ)^(2-p.val)
  let w := fun x : PParabolic.Space n => f x^p.val
  let F := fun a => ∫ x in D, Q (u (x,a))*w x
  obtain ⟨K,hK,hB,hagree⟩ := negative_moment_profile_lipschitz p.val ρ hp hρ
  have hw : AEStronglyMeasurable w (volume.restrict D) :=
    (hf.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ w x ∧ w x ≤ 1 :=
    Eventually.of_forall fun x => ⟨Real.rpow_nonneg (hf01 x).1 _,
      Real.rpow_le_one (hf01 x).1 (hf01 x).2 p.pos.le⟩
  obtain ⟨hFi,hF⟩ := integrable_bounded_weighted_profile hDf s t u hum w hw hw01 Q hK.continuous hB
  obtain ⟨hR,hL⟩ := bounded_profile_source_traces D hDf hst u humeas hs ht w hw hw01 Q hK hB
  have hnon := hrange.mono fun _ hy => hy.1
  have hnon' : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hnon
  have hns := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s t hst u hnon' hs.1 (by simpa only [one_mul] using hs.2)
  have hnt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s t hst u hnon' ht.1 (by simpa only [neg_one_mul,← sub_eq_add_neg] using ht.2)
  have hFs : F s = ∫ x in D, (u (x,s)+ρ)^(2-p.val)*f x^p.val :=
    integral_congr_ae (hns.mono fun x hx => congrArg (fun r : ℝ => r*w x) (hagree _ hx))
  have hFt : F t = ∫ x in D, (u (x,t)+ρ)^(2-p.val)*f x^p.val :=
    integral_congr_ae (hnt.mono fun x hx => congrArg (fun r : ℝ => r*w x) (hagree _ hx))
  have hterminal : F t ≤ F s+C*(t-s)*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_interior_windows hst F hF hR hL
    intro e he hgap
    let a := s+e/2
    let b := t-e/2
    let c := t-3*e/4
    let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e
    have hab : a < b := by dsimp only [a,b]; linarith only [he,hgap]
    have hcb : c < b := by dsimp only [c,b]; linarith only [he]
    have hθgap : s+e ≤ t-2*e := by linarith only [he,hgap]
    have hθ : ContDiff ℝ 1 θ := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff s (t-2*e) e).of_le (by simp)
    have hsθ : tsupport θ ⊆ Icc (s+e) (t-e) := by
      simpa only [show t-2*e+e=t-e by ring] using PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support he hθgap
    have hsθ' : tsupport θ ⊆ Ioo a c := by
      intro v hv
      have hh := hsθ hv
      dsimp only [a,c]
      constructor <;> linarith only [hh.1,hh.2,he]
    have hcθ : HasCompactSupport θ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsθ
    have hθ01 := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval he hθgap
    have hlocal : closure D ×ˢ Icc a b ⊆ U := by
      intro y hy
      apply hQ
      refine ⟨hy.1,?_⟩
      dsimp only [a,b] at hy
      constructor <;> linarith only [hy.2.1,hy.2.2,he]
    have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t := by
      apply Measure.prod_mono le_rfl
      apply Measure.restrict_mono _ le_rfl
      intro v hv
      dsimp only [a,b] at hv
      constructor <;> linarith only [hv.1,hv.2,he]
    have hdist := hdistribution n U u G hu D hD hc a b c hab hcb hlocal M hM
      (hrange.filter_mono (ae_mono hmu)) ρ hρ f hf hcf hsf hf01 θ hθ hcθ hsθ' hθ01
    have hdt : MemLp (fun y : PParabolic.Space n × ℝ => deriv θ y.2) ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
      ((hθ.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport hcθ.deriv).comp_snd (volume.restrict D)
    have hpair : Integrable (fun y : PParabolic.Space n × ℝ => Q (u y)*w y.1*deriv θ y.2)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := (hFi.mono_measure hmu).mul_of_top_left hdt
    have heq : (∫ y, (u y+ρ)^(2-p.val)*f y.1^p.val*deriv θ y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
        ∫ v in Ioo s t, F v*deriv θ v := by
      rw [integral_congr_ae (show (fun y => (u y+ρ)^(2-p.val)*f y.1^p.val*deriv θ y.2) =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] (fun y => Q (u y)*w y.1*deriv θ y.2) from by
          filter_upwards [hrange.filter_mono (ae_mono hmu)] with y hy
          dsimp only [Q,w]
          rw [hagree _ hy.1])]
      change (∫ y, Q (u y)*w y.1*deriv θ y.2 ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
      rw [integral_prod_symm _ hpair]
      simp_rw [integral_mul_const]
      apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integral_time_derivative_localization F θ
      · exact hsθ'.trans (Ioo_subset_Ioo le_rfl (by dsimp only [b,c]; linarith only [he]))
      · exact hsθ.trans (by intro v hv; constructor <;> linarith only [hv.1,hv.2,he])
    rw [heq] at hdist
    have hint : Integrable θ (volume.restrict (Ioo a b)) :=
      (hθ.continuous.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hθbound : (∫ v in Ioo a b, θ v) ≤ t-s := by
      calc
        _ ≤ ∫ _v in Ioo a b, (1:ℝ) := integral_mono_ae hint (integrable_const 1)
          (Eventually.of_forall fun v => (hθ01 v).2)
        _ = b-a := by simp only [integral_const,Measure.real,Measure.restrict_apply_univ,
          Real.volume_Ioo,ENNReal.toReal_ofReal (sub_pos.mpr hab).le,smul_eq_mul,mul_one]
        _ ≤ t-s := by dsimp only [a,b]; linarith only [he]
    have hgrad0 : 0 ≤ ∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val :=
      integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient f x)) p.val
    have hmul := mul_le_mul_of_nonneg_left hθbound (mul_nonneg hC.le hgrad0)
    have hcore := hdist.trans (add_le_add le_rfl hmul)
    have heqcoef : C*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val)*(t-s) =
        C*(t-s)*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val) := by ring
    rwa [heqcoef] at hcore
  rwa [hFs,hFt] at hterminal


/-- Strong physical Lp convergence gives convergence of the actual p-energy. -/
private theorem gradient_energy_tendsto {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (p : PParabolic.Exponent) (μ : Measure α)
    {g : α → E} {gs : ℕ → α → E}
    (hg : MemLp g p.q μ) (hgs : ∀ k, MemLp (gs k) p.q μ)
    (ht : Tendsto (fun k => eLpNorm (fun x => gs k x-g x) p.q μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖gs k x‖^p.val ∂μ) atTop (𝓝 (∫ x, ‖g x‖^p.val ∂μ)) := by
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gs hgs g hg).mpr ht
  have hlim := hLp.norm.rpow_const (Or.inr p.pos.le)
  have heq (f : α → E) (hf : MemLp f p.q μ) :
      ‖hf.toLp f‖^p.val = ∫ x, ‖f x‖^p.val ∂μ := by
    rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => congrArg (fun a : E => ‖a‖^p.val) hx)
  simpa only [heq] using hlim

/-- Bounded state factors allow the actual p-powers of uniformly bounded
Sobolev approximants to pass through the original slice integral. -/
private theorem bounded_weighted_powers_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    {f : α → ℝ} {fs : ℕ → α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hfs : ∀ k, AEStronglyMeasurable (fs k) μ)
    (_h01 : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1)
    (hs01 : ∀ k, ∀ᵐ x ∂μ, 0 ≤ fs k x ∧ fs k x ≤ 1)
    (ht : Tendsto (fun k => eLpNorm (fun x => fs k x-f x) p.q μ) atTop (𝓝 0))
    {g : α → ℝ} (hg : AEStronglyMeasurable g μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |g x| ≤ B) :
    Tendsto (fun k => ∫ x, g x*(fs k x)^p.val ∂μ) atTop (𝓝 (∫ x, g x*(f x)^p.val ∂μ)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,hms,hae⟩ :=
    ((tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero ht).comp hns).exists_seq_tendsto_ae
  refine ⟨ms,?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
  · intro k
    exact hg.mul (((hfs _).aemeasurable.pow_const _).aestronglyMeasurable)
  · exact integrable_const B
  · intro k
    filter_upwards [hs01 (ns (ms k)),hB] with x hx hb
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one hx.1 hx.2 p.pos.le)).trans hb
  · filter_upwards [hae] with x hx
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x))).mul
      (hx.rpow_const (Or.inr p.pos.le))

/-- The terminal regularized negative-moment estimate for the actual compact
Sobolev weight, derived from original Raw data and genuine original L2 traces.
The approximation, nonlinear testing, and endpoint passage are internal. -/
private theorem exists_sobolev_negative_moment_endpoint_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Ioo s t ⊆ U →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      ∀ ρ : ℝ, 0 < ρ →
      ∀ (ψ : PParabolic.Space n → ℝ) (Ψ : PParabolic.Space n → PParabolic.HilbertVec n),
      MemLp ψ p.q (volume.restrict D) → MemLp Ψ p.q (volume.restrict D) →
      PParabolic.FunctionSpaces.HasWeakGradientOn D ψ (fun x => (Ψ x).toVec) →
      HasCompactSupport ψ → tsupport ψ ⊆ D → (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
      (∫ x in D, (u (x,t)+ρ)^(2-p.val)*ψ x^p.val) ≤
      (∫ x in D, (u (x,s)+ρ)^(2-p.val)*ψ x^p.val)+
        C*(t-s)*(∫ x in D, ‖Ψ x‖^p.val) := by
  obtain ⟨C,hC,hendpoint⟩ := exists_smooth_negative_moment_endpoint_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hc s t hst hQ M hM hrange hs ht ρ hρ ψ Ψ hψ hΨ hw hcψ hsψ h01
  obtain ⟨f,hf,hcf,hsf,hf01,hfval,hfgrad⟩ :=
    exists_unit_interval_sobolev_approximation p hD hψ hΨ hw hcψ hsψ h01
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hgradlim := gradient_energy_tendsto p (volume.restrict D) hΨ
    (fun k => PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hf k) (hcf k)) hfgrad
  have hDU : D ×ˢ Ioo s t ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
  have hnon : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hrange.mono fun _ hy => hy.1
  have hns := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s t hst u hnon hs.1 (by simpa only [one_mul] using hs.2)
  have hnt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s t hst u hnon ht.1
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using ht.2)
  have hlim (v : ℝ) (hv : MemLp (fun x => u (x,v)) 2 (volume.restrict D))
      (hn : ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,v)) :
      Tendsto (fun k => ∫ x in D, (u (x,v)+ρ)^(2-p.val)*f k x^p.val) atTop
        (𝓝 (∫ x in D, (u (x,v)+ρ)^(2-p.val)*ψ x^p.val)) := by
    apply bounded_weighted_powers_tendsto (volume.restrict D) p hψ.aestronglyMeasurable
      (fun k => (hf k).continuous.aestronglyMeasurable) (Eventually.of_forall h01)
      (fun k => Eventually.of_forall (hf01 k)) hfval
      ((hv.aestronglyMeasurable.aemeasurable.add_const ρ).pow_const (2-p.val)).aestronglyMeasurable
    filter_upwards [hn] with x hx
    rw [abs_of_nonneg (Real.rpow_nonneg (add_nonneg hx hρ.le) _)]
    exact Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_left hx) (by linarith only [hp])
  have hleft := hlim s hs.1 hns
  have hright := hlim t ht.1 hnt
  apply le_of_tendsto_of_tendsto hright (hleft.add (hgradlim.const_mul (C*(t-s))))
  exact Eventually.of_forall fun k => hendpoint n U u G hu D hD hc s t hst hQ M hM hrange
    hs ht ρ hρ (f k) (hf k) (hcf k) (hsf k) (hf01 k)


/-- One-sided averaged norm traces of an actual Banach-valued time profile.
The Lebesgue theorem is applied to the profile itself, without pointwise
continuity or a supplied set of good times. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.ae_one_sided_averaged_norm_traces {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → E) (hF : LocallyIntegrable F volume) :
    ∀ᵐ t ∂volume,
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ a in Ioo 0 h, ‖F (t+a)-F t‖ₑ)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ a in Ioo 0 h, ‖F (t-a)-F t‖ₑ)
        (𝓝[>] 0) (𝓝 0) := by
  have hleb := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_lintegral_enorm_sub_div hF
  filter_upwards [hleb] with t ht
  have hzero : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hR : Tendsto (fun h : ℝ => t+h) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [add_zero] using hzero.const_add t,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    change t < t+h
    linarith only [show 0 < h from hh]
  have hL : Tendsto (fun h : ℝ => t-h) (𝓝[>] 0) (𝓝[<] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [sub_zero] using tendsto_const_nhds.sub hzero,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    change t-h < t
    linarith only [show 0 < h from hh]
  have hr := (ht.comp (Real.tendsto_Icc_vitaliFamily_right t)).comp hR
  have hl := (ht.comp (Real.tendsto_Icc_vitaliFamily_left t)).comp hL
  constructor
  · apply hr.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hm := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_right_collar t (t+h)
    have heq := hm.lintegral_comp_emb (Homeomorph.addLeft t).measurableEmbedding
      (fun v => ‖F v-F t‖ₑ)
    rw [show t+h-t=h by ring] at heq
    simp only [Function.comp_apply]
    rw [← restrict_Ioo_eq_restrict_Icc,Real.volume_Icc,show t+h-t=h by ring,← heq,
      div_eq_mul_inv,ENNReal.ofReal_inv_of_pos hh]
    exact mul_comm _ _
  · apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hm := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measurePreserving_left_collar (t-h) t
    have heq := hm.lintegral_comp_emb (Homeomorph.subLeft t).measurableEmbedding
      (fun v => ‖F v-F t‖ₑ)
    rw [show t-(t-h)=h by ring] at heq
    simp only [Function.comp_apply]
    rw [← restrict_Ioo_eq_restrict_Icc,Real.volume_Icc,show t-(t-h)=h by ring,← heq,
      div_eq_mul_inv,ENNReal.ofReal_inv_of_pos hh]
    exact mul_comm _ _

/-- Original product L2 data have genuine original right and left L2 Lebesgue
slices at almost every time. The Bochner representative is only used inside
the proof; the conclusion concerns the exact original field. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.ae_original_l2_lebesgue_slices {n : ℕ} (D : Set (PParabolic.Space n))
    (hDf : volume D ≠ (∞ : ℝ≥0∞)) (a b : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : MemLp u 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) := by
  let p2 : PParabolic.Exponent := ⟨2,by norm_num⟩
  have hq : p2.q=2 := by norm_num [p2,PParabolic.Exponent.q]
  let μ := volume.restrict D
  let ν := volume.restrict (Ioo a b)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨F,hF,hfamily⟩ := PParabolic.Analysis.Internal.exists_lp_sections (μ := μ) (ν := ν) p2 u (by rwa [hq])
  let E := (Ioo a b).indicator F
  have hEi : Integrable E volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (hF.integrable Fact.out)
  have hleb := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.ae_one_sided_averaged_norm_traces E hEi.locallyIntegrable
  filter_upwards [ae_restrict_of_ae hleb,hfamily,ae_restrict_mem measurableSet_Ioo] with t ht hft htI
  have hEt : E t=F t := indicator_of_mem htI _
  have hmem : MemLp (fun x => u (x,t)) 2 μ := by
    rw [← hq]
    exact (Lp.memLp (F t)).ae_eq hft
  have hnorm (v : ℝ) (hv : v ∈ Ioo a b)
      (hfv : (F v : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => u (x,v)) :
      eLpNorm (fun x => u (x,v)-u (x,t)) 2 μ = ‖E v-E t‖ₑ := by
    rw [hEt]
    change eLpNorm (fun x => u (x,v)-u (x,t)) 2 μ = ‖(Ioo a b).indicator F v-F t‖ₑ
    rw [indicator_of_mem hv,Lp.enorm_def]
    conv_lhs => rw [← hq]
    apply eLpNorm_congr_ae
    filter_upwards [hfv,hft,Lp.coeFn_sub (F v) (F t)] with x hx hy hh
    simp only [hh,Pi.sub_apply,hx,hy]
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min (t-a) (b-t) :=
    (eventually_lt_nhds (lt_min (sub_pos.mpr htI.1) (sub_pos.mpr htI.2))).filter_mono nhdsWithin_le_nhds
  have hright : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ v in Ioo 0 h,
      eLpNorm (fun x => u (x,t+v)-u (x,t)) 2 μ) (𝓝[>] 0) (𝓝 0) := by
    apply ht.1.congr'
    filter_upwards [hsmall] with h hh
    congr 1
    apply lintegral_congr_ae
    have hmaps : MapsTo (fun v : ℝ => t+v) (Ioo 0 h) (Ioo a b) := by
      intro v hv
      constructor <;> linarith only [htI.1,hv.1,hv.2,lt_of_lt_of_le hh (min_le_right _ _)]
    have hmp := (measurePreserving_add_left (volume : Measure ℝ) t).quasiMeasurePreserving.restrict hmaps
    filter_upwards [hmp.ae hfamily,ae_restrict_mem measurableSet_Ioo] with v hv hvI
    exact (hnorm _ (hmaps hvI) hv).symm
  have hleft : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ v in Ioo 0 h,
      eLpNorm (fun x => u (x,t-v)-u (x,t)) 2 μ) (𝓝[>] 0) (𝓝 0) := by
    apply ht.2.congr'
    filter_upwards [hsmall] with h hh
    congr 1
    apply lintegral_congr_ae
    have hmaps : MapsTo (fun v : ℝ => t-v) (Ioo 0 h) (Ioo a b) := by
      intro v hv
      constructor <;> linarith only [htI.2,hv.1,hv.2,lt_of_lt_of_le hh (min_le_left _ _)]
    have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving.restrict hmaps
    filter_upwards [hmp.ae hfamily,ae_restrict_mem measurableSet_Ioo] with v hv hvI
    exact (hnorm _ (hmaps hvI) hv).symm
  exact ⟨⟨hmem,by simpa only [one_mul] using hright⟩,
    ⟨hmem,by simpa only [neg_one_mul,← sub_eq_add_neg] using hleft⟩⟩


/-- The original lower-truncation inequality on an arbitrary spatial domain,
retaining the favorable gradient term required to select the separator. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_lower_truncation_gradient_distribution_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ a b c : ℝ, a < b → c < b → closure D ×ˢ Icc a b ⊆ U →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y) →
      ∀ (f : PParabolic.Space n → ℝ) (L : NNReal), ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ D → LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a c → (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) →
      ∀ k : ℝ, 0 < k →
      let A := fun y => (if u y < k then ‖G y‖^p.val else 0)*f y.1^p.val*θ y.2
      let P := fun y => (max (k-u y) 0)^2*f y.1^p.val*deriv θ y.2
      let S := fun y => (max (k-u y) 0)^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f y.1‖^p.val*θ y.2
      Integrable A (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧ Integrable P (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable S (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      (∫ y, A y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
        (∫ y, P y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+C*(∫ y, S y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_capped_flux_absorption_constant p p.val le_rfl
  refine ⟨2*C,mul_pos zero_lt_two hC,?_⟩
  intro n U u G hu D hD hc a b c hab hcb hQ hnon f L hf hcf hsf hLf hf01 θ hθ hcθ hsθ hθ01 k hk
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let zeta := fun y : PParabolic.Space n × ℝ => f y.1
  let η := fun y : PParabolic.Space n × ℝ => f y.1^p.val*θ y.2
  let M := 2*k
  have hM : 0 < M := mul_pos zero_lt_two hk
  have hζ : LipschitzWith L zeta := by
    change LipschitzWith L (f ∘ Prod.fst)
    exact (mul_one L) ▸ hLf.comp LipschitzWith.prod_fst
  obtain ⟨⟨Lη,hLη⟩,hη01⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.source_cutoff_product_lipschitz hζ (fun y => hf01 y.1) p.one_lt.le θ hθ hcθ hθ01
  have hsη : tsupport η ⊆ tsupport f ×ˢ tsupport θ := by
    apply closure_minimal _ ((isClosed_tsupport f).prod (isClosed_tsupport θ))
    intro y hy
    refine ⟨subset_tsupport f ?_,subset_tsupport θ (right_ne_zero_of_mul hy)⟩
    intro hz
    exact hy (by dsimp only [η]; rw [hz,Real.zero_rpow p.pos.ne',zero_mul])
  have hcη : HasCompactSupport η := (hcf.isCompact.prod hcθ.isCompact).of_isClosed_subset isClosed_closure hsη
  obtain ⟨hIT,hIA,hIX,hsign⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.capped_lipschitz_distribution (hu := hu) D hD hc a b hab hQ k M hM c hcb
    η Lη hLη hcη (hsη.trans (Set.prod_mono hsf hsθ)) hη01)
  let A := fun y : PParabolic.Space n × ℝ => (if k-M < u y ∧ u y < k then ‖G y‖^p.val else 0)*η y
  let X := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*(θ y.2*p.val*f y.1^(p.val-1))*
    inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient f y.1)
  let P := fun y : PParabolic.Space n × ℝ => (max (k-u y) 0)^2*f y.1^p.val*deriv θ y.2
  let S := fun y : PParabolic.Space n × ℝ => (max (k-u y) 0)^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f y.1‖^p.val*θ y.2
  have hXeq : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) = X := by
    funext y
    rw [(Wiener.LocalEnergy.Degenerate.smooth_power_time_test_derivatives p hf hθ y).1,inner_smul_right]
    dsimp only [X]
    ring
  have hX : Integrable X μ := by rwa [hXeq] at hIX
  have hTeq : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) =ᵐ[μ]
      (fun y => P y/2) := by
    filter_upwards [hnon] with y hy
    rw [(Wiener.LocalEnergy.Degenerate.smooth_power_time_test_derivatives p hf hθ y).2,
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_quadratic hM.le (by dsimp only [M]; linarith only [hy,hk])]
    dsimp only [P]
    ring
  have hP : Integrable P μ := by
    apply (hIT.congr hTeq).const_mul 2 |>.congr
    filter_upwards with y
    ring
  have hE := hu.1.2.2 D hD hc a b hab hQ
  obtain ⟨_hP,_hT,hSi⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.lower_cutoff_energy_terms (hE := hE) (hc.isBounded.subset subset_closure)
    zeta L hζ (fun y => hf01 y.1) p.val le_rfl θ hθ hcθ hθ01 k M hM)
  have hS : Integrable S μ := by
    have heq : (fun y => (max (k-u y) 0)^p.val*zeta y^(p.val-p.val)*
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta y‖^p.val*θ y.2) = S := by
      funext y
      rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hf y).1]
      simp only [sub_self,Real.rpow_zero,mul_one,S]
    rwa [heq] at hSi
  have hXbound : ∀ᵐ y ∂μ, X y ≤ (1/2:ℝ)*A y+C*S y := by
    filter_upwards [hnon] with y hy
    have htail : ¬ M ≤ max (k-u y) 0 := by
      have hm : max (k-u y) 0 ≤ k := max_le (by linarith only [hy]) hk.le
      dsimp only [M]
      linarith only [hm,hk]
    have hh := hY n (G y) (PParabolic.FunctionSpaces.smoothSpatialGradient f y.1) k (u y) M (f y.1) (θ y.2)
      hM (hf01 y.1).1 (hθ01 y.2).1 (hθ01 y.2).2
    simpa only [if_neg htail,add_zero,sub_self,Real.rpow_zero,mul_one,A,X,S,η,mul_assoc] using hh
  have hint := integral_mono_ae hX ((hIA.const_mul (1/2)).add (hS.const_mul C)) hXbound
  change (∫ y, X y ∂μ) ≤ ∫ y, (1/2:ℝ)*A y+C*S y ∂μ at hint
  rw [integral_add (hIA.const_mul (1/2)) (hS.const_mul C),integral_const_mul,integral_const_mul] at hint
  rw [hXeq,integral_congr_ae hTeq,integral_div] at hsign
  have hAeq : A =ᵐ[μ] (fun y => (if u y < k then ‖G y‖^p.val else 0)*f y.1^p.val*θ y.2) := by
    filter_upwards [hnon] with y hy
    have hlow : k-M < u y := by dsimp only [M]; linarith only [hy,hk]
    dsimp only [A,η]
    simp only [hlow,true_and]
    ring
  refine ⟨hIA.congr hAeq,hP,hS,?_⟩
  rw [← integral_congr_ae hAeq]
  change (∫ y, A y ∂μ) ≤ (∫ y, P y ∂μ)+(2*C)*(∫ y, S y ∂μ)
  linarith only [hsign,hint]


/-- The actual smooth temporal window has bounded total variation independent
of its transition width. Both endpoint kernels have their true unit mass. -/
private theorem capped_window_derivative_l1 {a t e : ℝ} (he : 0 < e) (hgap : a+e ≤ t) :
    Integrable (deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a t e)) volume ∧
      (∫ v : ℝ, |deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a t e) v|) ≤ 2 := by
  let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a t e
  have hθ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff a t e
  have hcθ : HasCompactSupport θ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support he hgap)
  have hd : Integrable (deriv θ) volume :=
    (hθ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hcθ.deriv
  have hcK : HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support he)
  have hiK : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e) volume :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_contDiff e).continuous.integrable_of_hasCompactSupport hcK
  have hi (c : ℝ) : Integrable (fun v => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (c-v)) volume :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) c).integrable_comp_of_integrable hiK
  have hmass (c : ℝ) : (∫ v, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (c-v))=1 := by
    rw [(Measure.measurePreserving_sub_left (volume : Measure ℝ) c).integral_comp
      (Homeomorph.subLeft c).measurableEmbedding,PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeKernel he]
  refine ⟨hd,?_⟩
  have hh := integral_mono hd.norm ((hi (a+e)).add (hi t)) (fun v => show
      ‖deriv θ v‖ ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (a+e-v)+PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (t-v) by
    rw [Real.norm_eq_abs,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_deriv]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg he _),
      abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg he _)]))
  simp only [Pi.add_apply] at hh
  rw [integral_add (hi (a+e)) (hi t),hmass,hmass] at hh
  norm_num only [Real.norm_eq_abs] at hh
  exact hh

/-- A genuine interior plateau covers the separator-selection slab and fits
inside every original open time interval, even when H is arbitrarily close to S. -/
private theorem separator_energy_time_window (S H : ℝ) (hS : 0 < S) (hSH : S < H) :
    ∃ a b c : ℝ, 0 < a ∧ a < b ∧ c < b ∧ b < H ∧ b-a ≤ S ∧
    ∃ θ : ℝ → ℝ, ContDiff ℝ 1 θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a c ∧
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧ (∀ t ∈ Ioo (S/2) S, θ t=1) ∧
      Ioo (S/2) S ⊆ Ioo a b ∧ Integrable (deriv θ) volume ∧ (∫ t, |deriv θ t|) ≤ 2 := by
  let e := min (S/16) ((H-S)/8)
  have he : 0 < e := lt_min (by positivity) (div_pos (sub_pos.mpr hSH) (by norm_num))
  have heS : e ≤ S/16 := min_le_left _ _
  have heH : e ≤ (H-S)/8 := min_le_right _ _
  let a := S/2-3*e/2
  let b := S+2*e
  let c := S+3*e/2
  let θ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow (S/2-2*e) S e
  have hg : S/2-2*e+e ≤ S := by linarith only [hS,he]
  have hsθ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support he hg
  have hs : tsupport θ ⊆ Ioo a c := by
    intro t ht
    have hh := hsθ ht
    dsimp only [a,c]
    constructor <;> linarith only [hh.1,hh.2,he]
  obtain ⟨hi,hd⟩ := capped_window_derivative_l1 he hg
  refine ⟨a,b,c,?_,?_,?_,?_,?_,θ,
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff _ _ _).of_le (by simp),
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsθ,hs,
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval he hg,?_,?_,hi,hd⟩
  · dsimp only [a]; linarith only [hS,heS]
  · dsimp only [a,b]; linarith only [hS,he]
  · dsimp only [c,b]; linarith only [he]
  · dsimp only [b]; linarith only [heH,hSH]
  · dsimp only [a,b]; linarith only [heS,hS]
  · intro t ht
    have hu : 1 ≤ 1+(S-t)/e := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr ht.2.le) he.le)
    have hl : 1+(S/2-2*e+e-t)/e ≤ 0 := by
      have hh : (S/2-2*e+e-t)/e ≤ -1 := (div_le_iff₀ he).mpr (by linarith only [ht.1])
      linarith only [hh]
    simp only [θ,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow,Real.smoothTransition.one_of_one_le hu,
      Real.smoothTransition.zero_of_nonpos hl,sub_zero]
  · intro t ht
    dsimp only [a,b]
    constructor <;> linarith only [ht.1,ht.2,he]

/-- Uniform lower-truncation gradient energy on the actual separator-selection
slab. The temporal cutoff and its compact source patch are constructed internally.
No endpoint gradient energy or continuous representative is assumed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_separator_source_energy_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ S H : ℝ, 0 < S → S < H → closure D ×ˢ Ioo 0 H ⊆ U →
      (∀ᵐ y ∂volume.restrict U, 0 ≤ u y) →
      ∀ (f : PParabolic.Space n → ℝ) (L : NNReal), ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ D → LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ k : ℝ, 0 < k →
      (∫⁻ y, ENNReal.ofReal (f y.1^p.val*‖if u y < k then -G y else 0‖^p.val)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/2) S) ≤
      ENNReal.ofReal (2*k^2*(volume D).toReal+
        C*k^p.val*S*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val)) := by
  obtain ⟨C,hC,hdistribution⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_lower_truncation_gradient_distribution_constant p
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hc S H hS hSH hQ hnon f L hf hcf hsf hLf hf01 k hk
  obtain ⟨a,b,c,ha,hab,hcb,hbH,hlen,θ,hθ,hcθ,hsθ,hθ01,hplateau,hslab,hdi,hd⟩ :=
    Wiener.LocalEnergy.Degenerate.separator_energy_time_window S H hS hSH
  have hlocal : closure D ×ˢ Icc a b ⊆ U := by
    intro y hy
    exact hQ ⟨hy.1,ha.trans_le hy.2.1,hy.2.2.trans_lt hbH⟩
  have hDU : D ×ˢ Ioo a b ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hlocal
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  have hnonμ : ∀ᵐ y ∂μ, 0 ≤ u y := by
    have hh := hnon.filter_mono (ae_mono (Measure.restrict_mono hDU le_rfl))
    simpa only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hh
  obtain ⟨hA,hP,hT,hsign⟩ := hdistribution n U u G hu D hD hc a b c hab hcb hlocal hnonμ
    f L hf hcf hsf hLf hf01 θ hθ hcθ hsθ hθ01 k hk
  let A := fun y : PParabolic.Space n × ℝ => (if u y < k then ‖G y‖^p.val else 0)*f y.1^p.val*θ y.2
  let P := fun y : PParabolic.Space n × ℝ => (max (k-u y) 0)^2*f y.1^p.val*deriv θ y.2
  let T := fun y : PParabolic.Space n × ℝ => (max (k-u y) 0)^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f y.1‖^p.val*θ y.2
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hgrad : Integrable (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val) (volume.restrict D) := by
    simpa only [p.q_toReal] using
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hf hcf).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hθi : Integrable θ (volume.restrict (Ioo a b)) :=
    (hθ.continuous.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hPi : Integrable (fun y : PParabolic.Space n × ℝ => k^2*|deriv θ y.2|) μ :=
    (integrable_const (k^2) : Integrable (fun _x : PParabolic.Space n => k^2) (volume.restrict D)).mul_prod hdi.norm.integrableOn
  have hPbound : (∫ y, P y ∂μ) ≤ 2*k^2*(volume D).toReal := by
    have hh := integral_mono_ae hP hPi (by
      filter_upwards [hnonμ] with y hy
      have hw : 0 ≤ max (k-u y) 0 := le_max_right _ _
      have hwk : max (k-u y) 0 ≤ k := max_le (by linarith only [hy]) hk.le
      have hf0 : 0 ≤ f y.1^p.val := Real.rpow_nonneg (hf01 y.1).1 _
      have hf1 : f y.1^p.val ≤ 1 := Real.rpow_le_one (hf01 y.1).1 (hf01 y.1).2 p.pos.le
      have hcoeff : (max (k-u y) 0)^2*f y.1^p.val ≤ k^2 :=
        (mul_le_of_le_one_right (sq_nonneg _) hf1).trans (pow_le_pow_left₀ hw hwk 2)
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (sq_nonneg _) hf0)).trans
        (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)))
    have heq : (∫ y : PParabolic.Space n × ℝ, k^2*|deriv θ y.2| ∂μ) =
        k^2*(volume D).toReal*(∫ v in Ioo a b, |deriv θ v|) := by
      change (∫ y, k^2*|deriv θ y.2| ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
      rw [integral_prod_symm _ hPi]
      simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      funext v
      ring
    rw [heq] at hh
    have hvar : (∫ v in Ioo a b, |deriv θ v|) ≤ 2 :=
      (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => abs_nonneg _) hdi.norm).trans hd
    have hmul : k^2*(volume D).toReal*(∫ v in Ioo a b, |deriv θ v|) ≤
        k^2*(volume D).toReal*2 :=
      mul_le_mul_of_nonneg_left hvar (mul_nonneg (sq_nonneg k) ENNReal.toReal_nonneg)
    exact hh.trans (hmul.trans_eq (by ring))
  have hTi : Integrable (fun y : PParabolic.Space n × ℝ => k^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f y.1‖^p.val*θ y.2) μ :=
    (hgrad.const_mul (k^p.val)).mul_prod hθi
  have hTbound : (∫ y, T y ∂μ) ≤ k^p.val*S*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val) := by
    have hh := integral_mono_ae hT hTi (by
      filter_upwards [hnonμ] with y hy
      have hwk : max (k-u y) 0 ≤ k := max_le (by linarith only [hy]) hk.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (le_max_right _ _) hwk p.pos.le) (Real.rpow_nonneg (norm_nonneg _) _)) (hθ01 _).1)
    have heq : (∫ y : PParabolic.Space n × ℝ, k^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f y.1‖^p.val*θ y.2 ∂μ) =
        k^p.val*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val)*(∫ v in Ioo a b, θ v) := by
      change (∫ y, k^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient f y.1‖^p.val*θ y.2
        ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
      rw [integral_prod _ hTi]
      simp only [integral_const_mul,integral_mul_const]
    rw [heq] at hh
    have htime : (∫ v in Ioo a b, θ v) ≤ S := by
      calc
        _ ≤ ∫ _v in Ioo a b, (1:ℝ) := integral_mono_ae hθi (integrable_const 1)
          (Eventually.of_forall fun v => (hθ01 v).2)
        _ = b-a := by simp only [integral_const,Measure.real,Measure.restrict_apply_univ,
          Real.volume_Ioo,ENNReal.toReal_ofReal (sub_pos.mpr hab).le,smul_eq_mul,mul_one]
        _ ≤ S := hlen
    have hg0 : 0 ≤ ∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖^p.val :=
      integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient f x)) _
    have hbound := mul_le_mul_of_nonneg_left htime (mul_nonneg (Real.rpow_nonneg hk.le p.val) hg0)
    nlinarith only [hh,hbound]
  have hA0 (y : PParabolic.Space n × ℝ) : 0 ≤ A y := by
    dsimp only [A]
    exact mul_nonneg (mul_nonneg (by split_ifs <;> positivity) (Real.rpow_nonneg (hf01 y.1).1 _)) (hθ01 y.2).1
  have hμslab : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/2) S ≤ μ :=
    Measure.prod_mono le_rfl (Measure.restrict_mono hslab le_rfl)
  calc
    _ = ∫⁻ y, ENNReal.ofReal (A y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/2) S := by
      apply lintegral_congr_ae
      have htime : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/2) S, y.2 ∈ Ioo (S/2) S :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [htime] with y hy
      dsimp only [A]
      rw [hplateau y.2 hy,mul_one]
      by_cases hh : u y < k
      · simp only [if_pos hh,norm_neg,mul_comm]
      · simp only [if_neg hh,norm_zero,Real.zero_rpow p.pos.ne',zero_mul,mul_zero]
    _ ≤ ∫⁻ y, ENNReal.ofReal (A y) ∂μ := lintegral_mono' hμslab (fun _ => le_rfl)
    _ = ENNReal.ofReal (∫ y, A y ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hA (Eventually.of_forall hA0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hsign.trans
      (add_le_add hPbound (by
        have hh := mul_le_mul_of_nonneg_left hTbound hC.le
        simpa only [T,μ,mul_assoc] using hh)))


/-- Regularized inverse moments on an actual nonnegative measurable slice are
integrable, including the nonsmooth spatial separator. -/
private theorem exponential_transport_integrable_regularized_negative_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p ρ : ℝ) (hp : 2 < p) (hρ : 0 < ρ)
    {u ψ : α → ℝ} (hu : AEStronglyMeasurable u μ) (hψ : AEStronglyMeasurable ψ μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ u x) (h01 : ∀ᵐ x ∂μ, 0 ≤ ψ x ∧ ψ x ≤ 1) :
    Integrable (fun x => (u x+ρ)^(2-p)*ψ x^p) μ := by
  apply (integrable_const (ρ^(2-p))).mono'
    (((hu.aemeasurable.add_const ρ).pow_const _).aestronglyMeasurable.mul
      (hψ.aemeasurable.pow_const _).aestronglyMeasurable)
  filter_upwards [hn,h01] with x hx hy
  have hpow : 0 ≤ (u x+ρ)^(2-p) := Real.rpow_nonneg (add_nonneg hx hρ.le) _
  change ‖(u x+ρ)^(2-p)*ψ x^p‖ ≤ ρ^(2-p)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpow (Real.rpow_nonneg hy.1 _))]
  exact (mul_le_of_le_one_right hpow (Real.rpow_le_one hy.1 hy.2 (by linarith only [hp]))).trans
    (Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_left hx) (by linarith only [hp]))

/-- The source separator support gives its uniform initial real moment bound. -/
private theorem initial_regularized_negative_moment_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p L ρ : ℝ) (hp : 2 < p) (hL : 0 < L) (hρ : 0 < ρ)
    {u ψ : α → ℝ} (hu : AEStronglyMeasurable u μ) (hψ : AEStronglyMeasurable ψ μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ u x) (h01 : ∀ᵐ x ∂μ, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hs : ∀ᵐ x ∂μ, ψ x ≠ 0 → L/2 ≤ u x) :
    (∫ x, (u x+ρ)^(2-p)*ψ x^p ∂μ) ≤ (L/2)^(2-p)*(μ univ).toReal := by
  have hi := exponential_transport_integrable_regularized_negative_moment μ p ρ hp hρ hu hψ hn h01
  have h0 : ∀ᵐ x ∂μ, 0 ≤ (u x+ρ)^(2-p)*ψ x^p := by
    filter_upwards [hn,h01] with x hx hy
    exact mul_nonneg (Real.rpow_nonneg (add_nonneg hx hρ.le) (2-p)) (Real.rpow_nonneg hy.1 p)
  have hbound := regularized_initial_negative_moment_bound hp hL hρ h01 hs
  have hright : ENNReal.ofReal ((L/2)^(2-p))*μ univ ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hh := ENNReal.toReal_mono hright hbound
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (div_pos hL zero_lt_two).le _),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae h0)] at hh
  exact hh

/-- Actual original-data compact Sobolev negative-moment propagation with the
regularization removed in the extended integral. -/
private theorem exists_raw_sobolev_negative_moment_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ s t : ℝ, s < t → closure D ×ˢ Ioo s t ⊆ U →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) →
      ∀ (ψ : PParabolic.Space n → ℝ) (Ψ : PParabolic.Space n → PParabolic.HilbertVec n),
      MemLp ψ p.q (volume.restrict D) → MemLp Ψ p.q (volume.restrict D) →
      PParabolic.FunctionSpaces.HasWeakGradientOn D ψ (fun x => (Ψ x).toVec) →
      HasCompactSupport ψ → tsupport ψ ⊆ D → (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
      ∀ L : ℝ, 0 < L → (∀ x, ψ x ≠ 0 → L/2 ≤ u (x,s)) →
      (∫⁻ x in D, (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal (ψ x^p.val)) ≤
        ENNReal.ofReal ((L/2)^(2-p.val)*(volume D).toReal+
          C*(t-s)*(∫ x in D, ‖Ψ x‖^p.val)) := by
  obtain ⟨C,hC,hendpoint⟩ := exists_sobolev_negative_moment_endpoint_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu D hD hc s t hst hQ M hM hrange hs ht ψ Ψ hψ hΨ hw hcψ hsψ h01 L hL hsupp
  let μ := volume.restrict D
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDf
  have hnon : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hrange.mono fun _ hy => hy.1
  have hns := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_right_l2_slice D s t hst u hnon hs.1 (by simpa only [one_mul] using hs.2)
  have hnt := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s t hst u hnon ht.1
    (by simpa only [neg_one_mul,← sub_eq_add_neg] using ht.2)
  have hlim := tendsto_regularized_negative_moment_right hp ht.1.aestronglyMeasurable hψ.aestronglyMeasurable hnt
    (Eventually.of_forall fun x => (h01 x).1)
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ0 : 0 < ρ := hρ
  have hreg := exponential_transport_integrable_regularized_negative_moment μ p.val ρ hp hρ0 ht.1.aestronglyMeasurable hψ.aestronglyMeasurable hnt
    (Eventually.of_forall h01)
  have hinit := initial_regularized_negative_moment_bound μ p.val L ρ hp hL hρ0 hs.1.aestronglyMeasurable hψ.aestronglyMeasurable hns
    (Eventually.of_forall h01) (Eventually.of_forall hsupp)
  have hend := hendpoint n U u G hu D hD hc s t hst hQ M hM hrange hs ht ρ hρ0
    ψ Ψ hψ hΨ hw hcψ hsψ h01
  have hbound := hend.trans (add_le_add hinit le_rfl)
  rw [← ofReal_integral_eq_lintegral_ofReal hreg (by
    filter_upwards [hnt] with x hx
    exact mul_nonneg (Real.rpow_nonneg (add_nonneg hx hρ0.le) _) (Real.rpow_nonneg (h01 x).1 _))]
  simpa only [μ,Measure.restrict_apply_univ] using ENNReal.ofReal_le_ofReal hbound


/-- The original positive-level data produce the actual separating Sobolev
function at an actual good source time, with its controlled selected energy.
The persistence clock is chosen before delta and the cutoff is supplied by
its ordinary source properties, not by a hypothetical separator estimate. -/
private theorem exists_original_persistent_separator {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ cp C : ℝ, 0 < cp ∧ 0 < C ∧ ∀ δ : ℝ, δ ∈ Ioo 0 1 →
      let S0 := cp*δ^(p.val+1)
      ∀ N H : ℝ, 0 < N → N^(2-p.val)*S0 < H →
      let S := N^(2-p.val)*S0
      let L := δ*N/8
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen U → PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 →
      ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
      ∀ (φ : PParabolic.Space n → ℝ) (K : ℝ) (Klip : NNReal),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ PParabolic.euclideanBall (n := n) 2 →
      LipschitzWith Klip φ → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      (∀ x ∈ PParabolic.euclideanBall (n := n) 1, φ x=1) →
      0 ≤ K → (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ≤ K) →
      ∃ tstar ∈ Ioo (S/2) S,
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u tstar 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u tstar (-1) ∧
        let f := fun x => 1-min 1 (2*max (L-u (x,tstar)) 0/L)
        let ψ := fun x => φ x*f x
        let Ψ := fun x => f x • PParabolic.FunctionSpaces.smoothSpatialGradient φ x+
          (2*φ x/L) • (if L/2 < u (x,tstar) ∧ u (x,tstar) < L then G (x,tstar) else 0)
        HasCompactSupport ψ ∧ tsupport ψ ⊆ PParabolic.euclideanBall (n := n) 2 ∧
        MemLp ψ p.q (volume.restrict (PParabolic.euclideanBall (n := n) 3)) ∧
        MemLp Ψ p.q (volume.restrict (PParabolic.euclideanBall (n := n) 3)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall (n := n) 3) ψ (fun x => (Ψ x).toVec) ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x, ψ x ≠ 0 → L/2 < u (x,tstar)) ∧
        ENNReal.ofReal (δ/8)*volume (PParabolic.euclideanBall (n := n) 1) ≤
          volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ ψ x=1} ∧
        (∫⁻ x in PParabolic.euclideanBall (n := n) 3, ENNReal.ofReal (‖Ψ x‖^p.val)) ≤
          (2 : ℝ≥0∞)^p.val*((ENNReal.ofReal K)^p.val*volume (PParabolic.euclideanBall (n := n) 3)+
            (ENNReal.ofReal (2/L))^p.val*
              (ENNReal.ofReal (2*L^2*(volume (PParabolic.euclideanBall (n := n) 3)).toReal+
                C*L^p.val*S*(∫ x in PParabolic.euclideanBall (n := n) 3, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val))/
                ENNReal.ofReal (S/2))) := by
  obtain ⟨cp,hcp,hpersistence⟩ := exists_unit_positive_level_persistence hn p hp
  obtain ⟨C,hC,henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_separator_source_energy_constant p
  refine ⟨cp,C,hcp,hC,?_⟩
  intro δ hδ
  dsimp only
  intro N H hN hH U u G hU hcover hu hnon hbottom hlevel φ K Klip hφ hcφ hsφ hlip hφ01 hφone hK hgradφ
  let S0 := cp*δ^(p.val+1)
  let S := N^(2-p.val)*S0
  let L := δ*N/8
  let D := PParabolic.euclideanBall (n := n) 3
  have hS : 0 < S := mul_pos (Real.rpow_pos_of_pos hN _) (mul_pos hcp (Real.rpow_pos_of_pos hδ.1 _))
  have hL : 0 < L := div_pos (mul_pos hδ.1 hN) (by norm_num)
  have hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall _
  have hbD : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall _
  have hcD : IsCompact (closure D) := hbD.isCompact_closure
  have hclose : closure D ⊆ PParabolic.euclideanBall (n := n) 4 := by
    have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hsubD : D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 3} := by
      intro x hx
      change PParabolic.spatialLength x < 3 at hx
      exact hx.le
    have hcl : closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 3} :=
      closure_minimal hsubD (isClosed_le hcont continuous_const)
    intro x hx
    change PParabolic.spatialLength x < 4
    exact (hcl hx).trans_lt (by norm_num)
  have hsource : closure D ×ˢ Ioo 0 H ⊆ U := (Set.prod_mono hclose subset_rfl).trans hcover
  have hlocal : closure D ×ˢ Icc (S/2) S ⊆ U := by
    intro y hy
    exact hsource ⟨hy.1,(half_pos hS).trans_le hy.2.1,hy.2.2.trans_lt hH⟩
  have hE := hu.1.2.2 D hD hcD (S/2) S (by linarith only [hS]) hlocal
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo (S/2) S)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/2) S) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo (S/2) S))))
  have hp2 : (2 : ℝ≥0∞) ≤ p.q := by
    rw [show (2 : ℝ≥0∞)=ENNReal.ofReal (2 : ℝ) by norm_num]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hgood := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.ae_original_l2_lebesgue_slices D hDf (S/2) S u (hE.value_memLp.mono_exponent hp2)
  have hsφD : tsupport φ ⊆ D := fun x hx => lt_of_lt_of_le (hsφ hx) (by norm_num : (2 : ℝ) ≤ 3)
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D (S/2) S
  let W := fun y : PParabolic.Space n × ℝ => ENNReal.ofReal (φ y.1^p.val*‖if u y < L then -G y else 0‖^p.val)
  let F := fun t => ∫⁻ x in D, W (x,t)
  have hmask : NullMeasurableSet {y : PParabolic.Space n × ℝ | u y < L} μ :=
    nullMeasurableSet_lt hE.value_memLp.aestronglyMeasurable.aemeasurable aemeasurable_const
  have hgm : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => if u y < L then -G y else 0) μ :=
    hE.gradient_memLp.aestronglyMeasurable.neg.indicator₀ hmask
  have hW : AEMeasurable W μ :=
    ((((hφ.continuous.comp continuous_fst).aemeasurable.pow_const p.val).mul
      (hgm.norm.aemeasurable.pow_const p.val)).ennreal_ofReal)
  have hF : AEMeasurable F (volume.restrict (Ioo (S/2) S)) := hW.lintegral_prod_left'
  have hP : ∀ᵐ t ∂volume.restrict (Ioo (S/2) S),
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t 1 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1)) ∧
      MemLp (fun x => u (x,t)) p.q (volume.restrict D) ∧
      MemLp (fun x => G (x,t)) p.q (volume.restrict D) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,t)) (fun x => (G (x,t)).toVec) := by
    filter_upwards [hgood,PParabolic.Analysis.Internal.ae_memLp_sections p hE.value_memLp,PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp,
      hE.weakGradient] with t ht hv hg hw
    exact ⟨ht,hv,hg,hw⟩
  obtain ⟨tstar,htstar,hgoodstar,hFstar⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_energy_selected_good_slice S hS F _ hF hP
  have htotal := henergy n U u G hu D hD hcD S H hS hH hsource hnon φ Klip hφ hcφ hsφD hlip hφ01 L hL
  have htotal' : (∫⁻ t in Ioo (S/2) S, F t) ≤
      ENNReal.ofReal (2*L^2*(volume D).toReal+C*L^p.val*S*(∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val)) := by
    change (∫⁻ y, W y ∂(volume.restrict D).prod (volume.restrict (Ioo (S/2) S))) ≤ _ at htotal
    rwa [lintegral_prod_symm _ hW] at htotal
  obtain ⟨hcψ,hsψ,hψ,hΨ,hwψ,hψ01,hψone,_hψzero,hψpos⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_at_sobolev_slice p hD hbD
    hgoodstar.2.1 hgoodstar.2.2.1 hgoodstar.2.2.2 L hL φ (hφ.of_le (by simp)) hcφ hsφD hφ01
  refine ⟨tstar,htstar,hgoodstar.1.1,hgoodstar.1.2,hcψ,hsψ.trans hsφ,hψ,hΨ,hwψ,hψ01,hψpos,?_,?_⟩
  · have hdonor := hpersistence δ hδ N H hN hH U u G hU hcover hu hnon hbottom hlevel tstar
      ⟨(half_pos hS).trans htstar.1,htstar.2⟩ hgoodstar.1.2
    exact hdonor.trans (measure_mono (fun x hx => ⟨hx.1,hψone x (hφone x hx.1) hx.2.le⟩))
  · have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_gradient_energy_bound p (volume.restrict D) L K hL hK
      (fun x => u (x,tstar)) φ (fun x => G (x,tstar)) (fun x => (hφ01 x).1) hgradφ
    rw [Measure.restrict_apply_univ] at hh
    apply hh.trans
    apply mul_le_mul_right
    apply add_le_add le_rfl
    apply mul_le_mul_right
    exact hFstar.trans (ENNReal.div_le_div_right htotal' _)


/-- The terminal moment bound holds at almost every original future time. The
stated hypotheses imply the bounded-state range and provide the good-time set. -/
private theorem exists_ae_raw_sobolev_negative_moment_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ y ∂volume.restrict U, 0 ≤ u y) → MemLp u ∞ (volume.restrict U) →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
      ∀ s H : ℝ, 0 < s → s < H → closure D ×ˢ Ioo 0 H ⊆ U →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u s 1 →
      ∀ (ψ : PParabolic.Space n → ℝ) (Ψ : PParabolic.Space n → PParabolic.HilbertVec n),
      MemLp ψ p.q (volume.restrict D) → MemLp Ψ p.q (volume.restrict D) →
      PParabolic.FunctionSpaces.HasWeakGradientOn D ψ (fun x => (Ψ x).toVec) →
      HasCompactSupport ψ → tsupport ψ ⊆ D → (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) →
      ∀ L : ℝ, 0 < L → (∀ x, ψ x ≠ 0 → L/2 ≤ u (x,s)) →
      ∀ᵐ t ∂volume.restrict (Ioo s H),
      (∫⁻ x in D, (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal (ψ x^p.val)) ≤
        ENNReal.ofReal ((L/2)^(2-p.val)*(volume D).toReal+
          C*(t-s)*(∫ x in D, ‖Ψ x‖^p.val)) := by
  obtain ⟨C,hC,hprop⟩ := exists_raw_sobolev_negative_moment_constant p hp
  refine ⟨C,hC,?_⟩
  intro n U u G hu hnon hbounded D hD hc s H hs hsH hQ htrace ψ Ψ hψ hΨ hw hcψ hsψ h01 L hL hsupp
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo 0 H)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 H
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo 0 H))))
  have hDU : D ×ˢ Ioo 0 H ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hQ
  have hboundedμ : MemLp u ∞ μ := by
    have hh := hbounded.mono_measure (Measure.restrict_mono hDU le_rfl)
    simpa only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hh
  have hgood := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.ae_original_l2_lebesgue_slices D hDf 0 H u (hboundedμ.mono_exponent (by simp))
  let M := lpNorm u ∞ (volume.restrict U)
  have hM : 0 ≤ M := lpNorm_nonneg
  have hrangeU : ∀ᵐ y ∂volume.restrict U, 0 ≤ u y ∧ u y ≤ M := by
    filter_upwards [hnon,ae_le_lpNorm_exponent_top hbounded] with y hy hb
    exact ⟨hy,(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb)⟩
  have hsub : Ioo s H ⊆ Ioo 0 H := Ioo_subset_Ioo hs.le le_rfl
  filter_upwards [hgood.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hlocal : closure D ×ˢ Ioo s t ⊆ U := by
    intro y hy
    exact hQ ⟨hy.1,hs.trans hy.2.1,hy.2.2.trans htI.2⟩
  have hDlocal : D ×ˢ Ioo s t ⊆ U := (Set.prod_mono subset_closure subset_rfl).trans hlocal
  have hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u y ∧ u y ≤ M := by
    have hh := hrangeU.filter_mono (ae_mono (Measure.restrict_mono hDlocal le_rfl))
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hh
  exact hprop n U u G hu D hD hc s t htI.1 hlocal M hM hrange htrace ht.2 ψ Ψ hψ hΨ hw
    hcψ hsψ h01 L hL hsupp


/-- The selected separator energy is uniform in the intrinsic source height.
This identity retains every power from the actual energy averaging bound. -/
private theorem separator_energy_intrinsic_cancellation (p δ N cp K V E C : ℝ)
    (hδ : 0 < δ) (hN : 0 < N) (hcp : 0 < cp) :
    let L := δ*N/8
    let S0 := cp*δ^(p+1)
    let S := N^(2-p)*S0
    (2 : ℝ)^p*(K^p*V+(2/L)^p*((2*L^2*V+C*L^p*S*E)/(S/2))) =
      (2 : ℝ)^p*(K^p*V+(2 : ℝ)^p*(4*V*(δ/8)^(2-p)/(cp*δ^(p+1))+2*C*E)) := by
  let L := δ*N/8
  let S0 := cp*δ^(p+1)
  let S := N^(2-p)*S0
  have hL : 0 < L := div_pos (mul_pos hδ hN) (by norm_num)
  have hS0 : 0 < S0 := mul_pos hcp (Real.rpow_pos_of_pos hδ _)
  have hNp : 0 < N^(2-p) := Real.rpow_pos_of_pos hN _
  have hS : 0 < S := mul_pos hNp hS0
  have hLp : L^p ≠ 0 := (Real.rpow_pos_of_pos hL p).ne'
  have hLtwo : L^p*L^(2-p)=L^2 := by
    rw [← Real.rpow_add hL]
    norm_num
  have hLscale : L^(2-p)=(δ/8)^(2-p)*N^(2-p) := by
    have heq : L=(δ/8)*N := by dsimp only [L]; ring
    rw [heq,Real.mul_rpow (div_pos hδ (by norm_num)).le hN.le]
  have hratio : L^2/(L^p*S)=(δ/8)^(2-p)/S0 := by
    rw [← hLtwo,hLscale]
    dsimp only [S]
    field_simp [hLp,hNp.ne',hS0.ne']
  have hquot : (2/L)^p=(2 : ℝ)^p/L^p := Real.div_rpow (by norm_num) hL.le p
  change (2 : ℝ)^p*(K^p*V+(2/L)^p*((2*L^2*V+C*L^p*S*E)/(S/2))) = _
  rw [hquot]
  have halgebra : (2 : ℝ)^p/L^p*((2*L^2*V+C*L^p*S*E)/(S/2)) =
      (2 : ℝ)^p*(4*V*(L^2/(L^p*S))+2*C*E) := by
    field_simp [hLp,hS.ne']
    ring
  rw [halgebra,hratio]
  dsimp only [S0]
  ring


/-- The literal selected extended gradient bound gives a real energy bound
independent of the original height N. All extended-to-real operations are
justified by genuine finite energy and finite measure. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_energy_uniform_real_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) (δ N cp K A C : ℝ) (hδ : 0 < δ) (hN : 0 < N) (hcp : 0 < cp)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hC : 0 ≤ C) {G : α → E} (hG : MemLp G p.q μ)
    (hbound :
      (∫⁻ x, ENNReal.ofReal (‖G x‖^p.val) ∂μ) ≤
        (2 : ℝ≥0∞)^p.val*((ENNReal.ofReal K)^p.val*μ univ+
          (ENNReal.ofReal (2/(δ*N/8)))^p.val*
            (ENNReal.ofReal (2*(δ*N/8)^2*(μ univ).toReal+
              C*(δ*N/8)^p.val*(N^(2-p.val)*(cp*δ^(p.val+1)))*A)/
              ENNReal.ofReal ((N^(2-p.val)*(cp*δ^(p.val+1)))/2)))) :
    (∫ x, ‖G x‖^p.val ∂μ) ≤
      (2 : ℝ)^p.val*(K^p.val*(μ univ).toReal+(2 : ℝ)^p.val*
        (4*(μ univ).toReal*(δ/8)^(2-p.val)/(cp*δ^(p.val+1))+2*C*A)) := by
  let L := δ*N/8
  let S := N^(2-p.val)*(cp*δ^(p.val+1))
  have hL : 0 < L := div_pos (mul_pos hδ hN) (by norm_num)
  have hS : 0 < S := mul_pos (Real.rpow_pos_of_pos hN _) (mul_pos hcp (Real.rpow_pos_of_pos hδ _))
  have hi : Integrable (fun x => ‖G x‖^p.val) μ := by
    simpa only [p.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hI0 : 0 ≤ ∫ x, ‖G x‖^p.val ∂μ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)] at hbound
  have hnum : 0 ≤ 2*L^2*(μ univ).toReal+C*L^p.val*S*A := by positivity
  have hp2 : (2 : ℝ≥0∞)^p.val ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg p.pos.le (by norm_num)
  have hpK : (ENNReal.ofReal K)^p.val ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top
  have hpL : (ENNReal.ofReal (2/L))^p.val ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top
  have hf1 : (ENNReal.ofReal K)^p.val*μ univ ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top hpK (measure_ne_top _ _)
  have hf2 : (ENNReal.ofReal (2/L))^p.val*(ENNReal.ofReal (2*L^2*(μ univ).toReal+C*L^p.val*S*A)/
      ENNReal.ofReal (S/2)) ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top hpL
        (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hS)))
  have hfinite := ENNReal.mul_ne_top hp2 (ENNReal.add_ne_top.mpr ⟨hf1,hf2⟩)
  have hh := ENNReal.toReal_mono hfinite hbound
  rw [ENNReal.toReal_ofReal hI0] at hh
  simp only [ENNReal.toReal_mul] at hh
  rw [ENNReal.toReal_add hf1 hf2] at hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_div,← ENNReal.toReal_rpow] at hh
  rw [ENNReal.toReal_ofReal hK,ENNReal.toReal_ofReal (div_pos zero_lt_two hL).le,
    ENNReal.toReal_ofReal hnum,ENNReal.toReal_ofReal (half_pos hS).le] at hh
  norm_num only [ENNReal.toReal_ofNat] at hh
  have heq := Wiener.LocalEnergy.Degenerate.separator_energy_intrinsic_cancellation p.val δ N cp K (μ univ).toReal A C hδ hN hcp
  change (2 : ℝ)^p.val*(K^p.val*(μ univ).toReal+(2/L)^p.val*
    ((2*L^2*(μ univ).toReal+C*L^p.val*S*A)/(S/2))) = _ at heq
  rwa [heq] at hh


/-- The original positive-level data produce the literal controlled separator
and its extended negative-moment inequality at almost every original future
time. All nonlinear testing, good-time selection and rho removal are internal. -/
private theorem exists_original_separator_moment_chain {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ cp C Ct : ℝ, 0 < cp ∧ 0 < C ∧ 0 < Ct ∧ ∀ δ : ℝ, δ ∈ Ioo 0 1 →
      let S0 := cp*δ^(p.val+1)
      ∀ N H : ℝ, 0 < N → N^(2-p.val)*S0 < H →
      let S := N^(2-p.val)*S0
      let L := δ*N/8
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen U → PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 →
      ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
      ∀ (φ : PParabolic.Space n → ℝ) (K : ℝ) (Klip : NNReal),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ PParabolic.euclideanBall (n := n) 2 →
      LipschitzWith Klip φ → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      (∀ x ∈ PParabolic.euclideanBall (n := n) 1, φ x=1) →
      0 ≤ K → (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ≤ K) →
      ∃ tstar ∈ Ioo (S/2) S,
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u tstar 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u tstar (-1) ∧
        let f := fun x => 1-min 1 (2*max (L-u (x,tstar)) 0/L)
        let ψ := fun x => φ x*f x
        let Ψ := fun x => f x • PParabolic.FunctionSpaces.smoothSpatialGradient φ x+
          (2*φ x/L) • (if L/2 < u (x,tstar) ∧ u (x,tstar) < L then G (x,tstar) else 0)
        HasCompactSupport ψ ∧ tsupport ψ ⊆ PParabolic.euclideanBall (n := n) 2 ∧
        MemLp ψ p.q (volume.restrict (PParabolic.euclideanBall (n := n) 3)) ∧
        MemLp Ψ p.q (volume.restrict (PParabolic.euclideanBall (n := n) 3)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall (n := n) 3) ψ (fun x => (Ψ x).toVec) ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x, ψ x ≠ 0 → L/2 < u (x,tstar)) ∧
        ENNReal.ofReal (δ/8)*volume (PParabolic.euclideanBall (n := n) 1) ≤
          volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ ψ x=1} ∧
        (∫⁻ x in PParabolic.euclideanBall (n := n) 3, ENNReal.ofReal (‖Ψ x‖^p.val)) ≤
          (2 : ℝ≥0∞)^p.val*((ENNReal.ofReal K)^p.val*volume (PParabolic.euclideanBall (n := n) 3)+
            (ENNReal.ofReal (2/L))^p.val*
              (ENNReal.ofReal (2*L^2*(volume (PParabolic.euclideanBall (n := n) 3)).toReal+
                C*L^p.val*S*(∫ x in PParabolic.euclideanBall (n := n) 3, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val))/
                ENNReal.ofReal (S/2))) ∧
        ∀ᵐ t ∂volume.restrict (Ioo S H),
          (∫⁻ x in PParabolic.euclideanBall (n := n) 3,
            (ENNReal.ofReal (u (x,t)))^(2-p.val)*ENNReal.ofReal (ψ x^p.val)) ≤
            ENNReal.ofReal ((L/2)^(2-p.val)*(volume (PParabolic.euclideanBall (n := n) 3)).toReal+
              Ct*(t-tstar)*(∫ x in PParabolic.euclideanBall (n := n) 3, ‖Ψ x‖^p.val)) := by
  obtain ⟨cp,C,hcp,hC,hsep⟩ := exists_original_persistent_separator hn p hp
  obtain ⟨Ct,hCt,hprop⟩ := exists_ae_raw_sobolev_negative_moment_constant p hp
  refine ⟨cp,C,Ct,hcp,hC,hCt,?_⟩
  intro δ hδ
  dsimp only
  intro N H hN hH U u G hU hcover hu hnon hbounded hbottom hlevel φ K Klip hφ hcφ hsφ hlip hφ01 hφone hK hgradφ
  let S0 := cp*δ^(p.val+1)
  let S := N^(2-p.val)*S0
  let L := δ*N/8
  let D := PParabolic.euclideanBall (n := n) 3
  have hS : 0 < S := mul_pos (Real.rpow_pos_of_pos hN _) (mul_pos hcp (Real.rpow_pos_of_pos hδ.1 _))
  have hL : 0 < L := div_pos (mul_pos hδ.1 hN) (by norm_num)
  obtain ⟨tstar,htstar,hs,hleft,hcψ,hsψ,hψ,hΨ,hw,h01,hpositive,hdonor,henergy⟩ :=
    hsep δ hδ N H hN hH U u G hU hcover hu hnon hbottom hlevel φ K Klip hφ hcφ hsφ hlip hφ01 hφone hK hgradφ
  refine ⟨tstar,htstar,hs,hleft,hcψ,hsψ,hψ,hΨ,hw,h01,hpositive,hdonor,henergy,?_⟩
  have hclose : closure D ⊆ PParabolic.euclideanBall (n := n) 4 := by
    have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hsubD : D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 3} := by
      intro x hx
      change PParabolic.spatialLength x < 3 at hx
      exact hx.le
    have hcl := closure_minimal hsubD (isClosed_le hcont continuous_const)
    intro x hx
    change PParabolic.spatialLength x < 4
    exact (hcl hx).trans_lt (by norm_num)
  have hQ : closure D ×ˢ Ioo 0 H ⊆ U := (Set.prod_mono hclose subset_rfl).trans hcover
  have hsupport : tsupport (fun x => φ x*(1-min 1 (2*max (L-u (x,tstar)) 0/L))) ⊆ D := by
    intro x hx
    exact lt_of_lt_of_le (hsψ hx) (by norm_num : (2 : ℝ) ≤ 3)
  have hfuture := hprop n U u G hu hnon hbounded D (PParabolic.Analysis.isOpen_euclideanBall _)
    (PParabolic.Analysis.isBounded_euclideanBall _).isCompact_closure tstar H ((half_pos hS).trans htstar.1)
    (htstar.2.trans hH) hQ hs _ _ hψ hΨ hw hcψ hsupport h01 L hL
    (fun x hx => (hpositive x hx).le)
  exact hfuture.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo htstar.2.le le_rfl) le_rfl))


private theorem exists_original_decaying_positive_set {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) : ∃ cp : ℝ, 0 < cp ∧ ∀ δ : ℝ, δ ∈ Ioo 0 1 →
      ∃ c c1 ν : ℝ, 0 < c ∧ 0 < c1 ∧ ν ∈ Ioo 0 1 ∧
      let S0 := cp*δ^(p.val+1)
      ∀ N H : ℝ, 0 < N → N^(2-p.val)*S0 < H →
      let S := N^(2-p.val)*S0
      ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U → PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 →
      ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
      ∀ᵐ t ∂volume.restrict (Ioo S H), ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧
          c*N*(1+c1*N^(p.val-2)*(t-S))^(-1/(p.val-2)) < u (x,t)} := by
  obtain ⟨cp,Ce,Ct,hcp,hCe,hCt,hchain⟩ := exists_original_separator_moment_chain hn p hp
  obtain ⟨K,hK,hcut⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_spatial_cutoff n
  obtain ⟨φ,Klip,hφ,hcφ,hlip,hφ01,hφone,hsφ,hgradφ⟩ := hcut (0 : PParabolic.Space n) 1 2 zero_lt_one (by norm_num)
  simp only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hφone hsφ
  have hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖ ≤ K := by
    simpa only [show (2:ℝ)-1=1 by norm_num,div_one] using hgradφ
  let D := PParabolic.euclideanBall (n := n) 3
  let μ := volume.restrict D
  have hDf : volume D ≠ (∞ : ℝ≥0∞) := (PParabolic.Analysis.isBounded_euclideanBall _).measure_lt_top.ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDf
  let V := (volume D).toReal
  let A := ∫ x in D, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val
  have hA : 0 ≤ A := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) _
  have hballpos (r : ℝ) (hr : 0 < r) : 0 < (volume (PParabolic.euclideanBall (n := n) r)).toReal := by
    have hnonempty : (PParabolic.euclideanBall (n := n) r).Nonempty := ⟨0,by
      change PParabolic.spatialLength (0 : PParabolic.Space n) < r
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,show PParabolic.HilbertVec.ofVec (0 : PParabolic.Space n)=0 from rfl,norm_zero] using hr⟩
    exact ENNReal.toReal_pos ((PParabolic.Analysis.isOpen_euclideanBall r).measure_pos volume hnonempty).ne'
      (PParabolic.Analysis.isBounded_euclideanBall r).measure_lt_top.ne
  have hV : 0 < V := hballpos 3 (by norm_num)
  refine ⟨cp,hcp,?_⟩
  intro δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδ8 : 0 < δ/8 := div_pos hδ0 (by norm_num)
  have hδ16 : 0 < δ/16 := div_pos hδ0 (by norm_num)
  let S0 := cp*δ^(p.val+1)
  let E0 := (2 : ℝ)^p.val*(K^p.val*V+(2 : ℝ)^p.val*(4*V*(δ/8)^(2-p.val)/(cp*δ^(p.val+1))+2*Ce*A))
  have hS0 : 0 < S0 := mul_pos hcp (Real.rpow_pos_of_pos hδ.1 _)
  have hE0 : 0 ≤ E0 := by dsimp only [E0]; positivity
  let B := (δ/16)^(2-p.val)*V+Ct*E0*S0+Ct*E0+1
  have hB : 0 < B := by dsimp only [B]; positivity
  let m := (δ/8)*(volume (PParabolic.euclideanBall (n := n) 1)).toReal
  have hm : 0 < m := mul_pos (div_pos hδ.1 (by norm_num)) (hballpos 1 zero_lt_one)
  let c := (2*B/m)^(-1/(p.val-2))
  let ν := min (1/2) (m/(2*V))
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos (mul_pos zero_lt_two hB) hm) _
  have hν : ν ∈ Ioo 0 1 := ⟨lt_min (by norm_num) (div_pos hm (mul_pos zero_lt_two hV)),
    (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨c,1,ν,hc,zero_lt_one,hν,?_⟩
  dsimp only
  intro N H hN hH U hU hcover u G hu hnon hbounded hbottom hlevel
  let S := N^(2-p.val)*S0
  let L := δ*N/8
  have hS : 0 < S := mul_pos (Real.rpow_pos_of_pos hN _) hS0
  have hL : 0 < L := div_pos (mul_pos hδ.1 hN) (by norm_num)
  obtain ⟨tstar,htstar,_hs,_ht,hcψ,hsψ,hψ,hΨ,_hw,h01,_hpositive,hdonor,henergy,hmoments⟩ :=
    hchain δ hδ N H hN hH U u G hU hcover hu hnon hbounded hbottom hlevel φ K Klip hφ hcφ hsφ hlip
      hφ01 hφone hK.le hgrad
  let f := fun x : PParabolic.Space n => 1-min 1 (2*max (L-u (x,tstar)) 0/L)
  let ψ := fun x : PParabolic.Space n => φ x*f x
  let Ψ := fun x : PParabolic.Space n => f x • PParabolic.FunctionSpaces.smoothSpatialGradient φ x+
    (2*φ x/L) • (if L/2 < u (x,tstar) ∧ u (x,tstar) < L then G (x,tstar) else 0)
  have hEg : (∫ x in D, ‖Ψ x‖^p.val) ≤ E0 := by
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.separator_energy_uniform_real_bound μ p δ N cp K A Ce hδ.1 hN hcp hK.le hA hCe.le hΨ
    have hh' := hh (by simpa only [μ,Measure.restrict_apply_univ] using henergy)
    simpa only [μ,Measure.restrict_apply_univ,E0,V] using hh'
  let donor := {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ ψ x=1}
  have hdonorsub : donor ⊆ D := fun _ hx => lt_of_lt_of_le hx.1 (by norm_num : (1 : ℝ) ≤ 3)
  have hdonormass : m ≤ (μ donor).toReal := by
    have heq : μ donor=volume donor := by
      rw [Measure.restrict_apply' (PParabolic.Analysis.isOpen_euclideanBall _).measurableSet,inter_eq_left.mpr hdonorsub]
    rw [heq]
    have hh := ENNReal.toReal_mono ((measure_mono hdonorsub).trans_lt (lt_top_iff_ne_top.mpr hDf)).ne hdonor
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hδ8.le] using hh
  have hDU : D ×ˢ Ioo S H ⊆ U := by
    intro y hy
    exact hcover ⟨lt_of_lt_of_le hy.1 (by norm_num : (3:ℝ) ≤ 4),hS.trans hy.2.1,hy.2.2⟩
  have humeas : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D S H) := by
    have hh := hu.1.1.mono_measure (Measure.restrict_mono hDU le_rfl)
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hh
  have hEg0 : 0 ≤ ∫ x in D, ‖Ψ x‖^p.val := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (Ψ x)) _
  filter_upwards [hmoments,humeas.prodMk_right,ae_restrict_mem measurableSet_Ioo] with t hmoment hum ht
  let q := t-S
  let M := (L/2)^(2-p.val)*V+Ct*(t-tstar)*(∫ x in D, ‖Ψ x‖^p.val)
  have hq : 0 ≤ q := (sub_pos.mpr ht.1).le
  have hM : 0 < M := add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos (half_pos hL) _) hV)
    (mul_nonneg (mul_nonneg hCt.le (sub_pos.mpr (htstar.2.trans ht.1)).le) hEg0)
  have hNpow : 0 < N^(2-p.val) := Real.rpow_pos_of_pos hN _
  have hinitpow : (L/2)^(2-p.val)=(δ/16)^(2-p.val)*N^(2-p.val) := by
    have heq : L/2=(δ/16)*N := by dsimp only [L]; ring
    rw [heq,Real.mul_rpow (div_pos hδ.1 (by norm_num)).le hN.le]
  have hMbound : M ≤ B*(N^(2-p.val)+q) := by
    have htime : t-tstar ≤ q+S := by dsimp only [q]; linarith only [htstar.1,hS]
    have henergybound := mul_le_mul_of_nonneg_left hEg (mul_nonneg hCt.le (sub_pos.mpr (htstar.2.trans ht.1)).le)
    have htimebound := mul_le_mul_of_nonneg_right htime (mul_nonneg hCt.le hE0)
    dsimp only [M]
    rw [hinitpow]
    dsimp only [B,S]
    have hcoef0 : 0 ≤ (δ/16)^(2-p.val)*V := mul_nonneg (Real.rpow_nonneg (div_pos hδ.1 (by norm_num)).le _) hV.le
    have hce0 : 0 ≤ Ct*E0 := mul_nonneg hCt.le hE0
    nlinarith only [henergybound,htimebound,hcoef0,hce0,hNpow,hq,hS0,
      mul_nonneg hcoef0 hq,mul_nonneg (mul_nonneg hce0 hS0.le) hq]
  have hresult := negative_moment_positive_fraction (μ := μ) (u := fun x => u (x,t)) (ψ := ψ)
    (A := donor) hp hB hm hN hq hM hdonormass hMbound hum hψ.aestronglyMeasurable (fun _ hx => hx.2) hmoment
  have heqset : μ {x | c*N*(1+N^(p.val-2)*q)^(-1/(p.val-2)) < u (x,t)} =
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ c*N*(1+N^(p.val-2)*q)^(-1/(p.val-2)) < u (x,t)} := by
    rw [Measure.restrict_apply' (PParabolic.Analysis.isOpen_euclideanBall _).measurableSet]
    congr 1
    ext x
    exact and_comm
  change ENNReal.ofReal ν*volume D ≤ _
  simpa only [c,ν,μ,V,Measure.restrict_apply_univ,heqset,one_mul] using hresult.2.2


/-- Produce the decaying threshold and its nonlinear weak-test pullback from original data. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_exponential_supersolution_transport {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2 < p.val) :
    ∃ cp : ℝ, 0 < cp ∧ ∀ δ : ℝ, δ ∈ Ioo 0 1 →
    ∃ c c1 ν κ : ℝ, 0 < c ∧ 0 < c1 ∧ ν ∈ Ioo 0 1 ∧ 0 < κ ∧ κ*(p.val-2)=c1 ∧
    let S0 := cp*δ^(p.val+1)
    ∀ N H : ℝ, 0 < N → N^(2-p.val)*S0 < H →
    let S := N^(2-p.val)*S0
    ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U → PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 →
    ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
    let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
    let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
    let b := Θ (H-S)
    let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
    let UV := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 b
    let W := fun z : PParabolic.Space n × ℝ => c⁻¹*V (z.1,c^(2-p.val)*z.2)
    let GW := fun z : PParabolic.Space n × ℝ => c⁻¹ • GV (z.1,c^(2-p.val)*z.2)
    let UW := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (c^(p.val-2)*b)
    0 < b ∧
    (∀ s : ℝ, HasDerivAt q (N^(2-p.val)*Real.exp (κ*(p.val-2)*s)) s ∧ Θ (q s)=s ∧
      N⁻¹*Real.exp (κ*s)*(N^(2-p.val)*Real.exp (κ*(p.val-2)*s)) =
        (N⁻¹*Real.exp (κ*s))^(p.val-1) ∧
      1+c1*N^(p.val-2)*q s=Real.exp (κ*(p.val-2)*s)) ∧
    (∀ t : ℝ, 0 < t → q (Θ t)=t) ∧
    PParabolic.IsWeakSupersolutionWith p UV V GV ∧
    PParabolic.IsWeakSupersolutionWith p UW W GW ∧
    (∀ᵐ z ∂volume.restrict UV, 0 ≤ V z) ∧
    (∀ᵐ z ∂volume.restrict UW, 0 ≤ W z) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule UV,
      ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∀ z, ψ.val z = if S < z.2 then
          N⁻¹*Real.exp (κ*Θ (z.2-S))*φ.val (z.1,Θ (z.2-S)) else 0) ∧
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ) (volume.restrict U) ∧
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ) (volume.restrict UV) ∧
        Integrable (fun z => V z*φ.val z) (volume.restrict UV) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ z ∂volume.restrict UV) =
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z ∂volume.restrict U) +
            κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
        ((∀ z, 0 ≤ φ.val z) → (∀ z, 0 ≤ ψ.val z) ∧
          0 ≤ κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
          κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ≤
            ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ z ∂volume.restrict UV)) ∧
    (∀ᵐ s ∂volume.restrict (Ioo 0 b), ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ c < V (x,s)}) ∧
    (∀ᵐ σ ∂volume.restrict (Ioo 0 (c^(p.val-2)*b)),
      ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,σ)}) := by
  -- Sole residual: the deterministic decay estimate from the separator and
  -- negative-power testing argument, with constants chosen before u,G,N,H.
  have hdecay : ∃ cp : ℝ, 0 < cp ∧ ∀ δ : ℝ, δ ∈ Ioo 0 1 →
      ∃ c c1 ν : ℝ, 0 < c ∧ 0 < c1 ∧ ν ∈ Ioo 0 1 ∧
      let S0 := cp*δ^(p.val+1)
      ∀ N H : ℝ, 0 < N → N^(2-p.val)*S0 < H →
      let S := N^(2-p.val)*S0
      ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U → PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 H ⊆ U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (n := n) 3) u 0 1 →
      ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
      ∀ᵐ t ∂volume.restrict (Ioo S H), ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧
          c*N*(1+c1*N^(p.val-2)*(t-S))^(-1/(p.val-2)) < u (x,t)} := by
    exact Wiener.LocalEnergy.Degenerate.exists_original_decaying_positive_set _hn p _hp
  obtain ⟨cp,hcp,hdecay⟩ := hdecay
  refine ⟨cp,hcp,?_⟩
  intro δ hδ
  obtain ⟨c,c1,ν,hc,hc1,hν,hdecayδ⟩ := hdecay δ hδ
  let κ := c1/(p.val-2)
  have hp2 : 0 < p.val-2 := sub_pos.mpr _hp
  have hκ : 0 < κ := div_pos hc1 hp2
  have hκc1 : κ*(p.val-2) = c1 := div_mul_cancel₀ _ hp2.ne'
  refine ⟨c,c1,ν,κ,hc,hc1,hν,hκ,hκc1,?_⟩
  dsimp only
  intro N H hN hH U hU hUbox u G hu hun hbound hslice hlevel
  let S0 := cp*δ^(p.val+1)
  let S := N^(2-p.val)*S0
  let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
  let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
  let b := Θ (H-S)
  let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
  let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
  let UV := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 b
  let W := fun z : PParabolic.Space n × ℝ => c⁻¹*V (z.1,c^(2-p.val)*z.2)
  let GW := fun z : PParabolic.Space n × ℝ => c⁻¹ • GV (z.1,c^(2-p.val)*z.2)
  let UW := PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (c^(p.val-2)*b)
  have hS : 0 < S := mul_pos (Real.rpow_pos_of_pos hN _)
    (mul_pos hcp (Real.rpow_pos_of_pos hδ.1 _))
  have hSH : S < H := hH
  have hdec := hdecayδ N H hN hH U hU hUbox u G hu hun hbound hslice hlevel
  have hb : 0 < b :=
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_interval_image p.val N κ (H-S) _hp hN hκ (sub_pos.mpr hSH)).1
  have hclock := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p.val N κ _hp hN hκ
  have hV := Wiener.LocalEnergy.Degenerate.exponential_transport_raw_supersolution p N κ S H _hp hN hκ hS hSH hU hUbox u G hu hun
  have hW := Wiener.LocalEnergy.Degenerate.raw_height_time_normalization p c b hc (PParabolic.euclideanBall (n := n) 4) V GV hV.1 hV.2
  have htests := Wiener.LocalEnergy.Degenerate.exists_exponential_transport_weak_balance p N κ S H _hp hN hκ hS hSH hU hUbox u G hu hun
  have hPosV : ∀ᵐ s ∂volume.restrict (Ioo 0 b), ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ c < V (x,s)} := by
    have htime := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_ae_time p.val N κ S H _hp hN hκ hSH _ hdec
    filter_upwards [htime] with s hs
    have hsets : {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧
        c*N*(1+c1*N^(p.val-2)*((S+q s)-S))^(-1/(p.val-2)) < u (x,S+q s)} =
        {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ c < V (x,s)} := by
      ext x
      change (x ∈ PParabolic.euclideanBall 3 ∧
        c*N*(1+c1*N^(p.val-2)*((S+q s)-S))^(-1/(p.val-2)) < u (x,S+q s)) ↔
        (x ∈ PParabolic.euclideanBall 3 ∧ c < N⁻¹*Real.exp (κ*s)*u (x,S+q s))
      rw [add_sub_cancel_left,← hκc1]
      exact and_congr_right fun _ => Wiener.LocalEnergy.Degenerate.exponential_transport_decaying_level_iff
        p.val N κ c _hp hN hκ (u (x,S+q s)) s
    rw [hsets] at hs
    exact hs
  have hPosW : ∀ᵐ σ ∂volume.restrict (Ioo 0 (c^(p.val-2)*b)),
      ENNReal.ofReal ν*volume (PParabolic.euclideanBall (n := n) 3) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,σ)} := by
    have htime := Wiener.LocalEnergy.Degenerate.height_time_normalization_ae p.val c b hc _ hPosV
    filter_upwards [htime] with σ hσ
    have hsets : {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ c < V (x,c^(2-p.val)*σ)} =
        {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 3 ∧ 1 < W (x,σ)} := by
      ext x
      exact and_congr_right fun _ => Wiener.LocalEnergy.Degenerate.exponential_transport_height_level_iff hc
    rw [hsets] at hσ
    exact hσ
  refine ⟨hb,?_,hclock.2,hV.1,hW.1,hV.2,hW.2,htests,hPosV,hPosW⟩
  intro s
  obtain ⟨hder,hleft,hamp,harg⟩ := hclock.1 s
  refine ⟨hder,hleft,hamp,?_⟩
  rw [← hκc1]
  exact harg


end Wiener.LocalEnergy.Degenerate
