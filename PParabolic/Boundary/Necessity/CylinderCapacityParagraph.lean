/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Moser.Cutoff.Spatial
public import PParabolic.Regularity.Moser.Cutoff.Time
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PParabolic.Boundary.Necessity.CylinderCompactPotentialEnergy
public import PParabolic.Boundary.Necessity.CapacityDomainMonotonicityParent
public import PParabolic.Equation.Weak.Trace.ProductTest
public import PParabolic.Regularity.Degenerate.ForcedFlux.BandHolder
public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Regularity.Power.PowerFamily
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
public import PParabolic.Regularity.Upper.Continuous.Degenerate.Exhaustion
public import PParabolic.Equation.Analysis.SmoothApproximation.TemporalL1
public import PParabolic.Analysis.EpsilonYoung
public import PParabolic.Analysis.ConjugateExponent
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.LocalEnergy.Moser Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Necessity

/-- The time buffer can be chosen strictly inside all three source margins. -/
private theorem cylinder_capacity_exists_time_margin (s b t c : ℝ)
    (hs : 0 < s) (hbt : b < t) (htc : t + s < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < s ∧ b < t - δ ∧ t + s + δ < c ∧
      (t + s + δ) - (t - δ) < 3 * s := by
  let δ := min s (min (t - b) (c - (t + s))) / 2
  have hmin : 0 < min s (min (t - b) (c - (t + s))) :=
    lt_min hs (lt_min (by linarith) (by linarith))
  have h₁ := min_le_left s (min (t - b) (c - (t + s)))
  have h₂ := (min_le_right s (min (t - b) (c - (t + s)))).trans
    (min_le_left (t - b) (c - (t + s)))
  have h₃ := (min_le_right s (min (t - b) (c - (t + s)))).trans
    (min_le_right (t - b) (c - (t + s)))
  refine ⟨δ, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [δ] <;> linarith


/-- A smooth spatial cutoff, uniformly controlled at every radius. -/
private theorem cylinder_capacity_spatial_cutoff (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R →
      ∃ η : PParabolic.Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ PParabolic.euclideanBall (2 * R) ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall (5 * R / 4), η x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ C / R) := by
  obtain ⟨K,hK,hKderiv⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  refine ⟨16 * K + 1, by positivity, ?_⟩
  intro R hR
  let r : ℝ := 5 * R / 4
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hrR : r < 2 * R := by dsimp [r]; linarith
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r (2 * R), PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n _ _,
    PParabolic.Regularity.Internal.LocalEnergy.Moser.hasCompactSupport_spatialCutoff hr hrR, PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset hr hrR,
    PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds _ _, ?_, ?_⟩
  · intro x hx
    apply PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_one hr hrR
    exact le_of_lt hx
  · intro x
    have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_smoothSpatialGradient_spatialCutoff_le hK hKderiv hr hrR x
    have heq : 8 * K / (2 * R - r) = (32 / 3) * K / R := by
      dsimp [r]
      field_simp
      ring
    rw [heq] at h
    apply h.trans
    apply (div_le_div_iff_of_pos_right hR).2
    nlinarith only [hK]


private theorem ramp_deriv_support (a b : ℝ) (hab : a < b) :
    tsupport (deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b)) ⊆ Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra h
  have ht0 : deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) t = 0 := by
    rcases not_and_or.mp h with hl | hr
    · have he : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds (show t < a by linarith)] with u hu
        change u < a at hu
        exact PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero hab (by linarith)
      rw [he.deriv_eq, deriv_const]
    · have he : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b =ᶠ[nhds t] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show b < t by linarith)] with u hu
        change b < u at hu
        exact PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hab (by linarith)
      rw [he.deriv_eq, deriv_const]
  exact ht ht0

private theorem ramp_deriv_l1 (K a b : ℝ)
    (hKd : ∀ x, |deriv Real.smoothTransition x| ≤ K) (hab : a < b) :
    Integrable (fun t => |deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) t|) ∧
    (∫ t, |deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) t|) ≤ 2*K := by
  have hc : HasCompactSupport (deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (ramp_deriv_support a b hab)
  have hi : Integrable (fun t => |deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) t|) :=
    (((PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff a b).continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hc).abs
  have hz (t : ℝ) (ht : t ∉ Icc a b) : |deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) t| = 0 := by
    have hne : t ∉ tsupport (deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b)) := fun h => ht (ramp_deriv_support a b hab h)
    have : deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) t = 0 := image_eq_zero_of_notMem_tsupport hne
    simp only [this, abs_zero]
  have hconst : IntegrableOn (fun _ : ℝ => 2*K/(b-a)) (Icc a b) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  have hb := integral_mono_ae hi.restrict hconst (ae_of_all _ (PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_deriv_bottomCutoff_le hab hKd))
  have he : (∫ _t in Icc a b, 2*K/(b-a)) = 2*K := by
    simp only [integral_const, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
  refine ⟨hi, ?_⟩
  calc
    _ = ∫ t in Icc a b, |deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) t| :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ _t in Icc a b, 2*K/(b-a) := hb
    _ = 2*K := he

/-- A time cutoff whose total variation is independent of the margins. -/
private theorem cylinder_capacity_time_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ t s δ : ℝ, 0 < δ → δ < s →
      ∃ ζ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ Ioo (t-δ) (t+s+δ) ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        (∀ x ∈ Ioo (t-δ/4) (t+s+δ/4), ζ x = 1) ∧
        Integrable (fun x => |deriv ζ x|) ∧
        (∫ x, |deriv ζ x|) ≤ C := by
  obtain ⟨K,hK,hKd⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  refine ⟨4*K+1, by positivity, ?_⟩
  intro t s δ hδ hδs
  let a := t-3*δ/4
  let b := t-δ/4
  let c := t+s+δ/4
  let d := t+s+3*δ/4
  have hab : a < b := by dsimp [a,b]; linarith
  have hcd : c < d := by dsimp [c,d]; linarith
  let L := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b
  let U := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff c d
  let ζ : ℝ → ℝ := fun x => L x * (1-U x)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L := PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff _ _
  have hU : ContDiff ℝ (⊤ : ℕ∞) U := PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff _ _
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := hL.mul (contDiff_const.sub hU)
  have hsupport : Function.support ζ ⊆ Icc a d := by
    intro x hx
    have hn : ζ x ≠ 0 := hx
    by_contra hout
    rcases not_and_or.mp hout with hleft | hright
    · have hz : L x = 0 := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero hab (by linarith)
      simp [ζ,hz] at hn
    · have hz : U x = 1 := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hcd (by linarith)
      simp [ζ,hz] at hn
  have hts : tsupport ζ ⊆ Icc a d := isClosed_Icc.closure_subset_iff.mpr hsupport
  have hc : HasCompactSupport ζ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupport
  have hbnd (x : ℝ) : 0 ≤ ζ x ∧ ζ x ≤ 1 := by
    have hl := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds a b x
    have hu := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds c d x
    dsimp [ζ,L,U]
    constructor
    · exact mul_nonneg hl.1 (sub_nonneg.mpr hu.2)
    · nlinarith [mul_nonneg hl.1 (sub_nonneg.mpr hu.2)]
  have hp (x : ℝ) (hx : x ∈ Ioo (t-δ/4) (t+s+δ/4)) : ζ x = 1 := by
    have hl : L x = 1 := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hab (by dsimp [b]; linarith [hx.1])
    have hu : U x = 0 := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero hcd (by dsimp [c,d]; linarith [hx.2])
    simp [ζ,hl,hu]
  have hd (x : ℝ) : deriv ζ x = deriv L x * (1-U x) - L x * deriv U x := by
    change deriv (L * (fun x => 1-U x)) x = _
    rw [deriv_mul (hL.differentiable (by norm_num) x) ((hU.differentiable (by norm_num) x).const_sub 1), deriv_const_sub]
    ring
  have hpoint (x : ℝ) : |deriv ζ x| ≤ |deriv L x| + |deriv U x| := by
    rw [hd]
    have hl := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds a b x
    have hu := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds c d x
    have hla : |L x| ≤ 1 := by rw [abs_of_nonneg hl.1]; exact hl.2
    have hua : |1-U x| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1]
    calc
      _ ≤ |deriv L x| * |1-U x| + |L x| * |deriv U x| := by
        simpa only [sub_zero, zero_sub, abs_neg, abs_mul] using (abs_sub_le (deriv L x * (1-U x)) (0:ℝ) (L x * deriv U x))
      _ ≤ |deriv L x| + |deriv U x| := by
        nlinarith [mul_le_mul_of_nonneg_left hua (abs_nonneg (deriv L x)),
          mul_le_mul_of_nonneg_right hla (abs_nonneg (deriv U x))]
  have hiζ : Integrable (fun x => |deriv ζ x|) :=
    ((hζ.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hc.deriv).abs
  have hli := ramp_deriv_l1 K a b hKd hab
  have hui := ramp_deriv_l1 K c d hKd hcd
  have he := integral_mono_ae hiζ (hli.1.add hui.1) (ae_of_all _ hpoint)
  have hsum : (∫ x, (|deriv L x| + |deriv U x|)) =
      (∫ x, |deriv L x|) + (∫ x, |deriv U x|) := integral_add hli.1 hui.1
  refine ⟨ζ,hζ,hc,?_,hbnd,hp,hiζ,?_⟩
  · intro x hx
    have hh := hts hx
    dsimp [a,d] at hh
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  · change (∫ x, |deriv ζ x|) ≤ (∫ x, |deriv L x| + |deriv U x|) at he
    rw [hsum] at he
    linarith [hli.2,hui.2]


/-- The spatial and temporal cutoffs and the source margins, with constants
chosen before the radius and the time interval. -/
private theorem cylinder_capacity_cutoffs (n : ℕ) :
    ∃ Cs Ct : ℝ, 0 < Cs ∧ 0 < Ct ∧
      ∀ R s b t c : ℝ, 0 < R → 0 < s → b < t → t+s < c →
      ∃ (δ : ℝ) (η : PParabolic.Space n → ℝ) (ζ : ℝ → ℝ),
        0 < δ ∧ δ < s ∧ b < t-δ ∧ t+s+δ < c ∧
        (t+s+δ)-(t-δ) < 3*s ∧
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ PParabolic.euclideanBall (2*R) ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall (5*R/4), η x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ Cs/R) ∧
        ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ Ioo (t-δ) (t+s+δ) ∧
        (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        (∀ x ∈ Ioo (t-δ/4) (t+s+δ/4), ζ x = 1) ∧
        Integrable (fun x => |deriv ζ x|) ∧ (∫ x, |deriv ζ x|) ≤ Ct := by
  obtain ⟨Cs,hCs,hsp⟩ := cylinder_capacity_spatial_cutoff n
  obtain ⟨Ct,hCt,htime⟩ := cylinder_capacity_time_cutoff
  refine ⟨Cs,Ct,hCs,hCt,?_⟩
  intro R s b t c hR hs hbt htc
  obtain ⟨δ,hδ,hδs,hb,hc,hlen⟩ := cylinder_capacity_exists_time_margin s b t c hs hbt htc
  obtain ⟨η,hη,hηc,hηs,hηb,hηone,hηgrad⟩ := hsp R hR
  obtain ⟨ζ,hζ,hζc,hζs,hζb,hζone,hζi,hζl⟩ := htime t s δ hδ hδs
  exact ⟨δ,η,ζ,hδ,hδs,hb,hc,hlen,hη,hηc,hηs,hηb,hηone,hηgrad,
    hζ,hζc,hζs,hζb,hζone,hζi,hζl⟩


/-- The Riesz mass identity for a test equal to one on the source cylinder,
with the gradient and measure of the actual compact potential. -/
private theorem cylinder_capacity_riesz_test {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (R s a b t c : ℝ)
    (hR : 0 < R) (hs : 0 < s) (ha : 0 < a) (hbt : b < t) (htc : t+s < c) :
    ∃ d : PParabolic.CapacityDatum n,
      d.radius = 2*R ∧ d.bottom = b ∧ d.top = c ∧ d.height = a ∧
      d.compactSet = {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc t (t+s) ∧
      let Ω := PParabolic.Capacity.continuation d
      let P : PParabolic.Space n × ℝ → ℝ := fun z =>
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
      let M := (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal
      ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
        PParabolic.IsWeakSupersolutionWith p Ω P H ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧ μ univ < ⊤ ∧
        μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
        (∀ z ∈ Ω, 0 ≤ P z ∧ P z ≤ a) ∧
        Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict Ω) ∧
        (∫ z in Ω, ‖H z‖ ^ p.val) ≤ a * M ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω, (∀ z ∈ d.compactSet, φ.val z = 1) →
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = M := by
  obtain ⟨d,hdR,hdb,hdc,hda,hdK,hbundle⟩ :=
    PParabolic.Boundary.Internal.Necessity.cylinder_compact_potential_energy_paragraph hn p hp R s a b t c hR hs ha hbt htc
  obtain ⟨S,ψ,U,G,ν,H,μ,r,T₀,hr,hrR,hbT,hS,hSbox,hbundle⟩ := hbundle
  obtain ⟨hψ,hanti,hnear,hU,hraw,hν,hlim,hweak,hmass,hH,hμloc,hμreg,hμrep,hμsupp,
    hbundle⟩ := hbundle
  obtain ⟨hμK,hμfin,hμcap,hP,hHi,hHE,hfub,hpen⟩ := hbundle
  refine ⟨d,hdR,hdb,hdc,hda,hdK,H,μ,hH,hμloc,hμreg,hμfin,hμsupp,hP,hHi,hHE,?_⟩
  intro φ hφ
  refine ⟨(hμrep φ).1, ?_⟩
  rw [(hμrep φ).2]
  let : Measure.Regular μ := hμreg
  have heq : (fun z : PParabolic.Capacity.continuation d => φ.val z.val) =ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [μ.support_mem_ae_of_regular] with z hz
    exact hφ z.val (hμsupp hz)
  rw [integral_congr_ae heq]
  simp only [integral_const, measureReal_def, smul_eq_mul, mul_one, hμK, hμcap]

/-- The source cutoffs produce a test for the actual compact-potential Riesz measure. -/
private theorem cylinder_capacity_product_test {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Cs Ct : ℝ, 0 < Cs ∧ 0 < Ct ∧
    ∀ R s a b t c : ℝ, 0 < R → 0 < s → 0 < a → b < t → t+s < c →
    ∃ (d : PParabolic.CapacityDatum n) (δ : ℝ) (η : PParabolic.Space n → ℝ) (ζ : ℝ → ℝ),
      d.radius = 2*R ∧ d.bottom = b ∧ d.top = c ∧ d.height = a ∧
      d.compactSet = {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc t (t+s) ∧
      0 < δ ∧ δ < s ∧ b < t-δ ∧ t+s+δ < c ∧
      (t+s+δ)-(t-δ) < 3*s ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ PParabolic.euclideanBall (2*R) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ PParabolic.euclideanBall (5*R/4), η x = 1) ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ Cs/R) ∧
      ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ Ioo (t-δ) (t+s+δ) ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x ∈ Ioo (t-δ/4) (t+s+δ/4), ζ x = 1) ∧
      Integrable (fun x => |deriv ζ x|) ∧ (∫ x, |deriv ζ x|) ≤ Ct ∧
      let Ω := PParabolic.Capacity.continuation d
      let P : PParabolic.Space n × ℝ → ℝ := fun z =>
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
      let M := (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p Ω P H ∧
        (∀ z ∈ Ω, 0 ≤ P z ∧ P z ≤ a) ∧
        Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict Ω) ∧
        (∫ z in Ω, ‖H z‖ ^ p.val) ≤ a*M ∧
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η ζ)) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η ζ) z) = M ∧
        (∫ z in Ω, -P z * η z.1 * deriv ζ z.2 +
          inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) * ζ z.2) = M := by
  obtain ⟨Cs,Ct,hCs,hCt,hcut⟩ := cylinder_capacity_cutoffs n
  refine ⟨Cs,Ct,hCs,hCt,?_⟩
  intro R s a b t c hR hs ha hbt htc
  obtain ⟨δ,η,ζ,hδ,hδs,hb,hc,hlen,hη,hηc,hηs,hηb,hηone,hηgrad,
    hζ,hζc,hζs,hζb,hζone,hζi,hζl⟩ := hcut R s b t c hR hs hbt htc
  obtain ⟨d,hdR,hdb,hdc,hda,hdK,H,μ,hrawP,hμloc,hμreg,hμfin,hμsupp,hP,hHi,hHE,hrep⟩ :=
    cylinder_capacity_riesz_test hn p hp R s a b t c hR hs ha hbt htc
  let Ω := PParabolic.Capacity.continuation d
  let φ : PParabolic.Analysis.smoothTestSubmodule Ω := ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η ζ,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hη hζ, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hηc hζc, by
      intro z hz
      have hz' := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hz
      have hx := hηs hz'.1
      have ht := hζs hz'.2
      change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
      rw [hdR,hdb]
      exact ⟨hx, by linarith [ht.1]⟩⟩
  have hone : ∀ z ∈ d.compactSet, φ.val z = 1 := by
    intro z hz
    rw [hdK] at hz
    have hx : z.1 ∈ PParabolic.euclideanBall (5*R/4) := by
      change PParabolic.spatialLength z.1 < 5*R/4
      have hxR : PParabolic.spatialLength z.1 ≤ R := hz.1
      linarith
    have ht : z.2 ∈ Ioo (t-δ/4) (t+s+δ/4) := by
      constructor
      · linarith [hz.2.1]
      · linarith [hz.2.2]
    change η z.1 * ζ z.2 = 1
    rw [hηone _ hx,hζone _ ht]
    norm_num
  have hh := hrep φ hone
  refine ⟨d,δ,η,ζ,hdR,hdb,hdc,hda,hdK,hδ,hδs,hb,hc,hlen,
    hη,hηc,hηs,hηb,hηone,hηgrad,hζ,hζc,hζs,hζb,hζone,hζi,hζl,H,hrawP,hP,hHi,hHE,?_⟩
  refine ⟨hh.1,hh.2,?_⟩
  have hform (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) z).toReal) H (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η ζ) z =
      -(PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal *
        η z.1 * deriv ζ z.2 + inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) * ζ z.2 := by
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hζ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hη hζ, inner_smul_right]
    ring
  calc
    _ = ∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle d) z).toReal) H (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest η ζ) z := by
        apply integral_congr_ae
        filter_upwards with z
        exact (hform z).symm
    _ = _ := hh.2


/-- Hölder control of a bounded test gradient on a finite-measure band. -/
private theorem cylinder_capacity_flux_holder {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (G V : α → PParabolic.HilbertVec n) (hG : AEStronglyMeasurable G μ)
    (hV : AEStronglyMeasurable V μ)
    (hE : Integrable (fun z => ‖G z‖^p.val) μ)
    (K : ℝ) (hK : 0 ≤ K) (hVbound : ∀ z, ‖V z‖ ≤ K) :
    Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z)) μ ∧
    |∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z) ∂μ| ≤
      K*(∫ z, ‖G z‖^p.val ∂μ)^((p.val-1)/p.val)*(μ.real Set.univ)^(1/p.val) := by
  obtain ⟨hi,hh⟩ := PParabolic.Regularity.Internal.Necessity.integral_gradient_flux_le_energy_measure μ p G hE
  have hm : AEStronglyMeasurable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z)) μ :=
    ((PParabolic.Equation.Internal.continuous_pFlux p).comp_aestronglyMeasurable hG).inner hV
  have hb (z : α) : ‖inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z)‖ ≤ K*‖G z‖^(p.val-1) := by
    calc
      _ ≤ ‖PParabolic.Equation.pFlux p (G z)‖ * ‖V z‖ := norm_inner_le_norm _ _
      _ ≤ ‖G z‖^(p.val-1)*K := by
        rw [PParabolic.Equation.Internal.norm_pFlux]
        exact mul_le_mul_of_nonneg_left (hVbound z) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by ring
  have hp : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z)) μ :=
    (hi.const_mul K).mono' hm (ae_of_all μ hb)
  refine ⟨hp,?_⟩
  calc
    _ ≤ ∫ z, ‖inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z)‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z))
    _ ≤ ∫ z, K*‖G z‖^(p.val-1) ∂μ :=
      integral_mono_ae hp.norm (hi.const_mul K) (ae_of_all μ hb)
    _ = K * ∫ z, ‖G z‖^(p.val-1) ∂μ := integral_const_mul _ _
    _ ≤ K*((∫ z, ‖G z‖^p.val ∂μ)^((p.val-1)/p.val)*(μ.real Set.univ)^(1/p.val)) :=
      mul_le_mul_of_nonneg_left hh hK
    _ = _ := by ring


/-- Volume of the cutoff band is at most a dimensional constant times s R^n. -/
private theorem cylinder_capacity_cutoff_band_volume (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R s t δ : ℝ, 0 < R → 0 < δ → δ < s →
      (volume (PParabolic.euclideanBall (n := n) (2*R) ×ˢ Ioo (t-δ) (t+s+δ))).toReal ≤ C*s*R^n := by
  let V := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let C := 3*(2:ℝ)^n*V+1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro R s t δ hR hδ hδs
  have hlen : 0 ≤ (t+s+δ)-(t-δ) := by linarith
  have hs : 0 < s := hδ.trans hδs
  have hv : (volume (PParabolic.euclideanBall (n := n) (2*R))).toReal = (2*R)^n*V := by
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal
      (0 : PParabolic.Space n) (show 0 < 2*R by linarith)
    simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero,V] using hh
  have he : (volume (PParabolic.euclideanBall (n := n) (2*R) ×ˢ Ioo (t-δ) (t+s+δ))).toReal =
      ((2*R)^n*V)*((t+s+δ)-(t-δ)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, hv,
      Real.volume_Ioo, ENNReal.toReal_ofReal hlen]
  rw [he]
  dsimp [C]
  have hrn : 0 ≤ R^n := pow_nonneg hR.le _
  have htwo : 0 ≤ (2:ℝ)^n := by positivity
  rw [mul_pow]
  nlinarith [mul_nonneg htwo hV, mul_nonneg (mul_nonneg htwo hV) hrn,
    mul_nonneg hs.le hrn]

/-- Flux Hölder estimate on the actual source-sized cutoff band. -/
private theorem cylinder_capacity_band_flux (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : PParabolic.Exponent) (R s t δ K : ℝ),
      0 < R → 0 < δ → δ < s → 0 ≤ K →
      let B := PParabolic.euclideanBall (n := n) (2*R) ×ˢ Ioo (t-δ) (t+s+δ)
      let μ := volume.restrict B
      ∀ G V : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        AEStronglyMeasurable G μ → AEStronglyMeasurable V μ →
        Integrable (fun z => ‖G z‖^p.val) μ → (∀ z, ‖V z‖ ≤ K/R) →
        |∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z) ∂μ| ≤
          (K/R)*(∫ z, ‖G z‖^p.val ∂μ)^((p.val-1)/p.val)*(C*s*R^n)^(1/p.val) := by
  obtain ⟨C,hC,hvol⟩ := cylinder_capacity_cutoff_band_volume n
  refine ⟨C,hC,?_⟩
  intro p R s t δ K hR hδ hδs hK
  dsimp only
  let B := PParabolic.euclideanBall (n := n) (2*R) ×ˢ Ioo (t-δ) (t+s+δ)
  let μ := volume.restrict B
  have hB : volume B < ⊤ := by
    dsimp [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (PParabolic.Analysis.isBounded_euclideanBall (n := n) (2*R)).measure_lt_top
      measure_Ioo_lt_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hB.ne
  intro G V hG hV hE hVb
  have hh := cylinder_capacity_flux_holder μ p G V hG hV hE (K/R)
    (div_nonneg hK hR.le) hVb
  have hμ : μ.real Set.univ ≤ C*s*R^n := by
    rw [Measure.real, Measure.restrict_apply_univ]
    exact hvol R s t δ hR hδ hδs
  have hpow : (μ.real Set.univ)^(1/p.val) ≤ (C*s*R^n)^(1/p.val) :=
    Real.rpow_le_rpow (show 0 ≤ μ.real Set.univ from ENNReal.toReal_nonneg) hμ
      (one_div_nonneg.mpr p.pos.le)
  have hfac : 0 ≤ (K/R)*(∫ z, ‖G z‖^p.val ∂μ)^((p.val-1)/p.val) :=
    mul_nonneg (div_nonneg hK hR.le) (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _)
  exact hh.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hpow hfac])

/-- The band estimate applies to the actual separated smooth test. -/
private theorem cylinder_capacity_flux_estimate (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : PParabolic.Exponent) (R s t δ b K : ℝ),
      0 < R → 0 < δ → δ < s → b < t-δ → 0 ≤ K →
      let U := PParabolic.euclideanBall (n := n) (2*R) ×ˢ Ioi b
      ∀ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (η : PParabolic.Space n → ℝ) (ζ : ℝ → ℝ),
      AEStronglyMeasurable G (volume.restrict U) →
      Integrable (fun z => ‖G z‖^p.val) (volume.restrict U) →
      ContDiff ℝ (⊤ : ℕ∞) η → tsupport η ⊆ PParabolic.euclideanBall (2*R) →
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ K/R) →
      ContDiff ℝ (⊤ : ℕ∞) ζ → tsupport ζ ⊆ Ioo (t-δ) (t+s+δ) →
      (∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1) →
      |∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (G z)) (ζ z.2 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)| ≤
        (K/R)*(∫ z in U, ‖G z‖^p.val)^((p.val-1)/p.val)*(C*s*R^n)^(1/p.val) := by
  obtain ⟨C,hC,hband⟩ := cylinder_capacity_band_flux n
  refine ⟨C,hC,?_⟩
  intro p R s t δ b K hR hδ hδs hb hK
  dsimp only
  let U := PParabolic.euclideanBall (n := n) (2*R) ×ˢ Ioi b
  let B := PParabolic.euclideanBall (n := n) (2*R) ×ˢ Ioo (t-δ) (t+s+δ)
  have hBU : B ⊆ U := by
    intro z hz
    exact ⟨hz.1,hb.trans hz.2.1⟩
  have hμ : volume.restrict B ≤ volume.restrict U := Measure.restrict_mono hBU le_rfl
  intro G η ζ hG hE hη hηs hηgrad hζ hζs hζb
  let V : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ζ z.2 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1
  have hV : Continuous V := (hζ.continuous.comp continuous_snd).smul
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hη.of_le (by norm_num))).comp continuous_fst)
  have hVbound (z : PParabolic.Space n × ℝ) : ‖V z‖ ≤ K/R := by
    rw [show V z = ζ z.2 • PParabolic.FunctionSpaces.smoothSpatialGradient η z.1 from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hζb _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hζb _).2).trans (hηgrad _)
  have hh := hband p R s t δ K hR hδ hδs hK G V
    (hG.mono_measure hμ) hV.aestronglyMeasurable (hE.mono_measure hμ) hVbound
  have hzero (z : PParabolic.Space n × ℝ) (hz : z ∉ B) : inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z) = 0 := by
    have hh' : z.1 ∉ PParabolic.euclideanBall (n := n) (2*R) ∨ z.2 ∉ Ioo (t-δ) (t+s+δ) :=
      not_and_or.mp hz
    rcases hh' with hx | ht
    · have hg : PParabolic.FunctionSpaces.smoothSpatialGradient η z.1 = 0 := image_eq_zero_of_notMem_tsupport
        (fun hm => hx (hηs (PParabolic.Regularity.Internal.LocalEnergy.Power.tsupport_smoothSpatialGradient_subset η hm)))
      simp [V,hg]
    · have hzeroζ : ζ z.2 = 0 := image_eq_zero_of_notMem_tsupport (fun hm => ht (hζs hm))
      simp [V,hzeroζ]
  have hzeroU (z : PParabolic.Space n × ℝ) (hz : z ∉ U) : inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z) = 0 :=
    hzero z (fun h => hz (hBU h))
  have heq : (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z)) =
      ∫ z in B, inner ℝ (PParabolic.Equation.pFlux p (G z)) (V z) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have henergy : (∫ z in B, ‖G z‖^p.val) ≤ ∫ z in U, ‖G z‖^p.val :=
    integral_mono_measure hμ (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _) hE
  have halpha : 0 ≤ (p.val-1)/p.val := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
  have hpowers := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    henergy halpha
  have hfac : 0 ≤ K/R := div_nonneg hK hR.le
  have hs : 0 < s := hδ.trans hδs
  have hright : 0 ≤ (C*s*R^n)^(1/p.val) := Real.rpow_nonneg (by positivity) _
  rw [heq]
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowers hfac) hright)


/-- The time derivative term uses its L1 bound, independent of the margins. -/
private theorem cylinder_capacity_temporal_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure ℝ) [SFinite ν]
    (P : α × ℝ → ℝ) (η : α → ℝ) (k : ℝ → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hP : AEStronglyMeasurable P (μ.prod ν))
    (hPb : ∀ᵐ z ∂μ.prod ν, |P z| ≤ a)
    (hη : AEStronglyMeasurable η μ) (hηb : ∀ x, |η x| ≤ 1)
    (hk : Integrable k ν) :
    Integrable (fun z => P z * η z.1 * k z.2) (μ.prod ν) ∧
      |∫ z, P z * η z.1 * k z.2 ∂μ.prod ν| ≤
        a * μ.real Set.univ * ∫ t, |k t| ∂ν := by
  have hd : Integrable (fun z : α × ℝ => a * |k z.2|) (μ.prod ν) := by
    have h := (integrable_const a : Integrable (fun _ : α => a) μ).mul_prod hk.abs
    simpa only [Pi.mul_apply] using h
  have hm : AEStronglyMeasurable (fun z => P z * η z.1 * k z.2) (μ.prod ν) :=
    (hP.mul hη.comp_fst).mul hk.aestronglyMeasurable.comp_snd
  have hb : ∀ᵐ z ∂μ.prod ν, ‖P z * η z.1 * k z.2‖ ≤ a * |k z.2| := by
    filter_upwards [hPb] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h₁ : |P z| * |η z.1| ≤ a := by
      calc
        _ ≤ a * 1 := mul_le_mul hz (hηb _) (abs_nonneg _) ha
        _ = a := mul_one _
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  have hi : Integrable (fun z => P z * η z.1 * k z.2) (μ.prod ν) := hd.mono' hm hb
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ z, ‖P z * η z.1 * k z.2‖ ∂μ.prod ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => P z * η z.1 * k z.2)
    _ ≤ ∫ z : α × ℝ, a * |k z.2| ∂μ.prod ν := integral_mono_ae hi.norm hd hb
    _ = (∫ _x, a ∂μ) * ∫ t, |k t| ∂ν := integral_prod_mul (fun _ : α => a) (fun t : ℝ => |k t|)
    _ = _ := by simp only [integral_const, Measure.real, smul_eq_mul]; ring

/-- The temporal term on the actual continuation cylinder has size a R^n. -/
private theorem cylinder_capacity_time_estimate (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R a b t δ Ct : ℝ), 0 < R → 0 ≤ a →
      0 < δ → b < t-δ → 0 ≤ Ct →
      let U := PParabolic.euclideanBall (n := n) (2*R) ×ˢ Set.Ioi b
      ∀ (P : PParabolic.Space n × ℝ → ℝ) (η : PParabolic.Space n → ℝ) (ζ : ℝ → ℝ),
      AEStronglyMeasurable P (volume.restrict U) →
      (∀ z ∈ U, 0 ≤ P z ∧ P z ≤ a) →
      Continuous η → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      ContDiff ℝ (⊤ : ℕ∞) ζ → tsupport ζ ⊆ Set.Ioi (t-δ) →
      Integrable (fun x => |deriv ζ x|) → (∫ x, |deriv ζ x|) ≤ Ct →
      Integrable (fun z => P z * η z.1 * deriv ζ z.2) (volume.restrict U) ∧
      |∫ z in U, P z * η z.1 * deriv ζ z.2| ≤ C*a*R^n*Ct := by
  let V := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let C := (2:ℝ)^n*V+1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro R a b t δ Ct hR ha hδ hb hCt
  dsimp only
  let D := PParabolic.euclideanBall (n := n) (2*R)
  let U := D ×ˢ Set.Ioi b
  let μ := volume.restrict D
  let ν := volume.restrict (Set.Ioi b)
  have hmeq : μ.prod ν = volume.restrict U := by
    dsimp [μ,ν,U]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (2*R)).measure_lt_top.ne
  intro P η ζ hP hPb hη hηb hζ hζs hζi hζl
  have hP' : AEStronglyMeasurable P (μ.prod ν) := by rw [hmeq]; exact hP
  have hPb' : ∀ᵐ z ∂μ.prod ν, |P z| ≤ a := by
    rw [hmeq]
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall (2*R)).prod isOpen_Ioi).measurableSet] with z hz
    rw [abs_of_nonneg (hPb z hz).1]
    exact (hPb z hz).2
  have hηb' (x : PParabolic.Space n) : |η x| ≤ 1 := by rw [abs_of_nonneg (hηb x).1]; exact (hηb x).2
  have hk : Integrable (deriv ζ) ν := by
    have hi : Integrable (deriv ζ) := hζi.mono'
      (hζ.continuous_deriv (by norm_num)).aestronglyMeasurable
      (ae_of_all _ (fun x => by simp only [Real.norm_eq_abs, le_refl]))
    exact hi.restrict
  have hcut := cylinder_capacity_temporal_integral μ ν P η (deriv ζ) a ha hP' hPb'
    hη.aestronglyMeasurable hηb' hk
  have hz (x : ℝ) (hx : x ∉ Set.Ioi b) : |deriv ζ x| = 0 := by
    have hnot : x ∉ tsupport ζ := fun h => hx (hb.trans (hζs h))
    rw [← fderiv_apply_one_eq_deriv, fderiv_of_notMem_tsupport ℝ hnot, zero_apply, abs_zero]
  have ht : (∫ x, |deriv ζ x| ∂ν) ≤ Ct := by
    dsimp [ν]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact hζl
  have hv : μ.real Set.univ = (2*R)^n*V := by
    dsimp [μ,D,Measure.real]
    rw [Measure.restrict_apply_univ]
    have hh := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal
      (0 : PParabolic.Space n) (show 0 < 2*R by linarith)
    simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero,V] using hh
  have hvbound : μ.real Set.univ ≤ C*R^n := by
    rw [hv,mul_pow]
    dsimp [C]
    have hh : 0 ≤ R^n := pow_nonneg hR.le _
    nlinarith
  have ht0 : 0 ≤ (∫ x, |deriv ζ x| ∂ν) := integral_nonneg (fun _ => abs_nonneg _)
  have hv0 : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  rw [hmeq] at hcut
  refine ⟨hcut.1, ?_⟩
  apply hcut.2.trans
  have hprod : μ.real Set.univ * (∫ x, |deriv ζ x| ∂ν) ≤ (C*R^n)*Ct :=
    mul_le_mul hvbound ht ht0 (by dsimp [C]; positivity)
  have hh := mul_le_mul_of_nonneg_left hprod ha
  nlinarith only [hh]


/-- The finite-band Hölder factor has the source radius power. -/
private theorem cylinder_capacity_flux_scaling (n : ℕ) (p : PParabolic.Exponent)
    (R s C K : ℝ) (hR : 0 < R) (hs : 0 ≤ s) (hC : 0 ≤ C) :
    (K/R)*(C*s*R^n)^(1/p.val) =
      (K*C^(1/p.val))*(s*R^((n:ℝ)-p.val))^(1/p.val) := by
  have hp : 0 < p.val := p.pos
  have hpow : (R^p.val)^(1/p.val) = R := by
    rw [← Real.rpow_mul hR.le]
    have he : p.val*(1/p.val)=1 := by field_simp
    rw [he,Real.rpow_one]
  have hRform : R^((n:ℝ)-p.val) = R^n / R^p.val := by
    rw [Real.rpow_sub hR, Real.rpow_natCast]
  rw [hRform, Real.mul_rpow (mul_nonneg hC hs) (pow_nonneg hR.le _),
    Real.mul_rpow hC hs, Real.mul_rpow hs (div_nonneg (pow_nonneg hR.le _) (Real.rpow_nonneg hR.le _)),
    Real.div_rpow (pow_nonneg hR.le _) (Real.rpow_nonneg hR.le _), hpow]
  field_simp


/-- Absorption of the cylinder flux term with a fixed half-mass coefficient. -/
private theorem cylinder_capacity_young (p : PParabolic.Exponent) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ a M X : ℝ, 0 ≤ a → 0 ≤ M → 0 ≤ X →
      C₀ * (a*M)^((p.val-1)/p.val) * X^(1/p.val) ≤
        M/2 + C*a^(p.val-1)*X := by
  let q := p.conjugate
  let α := (p.val-1)/p.val
  let ε := 1/(2*C₀)
  let B := (q*ε)^(-p.val/q)/p.val
  have hp : 0 < p.val := p.pos
  have hq : 0 < q := p.real_holder_conjugate.symm.pos
  have he : 0 < ε := by dsimp [ε]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C₀*B, mul_pos hC₀ hB, ?_⟩
  intro a M X ha hM hX
  have hαq : α*q = 1 := by
    dsimp [α,q,PParabolic.Exponent.conjugate]
    field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
  have hαp : α*p.val = p.val-1 := by
    dsimp [α]
    field_simp
  have h1p : (1/p.val)*p.val = 1 := by field_simp
  have hMr : (M^α)^q = M := by
    rw [← Real.rpow_mul hM,hαq,Real.rpow_one]
  have hbr : (a^α * X^(1/p.val))^p.val = a^(p.val-1)*X := by
    rw [Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hX _),
      ← Real.rpow_mul ha, ← Real.rpow_mul hX, hαp, h1p, Real.rpow_one]
  have hy := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power q p.val ε (M^α) (a^α * X^(1/p.val))
    p.real_holder_conjugate.symm he (Real.rpow_nonneg hM _) (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hX _))
  rw [hMr,hbr] at hy
  have hmul := mul_le_mul_of_nonneg_left hy hC₀.le
  have hconst : C₀ * ε = 1/2 := by dsimp [ε]; field_simp
  calc
    _ = C₀ * (M^α * (a^α * X^(1/p.val))) := by
      rw [Real.mul_rpow ha hM]
      dsimp [α]
      ring
    _ ≤ C₀ * (ε*M + B*(a^(p.val-1)*X)) := hmul
    _ = (C₀*ε)*M + (C₀*B)*a^(p.val-1)*X := by ring
    _ = _ := by rw [hconst]; ring

/-- Absorb the half-mass after the source flux estimate. -/
private theorem cylinder_capacity_absorb (p : PParabolic.Exponent) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ A a M X : ℝ, 0 ≤ A → 0 ≤ a → 0 ≤ M → 0 ≤ X →
      M ≤ C₀*A + C₀*(a*M)^((p.val-1)/p.val)*X^(1/p.val) →
      M ≤ C*(A + a^(p.val-1)*X) := by
  obtain ⟨C₁,hC₁,hyoung⟩ := cylinder_capacity_young p C₀ hC₀
  let C := 2*(C₀+C₁)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro A a M X hA ha hM hX hmain
  have hy := hyoung a M X ha hM hX
  have hB : 0 ≤ a^(p.val-1)*X := mul_nonneg (Real.rpow_nonneg ha _) hX
  dsimp [C]
  nlinarith [mul_nonneg hC₀.le hB, mul_nonneg hC₁.le hA]

/-- The two source estimates and Young absorption for the actual finite-cylinder potential. -/
private theorem cylinder_capacity_finite_estimates {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C₀ C₁ C₂ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
    ∀ R s a b t c : ℝ, 0 < R → 0 < s → 0 < a → b < t → t+s < c →
    ∃ (d : PParabolic.CapacityDatum n) (δ : ℝ) (η : PParabolic.Space n → ℝ) (ζ : ℝ → ℝ),
      d.radius = 2*R ∧ d.bottom = b ∧ d.top = c ∧ d.height = a ∧
      d.compactSet = {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc t (t+s) ∧
      0 < δ ∧ δ < s ∧ b < t-δ ∧ t+s+δ < c ∧
      (t+s+δ)-(t-δ) < 3*s ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ PParabolic.euclideanBall (2*R) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ PParabolic.euclideanBall (5*R/4), η x = 1) ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ C₀/R) ∧
      ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ Ioo (t-δ) (t+s+δ) ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x ∈ Ioo (t-δ/4) (t+s+δ/4), ζ x = 1) ∧
      Integrable (fun x => |deriv ζ x|) ∧ (∫ x, |deriv ζ x|) ≤ C₀ ∧
      let Ω := PParabolic.Capacity.continuation d
      let P : PParabolic.Space n × ℝ → ℝ := fun z =>
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
      let M := (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p Ω P H ∧
        (∫ z in Ω, -P z * η z.1 * deriv ζ z.2 +
          inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) * ζ z.2) = M ∧
        M ≤ C₀*a*R^n + C₀*(∫ z in Ω, ‖H z‖^p.val)^((p.val-1)/p.val)*
          (s*R^((n:ℝ)-p.val))^(1/p.val) ∧
        M ≤ C₀*a*R^n + C₀*(a*M)^((p.val-1)/p.val)*
          (s*R^((n:ℝ)-p.val))^(1/p.val) ∧
        C₀*(a*M)^((p.val-1)/p.val)*(s*R^((n:ℝ)-p.val))^(1/p.val) ≤
          M/2 + C₁*a^(p.val-1)*(s*R^((n:ℝ)-p.val)) ∧
        M ≤ C₂*(a*R^n + a^(p.val-1)*(s*R^((n:ℝ)-p.val))) := by
  obtain ⟨Cs,Ct,hCs,hCt,hproduct⟩ := cylinder_capacity_product_test hn p hp
  obtain ⟨Cf,hCf,hflux⟩ := cylinder_capacity_flux_estimate n
  obtain ⟨Ctime,hCtime,htime⟩ := cylinder_capacity_time_estimate n
  let C₀ := Cs + Ct + Ctime*Ct + Cs*Cf^(1/p.val) + 1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  obtain ⟨C₁,hC₁,hyoung⟩ := cylinder_capacity_young p C₀ hC₀
  obtain ⟨C₂,hC₂,habsorb⟩ := cylinder_capacity_absorb p C₀ hC₀
  refine ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,?_⟩
  intro R s a b t c hR hs ha hbt htc
  obtain ⟨d,δ,η,ζ,hdR,hdb,hdc,hda,hdK,hδ,hδs,hb,hc,hlen,
    hη,hηc,hηs,hηb,hηone,hηgrad,hζ,hζc,hζs,hζb,hζone,hζi,hζl,
    H,hraw,hP,hE,hbudget,hweak,hweakid,hid⟩ :=
      hproduct R s a b t c hR hs ha hbt htc
  let Ω := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let M := (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal
  have hΩ : Ω = PParabolic.euclideanBall (n := n) (2*R) ×ˢ Ioi b := by
    simp only [Ω,PParabolic.Capacity.continuation,PParabolic.Analysis.Comparison.continuationCylinder,hdR,hdb]
  have hCfPow : 0 ≤ Cf^(1/p.val) := Real.rpow_nonneg hCf.le _
  have hCt0 : Ct ≤ C₀ := by dsimp [C₀]; nlinarith [mul_nonneg hCtime.le hCt.le, mul_nonneg hCs.le hCfPow]
  have hCs0 : Cs ≤ C₀ := by dsimp [C₀]; nlinarith [mul_nonneg hCtime.le hCt.le, mul_nonneg hCs.le hCfPow]
  have hgrad0 (x : PParabolic.Space n) : ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ C₀/R :=
    (hηgrad x).trans ((div_le_div_iff_of_pos_right hR).2 hCs0)
  have hζ0 : (∫ x, |deriv ζ x|) ≤ C₀ := hζl.trans hCt0
  have hζlow : tsupport ζ ⊆ Ioi (t-δ) := by
    intro x hx
    exact (hζs hx).1
  have ht := htime R a b t δ Ct hR ha.le hδ hb hCt.le P η ζ
    (by rw [← hΩ]; exact hraw.1.1)
    (by rw [← hΩ]; exact hP) hη.continuous hηb hζ hζlow hζi hζl
  rw [← hΩ] at ht
  have hf := hflux p R s t δ b Cs hR hδ hδs hb hCs.le H η ζ
    (by rw [← hΩ]; exact hraw.1.2.1)
    (by rw [← hΩ]; exact hE) hη hηs hηgrad hζ hζs hζb
  rw [← hΩ] at hf
  have hf' : |∫ z in Ω, inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2| ≤
      (Cs/R)*(∫ z in Ω, ‖H z‖^p.val)^((p.val-1)/p.val)*(Cf*s*R^n)^(1/p.val) := by
    apply hf.trans' 
    apply le_of_eq
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    rw [inner_smul_right]
    ring
  have hE0 : 0 ≤ ∫ z in Ω, ‖H z‖^p.val := integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hX0 : 0 ≤ s*R^((n:ℝ)-p.val) := mul_nonneg hs.le (Real.rpow_nonneg hR.le _)
  have hα : 0 ≤ (p.val-1)/p.val := div_nonneg (sub_nonneg.mpr p.one_lt.le) p.pos.le
  have hEp : 0 ≤ (∫ z in Ω, ‖H z‖^p.val)^((p.val-1)/p.val) := Real.rpow_nonneg hE0 _
  have hXp : 0 ≤ (s*R^((n:ℝ)-p.val))^(1/p.val) := Real.rpow_nonneg hX0 _
  have hsum : Integrable (fun z => -P z*η z.1*deriv ζ z.2 +
      inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2) (volume.restrict Ω) := by
    apply hweak.congr
    filter_upwards with z
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hζ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hη hζ,inner_smul_right]
    ring
  have hfluxi : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2)
      (volume.restrict Ω) := by
    apply (hsum.add ht.1).congr
    filter_upwards with z
    change (-P z*η z.1*deriv ζ z.2 + inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2) + P z*η z.1*deriv ζ z.2 = _
    ring
  have hid' : M = -(∫ z in Ω, P z*η z.1*deriv ζ z.2) +
      ∫ z in Ω, inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2 := by
    have heq := hid
    change (∫ z in Ω, -P z*η z.1*deriv ζ z.2 +
      inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2) = M at heq
    have he : (fun z => -P z*η z.1*deriv ζ z.2 +
      inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2) =
      (fun z => -(P z*η z.1*deriv ζ z.2) +
      inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2) := by funext z; ring
    rw [he] at heq
    have hsplit : (∫ z in Ω, -(P z*η z.1*deriv ζ z.2) +
        inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2) =
        -(∫ z in Ω, P z*η z.1*deriv ζ z.2) +
          ∫ z in Ω, inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2 := by
      simpa only [Pi.add_apply,Pi.neg_apply,integral_neg] using integral_add ht.1.neg hfluxi
    rw [hsplit] at heq
    exact heq.symm
  have hbasic : M ≤ |∫ z in Ω, P z*η z.1*deriv ζ z.2| +
      |∫ z in Ω, inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2| := by
    rw [hid']
    linarith [neg_le_abs (∫ z in Ω, P z*η z.1*deriv ζ z.2),
      le_abs_self (∫ z in Ω, inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1)*ζ z.2)]
  have hscale := cylinder_capacity_flux_scaling n p R s Cf Cs hR hs.le hCf.le
  have hfscale : (Cs/R)*(∫ z in Ω, ‖H z‖^p.val)^((p.val-1)/p.val)*(Cf*s*R^n)^(1/p.val) =
      (Cs*Cf^(1/p.val))*(∫ z in Ω, ‖H z‖^p.val)^((p.val-1)/p.val)*(s*R^((n:ℝ)-p.val))^(1/p.val) := by
    calc
      _ = ((Cs/R)*(Cf*s*R^n)^(1/p.val))*(∫ z in Ω, ‖H z‖^p.val)^((p.val-1)/p.val) := by ring
      _ = ((Cs*Cf^(1/p.val))*(s*R^((n:ℝ)-p.val))^(1/p.val))*(∫ z in Ω, ‖H z‖^p.val)^((p.val-1)/p.val) := by rw [hscale]
      _ = _ := by ring
  have hcoef1 : Ctime*Ct ≤ C₀ := by
    dsimp [C₀]
    have hh := mul_nonneg hCs.le hCfPow
    linarith only [hCs.le,hCt.le,hh]
  have hcoef2 : Cs*Cf^(1/p.val) ≤ C₀ := by
    dsimp [C₀]
    have hh := mul_nonneg hCtime.le hCt.le
    linarith only [hCs.le,hCt.le,hh]
  have hfirst : M ≤ C₀*a*R^n + C₀*(∫ z in Ω, ‖H z‖^p.val)^((p.val-1)/p.val)*
      (s*R^((n:ℝ)-p.val))^(1/p.val) := by
    have h1 := mul_le_mul_of_nonneg_right hcoef1 (mul_nonneg ha.le (pow_nonneg hR.le n))
    have h2 := mul_le_mul_of_nonneg_right hcoef2 (mul_nonneg hEp hXp)
    rw [hfscale] at hf'
    calc
      _ ≤ _ := hbasic
      _ ≤ Ctime*a*R^n*Ct + (Cs*Cf^(1/p.val))*(∫ z in Ω, ‖H z‖^p.val)^((p.val-1)/p.val)*(s*R^((n:ℝ)-p.val))^(1/p.val) := add_le_add ht.2 hf'
      _ ≤ _ := by nlinarith only [h1,h2]
  have hpow := Real.rpow_le_rpow hE0 hbudget hα
  have hsecond : M ≤ C₀*a*R^n + C₀*(a*M)^((p.val-1)/p.val)*
      (s*R^((n:ℝ)-p.val))^(1/p.val) := by
    have hh := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC₀.le hXp)
    exact hfirst.trans (by nlinarith only [hh])
  have hy := hyoung a M (s*R^((n:ℝ)-p.val)) ha.le hM0 hX0
  have habs := habsorb (a*R^n) a M (s*R^((n:ℝ)-p.val))
    (mul_nonneg ha.le (pow_nonneg hR.le _)) ha.le hM0 hX0 (by nlinarith only [hsecond])
  exact ⟨d,δ,η,ζ,hdR,hdb,hdc,hda,hdK,hδ,hδs,hb,hc,hlen,
    hη,hηc,hηs,hηb,hηone,hgrad0,hζ,hζc,hζs,hζb,hζone,hζi,hζ0,
    H,hraw,hid,hfirst,hsecond,hy,habs⟩


/-- The entire source paragraph, including the whole-space capacity bound. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.cylinder_capacity_paragraph {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C₀ C₁ C₂ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
    ∀ R s a b t c : ℝ, 0 < R → 0 < s → 0 < a → b < t → t+s < c →
    ∃ (d : PParabolic.CapacityDatum n) (δ : ℝ) (η : PParabolic.Space n → ℝ) (ζ : ℝ → ℝ),
      d.radius = 2*R ∧ d.bottom = b ∧ d.top = c ∧ d.height = a ∧
      d.compactSet = {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc t (t+s) ∧
      0 < δ ∧ δ < s ∧ b < t-δ ∧ t+s+δ < c ∧
      (t+s+δ)-(t-δ) < 3*s ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ PParabolic.euclideanBall (2*R) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ PParabolic.euclideanBall (5*R/4), η x = 1) ∧
      (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ C₀/R) ∧
      ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ Ioo (t-δ) (t+s+δ) ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x ∈ Ioo (t-δ/4) (t+s+δ/4), ζ x = 1) ∧
      Integrable (fun x => |deriv ζ x|) ∧ (∫ x, |deriv ζ x|) ≤ C₀ ∧
      let Ω := PParabolic.Capacity.continuation d
      let P : PParabolic.Space n × ℝ → ℝ := fun z =>
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
      let M := (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p Ω P H ∧
        (∫ z in Ω, -P z * η z.1 * deriv ζ z.2 +
          inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) * ζ z.2) = M ∧
        M ≤ C₀*a*R^n + C₀*(∫ z in Ω, ‖H z‖^p.val)^((p.val-1)/p.val)*
          (s*R^((n:ℝ)-p.val))^(1/p.val) ∧
        M ≤ C₀*a*R^n + C₀*(a*M)^((p.val-1)/p.val)*
          (s*R^((n:ℝ)-p.val))^(1/p.val) ∧
        C₀*(a*M)^((p.val-1)/p.val)*(s*R^((n:ℝ)-p.val))^(1/p.val) ≤
          M/2 + C₁*a^(p.val-1)*(s*R^((n:ℝ)-p.val)) ∧
        M ≤ C₂*(a*R^n + a^(p.val-1)*(s*R^((n:ℝ)-p.val))) ∧
        (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ d.compactSet d.height d.isCompact d.height_pos).toReal ≤
          C₂*(a*R^n + a^(p.val-1)*(s*R^((n:ℝ)-p.val))) := by
  obtain ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,hfinite⟩ := Wiener.Necessity.cylinder_capacity_finite_estimates hn p hp
  refine ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,?_⟩
  intro R s a b t c hR hs ha hbt htc
  obtain ⟨d,δ,η,ζ,hdR,hdb,hdc,hda,hdK,hδ,hδs,hb,hc,hlen,
    hη,hηc,hηs,hηb,hηone,hηgrad,hζ,hζc,hζs,hζb,hζone,hζi,hζl,
    H,hraw,hid,hfirst,hsecond,hy,hbound⟩ := hfinite R s a b t c hR hs ha hbt htc
  have hRcl : closure (PParabolic.euclideanBall (n := n) d.radius) ⊆ PParabolic.euclideanBall (d.radius+1) := by
    rw [PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source d.radius d.radius_pos]
    intro x hx
    change PParabolic.spatialLength x < d.radius+1
    change PParabolic.spatialLength x ≤ d.radius at hx
    linarith
  have hm := PParabolic.Boundary.Internal.Legacy.Necessity.capacity_domain_monotonicity_parent_source hn p (Or.inr hp)
    d.radius (d.radius+1) d.bottom d.top (d.bottom-1) (d.top+1) d.height
    d.radius_pos (by linarith [d.radius_pos]) hRcl (by linarith)
    d.bottom_lt_top (by linarith) d.height_pos d.compactSet d.isCompact d.subset
  let d₀ : PParabolic.CapacityDatum n := ⟨d.radius,d.bottom,d.top,d.height,d.compactSet,
    d.radius_pos,d.bottom_lt_top,d.height_pos,d.isCompact,d.subset⟩
  have hsame : d₀ = d := by cases d; rfl
  have hwhole : (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ d.compactSet d.height d.isCompact d.height_pos).toReal ≤
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal := by
    have hh := (hm.2.2 hp).2
    change (PParabolic.wholeSpaceCapacity hn ⟨p,hp⟩ d.compactSet d.height d.isCompact d.height_pos).toReal ≤
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d₀).toReal at hh
    simpa only [hsame] using hh
  refine ⟨d,δ,η,ζ,hdR,hdb,hdc,hda,hdK,hδ,hδs,hb,hc,hlen,
    hη,hηc,hηs,hηb,hηone,hηgrad,hζ,hζc,hζs,hζb,hζone,hζi,hζl,
    H,hraw,hid,hfirst,hsecond,hy,hbound,?_⟩
  exact hwhole.trans hbound

end Wiener.Necessity
