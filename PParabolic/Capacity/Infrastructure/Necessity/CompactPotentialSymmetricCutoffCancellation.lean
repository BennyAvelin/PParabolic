/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSymmetricAdmissibility
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialForwardSmoothCutoffIdentity
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialConstructedTerminalCutoff
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteCubeUnionHeightTestParent
public import PParabolic.Capacity.Infrastructure.Necessity.SymmetricTimePairingCancellation
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The actual potential times the derivative of its symmetric temporal
regularization has vanishing terminal-strip contribution. -/
private theorem compact_potential_symmetric_time_cutoff_error
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (chi : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hchi : ∀ T t, |chi T t| ≤ C) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
    Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo T (T+1),
      chi T z.2 * (P z * Dt z)) atTop (𝓝 0) := by
  dsimp only
  let B := PParabolic.euclideanBall (n := n) d.radius
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
  let A : ℝ := d.height * ∫ u : ℝ, |deriv κ u|
  have hA : 0 ≤ A := mul_nonneg d.height_pos.le (integral_nonneg fun _ => abs_nonneg _)
  have hD : ∀ x ∈ B, ∀ t, |Dt (x,t)| ≤ A := by
    intro x hx t
    exact (PParabolic.Capacity.Internal.Necessity.compactPotential_double_kernel_pointwise_bounds hn p hp d κ hκ hcκ hκn hκi x hx t).2
  have hTail : Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => P (x,t)) '' B)) atTop (𝓝 0) :=
    (PParabolic.Capacity.Internal.Necessity.compact_potential_actual_tail_sup_tendsto_zero hn p hp d).2
  have hBounds := (PParabolic.Capacity.Internal.Necessity.compact_potential_continuous_bounded_tail hn p hp d).2
  apply PParabolic.Capacity.Internal.Necessity.bounded_transition_integral_tendsto_zero B (PParabolic.Analysis.isBounded_euclideanBall d.radius)
    (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet (fun z => P z * Dt z) chi C hC hchi
  intro ε hε
  obtain ⟨T₀,hT₀⟩ := Metric.tendsto_atTop.mp hTail (ε/(A+1)) (by positivity)
  filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop d.top] with t ht₀ htt x hx
  have hp0 := (hBounds (x,t) ⟨hx,htt⟩).1
  have hbd : BddAbove ((fun x : PParabolic.Space n => P (x,t)) '' B) := by
    refine ⟨d.height,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (hBounds (y,t) ⟨hy,htt⟩).2
  have hle : P (x,t) ≤ sSup ((fun x : PParabolic.Space n => P (x,t)) '' B) :=
    le_csSup hbd ⟨x,hx,rfl⟩
  have hsmall : |sSup ((fun x : PParabolic.Space n => P (x,t)) '' B)| < ε/(A+1) := by
    simpa only [Real.dist_eq,sub_zero] using hT₀ t ht₀
  have hpbound : |P (x,t)| ≤ ε/(A+1) := by
    rw [abs_of_nonneg hp0]
    exact (hle.trans_lt (abs_lt.mp hsmall).2).le
  rw [abs_mul]
  have hmul := mul_le_mul hpbound (hD x hx t) (abs_nonneg _) (div_nonneg hε.le (by positivity : 0 ≤ A+1))
  have heq : ε/(A+1) * (A+1) = ε := by field_simp
  have hlt : ε/(A+1)*A ≤ ε/(A+1)*(A+1) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by positivity))
  linarith
/-- The constructed terminal cutoff has a vanishing transition error for
 the original compact potential and its double temporal regularization. -/
private theorem compact_potential_symmetric_constructed_cutoff_error
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
    ∃ chi : ℝ → ℝ → ℝ,
      (∀ T, ContDiff ℝ (⊤ : ℕ∞) (chi T)) ∧
      (∀ T t, t ≤ T → chi T t = 1) ∧
      (∀ T t, T+1 ≤ t → chi T t = 0) ∧
      (∀ T t, |deriv (chi T) t| ≤ 2) ∧
      Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo T (T+1),
        (chi T z.2-1) * (P z * Dt z)) atTop (𝓝 0) := by
  obtain ⟨_ρ,_hρ,_hcρ,_hsρ,_hbρ,_hmρ,chi,_hchi,hsm,hleft,hright,hder⟩ :=
    PParabolic.Capacity.Internal.Necessity.exists_smooth_terminal_cutoff_family
  have hbound := PParabolic.Capacity.Internal.Necessity.terminal_cutoff_abs_le_two chi hsm hleft hright hder
  have hb : ∀ T t, |chi T t - 1| ≤ (3:ℝ) := by
    intro T t
    have h := abs_sub (chi T t) 1
    have hh := hbound T t
    norm_num at h
    linarith
  refine ⟨chi,hsm,hleft,hright,hder,?_⟩
  exact compact_potential_symmetric_time_cutoff_error hn p hp d κ hκ hcκ hκn hκi
    (fun T t => chi T t-1) 3 (by norm_num) hb
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Temporal mollification converges in the global joint Lp norm for the
coherent spatial gradient of the actual compact potential. -/
private theorem compactPotential_gradient_single_time_convolution_limit
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (hc : ∀ j, Continuous (κ j)) (hs : ∀ j, HasCompactSupport (κ j))
    (hpos : ∀ j s, 0 ≤ κ j s) (hmass : ∀ j, ∫ s, κ j s = 1)
    (hr : Tendsto r atTop (𝓝 0)) (hsupp : ∀ j s, κ j s ≠ 0 → |s| ≤ r j) :
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      MemLp EH p.q ((volume.restrict B).prod volume) ∧
      Tendsto (fun j => eLpNorm (fun z : PParabolic.Space n × ℝ =>
        (∫ s, κ j s • EH (z.1,z.2-s))-EH z)
        p.q ((volume.restrict B).prod volume)) atTop (𝓝 0) := by
  obtain ⟨H,hraw,_w,_hw,_hval,_hgrad,_hP,hH⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_zeroExtended_globalLp hn p hp d
  exact ⟨H,hraw,hH,PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub
    (volume.restrict (PParabolic.euclideanBall d.radius)) p hH hc hs hpos hmass hr hsupp⟩
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener.Necessity

private theorem vector_joint_convolution_sub_le {n : ℕ} (p : PParabolic.Exponent)
    {μ : Measure (PParabolic.Space n)} [SFinite μ]
    {f g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hf : MemLp f p.q (μ.prod volume))
    (hg : MemLp g p.q (μ.prod volume)) {κ : ℝ → ℝ}
    (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    eLpNorm (fun z : PParabolic.Space n × ℝ => (∫ s : ℝ, κ s • f (z.1,z.2-s)) -
      (∫ s : ℝ, κ s • g (z.1,z.2-s))) p.q (μ.prod volume) ≤
      eLpNorm (f-g) p.q (μ.prod volume) := by
  have hx : ∀ᵐ x ∂μ, ∀ t : ℝ,
      (∫ s : ℝ, κ s • (f (x,t-s)-g (x,t-s))) =
        (∫ s : ℝ, κ s • f (x,t-s))-(∫ s : ℝ, κ s • g (x,t-s)) := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers μ p hf, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers μ p hg] with x hfx hgx
    intro t
    have hIf : Integrable (fun s : ℝ => κ s • f (x,t-s)) volume :=
      hs.convolutionExists_left (lsmul ℝ ℝ) hc (hfx.locallyIntegrable Fact.out) t
    have hIg : Integrable (fun s : ℝ => κ s • g (x,t-s)) volume :=
      hs.convolutionExists_left (lsmul ℝ ℝ) hc (hgx.locallyIntegrable Fact.out) t
    simp_rw [smul_sub]
    exact integral_sub hIf hIg
  have hz := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).ae hx
  have he : (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s • (f (z.1,z.2-s)-g (z.1,z.2-s))) =ᵐ[μ.prod volume]
      (fun z => (∫ s : ℝ, κ s • f (z.1,z.2-s))-(∫ s : ℝ, κ s • g (z.1,z.2-s))) := by
    filter_upwards [hz] with z hz
    exact hz z.2
  have hb := (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p (hf.sub hg) hc hs hn hi).2
  exact (eLpNorm_congr_ae he).symm.trans_le hb
/-- Double temporal smoothing converges strongly for the source gradient. -/
private theorem compactPotential_gradient_double_time_convolution_limit
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (hc : ∀ j, Continuous (κ j)) (hs : ∀ j, HasCompactSupport (κ j))
    (hpos : ∀ j s, 0 ≤ κ j s) (hmass : ∀ j, ∫ s, κ j s = 1)
    (hr : Tendsto r atTop (𝓝 0)) (hsupp : ∀ j s, κ j s ≠ 0 → |s| ≤ r j) :
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      MemLp EH p.q ((volume.restrict B).prod volume) ∧
      Tendsto (fun j => eLpNorm (fun z : PParabolic.Space n × ℝ =>
        (∫ s, κ j s • (∫ t, κ j t • EH (z.1,z.2-s-t)))-EH z)
        p.q ((volume.restrict B).prod volume)) atTop (𝓝 0) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict (PParabolic.euclideanBall d.radius)
  obtain ⟨H,hraw,hH,hlim⟩ := compactPotential_gradient_single_time_convolution_limit
    hn p hp d κ r hc hs hpos hmass hr hsupp
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let A : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z => ∫ s, κ j s • EH (z.1,z.2-s)
  let D : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z => ∫ s, κ j s • A j (z.1,z.2-s)
  have hA (j : ℕ) : MemLp (A j) p.q (μ.prod volume) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hH (hc j) (hs j) (hpos j) (hmass j)).1
  have hD (j : ℕ) : MemLp (D j) p.q (μ.prod volume) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p (hA j) (hc j) (hs j) (hpos j) (hmass j)).1
  have hsingle : Tendsto (fun j => eLpNorm (A j-EH) p.q (μ.prod volume)) atTop (𝓝 0) := hlim
  have hsum : Tendsto (fun j => eLpNorm (A j-EH) p.q (μ.prod volume) +
      eLpNorm (A j-EH) p.q (μ.prod volume)) atTop (𝓝 0) := by
    simpa only [add_zero] using hsingle.add hsingle
  have hdouble : Tendsto (fun j => eLpNorm (D j-EH) p.q (μ.prod volume)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    intro j
    have htri := eLpNorm_add_le (μ := μ.prod volume) (f := D j - A j) (g := A j - EH)
      (show 1 ≤ p.q from Fact.out)
    have hident : (D j-EH) = (D j-A j)+(A j-EH) := by ext z; simp only [Pi.sub_apply,Pi.add_apply]; abel
    have hcont := vector_joint_convolution_sub_le p (hA j) hH (hc j) (hs j) (hpos j) (hmass j)
    change eLpNorm (D j-A j) p.q (μ.prod volume) ≤ eLpNorm (A j-EH) p.q (μ.prod volume) at hcont
    change eLpNorm (D j-EH) p.q (μ.prod volume) ≤ _
    change eLpNorm ((D j-A j)+(A j-EH)) p.q (μ.prod volume) ≤
      eLpNorm (D j-A j) p.q (μ.prod volume) + eLpNorm (A j-EH) p.q (μ.prod volume) at htri
    calc
      _ = eLpNorm ((D j-A j)+(A j-EH)) p.q (μ.prod volume) := congrArg (fun f => eLpNorm f p.q (μ.prod volume)) hident
      _ ≤ eLpNorm (D j-A j) p.q (μ.prod volume) + eLpNorm (A j-EH) p.q (μ.prod volume) := htri
      _ ≤ eLpNorm (A j-EH) p.q (μ.prod volume) + eLpNorm (A j-EH) p.q (μ.prod volume) :=
        add_le_add_left hcont (eLpNorm (A j-EH) p.q (μ.prod volume))
  refine ⟨H,hraw,hH,?_⟩
  exact hdouble
/-- The double-smoothed gradient pairing converges to the energy of the
zero-extended coherent gradient of the actual compact potential. -/
private theorem compactPotential_gradient_double_pairing_limit
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (hc : ∀ j, Continuous (κ j)) (hs : ∀ j, HasCompactSupport (κ j))
    (hpos : ∀ j s, 0 ≤ κ j s) (hmass : ∀ j, ∫ s, κ j s = 1)
    (hr : Tendsto r atTop (𝓝 0)) (hsupp : ∀ j s, κ j s ≠ 0 → |s| ≤ r j) :
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let μ : Measure (PParabolic.Space n × ℝ) := (volume.restrict B).prod volume
      (∫ z : PParabolic.Space n × ℝ, ‖EH z‖ ^ p.val ∂μ) =
        (∫ z in U, ‖H z‖ ^ p.val) ∧
      Tendsto (fun j => ∫ z : PParabolic.Space n × ℝ,
        inner ℝ (PParabolic.Equation.pFlux p (EH z))
          (∫ s, κ j s • (∫ t, κ j t • EH (z.1,z.2-s-t))) ∂μ)
        atTop (𝓝 (∫ z : PParabolic.Space n × ℝ, ‖EH z‖ ^ p.val ∂μ)) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let μ : Measure (PParabolic.Space n × ℝ) := (volume.restrict B).prod volume
  obtain ⟨H,hraw,hH,hlim⟩ := compactPotential_gradient_double_time_convolution_limit
    hn p hp d κ r hc hs hpos hmass hr hsupp
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let A : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z => ∫ s, κ j s • EH (z.1,z.2-s)
  let D : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z => ∫ s, κ j s • A j (z.1,z.2-s)
  have hA (j : ℕ) : MemLp (A j) p.q μ :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution (volume.restrict B) p hH (hc j) (hs j) (hpos j) (hmass j)).1
  have hD (j : ℕ) : MemLp (D j) p.q μ :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution (volume.restrict B) p (hA j) (hc j) (hs j) (hpos j) (hmass j)).1
  have hflux := PParabolic.Equation.Internal.memLp_pFlux p hH
  have hzero : Tendsto (fun _ : ℕ => eLpNorm
      (fun z => PParabolic.Equation.pFlux p (EH z)-PParabolic.Equation.pFlux p (EH z)) p.dual.q μ) atTop (𝓝 0) := by
    have hz : (fun z => PParabolic.Equation.pFlux p (EH z)-PParabolic.Equation.pFlux p (EH z)) =
        (0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) := by funext z; exact sub_self _
    rw [hz,eLpNorm_zero]
    exact tendsto_const_nhds
  have hpair := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p hflux hH
    (Filter.Eventually.of_forall fun j => ⟨hflux,hD j⟩) hzero hlim
  have hEq : (∫ z, inner ℝ (PParabolic.Equation.pFlux p (EH z)) (EH z) ∂μ) =
      ∫ z, ‖EH z‖ ^ p.val ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change inner ℝ (PParabolic.Equation.pFlux p (EH z)) (EH z) = ‖EH z‖ ^ p.val
      rw [real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
  let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioi d.bottom
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  have hmeasure : μ.restrict S = volume.restrict (PParabolic.Capacity.continuation d) := by
    have h1 : μ.restrict S = (volume.restrict B).prod (volume.restrict (Ioi d.bottom)) := by
      dsimp only [μ,S]
      rw [← Measure.prod_restrict (μ := (volume.restrict B))
        (ν := (volume : Measure ℝ)) (s := univ) (t := Ioi d.bottom)]
      simp only [Measure.restrict_univ]
    rw [h1, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hpoint : (fun z => ‖EH z‖ ^ p.val) = S.indicator (fun z => ‖H z‖ ^ p.val) := by
    funext z
    by_cases hz : d.bottom < z.2
    · have hzS : z ∈ S := ⟨trivial,hz⟩
      rw [indicator_of_mem hzS]
      simp only [EH,if_pos hz]
    · have hzS : z ∉ S := fun h => hz h.2
      rw [indicator_of_notMem hzS]
      simp only [EH,if_neg hz,norm_zero,Real.zero_rpow p.pos.ne']
  have hEnergy : (∫ z, ‖EH z‖ ^ p.val ∂μ) = ∫ z in PParabolic.Capacity.continuation d, ‖H z‖ ^ p.val := by
    rw [hpoint,integral_indicator hS]
    change (∫ z, ‖H z‖ ^ p.val ∂μ.restrict S) = _
    rw [hmeasure]
  refine ⟨H,hraw,hEnergy,?_⟩
  change Tendsto (fun j => ∫ z, inner ℝ (PParabolic.Equation.pFlux p (EH z)) (D j z) ∂μ) atTop
    (𝓝 (∫ z, ‖EH z‖ ^ p.val ∂μ))
  rw [← hEq]
  exact hpair
end Wiener.Necessity



public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The global real balayage and the zero-time extension coincide pointwise. -/
private theorem compactPotential_global_zeroTimeExtension_eq
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) :
    ∀ z : PParabolic.Space n × ℝ,
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal =
      (if d.bottom < z.2 then
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal else 0) := by
  intro z
  by_cases ht : d.bottom < z.2
  · simp only [if_pos ht]
  · rw [if_neg ht]
    have hz : z ∉ PParabolic.Capacity.continuation d := fun h => ht h.2
    have hempty : IsEmpty {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ PParabolic.Capacity.continuation d} := by
      refine ⟨fun r => ?_⟩
      exact hz (r.property.2 (PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1))
    have hbot : PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z = ⊥ := by
      change (⨆ r : {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ PParabolic.Capacity.continuation d},
        PParabolic.Analysis.Internal.Comparison.ballInfimum (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d) (PParabolic.Capacity.obstacle d)) z r.val) = ⊥
      exact iSup_of_empty _
    rw [hbot]
    rfl
/-- The collar-test and admissibility formulas are the same literal double
convolution of the actual compact potential. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_double_convolution_formulas_eq
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    (∫ t : ℝ, (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)) =
      ∫ s : ℝ, κ s * ∫ u : ℝ, κ u * P (z.1,z.2-s-u) := by
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  have hPE : E = P := funext fun z => (Wiener.Necessity.compactPotential_global_zeroTimeExtension_eq p d z).symm
  let A : ℝ → ℝ := fun t => ∫ u : ℝ, E (z.1,u) * κ (t-u)
  have hA (t : ℝ) : A t = ∫ u : ℝ, κ u * P (z.1,t-u) := by
    change (∫ u : ℝ, E (z.1,u) * κ (t-u)) = _
    rw [hPE]
    simpa only [sub_sub_cancel,mul_comm] using
      (MeasureTheory.integral_sub_left_eq_self (fun u : ℝ => κ u * P (z.1,t-u)) volume t)
  change (∫ t : ℝ, A t * κ (z.2-t)) = _
  calc
    _ = ∫ t : ℝ, κ (z.2-t) * A t := by simp only [mul_comm]
    _ = ∫ t : ℝ, κ t * A (z.2-t) := by
      simpa only [sub_sub_cancel] using
        (MeasureTheory.integral_sub_left_eq_self (fun t : ℝ => κ t * A (z.2-t)) volume z.2)
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        change κ t * A (z.2-t) = κ t * (∫ u : ℝ, κ u * P (z.1,z.2-t-u))
        rw [hA]
end Wiener.Necessity


public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The box contact and collar conclusions for the literal double
convolution used in the admissibility theorem. -/
private theorem finite_cube_union_admissible_convolution_collar
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (κ : ℝ → ℝ → ℝ)
    (hkmeas : ∀ h, 0 < h → Measurable (κ h))
    (hkint : ∀ h, 0 < h → Integrable (κ h))
    (hknonneg : ∀ h, 0 < h → ∀ u, 0 ≤ κ h u)
    (hkmass : ∀ h, 0 < h → ∫ u, κ h u = 1)
    (hkeven : ∀ h, 0 < h → ∀ u, κ h (-u) = κ h u)
    (hksupport : ∀ h, 0 < h → ∀ u, h ≤ |u| → κ h u = 0) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let C : Fin N → Set (PParabolic.Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
    (∀ j z, z ∈ C j ×ˢ Ioc (s j) (T j) → P z = d.height) ∧
    (∀ h, 0 < h → ∀ j x, x ∈ C j → ∀ t ∈ Icc (s j) (T j-2*h),
      d.height/4 ≤ ∫ v : ℝ, (∫ u : ℝ, E (x,u) * κ h (v-u)) * κ h (t-v)) ∧
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      (∀ j, μ (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0) ∧
      Tendsto (fun h : ℝ => μ (⋃ j : Fin N, Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := PParabolic.Capacity.Internal.Necessity.finite_cube_union_height_test_parent hn p hp d N x0 r s T hr hst hK κ
    hkmeas hkint hknonneg hkmass hkeven hksupport
  dsimp only at h ⊢
  refine ⟨h.1,?_,?_⟩
  · intro hε hh j x hx t ht
    have heq := PParabolic.Capacity.Internal.Necessity.compactPotential_double_convolution_formulas_eq p d (κ hε) (x,t)
    dsimp only at heq
    rw [heq]
    exact h.2.1 hε hh j x hx t ht
  · obtain ⟨μ,hμl,hμr,hrep,_huniq,_hfin,hzero,_hcollar,hunion,_hconvert⟩ := h.2.2
    exact ⟨μ,hμl,hμr,hrep,hzero,hunion⟩
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Necessity

private theorem compactPotential_riesz_original_gradient_for_composition {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) = ∫ z : U, φ.val z.val ∂μ := by
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨_hweak,_hbound,⟨μ,hμl,hμr,⟨G0,hG0,hμrep⟩,hsupport⟩,_hrest⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d
  obtain ⟨hi,ν,hνl,hνr,hνrep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hRaw) hU)
  obtain ⟨ρ,_hρ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hU P (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRaw))
  have hμeq : μ = ρ := huniq μ ⟨hμl,hμr,G0,hG0,hμrep⟩
  have hνeq : ν = ρ := huniq ν ⟨hνl,hνr,G,hRaw.1.hasCoherentSpatialGradient,
    fun φ => ⟨hi φ,hνrep φ⟩⟩
  have hνμ : ν = μ := hνeq.trans hμeq.symm
  have hKsub : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1,(d.subset hz).2.1⟩
  let e : d.compactSet → U := fun z => ⟨z.val,hKsub z.property⟩
  have he : Continuous e := by fun_prop
  have hrange : Set.range e = (Subtype.val ⁻¹' d.compactSet : Set U) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hcompact : IsCompact (Subtype.val ⁻¹' d.compactSet : Set U) := by
    rw [← hrange]
    exact @isCompact_range d.compactSet U inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) e he
  let : IsLocallyFiniteMeasure μ := hμl
  have hfinite : μ (Subtype.val ⁻¹' d.compactSet) < ⊤ := hcompact.measure_lt_top
  refine ⟨μ,hμl,hμr,hsupport,hfinite,?_⟩
  intro φ
  exact ⟨hi φ,(hνrep φ).trans (by rw [hνμ])⟩


private theorem compactPotential_symmetric_energy_riesz_composition
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℕ → ℝ → ℝ) (r : ℕ → ℝ)
    (hc : ∀ j, Continuous (κ j)) (hs : ∀ j, HasCompactSupport (κ j))
    (hpos : ∀ j s, 0 ≤ κ j s) (hmass : ∀ j, ∫ s, κ j s = 1)
    (hr : Tendsto r atTop (𝓝 0)) (hsupp : ∀ j s, κ j s ≠ 0 → |s| ≤ r j) :
    let B := PParabolic.euclideanBall (n := n) d.radius
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let μ : Measure (PParabolic.Space n × ℝ) := (volume.restrict B).prod volume
      (∫ z : PParabolic.Space n × ℝ, ‖EH z‖ ^ p.val ∂μ) =
        (∫ z in U, ‖H z‖ ^ p.val) ∧
      Tendsto (fun j => ∫ z : PParabolic.Space n × ℝ,
        inner ℝ (PParabolic.Equation.pFlux p (EH z))
          (∫ s, κ j s • (∫ t, κ j t • EH (z.1,z.2-s-t))) ∂μ)
        atTop (𝓝 (∫ z : PParabolic.Space n × ℝ, ‖EH z‖ ^ p.val ∂μ)) ∧
      ∃ ν : Measure U, IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
        ν.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
        ν (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : U, φ.val z.val ∂ν := by
  obtain ⟨H,hraw,henergy,hpair⟩ := compactPotential_gradient_double_pairing_limit
    hn p hp d κ r hc hs hpos hmass hr hsupp
  obtain ⟨ν,hνl,hνr,hνsupp,hνfin,hνrep⟩ :=
    compactPotential_riesz_original_gradient_for_composition hn p hp d H hraw
  exact ⟨H,hraw,henergy,hpair,ν,hνl,hνr,hνsupp,hνfin,hνrep⟩
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped ENNReal Topology Convolution
namespace Wiener.Necessity

/-- A finite-time truncation of the actual compact potential has a vanishing
odd-kernel two-time self-pairing. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_truncated_odd_time_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (x : PParabolic.Space n) (a b : ℝ)
    (k : ℝ → ℝ) (hk : Continuous k) (hkc : HasCompactSupport k)
    (hodd : ∀ t, k (-t) = -k t) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
    (∫ s : ℝ, ∫ t : ℝ, f s * f t * k (s-t)) = 0 := by
  dsimp only
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc a b
  let F : ℝ × ℝ → ℝ := fun z => f z.1 * f z.2 * k (z.1-z.2)
  have hf : Measurable f := ((PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable p d).comp
    (measurable_const.prodMk measurable_id)).indicator measurableSet_Icc
  have hfb : ∀ t, |f t| ≤ d.height := by
    intro t
    by_cases ht : t ∈ Icc a b
    · rw [show f t = P (x,t) from indicator_of_mem ht _]
      have hh := PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_bounds hn p (Or.inr hp) d (x,t)
      rw [abs_of_nonneg hh.1]
      exact hh.2
    · rw [show f t = 0 from indicator_of_notMem ht _,abs_zero]
      exact d.height_pos.le
  obtain ⟨K,hK⟩ := hk.norm.bddAbove_range_of_hasCompactSupport hkc.norm
  have hkbound (t : ℝ) : ‖k t‖ ≤ K := hK ⟨t,rfl⟩
  have hFm : AEStronglyMeasurable F (volume.restrict S) := by
    apply Measurable.aestronglyMeasurable
    exact ((hf.comp measurable_fst).mul (hf.comp measurable_snd)).mul
      (hk.measurable.comp (measurable_fst.sub measurable_snd))
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSc.measure_lt_top.ne
  have hFlp : MemLp F 1 (volume.restrict S) := by
    apply MemLp.of_bound hFm (d.height*d.height*K)
    filter_upwards with z
    change ‖f z.1 * f z.2 * k (z.1-z.2)‖ ≤ _
    rw [norm_mul,norm_mul]
    have h1 : ‖f z.1‖ ≤ d.height := by simpa only [Real.norm_eq_abs] using hfb z.1
    have h2 : ‖f z.2‖ ≤ d.height := by simpa only [Real.norm_eq_abs] using hfb z.2
    exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) d.height_pos.le)
      (hkbound _) (norm_nonneg _) (mul_nonneg d.height_pos.le d.height_pos.le)
  have hFi : IntegrableOn F S volume := memLp_one_iff_integrable.mp hFlp
  have hIndicator : S.indicator F = F := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      have hnot : z.1 ∉ Icc a b ∨ z.2 ∉ Icc a b := by
        simpa only [S,mem_prod,not_and_or] using hz
      rcases hnot with h1 | h2
      · have hfz : f z.1 = 0 := indicator_of_notMem h1 _
        simp only [F,hfz,zero_mul]
      · have hfz : f z.2 = 0 := indicator_of_notMem h2 _
        simp only [F,hfz,mul_zero,zero_mul]
  have hInt : Integrable F volume := by
    have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hh : Integrable (S.indicator F) volume := (integrable_indicator_iff hSm).2 hFi
    rw [hIndicator] at hh
    exact hh
  exact PParabolic.Capacity.Internal.Necessity.odd_kernel_time_pairing_integral_zero f k hodd hInt
/-- A finite-time truncation of the actual compact potential cancels against
 the derivative of every smooth compactly supported even kernel. -/
private theorem compactPotential_truncated_even_kernel_derivative_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (x : PParabolic.Space n) (a b : ℝ)
    (k : ℝ → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k)
    (heven : ∀ t, k (-t) = k t) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
    (∫ s : ℝ, ∫ t : ℝ, f s * f t * deriv k (s-t)) = 0 := by
  exact PParabolic.Capacity.Internal.Necessity.compactPotential_truncated_odd_time_pairing hn p hp d x a b (deriv k)
    (hk.continuous_deriv (by norm_num)) hkc.deriv
    (PParabolic.Capacity.Internal.Necessity.even_kernel_deriv_neg k (hk.differentiable (by simp)) heven)
/-- Cancellation for the original compact potential with the derivative
of the actual autocorrelation kernel. -/
private theorem compactPotential_truncated_double_kernel_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (x : PParabolic.Space n) (a b : ℝ)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (heven : ∀ t, κ (-t) = κ t) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
    let K : ℝ → ℝ := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] κ
    (∫ s : ℝ, ∫ t : ℝ, f s * f t * deriv K (s-t)) = 0 := by
  let K : ℝ → ℝ := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] κ
  have hKc : HasCompactSupport K := hcκ.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcκ
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K :=
    hcκ.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hκ.continuous.locallyIntegrable hκ
  have hKeven (t : ℝ) : K (-t) = K t := by
    change (∫ u : ℝ, κ u * κ (-t-u)) = ∫ u : ℝ, κ u * κ (t-u)
    calc
      _ = ∫ u : ℝ, κ (-u) * κ (-t-(-u)) := by
        exact (MeasureTheory.integral_neg_eq_self (fun u : ℝ => κ u * κ (-t-u)) volume).symm
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun u => by
          change κ (-u) * κ (-t-(-u)) = κ u * κ (t-u)
          rw [heven]
          have hh : -t-(-u) = -(t-u) := by ring
          rw [hh,heven]
  exact compactPotential_truncated_even_kernel_derivative_pairing hn p hp d x a b K hKs hKc hKeven
/-- The truncated actual potential pairs to zero with convolution by the
 derivative of the actual symmetric double kernel. -/
private theorem compactPotential_truncated_double_convolution_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (x : PParabolic.Space n) (a b : ℝ)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (heven : ∀ t, κ (-t) = κ t) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
    let K : ℝ → ℝ := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] κ
    (∫ s : ℝ, f s * (∫ t : ℝ, f t * deriv K (s-t))) = 0 := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
  let K : ℝ → ℝ := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] κ
  change (∫ s : ℝ, f s * (∫ t : ℝ, f t * deriv K (s-t))) = 0
  calc
    _ = ∫ s : ℝ, ∫ t : ℝ, f s * f t * deriv K (s-t) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by
        change f s * (∫ t : ℝ, f t * deriv K (s-t)) = ∫ t : ℝ, f s * f t * deriv K (s-t)
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by ring
    _ = 0 := compactPotential_truncated_double_kernel_pairing hn p hp d x a b κ hκ hcκ heven
end Wiener.Necessity




public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener.Necessity

/-- Associativity of the literal double temporal convolution for a locally
integrable input and a nonnegative compact smooth kernel. -/
private theorem time_double_convolution_autocorrelation
    (f κ : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hfm : AEStronglyMeasurable f volume)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) :
    ∀ t : ℝ,
      (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * κ (t-v)) =
      ∫ u : ℝ, f u * (κ ⋆[lsmul ℝ ℝ, volume] κ) (t-u) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let K : ℝ → ℝ := κ ⋆[L, volume] κ
  have hKc : HasCompactSupport K := hcκ.convolution L hcκ
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K := hcκ.contDiff_convolution_right L hκ.continuous.locallyIntegrable hκ
  have hfg : ∀ᵐ y : ℝ ∂volume, ConvolutionExistsAt f κ y L volume :=
    Filter.Eventually.of_forall (hcκ.convolutionExists_right L hf hκ.continuous)
  have hgk : ∀ᵐ x : ℝ ∂volume, ConvolutionExistsAt (fun x => ‖κ x‖) (fun x => ‖κ x‖) x
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
    have hnorm : (fun x => ‖κ x‖) = κ := by
      funext x
      simp only [Real.norm_eq_abs,abs_of_nonneg (hκn x)]
    rw [hnorm]
    exact Filter.Eventually.of_forall (hcκ.convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) hκ.continuous.locallyIntegrable hκ.continuous)
  intro t
  have hfgk : ConvolutionExistsAt (fun x => ‖f x‖)
      ((fun x => ‖κ x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun x => ‖κ x‖)) t
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
    have hnorm : (fun x => ‖κ x‖) = κ := by
      funext x
      simp only [Real.norm_eq_abs,abs_of_nonneg (hκn x)]
    rw [hnorm]
    exact hKc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) (fun x => (hf x).norm) hKs.continuous t
  have h := MeasureTheory.convolution_assoc L L L L (by intro x y z; simp only [L,lsmul_apply]; ring)
    hfm hκ.continuous.aestronglyMeasurable hκ.continuous.aestronglyMeasurable hfg hgk hfgk
  exact h
/-- The derivative of the two-stage convolution equals convolution with the
 derivative of the autocorrelation kernel. -/
private theorem time_double_convolution_derivative_autocorrelation
    (f κ : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hfm : AEStronglyMeasurable f volume)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (t : ℝ) :
    let K : ℝ → ℝ := κ ⋆[lsmul ℝ ℝ, volume] κ
    (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v)) =
      ∫ u : ℝ, f u * deriv K (t-u) := by
  let K : ℝ → ℝ := κ ⋆[lsmul ℝ ℝ, volume] κ
  have hKc : HasCompactSupport K := hcκ.convolution (lsmul ℝ ℝ) hcκ
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K :=
    hcκ.contDiff_convolution_right (lsmul ℝ ℝ) hκ.continuous.locallyIntegrable hκ
  have heq : (fun t => ∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * κ (t-v)) =
      (fun t => ∫ u : ℝ, f u * K (t-u)) :=
    funext (time_double_convolution_autocorrelation f κ hf hfm hκ hcκ hκn)
  have hdouble := PParabolic.Capacity.Internal.double_time_kernel_convolution_hasDerivAt f κ hf hκ hcκ t
  have hsingle := PParabolic.Capacity.Internal.time_kernel_convolution_hasDerivAt f K hf hKs hKc t
  rw [heq] at hdouble
  exact hdouble.unique hsingle

/-- The actual compact potential, truncated in time, obeys the exact
 double-kernel derivative identification. -/
private theorem compactPotential_truncated_double_derivative_eq
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (x : PParabolic.Space n) (a b : ℝ)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (t : ℝ) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
    let K : ℝ → ℝ := κ ⋆[lsmul ℝ ℝ, volume] κ
    (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v)) =
      ∫ u : ℝ, f u * deriv K (t-u) := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
  have hm : Measurable f := ((PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable p d).comp
    (measurable_const.prodMk measurable_id)).indicator measurableSet_Icc
  have hb : ∀ᵐ t ∂volume, ‖f t‖ ≤ d.height := by
    filter_upwards with t
    by_cases ht : t ∈ Icc a b
    · rw [show f t = P (x,t) from indicator_of_mem ht _]
      have hh := PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_bounds hn p (Or.inr hp) d (x,t)
      change 0 ≤ P (x,t) ∧ P (x,t) ≤ d.height at hh
      rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
      exact hh.2
    · rw [show f t = 0 from indicator_of_notMem ht _,norm_zero]
      exact d.height_pos.le
  have hfp : MemLp f ∞ volume := memLp_top_of_bound hm.aestronglyMeasurable d.height hb
  exact time_double_convolution_derivative_autocorrelation f κ
    (hfp.locallyIntegrable Fact.out) hm.aestronglyMeasurable hκ hcκ hκn t
/-- The literal symmetric double-convolution time pairing of a finite-time
truncation of the actual compact potential cancels. -/
private theorem compactPotential_truncated_literal_double_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (x : PParabolic.Space n) (a b : ℝ)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (heven : ∀ t, κ (-t) = κ t) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
    (∫ t : ℝ, f t * (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v))) = 0 := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
  let K : ℝ → ℝ := κ ⋆[lsmul ℝ ℝ, volume] κ
  change (∫ t : ℝ, f t * (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v))) = 0
  calc
    _ = ∫ t : ℝ, f t * (∫ u : ℝ, f u * deriv K (t-u)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        change f t * (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v)) =
          f t * (∫ u : ℝ, f u * deriv K (t-u))
        rw [compactPotential_truncated_double_derivative_eq hn p hp d x a b κ hκ hcκ hκn t]
    _ = 0 := compactPotential_truncated_double_convolution_pairing hn p hp d x a b κ hκ hcκ heven
/-- The finite truncation and actual source have identical double-kernel
 time derivatives away from the terminal collar. -/
private theorem compactPotential_truncated_derivative_eq_before_terminal
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n)
    (x : PParabolic.Space n) (T eps : ℝ) (κ : ℝ → ℝ)
    (hκsupp : tsupport κ ⊆ Icc (-eps) eps) (t : ℝ) (ht : t ≤ T-2*eps) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let f : ℝ → ℝ := (Icc d.bottom T).indicator (fun t => P (x,t))
    (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v)) =
      ∫ v : ℝ, (∫ u : ℝ, P (x,u) * κ (v-u)) * deriv κ (t-v) := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let f : ℝ → ℝ := (Icc d.bottom T).indicator (fun t => P (x,t))
  change (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v)) =
      ∫ v : ℝ, (∫ u : ℝ, P (x,u) * κ (v-u)) * deriv κ (t-v)
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : deriv κ (t-v) = 0
  · simp only [hv,mul_zero]
  · have hvs : t-v ∈ tsupport κ := support_deriv_subset (Function.mem_support.mpr hv)
    have hvb := hκsupp hvs
    have hinner : (∫ u : ℝ, f u * κ (v-u)) = ∫ u : ℝ, P (x,u) * κ (v-u) := by
      apply integral_congr_ae
      filter_upwards with u
      by_cases hku : κ (v-u) = 0
      · simp only [hku,mul_zero]
      · have hus : v-u ∈ tsupport κ := subset_tsupport κ (Function.mem_support.mpr hku)
        have hub := hκsupp hus
        have huT : u ≤ T := by linarith [hvb.1,hub.1]
        by_cases hu : d.bottom ≤ u
        · have huu : u ∈ Icc d.bottom T := ⟨hu,huT⟩
          rw [show f u = P (x,u) from indicator_of_mem huu _]
        · have hu' : ¬ d.bottom < u := by linarith
          have hz := compactPotential_global_zeroTimeExtension_eq p d (x,u)
          simp only [if_neg hu'] at hz
          have hnot : u ∉ Icc d.bottom T := fun h => hu h.1
          rw [show f u = 0 from indicator_of_notMem hnot _,show P (x,u) = 0 from hz]
    rw [hinner]
/-- The literal truncated pairing cancels on the finite continuation interval. -/
private theorem compactPotential_finite_interval_double_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (x : PParabolic.Space n) (T : ℝ)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (heven : ∀ t, κ (-t) = κ t) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let f : ℝ → ℝ := (Icc d.bottom T).indicator (fun t => P (x,t))
    (∫ t in Icc d.bottom T, P (x,t) *
      (∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v))) = 0 := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let f : ℝ → ℝ := (Icc d.bottom T).indicator (fun t => P (x,t))
  let D : ℝ → ℝ := fun t => ∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v)
  change (∫ t in Icc d.bottom T, P (x,t) * D t) = 0
  have heq : (Icc d.bottom T).indicator (fun t => P (x,t) * D t) = (fun t => f t * D t) := by
    funext t
    by_cases ht : t ∈ Icc d.bottom T
    · rw [indicator_of_mem ht,show f t = P (x,t) from indicator_of_mem ht _]
    · rw [indicator_of_notMem ht,show f t = 0 from indicator_of_notMem ht _,zero_mul]
  rw [← integral_indicator measurableSet_Icc,heq]
  exact compactPotential_truncated_literal_double_pairing hn p hp d x d.bottom T κ hκ hcκ hκn heven
/-- A time-truncated actual potential has the same uniform double-kernel
 derivative bound, independently of the truncation endpoint. -/
private theorem compactPotential_truncated_double_derivative_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (x : PParabolic.Space n) (a b : ℝ)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1) (t : ℝ) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
    |∫ v : ℝ, (∫ u : ℝ, f u * κ (v-u)) * deriv κ (t-v)| ≤
      d.height * ∫ u : ℝ, |deriv κ u| := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let f : ℝ → ℝ := (Icc a b).indicator (fun t => P (x,t))
  have hm : Measurable f := ((PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable p d).comp
    (measurable_const.prodMk measurable_id)).indicator measurableSet_Icc
  have hb (u : ℝ) : |f u| ≤ d.height := by
    by_cases hu : u ∈ Icc a b
    · rw [show f u = P (x,u) from indicator_of_mem hu _]
      have hh := PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_bounds hn p (Or.inr hp) d (x,u)
      change 0 ≤ P (x,u) ∧ P (x,u) ≤ d.height at hh
      rw [abs_of_nonneg hh.1]
      exact hh.2
    · rw [show f u = 0 from indicator_of_notMem hu _,abs_zero]
      exact d.height_pos.le
  have hfp : MemLp f ∞ volume := memLp_top_of_bound hm.aestronglyMeasurable d.height
    (Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hb u)
  have hloc : LocallyIntegrable f volume := hfp.locallyIntegrable Fact.out
  have hkabs : (∫ u : ℝ, |κ u|) = 1 := by
    simp_rw [abs_of_nonneg (hκn _)]
    exact hκi
  let F : ℝ → ℝ := fun t => ∫ u : ℝ, f u * κ (t-u)
  have hFcont : Continuous F := by
    have h := hcκ.contDiff_convolution_right (lsmul ℝ ℝ) hloc hκ
    exact h.continuous
  have hFbound (v : ℝ) : |F v| ≤ d.height := by
    have h := PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound f κ hloc hκ.continuous hcκ d.height hb v
    simpa only [F,hkabs,mul_one] using h
  have hD := PParabolic.Capacity.Internal.time_kernel_convolution_abs_bound F (deriv κ) hFcont.locallyIntegrable
    (hκ.continuous_deriv (by norm_num)) hcκ.deriv d.height hFbound t
  exact hD
/-- The terminal collar error caused by truncating the actual potential
vanishes for every fixed kernel radius. -/
private theorem compactPotential_truncation_terminal_collar_error
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (eps : ℝ) (heps : 0 < eps)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
    let DT : ℝ → PParabolic.Space n × ℝ → ℝ := fun T z => ∫ v : ℝ,
      (∫ u : ℝ, (Icc d.bottom T).indicator (fun u => P (z.1,u)) u * κ (v-u)) * deriv κ (z.2-v)
    Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (T-2*eps) T,
      P z * (DT T z-D z)) atTop (𝓝 0) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
  let DT : ℝ → PParabolic.Space n × ℝ → ℝ := fun T z => ∫ v : ℝ,
    (∫ u : ℝ, (Icc d.bottom T).indicator (fun u => P (z.1,u)) u * κ (v-u)) * deriv κ (z.2-v)
  let A : ℝ := d.height * ∫ u : ℝ, |deriv κ u|
  let M : ℝ := volume.real B
  have hA : 0 ≤ A := mul_nonneg d.height_pos.le (integral_nonneg fun _ => abs_nonneg _)
  have hM : 0 ≤ M := measureReal_nonneg
  have hD : ∀ x ∈ B, ∀ t, |D (x,t)| ≤ A := by
    intro x hx t
    exact (PParabolic.Capacity.Internal.Necessity.compactPotential_double_kernel_pointwise_bounds hn p hp d κ hκ hcκ hκn hκi x hx t).2
  have hDT : ∀ T x t, |DT T (x,t)| ≤ A := by
    intro T x t
    exact compactPotential_truncated_double_derivative_bound hn p hp d x d.bottom T κ hκ hcκ hκn hκi t
  have hTail : Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => P (x,t)) '' B)) atTop (𝓝 0) :=
    (PParabolic.Capacity.Internal.Necessity.compact_potential_actual_tail_sup_tendsto_zero hn p hp d).2
  have hBounds := (PParabolic.Capacity.Internal.Necessity.compact_potential_continuous_bounded_tail hn p hp d).2
  apply Metric.tendsto_atTop.mpr
  intro η hη
  let δ : ℝ := η / (2*(2*A+1)*(M+1)*(2*eps+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T₀,hT₀⟩ := Metric.tendsto_atTop.mp hTail δ hδ
  let T₁ := max T₀ d.top + 2*eps + 1
  refine ⟨T₁,?_⟩
  intro T hTT
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo (T-2*eps) T
  have hQbound : Bornology.IsBounded Q := (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod
    (Metric.isBounded_Ioo _ _)
  let ν := volume.restrict Q
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hQbound.measure_lt_top.ne
  have hmeasure : ν.real univ = M*(2*eps) := by
    dsimp [ν,Measure.real,M,Q]
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ T-(T-2*eps))]
    ring
  have hpoint : ∀ᵐ z ∂ν, ‖P z * (DT T z-D z)‖ ≤ δ*(2*A) := by
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet.prod measurableSet_Ioo)] with z hz
    have ht₀ : T₀ ≤ z.2 := by dsimp [T₁] at hTT; have := le_max_left T₀ d.top; linarith [hz.2.1]
    have httop : d.top < z.2 := by dsimp [T₁] at hTT; have := le_max_right T₀ d.top; linarith [hz.2.1]
    have hp0 := (hBounds z ⟨hz.1,httop⟩).1
    have hbd : BddAbove ((fun x : PParabolic.Space n => P (x,z.2)) '' B) := by
      refine ⟨d.height,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact (hBounds (y,z.2) ⟨hy,httop⟩).2
    have hle : P z ≤ sSup ((fun x : PParabolic.Space n => P (x,z.2)) '' B) :=
      le_csSup hbd ⟨z.1,hz.1,by simp⟩
    have hsmall : |sSup ((fun x : PParabolic.Space n => P (x,z.2)) '' B)| < δ := by
      simpa only [Real.dist_eq,sub_zero] using hT₀ z.2 ht₀
    have hpδ : |P z| ≤ δ := by rw [abs_of_nonneg hp0]; exact (hle.trans_lt (abs_lt.mp hsmall).2).le
    have hdiff : |DT T z-D z| ≤ 2*A := by
      have h := abs_sub (DT T z) (D z)
      have h₁ := hDT T z.1 z.2
      have h₂ := hD z.1 hz.1 z.2
      linarith
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hpδ hdiff (abs_nonneg _) hδ.le
  have hnorm := norm_integral_le_of_norm_le_const (μ := ν) hpoint
  rw [hmeasure] at hnorm
  have hprod : (2*A)*M*(2*eps) ≤ (2*A+1)*(M+1)*(2*eps+1) := by
    have hAM : 0 ≤ (2*A)*M := mul_nonneg (by linarith) hM
    have hAe : 0 ≤ (2*A)*(2*eps) := mul_nonneg (by linarith) (by linarith)
    have hMe : 0 ≤ M*(2*eps) := mul_nonneg hM (by linarith)
    nlinarith [hAM,hAe,hMe]
  have hδeq : δ * (2*(2*A+1)*(M+1)*(2*eps+1)) = η := by dsimp [δ]; field_simp
  rw [Real.dist_eq,sub_zero]
  change |∫ z, P z * (DT T z-D z) ∂ν| < η
  rw [← Real.norm_eq_abs]
  have hineq : δ*(2*A)*(M*(2*eps)) ≤ δ*((2*A+1)*(M+1)*(2*eps+1)) := by nlinarith
  nlinarith
/-- The full finite-cylinder truncation error vanishes as its terminal
endpoint tends to infinity. -/
private theorem compactPotential_truncation_finite_cylinder_error
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (eps : ℝ) (heps : 0 < eps)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (hκsupp : tsupport κ ⊆ Icc (-eps) eps) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
    let DT : ℝ → PParabolic.Space n × ℝ → ℝ := fun T z => ∫ v : ℝ,
      (∫ u : ℝ, (Icc d.bottom T).indicator (fun u => P (z.1,u)) u * κ (v-u)) * deriv κ (z.2-v)
    Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
      P z * (DT T z-D z)) atTop (𝓝 0) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
  let DT : ℝ → PParabolic.Space n × ℝ → ℝ := fun T z => ∫ v : ℝ,
    (∫ u : ℝ, (Icc d.bottom T).indicator (fun u => P (z.1,u)) u * κ (v-u)) * deriv κ (z.2-v)
  have hlim := compactPotential_truncation_terminal_collar_error hn p hp d eps heps κ hκ hcκ hκn hκi
  dsimp only at hlim
  change Tendsto (fun T => ∫ z in B ×ˢ Ioo (T-2*eps) T,
    P z * (DT T z-D z)) atTop (𝓝 0) at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (d.bottom+2*eps)] with T hT
  let U : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo d.bottom T
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo (T-2*eps) T
  let F : PParabolic.Space n × ℝ → ℝ := fun z => P z * (DT T z-D z)
  have hQm : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet.prod measurableSet_Ioo
  have hUm : MeasurableSet U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet.prod measurableSet_Ioo
  have hsub : Q ⊆ U := by
    intro z hz
    exact ⟨hz.1,by linarith [hz.2.1],hz.2.2⟩
  have hpoint : ∀ᵐ z ∂volume.restrict U, F z = Q.indicator F z := by
    filter_upwards [ae_restrict_mem hUm] with z hz
    by_cases hq : z ∈ Q
    · exact (indicator_of_mem hq F).symm
    · rw [indicator_of_notMem hq]
      have ht : z.2 ≤ T-2*eps := by
        by_contra hnot
        have : z ∈ Q := ⟨hz.1,lt_of_not_ge hnot,hz.2.2⟩
        exact hq this
      have hd := compactPotential_truncated_derivative_eq_before_terminal p d z.1 T eps κ hκsupp z.2 ht
      have hEP : E = P := funext fun z => (compactPotential_global_zeroTimeExtension_eq p d z).symm
      have hd' : DT T z = D z := by simpa only [DT,D,hEP] using hd
      simp only [F,hd',sub_self,mul_zero]
  change (∫ z in Q, F z) = ∫ z in U, F z
  calc
    _ = ∫ z in U, Q.indicator F z := by
      rw [integral_indicator hQm,Measure.restrict_restrict_of_subset hsub]
    _ = _ := (integral_congr_ae hpoint).symm
/-- The finite-cylinder pairing with the literal truncated double
 convolution vanishes. -/
private theorem compactPotential_finite_cylinder_double_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (T : ℝ)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1) (heven : ∀ t, κ (-t) = κ t) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let DT : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, (Icc d.bottom T).indicator (fun u => P (z.1,u)) u * κ (v-u)) * deriv κ (z.2-v)
    Integrable (fun z => P z * DT z) (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T)) ∧
    (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, P z * DT z) = 0 := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let I : Set ℝ := Ioo d.bottom T
  let J : Set ℝ := Icc d.bottom T
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ u : ℝ, J.indicator (fun u => P (z.1,u)) u * κ (z.2-u)
  let DT : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ, V (z.1,v) * deriv κ (z.2-v)
  let F : PParabolic.Space n × ℝ → ℝ := fun z => P z * DT z
  have hPm : Measurable P := PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable p d
  have hf : Measurable (fun z : (PParabolic.Space n × ℝ) × ℝ => J.indicator (fun u => P (z.1.1,u)) z.2) := by
    have hm : Measurable (fun z : (PParabolic.Space n × ℝ) × ℝ => P (z.1.1,z.2)) :=
      hPm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hset : MeasurableSet {z : (PParabolic.Space n × ℝ) × ℝ | z.2 ∈ J} := measurable_snd measurableSet_Icc
    convert hm.indicator hset using 1
    funext z
    by_cases hz : z.2 ∈ J <;> simp [Set.indicator, hz]
  have hinner : Measurable V := by
    have hm : Measurable (fun z : (PParabolic.Space n × ℝ) × ℝ =>
        J.indicator (fun u => P (z.1.1,u)) z.2 * κ (z.1.2-z.2)) :=
      hf.mul (hκ.continuous.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hDTm : Measurable DT := by
    have hm : Measurable (fun z : (PParabolic.Space n × ℝ) × ℝ =>
        V (z.1.1,z.2) * deriv κ (z.1.2-z.2)) :=
      (hinner.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((hκ.continuous_deriv (by norm_num)).measurable.comp
          ((measurable_snd.comp measurable_fst).sub measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hFm : Measurable F := hPm.mul hDTm
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ I
  have hQbound : Bornology.IsBounded Q := (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (Metric.isBounded_Ioo _ _)
  let μ := volume.restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hQbound.measure_lt_top.ne
  let A : ℝ := d.height * ∫ u : ℝ, |deriv κ u|
  have hFlp : MemLp F 1 μ := by
    apply MemLp.of_bound hFm.aestronglyMeasurable (d.height*A)
    filter_upwards with z
    have hpz := PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_bounds hn p (Or.inr hp) d z
    have hdz := compactPotential_truncated_double_derivative_bound hn p hp d z.1 d.bottom T κ hκ hcκ hκn hκi z.2
    change ‖P z * DT z‖ ≤ d.height*A
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hpz.1]
    exact mul_le_mul hpz.2 hdz (abs_nonneg _) d.height_pos.le
  have hFi : Integrable F μ := memLp_one_iff_integrable.mp hFlp
  refine ⟨hFi,?_⟩
  have hprod : μ = (volume.restrict B).prod (volume.restrict I) := by
    dsimp only [μ,Q]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  rw [hprod] at hFi
  have hzero (x : PParabolic.Space n) : (∫ t in I, F (x,t)) = 0 := by
    have h := compactPotential_finite_interval_double_pairing hn p hp d x T κ hκ hcκ hκn heven
    dsimp only at h
    rw [integral_Icc_eq_integral_Ioo] at h
    exact h
  change (∫ z, F z ∂μ) = 0
  rw [hprod, integral_prod F hFi]
  simp only [hzero,integral_zero]
/-- The actual compact potential has zero symmetric time pairing in the
 terminal-cutoff limit, with the literal double-kernel derivative. -/
private theorem compactPotential_symmetric_time_pairing_cutoff_limit
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (eps : ℝ) (heps : 0 < eps)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1) (heven : ∀ t, κ (-t) = κ t)
    (hκsupp : tsupport κ ⊆ Icc (-eps) eps) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
    (∀ T : ℝ, Integrable (fun z => P z * D z)
      (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T))) ∧
    Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T,
      P z * D z) atTop (𝓝 0) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
  let DT : ℝ → PParabolic.Space n × ℝ → ℝ := fun T z => ∫ v : ℝ,
    (∫ u : ℝ, (Icc d.bottom T).indicator (fun u => P (z.1,u)) u * κ (v-u)) * deriv κ (z.2-v)
  have hEP : E = P := funext fun z => (compactPotential_global_zeroTimeExtension_eq p d z).symm
  have hPm : Measurable P := PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable p d
  have hVm : Measurable (fun z : PParabolic.Space n × ℝ => ∫ u : ℝ, P (z.1,u) * κ (z.2-u)) := by
    have hm : Measurable (fun z : (PParabolic.Space n × ℝ) × ℝ =>
        P (z.1.1,z.2) * κ (z.1.2-z.2)) :=
      (hPm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hκ.continuous.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hDm : Measurable D := by
    have hm : Measurable (fun z : (PParabolic.Space n × ℝ) × ℝ =>
        (∫ u : ℝ, P (z.1.1,u) * κ (z.2-u)) * deriv κ (z.1.2-z.2)) :=
      (hVm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((hκ.continuous_deriv (by norm_num)).measurable.comp
          ((measurable_snd.comp measurable_fst).sub measurable_snd))
    have hstrong : StronglyMeasurable (Function.uncurry (fun z : PParabolic.Space n × ℝ => fun v : ℝ =>
        (∫ u : ℝ, P (z.1,u) * κ (v-u)) * deriv κ (z.2-v))) := hm.stronglyMeasurable
    have hh := (hstrong.integral_prod_right (ν := (volume : Measure ℝ))).measurable
    simpa only [D,hEP] using hh
  let A : ℝ := d.height * ∫ u : ℝ, |deriv κ u|
  have hactual (T : ℝ) : Integrable (fun z => P z * D z)
      (volume.restrict (B ×ˢ Ioo d.bottom T)) := by
    let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo d.bottom T
    let μ := volume.restrict Q
    have hQbound : Bornology.IsBounded Q := (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (Metric.isBounded_Ioo _ _)
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hQbound.measure_lt_top.ne
    have hlp : MemLp (fun z => P z * D z) 1 μ := by
      apply MemLp.of_bound (hPm.mul hDm).aestronglyMeasurable (d.height*A)
      filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet.prod measurableSet_Ioo)] with z hz
      have hpz := PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_bounds hn p (Or.inr hp) d z
      change 0 ≤ P z ∧ P z ≤ d.height at hpz
      have hdz := (PParabolic.Capacity.Internal.Necessity.compactPotential_double_kernel_pointwise_bounds hn p hp d κ hκ hcκ hκn hκi z.1 hz.1 z.2).2
      change |D z| ≤ A at hdz
      change ‖P z * D z‖ ≤ d.height*A
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hpz.1]
      exact mul_le_mul hpz.2 hdz (abs_nonneg _) d.height_pos.le
    exact memLp_one_iff_integrable.mp hlp
  refine ⟨hactual,?_⟩
  have herror := compactPotential_truncation_finite_cylinder_error hn p hp d eps heps κ hκ hcκ hκn hκi hκsupp
  change Tendsto (fun T => ∫ z in B ×ˢ Ioo d.bottom T, P z * (DT T z-D z)) atTop (𝓝 0) at herror
  have hneg : Tendsto (fun T => -(∫ z in B ×ˢ Ioo d.bottom T, P z * (DT T z-D z))) atTop (𝓝 0) := by
    simpa only [neg_zero] using herror.neg
  apply hneg.congr'
  filter_upwards with T
  have hfinite := compactPotential_finite_cylinder_double_pairing hn p hp d T κ hκ hcκ hκn hκi heven
  change Integrable (fun z => P z * DT T z) (volume.restrict (B ×ˢ Ioo d.bottom T)) ∧
    (∫ z in B ×ˢ Ioo d.bottom T, P z * DT T z) = 0 at hfinite
  have heq : (fun z => P z * (DT T z-D z)) =
      (fun z => P z * DT T z) - (fun z => P z * D z) := by
    funext z
    simp only [Pi.sub_apply,mul_sub]
  have herr : (∫ z in B ×ˢ Ioo d.bottom T, P z * (DT T z-D z)) =
      -(∫ z in B ×ˢ Ioo d.bottom T, P z * D z) := by
    rw [heq]
    change (∫ z in B ×ˢ Ioo d.bottom T, P z * DT T z - P z * D z) = _
    rw [integral_sub hfinite.1 (hactual T),hfinite.2,zero_sub]
  change -(∫ z in B ×ˢ Ioo d.bottom T, P z * (DT T z-D z)) =
    ∫ z in B ×ˢ Ioo d.bottom T, P z * D z
  rw [herr,neg_neg]
/-- The source symmetric time pairing cancels with a constructed terminal
cutoff, including its transition-error limit. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_constructed_cutoff_cancellation
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (eps : ℝ) (heps : 0 < eps)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1) (heven : ∀ t, κ (-t) = κ t)
    (hκsupp : tsupport κ ⊆ Icc (-eps) eps) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
    (∀ T : ℝ, Integrable (fun z => P z * D z)
      (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T))) ∧
    Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T, P z * D z) atTop (𝓝 0) ∧
    ∃ chi : ℝ → ℝ → ℝ,
      (∀ T, ContDiff ℝ (⊤ : ℕ∞) (chi T)) ∧
      (∀ T t, t ≤ T → chi T t = 1) ∧
      (∀ T t, T+1 ≤ t → chi T t = 0) ∧
      (∀ T t, |deriv (chi T) t| ≤ 2) ∧
      Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo T (T+1),
        (chi T z.2-1) * (P z * D z)) atTop (𝓝 0) ∧
      Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (T+1),
        chi T z.2 * (P z * D z)) atTop (𝓝 0) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
  obtain ⟨hi,hlim⟩ := Wiener.Necessity.compactPotential_symmetric_time_pairing_cutoff_limit
    hn p hp d eps heps κ hκ hcκ hκn hκi heven hκsupp
  obtain ⟨chi,hsm,hleft,hright,hder,herr⟩ := Wiener.Necessity.compact_potential_symmetric_constructed_cutoff_error
    hn p hp d κ hκ hcκ hκn hκi
  have hbound := PParabolic.Capacity.Internal.Necessity.terminal_cutoff_abs_le_two chi hsm hleft hright hder
  have hshift : Tendsto (fun T => ∫ z in B ×ˢ Ioo d.bottom (T+1), P z * D z) atTop (𝓝 0) :=
    hlim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hsum : Tendsto (fun T => (∫ z in B ×ˢ Ioo d.bottom (T+1), P z * D z) +
      ∫ z in B ×ˢ Ioo T (T+1), (chi T z.2-1)*(P z*D z)) atTop (𝓝 0) := by
    simpa only [add_zero] using hshift.add herr
  refine ⟨hi,hlim,chi,hsm,hleft,hright,hder,herr,?_⟩
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop d.bottom] with T hT
  exact (PParabolic.Capacity.Internal.Necessity.terminal_cutoff_integral_decomposition B (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
    d.bottom T hT (fun z => P z*D z) (chi T) (hsm T).continuous (hbound T) (hleft T)
    (hi (T+1))).symm
end Wiener.Necessity











public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_potential_symmetric_cutoff_derivative_error
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (chi : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hchi : ∀ T t, |chi T t| ≤ C) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * κ (z.2-v)
    Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo T (T+1),
      chi T z.2 * (P z * Dt z)) atTop (𝓝 0) := by
  dsimp only
  let B := PParabolic.euclideanBall (n := n) d.radius
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (v-u)) * κ (z.2-v)
  let A : ℝ := d.height
  have hA : 0 ≤ A := d.height_pos.le
  have hD : ∀ x ∈ B, ∀ t, |Dt (x,t)| ≤ A := by
    intro x hx t
    exact (PParabolic.Capacity.Internal.Necessity.compactPotential_double_kernel_pointwise_bounds hn p hp d κ hκ hcκ hκn hκi x hx t).1
  have hTail : Tendsto (fun t : ℝ => sSup ((fun x : PParabolic.Space n => P (x,t)) '' B)) atTop (𝓝 0) :=
    (PParabolic.Capacity.Internal.Necessity.compact_potential_actual_tail_sup_tendsto_zero hn p hp d).2
  have hBounds := (PParabolic.Capacity.Internal.Necessity.compact_potential_continuous_bounded_tail hn p hp d).2
  apply PParabolic.Capacity.Internal.Necessity.bounded_transition_integral_tendsto_zero B (PParabolic.Analysis.isBounded_euclideanBall d.radius)
    (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet (fun z => P z * Dt z) chi C hC hchi
  intro ε hε
  obtain ⟨T₀,hT₀⟩ := Metric.tendsto_atTop.mp hTail (ε/(A+1)) (by positivity)
  filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop d.top] with t ht₀ htt x hx
  have hp0 := (hBounds (x,t) ⟨hx,htt⟩).1
  have hbd : BddAbove ((fun x : PParabolic.Space n => P (x,t)) '' B) := by
    refine ⟨d.height,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (hBounds (y,t) ⟨hy,htt⟩).2
  have hle : P (x,t) ≤ sSup ((fun x : PParabolic.Space n => P (x,t)) '' B) :=
    le_csSup hbd ⟨x,hx,rfl⟩
  have hsmall : |sSup ((fun x : PParabolic.Space n => P (x,t)) '' B)| < ε/(A+1) := by
    simpa only [Real.dist_eq,sub_zero] using hT₀ t ht₀
  have hpbound : |P (x,t)| ≤ ε/(A+1) := by
    rw [abs_of_nonneg hp0]
    exact (hle.trans_lt (abs_lt.mp hsmall).2).le
  rw [abs_mul]
  have hmul := mul_le_mul hpbound (hD x hx t) (abs_nonneg _) (div_nonneg hε.le (by positivity : 0 ≤ A+1))
  have heq : ε/(A+1) * (A+1) = ε := by field_simp
  have hlt : ε/(A+1)*A ≤ ε/(A+1)*(A+1) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by positivity))
  linarith

/-- One constructed cutoff controls both symmetric time terms at the source. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_terminal_time_terms
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (eps : ℝ) (heps : 0 < eps)
    (κ : ℝ → ℝ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1) (heven : ∀ t, κ (-t) = κ t)
    (hκsupp : tsupport κ ⊆ Icc (-eps) eps) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * κ (z.2-v)
    let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ v : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (v-u)) * deriv κ (z.2-v)
    ∃ chi : ℝ → ℝ → ℝ,
      (∀ T, ContDiff ℝ (⊤ : ℕ∞) (chi T)) ∧
      (∀ T t, t ≤ T → chi T t = 1) ∧
      (∀ T t, T+1 ≤ t → chi T t = 0) ∧
      (∀ T t, |deriv (chi T) t| ≤ 2) ∧
      Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (T+1),
        chi T z.2 * (P z * D z)) atTop (𝓝 0) ∧
      Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo T (T+1),
        deriv (chi T) z.2 * (P z * V z)) atTop (𝓝 0) := by
  obtain ⟨_hi,_hlim,chi,hsm,hleft,hright,hder,_herr,hcut⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_constructed_cutoff_cancellation hn p hp d eps heps
      κ hκ hcκ hκn hκi heven hκsupp
  refine ⟨chi,hsm,hleft,hright,hder,hcut,?_⟩
  exact PParabolic.Capacity.Internal.Necessity.compact_potential_symmetric_cutoff_derivative_error hn p hp d κ hκ hcκ hκn hκi
    (fun T t => deriv (chi T) t) 2 (by norm_num) hder
end Wiener.Necessity
