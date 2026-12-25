/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Bochner
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Spatial
end Wiener.LocalEnergy.Nonlinear.Spatial


/-! Parameter-dependent compact C1 localization. The regularity premise is
continuity of cutoff values and actual physical gradients in uniform norm.
No common compact support is imposed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff BoundedContinuousFunction
namespace Wiener.LocalEnergy.Nonlinear.Spatial


variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}

/-- Quantitative operator continuity in the cutoff and its physical gradient. -/
private theorem norm_cutoffMultiplier_sub_le (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q r : PParabolic.Space n →ᵇ ℝ) (dq dr : PParabolic.Space n →ᵇ PParabolic.HilbertVec n)
    (hq : ContDiff ℝ 1 (q : PParabolic.Space n → ℝ)) (hr : ContDiff ℝ 1 (r : PParabolic.Space n → ℝ))
    (hcq : HasCompactSupport (q : PParabolic.Space n → ℝ))
    (hcr : HasCompactSupport (r : PParabolic.Space n → ℝ))
    (hsq : tsupport (q : PParabolic.Space n → ℝ) ⊆ D)
    (hsr : tsupport (r : PParabolic.Space n → ℝ) ⊆ D)
    (hdq : ∀ x, dq x = PParabolic.FunctionSpaces.smoothSpatialGradient q x)
    (hdr : ∀ x, dr x = PParabolic.FunctionSpaces.smoothSpatialGradient r x) :
    ‖PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier (p := p) (ho := ho) hn hb q hq hcq hsq -
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb r hr hcr hsr‖ ≤
      ‖q-r‖ + ‖dq-dr‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  have hf : MemLp (fun x => (q x-r x) • z.val.snd x) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply (Lp.memLp z.val.snd).of_le_mul (c := ‖q-r‖)
      (((q-r).continuous.comp_aestronglyMeasurable aestronglyMeasurable_id).smul
        (Lp.aestronglyMeasurable z.val.snd))
    filter_upwards with x
    change ‖(q x-r x) • z.val.snd x‖ ≤ ‖q-r‖ * ‖z.val.snd x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((q-r).norm_coe_le_norm x) (norm_nonneg _)
  have hg : MemLp (fun x => z.val.fst x • (dq x-dr x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    apply (Lp.memLp z.val.fst).of_le_mul (c := ‖dq-dr‖)
      ((Lp.aestronglyMeasurable z.val.fst).smul
        ((dq-dr).continuous.comp_aestronglyMeasurable aestronglyMeasurable_id))
    filter_upwards with x
    change ‖z.val.fst x • (dq x-dr x)‖ ≤ ‖dq-dr‖ * ‖z.val.fst x‖
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((dq-dr).norm_coe_le_norm x) (norm_nonneg _)
  let f := hf.toLp (fun x => (q x-r x) • z.val.snd x)
  let g := hg.toLp (fun x => z.val.fst x • (dq x-dr x))
  have hfn : ‖f‖ ≤ ‖q-r‖ * ‖z.val.snd‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hf.coeFn_toLp] with x hx
    change ‖f x‖ ≤ _
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right ((q-r).norm_coe_le_norm x) (norm_nonneg _)
  have hgn : ‖g‖ ≤ ‖dq-dr‖ * ‖z.val.fst‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hg.coeFn_toLp] with x hx
    change ‖g x‖ ≤ _
    rw [hx, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((dq-dr).norm_coe_le_norm x) (norm_nonneg _)
  let Lq := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier (p := p) (ho := ho) hn hb q hq hcq hsq
  let Lr := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier (p := p) (ho := ho) hn hb r hr hcr hsr
  have heq : (Lq z - Lr z).gradientLp = f+g := by
    rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub]
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_gradient_ae hn hb q hq hcq hsq z,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_gradient_ae hn hb r hr hcr hsr z,
      Lp.coeFn_sub (Lq z).gradientLp (Lr z).gradientLp,
      Lp.coeFn_add f g, hf.coeFn_toLp, hg.coeFn_toLp] with x hqv hrv hsub hadd hfx hgx
    change (Lq z).gradientLp x = _ at hqv
    change (Lr z).gradientLp x = _ at hrv
    rw [hsub, hadd, Pi.sub_apply, Pi.add_apply, hqv, hrv, hfx, hgx, ← hdq, ← hdr]
    simp only [sub_smul, smul_sub]
    abel
  change ‖Lq z - Lr z‖ ≤ _
  calc
    _ = ‖f+g‖ := by rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient, heq]
    _ ≤ ‖f‖+‖g‖ := norm_add_le _ _
    _ ≤ ‖q-r‖*‖z.val.snd‖ + ‖dq-dr‖*‖z.val.fst‖ := add_le_add hfn hgn
    _ ≤ ‖q-r‖*‖z‖ + ‖dq-dr‖*‖z‖ := add_le_add
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ z.val) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ z.val) (norm_nonneg _))
    _ = (‖q-r‖+‖dq-dr‖)*‖z‖ := (add_mul _ _ _).symm

/-- Uniform C1 continuity of actual cutoffs yields operator-norm continuity
of their original full-Sobolev-to-Dirichlet multipliers. -/
private theorem continuous_cutoffMultiplier_family {ι : Type*} [TopologicalSpace ι]
    (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : ι → PParabolic.Space n →ᵇ ℝ) (dq : ι → PParabolic.Space n →ᵇ PParabolic.HilbertVec n)
    (hq : ∀ a, ContDiff ℝ 1 (q a : PParabolic.Space n → ℝ))
    (hcq : ∀ a, HasCompactSupport (q a : PParabolic.Space n → ℝ))
    (hsq : ∀ a, tsupport (q a : PParabolic.Space n → ℝ) ⊆ D)
    (hdq : ∀ a x, dq a x = PParabolic.FunctionSpaces.smoothSpatialGradient (q a) x)
    (hqc : Continuous q) (hdqc : Continuous dq) :
    Continuous (fun a => PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier
      (p := p) (ho := ho) hn hb (q a) (hq a) (hcq a) (hsq a)) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt]
  apply (tendsto_iff_norm_sub_tendsto_zero
    (E := PParabolic.Sobolev p ho →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)).mpr
  have ht := (((hqc.tendsto a).sub_const (q a)).norm).add
    (((hdqc.tendsto a).sub_const (dq a)).norm)
  let L : ι → (PParabolic.Sobolev p ho →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) := fun e =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb (q e) (hq e) (hcq e) (hsq e)
  have hnonneg (e : ι) : (0 : ℝ) ≤ ‖L e-L a‖ := norm_nonneg (L e-L a)
  have hbound (e : ι) : ‖L e-L a‖ ≤ ‖q e-q a‖ + ‖dq e-dq a‖ :=
    norm_cutoffMultiplier_sub_le hn hb (q e) (q a) (dq e) (dq a)
      (hq e) (hq a) (hcq e) (hcq a) (hsq e) (hsq a) (hdq e) (hdq a)
  have hlim : Tendsto (fun e => ‖q e-q a‖ + ‖dq e-dq a‖) (𝓝 a) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_add] using ht
  exact squeeze_zero hnonneg hbound hlim

/-- Joint continuity in the cutoff parameter and the full original Sobolev
state; gradient-norm Dirichlet topology is the actual output topology. -/
private theorem continuous_test_family {ι : Type*} [TopologicalSpace ι]
    (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : ι → PParabolic.Space n →ᵇ ℝ) (dq : ι → PParabolic.Space n →ᵇ PParabolic.HilbertVec n)
    (hq : ∀ a, ContDiff ℝ 1 (q a : PParabolic.Space n → ℝ))
    (hcq : ∀ a, HasCompactSupport (q a : PParabolic.Space n → ℝ))
    (hsq : ∀ a, tsupport (q a : PParabolic.Space n → ℝ) ⊆ D)
    (hdq : ∀ a x, dq a x = PParabolic.FunctionSpaces.smoothSpatialGradient (q a) x)
    (hqc : Continuous q) (hdqc : Continuous dq)
    (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G) {A : ℝ}
    (hA : ∀ s, |deriv G s| ≤ A) :
    Continuous (fun az : ι × PParabolic.Sobolev p ho =>
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q az.1) (hq az.1) (hcq az.1) (hsq az.1) G hG hA az.2) :=
  ((continuous_cutoffMultiplier_family hn hb q dq hq hcq hsq hdq hqc hdqc).comp
    continuous_fst).clm_apply ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.continuous_composition hb G hG hA).comp continuous_snd)

/-- A continuous regular cutoff family on a compact parameter space gives
actual Bochner Dirichlet tests of every full energy profile. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_test_family {ι α : Type*} [TopologicalSpace ι] [CompactSpace ι]
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : ι → PParabolic.Space n →ᵇ ℝ) (dq : ι → PParabolic.Space n →ᵇ PParabolic.HilbertVec n)
    (hq : ∀ a, ContDiff ℝ 1 (q a : PParabolic.Space n → ℝ))
    (hcq : ∀ a, HasCompactSupport (q a : PParabolic.Space n → ℝ))
    (hsq : ∀ a, tsupport (q a : PParabolic.Space n → ℝ) ⊆ D)
    (hdq : ∀ a x, dq a x = PParabolic.FunctionSpaces.smoothSpatialGradient (q a) x)
    (hqc : Continuous q) (hdqc : Continuous dq)
    (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G) {A : ℝ}
    (hA : ∀ s, |deriv G s| ≤ A) {a : α → ι}
    (ha : AEStronglyMeasurable a μ) {z : α → PParabolic.Sobolev p ho}
    (hz : MemLp z p.q μ) :
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q (a t)) (hq (a t)) (hcq (a t)) (hsq (a t))
      G hG hA (z t)) p.q μ := by
  let L := fun a => PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier
    (p := p) (ho := ho) hn hb (q a) (hq a) (hcq a) (hsq a)
  have hLc : Continuous L :=
    Wiener.LocalEnergy.Nonlinear.Spatial.continuous_cutoffMultiplier_family hn hb q dq hq hcq hsq hdq hqc hdqc
  have hnorm : Continuous (fun a => ‖L a‖) :=
    (continuous_norm (E := PParabolic.Sobolev p ho →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)).comp hLc
  obtain ⟨C, hC⟩ := (isCompact_range hnorm).bddAbove
  apply (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_composition hb G hG hA hz).of_le_mul (c := C)
    ((Wiener.LocalEnergy.Nonlinear.Spatial.continuous_test_family hn hb q dq hq hcq hsq hdq hqc hdqc G hG hA).comp_aestronglyMeasurable
      (ha.prodMk hz.aestronglyMeasurable))
  filter_upwards with t
  exact (L (a t)).le_of_opNorm_le (hC (mem_range_self (a t))) _

/-- Original full-energy data and a uniformly C1-continuous closed-time
cutoff path produce the true variable-cutoff test profile and its gradient.
Compact support is required separately at each time, not uniformly in time. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.fullEnergy_test_family {hn : 2 ≤ n} (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ}
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d)
    (q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n →ᵇ ℝ)
    (dq : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n →ᵇ PParabolic.HilbertVec n)
    (hq : ∀ a, ContDiff ℝ 1 (q a : PParabolic.Space n → ℝ))
    (hcq : ∀ a, HasCompactSupport (q a : PParabolic.Space n → ℝ))
    (hsq : ∀ a, tsupport (q a : PParabolic.Space n → ℝ) ⊆ D)
    (hdq : ∀ a x, dq a x = PParabolic.FunctionSpaces.smoothSpatialGradient (q a) x)
    (hqc : Continuous q) (hdqc : Continuous dq)
    (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G) {A : ℝ}
    (hA : ∀ s, |deriv G s| ≤ A) :
    let w := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (hq _) (hcq _) (hsq _) G hG hA (z t)
    MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x)) ∧
      (∀ t, (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x * deriv G ((z t).val.fst x)) • (z t).val.snd x +
          G ((z t).val.fst x) • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) := by
  dsimp only
  refine ⟨PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_test_family hn hb q dq hq hcq hsq hdq hqc hdqc G hG hA
    (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T).aestronglyMeasurable he.1, ?_, ?_⟩
  · filter_upwards [he.2.2.1] with t ht
    filter_upwards [(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq _) (hcq _) (hsq _)
      G hG hA (z t)).toValueLp_ae hp,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq _) (hcq _) (hsq _)
        G hG hA (z t), ht] with x hh hw hz
    exact hh.trans (hw.trans (congrArg (fun r : ℝ => q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x * G r) hz))
  · intro t
    simpa only [hdq] using
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq _) (hcq _) (hsq _)
        G hG hA (z t)

end Wiener.LocalEnergy.Nonlinear.Spatial
