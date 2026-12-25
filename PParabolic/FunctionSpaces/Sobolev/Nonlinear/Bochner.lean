/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Test
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Spatial
end Wiener.LocalEnergy.Nonlinear.Spatial


/-! Actual Bochner nonlinear tests from full Sobolev energy profiles. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Wiener.LocalEnergy.Nonlinear.Spatial

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}

private theorem pair_norm_le (w : PParabolic.FunctionSpaces.SobolevLpPair p D) : ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ := by
  have heq : w = WithLp.toLp p.q (w.fst, (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))) +
      WithLp.toLp p.q ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)), w.snd) := by
    apply WithLp.ofLp_injective p.q
    exact Prod.ext (by simp) (by simp)
  calc
    ‖w‖ = ‖WithLp.toLp p.q (w.fst, (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))) +
      WithLp.toLp p.q ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)), w.snd)‖ := congrArg norm heq
    _ ≤ ‖WithLp.toLp p.q (w.fst, (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)))‖ +
      ‖WithLp.toLp p.q ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)), w.snd)‖ := norm_add_le _ _
    _ = ‖w.fst‖ + ‖w.snd‖ := by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

/-- An affine growth estimate, retaining the spatial norm of the constant G(0).
This is not a Lipschitz estimate for Sobolev differences. -/
private theorem composition_growth (hb : Bornology.IsBounded D) (G : ℝ → ℝ)
    (hG : ContDiff ℝ 1 G) {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : PParabolic.Sobolev p ho,
      ‖PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z‖ ≤ (2 * A) * ‖z‖ + B := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let c : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := (memLp_const (G 0)).toLp (fun _ => G 0)
  refine ⟨‖c‖, norm_nonneg _, fun z => ?_⟩
  have hA0 := PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA
  have hv : ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.fst - c‖ ≤ A * ‖z.val.fst‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb G hG hA z,
      (memLp_const (G 0) : MemLp (fun _ : PParabolic.Space n => G 0) p.q (PParabolic.FunctionSpaces.spatialMeasure D)).coeFn_toLp,
      Lp.coeFn_sub (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.fst c] with x hx hc hsub
    rw [hsub, Pi.sub_apply, hx, hc]
    have ht := (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hA).dist_le_mul (z.val.fst x) 0
    simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs, Real.coe_toNNReal _ hA0] using ht
  have hv' : ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.fst‖ ≤ A * ‖z.val.fst‖ + ‖c‖ := by
    calc
      _ = ‖((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.fst - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.fst - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ A * ‖z.val.fst‖ + ‖c‖ := add_le_add hv le_rfl
  have hg : ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.snd‖ ≤ A * ‖z.val.snd‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb G hG hA z] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)
  calc
    _ ≤ ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.fst‖ +
      ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z).val.snd‖ := pair_norm_le _
    _ ≤ (A * ‖z.val.fst‖ + ‖c‖) + A * ‖z.val.snd‖ := add_le_add hv' hg
    _ ≤ (A * ‖z‖ + ‖c‖) + A * ‖z‖ := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ z.val) hA0) le_rfl)
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ z.val) hA0)
    _ = (2 * A) * ‖z‖ + ‖c‖ := by ring

/-- Strong measurability and affine growth produce genuine Sobolev-valued
Bochner membership on every finite time measure. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_composition {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (hb : Bornology.IsBounded D) (G : ℝ → ℝ)
    (hG : ContDiff ℝ 1 G) {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A)
    {z : α → PParabolic.Sobolev p ho} (hz : MemLp z p.q μ) :
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA (z t)) p.q μ := by
  obtain ⟨B, hB, hgrowth⟩ := Wiener.LocalEnergy.Nonlinear.Spatial.composition_growth (p := p) (ho := ho) hb G hG hA
  apply ((hz.norm.const_mul (2 * A)).add (memLp_const B)).of_le
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.continuous_composition hb G hG hA).comp_aestronglyMeasurable hz.aestronglyMeasurable)
  filter_upwards with t
  simpa only [Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (PParabolic.FunctionSpaces.Internal.deriv_bound_nonneg hA)) (norm_nonneg _)) hB)] using hgrowth (z t)

private theorem continuous_test (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) :
    Continuous (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test (p := p) (ho := ho) hn hb q hq hcq hsq G hG hA) :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb q hq hcq hsq).continuous.comp
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.continuous_composition hb G hG hA)

/-- The actual Dirichlet test has Bochner membership from full energy data;
no nonlinear profile measurability or gradient membership is supplied. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_test {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A)
    {z : α → PParabolic.Sobolev p ho} (hz : MemLp z p.q μ) :
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq G hG hA (z t)) p.q μ :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb q hq hcq hsq).comp_memLp'
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_composition hb G hG hA hz)

/-- Original full-energy witnesses internally produce the nonlinear V test,
Bochner membership, H sharing, and the literal physical product gradient. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.fullEnergy_test {hn : 2 ≤ n} (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ}
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) :
    let w := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq G hG hA (z t)
    MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * G (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x)) ∧
      (∀ t, (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (q x * deriv G ((z t).val.fst x)) • (z t).val.snd x +
          G ((z t).val.fst x) • PParabolic.FunctionSpaces.smoothSpatialGradient q x) := by
  dsimp only
  refine ⟨PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_test hn hb q hq hcq hsq G hG hA he.1, ?_,
    fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae hn hb q hq hcq hsq G hG hA (z t)⟩
  filter_upwards [he.2.2.1] with t ht
  filter_upwards [(PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq G hG hA (z t)).toValueLp_ae hp,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb q hq hcq hsq G hG hA (z t), ht] with x hh hw hz
  exact hh.trans (hw.trans (congrArg (fun r : ℝ => q x * G r) hz))

end Wiener.LocalEnergy.Nonlinear.Spatial
