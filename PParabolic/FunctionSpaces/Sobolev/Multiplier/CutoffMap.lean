/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Spatial
end Wiener.LocalEnergy.Spatial


/-! The literal compact C1 multiplier from full W1p to the original Dirichlet space. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Spatial

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_value (z : PParabolic.Sobolev p ho)
    {q : PParabolic.Space n → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    MemLp (fun x => q x * z.val.fst x) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
  PParabolic.FunctionSpaces.Internal.Replacement.Order.memLp_mul_continuous_compactSupport p (Lp.memLp z.val.fst)
    hq.continuous hcq

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_principal (z : PParabolic.Sobolev p ho)
    {q : PParabolic.Space n → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    MemLp (fun x => q x • z.val.snd x) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨C, hC⟩ := hq.continuous.norm.bddAbove_range_of_hasCompactSupport hcq.norm
  apply (Lp.memLp z.val.snd).of_le_mul (c := C)
    (hq.continuous.aestronglyMeasurable.smul (Lp.memLp z.val.snd).aestronglyMeasurable)
  filter_upwards with x
  change ‖q x • z.val.snd x‖ ≤ C * ‖z.val.snd x‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC (mem_range_self x)) (norm_nonneg _)

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_error (z : PParabolic.Sobolev p ho)
    {q : PParabolic.Space n → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    MemLp (fun x => z.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨C, hC⟩ := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hq).norm.bddAbove_range_of_hasCompactSupport
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcq).norm
  apply (Lp.memLp z.val.fst).of_le_mul (c := C)
    ((Lp.memLp z.val.fst).aestronglyMeasurable.smul (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hq).aestronglyMeasurable)
  filter_upwards with x
  change ‖z.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x‖ ≤ C * ‖z.val.fst x‖
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC (mem_range_self x)) (norm_nonneg _)

def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair (z : PParabolic.Sobolev p ho)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    PParabolic.FunctionSpaces.SobolevLpPair p D :=
  WithLp.toLp p.q
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_value z hq hcq).toLp (fun x => q x * z.val.fst x),
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_principal z hq hcq).add (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_error z hq hcq)).toLp
        (fun x => q x • z.val.snd x + z.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x))

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae (z : PParabolic.Sobolev p ho)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => q x * z.val.fst x :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_value z hq hcq).coeFn_toLp

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae (z : PParabolic.Sobolev p ho)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => q x • z.val.snd x + z.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x :=
  ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_principal z hq hcq).add (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_error z hq hcq)).coeFn_toLp

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_mem_sobolev (z : PParabolic.Sobolev p ho)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) : PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq ∈ PParabolic.FunctionSpaces.Internal.sobolevGraph p ho := by
  let u : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := z.val.fst
      grad := fun x i => z.val.snd x i
      memLp := Lp.memLp z.val.fst
      gradMemLp := fun i => (Lp.memLp z.val.snd).eval_piLp i
      hasWeakGradient := z.property }
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.local_weakGradient_mul_C1 p ho u hq hcq hsq))
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae z q hq hcq).symm)
  intro i
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae z q hq hcq] with x hx
  exact (congrArg (fun v : PParabolic.HilbertVec n => v i) hx).symm

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_mem_zeroTrace (z : PParabolic.Sobolev p ho)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) : PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq ∈ PParabolic.FunctionSpaces.zeroTraceGraph p ho := by
  apply PParabolic.Sobolev.mem_zeroTraceGraph_of_compact_ae_support p ho
    ⟨PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq, PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_mem_sobolev z q hq hcq hsq⟩ hcq.isCompact hsq
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae z q hq hcq] with x hx
  intro hxK
  rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]

/-- The entire original value/Euclidean-gradient pair is retained; zero trace
is proved using compact interior support and genuine smooth approximants. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (z : PParabolic.Sobolev p ho) : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  ⟨⟨PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq, PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_mem_zeroTrace z q hq hcq hsq⟩⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (z : PParabolic.Sobolev p ho) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hb q hq hcq hsq z).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => q x * z.val.fst x := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae z q hq hcq

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_gradient_ae (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (z : PParabolic.Sobolev p ho) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hb q hq hcq hsq z).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => q x • z.val.snd x + z.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae z q hq hcq

def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffLinear (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) : PParabolic.Sobolev p ho →ₗ[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p ho hb where
  toFun := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hb q hq hcq hsq
  map_add' z w := by
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq hcq hsq (z + w),
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq hcq hsq z,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq hcq hsq w,
      Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hb q hq hcq hsq z).scalarLp
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hb q hq hcq hsq w).scalarLp,
      Lp.coeFn_add z.val.fst w.val.fst] with x hsum hz hw hadd hzw
    change _ = ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hb q hq hcq hsq z).scalarLp +
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hb q hq hcq hsq w).scalarLp) x
    rw [hadd, Pi.add_apply, hz, hw, hsum]
    change q x * (z.val.fst + w.val.fst) x = _
    rw [hzw, Pi.add_apply, mul_add]
  map_smul' c z := by
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq hcq hsq (c • z),
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq hcq hsq z,
      Lp.coeFn_smul c (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hb q hq hcq hsq z).scalarLp,
      Lp.coeFn_smul c z.val.fst] with x hsmul hz hc hcz
    change _ = (c • (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement hn hb q hq hcq hsq z).scalarLp) x
    rw [hc, Pi.smul_apply, hz, hsmul]
    change q x * (c • z.val.fst) x = _
    rw [hcz, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffLinear_bound (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) :
    ∃ C : ℝ, ∀ z : PParabolic.Sobolev p ho, ‖PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffLinear hn hb q hq hcq hsq z‖ ≤ C * ‖z‖ := by
  obtain ⟨A, hA⟩ := hq.continuous.norm.bddAbove_range_of_hasCompactSupport hcq.norm
  obtain ⟨B, hB⟩ := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient hq).norm.bddAbove_range_of_hasCompactSupport
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcq).norm
  have hA0 : 0 ≤ A := (norm_nonneg (q 0)).trans (hA (mem_range_self 0))
  have hB0 : 0 ≤ B := (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient q 0)).trans (hB (mem_range_self 0))
  refine ⟨A + B, fun z => ?_⟩
  let f := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_principal z hq hcq).toLp (fun x => q x • z.val.snd x)
  let g := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_error z hq hcq).toLp (fun x => z.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x)
  have hf : ‖f‖ ≤ A * ‖z.val.snd‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_principal z hq hcq).coeFn_toLp] with x hx
    change ‖f x‖ ≤ A * ‖z.val.snd x‖
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right (hA (mem_range_self x)) (norm_nonneg _)
  have hg : ‖g‖ ≤ B * ‖z.val.fst‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_error z hq hcq).coeFn_toLp] with x hx
    change ‖g x‖ ≤ B * ‖z.val.fst x‖
    rw [hx, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB (mem_range_self x)) (norm_nonneg _)
  have heq : (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffLinear hn hb q hq hcq hsq z).gradientLp = f + g := by
    exact MemLp.toLp_add (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_principal z hq hcq) (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_error z hq hcq)
  calc
    ‖PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffLinear hn hb q hq hcq hsq z‖ = ‖f + g‖ := by
      rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient, heq]
    _ ≤ ‖f‖ + ‖g‖ := norm_add_le _ _
    _ ≤ A * ‖z.val.snd‖ + B * ‖z.val.fst‖ := add_le_add hf hg
    _ ≤ A * ‖z‖ + B * ‖z‖ := add_le_add
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ z.val) hA0)
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ z.val) hB0)
    _ = (A + B) * ‖z‖ := (add_mul _ _ _).symm

/-- Bounded linear multiplication into the original gradient-norm space,
defined by literal value and product-gradient classes. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) : PParabolic.Sobolev p ho →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffLinear hn hb q hq hcq hsq).mkContinuous
    (Classical.choose (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffLinear_bound hn hb q hq hcq hsq))
    (Classical.choose_spec (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffLinear_bound hn hb q hq hcq hsq))

end Wiener.LocalEnergy.Spatial
