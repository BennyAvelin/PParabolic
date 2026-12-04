/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Identification of the source zero-trace classes and the Euler graph. -/
module

public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceCorrespondence
public import Mathlib.Analysis.Seminorm
import PParabolic.FunctionSpaces.Sobolev.ZeroTracePoincare
namespace Wiener
end Wiener
namespace Wiener.EnergySpace
end Wiener.EnergySpace
namespace Wiener.ZeroTraceClass
end Wiener.ZeroTraceClass


/-! The source V carrier and its gradient norm, with literal L2-class correspondence. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace Wiener

/-- The actual scalar Lp value and Euclidean gradient pair of an Euler graph element. -/
def _root_.PParabolic.FunctionSpaces.EnergySpace.toZeroTraceClass {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (u : PParabolic.FunctionSpaces.EnergySpace p D) : PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
  ⟨WithLp.toLp p.q (u.value_memLp.toLp (u.value : PParabolic.Space n → ℝ), u.gradient), by
    obtain ⟨w, hv, hg⟩ := u.represents
    exact ⟨w, u.value_memLp.coeFn_toLp.trans hv, hg⟩⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.toZeroTraceClass_fst {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (u : PParabolic.FunctionSpaces.EnergySpace p D) :
    (u.toZeroTraceClass p hD).val.fst = u.value_memLp.toLp (u.value : PParabolic.Space n → ℝ) := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.toZeroTraceClass_snd {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (u : PParabolic.FunctionSpaces.EnergySpace p D) :
    (u.toZeroTraceClass p hD).val.snd = u.gradient := rfl

/-- The scalar Lp class is the same value almost everywhere as the original L2 class. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.toZeroTraceClass_value_ae {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (u : PParabolic.FunctionSpaces.EnergySpace p D) :
    ((u.toZeroTraceClass p hD).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (u.value : PParabolic.Space n → ℝ) := u.value_memLp.coeFn_toLp

/-- Every actual source zero-trace value belongs to L2 under exactly the source
 dimension and exponent threshold; raw witnesses are used only in the proof. -/
theorem _root_.PParabolic.FunctionSpaces.ZeroTraceClass.value_memLp_two {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    MemLp (u.val.fst : PParabolic.Space n → ℝ) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨w, hv, _hg⟩ := u.property
  exact ((PParabolic.FunctionSpaces.W10pFunction.Internal.memLp_two (u := w) hn hD hDbounded p hp)).ae_eq hv.symm

/-- The actual class pair defines an Euler graph element. No raw witness is
 selected as data: the gradient class is fixed and the same scalar class is sent to L2. -/
def _root_.PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) : PParabolic.FunctionSpaces.EnergySpace p D :=
  let hv2 := PParabolic.FunctionSpaces.ZeroTraceClass.value_memLp_two hn hD hDbounded p hp u
  ⟨(u.val.snd, hv2.toLp (u.val.fst : PParabolic.Space n → ℝ)), by
    obtain ⟨w, hv, hg⟩ := u.property
    exact ⟨w, hv2.coeFn_toLp.trans hv, hg⟩⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.ZeroTraceClass.toEnergySpace_gradient {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    (PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace hn hD hDbounded p hp u).gradient = u.val.snd := rfl

/-- The L2 value class retains the actual source scalar value almost everywhere. -/
theorem _root_.PParabolic.FunctionSpaces.ZeroTraceClass.toEnergySpace_value_ae {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    ((PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace hn hD hDbounded p hp u).value : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (u.val.fst : PParabolic.Space n → ℝ) := (PParabolic.FunctionSpaces.ZeroTraceClass.value_memLp_two hn hD hDbounded p hp u).coeFn_toLp

/-- Returning the L2 value to scalar Lp gives exactly the original source class. -/
theorem _root_.PParabolic.FunctionSpaces.ZeroTraceClass.toEnergySpace_valueLp {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    (PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace hn hD hDbounded p hp u).value_memLp.toLp
      ((PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace hn hD hDbounded p hp u).value : PParabolic.Space n → ℝ) = u.val.fst := by
  apply Lp.ext
  exact (PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace hn hD hDbounded p hp u).value_memLp.coeFn_toLp.trans
    (PParabolic.FunctionSpaces.ZeroTraceClass.toEnergySpace_value_ae hn hD hDbounded p hp u)

/-- Converting a source zero-trace class to energy data and back returns the
same value and gradient classes. -/
theorem _root_.PParabolic.FunctionSpaces.ZeroTraceClass.toZeroTraceClass_toEnergySpace {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    (PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace hn hD hDbounded p hp u).toZeroTraceClass p hD = u := by
  apply Subtype.ext
  apply WithLp.ofLp_injective p.q
  exact Prod.ext (PParabolic.FunctionSpaces.ZeroTraceClass.toEnergySpace_valueLp hn hD hDbounded p hp u) rfl

/-- Converting an energy-space element to source classes and back returns the
original L2 value and gradient classes. -/
theorem _root_.PParabolic.FunctionSpaces.EnergySpace.toEnergySpace_toZeroTraceClass {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u : PParabolic.FunctionSpaces.EnergySpace p D) :
    PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace hn hD hDbounded p hp (u.toZeroTraceClass p hD) = u := by
  apply PParabolic.FunctionSpaces.EnergySpace.ext
  · apply Lp.ext
    exact (PParabolic.FunctionSpaces.ZeroTraceClass.toEnergySpace_value_ae hn hD hDbounded p hp (u.toZeroTraceClass p hD)).trans
      (u.toZeroTraceClass_value_ae p hD)
  · rfl

/-- The literal source W0-class carrier and the Euler graph describe the
 same actual value/gradient classes under the source L2 threshold. -/
def _root_.PParabolic.FunctionSpaces.Internal.energySpaceZeroTraceEquiv {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) : PParabolic.FunctionSpaces.EnergySpace p D ≃ PParabolic.FunctionSpaces.ZeroTraceClass p hD where
  toFun := PParabolic.FunctionSpaces.EnergySpace.toZeroTraceClass p hD
  invFun := PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace hn hD hDbounded p hp
  left_inv := PParabolic.FunctionSpaces.EnergySpace.toEnergySpace_toZeroTraceClass hn hD hDbounded p hp
  right_inv := PParabolic.FunctionSpaces.ZeroTraceClass.toZeroTraceClass_toEnergySpace hn hD hDbounded p hp

/-- The source V norm is the Euclidean gradient Lp norm. This is distinct from
 the inherited value/gradient p-product norm on ZeroTraceClass. -/
def _root_.PParabolic.FunctionSpaces.vNorm {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) : ℝ := ‖u.val.snd‖

theorem _root_.PParabolic.FunctionSpaces.Internal.sourceVNorm_nonneg {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) : 0 ≤ PParabolic.FunctionSpaces.vNorm u := norm_nonneg _

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.sourceVNorm_zero {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    PParabolic.FunctionSpaces.vNorm (0 : PParabolic.FunctionSpaces.ZeroTraceClass p hD) = 0 := by
  change ‖(0 : PParabolic.FunctionSpaces.SobolevLpPair p D).snd‖ = 0
  rw [WithLp.zero_snd, norm_zero]

/-- The triangle inequality is inherited from the actual Euclidean gradient class. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.sourceVNorm_add_le {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    (u v : PParabolic.FunctionSpaces.ZeroTraceClass p hD) : PParabolic.FunctionSpaces.vNorm (u + v) ≤ PParabolic.FunctionSpaces.vNorm u + PParabolic.FunctionSpaces.vNorm v := by
  change ‖(u.val + v.val).snd‖ ≤ ‖u.val.snd‖ + ‖v.val.snd‖
  rw [WithLp.add_snd]
  exact norm_add_le _ _

/-- Scalar homogeneity uses the actual source submodule scalar multiplication. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.sourceVNorm_smul {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    (c : ℝ) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) : PParabolic.FunctionSpaces.vNorm (c • u) = ‖c‖ * PParabolic.FunctionSpaces.vNorm u := by
  change ‖(c • u.val).snd‖ = ‖c‖ * ‖u.val.snd‖
  rw [WithLp.smul_snd, norm_smul]

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.sourceVNorm_neg {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) : PParabolic.FunctionSpaces.vNorm (-u) = PParabolic.FunctionSpaces.vNorm u := by
  change ‖(-u.val).snd‖ = ‖u.val.snd‖
  rw [WithLp.neg_snd, norm_neg]

/-- The source gradient norm as a named seminorm; no inherited norm instance is changed. -/
def _root_.PParabolic.FunctionSpaces.Internal.sourceVSeminorm {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    Seminorm ℝ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) :=
  Seminorm.of PParabolic.FunctionSpaces.vNorm PParabolic.FunctionSpaces.Internal.sourceVNorm_add_le PParabolic.FunctionSpaces.Internal.sourceVNorm_smul

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.sourceVSeminorm_apply {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) : PParabolic.FunctionSpaces.Internal.sourceVSeminorm p hD u = PParabolic.FunctionSpaces.vNorm u := rfl

/-- Uniform Poincare on the actual source classes, with its constant chosen
 before the class. The target gradient uses its Euclidean norm. -/
theorem _root_.PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant {n : ℕ} [NeZero n]
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDbounded : Bornology.IsBounded D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PParabolic.FunctionSpaces.ZeroTraceClass p hD, ‖u.val.fst‖ ≤ C * PParabolic.FunctionSpaces.vNorm u := by
  obtain ⟨C, hC, hP⟩ := PParabolic.FunctionSpaces.W10pFunction.Internal.exists_zeroTrace_poincare_constant hD hDbounded p
  refine ⟨C, hC, ?_⟩
  intro u
  obtain ⟨w, hv, hg⟩ := u.property
  calc
    ‖u.val.fst‖ = (eLpNorm w.toW1pFunction.toFun p.q (PParabolic.FunctionSpaces.spatialMeasure D)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hv]
    _ ≤ C * (eLpNorm (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D)).toReal := hP w
    _ = C * PParabolic.FunctionSpaces.vNorm u := by
      rw [PParabolic.FunctionSpaces.vNorm, Lp.norm_def, eLpNorm_congr_ae hg]

/-- Poincare and value-class uniqueness make the source gradient norm genuine. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.sourceVNorm_eq_zero_iff {n : ℕ} [NeZero n] {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} (hDbounded : Bornology.IsBounded D) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    PParabolic.FunctionSpaces.vNorm u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    obtain ⟨C, _hC, hP⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p hD hDbounded
    have hvnorm : ‖u.val.fst‖ ≤ 0 := by simpa only [hu, mul_zero] using hP u
    have hv : u.val.fst = 0 := norm_eq_zero.mp (le_antisymm hvnorm (norm_nonneg _))
    apply PParabolic.FunctionSpaces.ZeroTraceClass.value_injective p hD
    change u.val.fst = (0 : PParabolic.FunctionSpaces.SobolevLpPair p D).fst
    rw [WithLp.zero_fst]
    exact hv
  · rintro rfl
    exact PParabolic.FunctionSpaces.Internal.sourceVNorm_zero p hD

/-- The named seminorm has trivial kernel on the bounded positive-dimensional source domain. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.sourceVSeminorm_eq_zero_iff {n : ℕ} [NeZero n] {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} (hDbounded : Bornology.IsBounded D) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    PParabolic.FunctionSpaces.Internal.sourceVSeminorm p hD u = 0 ↔ u = 0 := PParabolic.FunctionSpaces.Internal.sourceVNorm_eq_zero_iff hDbounded u

/-- Passing from the Euler graph to source classes preserves the exact V norm. -/
@[simp] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.vNorm_toZeroTraceClass {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u : PParabolic.FunctionSpaces.EnergySpace p D) :
    PParabolic.FunctionSpaces.vNorm (u.toZeroTraceClass p hD) = ‖u.gradient‖ := rfl

/-- Passing from source classes to the Euler graph preserves the exact V norm. -/
@[simp] theorem _root_.PParabolic.FunctionSpaces.ZeroTraceClass.norm_gradient_toEnergySpace {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDbounded : Bornology.IsBounded D) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    ‖(PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace hn hD hDbounded p hp u).gradient‖ = PParabolic.FunctionSpaces.vNorm u := rfl

end Wiener
end
