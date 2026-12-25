/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.ZeroTracePoincare
public import PParabolic.FunctionSpaces.Sobolev.AffineCellTrace
public import PParabolic.Equation.Scaling.Norms
public import PParabolic.Analysis.ConjugateExponent
import Mathlib.Tactic

/-! Scale-uniform Poincaré estimates on affine cells, including their time-integrated forms. -/

public section
noncomputable section
section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
private theorem unitCube_bounded {n : ℕ} :
    Bornology.IsBounded (PParabolic.FunctionSpaces.unitCube (n := n)) := by
  rw [PParabolic.FunctionSpaces.unitCube]
  apply Bornology.IsBounded.pi
  intro i
  exact Metric.isBounded_Ioo 0 1

end PParabolic.FunctionSpaces
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
private theorem gradient_memLp {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    MemLp (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q
      (volume.restrict D) := by
  have hgrad : MemLp u.toW1pFunction.grad p.q (volume.restrict D) :=
    MemLp.of_eval u.toW1pFunction.gradMemLp
  exact (PParabolic.HilbertVec.ofVecL n).lipschitz.comp_memLp (map_zero _) hgrad

end PParabolic.FunctionSpaces
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
private theorem integral_eq_eLpNorm_pow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
    (p : PParabolic.Exponent) {f : α → E} (hf : MemLp f p.q μ) :
    (eLpNorm f p.q μ).toReal ^ p.val = ∫ x, ‖f x‖ ^ p.val ∂μ := by
  have hInt : 0 ≤ ∫ x, ‖f x‖ ^ p.val ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hNorm : (eLpNorm f p.q μ).toReal =
      (∫ x, ‖f x‖ ^ p.val ∂μ) ^ p.val⁻¹ := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (PParabolic.Exponent.q_ne_zero p)
      (PParabolic.Exponent.q_lt_top p).ne, p.q_toReal]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hInt _)]
  rw [hNorm]
  exact Real.rpow_inv_rpow hInt p.pos.ne'

end PParabolic.FunctionSpaces
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
private theorem unit_poincare_integral {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PParabolic.FunctionSpaces.W10pFunction
        (PParabolic.FunctionSpaces.unitCube (n := n)) p.q,
      ∫ x in PParabolic.FunctionSpaces.unitCube (n := n),
          ‖u.toW1pFunction.toFun x‖ ^ p.val ∂volume ≤
        C * ∫ x in PParabolic.FunctionSpaces.unitCube (n := n),
          ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ ^ p.val ∂volume := by
  let i : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hn⟩
  obtain ⟨C₀, hC₀, hP⟩ :=
    PParabolic.FunctionSpaces.W10pFunction.Internal.exists_zeroTrace_poincare_coord_constant
      unitCube_bounded p i
  refine ⟨C₀ ^ p.val, Real.rpow_nonneg hC₀ _, ?_⟩
  intro u
  let μ := volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n))
  have hvalue : MemLp u.toW1pFunction.toFun p.q μ := u.toW1pFunction.memLp
  have hgrad : MemLp
      (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q μ :=
    gradient_memLp p u
  have hcoord := hP u
  have hcoordLp : MemLp (fun x => u.toW1pFunction.grad x i) p.q μ :=
    u.toW1pFunction.gradMemLp i
  have hnorm : eLpNorm (fun x => u.toW1pFunction.grad x i) p.q μ ≤
      eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q μ :=
    eLpNorm_mono hcoordLp.aestronglyMeasurable (fun x => PiLp.norm_apply_le
      (PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) i)
  have hPoincare := hcoord.trans
    (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hgrad.eLpNorm_ne_top hnorm) hC₀)
  have hvalue_nonneg : 0 ≤ (eLpNorm u.toW1pFunction.toFun p.q μ).toReal := ENNReal.toReal_nonneg
  have hgrad_nonneg : 0 ≤
      (eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q μ).toReal :=
    ENNReal.toReal_nonneg
  have hright_nonneg : 0 ≤ C₀ *
      (eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q μ).toReal :=
    mul_nonneg hC₀ hgrad_nonneg
  have hpow := Real.rpow_le_rpow hvalue_nonneg hPoincare p.pos.le
  have hunit := integral_eq_eLpNorm_pow p hvalue
  have hunitGrad := integral_eq_eLpNorm_pow p hgrad
  have hmul : (C₀ *
      (eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q μ).toReal) ^ p.val =
      C₀ ^ p.val *
        (eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) p.q μ).toReal ^ p.val := by
    rw [Real.mul_rpow hC₀ hgrad_nonneg]
  simpa only [μ, hunit, hunitGrad, hmul] using hpow

end PParabolic.FunctionSpaces
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
private theorem affine_eLpNorm_toReal {n : ℕ} (c : PParabolic.Space n)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (p : PParabolic.Exponent)
    {E : Type*} [NormedAddCommGroup E] (f : PParabolic.Space n → E) :
    (eLpNorm (fun y => f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))
      p.q (volume.restrict
        (PParabolic.FunctionSpaces.unitCube (n := n)))).toReal =
      ((ℓ ^ n)⁻¹) ^ p.val⁻¹ *
        (eLpNorm f p.q (volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))).toReal := by
  have hscale := PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace
    c hℓ (PParabolic.FunctionSpaces.affineCell c ℓ) f p.q
  have hscale' : eLpNorm
      (fun y => f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))
      p.q (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n))) =
      ENNReal.ofReal ((ℓ ^ n)⁻¹) ^ p.val⁻¹ *
        eLpNorm f p.q (volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) := by
    simpa only [Function.comp_def, PParabolic.FunctionSpaces.affineCell_preimage_unitCube c hℓ,
      p.q_toReal, one_div] using hscale
  rw [hscale', ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hℓ.le _))]

end PParabolic.FunctionSpaces
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
private theorem affine_value_integral {n : ℕ} (c : PParabolic.Space n)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (p : PParabolic.Exponent)
    (f : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.affineCell c ℓ) p.q) :
    ∫ y, ‖f.toW1pFunction.toFun
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n)) =
      ((ℓ ^ n)⁻¹) *
        ∫ x, ‖f.toW1pFunction.toFun x‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) := by
  have hsource : MemLp f.toW1pFunction.toFun p.q
      (volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) := f.toW1pFunction.memLp
  have hpull : MemLp
      (fun y => f.toW1pFunction.toFun
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)) p.q
      (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n))) := by
    have hm := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff
      c hℓ (PParabolic.FunctionSpaces.affineCell c ℓ) f.toW1pFunction.toFun p.q).2 hsource
    simpa only [Function.comp_def, PParabolic.FunctionSpaces.affineCell_preimage_unitCube c hℓ] using hm
  have hnorm := affine_eLpNorm_toReal c hℓ p f.toW1pFunction.toFun
  have hunit := integral_eq_eLpNorm_pow p hpull
  have hcell := integral_eq_eLpNorm_pow p hsource
  have hρ : 0 ≤ ((ℓ ^ n)⁻¹) := inv_nonneg.mpr (pow_nonneg hℓ.le _)
  rw [← hunit, ← hcell, hnorm, Real.mul_rpow (Real.rpow_nonneg hρ _) ENNReal.toReal_nonneg,
    ← Real.rpow_mul hρ]
  have hp : p.val⁻¹ * p.val = 1 := inv_mul_cancel₀ p.pos.ne'
  rw [hp, Real.rpow_one]

end PParabolic.FunctionSpaces
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
private theorem affine_gradient_integral {n : ℕ} (c : PParabolic.Space n)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (p : PParabolic.Exponent)
    (f : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.affineCell c ℓ) p.q) :
    ∫ y, ‖PParabolic.HilbertVec.ofVec
        (ℓ • f.toW1pFunction.grad
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n)) =
      ((ℓ ^ n)⁻¹) * ℓ ^ p.val *
        ∫ x, ‖PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) := by
  have hsource := gradient_memLp p f
  have hpull : MemLp
      (fun y => PParabolic.HilbertVec.ofVec
        (ℓ • f.toW1pFunction.grad
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))) p.q
      (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n))) := by
    have hbase := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff
      c hℓ (PParabolic.FunctionSpaces.affineCell c ℓ)
      (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)) p.q).2 hsource
    have hbase' : MemLp
        (fun y => PParabolic.HilbertVec.ofVec
          (f.toW1pFunction.grad
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))) p.q
        (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n))) := by
      simpa only [Function.comp_def, PParabolic.FunctionSpaces.affineCell_preimage_unitCube c hℓ] using hbase
    have heq : (fun y => PParabolic.HilbertVec.ofVec
        (ℓ • f.toW1pFunction.grad
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))) =
        ℓ • (fun y => PParabolic.HilbertVec.ofVec
          (f.toW1pFunction.grad
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))) := by
      funext y
      change PParabolic.HilbertVec.ofVecL n
          (ℓ • f.toW1pFunction.grad
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)) = _
      exact map_smul (PParabolic.HilbertVec.ofVecL n) ℓ _
    have hsmul' : MemLp
        (ℓ • (fun y => PParabolic.HilbertVec.ofVec
          (f.toW1pFunction.grad
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)))) p.q
        (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n))) := hbase'.const_smul ℓ
    rw [heq]
    exact hsmul'
  have hnorm := affine_eLpNorm_toReal c hℓ p
    (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))
  have hnorm' :
      (eLpNorm (fun y => PParabolic.HilbertVec.ofVec
        (ℓ • f.toW1pFunction.grad
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))) p.q
        (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n)))).toReal =
      ℓ * ((ℓ ^ n)⁻¹) ^ p.val⁻¹ *
        (eLpNorm (fun x => PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x))
          p.q (volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))).toReal := by
    have hfun : (fun y => PParabolic.HilbertVec.ofVec
        (ℓ • f.toW1pFunction.grad
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))) =
        ℓ • (fun y => PParabolic.HilbertVec.ofVec
          (f.toW1pFunction.grad (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))) := by
      funext y
      change PParabolic.HilbertVec.ofVecL n
          (ℓ • f.toW1pFunction.grad
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)) = _
      exact map_smul (PParabolic.HilbertVec.ofVecL n) ℓ _
    rw [hfun, eLpNorm_const_smul, ENNReal.toReal_mul, hnorm]
    rw [Real.enorm_of_nonneg hℓ.le, ENNReal.toReal_ofReal hℓ.le]
    ring
  have hunit := integral_eq_eLpNorm_pow p hpull
  have hcell := integral_eq_eLpNorm_pow p hsource
  have hρ : 0 ≤ ((ℓ ^ n)⁻¹) := inv_nonneg.mpr (pow_nonneg hℓ.le _)
  have hfactor : 0 ≤ ℓ * ((ℓ ^ n)⁻¹) ^ p.val⁻¹ :=
    mul_nonneg hℓ.le (Real.rpow_nonneg hρ _)
  rw [← hunit, ← hcell, hnorm', Real.mul_rpow hfactor ENNReal.toReal_nonneg,
    Real.mul_rpow hℓ.le (Real.rpow_nonneg hρ _), ← Real.rpow_mul hρ]
  have hp : p.val⁻¹ * p.val = 1 := inv_mul_cancel₀ p.pos.ne'
  rw [hp, Real.rpow_one]
  ring

end PParabolic.FunctionSpaces
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
private theorem affine_cell_poincare {n : ℕ}
    (p : PParabolic.Exponent) {C : ℝ}
    (hunit : ∀ u : PParabolic.FunctionSpaces.W10pFunction
        (PParabolic.FunctionSpaces.unitCube (n := n)) p.q,
      ∫ x, ‖u.toW1pFunction.toFun x‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n)) ≤
        C * ∫ x, ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n)))
    (c : PParabolic.Space n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.affineCell c ℓ) p.q) :
    ∫ x, ‖f.toW1pFunction.toFun x‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) ≤
      C * ℓ ^ p.val *
        ∫ x, ‖PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) := by
  let g := PParabolic.FunctionSpaces.affinePullback c hℓ p f
  have htrace := PParabolic.FunctionSpaces.affinePullback_spec p c hℓ f
  have hvalue : ∫ y, ‖g.toW1pFunction.toFun y‖ ^ p.val
      ∂volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n)) =
      ((ℓ ^ n)⁻¹) *
        ∫ x, ‖f.toW1pFunction.toFun x‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) := by
    simpa only [g, PParabolic.FunctionSpaces.affinePullback] using
      affine_value_integral c hℓ p f
  have hgrad : ∫ y, ‖PParabolic.HilbertVec.ofVec (g.toW1pFunction.grad y)‖ ^ p.val
      ∂volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n)) =
      ((ℓ ^ n)⁻¹) * ℓ ^ p.val *
        ∫ x, ‖PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) := by
    have hgrad' := affine_gradient_integral c hℓ p f
    have htraceGrad := htrace.2.1
    have hpoint (y : PParabolic.Space n) : g.toW1pFunction.grad y =
        ℓ • f.toW1pFunction.grad
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y) := by
      change (PParabolic.FunctionSpaces.affinePullback c hℓ p f).toW1pFunction.grad y = _
      exact congrFun htraceGrad y
    simp_rw [hpoint]
    exact hgrad'
  have hunit' := hunit g
  have hscaled : ((ℓ ^ n)⁻¹) *
      ∫ x, ‖f.toW1pFunction.toFun x‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) ≤
      ((ℓ ^ n)⁻¹) * (C * ℓ ^ p.val *
        ∫ x, ‖PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) := by
    calc
      _ = ∫ y, ‖g.toW1pFunction.toFun y‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n)) := hvalue.symm
      _ ≤ C * ∫ y, ‖PParabolic.HilbertVec.ofVec (g.toW1pFunction.grad y)‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n)) := hunit' 
      _ = _ := by rw [hgrad]; ring
  have hρ : 0 < ((ℓ ^ n)⁻¹) := inv_pos.mpr (pow_pos hℓ n)
  exact le_of_mul_le_mul_left hscaled hρ

end PParabolic.FunctionSpaces
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
private theorem affine_slice_poincare {n : ℕ} (p : PParabolic.Exponent)
    {C : ℝ} (c : PParabolic.Space n) {ℓ a b : ℝ}
    (f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.Space n)
    (hcell : ∀ u : PParabolic.FunctionSpaces.W10pFunction
        (PParabolic.FunctionSpaces.affineCell c ℓ) p.q,
      ∫ x, ‖u.toW1pFunction.toFun x‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) ≤
        C * ℓ ^ p.val *
          ∫ x, ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ ^ p.val
            ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))
    (hSlice : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction
        (PParabolic.FunctionSpaces.affineCell c ℓ) p.q,
        u.toW1pFunction.toFun = (fun x => f (x, t)) ∧
        u.toW1pFunction.grad = (fun x => G (x, t))) :
    (fun t => ∫ x, ‖f (x, t)‖ ^ p.val
      ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ≤ᵐ[volume.restrict (Ioo a b)]
      (fun t => C * ℓ ^ p.val * ∫ x,
        ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) := by
  filter_upwards [hSlice] with t ht
  obtain ⟨u, hu, hG⟩ := ht
  have hvalue : ∫ x, ‖f (x, t)‖ ^ p.val
      ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) =
    ∫ x, ‖u.toW1pFunction.toFun x‖ ^ p.val
      ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change ‖f (x, t)‖ ^ p.val = ‖u.toW1pFunction.toFun x‖ ^ p.val
      rw [(congrFun hu x).symm]
  have hgradient : ∫ x,
      ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) =
    ∫ x, ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
      ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ ^ p.val =
        ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
      rw [congrFun hG x]
  calc
    _ = ∫ x, ‖u.toW1pFunction.toFun x‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) := hvalue
    _ ≤ C * ℓ ^ p.val * ∫ x,
        ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) := hcell u
    _ = _ := by rw [hgradient]

end PParabolic.FunctionSpaces
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
private theorem affine_cell_lintegral_time {n : ℕ} (p : PParabolic.Exponent)
    {C : ℝ} (hC : 0 ≤ C) (c : PParabolic.Space n) {ℓ a b : ℝ}
    (hℓ : 0 < ℓ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.Space n)
    (hcell : ∀ u : PParabolic.FunctionSpaces.W10pFunction
        (PParabolic.FunctionSpaces.affineCell c ℓ) p.q,
      ∫ x, ‖u.toW1pFunction.toFun x‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) ≤
        C * ℓ ^ p.val *
          ∫ x, ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ ^ p.val
            ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))
    (hSlice : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction
        (PParabolic.FunctionSpaces.affineCell c ℓ) p.q,
        u.toW1pFunction.toFun = (fun x => f (x, t)) ∧
        u.toW1pFunction.grad = (fun x => G (x, t))) :
    ∫⁻ t, ENNReal.ofReal (∫ x, ‖f (x, t)‖ ^ p.val
      ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ∂volume.restrict (Ioo a b) ≤
    ENNReal.ofReal (C * ℓ ^ p.val) * ∫⁻ t, ENNReal.ofReal (∫ x,
      ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ∂volume.restrict (Ioo a b) := by
  have hK : 0 ≤ C * ℓ ^ p.val := mul_nonneg hC (Real.rpow_nonneg hℓ.le _)
  have hpoint := affine_slice_poincare p c f G hcell hSlice
  have hpoint' : (fun t => ENNReal.ofReal (∫ x, ‖f (x, t)‖ ^ p.val
      ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))) ≤ᵐ[volume.restrict (Ioo a b)]
      (fun t => ENNReal.ofReal (C * ℓ ^ p.val * ∫ x,
        ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))) := by
    exact hpoint.mono fun _ h => ENNReal.ofReal_le_ofReal h
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (C * ℓ ^ p.val * ∫ x,
        ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))
        ∂volume.restrict (Ioo a b) := lintegral_mono_ae hpoint'
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hK]
      exact lintegral_const_mul' (ENNReal.ofReal (C * ℓ ^ p.val)) _ ENNReal.ofReal_ne_top

end PParabolic.FunctionSpaces
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
private theorem affine_cell_poincare_time {n : ℕ} (p : PParabolic.Exponent)
    {C : ℝ} (c : PParabolic.Space n) {ℓ : ℝ}
    {a b : ℝ} (f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.Space n)
    (hcell : ∀ u : PParabolic.FunctionSpaces.W10pFunction
        (PParabolic.FunctionSpaces.affineCell c ℓ) p.q,
      ∫ x, ‖u.toW1pFunction.toFun x‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) ≤
        C * ℓ ^ p.val *
          ∫ x, ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ ^ p.val
            ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))
    (hSlice : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ u : PParabolic.FunctionSpaces.W10pFunction
        (PParabolic.FunctionSpaces.affineCell c ℓ) p.q,
        u.toW1pFunction.toFun = (fun x => f (x, t)) ∧
        u.toW1pFunction.grad = (fun x => G (x, t)))
    (hValueInt : Integrable
      (fun t => ∫ x, ‖f (x, t)‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) (volume.restrict (Ioo a b)))
    (hGradientInt : Integrable
      (fun t => ∫ x, ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) (volume.restrict (Ioo a b))) :
    ∫ t, (∫ x, ‖f (x, t)‖ ^ p.val
      ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ∂volume.restrict (Ioo a b) ≤
    C * ℓ ^ p.val * ∫ t, (∫ x,
      ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
        ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ∂volume.restrict (Ioo a b) := by
  have hpoint := affine_slice_poincare p c f G hcell hSlice
  have hScaledInt : Integrable
      (fun t => C * ℓ ^ p.val * ∫ x,
        ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) (volume.restrict (Ioo a b)) := by
    exact hGradientInt.const_mul (C * ℓ ^ p.val)
  calc
    _ ≤ ∫ t, C * ℓ ^ p.val * ∫ x,
        ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)
        ∂volume.restrict (Ioo a b) := integral_mono_ae hValueInt hScaledInt hpoint
    _ = C * ℓ ^ p.val * ∫ t, (∫ x,
        ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ∂volume.restrict (Ioo a b) := by
      rw [integral_const_mul]

end PParabolic.FunctionSpaces
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace PParabolic.FunctionSpaces
/-- One constant chosen on the unit cube gives the scale-invariant (p)-energy
Poincaré inequality on every affine cubical cell. The same fixed constant gives
the iterated space-time inequality whenever the slices have actual zero-trace
witnesses for almost every time. -/
theorem exists_affine_cell_poincare_constant {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (c : PParabolic.Space n) {ℓ : ℝ} (_hℓ : 0 < ℓ)
        (f : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.affineCell c ℓ) p.q),
        ∫ x, ‖f.toW1pFunction.toFun x‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ) ≤
          C * ℓ ^ p.val * ∫ x,
            ‖PParabolic.HilbertVec.ofVec (f.toW1pFunction.grad x)‖ ^ p.val
              ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ∧
      (∀ (c : PParabolic.Space n) {ℓ : ℝ} (_hℓ : 0 < ℓ) (a b : ℝ) (_hab : a < b)
        (f : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.Space n),
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          ∃ u : PParabolic.FunctionSpaces.W10pFunction
            (PParabolic.FunctionSpaces.affineCell c ℓ) p.q,
            u.toW1pFunction.toFun = (fun x => f (x, t)) ∧
            u.toW1pFunction.grad = (fun x => G (x, t))) →
        ∫⁻ t, ENNReal.ofReal (∫ x, ‖f (x, t)‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ∂volume.restrict (Ioo a b) ≤
          ENNReal.ofReal (C * ℓ ^ p.val) * ∫⁻ t, ENNReal.ofReal (∫ x,
            ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
              ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ∂volume.restrict (Ioo a b)) ∧
      (∀ (c : PParabolic.Space n) {ℓ : ℝ} (_hℓ : 0 < ℓ) (a b : ℝ) (_hab : a < b)
        (f : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.Space n),
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          ∃ u : PParabolic.FunctionSpaces.W10pFunction
            (PParabolic.FunctionSpaces.affineCell c ℓ) p.q,
            u.toW1pFunction.toFun = (fun x => f (x, t)) ∧
            u.toW1pFunction.grad = (fun x => G (x, t))) →
        Integrable (fun t => ∫ x, ‖f (x, t)‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) (volume.restrict (Ioo a b)) →
        Integrable (fun t => ∫ x,
          ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
            ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) (volume.restrict (Ioo a b)) →
        ∫ t, (∫ x, ‖f (x, t)‖ ^ p.val
          ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ∂volume.restrict (Ioo a b) ≤
          C * ℓ ^ p.val * ∫ t, (∫ x,
            ‖PParabolic.HilbertVec.ofVec (G (x, t))‖ ^ p.val
              ∂volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ∂volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC, hunit⟩ := unit_poincare_integral hn p
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro c ℓ hℓ f
    exact affine_cell_poincare p hunit c hℓ f
  · intro c ℓ hℓ a b hab f G hSlice
    exact affine_cell_lintegral_time p hC c hℓ f G
      (affine_cell_poincare p hunit c hℓ) hSlice
  · intro c ℓ hℓ a b hab f G hSlice hValueInt hGradientInt
    exact affine_cell_poincare_time p c f G
      (affine_cell_poincare p hunit c hℓ) hSlice hValueInt hGradientInt

end PParabolic.FunctionSpaces
end
end
