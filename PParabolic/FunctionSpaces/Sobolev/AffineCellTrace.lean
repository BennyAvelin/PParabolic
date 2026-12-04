/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.Norms
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Basic

/-! Cubical Sobolev pullbacks under affine changes of variables and zero-trace approximation. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.FunctionSpaces

/-- The open coordinate unit cube. -/
def unitCube {n : ℕ} : Set (PParabolic.Space n) :=
  Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)

/-- The cell c + ℓ(0,1)ⁿ. -/
def affineCell {n : ℕ} (c : PParabolic.Space n) (ℓ : ℝ) :
    Set (PParabolic.Space n) :=
  PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ '' PParabolic.FunctionSpaces.unitCube

private theorem unitCube_isOpen {n : ℕ} : IsOpen (PParabolic.FunctionSpaces.unitCube (n := n)) := by
  rw [isOpen_pi_iff]
  intro x hx
  have hx' : ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa [PParabolic.FunctionSpaces.unitCube, Set.mem_pi] using hx
  refine ⟨Finset.univ, fun _ => Set.Ioo (0 : ℝ) 1, ?_⟩
  constructor
  · intro i hi
    exact ⟨isOpen_Ioo, hx' i⟩
  · intro y hy
    apply Set.mem_pi.mpr
    intro i hi
    exact hy i (Finset.mem_univ i)

/-- The affine preimage of the exact
cell is the unit cube. -/
theorem affineCell_preimage_unitCube {n : ℕ} (c : PParabolic.Space n)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ ⁻¹'
      PParabolic.FunctionSpaces.affineCell c ℓ = PParabolic.FunctionSpaces.unitCube := by
  ext y
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hinj : Function.Injective (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ) :=
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph c hℓ).injective
    have : y = z := hinj hzy.symm
    simpa [this] using hz
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- The affine cell is open. -/
theorem affineCell_isOpen {n : ℕ} (c : PParabolic.Space n)
    {ℓ : ℝ} (hℓ : 0 < ℓ) : IsOpen (PParabolic.FunctionSpaces.affineCell c ℓ) := by
  let J := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph c hℓ
  have h := J.isOpenMap PParabolic.FunctionSpaces.unitCube PParabolic.FunctionSpaces.unitCube_isOpen
  simpa only [PParabolic.FunctionSpaces.affineCell, J,
    PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph] using h

/-- The exact ENNReal factor in
the restricted Lp change of variables. -/
noncomputable def affineLpFactor {n : ℕ} (p : PParabolic.Exponent)
    (ℓ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((ℓ ^ n)⁻¹) ^ (1 / p.q.toReal)

private theorem affineLpFactor_ne_top {n : ℕ} (p : PParabolic.Exponent)
    (ℓ : ℝ) : PParabolic.FunctionSpaces.affineLpFactor (n := n) p ℓ ≠ ∞ := by
  apply ENNReal.rpow_ne_top_of_nonneg
  · rw [p.q_toReal]
    exact (one_div_nonneg.mpr (le_of_lt p.pos))
  · exact ENNReal.ofReal_ne_top

private theorem affine_eLpNorm {n : ℕ} (c : PParabolic.Space n)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (p : PParabolic.Exponent)
    (f : PParabolic.Space n → ℝ) :
    eLpNorm (fun y => f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))
        p.q (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n))) =
      PParabolic.FunctionSpaces.affineLpFactor (n := n) p ℓ * eLpNorm f p.q
        (volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) := by
  simpa only [Function.comp_def, PParabolic.FunctionSpaces.affineCell_preimage_unitCube c hℓ,
    PParabolic.FunctionSpaces.affineLpFactor] using
    PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace c hℓ
      (PParabolic.FunctionSpaces.affineCell c ℓ) f p.q

private theorem affine_eLpNorm_smul {n : ℕ} (c : PParabolic.Space n)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (p : PParabolic.Exponent)
    (f : PParabolic.Space n → ℝ) :
    eLpNorm (fun y => ℓ * f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))
        p.q (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n))) =
      (ENNReal.ofReal ℓ * PParabolic.FunctionSpaces.affineLpFactor (n := n) p ℓ) * eLpNorm f p.q
        (volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) := by
  rw [show (fun y => ℓ * f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)) =
      ℓ • (fun y => f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)) by
        funext y
        simp only [Pi.smul_apply, smul_eq_mul]]
  rw [eLpNorm_const_smul]
  rw [PParabolic.FunctionSpaces.affine_eLpNorm c hℓ p f]
  rw [← ofReal_norm ℓ, Real.norm_eq_abs, abs_of_pos hℓ]
  simp only [PParabolic.FunctionSpaces.affineLpFactor]
  ac_rfl

private theorem fderiv_affine_comp {n : ℕ} (c : PParabolic.Space n)
    (ℓ : ℝ) {φ : PParabolic.Space n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (y : PParabolic.Space n) (i : Fin n) :
    (fderiv ℝ (fun z => φ (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ z)) y)
        (PParabolic.FunctionSpaces.Internal.basisVec i) =
      ℓ * (fderiv ℝ φ (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))
        (PParabolic.FunctionSpaces.Internal.basisVec i) := by
  have hA : HasFDerivAt (fun z : PParabolic.Space n => c + ℓ • z)
      (ℓ • ContinuousLinearMap.id ℝ (PParabolic.Space n)) y := by
    have hid : HasFDerivAt (fun z : PParabolic.Space n => z)
        (ContinuousLinearMap.id ℝ (PParabolic.Space n)) y := hasFDerivAt_id y
    have hs : HasFDerivAt (fun z : PParabolic.Space n => ℓ • z)
        (ℓ • ContinuousLinearMap.id ℝ (PParabolic.Space n)) y := hid.const_smul ℓ
    exact hs.const_add c
  have hφy := ((hφ.differentiable (by simp))
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)).hasFDerivAt
  have hcomp := (hφy.comp y hA).fderiv
  have hcomp' : fderiv ℝ
      (fun z => φ (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ z)) y =
      (fderiv ℝ φ (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)).comp
        (ℓ • ContinuousLinearMap.id ℝ (PParabolic.Space n)) := by
    simpa only [Function.comp_def] using hcomp
  rw [hcomp']
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]

/-- Convergence of the pulled-back
value approximants in the unit-cube Lp norm. -/
theorem tendsto_affinePullback_value {n : ℕ} (c : PParabolic.Space n)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (p : PParabolic.Exponent)
    (f : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.affineCell c ℓ) p.q) :
    Tendsto (fun k => eLpNorm
      (fun y => f.approx k (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y) -
        f.toW1pFunction.toFun (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y))
      p.q (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n)))) atTop (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul f.tendsto_approx
    (Or.inr (PParabolic.FunctionSpaces.affineLpFactor_ne_top (n := n) p ℓ))
  have heq (k : ℕ) := PParabolic.FunctionSpaces.affine_eLpNorm c hℓ p
    (fun x => f.approx k x - f.toW1pFunction.toFun x)
  have hlim' : Tendsto (fun k => PParabolic.FunctionSpaces.affineLpFactor (n := n) p ℓ *
      eLpNorm (fun x => f.approx k x - f.toW1pFunction.toFun x) p.q
        (volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))) atTop (𝓝 0) := by
    simpa using hlim
  apply hlim'.congr'
  filter_upwards [Filter.Eventually.of_forall heq] with k hk
  simpa only [Function.comp_def] using hk.symm

/-- Convergence of the pulled-back
gradient approximants in every coordinate of the unit-cube Lp norm. -/
theorem tendsto_affinePullback_gradient {n : ℕ} (c : PParabolic.Space n)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (p : PParabolic.Exponent)
    (f : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.affineCell c ℓ) p.q)
    (i : Fin n) :
    Tendsto (fun k => eLpNorm
      (fun y => (fderiv ℝ (fun z => f.approx k
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ z)) y)
          (PParabolic.FunctionSpaces.Internal.basisVec i) -
        ℓ * f.toW1pFunction.grad
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y) i)
      p.q (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n)))) atTop (𝓝 0) := by
  let A := PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ
  let a := ENNReal.ofReal ℓ * PParabolic.FunctionSpaces.affineLpFactor (n := n) p ℓ
  have ha : a ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (PParabolic.FunctionSpaces.affineLpFactor_ne_top (n := n) p ℓ)
  have hlim := ENNReal.Tendsto.const_mul (f.tendsto_approx_grad i) (Or.inr ha)
  have heq (k : ℕ) : eLpNorm
      (fun y => (fderiv ℝ (fun z => f.approx k (A z)) y)
        (PParabolic.FunctionSpaces.Internal.basisVec i) - ℓ * f.toW1pFunction.grad (A y) i)
      p.q (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n))) = a *
      eLpNorm (fun x => (fderiv ℝ (f.approx k) x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) - f.toW1pFunction.grad x i)
        p.q (volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) := by
    have hderiv (y : PParabolic.Space n) :=
      PParabolic.FunctionSpaces.fderiv_affine_comp c ℓ (f.approx_smooth k) y i
    have hsmul : (fun y => (fderiv ℝ (fun z => f.approx k (A z)) y)
        (PParabolic.FunctionSpaces.Internal.basisVec i) - ℓ * f.toW1pFunction.grad (A y) i) =
        ℓ • (fun y => ((fderiv ℝ (f.approx k) (A y))
          (PParabolic.FunctionSpaces.Internal.basisVec i) - f.toW1pFunction.grad (A y) i)) := by
      funext y
      rw [hderiv y]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsmul]
    have hnorm := PParabolic.FunctionSpaces.affine_eLpNorm_smul c hℓ p
      (fun x => (fderiv ℝ (f.approx k) x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) - f.toW1pFunction.grad x i)
    change eLpNorm (fun y => ℓ * ((fderiv ℝ (f.approx k) (A y))
      (PParabolic.FunctionSpaces.Internal.basisVec i) - f.toW1pFunction.grad (A y) i))
      p.q (volume.restrict (PParabolic.FunctionSpaces.unitCube (n := n))) = _
    simpa only [A, a] using hnorm
  have hlim' : Tendsto (fun k => a * eLpNorm
      (fun x => (fderiv ℝ (f.approx k) x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) - f.toW1pFunction.grad x i)
        p.q (volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))) atTop (𝓝 0) := by
    simpa using hlim
  apply hlim'.congr'
  filter_upwards [Filter.Eventually.of_forall heq] with k hk
  simpa only [A] using hk.symm

/-- The fixed pullback of an
actual zero-trace witness, using that witness's own compactly supported smooth
approximants composed with the affine map. -/
noncomputable def affinePullback {n : ℕ} (c : PParabolic.Space n) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (p : PParabolic.Exponent)
    (f : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.affineCell c ℓ) p.q) :
    PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.unitCube (n := n)) p.q := by
  let A := PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ
  let J := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph c hℓ
  refine ⟨{
    toFun := fun y => f.toW1pFunction.toFun (A y)
    grad := fun y => ℓ • f.toW1pFunction.grad (A y)
    memLp := ?_
    gradMemLp := ?_
    hasWeakGradient := ?_ },
    (fun k y => f.approx k (A y)), ?_, ?_, ?_, ?_, ?_⟩
  · have hm := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff
      c hℓ (PParabolic.FunctionSpaces.affineCell c ℓ) f.toW1pFunction.toFun p.q).2 f.toW1pFunction.memLp
    simpa only [Function.comp_def, A, PParabolic.FunctionSpaces.affineCell_preimage_unitCube c hℓ] using hm
  · intro i
    have hm := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff
      c hℓ (PParabolic.FunctionSpaces.affineCell c ℓ) (fun x => f.toW1pFunction.grad x i) p.q).2
        (f.toW1pFunction.gradMemLp i)
    simpa only [Function.comp_def, A, PParabolic.FunctionSpaces.affineCell_preimage_unitCube c hℓ,
      Pi.smul_apply, smul_eq_mul] using hm.const_mul ℓ
  · have hw := PParabolic.FunctionSpaces.Internal.weakGradient_affine_smul
      (PParabolic.FunctionSpaces.affineCell_isOpen c hℓ).measurableSet
      (hw := f.toW1pFunction.hasWeakGradient) c hℓ
    have hpre : (fun x : PParabolic.Space n => c + ℓ • x) ⁻¹'
        PParabolic.FunctionSpaces.affineCell c ℓ = PParabolic.FunctionSpaces.unitCube := by
      change PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ ⁻¹'
        PParabolic.FunctionSpaces.affineCell c ℓ = PParabolic.FunctionSpaces.unitCube
      exact PParabolic.FunctionSpaces.affineCell_preimage_unitCube c hℓ
    simpa only [A, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, hpre] using hw
  · intro k
    have hAcd : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : PParabolic.Space n => c + ℓ • y) :=
      contDiff_const.add (contDiff_const_smul ℓ)
    simpa only [Function.comp_def, A, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using
      (f.approx_smooth k).comp hAcd
  · intro k
    have hA : A = J := by
      funext y
      simp only [A, J, PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph]
    simpa only [Function.comp_def, hA] using
      (f.approx_hasCompactSupport k).comp_homeomorph J
  · intro k
    have hA : A = J := by
      funext y
      simp only [A, J, PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph]
    have hts : tsupport (fun y => f.approx k (A y)) = A ⁻¹' tsupport (f.approx k) := by
      have hcomp : (fun y => f.approx k (A y)) = f.approx k ∘ J := by
        funext y
        change f.approx k (A y) = f.approx k (J y)
        rw [hA]
      rw [hcomp, tsupport_comp_eq_preimage]
      rw [← hA]
    rw [hts]
    intro y hy
    have hmem : y ∈ A ⁻¹' PParabolic.FunctionSpaces.affineCell c ℓ := f.approx_support_subset k hy
    simpa only [A, PParabolic.FunctionSpaces.affineCell_preimage_unitCube c hℓ] using hmem
  · exact PParabolic.FunctionSpaces.tendsto_affinePullback_value c hℓ p f
  · exact PParabolic.FunctionSpaces.tendsto_affinePullback_gradient c hℓ p f

/-- The fixed zero-trace pullback
has weak gradient ℓ∇f(c + ℓ y), retains the pulled-back compactly supported smooth
approximants with both Lp limits, and satisfies the value and coordinate-gradient
restricted-measure change-of-variable identities. -/
theorem affinePullback_spec {n : ℕ}
    (p : PParabolic.Exponent) (c : PParabolic.Space n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f : PParabolic.FunctionSpaces.W10pFunction (PParabolic.FunctionSpaces.affineCell c ℓ) p.q) :
    let g := PParabolic.FunctionSpaces.affinePullback c hℓ p f
    g.toW1pFunction.toFun =
        (fun y => f.toW1pFunction.toFun (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)) ∧
    g.toW1pFunction.grad =
        (fun y => ℓ • f.toW1pFunction.grad
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)) ∧
    (∀ k y, g.approx k y = f.approx k
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)) ∧
    (∀ k, tsupport (g.approx k) ⊆ PParabolic.FunctionSpaces.unitCube) ∧
    Tendsto (fun k => eLpNorm (fun y => g.approx k y - g.toW1pFunction.toFun y)
      p.q (volume.restrict PParabolic.FunctionSpaces.unitCube)) atTop (𝓝 0) ∧
    (∀ i : Fin n, Tendsto (fun k => eLpNorm
      (fun y => (fderiv ℝ (g.approx k) y) (PParabolic.FunctionSpaces.Internal.basisVec i) -
        g.toW1pFunction.grad y i) p.q (volume.restrict PParabolic.FunctionSpaces.unitCube)) atTop (𝓝 0)) ∧
    eLpNorm g.toW1pFunction.toFun p.q (volume.restrict PParabolic.FunctionSpaces.unitCube) =
      PParabolic.FunctionSpaces.affineLpFactor (n := n) p ℓ * eLpNorm f.toW1pFunction.toFun p.q
        (volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ)) ∧
    (∀ i : Fin n, eLpNorm (fun y => g.toW1pFunction.grad y i) p.q
      (volume.restrict PParabolic.FunctionSpaces.unitCube) =
        (ENNReal.ofReal ℓ * PParabolic.FunctionSpaces.affineLpFactor (n := n) p ℓ) *
          eLpNorm (fun x => f.toW1pFunction.grad x i) p.q
            (volume.restrict (PParabolic.FunctionSpaces.affineCell c ℓ))) := by
  dsimp
  let g := PParabolic.FunctionSpaces.affinePullback c hℓ p f
  have hval : g.toW1pFunction.toFun =
      (fun y => f.toW1pFunction.toFun
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)) := by
    change (PParabolic.FunctionSpaces.affinePullback c hℓ p f).toW1pFunction.toFun = _
    simp [PParabolic.FunctionSpaces.affinePullback]
  have hgrad : g.toW1pFunction.grad =
      (fun y => ℓ • f.toW1pFunction.grad
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y)) := by
    change (PParabolic.FunctionSpaces.affinePullback c hℓ p f).toW1pFunction.grad = _
    simp [PParabolic.FunctionSpaces.affinePullback]
  refine ⟨hval, hgrad, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k y
    simp [PParabolic.FunctionSpaces.affinePullback]
  · intro k
    simpa only [g, PParabolic.FunctionSpaces.affinePullback] using
      (PParabolic.FunctionSpaces.affinePullback c hℓ p f).approx_support_subset k
  · simpa only [g, PParabolic.FunctionSpaces.affinePullback] using
      PParabolic.FunctionSpaces.tendsto_affinePullback_value c hℓ p f
  · intro i
    simpa only [g, PParabolic.FunctionSpaces.affinePullback, Pi.smul_apply, smul_eq_mul] using
      PParabolic.FunctionSpaces.tendsto_affinePullback_gradient c hℓ p f i
  · rw [hval]
    exact PParabolic.FunctionSpaces.affine_eLpNorm c hℓ p f.toW1pFunction.toFun
  · intro i
    rw [hgrad]
    change eLpNorm (fun y => ℓ * f.toW1pFunction.grad
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace c ℓ y) i) p.q
      (volume.restrict PParabolic.FunctionSpaces.unitCube) = _
    exact PParabolic.FunctionSpaces.affine_eLpNorm_smul c hℓ p
      (fun x => f.toW1pFunction.grad x i)

end PParabolic.FunctionSpaces
