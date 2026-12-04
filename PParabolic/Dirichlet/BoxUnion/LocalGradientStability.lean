/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Dirichlet.BoxUnion.UseRawSupersolution
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- The original weak-solution data supply both local Sobolev-valued time
profiles on every compactly contained source cylinder. -/
private theorem dd51_source_profiles {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (b T : ℝ) (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder D b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder D b T) ⊆ U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁)
    (hu₂ : PParabolic.IsWeakSolution p U u₂) :
    ∃ z₁ z₂ : ℝ → PParabolic.Sobolev p hD,
      MemLp z₁ p.q (volume.restrict (Ioo b T)) ∧
      MemLp z₂ p.q (volume.restrict (Ioo b T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z₁ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          fun x => u₁ (x,t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z₂ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          fun x => u₂ (x,t)) := by
  obtain ⟨z₁, hz₁, hprofile₁⟩ := hu₁.1.2 D hD b T hbt hcompact hsubset
  obtain ⟨z₂, hz₂, hprofile₂⟩ := hu₂.1.2 D hD b T hbt hcompact hsubset
  exact ⟨z₁, z₂, hz₁, hz₂, hprofile₁, hprofile₂⟩

/-- The source weak equations, with the coherent gradients selected by their
source solution witnesses, subtract to the literal distributional difference
identity. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_difference_of_solutions {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (u₁ u₂ : PParabolic.Space n × ℝ → ℝ)
    (hu₁ : PParabolic.IsWeakSolution p U u₁)
    (hu₂ : PParabolic.IsWeakSolution p U u₂) :
    ∃ G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₁ G₁ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u₂ G₂ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (fun y => -(u₁ y - u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
          inner ℝ (PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
          (volume.restrict U) ∧
        (∫ y in U, -(u₁ y - u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
          inner ℝ (PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) = 0 := by
  obtain ⟨G₁, hG₁, _hweak₁⟩ := hu₁.2
  obtain ⟨G₂, hG₂, _hweak₂⟩ := hu₂.2
  have equation (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (hu : PParabolic.IsWeakSolution p U u)
      (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) ∧
        (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0 := by
    obtain ⟨H, hH, heq⟩ := hu.2
    obtain ⟨A, _hA, _hAE, _hiA, hunique⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu.1
    intro φ
    have h₁ := (hunique H hH.1 hH.2).2 φ
      φ.property.1 φ.property.2.1 φ.property.2.2
    have h₂ := (hunique G hG.1 hG.2).2 φ
      φ.property.1 φ.property.2.1 φ.property.2.2
    exact ⟨h₂.1, h₂.2.2.symm.trans (h₁.2.2.trans (heq φ))⟩
  have hEq₁ := equation u₁ G₁ hu₁ hG₁
  have hEq₂ := equation u₂ G₂ hu₂ hG₂
  refine ⟨G₁, G₂, hG₁, hG₂, ?_⟩
  intro φ
  have hpoint (y : PParabolic.Space n × ℝ) :
      -(u₁ y - u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) =
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₁ G₁ φ y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₂ G₂ φ y := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    rw [inner_sub_left]
    ring
  have hInt : Integrable
      (fun y => -(u₁ y - u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y))
      (volume.restrict U) := by
    exact ((hEq₁ φ).1.sub (hEq₂ φ).1).congr
      (Filter.Eventually.of_forall fun y => (hpoint y).symm)
  refine ⟨hInt, ?_⟩
  calc
    (∫ y in U, -(u₁ y - u₂ y) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (G₁ y) - PParabolic.Equation.pFlux p (G₂ y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)) =
      ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₁ G₁ φ y - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₂ G₂ φ y :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₁ G₁ φ y) -
        (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u₂ G₂ φ y) :=
        integral_sub (hEq₁ φ).1 (hEq₂ φ).1
    _ = 0 := by rw [(hEq₁ φ).2, (hEq₂ φ).2]; ring

end Wiener.Resolutivity.Dirichlet
namespace Wiener.Resolutivity.Dirichlet
private theorem dd51_cutoffPair_add
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (z w : PParabolic.Sobolev p hD) :
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq +
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair w q hq hcq =
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair (z + w) q hq hcq := by
  have hzwclass : (z + w).val = z.val + w.val := rfl
  apply WithLp.ofLp_injective p.q
  rw [WithLp.ofLp_add]
  apply Prod.ext
  · change (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).fst +
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair w q hq hcq).fst =
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair (z + w) q hq hcq).fst
    apply Lp.ext
    filter_upwards [
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae z q hq hcq,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae w q hq hcq,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae (z + w) q hq hcq,
      Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).fst
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair w q hq hcq).fst,
      Lp.coeFn_add z.val.fst w.val.fst] with x hz hw hzw hadd hsource
    calc
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).fst +
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair w q hq hcq).fst) x =
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).fst x +
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair w q hq hcq).fst x := by
            rw [hadd, Pi.add_apply]
      _ = q x * z.val.fst x + q x * w.val.fst x := by rw [hz, hw]
      _ = q x * (z.val.fst x + w.val.fst x) := by ring
      _ = q x * (z + w).val.fst x := by
        exact (congrArg (fun a : ℝ => q x * a) hsource).symm
      _ = (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair (z + w) q hq hcq).fst x := hzw.symm
  · change (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd +
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair w q hq hcq).snd =
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair (z + w) q hq hcq).snd
    apply Lp.ext
    filter_upwards [
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae z q hq hcq,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae w q hq hcq,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae (z + w) q hq hcq,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae z q hq hcq,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae w q hq hcq,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae (z + w) q hq hcq,
      Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair w q hq hcq).snd,
      Lp.coeFn_add z.val.fst w.val.fst,
      Lp.coeFn_add z.val.snd w.val.snd] with x hgz hgw hgzw hvz hvw hvzw hadd hvs hgs
    rw [hadd, Pi.add_apply, hgz, hgw, hgzw]
    have hsumGrad : (z + w).val.snd = z.val.snd + w.val.snd := by
      rw [hzwclass, WithLp.add_snd]
    have hsumValue : (z + w).val.fst = z.val.fst + w.val.fst := by
      rw [hzwclass, WithLp.add_fst]
    apply PiLp.ext
    intro i
    have hiGrad : ((z + w).val.snd x).ofLp i =
        (z.val.snd x).ofLp i + (w.val.snd x).ofLp i := by
      calc
        ((z + w).val.snd x).ofLp i =
            ((z.val.snd + w.val.snd) x).ofLp i :=
          congrArg (fun v : PParabolic.HilbertVec n => v.ofLp i)
            (congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) => f x) hsumGrad)
        _ = (z.val.snd x).ofLp i + (w.val.snd x).ofLp i := by
          rw [hgs, Pi.add_apply, WithLp.ofLp_add]
          rfl
    have hiValue : (z + w).val.fst x = z.val.fst x + w.val.fst x := by
      calc
        (z + w).val.fst x = (z.val.fst + w.val.fst) x :=
          congrArg (fun f : Lp ℝ p.q (volume.restrict D) => f x) hsumValue
        _ = z.val.fst x + w.val.fst x := hvs
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hiGrad, hiValue]
    ring


private theorem dd51_cutoffPair_smul
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (c : ℝ) (z : PParabolic.Sobolev p hD) :
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair (c • z) q hq hcq =
      c • PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq := by
  have hcz : (c • z).val = c • z.val := rfl
  apply WithLp.ofLp_injective p.q
  rw [WithLp.ofLp_smul]
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae (c • z) q hq hcq,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae z q hq hcq,
      Lp.coeFn_smul c z.val.fst,
      Lp.coeFn_smul c (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).fst]
      with x hczValue hz hsmulSource hsmulOutput
    have hczfst : (c • z).val.fst = c • z.val.fst := by
      rw [hcz, WithLp.smul_fst]
    calc
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair (c • z) q hq hcq).fst x =
          q x * (c • z).val.fst x := hczValue
      _ = c * (q x * z.val.fst x) := by
        rw [hczfst, hsmulSource, Pi.smul_apply, smul_eq_mul]
        ring
      _ = (c • (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).fst) x := by
        rw [hsmulOutput, Pi.smul_apply, smul_eq_mul, hz]
  · apply Lp.ext
    filter_upwards [
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae (c • z) q hq hcq,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae z q hq hcq,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae z q hq hcq,
      Lp.coeFn_smul c z.val.fst,
      Lp.coeFn_smul c z.val.snd,
      Lp.coeFn_smul c (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd]
      with x hczGradient hzGradient hzValue hsmulValue hsmulGradient hsmulOutput
    have hczfst : (c • z).val.fst = c • z.val.fst := by
      rw [hcz, WithLp.smul_fst]
    have hczsnd : (c • z).val.snd = c • z.val.snd := by
      rw [hcz, WithLp.smul_snd]
    rw [hczfst, hczsnd] at hczGradient
    rw [hsmulValue, hsmulGradient] at hczGradient
    simp only [Pi.smul_apply, smul_eq_mul] at hczGradient
    have hfactor :
        q x • (c • z.val.snd x) + (c * z.val.fst x) • PParabolic.FunctionSpaces.smoothSpatialGradient q x =
          c • (q x • z.val.snd x + z.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x) := by
      apply PiLp.ext
      intro i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    apply PiLp.ext
    intro i
    calc
      ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair (c • z) q hq hcq).snd x).ofLp i =
          (q x • (c • z.val.snd x) + (c • z.val.fst x) •
            PParabolic.FunctionSpaces.smoothSpatialGradient q x).ofLp i := by
              exact congrArg (fun v : PParabolic.HilbertVec n => v.ofLp i) hczGradient
      _ = (c • (q x • z.val.snd x + z.val.fst x •
          PParabolic.FunctionSpaces.smoothSpatialGradient q x)).ofLp i := by
            exact congrArg (fun v : PParabolic.HilbertVec n => v.ofLp i) hfactor
      _ = (c • (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd x).ofLp i := by
            rw [hzGradient]
      _ = (((c • PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd) x).ofLp i := by
            exact (congrArg (fun v : PParabolic.HilbertVec n => v.ofLp i) hsmulOutput).symm


private theorem dd51_withLp_pair_norm_le
    {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (z : WithLp r (α × β)) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  have hsplit : z = WithLp.toLp r (z.fst, (0 : β)) +
      WithLp.toLp r ((0 : α), z.snd) := by
    apply WithLp.ofLp_injective r
    rw [WithLp.ofLp_add]
    apply Prod.ext <;> simp
  calc
    ‖z‖ = ‖WithLp.toLp r (z.fst, (0 : β)) +
        WithLp.toLp r ((0 : α), z.snd)‖ := congrArg norm hsplit
    _ ≤ ‖WithLp.toLp r (z.fst, (0 : β))‖ +
        ‖WithLp.toLp r ((0 : α), z.snd)‖ :=
          norm_add_le (WithLp.toLp r (z.fst, (0 : β)))
            (WithLp.toLp r ((0 : α), z.snd))
    _ = ‖z.fst‖ + ‖z.snd‖ := by
      simp only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]


private theorem dd51_cutoffPair_value_norm_le
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (Cq : ℝ) (hbound : ∀ x, ‖q x‖ ≤ Cq)
    (z : PParabolic.Sobolev p hD) :
    ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).fst‖ ≤
      Cq * ‖z.val.fst‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae z q hq hcq] with x hx
  change ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).fst x‖ ≤
    Cq * ‖z.val.fst x‖
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)


private theorem dd51_cutoffPair_gradient_norm_le
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (Cq Cg : ℝ)
    (hqbound : ∀ x, ‖q x‖ ≤ Cq)
    (hgBound : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient q x‖ ≤ Cg)
    (z : PParabolic.Sobolev p hD) :
    ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd‖ ≤
      Cq * ‖z.val.snd‖ + Cg * ‖z.val.fst‖ := by
  let fMem := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_principal z hq hcq
  let gMem := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.memLp_cutoff_error z hq hcq
  let f : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    fMem.toLp (fun x => q x • z.val.snd x)
  let g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    gMem.toLp (fun x => z.val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x)
  have hgrad : (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd = f + g := by
    change (fMem.add gMem).toLp _ = _
    exact MemLp.toLp_add fMem gMem
  have hf : ‖f‖ ≤ Cq * ‖z.val.snd‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [fMem.coeFn_toLp] with x hx
    change ‖f x‖ ≤ Cq * ‖z.val.snd x‖
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right (hqbound x) (norm_nonneg _)
  have hg : ‖g‖ ≤ Cg * ‖z.val.fst‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [gMem.coeFn_toLp] with x hx
    change ‖g x‖ ≤ Cg * ‖z.val.fst x‖
    rw [hx, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgBound x) (norm_nonneg _)
  calc
    ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq).snd‖ = ‖f + g‖ := by rw [hgrad]
    _ ≤ ‖f‖ + ‖g‖ := norm_add_le _ _
    _ ≤ Cq * ‖z.val.snd‖ + Cg * ‖z.val.fst‖ := add_le_add hf hg



private def dd51_cutoffSobolevMap
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) :
    PParabolic.Sobolev p hD →ₗ[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p hD where
  toFun z := ⟨PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair z q hq hcq,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_mem_zeroTrace z q hq hcq hsq⟩
  map_add' z w := by
    apply Subtype.ext
    exact (dd51_cutoffPair_add p hD q hq hcq z w).symm
  map_smul' c z := by
    apply Subtype.ext
    exact dd51_cutoffPair_smul p hD q hq hcq c z

private theorem dd51_cutoffSobolevMap_norm_le
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (Cq Cg : ℝ) (hCq : 0 ≤ Cq) (hCg : 0 ≤ Cg)
    (hqbound : ∀ x, ‖q x‖ ≤ Cq)
    (hgBound : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient q x‖ ≤ Cg)
    (z : PParabolic.Sobolev p hD) :
    ‖dd51_cutoffSobolevMap p hD q hq hcq hsq z‖ ≤ (2 * Cq + Cg) * ‖z‖ := by
  let w := dd51_cutoffSobolevMap p hD q hq hcq hsq z
  have hv := dd51_cutoffPair_value_norm_le p hD q hq hcq Cq hqbound z
  have hg := dd51_cutoffPair_gradient_norm_le p hD q hq hcq Cq Cg hqbound hgBound z
  have hnorm : ‖w‖ ≤ ‖w.val.fst‖ + ‖w.val.snd‖ :=
    dd51_withLp_pair_norm_le p.q w.val
  have hfst : ‖z.val.fst‖ ≤ ‖z‖ := WithLp.norm_fst_le _ z.val
  have hsnd : ‖z.val.snd‖ ≤ ‖z‖ := WithLp.norm_snd_le _ z.val
  calc
    ‖w‖ ≤ ‖w.val.fst‖ + ‖w.val.snd‖ := hnorm
    _ ≤ Cq * ‖z.val.fst‖ + (Cq * ‖z.val.snd‖ + Cg * ‖z.val.fst‖) := by
      exact add_le_add hv hg
    _ ≤ Cq * ‖z‖ + (Cq * ‖z‖ + Cg * ‖z‖) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hfst hCq)
        (add_le_add (mul_le_mul_of_nonneg_left hsnd hCq)
          (mul_le_mul_of_nonneg_left hfst hCg))
    _ = (2 * Cq + Cg) * ‖z‖ := by ring

private def dd51_cutoffSobolevCLM
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (Cq Cg : ℝ) (hCq : 0 ≤ Cq) (hCg : 0 ≤ Cg)
    (hqbound : ∀ x, ‖q x‖ ≤ Cq)
    (hgBound : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient q x‖ ≤ Cg) :
    PParabolic.Sobolev p hD →L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
  (dd51_cutoffSobolevMap p hD q hq hcq hsq).mkContinuous (2 * Cq + Cg)
    (by
      have hnonneg : 0 ≤ 2 * Cq + Cg := by positivity
      intro z
      exact dd51_cutoffSobolevMap_norm_le p hD q hq hcq hsq Cq Cg hCq hCg
        hqbound hgBound z)

/-- Local multiplication sends the source Sobolev time profile into the actual
zero-trace class with the same time exponent. -/
private theorem dd51_localized_zeroTrace_profile
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (b T : ℝ) (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D)
    (Cq Cg : ℝ) (hCq : 0 ≤ Cq) (hCg : 0 ≤ Cg)
    (hqbound : ∀ x, ‖q x‖ ≤ Cq)
    (hgBound : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient q x‖ ≤ Cg)
    (z : ℝ → PParabolic.Sobolev p hD)
    (hz : MemLp z p.q (volume.restrict (Ioo b T))) :
    ∃ Tcut : PParabolic.Sobolev p hD →L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      (∀ w,
        (((Tcut w).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          fun x => q x * w.val.fst x) ∧
        ((Tcut w).val.snd =ᵐ[volume.restrict D]
          fun x => q x • w.val.snd x + w.val.fst x •
            PParabolic.FunctionSpaces.smoothSpatialGradient q x)) ∧
      MemLp (fun t => Tcut (z t)) p.q (volume.restrict (Ioo b T)) := by
  let Tcut := dd51_cutoffSobolevCLM p hD q hq hcq hsq Cq Cg hCq hCg
    hqbound hgBound
  refine ⟨Tcut, ?_, ?_⟩
  · intro w
    change (((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair w q hq hcq).fst : PParabolic.Space n → ℝ) =ᵐ[
      volume.restrict D] _) ∧ _
    exact ⟨PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_value_ae w q hq hcq,
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffPair_gradient_ae w q hq hcq⟩
  · exact Tcut.comp_memLp' hz

/-- The fixed temporal cutoff preserves the localized Sobolev profile in
the same zero-trace time space. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_timeWeighted_zeroTrace_profile
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (b T : ℝ) (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D)
    (Cq Cg : ℝ) (hCq : 0 ≤ Cq) (hCg : 0 ≤ Cg)
    (hqbound : ∀ x, ‖q x‖ ≤ Cq)
    (hgBound : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient q x‖ ≤ Cg)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (z : ℝ → PParabolic.Sobolev p hD)
    (hz : MemLp z p.q (volume.restrict (Ioo b T))) :
    ∃ Tcut : PParabolic.Sobolev p hD →L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      (∀ w,
        (((Tcut w).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          fun x => q x * w.val.fst x) ∧
        ((Tcut w).val.snd =ᵐ[volume.restrict D]
          fun x => q x • w.val.snd x + w.val.fst x •
            PParabolic.FunctionSpaces.smoothSpatialGradient q x)) ∧
      MemLp (fun t => η t • Tcut (z t)) p.q (volume.restrict (Ioo b T)) := by
  obtain ⟨Tcut, haction, hmem⟩ := Wiener.Resolutivity.Dirichlet.dd51_localized_zeroTrace_profile p hD b T q hq
    hcq hsq Cq Cg hCq hCg hqbound hgBound z hz
  obtain ⟨Cη, hCη⟩ := hη.continuous.norm.bddAbove_range_of_hasCompactSupport hcη.norm
  have htime : AEStronglyMeasurable η (volume.restrict (Ioo b T)) :=
    hη.continuous.aestronglyMeasurable.restrict
  have hweighted : MemLp (fun t => η t • Tcut (z t)) p.q
      (volume.restrict (Ioo b T)) := by
    apply hmem.of_le_mul (c := Cη) (htime.smul hmem.aestronglyMeasurable)
    filter_upwards with t
    change ‖η t • Tcut (z t)‖ ≤ Cη * ‖Tcut (z t)‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hCη (mem_range_self t)) (norm_nonneg _)
  exact ⟨Tcut, haction, hweighted⟩

end Wiener.Resolutivity.Dirichlet
end
