/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- Separable C¹ spatial data and a continuous time coefficient determine
an Lp time path of the actual full Sobolev classes and their values. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.separable_lift_sobolev {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a b : ℝ)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f) (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ ℓ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD,
      MemLp ℓ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => f x+g t.val) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ((ℓ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
  let F := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev p hD
    (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p hD hDb f hf)
  let O := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev p hD
    (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p hD hDb (fun _ => (1:ℝ)) contDiff_const)
  let Z : PParabolic.FunctionSpaces.Evolution.ClosedTime a b → PParabolic.Sobolev p hD := fun t => F + g t.val • O
  have hZ : Continuous Z := continuous_const.add ((hg.comp continuous_subtype_val).smul continuous_const)
  obtain ⟨C,hC⟩ := (isCompact_range hZ).isBounded.exists_norm_le
  let ℓ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t => Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hℓ : MemLp ℓ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    let : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a b)
        (PParabolic.Sobolev p hD) := ⟨Or.inl inferInstance⟩
    apply MemLp.of_bound (hZ.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b)).aestronglyMeasurable C
    exact Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  refine ⟨ℓ,hℓ,?_,?_⟩
  · intro t
    have hF := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value p hD
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p hD hDb f hf)
    have hO := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value p hD
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p hD hDb (fun _ => (1:ℝ)) contDiff_const)
    have hadd := Lp.coeFn_add F.val.fst (g t.val • O.val.fst)
    have hmul := Lp.coeFn_smul (g t.val) O.val.fst
    filter_upwards [hF,hO,hadd,hmul] with x hFx hOx hax hmx
    change (F.val.fst + g t.val • O.val.fst) x = f x + g t.val
    rw [hax]
    simp only [Pi.add_apply]
    rw [hmx]
    change F.val.fst x + g t.val * O.val.fst x = _
    change F.val.fst x = f x at hFx
    change O.val.fst x = 1 at hOx
    rw [hFx,hOx,mul_one]
  · intro t
    have hF := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_gradient p hD
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p hD hDb f hf)
    have hO := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_gradient p hD
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p hD hDb (fun _ => (1:ℝ)) contDiff_const)
    have hadd := Lp.coeFn_add F.val.snd (g t.val • O.val.snd)
    have hmul := Lp.coeFn_smul (g t.val) O.val.snd
    filter_upwards [hF,hO,hadd,hmul] with x hFx hOx hax hmx
    change (F.val.snd + g t.val • O.val.snd) x = _
    rw [hax]
    simp only [Pi.add_apply]
    rw [hmx]
    change F.val.snd x + g t.val • O.val.snd x = _
    change F.val.snd x = PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) at hFx
    have hzero : O.val.snd x = 0 := by
      rw [hOx]
      apply PiLp.ext
      intro i
      simp [PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p]
    rw [hFx,hzero,smul_zero,add_zero]
end Wiener.Resolutivity.Dirichlet
end
