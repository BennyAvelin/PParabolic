/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.LiftDerivative
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.ScalarTime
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

/-- The identified L² lift pairs with graph values as the fixed spatial
pairing plus the literal time coefficient times the spatial integral. -/
private theorem source_separable_lift_pairing {n : ℕ}
    {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    {a b : ℝ} (f : PParabolic.Space n → ℝ) (hf : MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (g : ℝ → ℝ) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hU : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f x+g t.val) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ v : PParabolic.FunctionSpaces.ValueLp D,
      inner ℝ (U t) v =
        inner ℝ (hf.toLp f) v + g t.val * ∫ x, v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hone : MemLp (fun _ : PParabolic.Space n => (1:ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const 1
  let H : PParabolic.FunctionSpaces.ValueLp D := hf.toLp f
  let I : PParabolic.FunctionSpaces.ValueLp D := hone.toLp (fun _ => 1)
  have hint (v : PParabolic.FunctionSpaces.ValueLp D) : inner ℝ I v = ∫ x, v x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hone.coeFn_toLp] with x hx
    simp only [I,hx,RCLike.inner_apply,conj_trivial,mul_one]
  intro t v
  have hUeq : U t = H + g t.val • I := by
    apply Lp.ext
    filter_upwards [hU t, hf.coeFn_toLp,hone.coeFn_toLp,
      Lp.coeFn_add H (g t.val • I), Lp.coeFn_smul (g t.val) I] with x hu hf' hi ha hm
    rw [hu,ha]
    simp only [Pi.add_apply]
    rw [hm]
    change f x + g t.val = H x + g t.val * I x
    change H x = f x at hf'
    change I x = 1 at hi
    rw [hf',hi,mul_one]
  rw [hUeq,inner_add_left,real_inner_smul_left,hint]

section GraphIdentity
variable {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.instDD23LiftIdentity8f5d248b : NormedAddCommGroup (PParabolic.MixedGraph p hD) := inferInstance
local instance _root_.PParabolic.Comparison.Internal.instDD23LiftIdentityc213f9f2 : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
local instance _root_.PParabolic.Comparison.Internal.instDD23LiftIdentityf7bf366a : NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : NormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
local instance _root_.PParabolic.Comparison.Internal.instDD23LiftIdentitycb705f1c : NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) inferInstance (RingHom.id ℝ) inferInstance
    ℝ inferInstance inferInstance inferInstance

/-- The scalar time identity and exact lift/dual values imply the source
V*-valued distributional derivative identity for those same objects. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_separable_lift_distributional_identity
    (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    (f : PParabolic.Space n → ℝ) (hf : MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (g d : ℝ → ℝ) (hg : Continuous g) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hU : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f x+g t.val)
    (e : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (he : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∀ v : PParabolic.MixedGraph p hD,
      e t v = d t.val * ∫ x, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hscalar : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t.val*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, g t.val*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  intro v φ hφ hc hs
  let A : ℝ := ∫ x, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v x ∂PParabolic.FunctionSpaces.spatialMeasure D
  let B : ℝ := inner ℝ (hf.toLp f) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
  have h₁ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, e t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (d t.val*A)*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards with t
    rw [he t v]
  have h₂ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)*deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (B+g t.val*A)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards with t
    rw [Wiener.Resolutivity.Dirichlet.source_separable_lift_pairing hDb f hf g U hU (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)]
    rfl
  rw [h₁,h₂]
  exact PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_affine_pairing_time_identity a b hab g d hg φ hφ hs A B (hscalar φ hφ hc hs)
end GraphIdentity
end Wiener.Resolutivity.Dirichlet
end
