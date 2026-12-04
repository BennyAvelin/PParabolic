/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.Analysis.Geometry.ComparisonGeometry

/-! Smooth affine approximations supported on stages of a cofinal box exhaustion. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.Elliptic.Internal.Comparison

/-- Choose one supported smooth
approximation of the affine zero-trace correction and strictly increasing stage
indices that eventually contain each support. The approximation and the lifted
functions use the same indices. -/
theorem exists_smooth_affine_approximation_on_cofinal_box_stages {n : ℕ} {D : Set (PParabolic.Space n)}
    (N : ℕ → ℕ) (lo hi : (m : ℕ) → Fin (N m) → PParabolic.Space n)
    (hcover : ∀ K, IsCompact K → K ⊆ D →
      ∃ m₀, ∀ m ≥ m₀,
        K ⊆ ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo m j) (hi m j))
    (p : PParabolic.Exponent) (g : PParabolic.Space n → ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hb : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b) :
    ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
    ∃ φ : ℕ → PParabolic.Space n → ℝ,
    ∃ m : ℕ → ℕ,
    ∃ v : ℕ → PParabolic.Space n → ℝ,
      b.toFun =ᵐ[volume.restrict D] (fun x => g x + z.toW1pFunction.toFun x) ∧
      (∀ l, ContDiff ℝ (⊤ : ℕ∞) (φ l) ∧ HasCompactSupport (φ l) ∧
        tsupport (φ l) ⊆
          ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo (m l) j) (hi (m l) j)) ∧
      StrictMono m ∧ Tendsto m atTop atTop ∧
      Tendsto (fun l => eLpNorm (fun x => φ l x - z.toW1pFunction.toFun x) p.q
        (volume.restrict D)) atTop (nhds 0) ∧
      (∀ i : Fin n, Tendsto
        (fun l => eLpNorm
          (fun x => fderiv ℝ (φ l) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
            z.toW1pFunction.grad x i) p.q (volume.restrict D)) atTop (nhds 0)) ∧
      (∀ l x, v l x = g x + φ l x) := by
  classical
  obtain ⟨z, hz⟩ := hb
  let φ : ℕ → PParabolic.Space n → ℝ := z.approx
  have hcompact (l : ℕ) : IsCompact (tsupport (φ l)) := by
    change IsCompact (tsupport (z.approx l))
    exact z.approx_hasCompactSupport l
  have hsuppD (l : ℕ) : tsupport (φ l) ⊆ D := by
    exact z.approx_support_subset l
  let start : ℕ → ℕ := fun l =>
    Classical.choose (hcover (tsupport (φ l)) (hcompact l) (hsuppD l))
  have hstart : ∀ l k, start l ≤ k →
      tsupport (φ l) ⊆
        ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo k j) (hi k j) := by
    intro l k hk
    exact (Classical.choose_spec
      (hcover (tsupport (φ l)) (hcompact l) (hsuppD l))) k hk
  let m : ℕ → ℕ := Nat.rec (start 0)
    (fun l previous => max (previous + 1) (start (l + 1)))
  have hstartLe : ∀ l, start l ≤ m l := by
    intro l
    induction l with
    | zero => rfl
    | succ l _ih =>
        change start (l + 1) ≤ max (m l + 1) (start (l + 1))
        exact le_max_right _ _
  have hstep : ∀ l, m l < m (l + 1) := by
    intro l
    change m l < max (m l + 1) (start (l + 1))
    exact (Nat.lt_succ_self (m l)).trans_le (le_max_left _ _)
  have hm : StrictMono m := strictMono_nat_of_lt_succ hstep
  have hmtendsto : Tendsto m atTop atTop := hm.tendsto_atTop
  have hsupport (l : ℕ) :
      tsupport (φ l) ⊆
        ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo (m l) j) (hi (m l) j) :=
    hstart l (m l) (hstartLe l)
  let v : ℕ → PParabolic.Space n → ℝ := fun l x => g x + φ l x
  refine ⟨z, φ, m, v, hz, ?_, hm, hmtendsto, z.tendsto_approx,
    z.tendsto_approx_grad, ?_⟩
  · intro l
    exact ⟨z.approx_smooth l, z.approx_hasCompactSupport l, hsupport l⟩
  · intro l x
    rfl

end PParabolic.Elliptic.Internal.Comparison

end
