/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.GraphClosed
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.ExistCore
public import PParabolic.Equation.Operator.Euler.Equation
import PParabolic.Equation.Resolutivity.Data.DerivDetail
import PParabolic.Analysis.LpSections
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Resolutivity.Data

private theorem wholeSpaceEulerDerivative {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n) (lam : ℝ) (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
    (z v : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) :
    HasDerivAt
      (fun s : ℝ => PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g
        (z + s • v))
      (∫ x, ((z.val.fst - g : Lp ℝ 2
          (volume : Measure (PParabolic.Space n))) x) * v.val.fst x ∂volume +
        lam * ∫ x,
          inner ℝ (PParabolic.Equation.pFlux p (z.val.snd x)) (v.val.snd x) ∂volume) 0 := by
  let a : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) := z.val.fst - g
  let b : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) := v.val.fst
  let A : Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)) := z.val.snd
  let B : Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)) := v.val.snd
  have hfirstLine (s : ℝ) : (z + s • v).val.fst - g = a + s • b := by
    change ((z.val + s • v.val).fst - g) = a + s • b
    simp only [WithLp.add_fst, WithLp.smul_fst]
    dsimp [a, b]
    abel
  have hsecondLine (s : ℝ) : (z + s • v).val.snd = A + s • B := by
    change (z.val + s • v.val).snd = A + s • B
    simp only [WithLp.add_snd, WithLp.smul_snd]
    apply Lp.ext
    filter_upwards [] with x
    simp [A, B]
  have hvalLine : HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a)
  have hvalue : HasDerivAt
      (fun s : ℝ => (1 / 2 : ℝ) * ‖a + s • b‖ ^ (2 : ℕ))
      (∫ x, (a x) * b x ∂volume) 0 := by
    have h := hvalLine.norm_sq.const_mul (1 / 2 : ℝ)
    have hintegral : inner ℝ a b = ∫ x, a x * b x ∂volume := by
      simp only [MeasureTheory.L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]
    simpa [hintegral] using h
  have hgrad := PParabolic.Equation.Internal.lp_gradient_energy_directional_derivative p hn A B
  have henergy : HasDerivAt
      (fun s : ℝ => lam * (∫ x,
        ‖A x + s • B x‖ ^ p.val / p.val ∂volume))
      (lam * ∫ x,
        inner ℝ (PParabolic.Equation.pFlux p (A x)) (B x) ∂volume) 0 := by
    exact hgrad.2.2.const_mul lam
  have hcost (s : ℝ) :
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g (z + s • v) =
        (1 / 2 : ℝ) * ‖a + s • b‖ ^ (2 : ℕ) +
          lam * (∫ x, ‖A x + s • B x‖ ^ p.val / p.val ∂volume) := by
    rw [PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional]
    rw [hfirstLine, hsecondLine]
    rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral]
    have hpoint : (fun x : PParabolic.Space n => ‖(A + s • B) x‖ ^ p.val) =ᵐ[volume]
        fun x => ‖A x + s • B x‖ ^ p.val := by
      filter_upwards [Lp.coeFn_add A (s • B), Lp.coeFn_smul s B] with x hx hs
      rw [hx, Pi.add_apply, hs, Pi.smul_apply]
    rw [integral_congr_ae hpoint, integral_div]
    field_simp [p.pos.ne']
  have h := hvalue.add henergy
  have hrewrite :
      (fun s : ℝ => PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g (z + s • v)) =
        (fun s => (1 / 2 : ℝ) * ‖a + s • b‖ ^ (2 : ℕ) +
          lam * (∫ x, ‖A x + s • B x‖ ^ p.val / p.val ∂volume)) := by
    funext s
    exact hcost s
  have hsumfun :
      (fun s : ℝ => (1 / 2 : ℝ) * ‖a + s • b‖ ^ (2 : ℕ) +
        lam * (∫ x, ‖A x + s • B x‖ ^ p.val / p.val ∂volume)) =
      (fun s : ℝ => (1 / 2 : ℝ) * ‖a + s • b‖ ^ (2 : ℕ)) +
        (fun s : ℝ => lam * (∫ x, ‖A x + s • B x‖ ^ p.val / p.val ∂volume)) := rfl
  rw [hrewrite, hsumfun]
  exact h

private theorem wholeSpaceEuler_of_minimizer {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n)
    (lam : ℝ) (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
    (z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p)
    (hz : ∀ w, PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z ≤
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g w) :
    ∀ v : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
      ∫ x, ((z.val.fst - g : Lp ℝ 2
          (volume : Measure (PParabolic.Space n))) x) * v.val.fst x ∂volume +
        lam * ∫ x,
          inner ℝ (PParabolic.Equation.pFlux p (z.val.snd x)) (v.val.snd x) ∂volume = 0 := by
  intro v
  let line := fun s : ℝ => z + s • v
  have hzero : line 0 = z := by simp [line]
  have hlocal : IsLocalMin
      (fun s : ℝ => PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g (line s)) 0 := by
    apply Filter.Eventually.of_forall
    intro s
    change PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g (line 0) ≤ _
    rw [hzero]
    exact hz (line s)
  have hderiv := wholeSpaceEulerDerivative p hn lam g z v
  have hzero' := hlocal.hasDerivAt_eq_zero hderiv
  exact hzero'

private theorem convexOn_norm_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : ℝ) (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ q) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
  have hpow_mono : ‖a • x + b • y‖ ^ q ≤
      (a * ‖x‖ + b * ‖y‖) ^ q :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm (le_trans (by norm_num) hq)
  have hpow_convex :=
    (convexOn_rpow hq).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
  have hpow_convex' :
      (a * ‖x‖ + b * ‖y‖) ^ q ≤ a * ‖x‖ ^ q + b * ‖y‖ ^ q := by
    simpa only [smul_eq_mul] using hpow_convex
  exact le_trans hpow_mono hpow_convex'

private theorem convex_wholeSpaceResolventFunctional_line {n : ℕ}
    (p : PParabolic.Exponent) (lam : ℝ)
    (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
    (z w : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p)
    (hlam : 0 < lam) :
    ConvexOn ℝ Set.univ (fun s : ℝ =>
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g
        (z + s • (w - z))) := by
  let a : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) := z.val.fst - g
  let b : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) := w.val.fst - z.val.fst
  let A : Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)) := z.val.snd
  let B : Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)) := w.val.snd - z.val.snd
  have hc1 := (convexOn_norm_rpow (E := Lp ℝ 2
      (volume : Measure (PParabolic.Space n))) 2 (by norm_num : 1 ≤ (2 : ℝ))).comp_affineMap
    (AffineMap.lineMap a (a + b))
  have hquad : ConvexOn ℝ Set.univ (fun s : ℝ => ‖a + s • b‖ ^ (2 : ℝ)) := by
    simpa only [Set.preimage_univ, Function.comp_def, AffineMap.lineMap_apply_module',
      add_sub_cancel_left, add_comm] using hc1
  have hc2 := (convexOn_norm_rpow (E := Lp (PParabolic.HilbertVec n) p.q
      (volume : Measure (PParabolic.Space n)))
      p.val (le_of_lt p.one_lt)).comp_affineMap (AffineMap.lineMap A (A + B))
  have hgrad : ConvexOn ℝ Set.univ
      (fun s : ℝ => ‖A + s • B‖ ^ p.val) := by
    simpa only [Set.preimage_univ, Function.comp_def, AffineMap.lineMap_apply_module',
      add_sub_cancel_left, add_comm] using hc2
  let F1 : ℝ → ℝ := fun s => ‖a + s • b‖ ^ (2 : ℝ)
  let F2 : ℝ → ℝ := fun s => ‖A + s • B‖ ^ p.val
  have hcoef : 0 ≤ lam / p.val := div_nonneg hlam.le p.pos.le
  have hconv' : ConvexOn ℝ Set.univ (fun s => (1 / 2 : ℝ) * F1 s +
      (lam / p.val) * F2 s) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ c d hc hd hcd
    have h1 := hquad.2 (Set.mem_univ x) (Set.mem_univ y) hc hd hcd
    have h2 := hgrad.2 (Set.mem_univ x) (Set.mem_univ y) hc hd hcd
    simp only [smul_eq_mul] at h1 h2
    dsimp [F1, F2]
    have h2' := mul_le_mul_of_nonneg_left h2 hcoef
    have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : 0 ≤ (1 / 2 : ℝ))
    nlinarith [h1', h2']
  have heq : (fun s : ℝ => PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g
      (z + s • (w - z))) = fun s => (1 / 2 : ℝ) * F1 s +
        (lam / p.val) * F2 s := by
    funext s
    have hfirst : (z + s • (w - z)).val.fst - g = a + s • b := by
      change ((z.val + s • (w.val - z.val)).fst - g) = a + s • b
      simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.sub_fst]
      dsimp [a, b]
      abel
    have hsecond : (z + s • (w - z)).val.snd = A + s • B := by
      change (z.val + s • (w.val - z.val)).snd = A + s • B
      simp only [WithLp.add_snd, WithLp.smul_snd, WithLp.sub_snd]
      rfl
    rw [PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional, hfirst, hsecond,
      ← Real.rpow_natCast]
    rfl
  exact hconv'.congr (fun s hs => (congrFun heq s).symm)

private theorem wholeSpaceEuler_of_identity_minimizer {n : ℕ}
    (p : PParabolic.Exponent) (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
    (z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p)
    (hz : ∀ v : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
      ∫ x, ((z.val.fst - g : Lp ℝ 2
          (volume : Measure (PParabolic.Space n))) x) * v.val.fst x ∂volume +
        lam * ∫ x,
          inner ℝ (PParabolic.Equation.pFlux p (z.val.snd x)) (v.val.snd x) ∂volume = 0) :
    ∀ w, PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g z ≤
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g w := by
  intro w
  let d : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p := w - z
  let f := fun s : ℝ => PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g (z + s • d)
  have hconv := convex_wholeSpaceResolventFunctional_line p lam g z w hlam
  have hderiv := wholeSpaceEulerDerivative p hn lam g z d
  have hzero : HasDerivAt f 0 0 := by
    have hderiv' : HasDerivAt f
        (∫ x, ((z.val.fst - g : Lp ℝ 2
            (volume : Measure (PParabolic.Space n))) x) * d.val.fst x ∂volume +
          lam * ∫ x,
            inner ℝ (PParabolic.Equation.pFlux p (z.val.snd x)) (d.val.snd x) ∂volume) 0 := by
      simpa only [f, d] using hderiv
    simpa only [hz d] using hderiv'
  have hslope := hconv.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (1 : ℝ)) (by norm_num) hzero
  have hle : f 0 ≤ f 1 := by
    have hslope' : 0 ≤ (f 1 - f 0) / (1 - 0) := by
      simpa [f, d, slope_def_field] using hslope
    linarith
  simpa [f, d] using hle

/-- The whole-space resolvent is the unique minimizer in the actual `H_p` graph. -/
noncomputable def _root_.PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n))) :
    PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p :=
  Classical.choose (ExistsUnique.exists
    (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam g))

/-- The resolvent satisfies the source weak Euler identity, and that identity
characterizes the same `H_p` minimizer. The integrability conjuncts make both
displayed pairings finite on the original graph data. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_euler_characterization {n : ℕ}
    (p : PParabolic.Exponent) (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n))) :
    (∀ v : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
      Integrable (fun x : PParabolic.Space n =>
        ((PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst - g) x * v.val.fst x) volume ∧
      Integrable (fun x : PParabolic.Space n =>
        inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.snd x))
          (v.val.snd x)) volume ∧
      (∫ x, ((PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst - g) x *
          v.val.fst x ∂volume +
        lam * ∫ x,
          inner ℝ (PParabolic.Equation.pFlux p ((PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.snd x))
            (v.val.snd x) ∂volume = 0)) ∧
    (∀ z : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
      (∀ v : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p,
        ∫ x, ((z.val.fst - g) : Lp ℝ 2
            (volume : Measure (PParabolic.Space n))) x * v.val.fst x ∂volume +
          lam * ∫ x,
            inner ℝ (PParabolic.Equation.pFlux p (z.val.snd x)) (v.val.snd x) ∂volume = 0) ↔
        z = PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g) := by
  rcases PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam g with
    ⟨u, hu, hunique⟩
  have hspec := Classical.choose_spec (ExistsUnique.exists
    (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer p hn lam hlam g))
  have hchoice : PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g = u := hunique _ hspec
  have hmin (w : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p) :
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g
        (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g) ≤
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g w := by
    simpa [hchoice] using hu w
  constructor
  · intro v
    have hgrad := PParabolic.Equation.Internal.lp_gradient_energy_directional_derivative p hn
      (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.snd v.val.snd
    have hvalue : Integrable (fun x : PParabolic.Space n =>
        ((PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst - g) x * v.val.fst x) volume := by
      exact (Lp.memLp ((PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst - g)).integrable_mul
        (Lp.memLp v.val.fst)
    refine ⟨hvalue, hgrad.2.1, ?_⟩
    exact Wiener.Resolutivity.Data.wholeSpaceEuler_of_minimizer p hn lam g (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g) hmin v
  · intro z
    constructor
    · intro hz
      have hzmin := Wiener.Resolutivity.Data.wholeSpaceEuler_of_identity_minimizer p hn lam hlam g z hz
      simpa [hchoice] using hunique z hzmin
    · intro hz
      subst z
      intro v
      exact (Wiener.Resolutivity.Data.wholeSpaceEuler_of_minimizer p hn lam g
        (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g) hmin v)

end Wiener.Resolutivity.Data

end
