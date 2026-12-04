/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The translated spatial-ball mass combines the fixed source energy estimate
and common spatial modulus to give the full limit as `λ` tends to zero. -/
module
public import PParabolic.Equation.Resolutivity.Data.Energy
public import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.AnchorBound
import PParabolic.Analysis.LpSections
import Mathlib.Tactic
import PParabolic.Equation.Operator.Reaction.ReactionPrimitive
import PParabolic.Equation.Evolution.CellReaction
import PParabolic.Equation.Operator.Euler.FluxPairing
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Data

private theorem sqrt_integral_sq_eq_eLpNorm_toReal
    {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hf : MemLp f 2 (volume : Measure (PParabolic.Space n))) :
    Real.sqrt (∫ x, |f x| ^ (2 : ℝ) ∂(volume : Measure (PParabolic.Space n))) =
      (eLpNorm f 2 (volume : Measure (PParabolic.Space n))).toReal := by
  have hfiAbs : Integrable (fun x => |f x| ^ (2 : ℝ)) volume := by
    have h := hf.integrable_norm_rpow (by norm_num) (by norm_num)
    have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simpa only [Real.norm_eq_abs, htwo] using h
  have hfi : Integrable (fun x => f x ^ 2) volume := by
    simpa only [Real.rpow_two, sq_abs] using hfiAbs
  have hsquare : (∫ x, f x ^ 2 ∂volume) = ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    simp
  have hpower : (∫ x, |f x| ^ (2 : ℝ) ∂volume) = ∫ x, f x ^ 2 ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [Real.rpow_two, sq_abs]
  rw [hpower, hsquare, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae hf.coeFn_toLp)

/-- Assuming `hzg` identifies the competitor's value with `g` almost everywhere and `hgradient`
bounds its energy, the squared distance from the resolvent to `g` is bounded by the stated
quantity. -/
private theorem wholeSpaceResolvent_slice_energy_bound {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent) {lam : ℝ} (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
    (z : PParabolic.Sobolev p
      (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))))
    (hzg : (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
      (g : PParabolic.Space n → ℝ))
    (B : ℝ)
    (hgradient : ∫ x, ‖z.val.snd x‖ ^ p.val
      ∂(volume : Measure (PParabolic.Space n)) ≤ B) :
    ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst - g‖ ^ (2 : ℕ)
      ≤ 2 * lam * B / p.val := by
  let gradientMem : MemLp (fun x : PParabolic.Space n => z.val.snd x) p.q
      (volume : Measure (PParabolic.Space n)) := by
    simpa only [Measure.restrict_univ] using (Lp.memLp z.val.snd)
  let gradient : Lp (PParabolic.HilbertVec n) p.q
      (volume : Measure (PParabolic.Space n)) :=
    gradientMem.toLp (fun x => z.val.snd x)
  have hgradientAE : (gradient : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
      fun x => z.val.snd x := gradientMem.coeFn_toLp
  have hgradientRest : (fun x : PParabolic.Space n => z.val.snd x) =ᵐ[
      volume.restrict (Set.univ : Set (PParabolic.Space n))]
      fun x => gradient x := by
    simpa only [Measure.restrict_univ] using hgradientAE.symm
  have hvalueRest : (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[
      volume.restrict (Set.univ : Set (PParabolic.Space n))]
      (g : PParabolic.Space n → ℝ) := by
    simpa only [Measure.restrict_univ] using hzg
  let pair : WithLp 1
      (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
        Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))) :=
    WithLp.toLp 1 (g, gradient)
  have hpairWeak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
      (pair.fst : PParabolic.Space n → ℝ)
      (fun x i => pair.snd x i) := by
    have hzweak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
        (z.val.fst : PParabolic.Space n → ℝ)
        (fun x i => z.val.snd x i) := z.property
    have hcoordinate : ∀ i : Fin n,
        (fun x => z.val.snd x i) =ᵐ[
          volume.restrict (Set.univ : Set (PParabolic.Space n))]
          fun x => pair.snd x i := by
      intro i
      filter_upwards [hgradientRest] with x hx
      exact congrArg (fun v : PParabolic.HilbertVec n => v i) hx
    have hzdata := (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hzweak) hvalueRest hcoordinate)
    simpa [pair] using hzdata
  let competitor : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
      (n := n) p :=
    ⟨pair, (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff
      (n := n) p pair).2 hpairWeak⟩
  have hmin : ∀ w : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule
      (n := n) p,
      PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g) ≤
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g w := by
    change ∀ w, PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g
        (Classical.choose (ExistsUnique.exists
          (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer
            p hn lam hlam g))) ≤
        PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional p lam g w
    exact Classical.choose_spec (ExistsUnique.exists
      (PParabolic.FunctionSpaces.Internal.Resolutivity.Data.exists_unique_wholeSpaceResolvent_minimizer
        p hn lam hlam g))
  have hcompare := hmin competitor
  have hcompareRaw :
      (1 / 2 : ℝ) *
          ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst - g‖ ^ 2 +
        lam / p.val *
          ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.snd‖ ^ p.val ≤
      lam / p.val * ‖gradient‖ ^ p.val := by
    simpa [PParabolic.FunctionSpaces.Internal.Resolutivity.wholeSpaceResolventFunctional, competitor, pair] using hcompare
  have hgradientNormEq : ‖gradient‖ ^ p.val = ‖z.val.snd‖ ^ p.val := by
    rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p gradient,
      PParabolic.Analysis.Internal.lp_norm_rpow_integral p z.val.snd]
    have hIntegrand : (fun x : PParabolic.Space n => ‖gradient x‖ ^ p.val) =ᵐ[volume]
        fun x => ‖z.val.snd x‖ ^ p.val := by
      filter_upwards [hgradientAE] with x hx
      rw [hx]
    simpa only [Measure.restrict_univ] using (integral_congr_ae hIntegrand)
  have hcompare' :
      (1 / 2 : ℝ) *
          ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst - g‖ ^ 2 +
        lam / p.val *
          ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.snd‖ ^ p.val ≤
      lam / p.val * ‖z.val.snd‖ ^ p.val := by
    rw [hgradientNormEq] at hcompareRaw
    exact hcompareRaw
  have hresolventGradientNonneg :
      0 ≤ lam / p.val *
        ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.snd‖ ^ p.val :=
    mul_nonneg (div_nonneg hlam.le p.pos.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hdifferenceBound :
      ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst - g‖ ^ 2 ≤
        2 * (lam / p.val) * ‖z.val.snd‖ ^ p.val := by
    nlinarith [hcompare', hresolventGradientNonneg]
  have hgradientNorm : ‖z.val.snd‖ ^ p.val ≤ B := by
    rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p z.val.snd]
    simpa only [setIntegral_univ] using hgradient
  have hcoefficient : 0 ≤ 2 * (lam / p.val) :=
    mul_nonneg (by norm_num) (div_nonneg hlam.le p.pos.le)
  calc
    ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g).val.fst - g‖ ^ (2 : ℕ)
        ≤ 2 * (lam / p.val) * ‖z.val.snd‖ ^ p.val := hdifferenceBound
    _ ≤ 2 * (lam / p.val) * B := mul_le_mul_of_nonneg_left hgradientNorm hcoefficient
    _ = 2 * lam * B / p.val := by ring

/-- Assuming `hvalue` identifies the Sobolev slices with the continuous datum almost everywhere,
`hsp` and `htime` give spatial and temporal Lipschitz bounds, and `hB` and `hBdd` give a finite
uniform energy bound, each resolvent has a unique continuous representative with the same
modulus. These representatives converge uniformly to the datum as `λ` tends to zero. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_uniform_limit_of_ball_mass
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {T Lx Lt : ℝ}
    (hT : 0 < T)
    (G : PParabolic.Space n × Icc (0 : ℝ) T → ℝ) (hG : Continuous G)
    (hSupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧
      ∀ t x, x ∉ K → G (x, t) = 0)
    (z : ∀ _t : Icc (0 : ℝ) T,
      PParabolic.Sobolev p
        (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))))
    (hvalue : ∀ t, (z t).val.fst =ᵐ[volume] fun x => G (x, t))
    (hsp : ∀ t x y, |G (x, t) - G (y, t)| ≤
      Lx * PParabolic.spatialLength (x - y))
    (htime : ∀ x s t, |G (x, t) - G (x, s)| ≤
      Lt * |(t : ℝ) - (s : ℝ)|)
    (B : ℝ)
    (hB : B = sSup (Set.range fun t : Icc (0 : ℝ) T =>
      ∫ x, ‖(z t).val.snd x‖ ^ p.val ∂(volume : Measure (PParabolic.Space n))))
    (hBdd : BddAbove (Set.range fun t : Icc (0 : ℝ) T =>
      ∫ x, ‖(z t).val.snd x‖ ^ p.val ∂(volume : Measure (PParabolic.Space n)))) :
    (∀ x₀ r, 0 < r →
      0 < volume {x : PParabolic.Space n | PParabolic.spatialLength (x₀ - x) < r}) ∧
    (∀ lam : ℝ, (hlam : 0 < lam) → ∀ t : Icc (0 : ℝ) T,
      ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
        (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst -
        PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t‖ ^ (2 : ℕ) ≤
        2 * lam * B / p.val) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ 2 * Lx * r ≤ ε / 2 ∧
      (2 * Lx = 0 → r = 1) ∧
      0 < volume (PParabolic.euclideanBall (n := n) r) ∧
      0 < (ε / 2) ^ (2 : ℕ) *
        (volume (PParabolic.euclideanBall (n := n) r)).toReal ∧
      ∀ lam : ℝ, (hlam : 0 < lam) →
        ∃! F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
          Continuous F ∧
          (∀ t, (fun x => F (x, t)) =ᵐ[volume]
            fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
              (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst x) ∧
          (∀ x y t s,
            |F (x, t) - F (y, s)| ≤
              Lx * PParabolic.spatialLength (x-y) + Lt * |(t : ℝ) - (s : ℝ)|) ∧
          (∀ x₀ t, ε ≤ |F (x₀, t) - G (x₀, t)| →
            (∀ x, PParabolic.spatialLength (x₀-x) < r →
              ε / 2 ≤ |F (x, t) - G (x, t)|) ∧
            (ε / 2) ^ (2 : ℕ) * (volume (PParabolic.euclideanBall (n := n) r)).toReal ≤
              ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
                (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst -
                PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t‖ ^ (2 : ℕ))) ∧
      (∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ lam : ℝ, (hlam : 0 < lam) → lam < δ →
      ∃! F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
        Continuous F ∧
        (∀ t, (fun x => F (x, t)) =ᵐ[volume]
          fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
            (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst x) ∧
        (∀ x y t s,
          |F (x, t) - F (y, s)| ≤
            Lx * PParabolic.spatialLength (x-y) + Lt * |(t : ℝ) - (s : ℝ)|) ∧
        (∀ x t, |F (x, t) - G (x, t)| < ε)) := by
  classical
  have hBnonneg : 0 ≤ B := by
    rw [hB]
    let tzero : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
    have hnonneg : 0 ≤ ∫ x, ‖(z tzero).val.snd x‖ ^ p.val
        ∂(volume : Measure (PParabolic.Space n)) :=
      integral_nonneg (fun x => by positivity)
    exact hnonneg.trans (le_csSup hBdd ⟨tzero, rfl⟩)
  have htranslatedBallPos :
      ∀ x₀ r, 0 < r →
        0 < volume {x : PParabolic.Space n | PParabolic.spatialLength (x₀-x) < r} := by
    intro x₀ r hr
    have h := PParabolic.FunctionSpaces.Internal.lipschitz_L2_anchor_bound
      (f := fun _ : PParabolic.Space n => (0 : ℝ)) (L := 1) (M := 0) (r := r) hr
      (by
        intro x y
        have hnonneg : 0 ≤ PParabolic.spatialLength (x-y) := by
          unfold PParabolic.spatialLength
          exact Real.sqrt_nonneg _
        simpa only [Pi.zero_apply, sub_self, abs_zero, NNReal.coe_one, one_mul] using hnonneg)
      (MemLp.zero : MemLp (fun _ : PParabolic.Space n => (0 : ℝ))
        (ENNReal.ofReal 2) (volume : Measure (PParabolic.Space n)))
      (by simp) x₀
    exact h.2.1
  have hEnergyResult :=
    PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_uniform_L2_energy
      hn p hT G hG hSupport z hvalue hsp htime B hB hBdd
  have hLxnonneg : 0 ≤ Lx := by
    let y : PParabolic.Space n := fun _ => 1
    have hy : y ≠ 0 := by
      intro hy
      have hzero := congrFun hy ⟨0, hn⟩
      norm_num [y] at hzero
    have hvec : (0 : PParabolic.Space n) - y ≠ 0 := by
      intro hsub
      apply hy
      exact (sub_eq_zero.mp hsub).symm
    have hdist : 0 < PParabolic.spatialLength ((0 : PParabolic.Space n) - y) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      apply norm_pos_iff.mpr
      intro hzero
      have hcoord := congrArg (fun q : PParabolic.HilbertVec n => q.toVec) hzero
      have hveczero : (0 : PParabolic.Space n) - y = 0 := by
        ext i
        have hi := congrFun hcoord i
        simpa [PParabolic.HilbertVec.toVec] using hi
      exact hvec hveczero
    let tzero : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
    have hsource := hsp tzero 0 y
    have hprod : 0 ≤ Lx * PParabolic.spatialLength ((0 : PParabolic.Space n) - y) :=
      (abs_nonneg _).trans hsource
    by_contra h
    have hLxneg : Lx < 0 := lt_of_not_ge h
    exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos hLxneg hdist)
  let L : NNReal := ⟨2 * Lx, mul_nonneg (by norm_num) hLxnonneg⟩
  have hLreal : (L : ℝ) = 2 * Lx := rfl
  have hLnonneg : 0 ≤ (L : ℝ) := by rw [hLreal]; positivity
  have hBallArgument :
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ 2 * Lx * r ≤ ε / 2 ∧
        (2 * Lx = 0 → r = 1) ∧
        0 < volume (PParabolic.euclideanBall (n := n) r) ∧
        0 < (ε / 2) ^ (2 : ℕ) *
          (volume (PParabolic.euclideanBall (n := n) r)).toReal ∧
        ∀ lam : ℝ, (hlam : 0 < lam) →
          ∃! F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
            Continuous F ∧
            (∀ t, (fun x => F (x, t)) =ᵐ[volume]
              fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
                (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst x) ∧
            (∀ x y t s,
              |F (x, t) - F (y, s)| ≤
                Lx * PParabolic.spatialLength (x-y) + Lt * |(t : ℝ) - (s : ℝ)|) ∧
            (∀ x₀ t, ε ≤ |F (x₀, t) - G (x₀, t)| →
              (∀ x, PParabolic.spatialLength (x₀-x) < r →
                ε / 2 ≤ |F (x, t) - G (x, t)|) ∧
              (ε / 2) ^ (2 : ℕ) * (volume (PParabolic.euclideanBall (n := n) r)).toReal ≤
                ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
                  (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst -
                  PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t‖ ^ (2 : ℕ)) := by
    intro ε hε
    let r : ℝ := if L = 0 then 1 else ε / (4 * (L : ℝ))
    have hr : 0 < r := by
      dsimp [r]
      split
      · norm_num
      · positivity
    have hsecond : (L : ℝ) * r < ε / 2 := by
      dsimp [r]
      by_cases hL : L = 0
      · simp [hL, hε]
      · have hLrealNe : (L : ℝ) ≠ 0 := by
          intro hz
          apply hL
          exact NNReal.coe_injective hz
        have hLpos : 0 < (L : ℝ) := lt_of_le_of_ne hLnonneg (Ne.symm hLrealNe)
        have heq : (L : ℝ) * (ε / (4 * (L : ℝ))) = ε / 4 := by
          field_simp [ne_of_gt hLpos]
        rw [if_neg hL, heq]
        linarith
    have hLr : 2 * Lx * r ≤ ε / 2 := by
      rw [← hLreal]
      exact hsecond.le
    have hzero : 2 * Lx = 0 → r = 1 := by
      intro hz
      have hLzero : L = 0 := by
        apply NNReal.coe_injective
        rw [hLreal]
        exact hz
      simp [r, hLzero]
    have hballVol : 0 < volume (PParabolic.euclideanBall (n := n) r) := by
      have h := htranslatedBallPos (0 : PParabolic.Space n) r hr
      have hset : {x : PParabolic.Space n | PParabolic.spatialLength (0-x) < r} =
          PParabolic.euclideanBall (n := n) r := by
        ext x
        simp [PParabolic.euclideanBall, PParabolic.Analysis.spatialLength_eq_norm]
      rw [← hset]
      exact h
    have hballFinite : volume (PParabolic.euclideanBall (n := n) r) < ⊤ :=
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).measure_lt_top
    have hballToReal : 0 < (volume (PParabolic.euclideanBall (n := n) r)).toReal :=
      ENNReal.toReal_pos hballVol.ne' hballFinite.ne
    have hpositiveBound : 0 < (ε / 2) ^ (2 : ℕ) *
        (volume (PParabolic.euclideanBall (n := n) r)).toReal := by positivity
    have hBallForLam : ∀ lam : ℝ, (hlam : 0 < lam) →
        ∃! F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
          Continuous F ∧
          (∀ t, (fun x => F (x, t)) =ᵐ[volume]
            fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
              (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst x) ∧
          (∀ x y t s,
            |F (x, t) - F (y, s)| ≤
              Lx * PParabolic.spatialLength (x-y) + Lt * |(t : ℝ) - (s : ℝ)|) ∧
          (∀ x₀ t, ε ≤ |F (x₀, t) - G (x₀, t)| →
            (∀ x, PParabolic.spatialLength (x₀-x) < r →
              ε / 2 ≤ |F (x, t) - G (x, t)|) ∧
            (ε / 2) ^ (2 : ℕ) * (volume (PParabolic.euclideanBall (n := n) r)).toReal ≤
              ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
                (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst -
                PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t‖ ^ (2 : ℕ)) := by
      intro lam hlam
      rcases hEnergyResult lam hlam with ⟨F, hFc, hFslice, hFunique,
        hFjoint, hFbound, hFsup, hDifferenceRep, hEnergySup⟩
      let data : Icc (0 : ℝ) T → Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
        fun t => PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t
      have hDataAE := PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp_ae G hG hSupport
      have hprop : ∀ x₀ t, ε ≤ |F (x₀, t) - G (x₀, t)| →
          (∀ x, PParabolic.spatialLength (x₀-x) < r →
            ε / 2 ≤ |F (x, t) - G (x, t)|) ∧
          (ε / 2) ^ (2 : ℕ) * (volume (PParabolic.euclideanBall (n := n) r)).toReal ≤
            ‖(PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
              (data t)).val.fst - data t‖ ^ (2 : ℕ) := by
        intro x₀ t hcenter
        let f : PParabolic.Space n → ℝ := fun y => F (y, t) - G (y, t)
        have hrep : f =ᵐ[volume] fun y =>
            (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst y - data t y := by
          filter_upwards [hFslice t, hDataAE t] with y hFy hGy
          dsimp [f]
          rw [hFy, ← hGy]
        let difference : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst - data t
        have hrepDiff : f =ᵐ[volume] fun y => difference y :=
          hrep.trans (Lp.coeFn_sub _ _).symm
        have hmem : MemLp f 2 (volume : Measure (PParabolic.Space n)) := by
          have hbase : MemLp (fun y : PParabolic.Space n =>
              (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst y -
                data t y) 2 (volume : Measure (PParabolic.Space n)) :=
            (Lp.memLp (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
              (data t)).val.fst).sub (Lp.memLp (data t))
          exact hbase.ae_eq hrep.symm
        have hLip : ∀ x y : PParabolic.Space n,
            |f x - f y| ≤ (L : ℝ) * PParabolic.spatialLength (x-y) := by
          intro x y
          have hFxy := hFjoint x y t t
          have hGxy := hsp t x y
          have hmod : 2 * Lx * PParabolic.spatialLength (x-y) ≤
              (L : ℝ) * PParabolic.spatialLength (x-y) := by rw [hLreal]
          calc
            |f x - f y| = |(F (x,t) - F (y,t)) - (G (x,t) - G (y,t))| := by
              dsimp [f]
              congr 1
              ring
            _ = |(F (x,t) - F (y,t)) + -(G (x,t) - G (y,t))| := by rfl
            _ ≤ |F (x,t) - F (y,t)| + |-(G (x,t) - G (y,t))| := abs_add_le _ _
            _ = |F (x,t) - F (y,t)| + |G (x,t) - G (y,t)| := by simp only [abs_neg]
            _ ≤ Lx * PParabolic.spatialLength (x-y) + Lx * PParabolic.spatialLength (x-y) :=
              add_le_add (by simpa using hFxy) hGxy
            _ = 2 * Lx * PParabolic.spatialLength (x-y) := by ring
            _ ≤ (L : ℝ) * PParabolic.spatialLength (x-y) := hmod
        have hmemAnchor : MemLp f (ENNReal.ofReal 2)
            (volume : Measure (PParabolic.Space n)) := by simpa using hmem
        have hnormEq : Real.sqrt (∫ y, |f y| ^ (2 : ℝ) ∂volume) = ‖difference‖ := by
          calc
            _ = (eLpNorm f 2 volume).toReal := Wiener.Resolutivity.Data.sqrt_integral_sq_eq_eLpNorm_toReal hmem
            _ = (eLpNorm (fun y => difference y) 2 volume).toReal :=
              congrArg ENNReal.toReal (eLpNorm_congr_ae hrepDiff)
            _ = ‖difference‖ := by rw [Lp.norm_def]
        have hAnchor (x₀ : PParabolic.Space n) := PParabolic.FunctionSpaces.Internal.lipschitz_L2_anchor_bound f L
          ‖difference‖ r hr hLip hmemAnchor (le_of_eq hnormEq) x₀
        have hcenterf : ε ≤ |f x₀| := by simpa [f] using hcenter
        constructor
        · intro x hx
          have hnear := (hAnchor x₀).1 x hx
          have hLr : (L : ℝ) * r ≤ ε / 2 := hsecond.le
          have hlocal : ε / 2 ≤ |f x| := by linarith
          simpa [f] using hlocal
        · have hpoint : |f x₀| ≤ ‖difference‖ /
              Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal + (L : ℝ) * r :=
            (hAnchor x₀).2.2.2.2
          have hLr : (L : ℝ) * r ≤ ε / 2 := hsecond.le
          have hlower : ε / 2 ≤ ‖difference‖ /
              Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal := by
            linarith
          have hmul : ε / 2 * Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal ≤
              ‖difference‖ := (le_div_iff₀ (Real.sqrt_pos.2 hballToReal)).mp hlower
          have hquad :
              (ε / 2 * Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal) ^ 2 ≤
                ‖difference‖ ^ (2 : ℕ) := by
            have haNonneg : 0 ≤ ε / 2 *
                Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal :=
              mul_nonneg (by positivity) (Real.sqrt_nonneg _)
            have hsumNonneg : 0 ≤ ‖difference‖ + ε / 2 *
                Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal :=
              add_nonneg (norm_nonneg difference) haNonneg
            have hprod := mul_nonneg (sub_nonneg.mpr hmul) hsumNonneg
            nlinarith [hprod]
          have hlowerNorm : (ε / 2) ^ (2 : ℕ) *
              (volume (PParabolic.euclideanBall (n := n) r)).toReal ≤
                ‖difference‖ ^ (2 : ℕ) := by
            calc
              (ε / 2) ^ (2 : ℕ) *
                  (volume (PParabolic.euclideanBall (n := n) r)).toReal =
                (ε / 2 * Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hballToReal.le]
              _ ≤ ‖difference‖ ^ (2 : ℕ) := hquad
          simpa [difference] using hlowerNorm
      refine ⟨F, ⟨hFc, hFslice, hFjoint, hprop⟩, ?_⟩
      intro F' hF'
      exact hFunique F' hF'.1 hF'.2.1
    exact ⟨r, hr, hLr, hzero, hballVol, hpositiveBound, hBallForLam⟩
  have hUniformResult :
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ lam : ℝ, (hlam : 0 < lam) → lam < δ →
          ∃! F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
            Continuous F ∧
            (∀ t, (fun x => F (x, t)) =ᵐ[volume]
              fun x => (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
                (PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t)).val.fst x) ∧
            (∀ x y t s,
              |F (x, t) - F (y, s)| ≤
                Lx * PParabolic.spatialLength (x-y) + Lt * |(t : ℝ) - (s : ℝ)|) ∧
            (∀ x t, |F (x, t) - G (x, t)| < ε) := by
    intro ε hε
    let r : ℝ := if L = 0 then 1 else ε / (4 * (L : ℝ))
    have hr : 0 < r := by
      dsimp [r]
      split
      · norm_num
      · positivity
    have hsecond : (L : ℝ) * r < ε / 2 := by
      dsimp [r]
      by_cases hL : L = 0
      · simp [hL, hε]
      · have hLrealNe : (L : ℝ) ≠ 0 := by
          intro hz
          apply hL
          exact NNReal.coe_injective hz
        have hLpos : 0 < (L : ℝ) := lt_of_le_of_ne hLnonneg (Ne.symm hLrealNe)
        have heq : (L : ℝ) * (ε / (4 * (L : ℝ))) = ε / 4 := by
          field_simp [ne_of_gt hLpos]
        rw [if_neg hL, heq]
        linarith
    have hballVol : 0 < volume (PParabolic.euclideanBall (n := n) r) := by
      have h := htranslatedBallPos (0 : PParabolic.Space n) r hr
      have hset : {x : PParabolic.Space n | PParabolic.spatialLength (0-x) < r} =
          PParabolic.euclideanBall (n := n) r := by
        ext x
        simp [PParabolic.euclideanBall, PParabolic.Analysis.spatialLength_eq_norm]
      rw [← hset]
      exact h
    have hballFinite : volume (PParabolic.euclideanBall (n := n) r) < ⊤ :=
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).measure_lt_top
    have hballToReal : 0 < (volume (PParabolic.euclideanBall (n := n) r)).toReal :=
      ENNReal.toReal_pos hballVol.ne' hballFinite.ne
    let d : ℝ := Real.sqrt (volume (PParabolic.euclideanBall (n := n) r)).toReal
    have hd : 0 < d := by
      dsimp [d]
      exact Real.sqrt_pos.2 hballToReal
    let c : ℝ := ε * d / 2
    have hc : 0 < c := by dsimp [c]; positivity
    by_cases hBzero : B = 0
    · refine ⟨1, by norm_num, ?_⟩
      intro lam hlam hlamδ
      rcases hEnergyResult lam hlam with ⟨F, hFc, hFslice, hFunique,
        hFjoint, hFbound, hFsup, hDifferenceRep, hEnergySup⟩
      let data : Icc (0 : ℝ) T → Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
        fun t => PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t
      have hFclose (x : PParabolic.Space n) (t : Icc (0 : ℝ) T) :
          |F (x,t) - G (x,t)| < ε := by
        let f : PParabolic.Space n → ℝ := fun y => F (y,t) - G (y,t)
        let difference : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst - data t
        have hDataAE := PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp_ae G hG hSupport t
        have hrep : f =ᵐ[volume] fun y =>
            (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst y - data t y := by
          filter_upwards [hFslice t, hDataAE] with y hFy hGy
          dsimp [f]
          rw [hFy, ← hGy]
        have hrepDiff : f =ᵐ[volume] fun y => difference y := by
          exact hrep.trans (Lp.coeFn_sub _ _).symm
        have hmem : MemLp f 2 (volume : Measure (PParabolic.Space n)) := by
          have hbase : MemLp (fun y : PParabolic.Space n =>
              (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst y -
                data t y) 2 (volume : Measure (PParabolic.Space n)) :=
            (Lp.memLp (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
              (data t)).val.fst).sub (Lp.memLp (data t))
          exact hbase.ae_eq hrep.symm
        have hLip : ∀ x y : PParabolic.Space n,
            |f x - f y| ≤ (L : ℝ) * PParabolic.spatialLength (x-y) := by
          intro x y
          have hFxy := hFjoint x y t t
          have hGxy := hsp t x y
          have hmod : 2 * Lx * PParabolic.spatialLength (x-y) ≤
              (L : ℝ) * PParabolic.spatialLength (x-y) := by rw [hLreal]
          calc
            |f x - f y| = |(F (x,t) - F (y,t)) - (G (x,t) - G (y,t))| := by
              dsimp [f]
              congr 1
              ring
            _ = |(F (x,t) - F (y,t)) + -(G (x,t) - G (y,t))| := by
              rfl
            _ ≤ |F (x,t) - F (y,t)| + |-(G (x,t) - G (y,t))| := abs_add_le _ _
            _ = |F (x,t) - F (y,t)| + |G (x,t) - G (y,t)| := by
              simp only [abs_neg]
            _ ≤ Lx * PParabolic.spatialLength (x-y) + Lx * PParabolic.spatialLength (x-y) := by
              exact add_le_add (by simpa using hFxy) hGxy
            _ = 2 * Lx * PParabolic.spatialLength (x-y) := by ring
            _ ≤ (L : ℝ) * PParabolic.spatialLength (x-y) := hmod
        have hEnergyPoint : ‖difference‖ ^ (2 : ℕ) ≤ 0 := by
          have hgradient : ∫ y, ‖(z t).val.snd y‖ ^ p.val
              ∂(volume : Measure (PParabolic.Space n)) ≤ B := by
            rw [hB]
            exact le_csSup hBdd ⟨t, rfl⟩
          have hzdata : ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
              (data t : PParabolic.Space n → ℝ) := hvalue t |>.trans hDataAE.symm
          simpa [hBzero, difference] using
            Wiener.Resolutivity.Data.wholeSpaceResolvent_slice_energy_bound hn p hlam (data t) (z t) hzdata B hgradient
        have hsqrtEq := Wiener.Resolutivity.Data.sqrt_integral_sq_eq_eLpNorm_toReal hmem
        have hnormEq : Real.sqrt (∫ y, |f y| ^ (2 : ℝ) ∂volume) = ‖difference‖ := by
          calc
            _ = (eLpNorm f 2 volume).toReal := hsqrtEq
            _ = (eLpNorm (fun y => difference y) 2 volume).toReal :=
              congrArg ENNReal.toReal (eLpNorm_congr_ae hrepDiff)
            _ = ‖difference‖ := by rw [Lp.norm_def]
        have hL2 : Real.sqrt (∫ y, |f y| ^ (2 : ℝ) ∂volume) ≤ 0 := by
          rw [hnormEq]
          have hnormzero : ‖difference‖ = 0 := by nlinarith [norm_nonneg difference]
          simp [hnormzero]
        have hmemAnchor : MemLp f (ENNReal.ofReal 2)
            (volume : Measure (PParabolic.Space n)) := by
          simpa using hmem
        have hAnchor := PParabolic.FunctionSpaces.Internal.lipschitz_L2_anchor_bound f L 0 r hr hLip hmemAnchor hL2 x
        have hpoint := hAnchor.2.2.2.2
        have hbound : |f x| ≤ 0 / d + (L : ℝ) * r := by
          simpa [f, d] using hpoint
        have hfinal : |f x| < ε := by
          have : 0 / d + (L : ℝ) * r < ε := by
            simp only [zero_div]
            linarith
          exact lt_of_le_of_lt hbound this
        simpa [f] using hfinal
      refine ⟨F, ⟨hFc, hFslice, hFjoint, hFclose⟩, ?_⟩
      intro H hH
      exact hFunique H hH.1 hH.2.1
    · have hBpos : 0 < B := lt_of_le_of_ne hBnonneg (Ne.symm hBzero)
      let δ : ℝ := p.val * c ^ 2 / (2 * B)
      have hδ : 0 < δ := by
        dsimp [δ]
        exact div_pos (mul_pos p.pos (sq_pos_of_pos hc)) (by positivity)
      refine ⟨δ, hδ, ?_⟩
      intro lam hlam hlamδ
      rcases hEnergyResult lam hlam with ⟨F, hFc, hFslice, hFunique,
        hFjoint, hFbound, hFsup, hDifferenceRep, hEnergySup⟩
      let data : Icc (0 : ℝ) T → Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
        fun t => PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t
      have hFclose (x : PParabolic.Space n) (t : Icc (0 : ℝ) T) :
          |F (x,t) - G (x,t)| < ε := by
        let f : PParabolic.Space n → ℝ := fun y => F (y,t) - G (y,t)
        let difference : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
          (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst - data t
        have hDataAE := PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp_ae G hG hSupport t
        have hrep : f =ᵐ[volume] fun y =>
            (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst y - data t y := by
          filter_upwards [hFslice t, hDataAE] with y hFy hGy
          dsimp [f]
          rw [hFy, ← hGy]
        have hrepDiff : f =ᵐ[volume] fun y => difference y := by
          exact hrep.trans (Lp.coeFn_sub _ _).symm
        have hmem : MemLp f 2 (volume : Measure (PParabolic.Space n)) := by
          have hbase : MemLp (fun y : PParabolic.Space n =>
              (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam (data t)).val.fst y -
                data t y) 2 (volume : Measure (PParabolic.Space n)) :=
            (Lp.memLp (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam
              (data t)).val.fst).sub (Lp.memLp (data t))
          exact hbase.ae_eq hrep.symm
        have hLip : ∀ x y : PParabolic.Space n,
            |f x - f y| ≤ (L : ℝ) * PParabolic.spatialLength (x-y) := by
          intro x y
          have hFxy := hFjoint x y t t
          have hGxy := hsp t x y
          have hmod : 2 * Lx * PParabolic.spatialLength (x-y) ≤
              (L : ℝ) * PParabolic.spatialLength (x-y) := by rw [hLreal]
          calc
            |f x - f y| = |(F (x,t) - F (y,t)) - (G (x,t) - G (y,t))| := by
              dsimp [f]
              congr 1
              ring
            _ = |(F (x,t) - F (y,t)) + -(G (x,t) - G (y,t))| := by
              rfl
            _ ≤ |F (x,t) - F (y,t)| + |-(G (x,t) - G (y,t))| := abs_add_le _ _
            _ = |F (x,t) - F (y,t)| + |G (x,t) - G (y,t)| := by
              simp only [abs_neg]
            _ ≤ Lx * PParabolic.spatialLength (x-y) + Lx * PParabolic.spatialLength (x-y) := by
              exact add_le_add (by simpa using hFxy) hGxy
            _ = 2 * Lx * PParabolic.spatialLength (x-y) := by ring
            _ ≤ (L : ℝ) * PParabolic.spatialLength (x-y) := hmod
        have hGradientInt : ∫ y, ‖(z t).val.snd y‖ ^ p.val
              ∂(volume : Measure (PParabolic.Space n)) ≤ B := by
          rw [hB]
          exact le_csSup hBdd ⟨t, rfl⟩
        have hzdata : ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
            (data t : PParabolic.Space n → ℝ) := hvalue t |>.trans hDataAE.symm
        have hEnergyPoint : ‖difference‖ ^ (2 : ℕ) ≤ 2 * lam * B / p.val := by
          simpa [difference] using
            Wiener.Resolutivity.Data.wholeSpaceResolvent_slice_energy_bound hn p hlam (data t) (z t) hzdata B hGradientInt
        have hrepNorm : Real.sqrt (∫ y, |f y| ^ (2 : ℝ) ∂volume) = ‖difference‖ := by
          calc
            _ = (eLpNorm f 2 volume).toReal := Wiener.Resolutivity.Data.sqrt_integral_sq_eq_eLpNorm_toReal hmem
            _ = (eLpNorm (fun y => difference y) 2 volume).toReal :=
              congrArg ENNReal.toReal (eLpNorm_congr_ae hrepDiff)
            _ = ‖difference‖ := by rw [Lp.norm_def]
        have hRnonneg : 0 ≤ 2 * lam * B / p.val :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam.le) hBnonneg) p.pos.le
        have hL2 : Real.sqrt (∫ y, |f y| ^ (2 : ℝ) ∂volume) ≤
            Real.sqrt (2 * lam * B / p.val) := by
          rw [hrepNorm]
          have hsqrt := Real.sqrt_le_sqrt hEnergyPoint
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg difference)] at hsqrt
          exact hsqrt
        have hmemAnchor : MemLp f (ENNReal.ofReal 2)
            (volume : Measure (PParabolic.Space n)) := by
          simpa using hmem
        have hAnchor := PParabolic.FunctionSpaces.Internal.lipschitz_L2_anchor_bound f L
          (Real.sqrt (2 * lam * B / p.val)) r hr hLip hmemAnchor hL2 x
        have hpoint := hAnchor.2.2.2.2
        have hfirst : Real.sqrt (2 * lam * B / p.val) / d < ε / 2 := by
          have hRlt : 2 * lam * B / p.val < c ^ 2 := by
            have hcoef : 0 < 2 * B / p.val :=
              div_pos (by positivity) p.pos
            have hmul := mul_lt_mul_of_pos_left hlamδ hcoef
            calc
              2 * lam * B / p.val = (2 * B / p.val) * lam := by ring
              _ < (2 * B / p.val) * δ := hmul
              _ = c ^ 2 := by
                dsimp [δ]
                field_simp [ne_of_gt hBpos, ne_of_gt p.pos]
          have hsqrtlt : Real.sqrt (2 * lam * B / p.val) < c := by
            have hsqrt := Real.sqrt_sq_eq_abs c
            have hcabs : |c| = c := abs_of_pos hc
            have hsqrtR : (Real.sqrt (2 * lam * B / p.val)) ^ 2 =
                2 * lam * B / p.val := Real.sq_sqrt hRnonneg
            rw [hcabs] at hsqrt
            nlinarith [Real.sqrt_nonneg (2 * lam * B / p.val)]
          rw [div_lt_iff₀ hd]
          dsimp [c] at hsqrtlt ⊢
          nlinarith
        have hfinalBound : |f x| < ε := by
          have hbound : |f x| ≤
              Real.sqrt (2 * lam * B / p.val) / d + (L : ℝ) * r := by
            simpa [d] using hpoint
          linarith [hbound, hfirst, hsecond]
        simpa [f] using hfinalBound
      refine ⟨F, ⟨hFc, hFslice, hFjoint, hFclose⟩, ?_⟩
      intro H hH
      exact hFunique H hH.1 hH.2.1
  refine ⟨htranslatedBallPos, ?_, hBallArgument, hUniformResult⟩
  intro lam hlam t
  rcases hEnergyResult lam hlam with ⟨F, hFc, hFslice, hFunique,
    hFjoint, hFbound, hFsup, hDifferenceRep, hEnergySup⟩
  let data : Icc (0 : ℝ) T → Lp ℝ 2 (volume : Measure (PParabolic.Space n)) :=
    fun t => PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp G hG hSupport t
  have hGradientInt : ∫ x, ‖(z t).val.snd x‖ ^ p.val
      ∂(volume : Measure (PParabolic.Space n)) ≤ B := by
    rw [hB]
    exact le_csSup hBdd ⟨t, rfl⟩
  have hDataAE := PParabolic.Equation.Internal.Resolutivity.Data.sourceSliceLp_ae G hG hSupport t
  have hzdata : ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
      (data t : PParabolic.Space n → ℝ) := hvalue t |>.trans hDataAE.symm
  simpa [data] using
    Wiener.Resolutivity.Data.wholeSpaceResolvent_slice_energy_bound hn p hlam (data t) (z t) hzdata B hGradientInt

end Wiener.Resolutivity.Data
end
