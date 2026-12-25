/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.SourceStep
public import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
public import PParabolic.Regularity.Singular.Reception.BeforeSource
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
public import PParabolic.Existence.Reaction.IntervalPreservation
public import PParabolic.Regularity.Singular.Comparison.RestrictedEnergy
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Translation
import PParabolic.Regularity.Upper.Continuous.Degenerate.Exhaustion
import PParabolic.Regularity.Moser.Cutoff.Measures
import Mathlib.Tactic
public import PParabolic.Equation.Weak.Trace.Coherence
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Evolution
open scoped ENNReal Topology
namespace Wiener.Evolution.Penalty
open Wiener.LocalEnergy.Upper.Continuous.Degenerate Wiener.LocalEnergy.Moser

/-- The source spatial gradient supremum, using the physical Euclidean gradient. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope {n : ℕ} (ψ : PParabolic.Space n × ℝ → ℝ) : ℝ :=
  sSup (Set.range (fun z : PParabolic.Space n × ℝ =>
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => ψ (x, z.2)) z.1‖))

/-- The source time derivative supremum. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope {n : ℕ} (ψ : PParabolic.Space n × ℝ → ℝ) : ℝ :=
  sSup (Set.range (fun z : PParabolic.Space n × ℝ => |deriv (fun t => ψ (z.1, t)) z.2|))

/-- Lip F from the literal radial cap: the supremum of its annular slope.
This is independent of the penalty index. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope (n : ℕ) (p : PParabolic.Exponent) (a r R : ℝ) : ℝ :=
  let f : ℝ → ℝ := fun s =>
    if p.val = (n : ℝ) then a * (Real.log (R / s) / Real.log (R / r))
    else a * ((s ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1))) /
      (r ^ ((p.val - n) / (p.val - 1)) - R ^ ((p.val - n) / (p.val - 1))))
  sSup ((fun s => |deriv f s|) '' Icc r R)

private theorem radialCap_spatialLength_add_le {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x + y) ≤ PParabolic.spatialLength x + PParabolic.spatialLength y := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  change ‖PParabolic.HilbertVec.ofVecL n (x + y)‖ ≤ _
  rw [map_add]
  exact norm_add_le _ _

private theorem radialCap_spatialLength_neg {n : ℕ} (x : PParabolic.Space n) :
    PParabolic.spatialLength (-x) = PParabolic.spatialLength x := by
  rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
  have hneg : PParabolic.HilbertVec.ofVec (-x) = -PParabolic.HilbertVec.ofVec x := by
    apply PiLp.ext
    intro i
    rfl
  rw [hneg, norm_neg]

private theorem radialCap_zero_slope_vanishes {n : ℕ} (hn : 2 ≤ n) (R : ℝ) (hR : 0 < R)
    (f g : PParabolic.Space n → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ 0 * PParabolic.spatialLength (x-y))
    (hg : ∀ x y, |g x - g y| ≤ 0 * PParabolic.spatialLength (x-y))
    (hz : ∀ x, R ≤ PParabolic.spatialLength x → f x = 0 ∧ g x = 0) :
    f = 0 ∧ g = 0 := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let e : PParabolic.Space n := Pi.single i0 (1 : ℝ)
  have heSq : ∑ i : Fin n, e i ^ 2 = 1 := by
    rw [Finset.sum_eq_single i0]
    · simp [e]
    · intro i hi hne
      simp [e, hne]
    · simp
  have he : PParabolic.spatialLength e = 1 := by
    rw [PParabolic.spatialLength, heSq, Real.sqrt_one]
  have hce (c : ℝ) (hc : 0 ≤ c) : PParabolic.spatialLength (c • e) = c := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    change ‖c • PParabolic.HilbertVec.ofVecL n e‖ = c
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    rw [PParabolic.HilbertVec.ofVecL_apply, ← PParabolic.Analysis.spatialLength_eq_norm, he]
    ring
  have hlen (x : PParabolic.Space n) :
      PParabolic.spatialLength (x + (PParabolic.spatialLength x + R + 1) • e) > R := by
    let c := PParabolic.spatialLength x + R + 1
    have hxl : 0 ≤ PParabolic.spatialLength x := Real.sqrt_nonneg _
    have hc : 0 ≤ c := by dsimp [c]; linarith
    have hsum := radialCap_spatialLength_add_le
      (x + c • e) (-x)
    have hcancel : (x + c • e) + -x = c • e := by abel
    rw [hcancel, hce c hc, radialCap_spatialLength_neg] at hsum
    dsimp [c] at hsum
    linarith
  constructor
  · funext x
    let y := x + (PParabolic.spatialLength x + R + 1) • e
    have hy := hz y (le_of_lt (hlen x))
    have hxy := hf x y
    have : f x - f y = 0 := by
      have hzero : |f x - f y| = 0 := by simpa using hxy
      exact abs_eq_zero.mp hzero
    rw [hy.1] at this
    simpa using this
  · funext x
    let y := x + (PParabolic.spatialLength x + R + 1) • e
    have hy := hz y (le_of_lt (hlen x))
    have hxy := hg x y
    have : g x - g y = 0 := by
      have hzero : |g x - g y| = 0 := by simpa using hxy
      exact abs_eq_zero.mp hzero
    rw [hy.2] at this
    simpa using this

private theorem radialCap_len_sub_symm {n : ℕ} (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x - y) = PParabolic.spatialLength (y - x) := by
  rw [show x - y = -(y - x) by abel, radialCap_spatialLength_neg]

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.zero_boundary_lipschitz_slice_estimate {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R L : ℝ), 0 < R → 0 ≤ L →
      ∀ f g : PParabolic.Space n → ℝ,
      (∀ x, R ≤ PParabolic.spatialLength x → f x = 0 ∧ g x = 0) →
      (∀ x y, |f x - f y| ≤ L * PParabolic.spatialLength (x - y)) →
      (∀ x y, |g x - g y| ≤ L * PParabolic.spatialLength (x - y)) →
      Integrable (fun x => |f x - g x| ^ 2) (volume.restrict (PParabolic.euclideanBall R)) ∧
      (L = 0 → f = 0 ∧ g = 0) ∧
      (0 < L → c * L ^ (-(n : ℝ)) *
        (sSup (Set.range (fun x => |f x - g x|))) ^ (n + 2) ≤
        ∫ x in PParabolic.euclideanBall R, |f x - g x| ^ 2) := by
  refine ⟨((volume (PParabolic.euclideanBall (n := n) 1)).toReal) / (16 * 8 ^ n), ?_, ?_⟩
  · have hvol : 0 < (volume (PParabolic.euclideanBall (n := n) 1)).toReal :=
      ENNReal.toReal_pos (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num)).ne'
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 1).ne
    positivity
  · intro R L hR hL f g hzero hf hg
    let h : PParabolic.Space n → ℝ := fun x => f x - g x
    have hdiff (x y : PParabolic.Space n) :
        |h x - h y| ≤ 2 * L * PParabolic.spatialLength (x-y) := by
      change |(f x-g x) - (f y-g y)| ≤ _
      calc
        |(f x-g x) - (f y-g y)| =
            |(f x-f y) + -(g x-g y)| := by congr 1; ring
        _ ≤ |f x-f y| + |g x-g y| := by
            simpa only [abs_neg] using abs_add_le (f x-f y) (-(g x-g y))
        _ ≤ L*PParabolic.spatialLength (x-y) + L*PParabolic.spatialLength (x-y) :=
            add_le_add (hf x y) (hg x y)
        _ = 2*L*PParabolic.spatialLength (x-y) := by ring
    have hspatial_cont : Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
      have heq : (PParabolic.spatialLength : PParabolic.Space n → ℝ) =
          fun x => ‖PParabolic.HilbertVec.ofVec x‖ := funext PParabolic.Analysis.spatialLength_eq_norm
      rw [heq]
      exact (PParabolic.HilbertVec.ofVecL n).continuous.norm
    let K : Set (PParabolic.Space n) := {x | PParabolic.spatialLength x ≤ R}
    have hKclosed : IsClosed K := by
      change IsClosed {x | PParabolic.spatialLength x ≤ R}
      exact isClosed_le hspatial_cont continuous_const
    have hKbox : K ⊆ Set.pi Set.univ (fun _ : Fin n => Icc (-R) R) := by
      intro x hx i _
      have hxi : |x i| ≤ PParabolic.spatialLength x := by
        calc
          |x i| = ‖(PParabolic.HilbertVec.ofVec x) i‖ := by simp
          _ ≤ ‖PParabolic.HilbertVec.ofVec x‖ := PiLp.norm_apply_le _ i
          _ = PParabolic.spatialLength x := (PParabolic.Analysis.spatialLength_eq_norm x).symm
      exact abs_le.mp (hxi.trans hx)
    have hKcompact : IsCompact K :=
      (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hKclosed hKbox
    have hKnonempty : K.Nonempty := by
      refine ⟨0, ?_⟩
      change PParabolic.spatialLength (0 : PParabolic.Space n) ≤ R
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      simp
      exact hR.le
    have hLip : LipschitzWith ⟨2*L*‖PParabolic.HilbertVec.ofVecL n‖,
        mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hL)
          (norm_nonneg _)⟩ h := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hop := (PParabolic.HilbertVec.ofVecL n).le_opNorm (x-y)
      have hphys : PParabolic.spatialLength (x-y) ≤
          ‖PParabolic.HilbertVec.ofVecL n‖ * dist x y := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, dist_eq_norm] using hop
      have hmul := mul_le_mul_of_nonneg_left hphys
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hL)
      have hfinal : |h x-h y| ≤ (2*L*‖PParabolic.HilbertVec.ofVecL n‖)*dist x y := by
        calc
          |h x-h y| ≤ 2*L*(‖PParabolic.HilbertVec.ofVecL n‖*dist x y) :=
            (hdiff x y).trans hmul
          _ = _ := by ring
      change |h x-h y| ≤ (2*L*‖PParabolic.HilbertVec.ofVecL n‖)*dist x y
      exact hfinal
    have hcont : Continuous h := hLip.continuous
    have hiK : IntegrableOn (fun x => |h x|^2) K volume :=
      (hcont.abs.pow 2).continuousOn.integrableOn_compact hKcompact
    have hBsubset : PParabolic.euclideanBall R ⊆ K := by
      intro x hx
      change PParabolic.spatialLength x ≤ R
      exact le_of_lt hx
    have hi : Integrable (fun x => |h x|^2) (volume.restrict (PParabolic.euclideanBall R)) :=
      hiK.mono_set hBsubset
    have hLzero : L = 0 → f = 0 ∧ g = 0 := by
      intro hL0
      apply Wiener.Evolution.Penalty.radialCap_zero_slope_vanishes hn R hR f g ?_ ?_ hzero
      · simpa [hL0] using hf
      · simpa [hL0] using hg
    obtain ⟨x₀, hx₀, hmax⟩ :=
      hKcompact.exists_isMaxOn hKnonempty (hcont.abs.continuousOn)
    have hglobal : ∀ x, |h x| ≤ |h x₀| := by
      intro x
      by_cases hx : PParabolic.spatialLength x < R
      · exact hmax hx.le
      · have houter : R ≤ PParabolic.spatialLength x := le_of_not_gt hx
        have hz := hzero x houter
        change |f x-g x| ≤ |h x₀|
        rw [hz.1, hz.2]
        simp only [sub_self, abs_zero]
        exact abs_nonneg _
    have hsBound : BddAbove (Set.range (fun x => |h x|)) :=
      ⟨|h x₀|, by rintro _ ⟨x, rfl⟩; exact hglobal x⟩
    have hsup_eq : sSup (Set.range (fun x => |h x|)) = |h x₀| := by
      apply le_antisymm
      · apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨x, rfl⟩
        exact hglobal x
      · exact le_csSup hsBound (Set.mem_range_self x₀)
    refine ⟨hi, hLzero, ?_⟩
    intro hLpos
    by_cases hM0 : |h x₀| = 0
    · rw [hsup_eq, hM0, zero_pow (by omega : n + 2 ≠ 0)]
      simp only [mul_zero]
      exact integral_nonneg (fun _ => sq_nonneg _)
    · have hMpos : 0 < |h x₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hM0)
      have hinner : PParabolic.spatialLength x₀ < R := by
        by_contra hx
        have hz := hzero x₀ (le_of_not_gt hx)
        simp [h, hz.1, hz.2] at hMpos
      let δ : ℝ := |h x₀| / (8*L)
      have hδ : 0 < δ := by dsimp [δ]; positivity
      let S : Set (PParabolic.Space n) := PParabolic.FunctionSpaces.quantitativePhysicalBall x₀ δ
      have hShigh (y : PParabolic.Space n) (hy : y ∈ S) : |h y| ≥ |h x₀|/4 := by
        have hylen : PParabolic.spatialLength (y-x₀) < δ := hy
        have hclose := hdiff x₀ y
        have hsym := Wiener.Evolution.Penalty.radialCap_len_sub_symm y x₀
        rw [← hsym] at hclose
        have htri : |h x₀| ≤ |h y| + |h x₀-h y| := by
          calc
            |h x₀| = |h y + (h x₀-h y)| := by congr 1; ring
            _ ≤ |h y| + |h x₀-h y| := abs_add_le _ _
        have hmove : |h x₀-h y| ≤ 2*L*δ := by
          exact hclose.trans (mul_le_mul_of_nonneg_left hylen.le (by positivity))
        dsimp [δ] at hmove
        have hquot : 2*L*(|h x₀|/(8*L)) = |h x₀|/4 := by
          field_simp
          ring
        calc
          |h y| ≥ |h x₀| - |h x₀-h y| := by linarith [htri]
          _ ≥ |h x₀|/4 := by linarith [hmove, hquot]
      have hSsubset : S ⊆ PParabolic.euclideanBall R := by
        intro y hy
        by_contra hout
        have hz := hzero y (le_of_not_gt hout)
        have hpos := hShigh y hy
        simp [h, hz.1, hz.2] at hpos
        linarith [hMpos]
      have hSfinite : volume S < ⊤ :=
        (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x₀ δ).measure_lt_top
      have hSconst : IntegrableOn (fun _ : PParabolic.Space n => |h x₀|^2/16) S volume :=
        integrableOn_const hSfinite.ne
      have hmeasure : volume.restrict S ≤ volume.restrict (PParabolic.euclideanBall R) :=
        Measure.restrict_mono hSsubset le_rfl
      have hShint : IntegrableOn (fun y => |h y|^2) S volume :=
        hi.mono_measure hmeasure
      have hSlo : (|h x₀|^2/16) * (volume S).toReal ≤
          ∫ y in S, |h y|^2 := by
        have hpoint : ∀ᵐ y ∂volume.restrict S,
            |h x₀|^2/16 ≤ |h y|^2 := by
          filter_upwards [ae_restrict_mem
            (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x₀ δ).measurableSet] with y hy
          have hy' := hShigh y hy
          have hm : 0 ≤ |h x₀|/4 := by positivity
          nlinarith [sq_nonneg (|h y| - |h x₀|/4)]
        have hmono := integral_mono_ae hSconst hShint hpoint
        have hconst : (∫ y in S, |h x₀|^2/16) =
            (|h x₀|^2/16) * (volume S).toReal := by
          calc
            _ = (volume S).toReal * (|h x₀|^2/16) := by
              simp [Measure.real, smul_eq_mul]
            _ = _ := by ring
        calc
          _ = ∫ y in S, |h x₀|^2/16 := hconst.symm
          _ ≤ ∫ y in S, |h y|^2 := hmono
      have hSvsB : (∫ y in S, |h y|^2) ≤ ∫ x in PParabolic.euclideanBall R, |h x|^2 :=
        setIntegral_mono_set hi
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
          (Filter.Eventually.of_forall (fun x hx => hSsubset hx))
      have hvol := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal x₀ hδ
      have hcalc :
          (|h x₀|^2/16) * (δ^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal) =
            ((volume (PParabolic.euclideanBall (n := n) 1)).toReal / (16*8^n)) *
              L ^ (-(n : ℝ)) * |h x₀| ^ ((n : ℝ)+2) := by
        dsimp [δ]
        rw [Real.rpow_neg (le_of_lt hLpos), Real.rpow_natCast]
        have hncast : (n : ℝ)+2 = ((n+2 : ℕ) : ℝ) := by norm_num
        rw [hncast, Real.rpow_natCast]
        field_simp [ne_of_gt hLpos]
        rw [pow_add]
        have hLpow : L^n * L⁻¹^n = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hLpos.ne', one_pow]
        have h8pow : (1/8:ℝ)^n * 8^n = 1 := by
          rw [← mul_pow]
          norm_num
        calc
          _ = |h x₀|^2 * |h x₀|^n *
              (volume (PParabolic.euclideanBall (n := n) 1)).toReal *
              (L^n * L⁻¹^n) * ((1/8:ℝ)^n * 8^n) := by ring
          _ = _ := by rw [hLpow, h8pow]; ring
      rw [hvol] at hSlo
      have hrange : Set.range (fun x => |f x-g x|) =
          Set.range (fun x => |h x|) := by
        congr 1
      have hpowcast : |h x₀| ^ ((n : ℝ)+2) = |h x₀| ^ (n+2) := by
        rw [show (n : ℝ)+2 = ((n+2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc
        ((volume (PParabolic.euclideanBall (n := n) 1)).toReal / (16*8^n)) *
            L ^ (-(n : ℝ)) * (sSup (Set.range fun x => |f x-g x|)) ^ (n+2)
            = (|h x₀|^2/16) *
                (δ^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal) := by
                  rw [hrange, hsup_eq]
                  rw [← hpowcast]
                  exact hcalc.symm
        _ ≤ ∫ x in PParabolic.euclideanBall R, |h x|^2 := hSlo.trans hSvsB

/-- The literal clipped law on an arbitrary bounded spatial domain. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (N : ℕ) (a : ℝ) (ha : 0 ≤ a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T ((N : ℝ) * a) (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s
    have hc : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2 s) := by
      unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
      exact continuous_const.mul ((hψ.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).sub continuous_const |>.max continuous_const)
    exact hc.measurable.nullMeasurable
  · exact Filter.Eventually.of_forall (fun _ => continuous_const.mul
      ((continuous_const.sub (continuous_id.max continuous_const)).max continuous_const))
  · apply Filter.Eventually.of_forall
    intro y
    constructor
    · intro s
      unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (le_max_right _ _))]
      exact mul_le_mul_of_nonneg_left
        (max_le ((sub_le_self _ (le_max_right s 0)).trans (hψa _).2) ha)
        (Nat.cast_nonneg N)
    · intro s t hst
      exact mul_le_mul_of_nonneg_left
        (max_le_max (sub_le_sub_left (max_le_max hst le_rfl) _) le_rfl)
        (Nat.cast_nonneg N)

/-- The strict positive-difference set orders the two literal penalty sources. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_shifted_source_pairing_nonpos (N : ℕ)
    (ξ η v u k : ℝ) (hk : 0 ≤ k) (hu : 0 ≤ u) (hξη : ξ ≤ η + k) :
    ((N : ℝ) * max (ξ - max v 0) 0 -
      (N : ℝ) * max (η - max u 0) 0) * max (v - u - k) 0 ≤ 0 := by
  by_cases hv : v - u ≤ k
  · rw [max_eq_right (by linarith : v - u - k ≤ 0), mul_zero]
  · have hv0 : 0 ≤ v := by linarith
    rw [max_eq_left hv0, max_eq_left hu]
    apply mul_nonpos_of_nonpos_of_nonneg
    · apply sub_nonpos.mpr
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      exact max_le_max (by linarith) le_rfl
    · exact le_max_right _ _

/-- Comparison of actual zero-initial penalty solutions for obstacles ordered
up to a nonnegative constant. The positive part at that constant is constructed
in the original Dirichlet space, and both closed endpoints are retained. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_evolution_le_add_of_obstacle_le_add
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (N : ℕ)
    (a₁ a₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ψ₁ ψ₂ : PParabolic.Space n × ℝ → ℝ) (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂)
    (hψ₁a : ∀ z, 0 ≤ ψ₁ z ∧ ψ₁ z ≤ a₁)
    (hψ₂a : ∀ z, 0 ≤ ψ₂ z ∧ ψ₂ z ≤ a₂)
    (k : ℝ) (hk : 0 ≤ k) (hobs : ∀ z, ψ₁ z ≤ ψ₂ z + k)
    (u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ₁) u₁)
    (hu₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ₂) u₂) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u₁ t x ≤ u₂ t x + k := by
  have hg₁ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    N a₁ ha₁ ψ₁ hψ₁ hψ₁a
  have hg₂ := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    N a₂ ha₂ ψ₂ hψ₂ hψ₂a
  have hi₂ : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a₂ := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hx
    rw [hx]
    exact ⟨le_rfl, ha₂⟩
  have hu₂bounds := hu₂.interval_invariant hp hbt hg₂ hi₂
    (Filter.Eventually.of_forall fun y => (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound N a₂ ha₂ ψ₂ hψ₂a y.1 y.2 0).1)
    (Filter.Eventually.of_forall fun y => by
      unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
      rw [max_eq_left ha₂, max_eq_right (by linarith [(hψ₂a (y.1,y.2.val)).2])]
      simp only [mul_zero, le_refl])
  have hinit₁ := hu₁.1
  have hinit₂ := hu₂.1
  obtain ⟨_, z₁, d₁, h₁⟩ := hu₁
  obtain ⟨_, z₂, d₂, h₂⟩ := hu₂
  obtain ⟨c, w, hc, hw, hfull⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_positivePart_memLp
    (fun t => z₁ t - z₂ t) (h₁.1.sub h₂.1) hk
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((u₁ - u₂).interior t - c) := by
    filter_upwards [h₁.2.2.1, h₂.2.2.1] with t ht₁ ht₂
    change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((u₁.interior t - u₂.interior t) - c)
    rw [← ht₁, ← ht₂, ← PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub]
    exact ((hfull t).2.2.2 hp).1
  have hpair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (d₁ t - d₂ t) (w t) ≤ 0 := by
    filter_upwards [h₁.2.2.1, h₂.2.2.1, h₁.2.2.2.2, h₂.2.2.2.2,
      (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hg₁) u₁ z₁ h₁.1),
      (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_time_reaction_memLp (hg := hg₂) u₂ z₂ h₂.1)] with t ht₁ ht₂ he₁ he₂ hr₁ hr₂
    have hJ : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z₁ t - z₂ t)) hp) = u₁.interior t - u₂.interior t := by
      rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, ht₁, ht₂]
    have hsv : ((z₁ t - z₂ t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => u₁.interior t x - u₂.interior t x := by
      filter_upwards [(z₁ t - z₂ t).toValueLp_ae hp,
        Lp.coeFn_sub (u₁.interior t) (u₂.interior t)] with x hx hy
      rw [hJ] at hx
      exact hx.symm.trans hy
    have hv : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => max (u₁.interior t x - u₂.interior t x - k) 0 := by
      filter_upwards [(w t).toValueLp_ae hp, (hfull t).1, hsv] with x hx hy hz
      rw [hx, hy, hz]
    have hG : ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => if k < u₁.interior t x - u₂.interior t x then
          (z₁ t).gradientLp x - (z₂ t).gradientLp x else 0 := by
      filter_upwards [(hfull t).2.1, hsv,
        Lp.coeFn_sub (z₁ t).gradientLp (z₂ t).gradientLp] with x hx hy hz
      rw [hx]
      change (if k < (z₁ t - z₂ t).scalarLp x then
        (z₁ t - z₂ t).gradientLp x else 0) = _
      rw [hy, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub, hz]
      rfl
    have hload : (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ₁ x t (u₁.interior t x) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ₂ x t (u₂.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0 := by
      have hi₁ : Integrable (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ₁ x t (u₁.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
        hr₁.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))
      have hi₂ : Integrable (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ₂ x t (u₂.interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
        hr₂.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)))
      rw [← integral_sub hi₁ hi₂]
      apply integral_nonpos_of_ae
      filter_upwards [hv, hu₂bounds (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hu
      rw [← sub_mul, hx]
      exact PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_shifted_source_pairing_nonpos N _ _ _ _ k hk hu.1 (hobs _)
    have hflux : 0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x))
        ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z₂ t).gradientLp x))
          ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z₁ t).gradientLp) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z₂ t).gradientLp) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [hG] with x hx
      rw [← inner_sub_left, hx]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [inner_zero_right, Pi.zero_apply]
        exact le_rfl
    have he₁w := he₁ (w t)
    have he₂w := he₂ (w t)
    change d₁ t (w t) - d₂ t (w t) ≤ 0
    linarith only [he₁w, he₂w, hload, hflux]
  obtain ⟨_, hE⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (u₁-u₂) c
    (h₁.2.1.sub h₂.2.1) hw
    (h₁.2.2.2.1.sub hp h₂.2.2.2.1 h₁.2.1 h₂.2.1) hshared
  have hinit : (u₁-u₂) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := by
    change u₁ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) - u₂ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0
    rw [hinit₁, hinit₂, sub_self]
  have hzE : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (0 : PParabolic.FunctionSpaces.ValueLp D) c = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D), hc] with x hx hy
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hx
    rw [hx, hy]
    exact hk
  intro t
  have hEt := hE (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hinit, hzE, sub_zero] at hEt
  have hI : (∫ τ, (d₁ τ-d₂ τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  have he0 := le_antisymm (hEt.trans_le hI)
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg ((u₁-u₂) t) c)
  have horder := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp he0
  filter_upwards [horder, Lp.coeFn_sub (u₁ t) (u₂ t), hc] with x hx hy hz
  change (u₁ t - u₂ t) x ≤ c x at hx
  rw [hy, hz] at hx
  change u₁ t x - u₂ t x ≤ k at hx
  linarith only [hx]

open Wiener.LocalEnergy.Weak

private theorem translation_map_restrict_volume {n : ℕ} (z₀ : PParabolic.Space n × ℝ)
    (Ω : Set (PParabolic.Space n × ℝ)) :
    Measure.map (fun z => z₀ + z) (volume.restrict ((fun z => z₀ + z) ⁻¹' Ω)) =
      volume.restrict Ω := by
  have hm := (Homeomorph.addLeft z₀).toMeasurableEquiv.restrict_map volume Ω
  change (Measure.map (fun z => z₀ + z) volume).restrict Ω =
    Measure.map (fun z => z₀ + z) (volume.restrict ((fun z => z₀ + z) ⁻¹' Ω)) at hm
  have hglobal₀ := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict z₀.1 z₀.2
    zero_lt_one zero_lt_one univ univ
  simp only [preimage_univ, Measure.restrict_univ] at hglobal₀
  have he : (fun z : PParabolic.Space n × ℝ => z₀ + z) =
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z₀.1 z₀.2 1 1 := by
    funext z
    apply Prod.ext <;> simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  have hglobal : Measure.map (fun z => z₀ + z) volume = volume := by
    rw [he]
    simpa only [one_pow, one_mul, inv_one, ENNReal.ofReal_one, one_smul,
      ← Measure.volume_eq_prod] using hglobal₀
  rw [← hm, hglobal]

private theorem translated_joint_test {n : ℕ} (z₀ : PParabolic.Space n × ℝ)
    (Ω : Set (PParabolic.Space n × ℝ))
    (φ : PParabolic.Analysis.smoothTestSubmodule ((fun z => z₀ + z) ⁻¹' Ω)) :
    let η : PParabolic.Space n × ℝ → ℝ := fun z => φ.val (z - z₀)
    η ∈ PParabolic.Analysis.smoothTestSubmodule Ω ∧
      ∀ z, fderiv ℝ η (z₀ + z) = fderiv ℝ φ.val z := by
  dsimp only
  let η : PParabolic.Space n × ℝ → ℝ := fun z => φ.val (z - z₀)
  have hd (y : PParabolic.Space n × ℝ) : fderiv ℝ η y = fderiv ℝ φ.val (y - z₀) := by
    have h := ((φ.property.1.differentiable (by simp)).differentiableAt
      (x := y - z₀)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z₀)
    simpa only [Function.comp_def, id_eq, η, ContinuousLinearMap.comp_id] using h.fderiv
  constructor
  · refine ⟨φ.property.1.comp (contDiff_id.sub contDiff_const),
      φ.property.2.1.comp_homeomorph (Homeomorph.subRight z₀), ?_⟩
    change tsupport η ⊆ Ω
    rw [show η = φ.val ∘ Homeomorph.subRight z₀ from rfl, tsupport_comp_eq_preimage]
    intro y hy
    have hm := φ.property.2.2 hy
    change z₀ + (y - z₀) ∈ Ω at hm
    have he : z₀ + (y - z₀) = y := by abel
    simpa only [he] using hm
  · intro z
    rw [hd]
    congr 1
    abel

/-- Translation invariance of the literal forced weak equation, including
both integrability statements and the actual raw spatial energy witness.
The source is the translated obstacle evaluated at the translated solution. -/
private theorem raw_penalty_equation_translate {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (N : ℕ)
    (ψ u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω u G)
    (hEq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict Ω) ∧
      Integrable (fun z => (N : ℝ) * max (ψ z - max (u z) 0) 0 * φ.val z)
        (volume.restrict Ω) ∧
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
        ∫ z in Ω, (N : ℝ) * max (ψ z - max (u z) 0) 0 * φ.val z)
    (z₀ : PParabolic.Space n × ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p ((fun z => z₀ + z) ⁻¹' Ω)
      (fun z => u (z₀ + z)) (fun z => G (z₀ + z)) ∧
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule ((fun z => z₀ + z) ⁻¹' Ω),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z₀ + z)) (fun z => G (z₀ + z)) φ)
        (volume.restrict ((fun z => z₀ + z) ⁻¹' Ω)) ∧
      Integrable (fun z => (N : ℝ) * max (ψ (z₀ + z) - max (u (z₀ + z)) 0) 0 * φ.val z)
        (volume.restrict ((fun z => z₀ + z) ⁻¹' Ω)) ∧
      (∫ z in ((fun z => z₀ + z) ⁻¹' Ω),
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z₀ + z)) (fun z => G (z₀ + z)) φ z) =
        ∫ z in ((fun z => z₀ + z) ⁻¹' Ω),
          (N : ℝ) * max (ψ (z₀ + z) - max (u (z₀ + z)) 0) 0 * φ.val z := by
  refine ⟨hE.translate z₀, ?_⟩
  intro φ
  let η : PParabolic.Space n × ℝ → ℝ := fun z => φ.val (z - z₀)
  obtain ⟨hη, hdη⟩ := translated_joint_test z₀ Ω φ
  let θ : PParabolic.Analysis.smoothTestSubmodule Ω := ⟨η, hη⟩
  have hθ (z : PParabolic.Space n × ℝ) : θ.val (z₀ + z) = φ.val z := by
    change φ.val (z₀ + z - z₀) = φ.val z
    exact congrArg φ.val (by abel)
  have ht (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative θ.val (z₀ + z) = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    rw [show fderiv ℝ θ.val (z₀ + z) = fderiv ℝ φ.val z from hdη z]
  have hg (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient θ.val (z₀ + z) = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
    rw [show fderiv ℝ θ.val (z₀ + z) = fderiv ℝ φ.val z from hdη z]
  have hweak (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z₀ + z)) (fun z => G (z₀ + z)) φ z =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G θ (z₀ + z) := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, ht, hg]
  have hload (z : PParabolic.Space n × ℝ) :
      (N : ℝ) * max (ψ (z₀ + z) - max (u (z₀ + z)) 0) 0 * φ.val z =
        (N : ℝ) * max (ψ (z₀ + z) - max (u (z₀ + z)) 0) 0 * θ.val (z₀ + z) := by
    rw [hθ]
  have hwi : Integrable (fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G θ (z₀ + z))
      (volume.restrict ((fun z => z₀ + z) ⁻¹' Ω)) := by
    apply ((Homeomorph.addLeft z₀).measurableEmbedding.integrable_map_iff
      (μ := volume.restrict ((fun z => z₀ + z) ⁻¹' Ω))
      (g := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G θ)).mp
    change Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G θ)
      (Measure.map (fun z => z₀ + z) (volume.restrict ((fun z => z₀ + z) ⁻¹' Ω)))
    rw [translation_map_restrict_volume]
    exact (hEq θ).1
  have hli : Integrable (fun z =>
      (N : ℝ) * max (ψ (z₀ + z) - max (u (z₀ + z)) 0) 0 * θ.val (z₀ + z))
      (volume.restrict ((fun z => z₀ + z) ⁻¹' Ω)) := by
    apply ((Homeomorph.addLeft z₀).measurableEmbedding.integrable_map_iff
      (μ := volume.restrict ((fun z => z₀ + z) ⁻¹' Ω))
      (g := fun z => (N : ℝ) * max (ψ z - max (u z) 0) 0 * θ.val z)).mp
    change Integrable (fun z => (N : ℝ) * max (ψ z - max (u z) 0) 0 * θ.val z)
      (Measure.map (fun z => z₀ + z) (volume.restrict ((fun z => z₀ + z) ⁻¹' Ω)))
    rw [translation_map_restrict_volume]
    exact (hEq θ).2.1
  refine ⟨hwi.congr (Filter.Eventually.of_forall fun z => (hweak z).symm),
    hli.congr (Filter.Eventually.of_forall fun z => (hload z).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall hweak),
    integral_congr_ae (Filter.Eventually.of_forall hload)]
  have htransport (f : PParabolic.Space n × ℝ → ℝ) :
      (∫ z in ((fun z => z₀ + z) ⁻¹' Ω), f (z₀ + z)) = ∫ z in Ω, f z := by
    have hm := (Homeomorph.addLeft z₀).measurableEmbedding.integral_map
      (μ := volume.restrict ((fun z => z₀ + z) ⁻¹' Ω)) f
    change (∫ z, f z ∂Measure.map (fun z => z₀ + z)
      (volume.restrict ((fun z => z₀ + z) ⁻¹' Ω))) =
      ∫ z in ((fun z => z₀ + z) ⁻¹' Ω), f (z₀ + z) at hm
    rw [translation_map_restrict_volume] at hm
    exact hm.symm
  rw [htransport (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G θ),
    htransport (fun z => (N : ℝ) * max (ψ z - max (u z) 0) 0 * θ.val z)]
  exact (hEq θ).2.2

/-- Uniform obstacle perturbations give the same uniform bound between actual
penalty paths, at every closed time and with no continuity hypothesis on slices. -/
private theorem penalty_evolution_abs_sub_le_of_obstacle_abs_sub_le
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (N : ℕ)
    (a₁ a₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ψ₁ ψ₂ : PParabolic.Space n × ℝ → ℝ) (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂)
    (hψ₁a : ∀ z, 0 ≤ ψ₁ z ∧ ψ₁ z ≤ a₁)
    (hψ₂a : ∀ z, 0 ≤ ψ₂ z ∧ ψ₂ z ≤ a₂)
    (k : ℝ) (hk : 0 ≤ k) (hobs : ∀ z, |ψ₁ z - ψ₂ z| ≤ k)
    (u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ₁) u₁)
    (hu₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ₂) u₂) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |u₁ t x - u₂ t x| ≤ k := by
  have hobs₁ (z : PParabolic.Space n × ℝ) : ψ₁ z ≤ ψ₂ z + k := by
    have h := (abs_le.mp (hobs z)).2
    linarith only [h]
  have hobs₂ (z : PParabolic.Space n × ℝ) : ψ₂ z ≤ ψ₁ z + k := by
    have h := (abs_le.mp (hobs z)).1
    linarith only [h]
  have h₁ := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_evolution_le_add_of_obstacle_le_add hn p D ho hb hp b T hbt N
    a₁ a₂ ha₁ ha₂ ψ₁ ψ₂ hψ₁ hψ₂ hψ₁a hψ₂a k hk hobs₁ u₁ u₂ hu₁ hu₂
  have h₂ := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_evolution_le_add_of_obstacle_le_add hn p D ho hb hp b T hbt N
    a₂ a₁ ha₂ ha₁ ψ₂ ψ₁ hψ₂ hψ₁ hψ₂a hψ₁a k hk hobs₂ u₂ u₁ hu₂ hu₁
  intro t
  filter_upwards [h₁ t, h₂ t] with x hx hy
  rw [abs_le]
  constructor <;> linarith only [hx, hy]

private theorem time_translation_measurePreserving (b T h : ℝ)
    (e : PParabolic.FunctionSpaces.Evolution.Time (b-h) (T-h) ≃ᵐ PParabolic.FunctionSpaces.Evolution.Time b T)
    (he : ∀ t, (e t).val = t.val + h) :
    MeasurePreserving e (PParabolic.FunctionSpaces.Evolution.timeMeasure (b-h) (T-h)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  refine ⟨e.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs,
    PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ (hs.preimage e.measurable), PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply _ _ _ hs]
  have hset : (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time (b-h) (T-h) → ℝ) '' (e ⁻¹' s) =
      (fun x : ℝ => x+h) ⁻¹' ((Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) '' s) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨e t, ht, he t⟩
    · rintro ⟨t, ht, htx⟩
      refine ⟨e.symm t, ?_, ?_⟩
      · simpa only [mem_preimage, e.apply_symm_apply] using ht
      · have hv := he (e.symm t)
        rw [e.apply_symm_apply, htx] at hv
        linarith only [hv]
  rw [hset]
  exact (measurePreserving_add_right (volume : Measure ℝ) h).measure_preimage
    ((MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.mpr hs).nullMeasurableSet

private def penaltyTimeTranslationEquiv (b T h : ℝ) :
    PParabolic.FunctionSpaces.Evolution.Time (b-h) (T-h) ≃ᵐ PParabolic.FunctionSpaces.Evolution.Time b T := {
    toFun := fun t => ⟨t.val+h, by constructor <;> linarith only [t.property.1, t.property.2]⟩
    invFun := fun t => ⟨t.val-h, by constructor <;> linarith only [t.property.1, t.property.2]⟩
    left_inv := fun t => by apply Subtype.ext; change t.val+h-h = t.val; ring
    right_inv := fun t => by apply Subtype.ext; change t.val-h+h = t.val; ring
    measurable_toFun := (measurable_subtype_coe.add measurable_const).subtype_mk
    measurable_invFun := (measurable_subtype_coe.sub measurable_const).subtype_mk }

private def penaltyClosedTimeTranslation (b T h : ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (b-h) (T-h)) : PParabolic.FunctionSpaces.Evolution.ClosedTime b T :=
  ⟨t.val+h, by constructor <;> linarith only [t.property.1, t.property.2]⟩

/-- The full original evolution class is invariant under an arbitrary shift of
the whole time interval. Both Bochner witnesses and the distributional derivative
are transported; the output retains the actual closed H path. -/
private theorem penalty_solution_time_translate
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (h : ℝ) :
    ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D (b-h) (T-h),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp (sub_lt_sub_right hbt h) 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N (fun z => ψ (z.1, z.2+h))) v ∧
      ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime (b-h) (T-h), ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        t.val = s.val+h → v s = u t := by
  let e := penaltyTimeTranslationEquiv b T h
  have he : MeasurePreserving e (PParabolic.FunctionSpaces.Evolution.timeMeasure (b-h) (T-h)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    time_translation_measurePreserving b T h e (fun _ => rfl)
  let ec := penaltyClosedTimeTranslation b T h
  have hec : Continuous ec := (continuous_subtype_val.add continuous_const).subtype_mk _
  let v : PParabolic.FunctionSpaces.Evolution.HPath D (b-h) (T-h) := ⟨fun t => u (ec t), u.continuous.comp hec⟩
  have hv (t : PParabolic.FunctionSpaces.Evolution.Time (b-h) (T-h)) : v.interior t = u.interior (e t) := rfl
  refine ⟨v, ?_, ?_⟩
  · constructor
    · change u (ec (PParabolic.FunctionSpaces.Evolution.initialTime (sub_lt_sub_right hbt h))) = 0
      have hi : ec (PParabolic.FunctionSpaces.Evolution.initialTime (sub_lt_sub_right hbt h)) = PParabolic.FunctionSpaces.Evolution.initialTime hbt := by
        apply Subtype.ext
        change b-h+h = b
        ring
      rw [hi, hu.1]
    · obtain ⟨z, d, hw⟩ := hu.2
      refine ⟨fun t => z (e t), fun t => d (e t), hw.1.comp_measurePreserving he,
        hw.2.1.comp_measurePreserving he, ?_, ?_, ?_⟩
      · filter_upwards [he.quasiMeasurePreserving.ae hw.2.2.1] with t ht
        rw [hv]
        exact ht
      · intro w φ hφ hc hs
        let η : ℝ → ℝ := fun t => φ (t-h)
        have hη : ContDiff ℝ (⊤ : ℕ∞) η := hφ.comp (contDiff_id.sub contDiff_const)
        have hcη : HasCompactSupport η := hc.comp_homeomorph (Homeomorph.subRight h)
        have hsη : tsupport η ⊆ Ioo b T := by
          rw [show η = φ ∘ Homeomorph.subRight h from rfl, tsupport_comp_eq_preimage]
          intro t ht
          have hh := hs ht
          change b-h < t-h ∧ t-h < T-h at hh
          constructor <;> linarith only [hh.1, hh.2]
        have hηe (t : PParabolic.FunctionSpaces.Evolution.Time (b-h) (T-h)) : η (e t).val = φ t.val := by
          change φ (t.val+h-h) = φ t.val
          rw [add_sub_cancel_right]
        have hdηe (t : PParabolic.FunctionSpaces.Evolution.Time (b-h) (T-h)) : deriv η (e t).val = deriv φ t.val := by
          rw [deriv_comp_sub_const]
          change deriv φ (t.val+h-h) = deriv φ t.val
          rw [add_sub_cancel_right]
        have hleft := he.integral_comp e.measurableEmbedding
          (fun t => inner ℝ (u.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) * deriv η t.val)
        have hright := he.integral_comp e.measurableEmbedding
          (fun t => d t w * η t.val)
        calc
          (∫ t, inner ℝ (v.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) * deriv φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b-h) (T-h)) =
              ∫ t, inner ℝ (u.interior (e t)) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) * deriv η (e t).val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b-h) (T-h) := by
                  apply integral_congr_ae
                  exact Filter.Eventually.of_forall fun t => by
                    change inner ℝ (v.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) * deriv φ t.val =
                      inner ℝ (u.interior (e t)) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) * deriv η (e t).val
                    rw [hv, hdηe]
          _ = ∫ t, inner ℝ (u.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) * deriv η t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hleft
          _ = -(∫ t, d t w * η t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hw.2.2.2.1 w η hη hcη hsη
          _ = -(∫ t, d (e t) w * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b-h) (T-h)) := by
            rw [← hright]
            congr 1
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun t => by
              change d (e t) w * η (e t).val = d (e t) w * φ t.val
              rw [hηe]
      · filter_upwards [he.quasiMeasurePreserving.ae hw.2.2.2.2] with t ht
        intro w
        rw [hv]
        exact ht w
  · intro s t ht
    change u (ec s) = u t
    apply congrArg u
    apply Subtype.ext
    exact ht.symm
open Wiener.LocalEnergy.Singular.Comparison

/-- Restriction to an arbitrary open spatial subset retains the actual full
energy path, its Sobolev gradient, the dual derivative, and the clipped source.
The restricted path is not asserted to have zero trace on the new boundary. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_witness_spatial_restriction
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D U : Set (PParabolic.Space n)}
    {hoD : IsOpen D} {hbD : Bornology.IsBounded D}
    {hoU : IsOpen U} {hbU : Bornology.IsBounded U} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hUD : U ⊆ D)
    (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hoD hbD hp (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u z d) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoU hbU hp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u)
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) ∧
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoU hbU hp
      (fun y => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ y.1 y.2
        ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u).interior y.2 y.1))
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) := by
  constructor
  · refine ⟨(PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD).comp_memLp'
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' h.1),
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD).comp_memLp' h.2.1, ?_, ?_⟩
    · filter_upwards [h.2.2.1] with t ht
      have hval := PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hoD hoU hUD
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t))
      apply hval.trans
      apply Filter.EventuallyEq.trans _ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u.interior t)).symm
      apply ae_mono (Measure.restrict_mono hUD le_rfl)
      rw [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
      exact ((z t).toValueLp_ae hp).symm.trans (by rw [ht])
    · intro v φ hφ hc hs
      have he := h.2.2.2.1 (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v) φ hφ hc hs
      calc
        _ = (∫ t, inner ℝ (u.interior t)
            ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v)) hp)) *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun t => congrArg (fun x : ℝ => x * deriv φ t.val)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictValue_inner_zeroExtension hp hUD (u.interior t) v)
        _ = _ := he
  · filter_upwards [h.2.2.2.2] with t ht
    intro v
    have he := ht (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v)
    have hflux := PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.flux_pairing_zeroExtension (hbD := hbD) hUD
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) v
    rw [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] at hflux
    have houter : (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) *
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v)) hp x)))
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        U.indicator (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) := by
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_toValueLp_ae hUD hp v] with x hx
      rw [hx]
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU, indicator_of_mem hxU]
      · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, mul_zero]
    rw [hflux, PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator hoU hUD houter] at he
    have hload : (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure U) =
        ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u).interior t x) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure U := by
      apply integral_congr_ae
      filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u.interior t)] with x hx
      change PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) =
        PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD (u.interior t) x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)
      rw [hx]
    rw [hload] at he
    exact he


/-- Compact support strictly after the initial time produces a genuine open
time margin on which the obstacle is identically zero, for all spatial points. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.compact_obstacle_initial_zero_strip {n : ℕ} (D : Set (PParabolic.Space n))
    (b T : ℝ) (hbt : b < T) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D ×ˢ Ioo b T) :
    ∃ δ : ℝ, 0 < δ ∧ b + 2 * δ < T ∧
      ∀ x, ∀ t ∈ Icc b (b + 2 * δ), ψ (x,t) = 0 := by
  classical
  by_cases hne : (tsupport ψ).Nonempty
  · obtain ⟨z, hz, hmin⟩ := hcψ.exists_isMinOn hne continuous_snd.continuousOn
    have hbz : b < z.2 := (hsψ hz).2.1
    let δ : ℝ := min ((z.2-b)/4) ((T-b)/4)
    have hδ : 0 < δ := lt_min (by linarith only [hbz]) (by linarith only [hbt])
    have hzδ : b+2*δ < z.2 := by
      have hd : δ ≤ (z.2-b)/4 := min_le_left _ _
      linarith only [hd, hbz]
    have hTδ : b+2*δ < T := by
      have hd : δ ≤ (T-b)/4 := min_le_right _ _
      linarith only [hd, hbt]
    refine ⟨δ, hδ, hTδ, ?_⟩
    intro x t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hmt : z.2 ≤ t := hmin hm
    linarith only [hmt, ht.2, hzδ]
  · refine ⟨(T-b)/4, by linarith only [hbt], by linarith only [hbt], ?_⟩
    intro x t _ht
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact hne ⟨(x,t), hm⟩

/-- The actual zero-initial penalty solution vanishes on the initial strip
produced by compact support. This uses horizon restriction and interval testing. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_initial_zero_strip
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D ×ˢ Ioo b T)
    (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    ∃ δ : ℝ, 0 < δ ∧ b+2*δ < T ∧
      (∀ x, ∀ t ∈ Icc b (b+2*δ), ψ (x,t) = 0) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → u t = 0 := by
  obtain ⟨δ, hδ, hδT, hzero⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.compact_obstacle_initial_zero_strip D b T hbt ψ hcψ hsψ
  have hbc : b < b+2*δ := by linarith only [hδ]
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T) N a ha ψ hψ hψa
  have hr := hu.restrictHorizon hbc hδT.le
  have hgr := (PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.restrictHorizon (hg := hg) hb hδT.le)
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hx
    rw [hx]
    exact ⟨le_rfl, le_rfl⟩
  have hsource (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b (b+2*δ)) :
      PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x (PParabolic.Existence.Evolution.horizonTimeInclusion hδT.le t) 0 = 0 := by
    change (N : ℝ) * max (ψ (x,t.val) - max 0 0) 0 = 0
    rw [hzero x t.val ⟨t.property.1.le, t.property.2.le⟩]
    simp only [max_self, sub_self, mul_zero]
  have hbounds := hr.interval_invariant hp hbc hgr hi
    (Filter.Eventually.of_forall fun y => (hsource y.1 y.2).ge)
    (Filter.Eventually.of_forall fun y => (hsource y.1 y.2).le)
  refine ⟨δ, hδ, hδT, hzero, ?_⟩
  intro t ht
  let s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+2*δ) := ⟨t.val, t.property.1, ht⟩
  have hs : (u.restrictHorizon hδT.le) s = u t := by
    apply congrArg u
    apply Subtype.ext
    rfl
  apply Lp.ext
  filter_upwards [hbounds s, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
  rw [hs] at hx
  change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hz
  exact (le_antisymm hx.2 hx.1).trans hz.symm

private theorem spatial_translation_measurePreserving {n : ℕ} (D : Set (PParabolic.Space n))
    (q : PParabolic.Space n) : MeasurePreserving (fun x => x+q)
      (volume.restrict ((fun x => x+q) ⁻¹' D)) (volume.restrict D) := by
  refine ⟨measurable_id.add measurable_const, ?_⟩
  have hm := (Homeomorph.addRight q).toMeasurableEquiv.restrict_map volume D
  change (Measure.map (fun x => x+q) volume).restrict D =
    Measure.map (fun x => x+q) (volume.restrict ((fun x => x+q) ⁻¹' D)) at hm
  rw [← hm, (measurePreserving_add_right volume q).map_eq]

private theorem smooth_spatial_translation_fderiv {n : ℕ}
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (q x : PParabolic.Space n) :
    fderiv ℝ (fun y => f (y+q)) x = fderiv ℝ f (x+q) := by
  have hh := (hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const q)
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hh.fderiv

private theorem spatial_translation_eLpNorm_sub {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (f g : PParabolic.Space n → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict D))
    (hg : AEStronglyMeasurable g (volume.restrict D)) (q : PParabolic.Space n) :
    eLpNorm (fun x => f (x+q)-g (x+q)) p.q (volume.restrict ((fun x => x+q) ⁻¹' D)) =
      eLpNorm (fun x => f x-g x) p.q (volume.restrict D) :=
  eLpNorm_comp_measurePreserving (α := PParabolic.Space n) (β := PParabolic.Space n) (ε := ℝ)
    (p := p.q) (μ := volume.restrict ((fun x => x+q) ⁻¹' D))
    (ν := volume.restrict D) (f := fun x => x+q) (g := fun x => f x-g x)
    (hf.sub hg) (spatial_translation_measurePreserving D q)

private theorem zero_trace_spatial_translation_gradient_error {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (q : PParabolic.Space n) (k : ℕ) (i : Fin n) :
    eLpNorm (fun x => fderiv ℝ (fun y => u.approx k (y+q)) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
      u.toW1pFunction.grad (x+q) i) p.q (volume.restrict ((fun x => x+q) ⁻¹' D)) =
    eLpNorm (fun x => fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i) - u.toW1pFunction.grad x i) p.q
      (volume.restrict D) := by
  simp_rw [smooth_spatial_translation_fderiv _ (u.approx_smooth k)]
  have hc : Continuous (fun x => fderiv ℝ (u.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    ((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply continuous_const
  exact spatial_translation_eLpNorm_sub p D _ _ hc.aestronglyMeasurable (u.gradMemLp i).aestronglyMeasurable q

/-- Spatial translation preserves the literal supported-smooth definition of
zero trace, with exactly the translated value and coordinate gradient. -/
private theorem zero_trace_witness_spatial_translate {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (q : PParabolic.Space n) :
    ∃ v : PParabolic.FunctionSpaces.W10pFunction ((fun x => x+q) ⁻¹' D) p.q,
      v.toW1pFunction.toFun = (fun x => u.toW1pFunction.toFun (x+q)) ∧
      v.toW1pFunction.grad = (fun x => u.toW1pFunction.grad (x+q)) := by
  have hm := spatial_translation_measurePreserving D q
  have hvalue : Filter.Tendsto
      (fun k => eLpNorm (fun x => u.approx k (x+q) - u.toW1pFunction.toFun (x+q)) p.q
        (volume.restrict ((fun x => x+q) ⁻¹' D))) Filter.atTop (𝓝 0) :=
    u.tendsto_approx.congr' (Filter.Eventually.of_forall fun k =>
      (spatial_translation_eLpNorm_sub p D _ _
        (u.approx_smooth k).continuous.aestronglyMeasurable u.memLp.aestronglyMeasurable q).symm)
  have hgradient (i : Fin n) : Filter.Tendsto
      (fun k => eLpNorm (fun x => fderiv ℝ (fun y => u.approx k (y+q)) x (PParabolic.FunctionSpaces.Internal.basisVec i) -
        u.toW1pFunction.grad (x+q) i) p.q (volume.restrict ((fun x => x+q) ⁻¹' D)))
      Filter.atTop (𝓝 0) :=
    (u.tendsto_approx_grad i).congr' (Filter.Eventually.of_forall fun k =>
      (zero_trace_spatial_translation_gradient_error p D u q k i).symm)
  let v : PParabolic.FunctionSpaces.W10pFunction ((fun x => x+q) ⁻¹' D) p.q := {
    toFun := fun x => u.toW1pFunction.toFun (x+q)
    grad := fun x => u.toW1pFunction.grad (x+q)
    memLp := u.memLp.comp_measurePreserving hm
    gradMemLp := fun i => (u.gradMemLp i).comp_measurePreserving hm
    hasWeakGradient := PParabolic.FunctionSpaces.Internal.BoundaryTrace.weakGradient_translate u.hasWeakGradient q
    approx := fun k x => u.approx k (x+q)
    approx_smooth := fun k => (u.approx_smooth k).comp (contDiff_id.add contDiff_const)
    approx_hasCompactSupport := fun k => (u.approx_hasCompactSupport k).comp_homeomorph
      (Homeomorph.addRight q)
    approx_support_subset := fun k => by
      rw [show (fun x => u.approx k (x+q)) = u.approx k ∘ Homeomorph.addRight q from rfl,
        tsupport_comp_eq_preimage]
      intro x hx
      exact u.approx_support_subset k hx
    tendsto_approx := hvalue
    tendsto_approx_grad := hgradient }
  exact ⟨v, rfl, rfl⟩

end Wiener.Evolution.Penalty

namespace Wiener.Evolution.Penalty

/-- Restrict an actual evolution solution to a closed interior time window.
The initial datum is the original path value at the new left endpoint. -/
private theorem memLp_timeWindowInclusion
    {b T a c : ℝ} (hba : b ≤ a) (hcT : c ≤ T)
    {X : Type*} [NormedAddCommGroup X] {r : ℝ≥0∞} {f : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hf : MemLp f r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => f
      (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba hcT t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  have hle : (PParabolic.FunctionSpaces.Evolution.timeMeasure a c).map
      (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba hcT) ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.map_timeWindowInclusion]
    exact Measure.restrict_le_self
  exact (hf.mono_measure hle).comp_of_map
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hba hcT).measurable.aemeasurable

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_restrict_window
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T a c : ℝ} (hbt : b < T) (hba : b ≤ a) (hac : a < c) (hcT : c ≤ T)
    (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hac
      (u (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hba hcT (PParabolic.FunctionSpaces.Evolution.initialTime hac)))
      (fun x t s => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x
        (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba hcT t) s)
      (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath u hba hcT) := by
  let e := PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hba hcT
  let ec := PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hba hcT
  let qmp := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hba hcT
  refine ⟨rfl, ?_⟩
  obtain ⟨z, d, hw⟩ := hu.2
  refine ⟨fun t => z (e t), fun t => d (e t), ?_⟩
  refine ⟨Wiener.Evolution.Penalty.memLp_timeWindowInclusion hba hcT hw.1,
    Wiener.Evolution.Penalty.memLp_timeWindowInclusion hba hcT hw.2.1, qmp.ae hw.2.2.1, ?_, qmp.ae hw.2.2.2.2⟩
  intro v φ hφ hc hs
  have hs₂ : tsupport φ ⊆ Ioo b T := by
    intro t ht
    have h := hs ht
    exact ⟨lt_of_le_of_lt hba h.1, lt_of_lt_of_le h.2 hcT⟩
  have hts (t : PParabolic.FunctionSpaces.Evolution.Time b T) (ht : t.val ∉ Ioo a c) :
      φ t.val = 0 ∧ deriv φ t.val = 0 := by
    have hnot : t.val ∉ tsupport φ := fun h => ht (hs h)
    exact ⟨Function.notMem_support.mp (fun h => hnot (subset_tsupport φ h)),
      Function.notMem_support.mp (fun h => hnot (support_deriv_subset h))⟩
  have hleft : Integrable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
      ((u.continuous.inner continuous_const).mul
        ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val))
  have hdv : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t v) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
      (hw.2.1.integrable (ENNReal.one_le_ofReal.mpr
        (Real.HolderConjugate.conjExponent p.one_lt).symm.lt.le))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hright : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t v * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hdv.mul_bdd (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => hC t.val
        ⟨t.property.1.le, t.property.2.le⟩)
  have hleft_transport :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath u hba hcT) t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val) (e t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = _
    have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.map_timeWindowInclusion hba hcT
    have hle : (PParabolic.FunctionSpaces.Evolution.timeMeasure a c).map e ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      rw [hm]
      exact Measure.restrict_le_self
    rw [← integral_map (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hba hcT).measurable.aemeasurable
      (hleft.aestronglyMeasurable.mono_measure hle), hm]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rcases hts t ht with ⟨_, hder⟩
    rw [hder, mul_zero]
  have hright_transport :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d (e t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t v * φ t.val) (e t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = _
    have hm := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.map_timeWindowInclusion hba hcT
    have hle : (PParabolic.FunctionSpaces.Evolution.timeMeasure a c).map e ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      rw [hm]
      exact Measure.restrict_le_self
    rw [← integral_map (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hba hcT).measurable.aemeasurable
      (hright.aestronglyMeasurable.mono_measure hle), hm]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rcases hts t ht with ⟨hφt, _⟩
    rw [hφt, mul_zero]
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hleft_transport
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hw.2.2.2.1 v φ hφ hc hs₂
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d (e t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by rw [hright_transport]

end Wiener.Evolution.Penalty


namespace Wiener.Evolution.Penalty

private def smoothObstacleTimeDerivative {n : ℕ} (ψ : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) : ℝ := deriv (fun t => ψ (z.1, t)) z.2

private theorem smoothObstacleTimeDerivative_eq_fderiv {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (z : PParabolic.Space n × ℝ) :
    smoothObstacleTimeDerivative ψ z =
      (fderiv ℝ ψ z) ((0 : PParabolic.Space n), (1 : ℝ)) := by
  have hline : HasDerivAt (fun t : ℝ => (z.1, t)) ((0 : PParabolic.Space n), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hout : HasFDerivAt ψ (fderiv ℝ ψ (z.1, z.2)) (z.1, z.2) :=
    (hψ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hout.comp z.2 hline
  have hd : HasDerivAt (fun t : ℝ => ψ (z.1, t))
      ((fderiv ℝ ψ (z.1, z.2)) ((0 : PParabolic.Space n), (1 : ℝ))) z.2 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hcomp.hasDerivAt
  exact hd.deriv

private theorem smoothObstacleTimeDerivative_continuous {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Continuous (smoothObstacleTimeDerivative ψ) := by
  have h := (hψ.continuous_fderiv (by simp)).clm_apply
    (continuous_const : Continuous (fun _ : PParabolic.Space n × ℝ => ((0 : PParabolic.Space n), (1 : ℝ))))
  apply h.congr
  intro z
  exact (smoothObstacleTimeDerivative_eq_fderiv ψ hψ z).symm

private theorem smoothObstacleTimeDerivative_hasCompactSupport {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    HasCompactSupport (smoothObstacleTimeDerivative ψ) := by
  have heq : smoothObstacleTimeDerivative ψ =
      fun z => (fderiv ℝ ψ z) ((0 : PParabolic.Space n), (1 : ℝ)) := by
    funext z
    exact smoothObstacleTimeDerivative_eq_fderiv ψ hψ z
  rw [heq]
  exact hcψ.fderiv_apply (𝕜 := ℝ) ((0 : PParabolic.Space n), (1 : ℝ))

end Wiener.Evolution.Penalty


namespace Wiener.Evolution.Penalty

private theorem smoothObstacleTimeSlope_bddAbove {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    BddAbove (Set.range (fun z : PParabolic.Space n × ℝ =>
      |smoothObstacleTimeDerivative ψ z|)) := by
  obtain ⟨K, hK⟩ :=
    ((smoothObstacleTimeDerivative_continuous ψ hψ).norm).bddAbove_range_of_hasCompactSupport
      (smoothObstacleTimeDerivative_hasCompactSupport ψ hψ hcψ).norm
  refine ⟨K, ?_⟩
  rintro _ ⟨z, rfl⟩
  simpa only [Real.norm_eq_abs] using hK (Set.mem_range_self z)

private theorem smoothObstacleTimeSlope_nonneg {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ := by
  have hle := le_csSup (smoothObstacleTimeSlope_bddAbove ψ hψ hcψ)
    (Set.mem_range_self (0 : PParabolic.Space n × ℝ))
  exact (abs_nonneg _).trans hle

private theorem smoothObstacleTimeSlope_derivative_bound {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (z : PParabolic.Space n × ℝ) :
    |smoothObstacleTimeDerivative ψ z| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ :=
  le_csSup (smoothObstacleTimeSlope_bddAbove ψ hψ hcψ) (Set.mem_range_self z)

private theorem smoothObstacleTimeSlope_obstacle_bound {n : ℕ}
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (x : PParabolic.Space n) (s t : ℝ) :
    |ψ (x, t) - ψ (x, s)| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s| := by
  let q : ℝ → ℝ := fun τ => ψ (x, τ)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := hψ.comp (contDiff_const.prodMk contDiff_id)
  have hm := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun τ _ => hq.differentiable (by simp) τ)
    (fun τ _ => by
      rw [Real.norm_eq_abs]
      exact smoothObstacleTimeSlope_derivative_bound ψ hψ hcψ (x, τ))
    (Set.mem_univ s) (Set.mem_univ t)
  simpa only [q, Real.norm_eq_abs, abs_sub_comm] using hm

end Wiener.Evolution.Penalty


namespace Wiener.Evolution.Penalty

private theorem penalty_small_time_translate_bound {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a R b T : ℝ) (ha : 0 ≤ a) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (δ : ℝ) (_hδ : 0 < δ) (hδT : b + 2*δ < T)
    (hzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → u t = 0)
    (h : ℝ) (hh : 0 < h) (hhδ : h ≤ 2*δ) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (T-h), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      |u (⟨t.val+h, by constructor <;> linarith [t.property.1, t.property.2, hh, hhδ, hδT]⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) x -
        u (⟨t.val, by constructor <;> linarith [t.property.1, t.property.2, hh, hhδ, hδT]⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) x| ≤
          PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * h := by
  have hrem : b+h < T := by linarith [hhδ, hδT]
  have hwin : b < T-h := by linarith
  have hTle : T-h ≤ T := by linarith
  let ψh : PParabolic.Space n × ℝ → ℝ := fun z => ψ (z.1, z.2+h)
  have hψh : Continuous ψh := by
    exact hψ.continuous.comp (continuous_fst.prodMk (continuous_snd.add_const h))
  have hψhA (z : PParabolic.Space n × ℝ) : 0 ≤ ψh z ∧ ψh z ≤ a := hψa (z.1,z.2+h)
  have hobs (z : PParabolic.Space n × ℝ) : |ψh z - ψ z| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * h := by
    dsimp [ψh]
    have hb := smoothObstacleTimeSlope_obstacle_bound ψ hψ hcψ z.1 z.2 (z.2+h)
    have habs : |z.2+h-z.2| = h := by rw [show z.2+h-z.2 = h by ring, abs_of_pos hh]
    rw [habs] at hb
    exact hb
  obtain ⟨v, hv, htranslate⟩ := penalty_solution_time_translate hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp b T hbt N ψ u hu h
  have hba : b-h ≤ b := by linarith
  have hvwin := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_restrict_window hn p
    (D := PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
    (sub_lt_sub_right hbt h) hba hwin le_rfl N ψh v hv
  have huwin := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_restrict_window hn p
    (D := PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
    hbt le_rfl hwin hTle N ψ u hu
  let s0 : PParabolic.FunctionSpaces.Evolution.ClosedTime (b-h) (T-h) :=
    PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hba le_rfl (PParabolic.FunctionSpaces.Evolution.initialTime hwin)
  let t0 : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨b+h, by constructor <;> linarith [hh, hhδ, hδT]⟩
  have htranslate0 : t0.val = s0.val+h := by
    rfl
  have hv0 : v s0 = 0 := by
    calc
      v s0 = u t0 := htranslate s0 t0 htranslate0
      _ = 0 := hzero t0 (by dsimp [t0]; linarith [hhδ, hδT])
  have hu0 : (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath u le_rfl hTle) (PParabolic.FunctionSpaces.Evolution.initialTime hwin) = 0 := by
    change u (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion le_rfl hTle (PParabolic.FunctionSpaces.Evolution.initialTime hwin)) = 0
    have heq : PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion le_rfl hTle
        (PParabolic.FunctionSpaces.Evolution.initialTime hwin) = PParabolic.FunctionSpaces.Evolution.initialTime hbt := by
      apply Subtype.ext
      rfl
    rw [heq, hu.1]
  have hvwin0 :
      (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath v hba le_rfl) (PParabolic.FunctionSpaces.Evolution.initialTime hwin) = 0 := by
    change v s0 = 0
    exact hv0
  have hvwin' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hwin 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψh)
      (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath v hba le_rfl) := by
    refine ⟨hvwin0, ?_⟩
    exact hvwin.2
  have huwin' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hwin 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ)
      (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath u le_rfl hTle) := by
    refine ⟨hu0, ?_⟩
    exact huwin.2
  have hcompare := penalty_evolution_abs_sub_le_of_obstacle_abs_sub_le hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp b (T-h) hwin N
    a a ha ha ψh ψ hψh hψ.continuous hψhA hψa (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ*h)
    (mul_nonneg (smoothObstacleTimeSlope_nonneg ψ hψ hcψ) hh.le) hobs
    (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath v hba le_rfl)
    (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath u le_rfl hTle) hvwin' huwin'
  intro t
  have htShift :
      (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath v hba le_rfl) t =
        u (⟨t.val+h, by constructor <;> linarith [t.property.1, t.property.2, hh, hhδ, hδT]⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) := by
    change v (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hba le_rfl t) = _
    exact htranslate _ _ rfl
  have htOrig :
      (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath u le_rfl hTle) t =
        u (⟨t.val, by constructor <;> linarith [t.property.1, t.property.2]⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) := by
    change u (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion le_rfl hTle t) = _
    apply congrArg u
    apply Subtype.ext
    rfl
  filter_upwards [hcompare t] with x hx
  have hvalShift := congrArg (fun w : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) => w x) htShift
  have hvalOrig := congrArg (fun w : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) => w x) htOrig
  rw [← hvalShift, ← hvalOrig]
  exact hx

end Wiener.Evolution.Penalty


namespace Wiener.Evolution.Penalty

private theorem eventually_forall_finset {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Finset α) (P : α → X → Prop)
    (hP : ∀ a ∈ S, ∀ᵐ x ∂μ, P a x) :
    ∀ᵐ x ∂μ, ∀ a ∈ S, P a x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact Filter.Eventually.of_forall (by simp)
  | @insert a S ha ih =>
      have haP := hP a (by simp)
      have hSP : ∀ k ∈ S, ∀ᵐ x ∂μ, P k x := by
        intro k hk
        exact hP k (by simp [hk])
      have hS := ih hSP
      filter_upwards [haP, hS] with x hax hSx
      intro k hk
      simp only [Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · exact hax
      · exact hSx k hk

private theorem real_range_sub_telescope (f : ℕ → ℝ) (m : ℕ) :
    f m - f 0 = ∑ j ∈ Finset.range m, (f (j+1) - f j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring

private theorem penalty_time_lipschitz_ordered {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a R b T : ℝ) (ha : 0 ≤ a) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u)
    (δ : ℝ) (hδ : 0 < δ) (hδT : b+2*δ<T)
    (hzero : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b+2*δ → u t=0)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      |u t x-u s x| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t.val-s.val| := by
  by_cases hd0 : t.val-s.val = 0
  · have hstEq : t=s := by
      apply Subtype.ext
      linarith
    have hts : t=s := by
      apply Subtype.ext
      linarith
    subst t
    exact Filter.Eventually.of_forall (fun x : PParabolic.Space n => by simp)
  · have hdne : (0:ℝ) ≠ t.val-s.val := Ne.symm hd0
    have hdpos : 0 < t.val-s.val := lt_of_le_of_ne (sub_nonneg.mpr hst) hdne
    let d : ℝ := t.val-s.val
    have hd : 0 < d := by dsimp [d]; exact hdpos
    have hden : 0 < 2*δ := by positivity
    obtain ⟨m, hm⟩ := exists_nat_gt (d/(2*δ))
    have hmpos : 0 < (m : ℝ) := by
      have hr : 0 < d/(2*δ) := div_pos hd hden
      exact lt_trans hr hm
    have hmprod : d < (m:ℝ)*(2*δ) := (div_lt_iff₀ hden).mp hm
    let step : ℝ := d/(m:ℝ)
    have hstep : 0 < step := by dsimp [step]; exact div_pos hd hmpos
    have hstep_le : step ≤ 2*δ := by
      apply (div_le_iff₀ hmpos).2
      nlinarith
    have hstepmul : (m:ℝ)*step=d := by
      dsimp [step]
      field_simp [ne_of_gt hmpos]
    have hsIcc : b≤s.val ∧ s.val≤T := by simpa only [mem_Icc] using s.property
    have htIcc : b≤t.val ∧ t.val≤T := by simpa only [mem_Icc] using t.property
    let timeAt : ℕ → PParabolic.FunctionSpaces.Evolution.ClosedTime b T := fun j =>
      ⟨s.val + ((min j m : ℕ) : ℝ)*step, by
        constructor
        · have hnon : 0 ≤ ((min j m : ℕ) : ℝ)*step :=
            mul_nonneg (Nat.cast_nonneg _) hstep.le
          linarith [hsIcc.1]
        · have hmin : (min j m : ℕ) ≤ m := Nat.min_le_right j m
          have hminR : ((min j m : ℕ) : ℝ) ≤ (m:ℝ) := by exact_mod_cast hmin
          have hmul := mul_le_mul_of_nonneg_right hminR hstep.le
          rw [hstepmul] at hmul
          have hend : s.val+d=t.val := by dsimp [d]; ring
          linarith [htIcc.2, hend]⟩
    have htimeAt_zero : timeAt 0 = s := by
      apply Subtype.ext
      simp [timeAt]
    have htimeAt_m : timeAt m = t := by
      apply Subtype.ext
      change s.val + ((min m m : ℕ) : ℝ)*step = t.val
      rw [Nat.min_self, hstepmul]
      dsimp [d]
      ring
    let q (x : PParabolic.Space n) (j : ℕ) : ℝ := u (timeAt j) x
    have hinc (j : Fin m) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        |q x (j.val+1)-q x j.val| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * step := by
      have hj : j.val < m := j.isLt
      have hcoord : (timeAt (j.val+1)).val = (timeAt j.val).val+step := by
        change s.val + ((min (j.val+1) m : ℕ) : ℝ)*step =
          s.val + ((min j.val m : ℕ) : ℝ)*step + step
        rw [Nat.min_eq_left (Nat.succ_le_of_lt hj), Nat.min_eq_left (Nat.le_of_lt hj)]
        push_cast
        ring
      have hplus : (timeAt j.val).val+step ≤ T := by
        rw [← hcoord]
        exact (timeAt (j.val+1)).property.2
      have hprevTop : (timeAt j.val).val ≤ T-step := (le_sub_iff_add_le).2 hplus
      let rj : PParabolic.FunctionSpaces.Evolution.ClosedTime b (T-step) :=
        ⟨(timeAt j.val).val, (timeAt j.val).property.1, hprevTop⟩
      have hsmall := penalty_small_time_translate_bound hn p a R b T ha hbt hp
        ψ hψ hcψ hψa N u hu δ hδ hδT hzero step hstep hstep_le rj
      have hprev : (⟨rj.val, by constructor <;> linarith [rj.property.1, rj.property.2]⟩ :
          PParabolic.FunctionSpaces.Evolution.ClosedTime b T) = timeAt j.val := by
        apply Subtype.ext
        rfl
      have hnext : (⟨rj.val+step, by constructor <;> linarith [rj.property.1, rj.property.2, hstep]⟩ :
          PParabolic.FunctionSpaces.Evolution.ClosedTime b T) = timeAt (j.val+1) := by
        apply Subtype.ext
        change (timeAt j.val).val+step = (timeAt (j.val+1)).val
        exact hcoord.symm
      filter_upwards [hsmall] with x hx
      rw [hnext, hprev] at hx
      change |u (timeAt (j.val+1)) x-u (timeAt j.val) x| ≤ _ at hx
      exact hx
    have hall : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        ∀ j : Fin m, |q x (j.val+1)-q x j.val| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * step := by
      have hall' := eventually_forall_finset (Finset.univ : Finset (Fin m))
        (fun j x => |q x (j.val+1)-q x j.val| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * step)
        (by intro j _; exact hinc j)
      simpa using hall'
    have hsumconst :
        (∑ j ∈ Finset.range m, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * step) =
          PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * d := by
      calc
        _ = (m:ℝ) * (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * step) := by simp
        _ = PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * ((m:ℝ)*step) := by ring
        _ = PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * d := by rw [hstepmul]
    filter_upwards [hall] with x hx
    have hsum :
        (∑ j ∈ Finset.range m, |q x (j+1)-q x j|) ≤
          ∑ j ∈ Finset.range m, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * step := by
      apply Finset.sum_le_sum
      intro j hj
      exact hx ⟨j, Finset.mem_range.mp hj⟩
    have htel := real_range_sub_telescope (q x) m
    have hq0 : q x 0 = u s x := by
      change u (timeAt 0) x = _
      rw [htimeAt_zero]
    have hqm : q x m = u t x := by
      change u (timeAt m) x = _
      rw [htimeAt_m]
    calc
      |u t x-u s x| = |q x m-q x 0| := by rw [hq0, hqm]
      _ = |∑ j ∈ Finset.range m, (q x (j+1)-q x j)| := by rw [htel]
      _ ≤ ∑ j ∈ Finset.range m, |q x (j+1)-q x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * step := hsum
      _ = PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ*d := hsumconst
      _ = PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ*|t.val-s.val| := by rw [abs_of_nonneg (sub_nonneg.mpr hst)]

end Wiener.Evolution.Penalty


namespace Wiener.Evolution.Penalty

/-- Both signs of time translation, including closed endpoints and the initial
zero strip. The strip is produced from the original compact support. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_time_translations {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ ∧
    (∃ δ : ℝ, 0 < δ ∧ b + 2 * δ < T ∧
      (∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc b (b + 2 * δ), ψ (x, t) = 0) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b + 2 * δ → u t = 0)) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      |u t x - u s x| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t.val - s.val| := by
  have _hr : 0 < r := hr
  have _hN : 1 ≤ N := hN
  refine ⟨Wiener.Evolution.Penalty.smoothObstacleTimeSlope_nonneg ψ hψ hcψ, ?_, ?_⟩
  · have hsψR : tsupport ψ ⊆ PParabolic.euclideanBall R ×ˢ Ioo b T := by
      intro z hz
      obtain ⟨hzr, hzt⟩ := hsψ hz
      exact ⟨lt_trans hzr hrR, hzt⟩
    obtain ⟨δ, hδ, hδT, hψzero, hzero⟩ :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_initial_zero_strip hn p (PParabolic.euclideanBall R)
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp b T hbt N a ha ψ
        hψ.continuous hcψ hsψR hψbounds u hu
    exact ⟨δ, hδ, hδT, (fun x _hx t ht => hψzero x t ht), hzero⟩
  · obtain ⟨δ, hδ, hδT, _, hzero⟩ :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_initial_zero_strip hn p (PParabolic.euclideanBall R)
        (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp b T hbt N a ha ψ
        hψ.continuous hcψ (by
          intro z hz
          obtain ⟨hzr, hzt⟩ := hsψ hz
          exact ⟨lt_trans hzr hrR, hzt⟩) hψbounds u hu
    intro s t
    rcases le_total s.val t.val with hst | hts
    · exact Wiener.Evolution.Penalty.penalty_time_lipschitz_ordered hn p a R b T ha hbt hp ψ hψ hcψ hψbounds
        N u hu δ hδ hδT hzero s t hst
    · have hrev := Wiener.Evolution.Penalty.penalty_time_lipschitz_ordered hn p a R b T ha hbt hp ψ hψ hcψ hψbounds
        N u hu δ hδ hδT hzero t s hts
      filter_upwards [hrev] with x hx
      simpa only [abs_sub_comm] using hx



/-- Spatial pullback of a genuine clipped-penalty solution under a translation.
The path, the full Dirichlet profile, and the dual time derivative are all
transported on the translated domain. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_solution_spatial_translate
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n)
    (hbq : Bornology.IsBounded
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 ⁻¹' D))
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (b T : ℝ) (hbt : b < T) (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    ∃ v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 ⁻¹' D) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        (ho.preimage (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph q zero_lt_one).continuous)
        hbq hp hbt 0
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N (fun z => ψ (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 z.1,z.2))) v ∧
      ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 ⁻¹' D)]
        (fun x => u t (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x)) := by
  let Dq := PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 ⁻¹' D
  let hq : Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1) := by
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph] using
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph q zero_lt_one).continuous
  let hoq : IsOpen Dq := ho.preimage hq
  have hbackset : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-q) 1 ⁻¹' Dq = D := by
    ext x
    simp [Dq, PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have hback (x : PParabolic.Space n) :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-q) 1
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x) = x := by
    simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 ⁻¹' D = Dq := rfl
  have hae {P : PParabolic.Space n → Prop}
      (hh : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, P x) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure Dq,
        P (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x) := by
    simpa only [hpre] using
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff q zero_lt_one D P).mpr hh
  obtain ⟨F,A,hFA⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_value_test_pairing hn p q
      (R := 1) zero_lt_one D ho hb hbq
  rcases hFA with ⟨hF,hRest⟩
  rcases hRest with ⟨hA,_hPair⟩
  obtain ⟨B,hB⟩ := PParabolic.Elliptic.Internal.Comparison.exists_translation_dirichlet_pullback_to
    hn p (-q) (hoD := hoq) (hbD := hbq) (hoU := ho) (hbU := hb)
      (hset := hbackset)
  have hBtest (φ : PParabolic.FunctionSpaces.DirichletSpace hn p hoq hbq) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure Dq,
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (B φ)
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x) =
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp φ x := by
    filter_upwards [hae (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (B φ)), hae (hB φ).1,
      PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp φ] with x hBv hBscalar hφ
    calc
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (B φ) (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x) =
          (B φ).scalarLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x) := hBv
      _ = φ.scalarLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-q) 1
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x)) := hBscalar
      _ = φ.scalarLp x := by rw [hback]
      _ = PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp φ x := hφ.symm
  have hBgrad (φ : PParabolic.FunctionSpaces.DirichletSpace hn p hoq hbq) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure Dq,
        (B φ).gradientLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x) = φ.gradientLp x := by
    filter_upwards [hae (hB φ).2] with x hBg
    simpa only [hback, one_smul] using hBg
  have hAgrad (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure Dq,
        (A w).gradientLp x = w.gradientLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x) := by
    filter_upwards [(hA w).2] with x hx
    simpa only [one_smul] using hx
  let v : PParabolic.FunctionSpaces.Evolution.HPath Dq b T := ⟨fun t => F (u t), F.continuous.comp u.continuous⟩
  let K : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoq hbq :=
    (ContinuousLinearMap.compL ℝ _ _ ℝ).flip B
  have hpairing (f : PParabolic.FunctionSpaces.ValueLp D) (φ : PParabolic.FunctionSpaces.DirichletSpace hn p hoq hbq) :
      inner ℝ (F f) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp φ) =
        inner ℝ f (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (B φ)) := by
    rw [L2.inner_def, L2.inner_def]
    calc
      (∫ x, inner ℝ ((F f) x) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp φ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure Dq) =
          ∫ x, inner ℝ (f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x))
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (B φ)
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x)) ∂PParabolic.FunctionSpaces.spatialMeasure Dq := by
        apply integral_congr_ae
        filter_upwards [hF f, hBtest φ] with x hfx hBm
        rw [hfx, ← hBm]
      _ = ∫ x, inner ℝ (f x) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (B φ) x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        simpa only [hpre, one_pow, inv_one, one_mul] using
          (PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace q zero_lt_one D
            (fun x => inner ℝ (f x) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (B φ) x)))
  have hflux (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : PParabolic.FunctionSpaces.DirichletSpace hn p hoq hbq) :
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((A w).gradientLp x)) (φ.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure Dq) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (w.gradientLp x)) ((B φ).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    calc
      _ = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (w.gradientLp
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x)))
          ((B φ).gradientLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x))
          ∂PParabolic.FunctionSpaces.spatialMeasure Dq := by
        apply integral_congr_ae
        filter_upwards [hAgrad w, hBgrad φ] with x hAw hBv
        rw [hAw, hBv]
      _ = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (w.gradientLp x)) ((B φ).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        simpa only [hpre, one_pow, inv_one, one_mul] using
          (PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace q zero_lt_one D
            (fun x => inner ℝ (PParabolic.Equation.pFlux p (w.gradientLp x)) ((B φ).gradientLp x)))
  obtain ⟨z,d,hw⟩ := hu.2
  let zd : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hoq hbq := fun t => A (z t)
  let dd : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoq hbq := fun t => K (d t)
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (zd t) = PParabolic.FunctionSpaces.Evolution.HPath.interior v t := by
    filter_upwards [hw.2.2.1] with t ht
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (A (z t)),
      (hA (z t)).1, hF (PParabolic.FunctionSpaces.Evolution.HPath.interior u t), hae (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (z t))]
      with x hJ hAx hFx hzx
    change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (A (z t)) x = F (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) x
    rw [hJ, hAx, hFx, ← hzx, ht]
  have hder : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hoq hbq hp v dd := by
    intro φ θ hθ hcθ hsθ
    change (∫ t, inner ℝ (F (PParabolic.FunctionSpaces.Evolution.HPath.interior u t)) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp φ) *
      deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ t, (K (d t)) φ * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    simp_rw [hpairing]
    exact hw.2.2.2.1 (B φ) θ hθ hcθ hsθ
  have hload (t : PParabolic.FunctionSpaces.Evolution.Time b T) (φ : PParabolic.FunctionSpaces.DirichletSpace hn p hoq hbq) :
      (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N
          (fun y => ψ (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 y.1,y.2))
          x t (PParabolic.FunctionSpaces.Evolution.HPath.interior v t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp φ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure Dq) =
      ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (B φ)) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    calc
      _ = ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x) t
            (PParabolic.FunctionSpaces.Evolution.HPath.interior u t (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x)) *
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (B φ))
              (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x) ∂PParabolic.FunctionSpaces.spatialMeasure Dq := by
        change (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 x) t
            (F (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp φ) x
            ∂PParabolic.FunctionSpaces.spatialMeasure Dq) = _
        apply integral_congr_ae
        filter_upwards [hF (PParabolic.FunctionSpaces.Evolution.HPath.interior u t), hBtest φ] with x hx htest
        rw [hx, htest]
      _ = ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) *
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (B φ)) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        simpa only [hpre, one_pow, inv_one, one_mul] using
          (PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace q zero_lt_one D
            (fun x => PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior u t x) *
              (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (B φ)) x))
  let sol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hoq hbq hp hbt 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N (fun y => ψ (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 y.1,y.2))) v := by
    refine ⟨?_, zd, dd, A.comp_memLp' hw.1, K.comp_memLp' hw.2.1, hshare, hder, ?_⟩
    · change F (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0
      rw [hu.1]
      exact map_zero F
    · filter_upwards [hw.2.2.2.2] with t ht
      intro φ
      change d t (B φ) +
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((A (z t)).gradientLp x)) (φ.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure Dq) =
        ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N
          (fun y => ψ (PParabolic.Equation.LocalEnergy.Scaling.affineSpace q 1 y.1,y.2))
          x t (PParabolic.FunctionSpaces.Evolution.HPath.interior v t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp φ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure Dq
      rw [hflux, hload]
      exact ht (B φ)
  refine ⟨v, sol, ?_⟩
  intro t
  exact hF (u t)

end Wiener.Evolution.Penalty
