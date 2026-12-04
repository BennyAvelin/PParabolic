/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.DatumBounds
public import PParabolic.Equation.Resolutivity.Data.Periodic.EnergyComparison
public import PParabolic.FunctionSpaces.Sobolev.Periodic.MetricHaar

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

private theorem torus_lipschitz_continuous {n : ℕ} {ℓ L : ℝ} [Fact (0 < ℓ)]
    (hL : 0 ≤ L) {f : FlatTorus n ℓ → ℝ}
    (hf : ∀ z w, dist (f z) (f w) ≤ L * dist z w) : Continuous f := by
  apply Metric.continuous_iff.mpr
  intro z ε hε
  by_cases hLpos : 0 < L
  · refine ⟨ε / L, div_pos hε hLpos, fun w hw => ?_⟩
    exact (hf w z).trans_lt (by
      calc
        L * dist w z < L * (ε / L) := mul_lt_mul_of_pos_left hw hLpos
        _ = ε := by field_simp [ne_of_gt hLpos])
  · have hLzero : L = 0 := le_antisymm (le_of_not_gt hLpos) hL
    refine ⟨1, zero_lt_one, fun w hw => ?_⟩
    have hzero : dist (f w) (f z) = 0 := by
      have h := hf w z
      rw [hLzero, zero_mul] at h
      exact le_antisymm h dist_nonneg
    rw [hzero]
    exact hε

/-- A common positive L2 threshold forces uniform approximation for functions
with the same spatial Lipschitz bound. -/
theorem torus_L2_threshold_of_lipschitz {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (L ε : ℝ) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧ ∀ f g : FlatTorus n ℓ → ℝ,
      (∀ z w, dist (f z) (f w) ≤ L * dist z w) →
      (∀ z w, dist (g z) (g w) ≤ L * dist z w) →
      (∫ z, |f z - g z| ^ (2 : ℕ) ∂torusVolume n ℓ) < m →
      ∀ z, |f z - g z| < ε := by
  let r : ℝ := ε / (4 * (L + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  let c : ℝ := (ε / 2) ^ 2
  have hc : 0 < c := by positivity
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  have hμfinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [torusVolume_univ]
    finiteness
  haveI : IsFiniteMeasure μ := hμfinite
  have hball0 := (torusVolume_ball_pos (0 : FlatTorus n ℓ) hr).1
  have hball0top : μ (Metric.ball 0 r) ≠ ⊤ := measure_ne_top μ _
  have hball0real : 0 < (μ (Metric.ball 0 r)).toReal :=
    ENNReal.toReal_pos (ne_of_gt hball0) hball0top
  let m : ℝ := c * (μ (Metric.ball 0 r)).toReal
  have hm : 0 < m := mul_pos hc hball0real
  refine ⟨m, hm, ?_⟩
  intro f g hf hg hsmall
  have hfcont := torus_lipschitz_continuous hL hf
  have hgcont := torus_lipschitz_continuous hL hg
  let err : FlatTorus n ℓ → ℝ := fun w => |f w - g w| ^ (2 : ℕ)
  have herrcont : Continuous err := by
    dsimp [err]
    exact (continuous_abs.comp (hfcont.sub hgcont)).pow 2
  have herrInt : Integrable err μ := by
    apply (integrableOn_univ).mp
    exact ContinuousOn.integrableOn_compact isCompact_univ herrcont.continuousOn
  have herrnonneg (w : FlatTorus n ℓ) : 0 ≤ err w := by positivity
  by_contra hUniform
  push Not at hUniform
  obtain ⟨z,hzbad⟩ := hUniform
  have hzbad' : ε ≤ dist (f z) (g z) := by simpa [Real.dist_eq] using hzbad
  let ball : Set (FlatTorus n ℓ) := Metric.ball z r
  let ψ : FlatTorus n ℓ → ℝ := ball.indicator (fun _ => c)
  have hψInt : Integrable ψ μ := by
    dsimp [ψ, ball]
    exact (integrable_const c).indicator Metric.isOpen_ball.measurableSet
  have hψerr (w : FlatTorus n ℓ) : ψ w ≤ err w := by
    by_cases hw : w ∈ ball
    · have hdist : dist z w < r := by
        simpa [ball, dist_comm] using hw
      have hF : dist (f z) (f w) ≤ L * r := by
        calc
          dist (f z) (f w) ≤ L * dist z w := hf z w
          _ ≤ L * r := mul_le_mul_of_nonneg_left hdist.le hL
      have hG : dist (g w) (g z) ≤ L * r := by
        calc
          dist (g w) (g z) = dist (g z) (g w) := dist_comm _ _
          _ ≤ L * dist z w := hg z w
          _ ≤ L * r := mul_le_mul_of_nonneg_left hdist.le hL
      have htriangle : dist (f z) (g z) ≤
          dist (f z) (f w) + dist (f w) (g w) + dist (g w) (g z) := by
        calc
          dist (f z) (g z) ≤ dist (f z) (f w) + dist (f w) (g z) := dist_triangle _ _ _
          _ ≤ dist (f z) (f w) + dist (f w) (g w) + dist (g w) (g z) := by
            simpa [add_assoc] using
              add_le_add_right (dist_triangle (f w) (g w) (g z)) (dist (f z) (f w))
      have hrsmall : 2 * L * r ≤ ε / 2 := by
        dsimp [r]
        field_simp [ne_of_gt (show 0 < 4 * (L + 1) by positivity)]
        nlinarith [hL, hε]
      have hlocal : ε / 2 ≤ dist (f w) (g w) := by
        nlinarith [hzbad', htriangle, hF, hG, hrsmall]
      have hlocal' : ε / 2 ≤ |f w - g w| := by
        simpa [Real.dist_eq] using hlocal
      have hψw : ψ w = c := by simp [ψ, ball, hw]
      rw [hψw]
      change (ε / 2) ^ 2 ≤ |f w - g w| ^ (2 : ℕ)
      nlinarith [sq_nonneg (|f w - g w| - ε / 2)]
    · have hnonmem : ψ w = 0 := by simp [ψ, ball, hw]
      rw [hnonmem]
      exact herrnonneg w
  have hψvalue : (∫ w, ψ w ∂μ) = c * (μ ball).toReal := by
    rw [show ψ = ball.indicator (fun _ => c) by rfl]
    rw [integral_indicator Metric.isOpen_ball.measurableSet]
    simp [measureReal_def, ball, mul_comm]
  have hballEq : μ ball = μ (Metric.ball 0 r) := by
    exact (torusVolume_ball_pos z hr).2
  have hψmass : (∫ w, ψ w ∂μ) = m := by
    rw [hψvalue, hballEq]
  have hmono : (∫ w, ψ w ∂μ) ≤ ∫ w, err w ∂μ :=
    integral_mono_ae hψInt herrInt (Filter.Eventually.of_forall hψerr)
  have hle : m ≤ ∫ w, err w ∂μ := hψmass ▸ hmono
  exact (not_lt_of_ge hle) hsmall

/-- Uniform approximation of the continuous minimizing representative on a
closed slab follows from the uniform datum gradient bound. -/
theorem torus_resolvent_slab_uniform {n : ℕ} {ℓ T M Lx Lt : ℝ} [Fact (0 < ℓ)] (p : Exponent)
    (G : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ)
    (hLx : 0 ≤ Lx) (hsp : ∀ t z w, dist (G (z,t)) (G (w,t)) ≤ Lx * dist z w)
    (B : ℝ) (hB : 0 ≤ B)
    (hGrad : ∀ t : Icc (0 : ℝ) T, (∫ z, ‖periodicGradient ℓ (fun w => G (w,t)) z‖ ^ p.val
      ∂torusVolume n ℓ) ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (lam : ℝ) (_ : 0 < lam) (_ : lam < δ) (S : ResolventSlab p T lam G M Lx Lt),
        ∀ z, |S.rep z - G z| < ε := by
  obtain ⟨m,hm,hthreshold⟩ :=
    torus_L2_threshold_of_lipschitz (n := n) (ℓ := ℓ) Lx ε hLx hε
  let δ : ℝ := m * p.val / (2 * (B + 1))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (mul_pos hm p.pos) (mul_pos (by norm_num) (by linarith))
  refine ⟨δ,hδ,?_⟩
  intro lam hlam hlamδ S z
  let c : ℝ := 2 * lam / p.val
  have hc : 0 ≤ c := by dsimp [c]; exact div_nonneg (by positivity) p.pos.le
  have hfactorlt : c < 2 * δ / p.val := by
    dsimp [c]
    apply (div_lt_div_iff_of_pos_right p.pos).2
    linarith
  have hfactorB : c * (B + 1) < m := by
    calc
      c * (B + 1) < (2 * δ / p.val) * (B + 1) :=
        mul_lt_mul_of_pos_right hfactorlt (by linarith : 0 < B + 1)
      _ = m := by
        dsimp [δ]
        field_simp [ne_of_gt p.pos, ne_of_gt (show 0 < B + 1 by linarith)]
  have hgradBdd : BddAbove (range fun t : Icc (0 : ℝ) T =>
      ∫ w, ‖periodicGradient ℓ (fun x => G (x,t)) w‖ ^ p.val ∂torusVolume n ℓ) := by
    refine ⟨B, ?_⟩
    rintro y ⟨t,rfl⟩
    exact hGrad t
  have hL2bound (t : Icc (0 : ℝ) T) :
      (∫ w, |S.rep (w,t) - G (w,t)| ^ (2 : ℕ) ∂torusVolume n ℓ) ≤ c * B := by
    calc
      _ ≤ c * (∫ w, ‖periodicGradient ℓ (fun x => G (x,t)) w‖ ^ p.val
          ∂torusVolume n ℓ) := by
        simpa [c] using torus_resolvent_slab_L2 hlam S t
      _ ≤ c * B := mul_le_mul_of_nonneg_left (hGrad t) hc
  have hL2small (t : Icc (0 : ℝ) T) :
      (∫ w, |S.rep (w,t) - G (w,t)| ^ (2 : ℕ) ∂torusVolume n ℓ) < m := by
    exact hL2bound t |>.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (by linarith : B ≤ B + 1) hc) hfactorB)
  let t := z.2
  have hslice := hthreshold (fun w => S.rep (w,t)) (fun w => G (w,t))
    (S.spatial_lip t) (hsp t) (hL2small t)
  exact hslice z.1

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
