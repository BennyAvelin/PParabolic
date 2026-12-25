/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.StrictConvexity
public import PParabolic.Equation.Operator.Euler.Equation
import PParabolic.Equation.Resolutivity.Data.FluxDerivativeDomination
import Mathlib.Analysis.InnerProductSpace.NormPow

@[expose] public section

open MeasureTheory
open Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

/-- The Euler identity on the complete periodic graph, with every graph element
available as a test. -/
def EulerHolds {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent} (lam : ℝ)
    (g : ValueL2 n ℓ) (u : Graph n ℓ p) : Prop :=
  ∀ v : Graph n ℓ p,
    (∫ z, (value2 u z - g z) * value2 v z ∂torusVolume n ℓ) +
      lam * (∫ z, inner ℝ (PParabolic.Equation.pFlux p (gradient u z))
        (gradient v z) ∂torusVolume n ℓ) = 0

private theorem hasDerivAt_integral_gradient_energy_from_domination
    {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (F V : FlatTorus n ℓ → HilbertVec n)
    (hF : MemLp F p.q (torusVolume n ℓ)) (hV : MemLp V p.q (torusVolume n ℓ)) :
    HasDerivAt (fun t : ℝ => ∫ z,
      ‖F z + t • V z‖ ^ p.val / p.val ∂torusVolume n ℓ)
      (∫ z, inner ℝ (PParabolic.Equation.pFlux p (F z)) (V z)
        ∂torusVolume n ℓ) 0 := by
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let B : FlatTorus n ℓ → ℝ := fun z =>
    (‖F z‖ + ‖V z‖) ^ (p.val - 1) * ‖V z‖
  let D : FlatTorus n ℓ → ℝ := fun z => 2 ^ (p.val - 1) * B z
  have hdom := PParabolic.Equation.Internal.gradient_energy_derivative_and_quotient_domination
    p hF hV
  have hB : Integrable D μ := by
    exact hdom.2.2.const_mul (2 ^ (p.val - 1))
  have hmeas : ∀ᶠ t : ℝ in 𝓝 0,
      AEStronglyMeasurable (fun z => ‖F z + t • V z‖ ^ p.val / p.val) μ :=
    Filter.Eventually.of_forall fun t => by
      have h := ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
        (hF.aestronglyMeasurable.add (hV.aestronglyMeasurable.const_smul t)).norm).mul_const p.val⁻¹
      exact h.congr (ae_of_all μ fun z => by
        simp only [div_eq_mul_inv, Pi.add_apply, Pi.smul_apply])
  have hint : Integrable (fun z => ‖F z + (0 : ℝ) • V z‖ ^ p.val / p.val) μ := by
    simpa only [zero_smul, add_zero] using
      (PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p hF).div_const p.val
  have hFprimeMeas : AEStronglyMeasurable
      (fun z => inner ℝ (PParabolic.Equation.pFlux p (F z)) (V z)) μ :=
    (PParabolic.Equation.Internal.integrable_pFlux_inner p hF hV).aestronglyMeasurable
  have hLip : ∀ᵐ z ∂μ,
      LipschitzOnWith (Real.nnabs (D z))
        (fun t : ℝ => ‖F z + t • V z‖ ^ p.val / p.val) (Metric.ball 0 (1 / 2)) := by
    apply ae_of_all
    intro z
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    by_cases hxy : x = y
    · simp [hxy]
    · have hδ : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hxy))
      have hxnorm : |x| < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      have hxbound : |x| ≤ 1 / 2 := hxnorm.le
      have hFx : MemLp (F + x • V) p.q μ := by
        exact hF.add (hV.const_smul x)
      have hdomx := PParabolic.Equation.Internal.gradient_energy_derivative_and_quotient_domination
        p hFx hV
      have hquot := hdomx.2.1 z (y - x) hδ (by
        have hy' : |y| < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, Real.dist_eq] using hy
        have habs : |y - x| ≤ |y| + |x| := abs_sub _ _
        linarith)
      have hFxnorm : ‖F z + x • V z‖ ≤ ‖F z‖ + (1 / 2 : ℝ) * ‖V z‖ := by
        calc
          ‖F z + x • V z‖ ≤ ‖F z‖ + ‖x • V z‖ := norm_add_le _ _
          _ = ‖F z‖ + |x| * ‖V z‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ _ := by gcongr
      have hpower :
          (‖F z + x • V z‖ + ‖V z‖) ^ (p.val - 1) ≤
            (2 * (‖F z‖ + ‖V z‖)) ^ (p.val - 1) := by
        apply Real.rpow_le_rpow (by positivity)
        · calc
            ‖F z + x • V z‖ + ‖V z‖ ≤ ‖F z‖ + (1 / 2 : ℝ) * ‖V z‖ + ‖V z‖ :=
              by gcongr
            _ ≤ 2 * (‖F z‖ + ‖V z‖) := by
              nlinarith [norm_nonneg (F z), norm_nonneg (V z)]
        · exact (sub_pos.mpr p.one_lt).le
      have hpowScale :
          (2 * (‖F z‖ + ‖V z‖)) ^ (p.val - 1) =
            2 ^ (p.val - 1) * (‖F z‖ + ‖V z‖) ^ (p.val - 1) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
      have hquot' :
          |((‖F z + y • V z‖ ^ p.val / p.val) -
            (‖F z + x • V z‖ ^ p.val / p.val)) / (y - x)| ≤ D z := by
        have heq : F z + x • V z + (y - x) • V z = F z + y • V z := by module
        rw [← heq]
        calc
          _ ≤ (‖F z + x • V z‖ + ‖V z‖) ^ (p.val - 1) * ‖V z‖ := hquot
          _ ≤ (2 * (‖F z‖ + ‖V z‖)) ^ (p.val - 1) * ‖V z‖ :=
            mul_le_mul_of_nonneg_right hpower (norm_nonneg _)
          _ = D z := by dsimp [D, B]; rw [hpowScale]; ring
      have hdist :
          dist (‖F z + x • V z‖ ^ p.val / p.val)
            (‖F z + y • V z‖ ^ p.val / p.val) ≤ Real.nnabs (D z) * dist x y := by
        have hD : 0 ≤ D z := by positivity
        have hreal :
            |(‖F z + y • V z‖ ^ p.val / p.val) -
              (‖F z + x • V z‖ ^ p.val / p.val)| ≤ D z * |y - x| := by
          have hquotAbs := hquot'
          rw [abs_div] at hquotAbs
          have hmul := (div_le_iff₀ hδ).mp hquotAbs
          simpa [abs_sub_comm] using hmul
        simpa [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hD,
          abs_sub_comm] using hreal
      simpa only [Real.dist_eq] using hdist
  have hdiff : ∀ᵐ z ∂μ,
      HasDerivAt (fun t : ℝ => ‖F z + t • V z‖ ^ p.val / p.val)
        (inner ℝ (PParabolic.Equation.pFlux p (F z)) (V z)) 0 := by
    filter_upwards with z
    exact (hdom.1 z)
  exact (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun t z => ‖F z + t • V z‖ ^ p.val / p.val)
    (F' := fun z => inner ℝ (PParabolic.Equation.pFlux p (F z)) (V z))
    (bound := D) (Metric.ball_mem_nhds 0 (by norm_num)) hmeas hint hFprimeMeas
    hLip hB hdiff).2

/-- Differentiability of the original two-term energy along every real graph
variation. -/
theorem hasDerivAt_graph_energy_variation {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (lam : ℝ) (g : ValueL2 n ℓ) (u v : Graph n ℓ p) :
    HasDerivAt (fun s : ℝ => energy lam g (u + s • v))
      ((∫ z, (value2 u z - g z) * value2 v z ∂torusVolume n ℓ) +
        lam * (∫ z, inner ℝ (PParabolic.Equation.pFlux p (gradient u z))
          (gradient v z) ∂torusVolume n ℓ)) 0 := by
  let a : ValueL2 n ℓ := value2 u - g
  let b : ValueL2 n ℓ := value2 v
  have hvalue (s : ℝ) : value2 (u + s • v) - g = a + s • b := by
    simp only [a, b, value2, Submodule.coe_add, Submodule.coe_smul,
      WithLp.add_snd, WithLp.smul_snd]
    abel_nf
  have hL2norm (s : ℝ) :
      (1 / 2 : ℝ) * ∫ z, |value2 (u + s • v) z - g z| ^ (2 : ℕ)
        ∂torusVolume n ℓ =
      (1 / 2 : ℝ) * ‖value2 (u + s • v) - g‖ ^ (2 : ℕ) := by
    have h := energy_eq_norms (p := p) (lam := 0) g (u + s • v)
    simpa [energy] using h
  have hline : HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
    simpa only [id_eq, zero_smul, add_zero, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have hquad := hline.norm_sq.const_mul (1 / 2 : ℝ)
  have hquad' : HasDerivAt (fun s : ℝ =>
      (1 / 2 : ℝ) * ‖a + s • b‖ ^ (2 : ℕ)) (inner ℝ a b) 0 :=
    hquad.congr_deriv (by rw [zero_smul, add_zero]; ring)
  have hcost (s : ℝ) :
      (1 / 2 : ℝ) * ∫ z, |value2 (u + s • v) z - g z| ^ (2 : ℕ)
        ∂torusVolume n ℓ =
      (1 / 2 : ℝ) * ‖a + s • b‖ ^ (2 : ℕ) := by
    calc
      _ = (1 / 2 : ℝ) * ‖value2 (u + s • v) - g‖ ^ (2 : ℕ) := hL2norm s
      _ = _ := by rw [hvalue s]
  have hvalueDeriv : HasDerivAt (fun s : ℝ =>
      (1 / 2 : ℝ) * ∫ z, |value2 (u + s • v) z - g z| ^ (2 : ℕ)
        ∂torusVolume n ℓ) (inner ℝ a b) 0 :=
    hquad'.congr_of_eventuallyEq (Filter.Eventually.of_forall hcost)
  have hab : inner ℝ a b =
      ∫ z, (value2 u z - g z) * value2 v z ∂torusVolume n ℓ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (value2 u) g] with z hz
    rw [hz]
    simp only [Pi.sub_apply, Real.inner_apply]
    ring
  have hvalueDeriv' : HasDerivAt (fun s : ℝ =>
      (1 / 2 : ℝ) * ∫ z,
        |value2 (u + s • v) z - g z| ^ (2 : ℕ) ∂torusVolume n ℓ)
      (∫ z, (value2 u z - g z) * value2 v z ∂torusVolume n ℓ) 0 :=
    hvalueDeriv.congr_deriv hab
  have hgradCore := hasDerivAt_integral_gradient_energy_from_domination (p := p)
    (gradient u : FlatTorus n ℓ → HilbertVec n)
    (gradient v : FlatTorus n ℓ → HilbertVec n)
    (Lp.memLp (gradient u)) (Lp.memLp (gradient v))
  have hgradRep (s : ℝ) :
      (∫ z, ‖gradient (u + s • v) z‖ ^ p.val ∂torusVolume n ℓ) =
        ∫ z, ‖gradient u z + s • gradient v z‖ ^ p.val ∂torusVolume n ℓ := by
    have h : gradient (u + s • v) = gradient u + s • gradient v := by
      simp [gradient]
    rw [h]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (gradient u) (s • gradient v),
      Lp.coeFn_smul s (gradient v)] with z hz hs
    rw [hz, Pi.add_apply, hs, Pi.smul_apply]
  have hgradDeriv : HasDerivAt (fun s : ℝ => energy lam g (u + s • v) -
      (1 / 2 : ℝ) * ∫ z, |value2 (u + s • v) z - g z| ^ (2 : ℕ)
        ∂torusVolume n ℓ)
      (lam * (∫ z, inner ℝ (PParabolic.Equation.pFlux p (gradient u z))
        (gradient v z) ∂torusVolume n ℓ)) 0 := by
    have henergy (s : ℝ) :
        energy lam g (u + s • v) -
          (1 / 2 : ℝ) * ∫ z, |value2 (u + s • v) z - g z| ^ (2 : ℕ)
            ∂torusVolume n ℓ =
        lam * ∫ z, ‖gradient u z + s • gradient v z‖ ^ p.val / p.val
          ∂torusVolume n ℓ := by
      rw [energy]
      rw [hgradRep s]
      rw [integral_div]
      field_simp [p.pos.ne']
      ring
    have hscaled := hgradCore.const_mul lam
    exact hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall henergy)
  have hsum := hvalueDeriv'.add hgradDeriv
  have hsum' : HasDerivAt (fun s : ℝ => energy lam g (u + s • v))
      ((∫ z, (value2 u z - g z) * value2 v z ∂torusVolume n ℓ) +
        lam * (∫ z, inner ℝ (PParabolic.Equation.pFlux p (gradient u z))
          (gradient v z) ∂torusVolume n ℓ)) 0 := by
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp only [Pi.add_apply]
      ring)
  exact hsum'

/-- A minimizer satisfies the Euler equation in every periodic graph direction. -/
theorem torus_euler_of_minimizes {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    {lam : ℝ} {g : ValueL2 n ℓ} {u : Graph n ℓ p} (hu : Minimizes lam g u) :
    EulerHolds lam g u := by
  intro v
  have hmin : ∀ s : ℝ, energy lam g u ≤ energy lam g (u + s • v) := by
    intro s
    exact hu (u + s • v)
  let line : ℝ → Graph n ℓ p := fun s => u + s • v
  have hlocal : IsLocalMin (fun s : ℝ => energy lam g (line s)) 0 := by
    apply Filter.Eventually.of_forall
    intro s
    simpa [line] using hmin s
  have hderiv : HasDerivAt (fun s : ℝ => energy lam g (line s))
      ((∫ z, (value2 u z - g z) * value2 v z ∂torusVolume n ℓ) +
        lam * (∫ z, inner ℝ (PParabolic.Equation.pFlux p (gradient u z))
          (gradient v z) ∂torusVolume n ℓ)) 0 := by
    simpa [line] using hasDerivAt_graph_energy_variation lam g u v
  exact hlocal.hasDerivAt_eq_zero hderiv

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
