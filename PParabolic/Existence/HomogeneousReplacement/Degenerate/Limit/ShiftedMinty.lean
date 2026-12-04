/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedLp
public import PParabolic.Equation.Operator.MintyIdentification
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Shifted Minty passage from intermediate weak-limit data. The flux sequence
is arbitrary: in particular it is never silently replaced by `pFluxLp G_j`.
The all-test discrete inequality is an explicit premise. The unaveraged shifted
flux has the same weak limit as its cell average, but cell averaging alone does
not produce this inequality for arbitrary tests. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.Replacement

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}

/-- Conjugate Lp class of the literal shifted flux, with the shift inside A. -/
@[expose] noncomputable def _root_.PParabolic.Existence.Internal.Replacement.shiftedFluxLp (p : PParabolic.Exponent)
    (a eta : Lp (PParabolic.HilbertVec n) p.q μ) : Lp (PParabolic.HilbertVec n) p.dual.q μ :=
  PParabolic.Equation.Internal.pFluxLp p (a + eta) - PParabolic.Equation.Internal.pFluxLp p a

theorem _root_.PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp (p : PParabolic.Exponent) (a eta : Lp (PParabolic.HilbertVec n) p.q μ) :
    PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a eta =ᵐ[μ] fun x => PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (eta x) := by
  filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (a + eta)) (PParabolic.Equation.Internal.pFluxLp p a),
    PParabolic.Equation.Internal.coeFn_pFluxLp p (a + eta), PParabolic.Equation.Internal.coeFn_pFluxLp p a, Lp.coeFn_add a eta]
    with x hsub hsum ha hadd
  change (PParabolic.Equation.Internal.pFluxLp p (a + eta) - PParabolic.Equation.Internal.pFluxLp p a) x = _
  simp only [hsub, Pi.sub_apply, hsum, ha, hadd, Pi.add_apply, PParabolic.Equation.Internal.Replacement.shiftedFlux]

/-- Every original Lp test is admissible; all four terms are integrable. -/
private theorem integrable_shifted_minty (p : PParabolic.Exponent)
    (a G eta : Lp (PParabolic.HilbertVec n) p.q μ) (F : Lp (PParabolic.HilbertVec n) p.dual.q μ) :
    Integrable (fun x => inner ℝ (F x - PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (eta x))
      (G x - eta x)) μ :=
  PParabolic.Analysis.Internal.integrable_dual_inner p
    ((Lp.memLp F).sub (PParabolic.Equation.Internal.Replacement.memLp_shiftedFlux p (Lp.memLp a) (Lp.memLp eta)))
    ((Lp.memLp G).sub (Lp.memLp eta))

/-- Paired directional continuity for every Lp direction and test, obtained
from the original Lp fields without regularity or boundedness of the shift. -/
private theorem tendsto_integral_shiftedFlux_add_smul (p : PParabolic.Exponent)
    {a g v z : α → PParabolic.HilbertVec n} (ha : MemLp a p.q μ) (hg : MemLp g p.q μ)
    (hv : MemLp v p.q μ) (hz : MemLp z p.q μ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hbound : ∀ k, ‖t k‖ ≤ 1) :
    Tendsto (fun k => ∫ x, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (g x + t k • v x))
      (z x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (g x)) (z x) ∂μ)) := by
  have h := (PParabolic.Equation.Internal.tendsto_integral_pFlux_add_smul p (ha.add hg) hv hz ht hbound).sub_const
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (z x) ∂μ)
  have heq (s : ℝ) :
      (∫ x, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (g x + s • v x)) (z x) ∂μ) =
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((a + g) x + s • v x)) (z x) ∂μ) -
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (z x) ∂μ) := by
    simp only [PParabolic.Equation.Internal.Replacement.shiftedFlux, inner_sub_left, Pi.add_apply, ← add_assoc]
    exact integral_sub (PParabolic.Equation.Internal.integrable_pFlux_inner p ((ha.add hg).add (hv.const_smul s)) hz)
      (PParabolic.Equation.Internal.integrable_pFlux_inner p ha hz)
  have hzero := heq 0
  simp only [zero_smul, add_zero] at hzero
  rw [hzero]
  simp_rw [heq]
  exact h

/-- Exact passage between representatives and the original continuous pairing. -/
private theorem shifted_minty_pairing (p : PParabolic.Exponent)
    (a G eta : Lp (PParabolic.HilbertVec n) p.q μ) (F : Lp (PParabolic.HilbertVec n) p.dual.q μ) :
    (∫ x, inner ℝ (F x - PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (eta x)) (G x - eta x) ∂μ) =
      PParabolic.Analysis.Internal.fluxLpPairing p (F - PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a eta) (G - eta) := by
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub F (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a eta), Lp.coeFn_sub G eta,
    PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp p a eta] with x hF hG hB
  simp only [hF, hG, Pi.sub_apply, hB]

/-- Weak convergence uses all original continuous dual tests. The diagonal
bound uses eventual epsilon and the discrete inequality uses every original
Lp test against the unaveraged `B(a,eta)`. Neither is a limiting inequality. -/
private theorem shifted_minty_variational_inequality (p : PParabolic.Exponent)
    (a : Lp (PParabolic.HilbertVec n) p.q μ)
    (Gseq : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
    (Fseq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (G : Lp (PParabolic.HilbertVec n) p.q μ) (Xi : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hG : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun j => L (Gseq j)) atTop (𝓝 (L G)))
    (hF : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (Fseq j)) atTop (𝓝 (L Xi)))
    (hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop,
      (∫ x, inner ℝ (Fseq j x) (Gseq j x) ∂μ) ≤
        (∫ x, inner ℝ (Xi x) (G x) ∂μ) + eps)
    (hmono : ∀ j (eta : Lp (PParabolic.HilbertVec n) p.q μ),
      0 ≤ ∫ x, inner ℝ (Fseq j x - PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (eta x))
        (Gseq j x - eta x) ∂μ)
    (eta : Lp (PParabolic.HilbertVec n) p.q μ) :
    0 ≤ ∫ x, inner ℝ (Xi x - PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (eta x)) (G x - eta x) ∂μ := by
  let P := PParabolic.Analysis.Internal.fluxLpPairing (μ := μ) (n := n) p
  let B := PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a eta
  have hcross := ((hF (P.flip eta)).add (hG (P B))).sub
    (tendsto_const_nhds (x := P B eta))
  have hle (eps : ℝ) (heps : 0 < eps) :
      P Xi eta + P B G - P B eta ≤ P Xi G + eps := by
    apply le_of_tendsto hcross
    filter_upwards [hdiag eps heps] with j hj
    have hm := hmono j eta
    rw [shifted_minty_pairing] at hm
    have hd : P (Fseq j) (Gseq j) ≤ P Xi G + eps := by
      simpa only [P, PParabolic.Analysis.Internal.fluxLpPairing_apply] using hj
    change 0 ≤ P (Fseq j - B) (Gseq j - eta) at hm
    simp only [map_sub, sub_apply] at hm
    change P (Fseq j) eta + P B (Gseq j) - P B eta ≤ P Xi G + eps
    linarith only [hm, hd]
  rw [shifted_minty_pairing]
  change 0 ≤ P (Xi - B) (G - eta)
  simp only [map_sub, sub_apply]
  have h := le_of_forall_pos_le_add hle
  linarith only [h]

/-- Translation to ordinary Minty retains arbitrary rough `a` in Lp. The
ordinary identification theorem supplies all directional tests, paired flux
continuity and radial duality internally from these original Lp data. -/
private theorem eq_shiftedFlux_ae_of_minty (p : PParabolic.Exponent)
    (a G : Lp (PParabolic.HilbertVec n) p.q μ) (Xi : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hvi : ∀ eta : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (Xi x - PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (eta x)) (G x - eta x) ∂μ) :
    Xi =ᵐ[μ] fun x => PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (G x) := by
  have hordinary : ∀ w : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ ((Xi + PParabolic.Equation.Internal.pFluxLp p a) x - PParabolic.Equation.pFlux p (w x))
        ((a + G) x - w x) ∂μ := by
    intro w
    have h := hvi (w - a)
    convert h using 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add Xi (PParabolic.Equation.Internal.pFluxLp p a), PParabolic.Equation.Internal.coeFn_pFluxLp p a,
      Lp.coeFn_add a G, Lp.coeFn_sub w a] with x hXi ha hG hw
    simp only [hXi, ha, hG, hw, Pi.add_apply, Pi.sub_apply, PParabolic.Equation.Internal.Replacement.shiftedFlux]
    have harg : a x + (w x - a x) = w x := by abel
    rw [harg]
    congr 1 <;> abel
  have h := PParabolic.Equation.Internal.eq_pFlux_ae_of_minty p (a + G) (Xi + PParabolic.Equation.Internal.pFluxLp p a) hordinary
  filter_upwards [h, Lp.coeFn_add Xi (PParabolic.Equation.Internal.pFluxLp p a), PParabolic.Equation.Internal.coeFn_pFluxLp p a,
    Lp.coeFn_add a G] with x hx hXi ha hG
  rw [hXi, Pi.add_apply, ha, hG, Pi.add_apply] at hx
  exact (eq_sub_iff_add_eq).mpr hx

/-- Full shifted weak-limit theorem. It derives the limiting variational
inequality, then identifies Xi AE. It constructs neither subsequences nor the
diagonal energy estimate, which are independent evolution obligations. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.shifted_minty_identification (p : PParabolic.Exponent)
    (a : Lp (PParabolic.HilbertVec n) p.q μ)
    (Gseq : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
    (Fseq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (G : Lp (PParabolic.HilbertVec n) p.q μ) (Xi : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hG : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun j => L (Gseq j)) atTop (𝓝 (L G)))
    (hF : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (Fseq j)) atTop (𝓝 (L Xi)))
    (hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop,
      (∫ x, inner ℝ (Fseq j x) (Gseq j x) ∂μ) ≤
        (∫ x, inner ℝ (Xi x) (G x) ∂μ) + eps)
    (hmono : ∀ j (eta : Lp (PParabolic.HilbertVec n) p.q μ),
      0 ≤ ∫ x, inner ℝ (Fseq j x - PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (eta x))
        (Gseq j x - eta x) ∂μ) :
    (∀ eta : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (Xi x - PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (eta x)) (G x - eta x) ∂μ) ∧
      Xi =ᵐ[μ] fun x => PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (G x) := by
  have hvi := Wiener.Replacement.shifted_minty_variational_inequality p a Gseq Fseq G Xi hG hF hdiag hmono
  exact ⟨hvi, Wiener.Replacement.eq_shiftedFlux_ae_of_minty p a G Xi hvi⟩

/-- The source discrete inequality is produced by pointwise monotonicity
before averaging, for every original Lp test, with no time regularity of a. -/
private theorem shifted_minty_monotonicity (p : PParabolic.Exponent)
    (a G eta : Lp (PParabolic.HilbertVec n) p.q μ) :
    0 ≤ ∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a G x - PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (eta x))
      (G x - eta x) ∂μ := by
  apply integral_nonneg_of_ae
  filter_upwards [PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp p a G] with x hx
  rw [hx]
  exact PParabolic.Equation.Internal.Replacement.shiftedFlux_monotone p _ _ _

/-- Source-faithful consumer: the unaveraged nonlinear flux has the weak limit
shared with its cell average. Only weak convergence and the diagonal estimate
remain inputs here; the all-test monotonicity inequality is proved internally. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.shifted_minty_identification_unaveraged (p : PParabolic.Exponent)
    (a : Lp (PParabolic.HilbertVec n) p.q μ) (Gseq : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
    (G : Lp (PParabolic.HilbertVec n) p.q μ) (Xi : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hG : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun j => L (Gseq j)) atTop (𝓝 (L G)))
    (hF : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun j => L (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (Gseq j))) atTop (𝓝 (L Xi)))
    (hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop,
      (∫ x, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (Gseq j x)) (Gseq j x) ∂μ) ≤
        (∫ x, inner ℝ (Xi x) (G x) ∂μ) + eps) :
    (∀ eta : Lp (PParabolic.HilbertVec n) p.q μ,
      0 ≤ ∫ x, inner ℝ (Xi x - PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (eta x)) (G x - eta x) ∂μ) ∧
      Xi =ᵐ[μ] fun x => PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (G x) := by
  apply PParabolic.Existence.Internal.Replacement.shifted_minty_identification p a Gseq (fun j => PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (Gseq j))
    G Xi hG hF
  · intro eps heps
    filter_upwards [hdiag eps heps] with j hj
    have he : (∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (Gseq j) x) (Gseq j x) ∂μ) =
        ∫ x, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (Gseq j x)) (Gseq j x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp p a (Gseq j)] with x hx
      rw [hx]
    rw [he]
    exact hj
  · exact fun j eta => Wiener.Replacement.shifted_minty_monotonicity p a (Gseq j) eta

end Wiener.Replacement
