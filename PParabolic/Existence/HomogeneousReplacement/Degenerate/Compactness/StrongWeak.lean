/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.FiniteProfiles
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTimeCompactness
public import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
public import PParabolic.Existence.Rothe.Variational.EulerProductProfiles
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness


/-! Actual common strong H and weak V limits from the three finite-chain
budgets of the source compactness lemma. No equation, limiting profile,
translation modulus, or compactness assumption is an input. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace Wiener.Replacement.Compactness
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The actual step V class. -/
def _root_.PParabolic.Existence.Internal.Replacement.Compactness.stepV (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK w p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w)

/-- The actual step H class, with precisely the same positive knots. -/
def _root_.PParabolic.Existence.Internal.Replacement.Compactness.stepH (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (r : ℝ≥0∞) : Lp (PParabolic.FunctionSpaces.ValueLp D) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp)) r).toLp
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp)))

/-- The actual affine H class on the original open interval. -/
def _root_.PParabolic.Existence.Internal.Replacement.Compactness.affineH (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (r : ℝ≥0∞) : Lp (PParabolic.FunctionSpaces.ValueLp D) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w) r).toLp
    (fun t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt hK (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp w) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))

/-- Inclusion of the original V class gives the original H step class. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.map_stepV (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {K : ℕ} (hK : 0 < K) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w) = PParabolic.Existence.Internal.Replacement.Compactness.stepH hp hbt hK w p.q := by
  apply Lp.ext
  filter_upwards [(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).coeFn_compLpL
    (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt hK w), (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK w p.q).coeFn_toLp,
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp)) p.q).coeFn_toLp]
    with t h1 h2 h3
  rw [h1]
  change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp)
    (((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK w p.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK w)) t) =
    ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp)) p.q).toLp
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) hp)))) t
  rw [h2, h3]
  rfl

/-- Strong time compactness and original V weak compactness yield one strict
common subsequence and one shared profile. All budgets concern the actual
finite arrays, before any subsequence or limit is selected. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.exists_strong_weak_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (A B E J : ℝ)
    (hV : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ∑ k, ‖w j k‖ ^ p.val ≤ A)
    (hD : ∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
      (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B)
    (hH : ∀ j k, ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k‖ ^ 2 ≤ E)
    (hJ : ∀ j, (∑ k : Fin (j + 1), ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k.succ -
      PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k.castSucc‖ ^ 2) ≤ J) :
    ∃ (σ : ℕ → ℕ) (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      StrictMono σ ∧
      Tendsto (fun j => PParabolic.Existence.Internal.Replacement.Compactness.affineH hp hbt (Nat.succ_pos (σ j)) (w (σ j)) p.q) atTop (𝓝 U) ∧
      Tendsto (fun j => PParabolic.Existence.Internal.Replacement.Compactness.stepH hp hbt (Nat.succ_pos (σ j)) (w (σ j)) p.q) atTop (𝓝 U) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ Real.sqrt E) ∧
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) z = U ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) = U t) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
        Tendsto (fun j => L (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt (Nat.succ_pos (σ j)) (w (σ j)))) atTop (𝓝 (L z))) := by
  let Vhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) =>
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  let Hhat := fun j (t : PParabolic.FunctionSpaces.Evolution.Time b T) =>
    PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hm (j : ℕ) : AEStronglyMeasurable (Hhat j) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) p.q).aestronglyMeasurable
  have hbound (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖Hhat j t‖ ≤ Real.sqrt E :=
    PParabolic.FunctionSpaces.Internal.Evolution.norm_affineProfile_le hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j))
      (fun k => Real.le_sqrt_of_sq_le (hH j k)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hshare (j : ℕ) :
      (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp (Vhat j t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        Hhat j := by
    apply Eventually.of_forall
    intro t
    exact PParabolic.FunctionSpaces.Internal.Evolution.map_affineProfile (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp) hbt
      (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots (w j)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  have hc := PParabolic.FunctionSpaces.DirichletSpace.totallyBounded_range_timeLp hp hbt Vhat
    (fun j => PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.zeroKnots (w j)) p.q)
    ((2 : ℝ) ^ (p.val - 1) * (2 * A))
    (fun j => PParabolic.Existence.Internal.Replacement.Compactness.affine_V_budget hbt (Nat.succ_pos j) (w j) (hV j))
    Hhat hm hbound hshare (PParabolic.Existence.Internal.Replacement.Compactness.translation_modulus hp hbt w A B hV hD)
  obtain ⟨U, _, φ, hφ, hlim⟩ :=
    hc.closure.isCompact_of_isClosed isClosed_closure |>.tendsto_subseq
      (fun j => subset_closure (mem_range_self j))
  have hhat : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.Compactness.affineH hp hbt (Nat.succ_pos (φ j)) (w (φ j)) p.q)
      atTop (𝓝 U) := hlim
  have hgap : Tendsto (fun j => dist
      (PParabolic.Existence.Internal.Replacement.Compactness.affineH hp hbt (Nat.succ_pos j) (w j) p.q)
      (PParabolic.Existence.Internal.Replacement.Compactness.stepH hp hbt (Nat.succ_pos j) (w j) p.q)) atTop (𝓝 0) := by
    have hfin (j : ℕ) := (PParabolic.Existence.Internal.Evolution.memLp_affineProfile_sub_step hbt (Nat.succ_pos j)
      (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) p.q).eLpNorm_ne_top
    have hr := (ENNReal.tendsto_toReal_zero_iff hfin).mpr
      (PParabolic.Existence.Internal.Replacement.Compactness.affine_step_gap hp hbt w E J hH hJ p.val p.one_lt.le)
    convert hr using 1
    ext j
    rw [dist_eq_norm, PParabolic.Existence.Internal.Replacement.Compactness.affineH, PParabolic.Existence.Internal.Replacement.Compactness.stepH, ← MemLp.toLp_sub, Lp.norm_toLp]
    rfl
  have hbar := hhat.congr_dist (hgap.comp hφ.tendsto_atTop)
  have hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ Real.sqrt E :=
    PParabolic.FunctionSpaces.Internal.Evolution.ae_norm_le_of_tendsto_timeLp p (fun j => Hhat (φ j))
      (fun j => hm (φ j)) (fun j => hbound (φ j)) U hlim
  have hVbar (j : ℕ) : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos j) (w j) t‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ A := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    exact hV j
  obtain ⟨z, ψ, hψ, hz⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_timeDirichlet_weak_subsequence_of_integral_bound b T
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (φ j)) (w (φ j)))
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (φ j)) (w (φ j)) p.q)
    ⟨A, fun j => hVbar (φ j)⟩
  let σ := φ ∘ ψ
  have hbarσ := hbar.comp hψ.tendsto_atTop
  let JL := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp).compLpL
    p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  have hJz : JL z = U := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    have hw := hz (L.comp JL)
    have hs := (L.continuous.tendsto U).comp hbarσ
    change Tendsto (fun j => L (JL (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt (Nat.succ_pos (σ j)) (w (σ j)))))
      atTop (𝓝 (L (JL z))) at hw
    simp only [JL, PParabolic.Existence.Internal.Replacement.Compactness.map_stepV] at hw
    exact tendsto_nhds_unique hw hs
  refine ⟨σ, U, z, hφ.comp hψ, hhat.comp hψ.tendsto_atTop, hbarσ, hU, hJz, ?_, hz⟩
  have h := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).coeFn_compLpL z
  rw [hJz] at h
  exact h.symm

end Wiener.Replacement.Compactness
