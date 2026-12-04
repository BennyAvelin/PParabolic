/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.LowerExponent
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.ShiftedFlux
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.DualExtraction
public import PParabolic.FunctionSpaces.TimeDependent.InitialTraceLimit
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness


/-! One strict common subsequence of the actual finite family: strong Lp(H)
and L2(H), weak original Lp(V), weak original Lpprime(V-star), weak physical
gradients and unaveraged shifted flux. This generic source compactness-lemma
application takes only its four explicit finite-chain budgets and rough Lp a. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal BigOperators
namespace Wiener.Replacement.Compactness
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Data and proved properties returned by the extractor. This is a result
type, never a premise replacing a source existence or compactness theorem. -/
structure _root_.PParabolic.Existence.Internal.Replacement.Compactness.CommonLimits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) (E : ℝ) where
  index : ℕ → ℕ
  strictMono : StrictMono index
  value : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  profile : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  derivative : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  flux : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
  gradient : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →ₗᵢ[ℝ]
    Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
  gradient_sections : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
    gradient v (x, t) = (v t).gradientLp x
  strong_affine : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.Compactness.affineH hp hbt (Nat.succ_pos (index j))
    (w (index j)) p.q) atTop (𝓝 value)
  strong_step : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.Compactness.stepH hp hbt (Nat.succ_pos (index j))
    (w (index j)) p.q) atTop (𝓝 value)
  value_bound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖value t‖ ≤ Real.sqrt E
  shared_class : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).compLpL p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) profile = value
  shared_values : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (profile t)) hp) = value t
  weak_profile : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
    Tendsto (fun j => L (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt (Nat.succ_pos (index j)) (w (index j)))) atTop (𝓝 (L profile))
  weak_derivative : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
    Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (Nat.succ_pos (index j))
      (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w (index j))))) atTop (𝓝 (L derivative))
  weak_gradient : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
    Tendsto (fun j => L (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (index j)) (w (index j))))
      atTop (𝓝 (L (gradient profile)))
  weak_flux : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
    Tendsto (fun j => L (PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a
      (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (index j)) (w (index j))))) atTop (𝓝 (L flux))
  memLp_two : MemLp (fun t => value t) 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  strong_affine_two : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.Compactness.affineH hp hbt (Nat.succ_pos (index j))
    (w (index j)) 2) atTop (𝓝 (memLp_two.toLp (fun t => value t)))
  strong_step_two : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.Compactness.stepH hp hbt (Nat.succ_pos (index j))
    (w (index j)) 2) atTop (𝓝 (memLp_two.toLp (fun t => value t)))

theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.nonempty_commonLimits
    (hp2 : 2 < p.val) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) (A B E J : ℝ)
    (hV : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ∑ k, ‖w j k‖ ^ p.val ≤ A)
    (hD : ∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
      (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B)
    (hH : ∀ j k, ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k‖ ^ 2 ≤ E)
    (hJ : ∀ j, (∑ k : Fin (j + 1), ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k.succ -
      PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k.castSucc‖ ^ 2) ≤ J) :
    Nonempty (PParabolic.Existence.Internal.Replacement.Compactness.CommonLimits hp hbt w a E) := by
  obtain ⟨φ, U, z, hφ, hhat, hbar, hbound, hclass, hshare, hz⟩ :=
    PParabolic.Existence.Internal.Replacement.Compactness.exists_strong_weak_limits hp hbt w A B E J hV hD hH hJ
  obtain ⟨d, ψ, hψ, hd⟩ := PParabolic.Existence.Internal.Replacement.Compactness.exists_stepDual_weak_subsequence hbt
    (fun j => φ j + 1) (fun j => Nat.succ_pos (φ j))
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb hp b T (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w (φ j)))) B
    (fun j => hD (φ j))
  let σ := φ ∘ ψ
  let R := A ^ p.val⁻¹
  obtain ⟨F, τ, hτ, hF⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTime_weak_subsequence hb b T p.dual
    (fun j => PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (σ j)) (w (σ j))))
    ⟨(‖a‖ + R) ^ (p.val - 1) + ‖a‖ ^ (p.val - 1), fun j =>
      PParabolic.Existence.Internal.Replacement.Compactness.norm_shiftedFluxClass_le a _ (PParabolic.Existence.Internal.Replacement.Compactness.norm_jointGradient_le hbt (Nat.succ_pos (σ j))
        (w (σ j)) (hV (σ j)))⟩
  let κ := σ ∘ τ
  have hκ : StrictMono κ := (hφ.comp hψ).comp hτ
  have hhatκ := (hhat.comp hψ.tendsto_atTop).comp hτ.tendsto_atTop
  have hbarκ := (hbar.comp hψ.tendsto_atTop).comp hτ.tendsto_atTop
  obtain ⟨G, hGsec, hGstep⟩ := PParabolic.Existence.Internal.Replacement.Compactness.exists_gradient_map
    (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := T)
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = 2 := by norm_num [two, PParabolic.Exponent.q]
  obtain ⟨hU2, hhat2, hh2⟩ := PParabolic.Existence.Internal.Replacement.Compactness.tendsto_lower_exponent p two hp2.le
    (fun j t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos (κ j)) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w (κ j))) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (fun j => PParabolic.Existence.Internal.Evolution.memLp_affineProfile hbt (Nat.succ_pos (κ j)) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w (κ j))) p.q)
    U hhatκ
  obtain ⟨hU2bar, hbar2, hb2⟩ := PParabolic.Existence.Internal.Replacement.Compactness.tendsto_lower_exponent p two hp2.le
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (κ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w (κ j) k)) hp)))
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos (κ j))
      (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w (κ j) k)) hp)) p.q) U hbarκ
  obtain ⟨hUtwo, _, hhtwo⟩ := PParabolic.Existence.Internal.Replacement.Compactness.reindex_toLp_tendsto htwo
    (fun j t => PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hbt (Nat.succ_pos (κ j)) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w (κ j))) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (fun t => U t) hU2 hhat2 hh2
  obtain ⟨_, _, hbtwo⟩ := PParabolic.Existence.Internal.Replacement.Compactness.reindex_toLp_tendsto htwo
    (fun j => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos (κ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w (κ j) k)) hp)))
    (fun t => U t) hU2bar hbar2 hb2
  refine ⟨{
    index := κ, strictMono := hκ, value := U, profile := z, derivative := d, flux := F,
    gradient := G, gradient_sections := hGsec,
    strong_affine := hhatκ, strong_step := hbarκ, value_bound := hbound,
    shared_class := hclass, shared_values := hshare,
    weak_profile := fun L => (hz L).comp (hψ.comp hτ).tendsto_atTop,
    weak_derivative := fun L => (hd L).comp hτ.tendsto_atTop,
    weak_gradient := ?_, weak_flux := hF,
    memLp_two := hUtwo, strong_affine_two := hhtwo, strong_step_two := hbtwo }⟩
  intro L
  have h := (hz (L.comp G.toContinuousLinearMap)).comp (hψ.comp hτ).tendsto_atTop
  change Tendsto (fun j => L (G (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt (Nat.succ_pos (κ j)) (w (κ j)))))
    atTop (𝓝 (L (G z))) at h
  simpa only [hGstep] using h

end Wiener.Replacement.Compactness
