/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Elliptic.Equation.Structure
public import PParabolic.Coefficient.Resolutivity.Envelope
import PParabolic.Coefficient.Resolutivity.Compactness

/-! Interior limit equations for the corrections in `eq:r-H-local` and `eq:r-w-equations`. -/

public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

/-- Apply `lem:r-local` to a correction sequence with a fixed background and source. -/
private theorem correction_limit_equation {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (Q : Set (Space n × ℝ)) (hQ : IsOpen Q) (Θ : PerronDomain n) (hsub : Θ.carrier ⊆ Q)
    (a : Space n × ℝ → HilbertVec n) (ha : MemLp a p.q (volume.restrict Q))
    (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict Q))
    (u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n)
    (v : Space n × ℝ → ℝ)
    (hu : ∀ j, Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (u j) (G j))
    (hmem : MemLp v p.q (volume.restrict Q) ∧ MemLp v 2 (volume.restrict Q) ∧
      ∀ j, MemLp (u j) p.q (volume.restrict Q) ∧ MemLp (u j) 2 (volume.restrict Q))
    (hp : Tendsto (fun j : ℕ => eLpNorm (u j - v) p.q (volume.restrict Q)) atTop (𝓝 0))
    (h₂ : Tendsto (fun j : ℕ => eLpNorm (u j - v) 2 (volume.restrict Q)) atTop (𝓝 0))
    (hbound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict Q) ≤ C)
    (heq : ∀ (V : Set (Space n × ℝ)), IsOpen V → IsCompact (closure V) →
      closure V ⊆ Θ.carrier → ∀ᶠ j in atTop,
        Coefficient.IsWeakSolutionWith p (shiftedField A a) V (u j) (G j) q) :
    Coefficient.IsWeakSolution p (shiftedField A a) Θ.carrier v q := by
  obtain ⟨C, hC, hG⟩ := hbound
  have hnorm (j : ℕ) : MemLp (G j) p.q (volume.restrict Q) ∧
      lpNorm (G j) p.q (volume.restrict Q) ≤ C.toReal := by
    have hmeas : AEStronglyMeasurable (G j) (volume.restrict Q) := (hu j).2.1
    refine ⟨⟨hmeas, (hG j).trans_lt hC⟩, ?_⟩
    rw [← toReal_eLpNorm hmeas]
    exact ENNReal.toReal_mono hC.ne (hG j)
  obtain ⟨J, hJ, _⟩ := shifted_local_gradient_compactness hn p ν Λ A Q Θ.carrier
    hQ Θ.isOpen hsub a ha q hq u G v hu
    ⟨hmem.1, fun j => (hmem.2.2 j).1, hp⟩ ⟨hmem.2.1, fun j => (hmem.2.2 j).2, h₂⟩
    C.toReal hnorm (fun D b c hD _ hc hfit =>
      eventually_atTop.mp (heq (spaceTimeCylinder D b c) (hD.prod isOpen_Ioo) hc hfit))
  exact ⟨J, hJ⟩

/-- The positive correction limit solves `eq:r-H-local` with constant source. -/
theorem _root_.PParabolic.Coefficient.Internal.positive_correction_limit_equation
    {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (Q : Set (Space n × ℝ)) (hQ : IsOpen Q) (Θ : PerronDomain n) (hsub : Θ.carrier ⊆ Q)
    (u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n)
    (v : Space n × ℝ → ℝ) (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict Q)) (h : ℝ)
    (hu : ∀ j, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (u j) (G j))
    (hmem : MemLp v p.q (volume.restrict Q) ∧ MemLp v 2 (volume.restrict Q) ∧
      ∀ j, MemLp (u j) p.q (volume.restrict Q) ∧ MemLp (u j) 2 (volume.restrict Q))
    (hstrong : Tendsto (fun j : ℕ => eLpNorm (u j - v) p.q (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ => eLpNorm (u j - v) 2 (volume.restrict Q)) atTop (𝓝 0))
    (hbound : (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm (G j) p.q (volume.restrict Q) ≤ C))
    (heq : ∀ (V : Set (Space n × ℝ)), IsOpen V → IsCompact (closure V) →
      closure V ⊆ Θ.carrier → ∀ᶠ j in atTop,
        PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A (a)) V (u j) (G j)
          (fun _ => h)) :
    PParabolic.Coefficient.IsWeakSolution p (shiftedField A a) Θ.carrier v (fun _ => h) :=
  correction_limit_equation hn p ν Λ A Q hQ Θ hsub a ha (fun _ => h) (memLp_top_const h)
    u G v hu hmem hstrong.1 hstrong.2 hbound heq

/-- The negative correction limits solve the two fixed-background equations in `eq:r-w-equations`. -/
theorem _root_.PParabolic.Coefficient.Internal.negative_correction_limit_equations
    {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (Q : Set (Space n × ℝ)) (hQ : IsOpen Q) (Θ : PerronDomain n) (hsub : Θ.carrier ⊆ Q)
    (b : ℕ → Space n × ℝ → HilbertVec n) (a : Space n × ℝ → HilbertVec n)
    (hb : ∀ i, MemLp (b i) p.q (volume.restrict Q)) (ha : MemLp a p.q (volume.restrict Q))
    (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict Q))
    (u : ℕ → ℕ → Space n × ℝ → ℝ) (G : ℕ → ℕ → Space n × ℝ → HilbertVec n)
    (v : ℕ → Space n × ℝ → ℝ) (w : ℕ → Space n × ℝ → ℝ)
    (Gw : ℕ → Space n × ℝ → HilbertVec n) (wLimit : Space n × ℝ → ℝ)
    (hu : ∀ i j, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (u i j) (G i j))
    (hwE : ∀ j, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (w j) (Gw j))
    (hmem : (∀ i, MemLp (v i) p.q (volume.restrict Q) ∧ MemLp (v i) 2 (volume.restrict Q) ∧
      ∀ j, MemLp (u i j) p.q (volume.restrict Q) ∧ MemLp (u i j) 2 (volume.restrict Q)) ∧
      MemLp wLimit p.q (volume.restrict Q) ∧ MemLp wLimit 2 (volume.restrict Q) ∧
      ∀ j, MemLp (w j) p.q (volume.restrict Q) ∧ MemLp (w j) 2 (volume.restrict Q))
    (hV : ∀ i : ℕ,
      Tendsto (fun j : ℕ => eLpNorm ((u i) j - (v i)) p.q (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ => eLpNorm ((u i) j - (v i)) 2 (volume.restrict Q)) atTop (𝓝 0) ∧
      (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm ((G i) j) p.q (volume.restrict Q) ≤ C) ∧
      (∀ (V : Set (Space n × ℝ)), IsOpen V → IsCompact (closure V) →
        closure V ⊆ Θ.carrier → ∀ᶠ j in atTop,
          PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A (b i)) V ((u i) j) ((G i) j) q))
    (hW : Tendsto (fun j : ℕ => eLpNorm (w j - wLimit) p.q (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ => eLpNorm (w j - wLimit) 2 (volume.restrict Q)) atTop (𝓝 0) ∧
      (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j, eLpNorm (Gw j) p.q (volume.restrict Q) ≤ C) ∧
      (∀ (V : Set (Space n × ℝ)), IsOpen V → IsCompact (closure V) →
        closure V ⊆ Θ.carrier → ∀ᶠ j in atTop,
          PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A (a)) V (w j) (Gw j) q)) :
    (∀ i, PParabolic.Coefficient.IsWeakSolution p (shiftedField A (b i)) Θ.carrier (v i) q) ∧
      PParabolic.Coefficient.IsWeakSolution p (shiftedField A a) Θ.carrier wLimit q := by
  constructor
  · intro i
    obtain ⟨hp, h₂, hbound, heq⟩ := hV i
    exact correction_limit_equation hn p ν Λ A Q hQ Θ hsub (b i) (hb i) q hq
      (u i) (G i) (v i) (hu i) (hmem.1 i) hp h₂ hbound heq
  · obtain ⟨hp, h₂, hbound, heq⟩ := hW
    exact correction_limit_equation hn p ν Λ A Q hQ Θ hsub a ha q hq
      w Gw wLimit hwE hmem.2 hp h₂ hbound heq

end PParabolic.Coefficient.Internal
