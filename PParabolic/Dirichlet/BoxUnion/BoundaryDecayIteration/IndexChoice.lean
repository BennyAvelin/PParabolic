/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
open Classical

/-- Choose one source index and shifted top time; every sufficiently small symmetric
cylinder lies in the corresponding iteration cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_choose_index {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.Space n)
    (t₀ R eta sigma c rho₀ H₀ ε : ℝ)
    (hR : 0 < R) (heta : 0 < eta) (heta1 : eta < 1)
    (hsigma : 0 < sigma) (hc : 0 < c) (hrho : 0 < rho₀)
    (hH₀ : 0 < H₀) (hε : 0 < ε)
    (hTend : Tendsto (fun j : ℕ =>
      c*((((1-eta)^j)*H₀)^(2-p.val))*((sigma^j*rho₀)^p.val))
      atTop (𝓝 0)) :
    let Tj : ℕ → ℝ := fun j =>
      c*((((1-eta)^j)*H₀)^(2-p.val))*((sigma^j*rho₀)^p.val)
    ∃ j : ℕ, (1-eta)^j*H₀ < ε ∧ 0 < Tj j ∧ Tj j/2 < R/4 ∧
      let τ : ℝ := t₀+Tj j/2
      τ ∈ Ioo (t₀-R/4) (t₀+R/4) ∧
      Ioo (τ-2*Tj j) τ = Ioo (t₀-3*Tj j/2) (t₀+Tj j/2) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r) ⊆
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ := by
  let Tj : ℕ → ℝ := fun j =>
    c*((((1-eta)^j)*H₀)^(2-p.val))*((sigma^j*rho₀)^p.val)
  have hq : 0 < 1-eta := by linarith
  have hq1 : 1-eta < 1 := by linarith
  have hHlim : Tendsto (fun j : ℕ => (1-eta)^j*H₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const H₀
  have hsmallH : ∀ᶠ j : ℕ in atTop, (1-eta)^j*H₀ < ε :=
    hHlim.eventually (Iio_mem_nhds hε)
  have hsmallT : ∀ᶠ j : ℕ in atTop, Tj j < R/2 :=
    hTend.eventually (Iio_mem_nhds (by linarith : (0:ℝ) < R/2))
  obtain ⟨j,hjH,hjT⟩ := (hsmallH.and hsmallT).exists
  have hTpos : 0 < Tj j := by
    dsimp [Tj]
    exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos (mul_pos (pow_pos hq j) hH₀) _))
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hsigma j) hrho) _)
  have hTsmall : Tj j/2 < R/4 := by linarith
  let τ : ℝ := t₀+Tj j/2
  have htau : τ ∈ Ioo (t₀-R/4) (t₀+R/4) := by
    dsimp [τ]
    constructor <;> linarith
  have hinterval : Ioo (τ-2*Tj j) τ = Ioo (t₀-3*Tj j/2) (t₀+Tj j/2) := by
    dsimp [τ]
    have heq : t₀+Tj j/2-2*Tj j = t₀-3*Tj j/2 := by ring
    rw [heq]
  let δ : ℝ := min (16*(sigma^j*rho₀)) (Tj j/2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨j,hjH,hTpos,hTsmall,htau,hinterval,δ,hδ,?_⟩
  intro r _hr hrd
  have hsp : r ≤ 16*(sigma^j*rho₀) :=
    le_of_lt (lt_of_lt_of_le hrd (min_le_left _ _))
  have htm : r ≤ Tj j/2 := le_of_lt (lt_of_lt_of_le hrd (min_le_right _ _))
  rintro ⟨y,t⟩ ⟨hy,ht⟩
  refine ⟨?_,?_⟩
  · apply (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x y (16*(sigma^j*rho₀))).2
    intro i
    exact lt_of_lt_of_le ((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x y r).1 hy i) hsp
  · dsimp [τ]
    constructor <;> linarith [ht.1,ht.2,htm]
end Wiener.Resolutivity.Dirichlet
