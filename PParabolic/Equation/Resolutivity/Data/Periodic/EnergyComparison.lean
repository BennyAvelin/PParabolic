/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.SlabRepresentative

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

/-- The minimizing slice is close in squared physical-torus norm to its datum. -/
theorem torus_resolvent_slab_L2 {n : ℕ} {ℓ T lam M Lx Lt : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (hlam : 0 < lam) {G : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ}
    (S : ResolventSlab p T lam G M Lx Lt) (t : Icc (0 : ℝ) T) :
    (∫ z, |S.rep (z,t) - G (z,t)| ^ (2 : ℕ) ∂torusVolume n ℓ) ≤
      (2 * lam / p.val) *
        (∫ z, ‖periodicGradient ℓ (fun w => G (w,t)) z‖ ^ p.val ∂torusVolume n ℓ) := by
  let u := S.graphAt t
  let d := S.dataAt t
  have hmin := S.minimizes t d
  have henergy :
      (1 / 2 : ℝ) * (∫ z, |value2 u z - value2 d z| ^ (2 : ℕ) ∂torusVolume n ℓ) +
          (lam / p.val) * (∫ z, ‖gradient u z‖ ^ p.val ∂torusVolume n ℓ) ≤
        (lam / p.val) * (∫ z, ‖gradient d z‖ ^ p.val ∂torusVolume n ℓ) := by
    simpa [energy, u, d] using hmin
  have hcoef : 0 ≤ lam / p.val := div_nonneg hlam.le p.pos.le
  have hgradU : 0 ≤ ∫ z, ‖gradient u z‖ ^ p.val ∂torusVolume n ℓ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => by positivity)
  have hquad :
      0 ≤ ∫ z, |value2 u z - value2 d z| ^ (2 : ℕ) ∂torusVolume n ℓ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => by positivity)
  have hvalueAE : (fun z => value2 u z - value2 d z) =ᵐ[torusVolume n ℓ]
      (fun z => S.rep (z,t) - G (z,t)) := by
    filter_upwards [S.rep_value t, S.data_value t] with z hu hd
    rw [hu, hd]
  have hvalueInt :
      (∫ z, |S.rep (z,t) - G (z,t)| ^ (2 : ℕ) ∂torusVolume n ℓ) =
        ∫ z, |value2 u z - value2 d z| ^ (2 : ℕ) ∂torusVolume n ℓ := by
    apply integral_congr_ae
    filter_upwards [hvalueAE] with z hz
    rw [← hz]
  have hgradAE : (fun z => gradient d z) =ᵐ[torusVolume n ℓ]
      (fun z => periodicGradient ℓ (fun w => G (w,t)) z) := by
    simpa [d] using S.data_gradient t
  have hgradInt :
      (∫ z, ‖gradient d z‖ ^ p.val ∂torusVolume n ℓ) =
        ∫ z, ‖periodicGradient ℓ (fun w => G (w,t)) z‖ ^ p.val ∂torusVolume n ℓ := by
    apply integral_congr_ae
    filter_upwards [hgradAE] with z hz
    rw [hz]
  rw [hgradInt] at henergy
  rw [hvalueInt]
  have hfactor : 2 * lam / p.val = 2 * (lam / p.val) := by ring
  rw [hfactor]
  nlinarith [henergy, mul_nonneg hcoef hgradU]

/-- The same minimizing estimate holds uniformly over the closed slab. -/
theorem torus_resolvent_slab_L2_uniform {n : ℕ} {ℓ T lam M Lx Lt : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (hlam : 0 < lam) {G : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ}
    (S : ResolventSlab p T lam G M Lx Lt)
    (hB : BddAbove (range fun t : Icc (0 : ℝ) T =>
      ∫ z, ‖periodicGradient ℓ (fun w => G (w,t)) z‖ ^ p.val ∂torusVolume n ℓ)) :
    (⨆ t : Icc (0 : ℝ) T, ∫ z, |S.rep (z,t) - G (z,t)| ^ (2 : ℕ) ∂torusVolume n ℓ) ≤
      (2 * lam / p.val) * (⨆ t : Icc (0 : ℝ) T,
        ∫ z, ‖periodicGradient ℓ (fun w => G (w,t)) z‖ ^ p.val ∂torusVolume n ℓ) := by
  have hcoef : 0 ≤ 2 * lam / p.val :=
    div_nonneg (by positivity) p.pos.le
  have hslice (t : Icc (0 : ℝ) T) := torus_resolvent_slab_L2 hlam S t
  by_cases hT : 0 ≤ T
  · haveI : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
    apply ciSup_le
    intro t
    exact (hslice t).trans (mul_le_mul_of_nonneg_left (le_ciSup hB t) hcoef)
  · have hTneg : T < 0 := lt_of_not_ge hT
    haveI : IsEmpty (Icc (0 : ℝ) T) := ⟨fun t =>
      (not_lt_of_ge t.2.1) (lt_of_le_of_lt t.2.2 hTneg)⟩
    simp

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
