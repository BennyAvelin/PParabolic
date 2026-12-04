/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Order.Filter.Defs
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Regularity.Degenerate.Cold.ReverseHolderCutoffs
import PParabolic.Regularity.Moser.Degenerate.SourceSlices
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
import Mathlib.Analysis.Calculus.MeanValue
import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Spatial
import Mathlib.MeasureTheory.Integral.MeanInequalities
import PParabolic.Regularity.Degenerate.Cold.SpatialGN
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

/-- Integrate the all-`p` zero-trace spatial Gagliardo--Nirenberg estimate
against time, using genuine slice witnesses and the actual essential `d`-moment.
The fixed subcritical exponent `r` is chosen independently of `d`; the spatial
constant is consequently uniform for `0 < d ≤ 2`. -/
private theorem cold_parabolic_gn_zeroTrace {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (r : ℝ) (hr1 : 1 < r) (hrP : r < p.val) (hrN : r < (n:ℝ))
    (hrT : r < p.val*(n:ℝ)/(p.val+(n:ℝ)))
    (d : ℝ) (hd : 0 < d) (hd2 : d ≤ 2)
    (B0 : ℝ) (hB0 : 0 ≤ B0)
    (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ)
    (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n)
    (hslices : ∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      f t =ᵐ[volume.restrict D] u.toW1pFunction.toFun ∧
      g t =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)))
    (hbound : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict D,
      0 ≤ f t x ∧ f t x ≤ B0)
    (hM : essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν ≠ ⊤) :
    let qSob := r*(n:ℝ)/((n:ℝ)-r)
    let aMax := (p.val+2*p.val/(n:ℝ))/qSob
    let C := ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
        (n:ℝ≥0∞)*ENNReal.ofReal aMax+1) ^ p.val
    (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val+p.val*d/(n:ℝ)) ∂volume.restrict D ∂ν) ≤
      C * (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) *
        (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν) ^
          (p.val/(n:ℝ)) := by
  dsimp only
  let C : ℝ≥0∞ := ((SNormLESNormFDerivOfEqConst ℝ
      (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) * (n:ℝ≥0∞) *
      ENNReal.ofReal ((p.val+2*p.val/(n:ℝ))/(r*(n:ℝ)/((n:ℝ)-r)))+1)^p.val
  let M : ℝ≥0∞ := essSup
    (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν
  let θ : ℝ := p.val/(n:ℝ)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hbaseTop :
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
        (n:ℝ≥0∞)*ENNReal.ofReal ((p.val+2*p.val/(n:ℝ))/
          (r*(n:ℝ)/((n:ℝ)-r)))+1) ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.mul_ne_top
      · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)
      · exact ENNReal.ofReal_ne_top
    · simp
  have hCtop : C ≠ ⊤ := by
    dsimp [C]
    exact ENNReal.rpow_ne_top_of_nonneg p.pos.le hbaseTop
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hMtop : M ≠ ⊤ := by simpa [M] using hM
  have hMpowtop : M ^ θ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hθ hMtop
  have hcoef : C * M ^ θ ≠ ⊤ := ENNReal.mul_ne_top hCtop hMpowtop
  have hpoint : ∀ᵐ t ∂ν,
      (∫⁻ x, ‖f t x‖ₑ ^ (p.val+p.val*d/(n:ℝ)) ∂volume.restrict D) ≤
        (C*M^θ) * (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D) := by
    filter_upwards [hslices, hbound,
      ENNReal.ae_le_essSup (μ := ν)
        (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D)] with t ht hb hm
    obtain ⟨u,hfu,hgu⟩ := ht
    have huBound : ∀ᵐ x ∂volume.restrict D,
        0 ≤ u.toW1pFunction.toFun x ∧ u.toW1pFunction.toFun x ≤ B0 := by
      filter_upwards [hb,hfu] with x hx hval
      rw [← hval]
      exact hx
    have hspatial := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_spatial_gn_zeroTrace hn p hp hD hDbounded
      r hr1 hrP hrN hrT d hd hd2 u B0 hB0 huBound
    have hmoment :
        (∫⁻ x, ‖u.toW1pFunction.toFun x‖ₑ ^ d ∂volume.restrict D) ≤ M := by
      calc
        (∫⁻ x, ‖u.toW1pFunction.toFun x‖ₑ ^ d ∂volume.restrict D) =
            ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D := by
          apply lintegral_congr_ae
          filter_upwards [hfu] with x hx
          rw [hx]
        _ ≤ M := by simpa [M] using hm
    have hmomentpow :
        (∫⁻ x, ‖u.toW1pFunction.toFun x‖ₑ ^ d ∂volume.restrict D)^θ ≤ M^θ :=
      ENNReal.rpow_le_rpow hmoment hθ
    have hgradEq :
        (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ₑ ^ p.val
          ∂volume.restrict D) =
        (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D) := by
      apply lintegral_congr_ae
      filter_upwards [hgu] with x hx
      rw [← hx]
    calc
      (∫⁻ x, ‖f t x‖ₑ ^ (p.val+p.val*d/(n:ℝ)) ∂volume.restrict D) =
          ∫⁻ x, ‖u.toW1pFunction.toFun x‖ₑ ^ (p.val+p.val*d/(n:ℝ))
            ∂volume.restrict D := by
        apply lintegral_congr_ae
        filter_upwards [hfu] with x hx
        rw [hx]
      _ ≤ C * (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ₑ ^ p.val
            ∂volume.restrict D) *
          (∫⁻ x, ‖u.toW1pFunction.toFun x‖ₑ ^ d ∂volume.restrict D)^θ := by
        simpa [C] using hspatial
      _ ≤ C * (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ₑ ^ p.val
            ∂volume.restrict D) * M^θ := by
        exact mul_le_mul' le_rfl hmomentpow
      _ = C * (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D) * M^θ := by
        rw [hgradEq]
      _ = (C*M^θ) * (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D) := by ac_rfl
  calc
    (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val+p.val*d/(n:ℝ)) ∂volume.restrict D ∂ν) ≤
        ∫⁻ t, (C*M^θ) * (∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D) ∂ν :=
      lintegral_mono_ae hpoint
    _ = (C*M^θ) *
        (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) :=
      lintegral_const_mul' _ _ hcoef
    _ = C * (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) * M^θ := by
      ac_rfl


/-- Bounded transformed slices on a bounded spatial domain have a finite
essential low-power moment. This supplies the finiteness condition used by the
parabolic helper from the source range bound rather than as an extra premise. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_essSup_moment_finite_of_bounded_slices {n : ℕ}
    {D : Set (PParabolic.Space n)} (hDbounded : Bornology.IsBounded D)
    (d B0 : ℝ) (hd : 0 < d) (hB0 : 0 ≤ B0)
    (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ)
    (hbound : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict D,
      0 ≤ f t x ∧ f t x ≤ B0) :
    essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν ≠ ⊤ := by
  let A : ℝ≥0∞ := ENNReal.ofReal B0 ^ d
  let K : ℝ≥0∞ := A * volume D
  have hAeq : A = ENNReal.ofReal (B0 ^ d) := by
    dsimp [A]
    rw [ENNReal.ofReal_rpow_of_nonneg hB0 hd.le]
  have hAtop : A ≠ ⊤ := by
    rw [hAeq]
    exact ENNReal.ofReal_ne_top
  have hKtop : K ≠ ⊤ := by
    dsimp [K]
    exact ENNReal.mul_ne_top hAtop hDbounded.measure_lt_top.ne
  have htime : ∀ᵐ t ∂ν,
      (∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ≤ K := by
    filter_upwards [hbound] with t ht
    calc
      (∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ≤
          ∫⁻ _x : PParabolic.Space n, A ∂volume.restrict D := by
        apply lintegral_mono_ae
        filter_upwards [ht] with x hx
        have hnorm : ‖f t x‖ₑ ≤ ENNReal.ofReal B0 := by
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hx.1]
          exact ENNReal.ofReal_le_ofReal hx.2
        exact ENNReal.rpow_le_rpow hnorm hd.le
      _ = K := by
        dsimp [K, A]
        rw [lintegral_const, Measure.restrict_apply_univ]
  have hsup := essSup_le_of_ae_le K htime
  intro htop
  rw [htop] at hsup
  exact hKtop (top_unique hsup)

/-- The same time-integrated inequality with the NNReal Sobolev coefficient
converted to its finite positive real representative. The value is independent
of the low-power exponent `d`. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_parabolic_gn_zeroTrace_real {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (r : ℝ) (hr1 : 1 < r) (hrP : r < p.val) (hrN : r < (n:ℝ))
    (hrT : r < p.val*(n:ℝ)/(p.val+(n:ℝ)))
    (d : ℝ) (hd : 0 < d) (hd2 : d ≤ 2)
    (B0 : ℝ) (hB0 : 0 ≤ B0)
    (ν : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ)
    (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n)
    (hslices : ∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      f t =ᵐ[volume.restrict D] u.toW1pFunction.toFun ∧
      g t =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)))
    (hbound : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict D,
      0 ≤ f t x ∧ f t x ≤ B0)
    (hM : essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν ≠ ⊤) :
    let C : ℝ :=
      (((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
        (n:ℝ≥0∞)*ENNReal.ofReal ((p.val+2*p.val/(n:ℝ))/
          (r*(n:ℝ)/((n:ℝ)-r)))+1)^p.val).toReal
    0 < C ∧
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val+p.val*d/(n:ℝ)) ∂volume.restrict D ∂ν) ≤
        ENNReal.ofReal C * (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) *
          (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν) ^
            (p.val/(n:ℝ)) := by
  dsimp only
  let K : ℝ≥0∞ :=
    ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
      (n:ℝ≥0∞)*ENNReal.ofReal ((p.val+2*p.val/(n:ℝ))/
        (r*(n:ℝ)/((n:ℝ)-r)))+1)^p.val
  have hbaseTop :
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
        (n:ℝ≥0∞)*ENNReal.ofReal ((p.val+2*p.val/(n:ℝ))/
          (r*(n:ℝ)/((n:ℝ)-r)))+1) ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.mul_ne_top
      · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)
      · exact ENNReal.ofReal_ne_top
    · simp
  have hKtop : K ≠ ⊤ := by
    dsimp [K]
    exact ENNReal.rpow_ne_top_of_nonneg p.pos.le hbaseTop
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  have hrealpos : 0 < K.toReal := ENNReal.toReal_pos hKpos.ne' hKtop
  refine ⟨hrealpos, ?_⟩
  have h := Wiener.LocalEnergy.Degenerate.cold_parabolic_gn_zeroTrace hn p hp hD hDbounded
    r hr1 hrP hrN hrT d hd hd2 B0 hB0 ν f g hslices hbound hM
  change
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val+p.val*d/(n:ℝ)) ∂volume.restrict D ∂ν) ≤
        K * (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) *
          (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν) ^
            (p.val/(n:ℝ)) at h
  change
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val+p.val*d/(n:ℝ)) ∂volume.restrict D ∂ν) ≤
        ENNReal.ofReal (K.toReal) *
          (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ p.val ∂volume.restrict D ∂ν) *
          (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ ^ d ∂volume.restrict D) ν) ^
            (p.val/(n:ℝ))
  rw [ENNReal.ofReal_toReal hKtop]
  exact h

end Wiener.LocalEnergy.Degenerate
