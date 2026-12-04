/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.LowerExponent
public import PParabolic.Regularity.Degenerate.ForcedFlux.InterpolationExponent
public import PParabolic.Comparison.DifferenceEnergy.PowerTrace
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace Wiener.Necessity

/-- The actual bounded nonnegative zero-trace field has a powered Sobolev
estimate at r=np/(n+p), for ALL p>2. Exponent lowering is used only to
construct membership; the quantitative inequality has NO domain measure
or radius factor. Constants precede the source domain, cap and function. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_forced_power_sobolev_constant (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ r : PParabolic.Exponent, r.val=(n:ℝ)*p.val/((n:ℝ)+p.val) ∧ 1/r.val=1/p.val+1/(n:ℝ) ∧
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_ho : IsOpen D) (_hb : Bornology.IsBounded D)
      (K : ℝ) (u : PParabolic.FunctionSpaces.W10pFunction D p.q),
      (∀ᵐ x ∂volume.restrict D, 0 ≤ u x ∧ u x ≤ K) →
      let a := 1+1/(n:ℝ)
      eLpNorm (fun x => (u x)^a) p.q (volume.restrict D) ≤ (C:ℝ≥0∞)*
        eLpNorm (fun x => (a*(u x)^(a-1)) • PParabolic.HilbertVec.ofVec (u.grad x)) r.q (volume.restrict D) := by
  obtain ⟨r,hr,hrp,hrn,hq,hholder⟩ := PParabolic.Regularity.Internal.Necessity.exists_forced_interpolation_exponent n hn p hp
  let C0 : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r.val * (n:ℝ≥0)
  refine ⟨r,hr,hholder,C0+1,by positivity,?_⟩
  intro D ho hb K u hrange
  let a := 1+1/(n:ℝ)
  have ha : 1 ≤ a := le_add_of_nonneg_right (one_div_nonneg.mpr (Nat.cast_nonneg n))
  obtain ⟨F,hF,hF0,⟨B,hB⟩,hFeq⟩ := PParabolic.Comparison.Internal.Necessity.exists_bounded_power_extension a K ha
  obtain ⟨v,hvf,hvg⟩ := PParabolic.Comparison.Internal.exists_w10p_comp_c1_open D ho p u F hF hF0 B hB
  obtain ⟨w,hwf,hwg⟩ := PParabolic.Regularity.Internal.Necessity.exists_w10p_lower_exponent hb p r hrp.le v
  have hval : (w.toFun : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => (u x)^a := by
    filter_upwards [hrange] with x hx
    rw [hwf,hvf]
    exact (hFeq (u x) hx).1
  have hgrad : (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) =ᵐ[volume.restrict D]
      fun x => (a*(u x)^(a-1)) • PParabolic.HilbertVec.ofVec (u.grad x) := by
    filter_upwards [hrange] with x hx
    rw [hwg,hvg]
    apply PiLp.ext
    intro i
    change deriv F (u x)*u.grad x i = (a*(u x)^(a-1))*u.grad x i
    rw [(hFeq (u x) hx).2]
  let rr : ℝ≥0 := ⟨r.val,r.pos.le⟩
  let pp : ℝ≥0 := ⟨p.val,p.pos.le⟩
  have hrR : (rr:ℝ)=r.val := rfl
  have hpR : (pp:ℝ)=p.val := rfl
  have hrE : (rr:ℝ≥0∞)=r.q := by rw [ENNReal.coe_nnreal_eq,hrR]; rfl
  have hpE : (pp:ℝ≥0∞)=p.q := by rw [ENNReal.coe_nnreal_eq,hpR]; rfl
  have H := (PParabolic.FunctionSpaces.W10pFunction.Internal.quantitative_sobolev_physical (u := w) hb r rr pp r.one_lt.le le_rfl hrn
    (by simpa only [hrR,hpR,one_div] using hq))
  rw [hpE,hrR,sub_self,ENNReal.rpow_zero,mul_one] at H
  have hcc : (C0:ℝ≥0∞) = (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r.val : ℝ≥0∞)*(n:ℝ≥0∞) := by
    dsimp only [C0]
    rw [ENNReal.coe_mul,ENNReal.coe_natCast]
  rw [← hcc,eLpNorm_congr_ae hval,eLpNorm_congr_ae hgrad] at H
  have hCbound : (C0:ℝ≥0∞) ≤ ((C0+1:ℝ≥0):ℝ≥0∞) := by exact_mod_cast (le_add_of_nonneg_right (zero_le_one : (0:ℝ≥0)≤1) : C0 ≤ C0+1)
  exact H.trans (mul_le_mul' hCbound le_rfl)
end Wiener.Necessity
