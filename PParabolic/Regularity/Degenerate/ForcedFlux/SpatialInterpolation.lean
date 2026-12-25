/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.PowerSobolev
public import PParabolic.FunctionSpaces.Sobolev.LpCoordinates
public import Mathlib.MeasureTheory.Function.Holder
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace Wiener.Necessity

/-- The source spatial interpolation in norm form for ALL p>2. Actual
zero-trace composition and Sobolev at r=np/(n+p) are combined with genuine
Holder; no domain measure/radius or supplied interpolation bound remains. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_forced_spatial_interpolation_constant (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_ho : IsOpen D) (_hb : Bornology.IsBounded D)
      (K : ℝ) (u : PParabolic.FunctionSpaces.W10pFunction D p.q),
      (∀ᵐ x ∂volume.restrict D, 0 ≤ u x ∧ u x ≤ K) →
      eLpNorm (fun x => (u x)^(1+1/(n:ℝ))) p.q (volume.restrict D) ≤
        (C:ℝ≥0∞)*(eLpNorm u.toFun 1 (volume.restrict D))^(1/(n:ℝ))*
          eLpNorm (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) := by
  obtain ⟨r,_,hholder,C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_forced_power_sobolev_constant n hn p hp
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  let a := 1+1/(n:ℝ)
  have ha : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one (one_div_nonneg.mpr hn0.le)
  let aa : ℝ≥0 := ⟨a,ha.le⟩
  let Ca : ℝ≥0 := C*aa
  refine ⟨Ca,mul_pos hC (by exact_mod_cast ha),?_⟩
  intro D ho hb K u hrange
  let μ := volume.restrict D
  let g : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (u.grad x)
  let φ : PParabolic.Space n → ℝ := fun x => (u x)^(1/(n:ℝ))
  have hgm : MemLp g p.q μ := MemLp.of_eval_piLp (fun i => u.gradMemLp i)
  have hg : AEStronglyMeasurable g μ := hgm.aestronglyMeasurable
  have hφ : AEStronglyMeasurable φ μ :=
    (Real.continuous_rpow_const (one_div_nonneg.mpr hn0.le)).comp_aestronglyMeasurable u.memLp.aestronglyMeasurable
  let nq : ℝ≥0∞ := ENNReal.ofReal (n:ℝ)
  have hp0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hr0 : r.q ≠ 0 := (ENNReal.ofReal_pos.mpr r.pos).ne'
  have hnq0 : nq ≠ 0 := (ENNReal.ofReal_pos.mpr hn0).ne'
  have hnf : nq⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hnq0
  have hpf : p.q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hp0
  have hrf : r.q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hr0
  have : ENNReal.HolderTriple nq p.q r.q := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hnf,hpf⟩) hrf).mp
    rw [ENNReal.toReal_add hnf hpf]
    simp only [ENNReal.toReal_inv,nq,ENNReal.toReal_ofReal hn0.le,p.q_toReal,r.q_toReal]
    simpa only [one_div,add_comm] using hholder.symm⟩
  have hφnorm : eLpNorm φ nq μ = (eLpNorm u.toFun 1 μ)^(1/(n:ℝ)) := by
    have he : φ =ᵐ[μ] fun x => ‖u x‖^(1/(n:ℝ)) := by
      filter_upwards [hrange] with x hx
      dsimp only [φ]
      rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    rw [eLpNorm_congr_ae he,eLpNorm_norm_rpow u.toFun u.memLp.aestronglyMeasurable (one_div_pos.mpr hn0)]
    have hq : nq*ENNReal.ofReal (1/(n:ℝ)) = 1 := by
      rw [← ENNReal.ofReal_mul hn0.le,mul_one_div_cancel hn0.ne',ENNReal.ofReal_one]
    rw [hq]
  have hh : eLpNorm (φ • g) r.q μ ≤ eLpNorm φ nq μ*eLpNorm g p.q μ :=
    eLpNorm_smul_le_mul_eLpNorm hφ hg
  rw [hφnorm] at hh
  have Hsob := H D ho hb K u hrange
  change eLpNorm (fun x => (u x)^a) p.q μ ≤ (C:ℝ≥0∞)*eLpNorm (fun x => (a*(u x)^(a-1)) • PParabolic.HilbertVec.ofVec (u.grad x)) r.q μ at Hsob
  have he : (fun x => (a*(u x)^(a-1)) • PParabolic.HilbertVec.ofVec (u.grad x)) = a • (φ • g) := by
    funext x
    change (a*(u x)^(a-1)) • g x = a • (φ x • g x)
    rw [smul_smul]
    congr 1
    dsimp only [φ,a]
    rw [show 1+1/(n:ℝ)-1=1/(n:ℝ) by ring]
  rw [he,eLpNorm_const_smul,Real.enorm_eq_ofReal ha.le] at Hsob
  calc
    _ ≤ (C:ℝ≥0∞)*(ENNReal.ofReal a*eLpNorm (φ • g) r.q μ) := Hsob
    _ ≤ (C:ℝ≥0∞)*(ENNReal.ofReal a*((eLpNorm u.toFun 1 μ)^(1/(n:ℝ))*eLpNorm g p.q μ)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hh)
    _ = _ := by
      have hCa : (Ca:ℝ≥0∞) = (C:ℝ≥0∞)*ENNReal.ofReal a := by
        change ((C*aa:ℝ≥0):ℝ≥0∞) = _
        rw [ENNReal.coe_mul,ENNReal.coe_nnreal_eq aa]
        rfl
      change (C:ℝ≥0∞)*(ENNReal.ofReal a*((eLpNorm u.toFun 1 μ)^(1/(n:ℝ))*eLpNorm g p.q μ)) =
        (Ca:ℝ≥0∞)*(eLpNorm u.toFun 1 μ)^(1/(n:ℝ))*eLpNorm g p.q μ
      rw [hCa]
      ac_rfl
end Wiener.Necessity
