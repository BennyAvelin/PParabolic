/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.CappedCoercivity
public import PParabolic.Regularity.Degenerate.ForcedFlux.MixedEquation
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wiener.Necessity

/-- The genuine clipped Dirichlet test gives the forced level-energy
pairing estimate. Spatial integrability of every displayed density is derived. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.spatial_forced_truncation_pairing {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (zu zv : PParabolic.Sobolev p ho) (a q : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) (f : PParabolic.Space n → ℝ)
    (hf : MemLp f ⊤ (PParabolic.FunctionSpaces.spatialMeasure D)) (hf0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ f x)
    (k : ℝ)
    (ha : (a.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => zu.val.snd x-zv.val.snd x)
    (hqv : (q.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => min (a.scalarLp x) k)
    (hqg : (q.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => a.gradientLp x-
      PParabolic.FunctionSpaces.SobolevTruncation.levelGradient k (a.scalarLp : PParabolic.Space n → ℝ) (a.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x)
    (heq : d q+(∫ x, inner ℝ (PParabolic.Equation.pFlux p (zu.val.snd x)-PParabolic.Equation.pFlux p (zv.val.snd x)) (q.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, f x*((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := q) hp)) x ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    Integrable (fun x => if a.scalarLp x ≤ k then ‖a.gradientLp x‖^p.val else 0) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
    d q ≤ k*(∫ x, f x ∂PParabolic.FunctionSpaces.spatialMeasure D)-(2:ℝ)^(2-p.val)*
      (∫ x, if a.scalarLp x ≤ k then ‖a.gradientLp x‖^p.val else 0 ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hbase : Integrable (fun x => ‖a.gradientLp x‖^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    simpa only [p.q_toReal] using (Lp.memLp a.gradientLp).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hband : Integrable (fun x => if a.scalarLp x ≤ k then ‖a.gradientLp x‖^p.val else 0) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hs : NullMeasurableSet {x | a.scalarLp x ≤ k} (PParabolic.FunctionSpaces.spatialMeasure D) := nullMeasurableSet_le (Lp.aestronglyMeasurable a.scalarLp).aemeasurable aemeasurable_const
    have hh := hbase.indicator₀ hs
    have he : ({x | a.scalarLp x ≤ k}.indicator (fun x => ‖a.gradientLp x‖^p.val)) =
        (fun x => if a.scalarLp x ≤ k then ‖a.gradientLp x‖^p.val else 0) := by
      funext x
      exact Set.indicator_apply _ _ _
    rw [he] at hh
    exact hh
  have hif := hf.integrable le_top
  have hifq : Integrable (fun x => f x*((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := q) hp)) x) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := q) hp))).integrable (by norm_num)).smul_of_top_right hf
  have hflux : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (zu.val.snd x)-PParabolic.Equation.pFlux p (zv.val.snd x)) (q.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hh := (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp zu.val.snd) (Lp.memLp q.gradientLp)).sub
      (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp zv.val.snd) (Lp.memLp q.gradientLp))
    apply hh.congr
    filter_upwards [] with x
    exact (inner_sub_left _ _ _).symm
  have hforce : (∫ x, f x*((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := q) hp)) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ k*(∫ x, f x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    calc
      _ ≤ ∫ x, k*f x ∂PParabolic.FunctionSpaces.spatialMeasure D := integral_mono_ae hifq (hif.const_mul k) (by
        filter_upwards [hf0,q.toValueLp_ae hp,hqv] with x hx hqx hval
        rw [hqx,hval]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (min_le_right (a.scalarLp x) k) hx)
      _ = _ := integral_const_mul _ _
  have hcoerc : (2:ℝ)^(2-p.val)*(∫ x, if a.scalarLp x ≤ k then ‖a.gradientLp x‖^p.val else 0 ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (zu.val.snd x)-PParabolic.Equation.pFlux p (zv.val.snd x)) (q.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hband.const_mul _) hflux
    filter_upwards [ha,hqg] with x hax hqx
    rw [hqx]
    have he : PParabolic.FunctionSpaces.SobolevTruncation.levelGradient k (a.scalarLp : PParabolic.Space n → ℝ) (a.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x =
      PParabolic.FunctionSpaces.SobolevTruncation.levelGradient k (fun _ : Unit => a.scalarLp x) (fun _ => zu.val.snd x-zv.val.snd x) () := by
      simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient,Set.indicator_apply,Set.mem_ofPred_eq]
      rw [hax]
    rw [he,hax]
    exact PParabolic.Regularity.Internal.Necessity.capped_mixed_flux_coercivity p hp2 k (a.scalarLp x) (zu.val.snd x) (zv.val.snd x)
  exact ⟨hband,by linarith only [heq,hforce,hcoerc]⟩
end Wiener.Necessity
