/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.AffineHarnackData
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak.Trace
open Wiener.Evolution

/-- A genuine right limit controls the source normalized forward integral. -/
private theorem forward_lintegral_average_tendsto_zero {a T : ℝ} (haT : a < T)
    (f : ℝ → ℝ≥0∞) (hf : Tendsto f (𝓝[Ioo a T] a) (𝓝 0)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ t in Ioo a (a+h),f t)
      (𝓝[>] 0) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hnear : {q : ℝ | f q ≤ ε} ∈ 𝓝[Ioo a T] a := ENNReal.tendsto_nhds_zero.mp hf ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  have hδT : 0 < min δ (T-a) := lt_min hδ (sub_pos.mpr haT)
  filter_upwards [Ioo_mem_nhdsGT hδT] with h hh
  have hmass : ENNReal.ofReal h⁻¹*volume (Ioo a (a+h)) = 1 := by
    rw [Real.volume_Ioo,add_sub_cancel_left,← ENNReal.ofReal_mul (inv_pos.mpr hh.1).le,
      inv_mul_cancel₀ hh.1.ne',ENNReal.ofReal_one]
  have hpoint : ∀ q ∈ Ioo a (a+h),f q ≤ ε := by
    intro q hq
    apply hball
    constructor
    · rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hq.1)]
      linarith only [hq.2,(lt_min_iff.mp hh.2).1]
    · exact ⟨hq.1,by linarith only [hq.2,(lt_min_iff.mp hh.2).2]⟩
  calc
    _ ≤ ENNReal.ofReal h⁻¹*(∫⁻ _q in Ioo a (a+h),ε) :=
      mul_le_mul' le_rfl (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hpoint))
    _ = ε*(ENNReal.ofReal h⁻¹*volume (Ioo a (a+h))) := by rw [lintegral_const,Measure.restrict_apply_univ]; ac_rfl
    _ = ε := by rw [hmass,mul_one]

/-- Every identified interior slice of a continuous energy path is a genuine
forward averaged L2 value of the original raw solution. -/
private theorem forward_average_of_hpath {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hbt : b < T) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (u : PParabolic.Space n × ℝ → ℝ)
    (hraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val))
    (a : ℝ) (ha : a ∈ Ioo b T)
    (haeq : (fun x => u (x,a)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (P ⟨a,ha.1.le,ha.2.le⟩ : PParabolic.Space n → ℝ)) :
    MemLp (fun x => u (x,a)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ t in Ioo a (a+h),
      eLpNorm (fun x => u (x,t)-u (x,a)) 2 (PParabolic.FunctionSpaces.spatialMeasure D)) (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → PParabolic.FunctionSpaces.ValueLp D := fun q => P (projIcc b T hbt.le q)
  have hF : Continuous F := P.continuous.comp continuous_projIcc
  have hFeq (q : ℝ) (hq : q ∈ Icc b T) : F q = P ⟨q,hq⟩ := by
    dsimp only [F]
    rw [projIcc_of_mem hbt.le hq]
  have hUa : (fun x => u (x,a)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (F a : PParabolic.Space n → ℝ) := by
    rw [hFeq a ⟨ha.1.le,ha.2.le⟩]
    exact haeq
  have hlim : Tendsto (fun q => edist (F q) (F a)) (𝓝 a) (𝓝 0) := by
    simpa only [edist_self] using (hF.tendsto a).edist (tendsto_const_nhds (x := F a))
  have haverage := forward_lintegral_average_tendsto_zero ha.2
    (fun q => edist (F q) (F a)) (hlim.mono_left nhdsWithin_le_nhds)
  have hs : ∀ᵐ q ∂volume.restrict (Ioo b T),∀ hq : q ∈ Ioo b T,
      (fun x => u (x,q)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (F q : PParabolic.Space n → ℝ) := by
    apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
    filter_upwards [hraw] with q hq hmem
    rw [hFeq q.val ⟨q.property.1.le,q.property.2.le⟩]
    exact hq.symm
  refine ⟨(Lp.memLp (F a)).ae_eq hUa.symm,?_⟩
  apply haverage.congr'
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ha.2)] with h hh
  have hsub : Ioo a (a+h) ⊆ Ioo b T := fun q hq =>
    ⟨ha.1.trans hq.1,by linarith only [hq.2,hh.2]⟩
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hs,
    ae_restrict_mem measurableSet_Ioo] with q hq hmem
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [hq (hsub hmem),hUa] with x hx hax
  exact congrArg₂ (· - ·) hx.symm hax.symm


/-- The forced equation supplies original forward L2 Lebesgue bottoms on one
common full set of times for every compact interior ball. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.ae_forced_ball_good_bottom {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (x0 : PParabolic.Space n) {R b T : ℝ}
    (hR : 0 < R) (hbt : b < T)
    {u f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T u G)
    (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T))
    (heq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T),
      (∫ y,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T) =
        ∫ y,f y*Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T,|u y| ≤ M) :
    ∀ᵐ a ∂volume.restrict (Ioo b T),∀ r : ℝ,0 < r → r < R →
      MemLp (fun x => u (x,a)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ t in Ioo a (a+h),
        eLpNorm (fun x => u (x,t)-u (x,a)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)))
        (𝓝[>] 0) (𝓝 0) := by
  classical
  let rad : ℕ → ℝ := fun j => R-R/((j:ℝ)+1)
  have hradlt (j : ℕ) : rad j < R := sub_lt_self R (div_pos hR (by positivity))
  have hradlim : Tendsto rad atTop (𝓝 R) := by
    have hd := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
    have hl := (tendsto_const_nhds : Tendsto (fun _ : ℕ => R) atTop (𝓝 R)).sub hd
    simpa only [mul_one_div,mul_zero,sub_zero] using hl
  have hradcofinal (r : ℝ) (hr : r < R) : ∃ j,r < rad j :=
    (hradlim.eventually (lt_mem_nhds hr)).exists
  let E : ℕ → Set (PParabolic.Space n) := fun j => PParabolic.FunctionSpaces.Internal.poincareBall x0 (rad j)
  have hED (j : ℕ) : closure (E j) ⊆ PParabolic.FunctionSpaces.Internal.poincareBall x0 R := by
    intro x hx
    exact (PParabolic.FunctionSpaces.Internal.norm_le_of_mem_closure_poincareBall x0 x (rad j) hx).trans_lt (hradlt j)
  have hex (j : ℕ) := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_interior_energyPath_of_forcedEquation (hn := hn)
    (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x0 R) (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 R) hp hbt hE hf heq hM hbound
    (E j) (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x0 (rad j)) (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 (rad j))
    (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 (rad j)).isCompact_closure (hED j)
  choose P _z _d _hfull hraw _hgrad using hex
  apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
  filter_upwards [ae_all_iff.mpr hraw] with a ha
  intro r _hr hrR
  obtain ⟨j,hj⟩ := hradcofinal r hrR
  have hg := Wiener.LocalEnergy.Weak.Trace.forward_average_of_hpath hbt (P j) u (hraw j) a.val a.property (ha j).symm
  have hsub : PParabolic.FunctionSpaces.Internal.poincareBall x0 r ⊆ E j := fun _ hx => hx.trans hj
  have hμ := Measure.restrict_mono hsub (le_rfl : (volume : Measure (PParabolic.Space n)) ≤ volume)
  refine ⟨hg.1.mono_measure hμ,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg.2
  · intro h
    exact bot_le
  · intro h
    apply mul_le_mul_right
    exact lintegral_mono (fun _ => eLpNorm_mono_measure _ hμ)

/-- A full-measure set of original good bottoms admits the strict decreasing
sequence required by the fixed-top source exhaustion. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_strictAnti_good_bottom_times {b T : ℝ} (hbt : b < T)
    (P : ℝ → Prop) (hP : ∀ᵐ a ∂volume.restrict (Ioo b T),P a) :
    ∃ t : ℕ → ℝ,StrictAnti t ∧ Tendsto t atTop (𝓝 b) ∧
      ∀ j,t j ∈ Ioo b T ∧ P (t j) := by
  let A := {a : ℝ | a ∈ Ioo b T ∧ P a}
  have hnear (c : ℝ) (hbc : b < c) : ∃ a ∈ A,a < c := by
    have hmin : b < min T c := lt_min hbt hbc
    have hI : volume (Ioo b (min T c)) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hmin)
    have hsub : Ioo b (min T c) ⊆ Ioo b T := fun _ ha => ⟨ha.1,ha.2.trans_le (min_le_left _ _)⟩
    obtain ⟨a,ha,hPa⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hI
      (ae_restrict_of_ae_restrict_of_subset hsub hP)
    exact ⟨a,⟨hsub ha,hPa⟩,ha.2.trans_le (min_le_right _ _)⟩
  have hglb : IsGLB A b := by
    refine ⟨?_,?_⟩
    · intro a ha
      exact ha.1.1.le
    · intro c hc
      by_contra hnot
      obtain ⟨a,ha,hac⟩ := hnear c (lt_of_not_ge hnot)
      exact (not_lt_of_ge (hc ha)) hac
  have hnot : b ∉ A := fun hb => (lt_irrefl b) hb.1.1
  obtain ⟨a,ha,_hac⟩ := hnear T hbt
  obtain ⟨t,hanti,_hgt,hlim,hmem⟩ := hglb.exists_seq_strictAnti_tendsto_of_notMem hnot ⟨a,ha⟩
  exact ⟨t,hanti,hlim,hmem⟩

end Wiener.LocalEnergy.Weak.Trace
