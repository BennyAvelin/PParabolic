/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.Equation.Evolution.MonotonicityPairings
public import PParabolic.Regularity.Singular.RawEnergyComparison
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceKernel
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Equation.Weak.OpenDomain
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate
open Wiener.Evolution Wiener.Replacement.Order

private theorem plateau_positivePart_norm_le {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (z : PParabolic.Sobolev p ho) :
    ‖PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z‖ ≤ ‖z‖ := by
  have hv : ‖(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.fst‖ ≤ ‖z.val.fst‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae z] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [PParabolic.Sobolev.norm_eq, PParabolic.Sobolev.norm_eq]
  exact Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hv p.pos.le)
      (Real.rpow_le_rpow (norm_nonneg _) (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_norm_le z) p.pos.le))
    (one_div_pos.mpr p.pos).le

/-- A compact spatial cutoff constructs the actual positive-part test. -/
private theorem plateau_cutoff_positivePart
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {a c : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a c) (q : PParabolic.FunctionSpaces.ValueLp D)
    (Z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho) (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (fun x => (Z t).val.fst x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => (U.interior t-q) x)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ D)
    (hone : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 < (Z t).val.fst x → χ x = 1) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart (U.interior t-q)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0 ((Z t).val.fst : PParabolic.Space n → ℝ)
            ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
  let P := fun t => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (Z t)
  have hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    hZ.of_le_mul (c := 1)
      (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        simpa only [one_mul] using plateau_positivePart_norm_le p ho (Z t))
  let M := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier (p := p) (ho := ho) hn hb χ hχ hcχ hsχ
  let w := fun t => M (P t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := M.comp_memLp' hP
  have hclass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) = P t := by
    filter_upwards [hone] with t ht
    apply PParabolic.Sobolev.value_injective p ho
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb χ hχ hcχ hsχ (P t),
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (Z t), ht] with x hx hpv htx
    change (w t).scalarLp x = χ x * (P t).val.fst x at hx
    change (P t).val.fst x = max ((Z t).val.fst x) 0 at hpv
    change (w t).scalarLp x = (P t).val.fst x
    rw [hx, hpv]
    by_cases hz : 0 < (Z t).val.fst x
    · rw [htx hz, one_mul]
    · rw [max_eq_right (le_of_not_gt hz), mul_zero]
  refine ⟨w, hw, ?_, ?_⟩
  · filter_upwards [hclass, hvalue] with t ht hv
    have hscalar := congrArg (fun z : PParabolic.Sobolev p ho => z.val.fst) ht
    change (w t).scalarLp = (P t).val.fst at hscalar
    apply Lp.ext
    filter_upwards [(w t).toValueLp_ae hp, PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (Z t),
      hv, Lp.coeFn_posPart (U.interior t-q)] with x hx hpv hvx hpos
    rw [hx, hscalar, hpv, hvx, hpos]
  · filter_upwards [hclass] with t ht
    have hg := congrArg (fun z : PParabolic.Sobolev p ho => z.val.snd) ht
    change (w t).gradientLp = (P t).val.snd at hg
    change (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    rw [hg]
    exact PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (Z t)

/-- Two favorable residuals and the actual positive-part test give energy order. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_sum_energy_antitone
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {a c : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hac : a < c)
    {B V : PParabolic.Space n × ℝ → ℝ} {GB GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {P Q : PParabolic.FunctionSpaces.Evolution.HPath D a c} {zB zV : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho}
    {dB dV : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hB : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P zB dB)
    (hV : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp Q zV dV)
    (hrawB : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c) B GB)
    (hrawV : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c) V GV)
    (hEB : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c B GB) (hEV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V GV)
    (hPB : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B (x,t.val))
    (hPV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (Q.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t.val))
    (hGB : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((zB t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => GB (x,t.val))
    (hGV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((zV t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => GV (x,t.val))
    (q : PParabolic.FunctionSpaces.ValueLp D) (Z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hZv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => ((-P-Q).interior t-q) x)
    (hZg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => -(zB t).val.snd x-(zV t).val.snd x)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ 1 χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ D)
    (hone : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 < (Z t).val.fst x → χ x = 1) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((-P-Q) t) q ≤
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((-P-Q) s) q := by
  obtain ⟨w, hw, hwH, hwG⟩ := Wiener.LocalEnergy.Degenerate.plateau_cutoff_positivePart hn p ho hb hp
    (-P-Q) q Z hZ hZv χ hχ hcχ hsχ hone
  have hwpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (w t).scalarLp x := by
    filter_upwards [hwH] with t ht
    filter_upwards [(w t).toValueLp_ae hp,
      Lp.coeFn_posPart ((-P-Q).interior t-q)] with x hx hpos
    rw [← hx, ht, hpos]
    exact le_max_right _ _
  have hresB := PParabolic.Regularity.Internal.LocalEnergy.Singular.raw_full_energy_residual_nonneg hp hac hB hrawB hEB hPB hGB w hw hwpos
  have hresV := PParabolic.Regularity.Internal.LocalEnergy.Singular.raw_full_energy_residual_nonneg hp hac hV hrawV hEV hPV hGV w hw hwpos
  have hpair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, (-dB t-dV t) (w t) ≤ 0 := by
    filter_upwards [hresB, hresV, hwG, hZg] with t hrB hrV hg hzg
    have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zB t).val.snd x))
          ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zV t).val.snd x))
          ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0 := by
      rw [← integral_add
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zB t).val.snd) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zV t).val.snd) (Lp.memLp (w t).gradientLp))]
      apply integral_nonpos_of_ae
      filter_upwards [hg, hzg] with x hx hzx
      rw [← inner_add_left, hx]
      simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq]
      split_ifs
      · rw [hzx]
        have hm := PParabolic.Equation.Internal.pFlux_monotone p ((zB t).val.snd x) (-(zV t).val.snd x)
        rw [PParabolic.Equation.Internal.Evolution.pFlux_neg, sub_neg_eq_add, sub_neg_eq_add] at hm
        have he : -(zB t).val.snd x-(zV t).val.snd x =
            -((zB t).val.snd x+(zV t).val.snd x) := by abel
        rw [he, inner_neg_right]
        exact neg_nonpos.mpr hm
      · simp only [Pi.zero_apply, inner_zero_right, le_refl]
    change -dB t (w t)-dV t (w t) ≤ 0
    linarith only [hrB, hrV, hflux]
  obtain ⟨_, htime⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hac (-P-Q) q
    (hB.2.1.neg.sub hV.2.1) hw
    ((hB.2.2.2.neg hp).sub hp hV.2.2.2 hB.2.1.neg hV.2.1) hwH
  intro s t hst
  have hEt := htime s t hst
  have hi : (∫ τ, (-dB τ-dV τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  exact sub_nonpos.mp (hEt.trans_le hi)

end Wiener.LocalEnergy.Degenerate
