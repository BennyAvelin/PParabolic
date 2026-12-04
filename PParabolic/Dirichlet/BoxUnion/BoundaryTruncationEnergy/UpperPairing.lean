/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Convex
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
public import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.NodeDifference
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

private theorem sourceA4_norm_toLp_eq_lpNorm
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    {μ : Measure α} {q : ℝ≥0∞} {f : α → X}
    (hf : MemLp f q μ) : ‖hf.toLp f‖ = lpNorm f q μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable]

private theorem sourceA4_tendsto_lpNorm_of_strong
    {ι : Type*} {l : Filter ι} {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : ι → α → X} {z : α → X} (hf : ∀ i, MemLp (f i) q μ)
    (hz : MemLp z q μ)
    (h : Tendsto (fun i => eLpNorm (f i - z) q μ) l (𝓝 0)) :
    Tendsto (fun i => lpNorm (f i) q μ) l (𝓝 (lpNorm z q μ)) := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf z hz).2 h
  simpa only [sourceA4_norm_toLp_eq_lpNorm] using ht.norm

private theorem sourceA4_tendsto_integral_norm_dual_pairing_sub_of_strong
    {ι : Type*} {l : Filter ι} {X : Type*} {b c : ℝ}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent)
    {d : PParabolic.FunctionSpaces.Evolution.Time b c → StrongDual ℝ X} {w : PParabolic.FunctionSpaces.Evolution.Time b c → X}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c))
    {F : ι → PParabolic.FunctionSpaces.Evolution.Time b c → X}
    {G : ι → PParabolic.FunctionSpaces.Evolution.Time b c → StrongDual ℝ X}
    (hF : ∀ i, MemLp (F i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c))
    (hG : ∀ i, MemLp (G i) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c))
    (hFlim : Tendsto (fun i => eLpNorm (F i - w) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b c)) l (𝓝 0))
    (hGlim : Tendsto (fun i => eLpNorm (G i - d) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b c)) l (𝓝 0)) :
    Tendsto (fun i => ∫ t, ‖G i t (F i t) - d t (w t)‖
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c) l (𝓝 0) := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hFn := sourceA4_tendsto_lpNorm_of_strong p.q_one_lt.le hF hw hFlim
  have hF0 : Tendsto (fun i => lpNorm (F i-w) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b c)) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero,
      toReal_eLpNorm ((hF _).sub hw).aestronglyMeasurable] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hFlim
  have hG0 : Tendsto (fun i => lpNorm (G i-d) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b c)) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero,
      toReal_eLpNorm ((hG _).sub hd).aestronglyMeasurable] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hGlim
  have hlim : Tendsto (fun i =>
      lpNorm (G i-d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c) *
          lpNorm (F i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c) +
        lpNorm d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c) *
          lpNorm (F i-w) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c)) l (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      (hG0.mul hFn).add (hF0.const_mul (lpNorm d p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b c)))
  apply squeeze_zero (fun i => integral_nonneg fun t => norm_nonneg _) _ hlim
  intro i
  have hi₁ : Integrable (fun t => ‖(G i-d) t‖ * ‖F i t‖)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b c) :=
    ((hG i).sub hd).norm.integrable_mul (hF i).norm
  have hi₂ : Integrable (fun t => ‖d t‖ * ‖(F i-w) t‖)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b c) :=
    hd.norm.integrable_mul ((hF i).sub hw).norm
  have hi := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hG i) (hF i)).sub
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hw)
  calc
    _ ≤ ∫ t, ‖(G i-d) t‖ * ‖F i t‖ + ‖d t‖ * ‖(F i-w) t‖
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c := by
      apply integral_mono_ae hi.norm (hi₁.add hi₂)
      exact Eventually.of_forall fun t => by
        have he : G i t (F i t) - d t (w t) =
            (G i t-d t) (F i t) + d t (F i t-w t) := by
          simp only [sub_apply, map_sub]
          ring
        change ‖G i t (F i t) - d t (w t)‖ ≤
          ‖G i t-d t‖ * ‖F i t‖ + ‖d t‖ * ‖F i t-w t‖
        rw [he]
        exact (norm_add_le _ _).trans (add_le_add
          ((G i t-d t).le_opNorm _) ((d t).le_opNorm _))
    _ = (∫ t, ‖(G i-d) t‖ * ‖F i t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c) +
        (∫ t, ‖d t‖ * ‖(F i-w) t‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c) := integral_add hi₁ hi₂
    _ ≤ _ := by
      have h₁ := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_mul_norm_le_time_Lp p ((hG i).sub hd) (hF i)
      have h₂ := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_mul_norm_le_time_Lp p hd ((hF i).sub hw)
      simp only [toReal_eLpNorm ((hG i).sub hd).aestronglyMeasurable,
        toReal_eLpNorm (hF i).aestronglyMeasurable,
        toReal_eLpNorm hd.aestronglyMeasurable,
        toReal_eLpNorm ((hF i).sub hw).aestronglyMeasurable] at h₁ h₂
      exact add_le_add h₁ h₂

private theorem sourceA4_tendsto_integral_test_mul_dual_pairing_of_strong
    {ι : Type*} {l : Filter ι} {X : Type*} {b c : ℝ}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent)
    {d : PParabolic.FunctionSpaces.Evolution.Time b c → StrongDual ℝ X} {w : PParabolic.FunctionSpaces.Evolution.Time b c → X}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c))
    {F : ι → PParabolic.FunctionSpaces.Evolution.Time b c → X}
    {G : ι → PParabolic.FunctionSpaces.Evolution.Time b c → StrongDual ℝ X}
    (hF : ∀ i, MemLp (F i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c))
    (hG : ∀ i, MemLp (G i) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b c))
    (hFlim : Tendsto (fun i => eLpNorm (F i-w) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b c)) l (𝓝 0))
    (hGlim : Tendsto (fun i => eLpNorm (G i-d) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b c)) l (𝓝 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time b c, φ t.val * G i t (F i t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c) l
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time b c, φ t.val * d t (w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  have hbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b c ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c, ‖φ t.val‖ ≤ C :=
    Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩
  have hmeas : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time b c => φ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b c) := (hφ.comp continuous_subtype_val).aestronglyMeasurable
  have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hw
  have hiG (i) := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hG i) (hF i)
  have hnorm := sourceA4_tendsto_integral_norm_dual_pairing_sub_of_strong
    p hd hw hF hG hFlim hGlim
  have hz : Tendsto (fun i => ‖(∫ t : PParabolic.FunctionSpaces.Evolution.Time b c,
      φ t.val * G i t (F i t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c) -
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b c, φ t.val * d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c‖)
      l (𝓝 0) := by
    apply squeeze_zero (fun i => norm_nonneg _) _ (by simpa only [mul_zero] using hnorm.const_mul C)
    intro i
    rw [← integral_sub ((hiG i).bdd_mul hmeas hbound) (hi.bdd_mul hmeas hbound)]
    calc
      _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b c,
          ‖φ t.val * G i t (F i t) - φ t.val * d t (w t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c := norm_integral_le_integral_norm _
      _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b c, C * ‖G i t (F i t) - d t (w t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c := by
        apply integral_mono_ae
          (((hiG i).bdd_mul hmeas hbound).sub (hi.bdd_mul hmeas hbound)).norm
          (((hiG i).sub hi).norm.const_mul C)
        filter_upwards [hbound] with t ht
        simp only [Pi.sub_apply]
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hz

private theorem abstractPathDifferenceQuotient_eq_primitive
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} (hbt : b < T) (j : V →L[ℝ] H)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H))
    {p : PParabolic.Exponent} {f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) :
    h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) =
      PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hbt hδ hh hsmall f t := by
  let s := PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)
  let r := PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t
  have hsr : s.val ≤ r.val := by exact le_add_of_nonneg_right hh.le
  have hp := hinc s r hsr
  have hprim := PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt
    (hf.integrable p.dual.q_one_lt.le) s r hsr
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient, map_sub]
  rw [hp, hprim]

/-- Strong convergence of actual upper tests supplies the upper quotient pairing limit. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_upper_pairing_of_graph_convergence
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 < T)
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D) (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {p : PParabolic.Exponent} {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Z t) - PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (Z s) =
        ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V} (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {ρ : ℝ} (hρ : 0 < ρ) {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hs : ∀ i, h i < ρ) (ht : Tendsto h l (𝓝 0))
    (R : ι → PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → V)
    (hR : ∀ i, MemLp (R i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)))
    (hRlim : Tendsto (fun i => eLpNorm (R i - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) l (𝓝 0)) :
    Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j Z hρ (hh i) (hs i) t (R i t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) l
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ),
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) := by
  let Q := fun i => PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j Z hρ (hh i) (hs i)
  have hq (i : ι) : Q i = PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient
      (b := 0) (T := T) hT hρ (hh i) (hs i) f := by
    funext t
    exact Wiener.Resolutivity.Dirichlet.abstractPathDifferenceQuotient_eq_primitive hT j Z hf hinc hρ (hh i) (hs i) t
  have hQ (i : ι) : MemLp (Q i) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) := by
    rw [hq i]
    exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_primitiveDifferenceQuotient p.dual hT hρ hf (hh i) (hs i)
  have hlim := (PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient_pairing_limits hT j Z hf hinc hw hρ hh hs ht
    (φ := fun _ => 1) continuous_const).2.2
  have hres := Wiener.Resolutivity.Dirichlet.sourceA4_tendsto_integral_test_mul_dual_pairing_of_strong p
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hρ hf) (PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hρ hw)
    hR hQ hRlim hlim (φ := fun _ => 1) continuous_const
  simpa only [one_mul, Q] using hres

end Wiener.Resolutivity.Dirichlet
end
