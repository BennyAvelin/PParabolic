/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.BoundedOpenEnergyPath
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.ZeroExtensionRestriction
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalCompactSupport
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
public import PParabolic.FunctionSpaces.TimeDependent.TimeDifferenceQuotients
import PParabolic.FunctionSpaces.TimeDependent.SourcePositivePartDistributionalIdentity
public import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Equation.Scaling.Reception.TimeTranslation
public import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
public import PParabolic.Analysis.StrongDualNormedSpace
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.JointTest
import PParabolic.Existence.Reaction.HorizonRestriction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Ordered smooth lifts over a bounded open domain. -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_NAG_Convex {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_NS_Convex {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceMixedGraph_CS_Convex {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : CompleteSpace (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

private theorem sourceMixedInclusion_positivePart {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (z : PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z) =
      Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) := by
  apply Lp.ext
  have hz : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z = z.val.snd := rfl
  filter_upwards [(PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD z).1,
    Lp.coeFn_posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)] with x hx hp
  change (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD z).val.snd x =
    (Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)) x
  calc
    _ = max (z.val.snd x) 0 := hx
    _ = max ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) x) 0 := by rw [hz]
    _ = (Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z)) x := hp.symm

private theorem sourceA4_positivePart_memLp {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (hT : 0 < T) {u : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have hPcont := (PParabolic.FunctionSpaces.Internal.source_A5_positivePart_continuity hn p hD T hT).1
  have hsm : AEStronglyMeasurable
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := hPcont.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)‖ ≤ ‖u t‖ := by
    filter_upwards [] with t
    exact (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart_spec hn p hD (u t)).2.2.2
  exact hu.of_le hsm hbound

private theorem source_ae_real_of_time {b T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → P x := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hP
  exact (ae_restrict_iff' measurableSet_Ioo).mp hi

private theorem source_ae_real_restriction {a c : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a c ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, P t.val := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo a c), P x := ae_restrict_of_ae hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi

/-- The literal forward difference quotient of the Lions–Magenes representative,
viewed in the original source dual. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) {δ h : ℝ} (hδ : 0 < δ)
    (hh : 0 < h) (hsmall : h < δ) :
    PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
  fun t => h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
    (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))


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

def _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (PParabolic.Space n)} {T : ℝ} (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) {δ h : ℝ} (hδ : 0 < δ)
    (hh : 0 < h) (hsmall : h < δ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)) : StrongDual ℝ V :=
  h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
    (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))


theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient_pairing_limits
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 < T)
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {p : PParabolic.Exponent} {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {δ : ℝ} (hδ : 0 < δ) {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ)
    (ht : Tendsto h l (𝓝 0)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ),
      φ t.val * PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j U hδ (hh i) (hsmall i) t
        (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) l
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) ∧
    Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ),
      φ t.val * PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j U hδ (hh i) (hsmall i) t
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) l
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) ∧
    Tendsto (fun i => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j U hδ (hh i) (hsmall i) t -
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) l (𝓝 0) := by
  let q (i : ι) : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) → StrongDual ℝ V :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j U hδ (hh i) (hsmall i)
  have hq (i : ι) : q i = PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient
      (b := 0) (T := T) hT hδ (hh i) (hsmall i) f := by
    funext t
    exact Wiener.Resolutivity.Dirichlet.abstractPathDifferenceQuotient_eq_primitive hT j U hf hinc
      hδ (hh i) (hsmall i) t
  have hqmem (i : ι) : MemLp (q i) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
    rw [hq i]
    exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_primitiveDifferenceQuotient p.dual hT hδ hf
      (hh i) (hsmall i)
  have hqconv0 := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_primitiveDifferenceQuotient_sub
    p.dual hT hδ hf hh hsmall ht
  have hqconv : Tendsto (fun i => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) => q i t - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) l (𝓝 0) := by
    convert hqconv0 using 1
    funext i
    apply eLpNorm_congr_ae
    exact Eventually.of_forall fun t => by rw [hq i]
  have hfi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hf
  have hwi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw
  have hconst : Tendsto (fun _ : ι => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) => PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t -
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) l (𝓝 0) := by
    simp only [sub_self, eLpNorm_zero']
    exact tendsto_const_nhds
  have hleftLimit := Wiener.Resolutivity.Dirichlet.sourceA4_tendsto_integral_test_mul_dual_pairing_of_strong
    (ι := ι) (l := l) (X := V) (b := 0+δ) (c := T-δ) p
    (d := PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f) (w := PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w)
    (F := fun _ => PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w) (G := q)
    hfi hwi (fun _ => hwi) hqmem hconst hqconv hφ
  have hrightLimit := Wiener.Resolutivity.Dirichlet.sourceA4_tendsto_integral_test_mul_dual_pairing_of_strong
    (ι := ι) (l := l) (X := V) (b := 0+δ) (c := T-δ) p
    (d := PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f) (w := PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w)
    (F := fun i => PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) w)
    (G := q)
    hfi hwi (fun i => PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hδ hw
      (hh i) (hsmall i)) hqmem
    (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub p hδ hw hh hsmall ht)
    hqconv hφ
  exact ⟨hleftLimit, hrightLimit, hqconv⟩


private theorem sourceA4_supporting_bounds {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (x y : PParabolic.FunctionSpaces.ValueLp D) (wx wy : PParabolic.MixedGraph p hD)
    (hx : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD wx = Lp.posPart x)
    (hy : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD wy = Lp.posPart y) :
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (x-y) wy ≤
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy x 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy y 0 ∧
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy x 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy y 0 ≤
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (x-y) wx := by
  have hl := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds y (0 : PParabolic.FunctionSpaces.ValueLp D) (x-y)).1
  have hu := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds x (0 : PParabolic.FunctionSpaces.ValueLp D) (y-x)).1
  rw [add_sub_cancel] at hl hu
  rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative_apply, real_inner_comm] at hl hu
  have hneg : inner ℝ (y-x) (Lp.posPart (x-(0 : PParabolic.FunctionSpaces.ValueLp D))) =
      -inner ℝ (x-y) (Lp.posPart (x-(0 : PParabolic.FunctionSpaces.ValueLp D))) := by
    rw [← neg_sub x y, inner_neg_left]
  rw [hneg] at hu
  constructor
  · change inner ℝ (x-y) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD wy) ≤ _
    have hy' : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD wy = Lp.posPart (y-(0 : PParabolic.FunctionSpaces.ValueLp D)) := by
      simpa only [sub_zero] using hy
    rw [hy']
    linarith
  · change _ ≤ inner ℝ (x-y) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD wx)
    have hx' : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD wx = Lp.posPart (x-(0 : PParabolic.FunctionSpaces.ValueLp D)) := by
      simpa only [sub_zero] using hx
    rw [hx']
    linarith

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_differenceQuotient_bounds {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD}
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) =
        Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD U hδ hh hsmall t
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ≤
          (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ∧
        (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ≤
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD U hδ hh hsmall t
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) := by
  let P : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo 0 T,
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w ⟨x,hx⟩) =
      Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨x,hx⟩))
  have hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t.val := by
    filter_upwards [hshared] with t ht
    intro hx
    exact ht
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
    filter_upwards [Wiener.Resolutivity.Dirichlet.source_ae_real_of_time hP] with x hx
    by_cases hmem : x ∈ Ioo 0 T
    · exact hx hmem
    · intro hbad
      exact False.elim (hmem hbad)
  have hshift : ∀ᵐ x ∂(volume : Measure ℝ), P (x+h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hreal
  have hbase := Wiener.Resolutivity.Dirichlet.source_ae_real_restriction (a := 0+δ) (c := T-δ) hreal
  have hnext := Wiener.Resolutivity.Dirichlet.source_ae_real_restriction (a := 0+δ) (c := T-δ) hshift
  filter_upwards [hbase,hnext] with t ht hs
  have hy := ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
  have hx := hs (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t).property
  have hbound := Wiener.Resolutivity.Dirichlet.sourceA4_supporting_bounds hD
    (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
    (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))
    (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)
    (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) hx hy
  have hdiv := And.intro
    (div_le_div_of_nonneg_right hbound.1 hh.le)
    (div_le_div_of_nonneg_right hbound.2 hh.le)
  simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient,
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, map_smul, smul_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm] using hdiv

private theorem sourceA4_integral_dual_apply
    {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure α} {g : α → StrongDual ℝ V}
    (hg : Integrable g μ) (v : V) :
    (∫ x, g x ∂μ) v = ∫ x, g x v ∂μ :=
  ContinuousLinearMap.integral_apply hg v

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_hinc_pairing
    {α V H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure α} {f : α → StrongDual ℝ V}
    (hf : Integrable f μ) (j : V →L[ℝ] H) (x y : H)
    (h : PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j x -
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j y = ∫ a, f a ∂μ)
    (v : V) :
    (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (x-y)) v = ∫ a, f a v ∂μ := by
  calc
    _ = (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j x -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j y) v := by
      simp only [map_sub, sub_apply]
    _ = (∫ a, f a ∂μ) v := congrArg (fun q : StrongDual ℝ V => q v) h
    _ = ∫ a, f a v ∂μ := Wiener.Resolutivity.Dirichlet.sourceA4_integral_dual_apply hf v

private theorem sourceA4_realConvexBounds (a b : ℝ) :
    max a 0 * (b-a) ≤
        (1 / 2 : ℝ) * (max b 0)^2 - (1 / 2 : ℝ) * (max a 0)^2 ∧
      (1 / 2 : ℝ) * (max b 0)^2 - (1 / 2 : ℝ) * (max a 0)^2 ≤
        max b 0 * (b-a) := by
  have hl := PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy_remainder_bounds a (b-a)
  have hu := PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy_remainder_bounds b (a-b)
  constructor
  · have hab : a + (b-a) = b := by ring
    rw [hab] at hl
    have hl' : 0 ≤
        (1 / 2 : ℝ) * (max b 0)^2 - (1 / 2 : ℝ) * (max a 0)^2 -
          max a 0 * (b-a) := by
      simpa only [PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy] using hl.1
    nlinarith
  · have hba : b + (a-b) = a := by ring
    rw [hba] at hu
    have hu' : 0 ≤
        (1 / 2 : ℝ) * (max a 0)^2 - (1 / 2 : ℝ) * (max b 0)^2 -
          max b 0 * (a-b) := by
      simpa only [PParabolic.Analysis.Internal.Analysis.scalarPositivePartEnergy] using hu.1
    nlinarith

private theorem sourceA4_HConvexBounds {n : ℕ} {D : Set (PParabolic.Space n)}
    (x y : PParabolic.FunctionSpaces.ValueLp D) :
    inner ℝ (x-y) (Lp.posPart y) ≤
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy x 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy y 0 ∧
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy x 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy y 0 ≤
        inner ℝ (x-y) (Lp.posPart x) := by
  have hl := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds y 0 (x-y)).1
  have hu := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds x 0 (y-x)).1
  rw [add_sub_cancel] at hl hu
  rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative_apply, real_inner_comm] at hl hu
  have hneg : inner ℝ (y-x) (Lp.posPart x) =
      -inner ℝ (x-y) (Lp.posPart x) := by
    rw [← neg_sub x y, inner_neg_left]
  have hl' : 0 ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy x 0 -
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy y 0 - inner ℝ (x-y) (Lp.posPart y) := by
    simpa only [sub_zero] using hl
  have hu' : 0 ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy y 0 -
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy x 0 - -inner ℝ (x-y) (Lp.posPart x) := by
    simpa only [sub_zero, hneg] using hu
  constructor <;> nlinarith

/-- First step of the positive-part chain rule: the Lions–Magenes representative
carries a continuous positive-part energy, the positive part is in the Bochner space, and
the convex forward quotient is the quotient of the literal V-star primitive
with its pointwise lower and upper supporting bounds. -/
private theorem sourceA4_step1_of_rep {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ} (hT : 0 < T)
    {u : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    Continuous (fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0) ∧
      MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)) =
          Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      (∀ {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ),
        ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD U hδ hh hsmall t
              (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ
                (fun τ => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u τ)) t) ≤
            (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ∧
          (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ≤
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD U hδ hh hsmall t
              (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall
                (fun τ => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u τ)) t)) := by
  have hw : MemLp (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := sourceA4_positivePart_memLp hn p hD hT hu
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.FunctionSpaces.Internal.sourceMixedPositivePart hn p hD (u t)) =
        Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [hAE] with t ht
    rw [sourceMixedInclusion_positivePart hn p hD (u t), ht]
  exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U 0, hw, hshared,
    fun hδ hh hsmall => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_differenceQuotient_bounds hD U hshared hδ hh hsmall⟩


variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {T : ℝ}

private theorem sourceA4_integrable_test_mul {a c : ℝ} {g : PParabolic.FunctionSpaces.Evolution.Time a c → ℝ}
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) :
    Integrable (fun t => ψ t.val * g t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact hg.bdd_mul (hψ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

private theorem sourceA4_integrable_zeroExtend {g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    Integrable (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) volume := by
  have hcoe (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) :
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g t.val = g t := by
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]
  have hi : Integrable (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g)
      (volume.restrict (Ioo 0 T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff.mpr
    simpa only [Function.comp_def, hcoe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hg
  have hind : (Ioo 0 T).indicator (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) =
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g := by
    funext x
    by_cases hx : x ∈ Ioo 0 T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_neg hx]
  rw [← hind]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hi

private theorem sourceA4_integral_real_eq_time {a c : ℝ} (g : ℝ → ℝ)
    (hg : ∀ x, x ∉ Ioo a c → g x = 0) :
    (∫ x, g x) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  calc
    (∫ x, g x) = ∫ x in Ioo a c, g x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c :=
      (integral_subtype_comap measurableSet_Ioo g).symm

private theorem sourceA4_integral_zeroExtend_test {g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    {ψ : ℝ → ℝ} (hs : support ψ ⊆ Ioo 0 T) :
    (∫ x, ψ x * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g x) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  rw [sourceA4_integral_real_eq_time
    (fun x => ψ x * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g x) (fun x hx => by
      have hnot : x ∉ support ψ := fun hm => hx (hs hm)
      rw [notMem_support.mp hnot]
      simp)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]

private theorem sourceA4_integrable_energyTime
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  let E : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ) :=
    ⟨fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0,
      PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U 0⟩
  obtain ⟨C, hC⟩ := (isCompact_range E.continuous).isBounded.exists_norm_le
  have hcont := E.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed 0 T)
  exact (integrable_const C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))

private theorem sourceA4_exists_test_margin {φ : ℝ → ℝ}
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo 0 T) (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ T-δ ∧ tsupport φ ⊆ Ioo (0+δ) (T-δ) := by
  obtain ⟨a, ha, hla⟩ := hc.exists_forall_le'
    (continuous_id.sub continuous_const).continuousOn
    (fun x hx => sub_pos.mpr (hs hx).1)
  obtain ⟨z, hz, hlz⟩ := hc.exists_forall_le'
    (continuous_const.sub continuous_id).continuousOn
    (fun x hx => sub_pos.mpr (hs hx).2)
  let δ : ℝ := min (min a z / 2) (T/4)
  have hmin : 0 < min a z := lt_min ha hz
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδa : δ < a := by
    have hδle : δ ≤ min a z / 2 := min_le_left _ _
    have hmina : min a z ≤ a := min_le_left _ _
    nlinarith
  have hδz : δ < z := by
    have hδle : δ ≤ min a z / 2 := min_le_left _ _
    have hminz : min a z ≤ z := min_le_right _ _
    nlinarith
  have hδT : δ ≤ T/4 := min_le_right _ _
  refine ⟨δ, hδ, ?_, ?_⟩
  · linarith
  · intro x hx
    have h₁ : a ≤ x := by
      have h₁ := hla x hx
      change a ≤ x - 0 at h₁
      simpa only [sub_zero] using h₁
    have h₂ := hlz x hx
    change z ≤ T-x at h₂
    constructor <;> linarith

private theorem sourceA4_exists_test_margin_basic {φ : ℝ → ℝ}
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo 0 T) (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ tsupport φ ⊆ Ioo (0+δ) (T-δ) := by
  obtain ⟨δ, hδ, _hδT, hsδ⟩ := sourceA4_exists_test_margin hc hs hT
  exact ⟨δ, hδ, hsδ⟩

private theorem sourceA4_integral_innerProfile {δ : ℝ} (hδ : 0 < δ)
    (g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) {ψ : ℝ → ℝ}
    (hs : support ψ ⊆ Ioo (0+δ) (T-δ)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  calc
    _ = ∫ x, ψ x * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g x := by
      symm
      rw [sourceA4_integral_real_eq_time
        (a := 0+δ) (c := T-δ)
        (fun x => ψ x * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g x)
        (fun x hx => by
          have hnot : x ∉ support ψ := fun hm => hx (hs hm)
          rw [notMem_support.mp hnot]
          simp)]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        have ht : t.val ∈ Ioo 0 T := (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
        change ψ t.val * (if hx : t.val ∈ Ioo 0 T then g ⟨t.val, hx⟩ else 0) =
          ψ t.val * g (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)
        rw [dif_pos ht]
        congr 2
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T :=
      sourceA4_integral_zeroExtend_test (g := g)
        (hs.trans (fun _ hx => ⟨by linarith [hx.1, hδ], by linarith [hx.2, hδ]⟩))

private theorem sourceA4_integrable_scalarEnergyQuotient
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hsmall : h < δ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) => ψ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
  let sc : Set.Icc (0+δ) (T-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := fun t =>
    ⟨t.val+h, by constructor <;> linarith [t.property.1, t.property.2, hδ, hh, hsmall]⟩
  let bc : Set.Icc (0+δ) (T-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := fun t =>
    ⟨t.val, by constructor <;> linarith [t.property.1, t.property.2, hδ]⟩
  have hsc : Continuous sc :=
    (continuous_subtype_val.add continuous_const).subtype_mk _
  have hbc : Continuous bc := continuous_subtype_val.subtype_mk _
  let E : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → ℝ := fun t =>
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0
  have hE : Continuous E := PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U 0
  let G : C(Set.Icc (0+δ) (T-δ), ℝ) :=
    ⟨fun t => ψ t.val * ((E (sc t)-E (bc t))/h),
      (hψ.comp continuous_subtype_val).mul
        (((hE.comp hsc).sub (hE.comp hbc)).div_const h)⟩
  let proj : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) → Set.Icc (0+δ) (T-δ) :=
    fun t => ⟨t.val, t.property.1.le, t.property.2.le⟩
  have hproj : Continuous proj := continuous_subtype_val.subtype_mk _
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) => ψ t.val *
      ((E (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
        E (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) / h)) =
      fun t => G (proj t) := by
    funext t
    have hs : sc (proj t) = PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t := by
      apply Subtype.ext
      rfl
    have hb : bc (proj t) = PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t) := by
      apply Subtype.ext
      rfl
    change ψ t.val * ((E (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
      E (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) / h) =
        ψ t.val * ((E (sc (proj t))-E (bc (proj t))) / h)
    rw [hs, hb]
  obtain ⟨C, hC⟩ := (isCompact_range G.continuous).isBounded.exists_norm_le
  rw [heq]
  exact (integrable_const C).mono' (G.continuous.comp hproj).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (proj t)))

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_scalar_middle_limit
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo 0 T) {δ : ℝ} (hδ : 0 < δ)
    (hsδ : tsupport φ ⊆ Ioo (0+δ) (T-δ))
    {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ)
    (ht : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh i) (hsmall i) t)) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h i)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) l
      (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, deriv φ t.val *
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))) := by
  let g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ := fun t =>
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0
  let f : ℝ → ℝ := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g
  have hf := Wiener.Resolutivity.Dirichlet.sourceA4_integrable_zeroExtend (Wiener.Resolutivity.Dirichlet.sourceA4_integrable_energyTime U)
  have hright : Tendsto h l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hh⟩
  have hreal := (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_differenceQuotient hf hφ hc).comp hright
  have hrealTime : Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ),
      φ t.val * ((f (t.val+h i)-f t.val)/h i)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) l
      (𝓝 (-∫ x, deriv φ x * f x)) := by
    convert hreal using 1
    funext j
    symm
    apply Wiener.Resolutivity.Dirichlet.sourceA4_integral_real_eq_time
    intro x hx
    have hnot : x ∉ support φ := fun hm =>
      hx (hsδ ((subset_closure : support φ ⊆ tsupport φ) hm))
    rw [notMem_support.mp hnot]
    simp
  have heq (i : ι) :
      (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        φ t.val * ((f (t.val+h i)-f t.val)/h i)) =
      (fun t => φ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh i) (hsmall i) t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h i)) := by
    funext t
    have hm₁ : t.val+h i ∈ Ioo 0 T :=
      (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ (hh i) (hsmall i) t).property
    have hm₂ : t.val ∈ Ioo 0 T := (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
    simp only [f, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos hm₁, dif_pos hm₂]
    dsimp only [g]
    have hsft : PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t.val+h i, hm₁⟩ =
        PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh i) (hsmall i) t := by
      apply Subtype.ext
      rfl
    have hbtm : PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t.val, hm₂⟩ =
        PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t) := by
      apply Subtype.ext
      rfl
    rw [hsft, hbtm]
  have htime := hrealTime.congr' (Eventually.of_forall fun i => by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => congrFun (heq i) t)
  have hsderiv : support (deriv φ) ⊆ Ioo 0 T := support_deriv_subset.trans hs
  have htest := Wiener.Resolutivity.Dirichlet.sourceA4_integral_zeroExtend_test
    (g := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0) hsderiv
  have hlimit : -(∫ x, deriv φ x * f x) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, deriv φ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    rw [htest]
  simpa only [hlimit] using htime

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_abstractQuotient_memLp
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 < T)
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {p : PParabolic.Exponent} {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j U hδ hh hsmall t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
  have hq : (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient j U hδ hh hsmall t) =
      PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f := by
    funext t
    exact Wiener.Resolutivity.Dirichlet.abstractPathDifferenceQuotient_eq_primitive hT j U hf hinc hδ hh hsmall t
  have hprim := PParabolic.FunctionSpaces.Internal.Evolution.memLp_primitiveDifferenceQuotient p.dual hT hδ hf hh hsmall
  exact (memLp_congr_ae (Eventually.of_forall (congrFun hq))).mpr hprim

private theorem abstractPathDifferenceQuotient_eq_scalar_average
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b T : ℝ} (j : V →L[ℝ] H) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, H))
    {p : PParabolic.Exponent} {f : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) (v : V) :
    (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))) v =
      h⁻¹ * ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) := by
  let s := PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)
  let r := PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t
  have hsr : s.val ≤ r.val := le_add_of_nonneg_right hh.le
  have hinc' := hinc s r hsr
  have hi : Integrable f (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s r) := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    exact (hf.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
  have hpair := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_hinc_pairing hi j (U r) (U s) hinc' v
  have hq : (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U r-U s)) v =
      h⁻¹ * ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U r-U s)) v) := by
    simp only [smul_apply, smul_eq_mul]
  rw [hq, hpair]

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_integrated_difference_quotient_sandwich
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {T : ℝ} (hT : 0 < T)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T}
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    (J : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (hJ : J = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD)
    (hqmem_all : ∀ {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ),
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ hh hsmall t) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)))
    (hquot : ∀ {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ),
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ∀ v : PParabolic.MixedGraph p hD,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD U hδ hh hsmall t v =
          h⁻¹ * ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) :
    ∀ (φ : ℝ → ℝ) (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (_hc : HasCompactSupport φ) (_hs : tsupport φ ⊆ Ioo 0 T)
      (_hφpos : ∀ x, 0 ≤ φ x),
      ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ T-δ ∧
        tsupport φ ⊆ Ioo (0+δ) (T-δ) ∧
        ∀ (h : ℝ) (hh : 0 < h) (hsmall : h < δ),
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
            (h⁻¹ * ∫ τ, f τ (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
                (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
            ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ∧
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
            ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
            (h⁻¹ * ∫ τ, f τ (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
                (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
  intro φ hφ hc hs hφpos
  obtain ⟨δ, hδ, hinner, hsδ⟩ := Wiener.Resolutivity.Dirichlet.sourceA4_exists_test_margin hc hs hT
  refine ⟨δ, hδ, hinner, hsδ, ?_⟩
  intro h hh hsmall
  let q : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
    fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD U hδ hh hsmall t
  have hqmem0 := hqmem_all hδ hh hsmall
  have hqmem : MemLp q p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
    have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) => q t) =
        (fun t => PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ hh hsmall t) := by
      funext t
      simp only [q, PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient, PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient, hJ]
    simpa only [heq] using hqmem0
  have hwi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw
  have hws := PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hδ hw hh hsmall
  have hleft : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
      φ t.val * q t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
    Wiener.Resolutivity.Dirichlet.sourceA4_integrable_test_mul
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hqmem hwi) hφ.continuous
  have hright : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
      φ t.val * q t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
    Wiener.Resolutivity.Dirichlet.sourceA4_integrable_test_mul
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hqmem hws) hφ.continuous
  have hmid : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
      φ t.val * ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
    Wiener.Resolutivity.Dirichlet.sourceA4_integrable_scalarEnergyQuotient U hδ hh hsmall hφ.continuous
  have hpoint0 := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_differenceQuotient_bounds hD U hshared hδ hh hsmall
  have hpoint : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
      q t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ≤
          (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ∧
        (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ≤
          q t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) := by
    filter_upwards [hpoint0] with t ht
    constructor
    · simpa only [q] using ht.1
    · simpa only [q] using ht.2
  have hleftEq :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        (h⁻¹ * ∫ τ, f τ (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ),
        φ t.val * q t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      exact (congrArg (fun z : ℝ => φ t.val * z)
        (hquot hδ hh hsmall t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t))).symm
  have hrightEq :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        (h⁻¹ * ∫ τ, f τ (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ),
        φ t.val * q t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      exact (congrArg (fun z : ℝ => φ t.val * z)
        (hquot hδ hh hsmall t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t))).symm
  constructor
  · rw [hleftEq]
    apply integral_mono_ae hleft hmid
    filter_upwards [hpoint] with t ht
    exact mul_le_mul_of_nonneg_left ht.1 (hφpos t.val)
  · rw [hrightEq]
    apply integral_mono_ae hmid hright
    filter_upwards [hpoint] with t ht
    exact mul_le_mul_of_nonneg_left ht.2 (hφpos t.val)


private theorem sourceOrderedLift_testIdentity_zero
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ} (hT : 0 < T) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hincSource : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t (w t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst
    ext v
    have hi : Integrable f (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
      rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
      exact (hf.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
    calc
      _ = (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v := by
        simp only [PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply,
          sub_apply]
      _ = ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hincSource s t hst v
      _ = (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) v :=
        (sourceA4_integral_dual_apply hi v).symm
  let g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ := fun t => f t (w t)
  have hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    simpa only [g] using PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (d := f) (z := w) hf hw
  let Epath : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ) :=
    ⟨fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0,
      PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U 0⟩
  have htest : ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, g t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    intro φ hφ hc hs
    obtain ⟨δ, hδ, hsδ⟩ := sourceA4_exists_test_margin_basic hc hs hT
    let steps : ℕ → ℝ := fun k => (δ/2) * (1 / ((k : ℝ)+1))
    have hstep (k : ℕ) : 0 < steps k := by
      dsimp only [steps]
      exact mul_pos (by positivity) (one_div_pos.mpr (by positivity))
    have hsmall (k : ℕ) : steps k < δ := by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hden : (1 : ℝ) ≤ (k : ℝ)+1 := by linarith
      have hinv : 1 / ((k : ℝ)+1) ≤ 1 :=
        (div_le_one (lt_of_lt_of_le zero_lt_one hden)).mpr hden
      have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ δ/2)
      dsimp only [steps]
      linarith
    have ht : Tendsto steps atTop (𝓝 0) := by
      simpa only [steps, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ/2)
    let J : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
    have hqmem (k : ℕ) : MemLp
        (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ (hstep k) (hsmall k) t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
      exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_abstractQuotient_memLp hT J U hf hinc hδ
        (hstep k) (hsmall k)
    have hqsource (k : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ))
        (z : PParabolic.MixedGraph p hD) :
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD U hδ (hstep k) (hsmall k) t z =
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ (hstep k) (hsmall k) t z := rfl
    have hpoint (k : ℕ) : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ (hstep k) (hsmall k) t
            (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ≤
          (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k ∧
        (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k ≤
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ (hstep k) (hsmall k) t
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hstep k) (hsmall k) w t) := by
      have hb := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_differenceQuotient_bounds hD U hshared hδ
        (hstep k) (hsmall k)
      filter_upwards [hb] with t ht
      constructor
      · rw [← hqsource k t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)]
        exact ht.1
      · rw [← hqsource k t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ
          (hstep k) (hsmall k) w t)]
        exact ht.2
    have hmiddleLimit {ψ : ℝ → ℝ} (hψ : Continuous ψ)
        (hψpos : ∀ x, 0 ≤ ψ x) :
        Tendsto (fun k => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ t.val *
          ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) atTop
          (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ t.val *
            PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) := by
      have houter := PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient_pairing_limits hT J U hf hinc hw
        hδ hstep hsmall ht hψ
      have hwi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw
      have hleft (k : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
          ψ t.val * PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ (hstep k) (hsmall k) t
            (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t))
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
        sourceA4_integrable_test_mul
          (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hqmem k) hwi) hψ
      have hright (k : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
          ψ t.val * PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ (hstep k) (hsmall k) t
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hstep k) (hsmall k) w t))
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
        sourceA4_integrable_test_mul
          (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hqmem k)
            (PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hδ hw
              (hstep k) (hsmall k))) hψ
      have hmid (k : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) => ψ t.val *
          ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k))
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
        sourceA4_integrable_scalarEnergyQuotient U hδ (hstep k) (hsmall k) hψ
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le houter.1 houter.2.1
      · intro k
        apply integral_mono_ae (hleft k) (hmid k)
        filter_upwards [hpoint k] with t ht
        exact mul_le_mul_of_nonneg_left ht.1 (hψpos t.val)
      · intro k
        apply integral_mono_ae (hmid k) (hright k)
        filter_upwards [hpoint k] with t ht
        exact mul_le_mul_of_nonneg_left ht.2 (hψpos t.val)
    let ψ₁ : ℝ → ℝ := fun x => max (φ x) 0
    let ψ₂ : ℝ → ℝ := fun x => max (-φ x) 0
    have hψ₁ : Continuous ψ₁ := hφ.continuous.max continuous_const
    have hψ₂ : Continuous ψ₂ := hφ.continuous.neg.max continuous_const
    have hψ₁pos (x : ℝ) : 0 ≤ ψ₁ x := le_max_right _ _
    have hψ₂pos (x : ℝ) : 0 ≤ ψ₂ x := le_max_right _ _
    have hsplit (x : ℝ) : φ x = ψ₁ x - ψ₂ x := by
      dsimp only [ψ₁, ψ₂]
      exact (max_zero_sub_max_neg_zero_eq_self (φ x)).symm
    have hsψ₁ : support ψ₁ ⊆ Ioo (0+δ) (T-δ) := by
      intro x hx
      have hφx : x ∈ support φ := by
        apply Function.mem_support.mpr
        intro hzero
        apply hx
        simp [ψ₁, hzero]
      exact hsδ (subset_tsupport φ hφx)
    have hsψ₂ : support ψ₂ ⊆ Ioo (0+δ) (T-δ) := by
      intro x hx
      have hφx : x ∈ support φ := by
        apply Function.mem_support.mpr
        intro hzero
        apply hx
        simp [ψ₂, hzero]
      exact hsδ (subset_tsupport φ hφx)
    have hprof (t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)) :
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) =
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g t := rfl
    have hmiddle₁ := hmiddleLimit hψ₁ hψ₁pos
    have hmiddle₂ := hmiddleLimit hψ₂ hψ₂pos
    have hlim₁ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₁ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₁ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change ψ₁ t.val * _ = ψ₁ t.val * _
        rw [hprof t]
    have hlim₂ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₂ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₂ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change ψ₂ t.val * _ = ψ₂ t.val * _
        rw [hprof t]
    have hmiddle₁' : Tendsto (fun k => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₁ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) atTop
        (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₁ t.val *
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) := by
      rw [← hlim₁]
      exact hmiddle₁
    have hmiddle₂' : Tendsto (fun k => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₂ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) atTop
        (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₂ t.val *
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) := by
      rw [← hlim₂]
      exact hmiddle₂
    have hmiddle₁orig : Tendsto (fun k => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₁ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) atTop
        (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ₁ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
      simpa only [sourceA4_integral_innerProfile hδ g hsψ₁] using hmiddle₁'
    have hmiddle₂orig : Tendsto (fun k => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₂ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) atTop
        (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ₂ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
      simpa only [sourceA4_integral_innerProfile hδ g hsψ₂] using hmiddle₂'
    have hp1 : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ψ₁ t.val * g t)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := sourceA4_integrable_test_mul hg hψ₁
    have hp2 : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ψ₂ t.val * g t)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := sourceA4_integrable_test_mul hg hψ₂
    have hpairSplit : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ₁ t.val * g t
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) -
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ₂ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
      rw [← integral_sub hp1 hp2]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change ψ₁ t.val * g t - ψ₂ t.val * g t = φ t.val * g t
        rw [hsplit, sub_mul]
    have hq1 (k : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        ψ₁ t.val * ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
      sourceA4_integrable_scalarEnergyQuotient U hδ (hstep k) (hsmall k) hψ₁
    have hq2 (k : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        ψ₂ t.val * ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
      sourceA4_integrable_scalarEnergyQuotient U hδ (hstep k) (hsmall k) hψ₂
    have hmidSigned : Tendsto (fun k => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) atTop
        (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
      have hsub := hmiddle₁orig.sub hmiddle₂orig
      have hseq (k : ℕ) :
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₁ t.val *
            ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) -
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₂ t.val *
            ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) =
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
            ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) := by
        rw [← integral_sub (hq1 k) (hq2 k)]
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by
          change ψ₁ t.val * _ - ψ₂ t.val * _ = φ t.val * _
          rw [hsplit, sub_mul]
      have hsub' := hsub.congr' (Eventually.of_forall hseq)
      simpa only [hpairSplit] using hsub'
    have hscalar := PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_scalar_middle_limit U hφ hc hs hδ hsδ
      hstep hsmall ht
    have hunique := tendsto_nhds_unique hmidSigned hscalar
    have hcomm :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, deriv φ t.val *
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by ring
    have hpaircomm : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * g t
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, g t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by ring
    linarith
  intro φ hφ hc hs
  simpa only [g] using htest hφ hc hs

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_timechain_test_parts_zero
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ} (hT : 0 < T) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hincSource : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) =
        Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    let J : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
    let hInc : Prop :=
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J (U t) -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J (U s) =
            ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t
    let hQmem : Prop :=
      ∀ {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ),
        MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ hh hsmall t) p.dual.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))
    let hQuot : Prop :=
      ∀ {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ),
        ∀ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ∀ v : PParabolic.MixedGraph p hD,
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD U hδ hh hsmall t v =
            h⁻¹ * ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
              (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
              (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)
    let hBounds : Prop :=
      ∀ {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ),
        ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD U hδ hh hsmall t
              (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ≤
            (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ∧
          (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ≤
            PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD U hδ hh hsmall t
              (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)
    let hIntegrated : Prop :=
        ∀ (φ : ℝ → ℝ) (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
          (_hc : HasCompactSupport φ) (_hs : tsupport φ ⊆ Ioo 0 T)
          (_hφpos : ∀ x, 0 ≤ φ x),
          ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ T-δ ∧
            tsupport φ ⊆ Ioo (0+δ) (T-δ) ∧
            ∀ (h : ℝ) (hh : 0 < h) (hsmall : h < δ),
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
                (h⁻¹ * ∫ τ, f τ (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
                  ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                    (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
                    (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
                ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
                  PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ∧
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
                ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
                  PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                    (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
              (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
                (h⁻¹ * ∫ τ, f τ (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)
                  ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
                    (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
                    (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))
    let hTranslations : Prop :=
        ∀ {δ : ℝ} (hδ : 0 < δ) {ι : Type*} {l : Filter ι} {h : ι → ℝ}
          (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ)
          (_ht : Tendsto h l (𝓝 0)) {φ : ℝ → ℝ} (_hφ : Continuous φ),
          Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ),
            φ t.val * PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ (hh i) (hsmall i) t
              (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) l
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) ∧
          Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ),
            φ t.val * PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ (hh i) (hsmall i) t
              (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) l
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
              PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) ∧
          Tendsto (fun i => eLpNorm
            (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
              PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ (hh i) (hsmall i) t -
                PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t)
            p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) l (𝓝 0)
    let hMiddle : Prop :=
        ∀ {φ : ℝ → ℝ} (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
          (_hc : HasCompactSupport φ) (_hs : tsupport φ ⊆ Ioo 0 T)
          {δ : ℝ} (hδ : 0 < δ)
          (_hsδ : tsupport φ ⊆ Ioo (0+δ) (T-δ))
          {ι : Type*} {l : Filter ι} {h : ι → ℝ}
          (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ)
          (_ht : Tendsto h l (𝓝 0)),
          Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
            ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh i) (hsmall i) t)) 0 -
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy
                (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h i)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) l
            (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, deriv φ t.val *
              PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)))
    hInc ∧ hQmem ∧ hQuot ∧ hBounds ∧ hIntegrated ∧ hTranslations ∧ hMiddle := by
  let J : PParabolic.MixedGraph p hD →L[ℝ] PParabolic.FunctionSpaces.ValueLp D := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  have hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst
    ext v
    have hi : Integrable f (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
      rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
      exact (hf.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
    calc
      _ = (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v := by
        simp only [J, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply,
          sub_apply]
      _ = ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hincSource s t hst v
      _ = (∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) v :=
        (Wiener.Resolutivity.Dirichlet.sourceA4_integral_dual_apply hi v).symm
  have hqmem_all : ∀ {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ),
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient J U hδ hh hsmall t) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
    intro δ h hδ hh hsmall
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_abstractQuotient_memLp hT J U hf hinc hδ hh hsmall
  have hquot : ∀ {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ),
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ∀ v : PParabolic.MixedGraph p hD,
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient hD U hδ hh hsmall t v =
          h⁻¹ * ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) := by
    intro δ h hδ hh hsmall t v
    let s := PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)
    let r := PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t
    have hsr : s.val ≤ r.val := le_add_of_nonneg_right hh.le
    have hscalar : inner ℝ (U r-U s) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
        ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s r := by
      simpa only [PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply,
        sub_apply, inner_sub_left] using hincSource s r hsr v
    simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4PathDifferenceQuotient, J, smul_apply, smul_eq_mul,
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply] using
        congrArg (fun x : ℝ => h⁻¹ * x) hscalar
  exact ⟨hinc, hqmem_all, hquot,
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_differenceQuotient_bounds hD U hshared,
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_integrated_difference_quotient_sandwich p hD hT hw hshared
      J rfl hqmem_all hquot,
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.abstractPositivePathQuotient_pairing_limits hT J U hf hinc hw,
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceA4_scalar_middle_limit U⟩

private theorem sourceOrderedLift_time_translation_norm_parts_zero
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ}
    {g : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hg : MemLp g p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    ∀ {δ : ℝ} (hδ : 0 < δ) {ι : Type*} {l : Filter ι}
      {h : ι → ℝ} (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ)
      (_ht : Tendsto h l (𝓝 0)),
      Tendsto (fun i => eLpNorm
        (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
          PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) g t -
            PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g t)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) l (𝓝 0) ∧
      Tendsto (fun i => eLpNorm
        (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
          PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) w t -
            PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) l (𝓝 0) := by
  intro δ hδ ι l h hh hsmall ht
  exact ⟨PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub
      p.dual hδ hg hh hsmall ht,
    PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub
      p hδ hw hh hsmall ht⟩

/-- The literal zero extension of one Bochner profile has its source membership,
its inside and outside values, and strong translation continuity on all of ℝ. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_zeroExtend_translation_parts_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) {b T : ℝ} (hbt : b < T)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) p.q volume ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t.val = f t) ∧
    (∀ t : ℝ, t ∉ Ioo b T → PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t = 0) ∧
    Tendsto (fun s : ℝ => eLpNorm
      (fun t : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f (t+s) -
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t) p.q volume) (𝓝 0) (𝓝 0) := by
  have hExt := (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translation_density_isometry
    p.q p.q_lt_top.ne (0 : ℝ → X) MemLp.zero).2.2.2.1
      b T hbt f hf
  have hMem : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) p.q volume := hExt.1
  have hTrans := (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translation_density_isometry
    p.q p.q_lt_top.ne (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) hMem).2.1
  exact ⟨hMem,
    (fun t => by simp [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, t.property]),
    (fun t ht => by simp [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, ht]),
    hTrans⟩

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_timechain_energy_distribution_parts_zero
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ} (hT : 0 < T) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hincSource : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) =
        Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    Integrable (fun t => f t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T =>
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0) ∧
    (∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t (w t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
  have hg : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t (w t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hf hw
  have hdist : ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t (w t) * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    intro φ hφ hc hs
    exact Wiener.Resolutivity.Dirichlet.sourceOrderedLift_testIdentity_zero hD hT U hf hincSource hw hshared
      hφ hc hs
  exact ⟨hg, PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U 0, hdist⟩

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceOrderedLift_endpoint_identity_zero
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {T : ℝ} (hT : 0 < T) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD)}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hincSource : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      ∀ v : PParabolic.MixedGraph p hD,
        (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U t) - PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (U s)) v =
          ∫ τ, f τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U s) 0 =
          ∫ τ, f τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have htest {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo 0 T) :=
    Wiener.Resolutivity.Dirichlet.sourceOrderedLift_testIdentity_zero hD hT U hf hincSource hw hshared
      (φ := φ) hφ hc hs
  let g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ := fun t => f t (w t)
  have hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    simpa only [g] using PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (d := f) (z := w) hf hw
  let Epath : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ) :=
    ⟨fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0,
      PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U 0⟩
  have hprimitive := PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive hT Epath hg
    (fun φ hφ hc hs => htest hφ hc hs)
  intro s t hst
  have hpt := hprimitive t
  have hps := hprimitive s
  change Epath t - Epath s = _
  rw [hpt, hps]
  calc
    (Epath (PParabolic.FunctionSpaces.Evolution.initialTime hT) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hT g t) -
        (Epath (PParabolic.FunctionSpaces.Evolution.initialTime hT) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hT g s) =
        PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hT g t - PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hT g s := by ring
    _ = ∫ τ, g τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hT hg s t hst


end Wiener.Resolutivity.Dirichlet
end
