/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandPrimitive
public import PParabolic.FunctionSpaces.TimeDependent.TimeDifferenceQuotients
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Weak-time positive-part energy identities. The original continuous H path is not
assumed to take values in V, nor is its difference from the threshold.

The original compact-test derivative gives the closed V* primitive and strong
inner-window quotients. Actual V-profile translations and common-AE sharing
give the convex sandwich. Both tested outer terms converge to the same dual
pairing; the scalar real-line test-difference limit is proved separately.

The integrated squeeze, scalar weak energy derivative, and all-closed-time
energy identity are established in `SourcePositivePartIntegratedSqueeze` and
`PositivePartTimeIdentity`. No temporal chain rule is asserted here.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

section TimeTranslations
variable {X : Type*} [NormedAddCommGroup X] {δ : ℝ}

  -- Zero extensions are used only for measure transport; shifted profiles
  -- below are evaluated on the original time interval.
private def chainZeroLift (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (x : ℝ) : X :=
  if hx : x ∈ Ioo b T then f ⟨x, hx⟩ else 0

private theorem chainZeroLift_coe (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    chainZeroLift f t.val = f t := by
  simp only [chainZeroLift, dif_pos t.property]

private theorem memLp_chainZeroLift {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} {q : ℝ≥0∞}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : MemLp (chainZeroLift f) q volume := by
  have hi : MemLp (chainZeroLift f) q (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    simpa only [Function.comp_def, chainZeroLift_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have he : (Ioo b T).indicator (chainZeroLift f) = chainZeroLift f := by
    funext x
    by_cases hx : x ∈ Ioo b T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, chainZeroLift, dif_neg hx]
  rw [← he]
  exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hi

private theorem chain_memLp_real_restriction {f : ℝ → X} {q : ℝ≥0∞}
    (hf : MemLp f q volume) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hi := hf.mono_measure (Measure.restrict_le_self (s := Ioo b T))
  rw [← map_comap_subtype_coe measurableSet_Ioo,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at hi
  exact hi

private theorem chain_eLpNorm_real_restriction_le (f : ℝ → X) (q : ℝ≥0∞) :
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ eLpNorm f q volume := by
  have he : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      eLpNorm f q (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
    rfl
  rw [he]
  exact eLpNorm_mono_measure f Measure.restrict_le_self

/-- The shifted inner time still lies strictly inside the original interval.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime (hδ : 0 < δ) {h : ℝ} (hh : 0 < h) (hsmall : h < δ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) : PParabolic.FunctionSpaces.Evolution.Time b T :=
  ⟨t.val+h, by linarith only [t.property.1, hδ, hh],
    by linarith only [t.property.2, hsmall]⟩

/-- Translation of the actual original profile on a genuine inner time window.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile (hδ : 0 < δ) {h : ℝ} (hh : 0 < h) (hsmall : h < δ)
    (f : PParabolic.FunctionSpaces.Evolution.Time b T → X) : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) → X :=
  fun t => f (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t)

private theorem chainZeroLift_inner (hδ : 0 < δ) (f : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) : chainZeroLift f t.val = PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t :=
  chainZeroLift_coe f (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)

private theorem chainZeroLift_shifted_inner (hδ : 0 < δ) {h : ℝ}
    (hh : 0 < h) (hsmall : h < δ) (f : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) :
    chainZeroLift f (t.val+h) = PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall f t :=
  chainZeroLift_coe f (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t)

/-- Translation preserves the actual source exponent of the raw V profile,
without any hypothesis on an H-valued precursor of that profile.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile (p : PParabolic.Exponent) (hδ : 0 < δ)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {h : ℝ} (hh : 0 < h) (hsmall : h < δ) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall f) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) := by
  have hi := Wiener.Evolution.chain_memLp_real_restriction (b := b+δ) (T := T-δ)
    (PParabolic.Analysis.Internal.memLp_translate p (Wiener.Evolution.memLp_chainZeroLift hf) (-h))
  simpa only [sub_neg_eq_add, Wiener.Evolution.chainZeroLift_shifted_inner hδ hh hsmall] using hi

/-- Genuine strong V-profile translations on inner source windows, at every
finite source exponent greater than one. Empty windows are included.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) (hδ : 0 < δ) {f : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {h : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ) (ht : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) f t -
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) l (𝓝 0) := by
  have htneg : Tendsto (fun i => -h i) l (𝓝 0) := by
    simpa only [neg_zero] using ht.neg
  have hglobal := (PParabolic.Analysis.Internal.tendsto_eLpNorm_translate_sub p (Wiener.Evolution.memLp_chainZeroLift hf)).comp htneg
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have ha := ENNReal.tendsto_nhds_zero.1 hglobal ε hε
  filter_upwards [ha] with i hi
  have hb := Wiener.Evolution.chain_eLpNorm_real_restriction_le (b := b+δ) (T := T-δ)
    (fun x => Wiener.Evolution.chainZeroLift f (x - -h i) - Wiener.Evolution.chainZeroLift f x) p.q
  have hb' : eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) f t -
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) ≤
      eLpNorm (fun x => Wiener.Evolution.chainZeroLift f (x - -h i) - Wiener.Evolution.chainZeroLift f x) p.q volume := by
    simpa only [sub_neg_eq_add, Wiener.Evolution.chainZeroLift_shifted_inner hδ (hh i) (hsmall i),
      Wiener.Evolution.chainZeroLift_inner hδ] using hb
  exact hb'.trans hi

private theorem chain_ae_real_restriction {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := ae_restrict_of_ae hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi

private theorem chain_ae_real_of_time {P : ℝ → Prop}
    (hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → P x := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hP
  exact (ae_restrict_iff' measurableSet_Ioo).mp hi

end TimeTranslations

/-- The original continuous H path has its literal original-V* primitive at
all closed times. No V-valued representative of U is required.
-/
private theorem hToDual_path_eq_add_bochnerPrimitive
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (U t) =
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t := by
  let I := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
  let W : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) :=
    ⟨fun t => I (U t), I.continuous.comp U.continuous⟩
  have hW : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    obtain ⟨C, hC⟩ := (isCompact_range W.continuous).isBounded.exists_norm_le
    exact (integrable_const C).mono'
      (W.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
      (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
  have hfull : ∀ (L : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb →L[ℝ] ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro L φ hφ hc hs
    obtain ⟨v, hv⟩ := PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual
      (hn := hn) (p := p) (ho := ho) (hb := hb) L
    rw [← hv]
    exact hweak v φ hφ hc hs
  obtain ⟨c, hc⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_ae_eq_add_bochnerPrimitive hbt hW hd hfull
  let P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) :=
    ⟨fun t => c + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t,
      continuous_const.add (PParabolic.FunctionSpaces.Internal.Evolution.continuous_bochnerPrimitive hbt hd)⟩
  have hWP := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt W P hc
  have hi : I (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = c := by
    have he := congrArg (fun f : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) =>
      f (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) hWP
    change I (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = c + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d (PParabolic.FunctionSpaces.Evolution.initialTime hbt) at he
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_initial, add_zero] using he
  intro t
  have he := congrArg (fun f : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) => f t) hWP
  change I (U t) = I (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d t
  rw [hi]
  exact he

/-- Every ordered increment of the original H path is the actual V* integral,
including the initial and terminal endpoints.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.hToDual_path_sub_eq_integral
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (U t - U s) =
      ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  rw [map_sub, Wiener.Evolution.hToDual_path_eq_add_bochnerPrimitive hp hbt U hd hweak t,
    Wiener.Evolution.hToDual_path_eq_add_bochnerPrimitive hp hbt U hd hweak s,
    add_sub_add_left_eq_sub, PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt hd s t hst]

/-- The literal forward H-path difference, viewed in the original V* by its
canonical injection. Its domain is the genuine inner source time window.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
  PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp
    (h⁻¹ • (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))

/-- The original weak derivative identifies the actual H-path quotient with
the literal Bochner-primitive quotient. No H derivative or V values of U are
assumed.
-/
private theorem hPathDifferenceQuotient_eq_primitiveDifferenceQuotient
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) :
    PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient (hn := hn) (ho := ho) (hb := hb) hp U hδ hh hsmall t =
      PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hbt hδ hh hsmall d t := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient, map_smul, map_sub,
    hToDual_path_eq_add_bochnerPrimitive hp hbt U hd hweak
      (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t),
    hToDual_path_eq_add_bochnerPrimitive hp hbt U hd hweak
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)),
    add_sub_add_left_eq_sub]
  rfl

/-- Actual original-V* forward differences have the source dual exponent on
every inner window, including empty windows.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.memLp_hPathDifferenceQuotient
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient (hn := hn) (ho := ho) (hb := hb) hp U hδ hh hsmall) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) := by
  have he : PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient (hn := hn) (ho := ho) (hb := hb) hp U hδ hh hsmall =
      PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hbt hδ hh hsmall d := funext fun t =>
    Wiener.Evolution.hPathDifferenceQuotient_eq_primitiveDifferenceQuotient hp hbt U
      (hd.integrable p.dual.q_one_lt.le) hweak hδ hh hsmall t
  rw [he]
  exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_primitiveDifferenceQuotient p.dual hbt hδ hd hh hsmall

/-- The genuine source quotient of the continuous original H path converges
strongly to its original V* derivative. Only the original compact-test weak
derivative and its Bochner membership are used.
-/
private theorem tendsto_eLpNorm_hPathDifferenceQuotient_sub {ι : Type*} {l : Filter ι}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    {δ : ℝ} (hδ : 0 < δ) {h : ι → ℝ}
    (hh : ∀ i, 0 < h i) (hsmall : ∀ i, h i < δ) (ht : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient (hn := hn) (ho := ho) (hb := hb) hp U hδ (hh i) (hsmall i) t -
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) l (𝓝 0) := by
  simpa only [hPathDifferenceQuotient_eq_primitiveDifferenceQuotient hp hbt U
    (hd.integrable p.dual.q_one_lt.le) hweak] using
      PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_primitiveDifferenceQuotient_sub p.dual hbt hδ hd hh hsmall ht

/-- Source convex supporting inequalities, already in the actual original
V*,V pairing. Only the two positive parts need V representatives.
-/
private theorem positivePartEnergy_sub_bounds_dual
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (x y c : PParabolic.FunctionSpaces.ValueLp D) (wx wy : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hx : PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp wx = Lp.posPart (x - c))
    (hy : PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp wy = Lp.posPart (y - c)) :
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (x - y) wy ≤
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy x c - PParabolic.Analysis.Internal.Analysis.positivePartEnergy y c ∧
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy x c - PParabolic.Analysis.Internal.Analysis.positivePartEnergy y c ≤
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (x - y) wx := by
  have hl := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds y c (x-y)).1
  have hu := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds x c (y-x)).1
  rw [add_sub_cancel] at hl hu
  rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative_apply, real_inner_comm] at hl hu
  rw [PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply, PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply, hx, hy]
  have hneg : inner ℝ (y-x) (Lp.posPart (x-c)) =
      -inner ℝ (x-y) (Lp.posPart (x-c)) := by rw [← neg_sub x y, inner_neg_left]
  rw [hneg] at hu
  constructor <;> linarith only [hl, hu]

/-- The source convex sandwich with each endpoint positive part represented
in V and the increment produced internally from the original weak derivative.
The fixed V elements are evaluated against the literal slice integrals.
-/
private theorem positivePartEnergy_path_sub_bounds_integral
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val)
    (ws wt : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hs : PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp ws = Lp.posPart (U s - c))
    (ht : PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp wt = Lp.posPart (U t - c)) :
    (∫ τ, d τ ws ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) c -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U s) c ∧
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) c -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U s) c ≤
        ∫ τ, d τ wt ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have h := positivePartEnergy_sub_bounds_dual hp (U t) (U s) c wt ws ht hs
  rw [PParabolic.FunctionSpaces.Internal.Evolution.hToDual_path_sub_eq_integral hp hbt U hd hweak s t hst] at h
  have hi : Integrable d (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := hd.integrableOn
  rwa [ContinuousLinearMap.integral_apply hi ws,
    ContinuousLinearMap.integral_apply hi wt] at h

/-- Dividing the same genuine dual sandwich by a positive time step keeps its
orientation. No derivative of the H path is used.
-/
private theorem positivePartEnergy_sub_div_bounds_dual
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (x y c : PParabolic.FunctionSpaces.ValueLp D) (wx wy : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hx : PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp wx = Lp.posPart (x - c))
    (hy : PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp wy = Lp.posPart (y - c))
    {h : ℝ} (hh : 0 < h) :
    (h⁻¹ • PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (x - y)) wy ≤
        (PParabolic.Analysis.Internal.Analysis.positivePartEnergy x c -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy y c) / h ∧
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergy x c -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy y c) / h ≤
        (h⁻¹ • PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp (x - y)) wx := by
  have hbound := positivePartEnergy_sub_bounds_dual hp x y c wx wy hx hy
  simpa only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    using And.intro (div_le_div_of_nonneg_right hbound.1 hh.le)
      (div_le_div_of_nonneg_right hbound.2 hh.le)

/-- The two actual positive-part values share one AE inner-time set, even
when the original H path and its threshold difference have no V membership.
Translation is transported through genuine Lebesgue measure, so a selected
representative is not silently evaluated on a null exceptional set.
-/
private theorem ae_positivePart_shared_innerTimeProfiles
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U t - c))
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ),
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) =
          Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)) - c) ∧
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) =
          Lp.posPart (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) - c) := by
  let P : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo b T,
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w ⟨x, hx⟩) =
      Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨x, hx⟩) - c)
  have hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
    filter_upwards [hshared] with t ht
    intro hx
    exact ht
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
    filter_upwards [chain_ae_real_of_time hP] with x hx
    intro hmem
    exact hx hmem hmem
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hreal
  filter_upwards [chain_ae_real_restriction (b := b+δ) (T := T-δ) hreal,
    chain_ae_real_restriction (b := b+δ) (T := T-δ) hshift] with t ht hs
  exact ⟨ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property, hs (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t).property⟩

/-- The actual source convex sandwich holds on a common AE inner-time set.
Only the original positive-part profile belongs to V. The quotient is the
canonical original-V* image of the H increment.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.ae_positivePartEnergy_differenceQuotient_bounds
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U t - c))
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ),
      PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient hp U hδ hh hsmall t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ≤
          (PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) c -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / h ∧
        (PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) c -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / h ≤
          PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient hp U hδ hh hsmall t
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) := by
  filter_upwards [Wiener.Evolution.ae_positivePart_shared_innerTimeProfiles hp U c hshared hδ hh hsmall]
    with t ht
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient, map_smul] using
    Wiener.Evolution.positivePartEnergy_sub_div_bounds_dual hp
      (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
      (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c
      (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
      ht.2 ht.1 hh

/-- Hölder integrability uses only the positive-part V profile and the
original V* derivative, for every source exponent greater than one.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  exact memLp_one_iff_integrable.1
    ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hd hw)

/-- The energy along the given closed H path is continuous, including both
outer endpoints, for an arbitrary fixed H threshold.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D) :
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) c) :=
  (PParabolic.Analysis.Internal.Analysis.continuous_positivePartEnergy c).comp U.continuous

/-- Strong conjugate-exponent convergence sends the actual tested dual
pairings to their limit. This is the Hölder step needed on each inner window
of the source convex squeeze; no full Bochner-dual identification is used.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_dual_pairing_of_strong
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X} {w : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {F : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → X} {G : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X}
    (hF : ∀ j, MemLp (F j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hG : ∀ j, MemLp (G j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hFlim : Tendsto (fun j => eLpNorm (F j - w) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hGlim : Tendsto (fun j => eLpNorm (G j - d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * G j t (F j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      atTop (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  have hbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖φ t.val‖ ≤ C :=
    Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩
  have hmeas : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (hφ.comp continuous_subtype_val).aestronglyMeasurable
  have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hw
  have hiG (j) := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hG j) (hF j)
  have ht := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_norm_dual_pairing_sub_of_strong p hd hw hF hG hFlim hGlim
  have hz : Tendsto (fun j =>
      ‖(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * G j t (F j t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T‖)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun j => norm_nonneg _) _
      (by simpa only [mul_zero] using ht.const_mul C)
    intro j
    rw [← integral_sub ((hiG j).bdd_mul
      hmeas hbound)
      (hi.bdd_mul hmeas hbound)]
    calc
      _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖φ t.val * G j t (F j t) - φ t.val * d t (w t)‖
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := norm_integral_le_integral_norm _
      _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, C * ‖G j t (F j t) - d t (w t)‖ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_mono_ae
          (((hiG j).bdd_mul hmeas hbound).sub (hi.bdd_mul hmeas hbound)).norm
          (((hiG j).sub hi).norm.const_mul C)
        filter_upwards [hbound] with t ht
        simp only [Pi.sub_apply]
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hz

/-- Both actual outer terms of the source convex squeeze converge to the
same tested dual pairing. This consumes the genuine strong original-V*
quotients and the genuine strong V translations, with no derivative in H.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_hPathDifferenceQuotient_pairings
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    {δ : ℝ} (hδ : 0 < δ) {h : ℕ → ℝ}
    (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < δ) (ht : Tendsto h atTop (𝓝 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient hp U hδ (hh j) (hsmall j) t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) ∧
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.hPathDifferenceQuotient hp U hδ (hh j) (hsmall j) t
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh j) (hsmall j) w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) := by
  have hdi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hd
  have hwi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw
  have hG (j) := PParabolic.FunctionSpaces.Internal.Evolution.memLp_hPathDifferenceQuotient hp hbt U hd hweak hδ (hh j) (hsmall j)
  have hGl := Wiener.Evolution.tendsto_eLpNorm_hPathDifferenceQuotient_sub hp hbt U hd hweak hδ hh hsmall ht
  have hconst : Tendsto (fun _ : ℕ => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) atTop (𝓝 0) := by
    simpa only [sub_self, eLpNorm_zero'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  constructor
  · exact PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_dual_pairing_of_strong p hdi hwi
      (fun _ => hwi) hG hconst hGl hφ
  · exact PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_dual_pairing_of_strong p hdi hwi
      (fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hδ hw (hh j) (hsmall j)) hG
      (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub p hδ hw hh hsmall ht) hGl hφ

/-- Translation of Lebesgue measure moves the forward difference from an
integrable scalar profile onto a backward difference of its compact test.
-/
private theorem integral_test_mul_differenceQuotient
    {f φ : ℝ → ℝ} (hf : Integrable f volume) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (h : ℝ) :
    (∫ x, φ x * ((f (x+h) - f x) / h)) =
      ∫ x, ((φ (x-h) - φ x) / h) * f x := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  have h₀ : Integrable (fun x => φ x * f x) volume :=
    hf.bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall hC)
  have hplus : Integrable (fun x => φ x * f (x+h)) volume :=
    (hf.comp_add_right h).bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall hC)
  have hminus : Integrable (fun x => φ (x-h) * f x) volume :=
    hf.bdd_mul (hφ.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => hC (x-h))
  have he : (∫ x, φ x * f (x+h)) = ∫ x, φ (x-h) * f x := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (fun x => φ (x-h) * f x) h
  calc
    _ = (∫ x, φ x * f (x+h) - φ x * f x) / h := by
      rw [← integral_div]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
    _ = ((∫ x, φ x * f (x+h)) - ∫ x, φ x * f x) / h := by
      rw [integral_sub hplus h₀]
    _ = ((∫ x, φ (x-h) * f x) - ∫ x, φ x * f x) / h := by rw [he]
    _ = _ := by
      rw [← integral_sub hminus h₀, ← integral_div]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring

/-- Moving the scalar time difference from an integrable function onto its
smooth compact test gives the correct negative distributional derivative.
This is the scalar middle term in the source convex squeeze.
-/
private theorem tendsto_integral_sub_test_div_mul
    {f φ : ℝ → ℝ} (hf : Integrable f volume)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Tendsto (fun h : ℝ => ∫ x, ((φ (x-h) - φ x) / h) * f x)
      (𝓝[>] 0) (𝓝 (-∫ x, deriv φ x * f x)) := by
  obtain ⟨C, hC⟩ := hc.deriv.exists_bound_of_continuous
    (hφ.continuous_deriv (by simp))
  have hbound (h x : ℝ) (hh : 0 < h) : ‖(φ (x-h) - φ x) / h‖ ≤ C := by
    rw [norm_div, Real.norm_of_nonneg hh.le]
    apply (div_le_iff₀ hh).mpr
    have hb := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hφ.differentiable (by simp) y)
      (fun y _ => hC y) (mem_univ x) (mem_univ (x-h))
    simpa only [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg hh.le] using hb
  have hlim : Tendsto (fun h : ℝ => ∫ x, ((φ (x-h) - φ x) / h) * f x)
      (𝓝[>] 0) (𝓝 (∫ x, -(deriv φ x) * f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖f x‖)
    · exact Eventually.of_forall fun h =>
        (((hφ.continuous.comp (continuous_id.sub continuous_const)).sub
          hφ.continuous).div_const h).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound h x hh) (norm_nonneg _)
    · exact hf.norm.const_mul C
    · exact Eventually.of_forall fun x => by
        have hx : HasDerivAt (fun h : ℝ => φ (x-h)) (-deriv φ x) 0 := by
          simpa only [Function.comp_def, sub_zero, mul_neg_one] using
            ((hφ.differentiable (by simp) (x-0)).hasDerivAt.comp 0
              ((hasDerivAt_id 0).const_sub x))
        simpa only [zero_add, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
          using hx.tendsto_slope_zero_right.mul_const (f x)
  simpa only [neg_mul, integral_neg] using hlim

/-- The genuine forward scalar difference term converges to the negative
compact-test derivative, by change of variables and dominated convergence.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_differenceQuotient
    {f φ : ℝ → ℝ} (hf : Integrable f volume)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Tendsto (fun h : ℝ => ∫ x, φ x * ((f (x+h) - f x) / h))
      (𝓝[>] 0) (𝓝 (-∫ x, deriv φ x * f x)) := by
  simpa only [Wiener.Evolution.integral_test_mul_differenceQuotient hf hφ.continuous hc] using
    Wiener.Evolution.tendsto_integral_sub_test_div_mul hf hφ hc

end Wiener.Evolution
end
