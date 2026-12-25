/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.InitialTrace
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.CanonicalDual
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.ForwardQuotientSource
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletReflexivity
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
public import PParabolic.Analysis.LpTranslation
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.NullMeasurable
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution

private theorem source_memLp_zeroExtend {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {p : PParabolic.Exponent} {b T : ℝ}
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) p.q volume := by
  have hcoe (t : PParabolic.FunctionSpaces.Evolution.Time b T) : PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f t.val = f t := by
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]
  have hrest : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) p.q
      (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    simpa only [Function.comp_def, hcoe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hf
  have hind : (Ioo b T).indicator (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f) =
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend f := by
    funext x
    by_cases hx : x ∈ Ioo b T
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_neg hx]
  rw [← hind]
  exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hrest

private theorem eLpNorm_source_restriction_le {X : Type*} [NormedAddCommGroup X]
    {q : ℝ≥0∞} {f : ℝ → X} (a c : ℝ) :
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ≤ eLpNorm f q volume := by
  have he : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      eLpNorm f q (volume.restrict (Ioo a c)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
    rfl
  rw [he]
  exact eLpNorm_restrict_le f q volume (Ioo a c)

private theorem source_weak_dual_identity {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {b T : ℝ} (j : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (j v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∀ (L : StrongDual ℝ (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        L (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro L φ hφ hc hs
  obtain ⟨v, hv⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual
      (hn := hn) (p := p) (ho := ho) (hb := hb) L
  have hdual (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      L (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) =
        inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (j v) := by
    have he := congrArg (fun B : StrongDual ℝ (StrongDual ℝ
        (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) =>
      B (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))) hv
    change (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) v =
      L (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) at he
    rw [PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply] at he
    exact he.symm
  have hd (t : PParabolic.FunctionSpaces.Evolution.Time b T) : L (d t) = d t v := by
    have he := congrArg (fun B : StrongDual ℝ (StrongDual ℝ
        (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) => B (d t)) hv
    change d t v = L (d t) at he
    exact he.symm
  have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      L (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (j v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change L (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) * deriv φ t.val = _
      rw [hdual t]
  have hright : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change L (d t) * φ t.val = _
      rw [hd t]
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (j v) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hleft
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hweak v φ hφ hc hs
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by rw [hright]

private theorem source_memLp_hPathDual {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {b T : ℝ} (j : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let Udual : ContinuousMap (PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) :=
    ⟨fun t => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t),
      (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j).continuous.comp U.continuous⟩
  obtain ⟨C, hC⟩ := (isCompact_range Udual.continuous).isBounded.exists_norm_le
  exact MemLp.of_bound
    (Udual.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable C
    (Eventually.of_forall fun t =>
      hC (Udual (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))

/-- Difference quotients of the actual H path converge strongly in its source
V-star carrier on every compact inner interval. This uses the original continuous
V-to-H inclusion supplied by `j`, with no numerical Sobolev threshold. -/
private theorem source_dual_difference_limit {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {b T : ℝ} (hbt : b < T)
    (j : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (j v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {a c : ℝ} (hba : b < a) (hac : a ≤ c) (hcT : c < T) :
    Tendsto (fun h : ℝ => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => h⁻¹ •
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
            (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
            (t.val + h) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
            (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
            t.val) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hu := source_memLp_hPathDual j U
  have hweakDual := source_weak_dual_identity j U hweak
  have hq : p.dual.q ≠ ∞ := ne_of_lt p.dual.q_lt_top
  have hquot := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.source_forward_difference_quotients hbt
    p.dual.q hq
    (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
    d hu hd hweakDual hba hac hcT
  exact hquot.2

/-- The V-valued positive-part profile from the source translates strongly on
an arbitrary compact inner interval. The source positive-part identity remains
explicit, so the estimate applies to the actual `z_+` profile. -/
private theorem source_positive_part_translation_limit {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {b T : ℝ} (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (j : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hwpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      j (w t) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
    {a c : ℝ} :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      j (w t) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) ∧
    Tendsto (fun h : ℝ => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend w (t.val + h) -
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend w t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hzero := source_memLp_zeroExtend hw
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Pi.neg_apply, neg_zero] using hid.neg
  have htrans := (PParabolic.Analysis.Internal.tendsto_eLpNorm_translate_sub p hzero).comp hneg
  have htransJ : Tendsto (fun h : ℝ => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend w (t.val + h) -
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend w t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    have he := htrans.eventually (gt_mem_nhds hε)
    filter_upwards [he] with h hh
    have hr := eLpNorm_source_restriction_le (q := p.q)
      (f := fun x : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend w (x - (-h)) -
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend w x) a c
    apply le_of_lt
    simpa only [sub_neg_eq_add] using hr.trans_lt hh
  exact ⟨hwpos, htransJ⟩

/-- The source dual Bochner-Sobolev profile has its actual AC representative,
with derivative and increment identities on the original interval. -/
private theorem source_dual_absolutelyContinuous_representative
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ} (hbt : b < T)
    (j : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (hinj : Function.Injective j) (hdense : DenseRange j)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (j v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ E : ℝ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      AbsolutelyContinuousOnInterval E b T ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        E t.val v = inner ℝ (U t) (j v)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, HasDerivAt E (d t) t.val) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        E t.val - E s.val = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
  PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.exists_initialTrace_dual_representative
    j hinj hdense hbt p U hd hweak

/-- The source continuous value inclusion, represented by its actual action on
the scalar Sobolev classes in Lp. This prevents an arbitrary CLM from being
substituted for the inclusion while requiring no numerical exponent threshold. -/
structure _root_.PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) where
  toValue : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.ValueLp D
  value_ae : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
    (toValue v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.scalarLp : PParabolic.Space n → ℝ)

/-- The literal source value map is injective because its values agree with the
scalar Sobolev classes. -/
private theorem sourceValueInclusion_injective {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) : Function.Injective J.toValue := by
  intro u v huv
  apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
  apply Lp.ext
  filter_upwards [J.value_ae u, J.value_ae v] with x hu hv
  have he : (J.toValue u : PParabolic.Space n → ℝ) x = (J.toValue v : PParabolic.Space n → ℝ) x :=
    congrArg (fun f : PParabolic.FunctionSpaces.ValueLp D => (f : PParabolic.Space n → ℝ) x) huv
  calc
    (u.scalarLp : PParabolic.Space n → ℝ) x = (J.toValue u : PParabolic.Space n → ℝ) x := hu.symm
    _ = (J.toValue v : PParabolic.Space n → ℝ) x := he
    _ = (v.scalarLp : PParabolic.Space n → ℝ) x := hv

/-- The literal value inclusion has dense range for every Exponent p>1. -/
private theorem denseRange_sourceValueInclusion {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) : DenseRange J.toValue := by
  refine (PParabolic.FunctionSpaces.Internal.dense_smoothCompactSupport_valueLp_tsupport_subset ho
    (hb.measure_lt_top (μ := volume)).ne).mono ?_
  rintro f ⟨φ, hφL2, rfl, hφ, hc, hs⟩
  let v := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p)
    (ho := ho) (hb := hb) φ hφ hc hs
  have hv : (v.scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ :=
    ((hφ.continuous.memLp_of_hasCompactSupport hc).restrict D).coeFn_toLp
  refine ⟨v, ?_⟩
  apply Lp.ext
  filter_upwards [J.value_ae v, hv, hφL2.coeFn_toLp] with x hj hv hφ
  exact hj.trans (hv.trans hφ.symm)

/-- The distributional difference-quotient limit for the actual literal
W_0^{1,p} value inclusion, with no auxiliary dense-range or exponent premise. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.source_dual_difference_limit_for_source_inclusion
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ} (hbt : b < T)
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J.toValue v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {a c : ℝ} (hba : b < a) (hac : a ≤ c) (hcT : c < T) :
    Tendsto (fun h : ℝ => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => h⁻¹ •
        (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
            (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J.toValue (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
            (t.val + h) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
            (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J.toValue (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
            t.val) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  Wiener.Evolution.source_dual_difference_limit hbt J.toValue U hd hweak hba hac hcT

/-- Translation convergence for the actual literal W_0^{1,p} value inclusion. -/
private theorem source_positive_part_translation_limit_for_source_inclusion
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hwpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      J.toValue (w t) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) {a c : ℝ} :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      J.toValue (w t) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) ∧
    Tendsto (fun h : ℝ => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend w (t.val + h) -
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend w t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  source_positive_part_translation_limit U J.toValue w hw hwpos

/-- The source AC representative theorem, with density derived for the literal
inclusion instead of supplied as a hypothesis. -/
private theorem source_dual_absolutelyContinuous_representative_for_source_inclusion
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ} (hbt : b < T)
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J.toValue v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ E : ℝ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      AbsolutelyContinuousOnInterval E b T ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        E t.val v = inner ℝ (U t) (J.toValue v)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, HasDerivAt E (d t) t.val) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        E t.val - E s.val = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  exact source_dual_absolutelyContinuous_representative hbt J.toValue
    (sourceValueInclusion_injective J) (denseRange_sourceValueInclusion J)
    U hd hweak

end Wiener.Evolution
end
