/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.CanonicalDual
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.TimeDependent.TimeDifferenceQuotients
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
public import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.GelfandTriple.Source.PositivePartEnergyChainRule
import PParabolic.Obstacle.Shifted.SourceGraphLattice
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.Equation
import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The source moving-boundary positive-part energy chain. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Obstacle

private def rn106AbstractPositivePathQuotient
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (PParabolic.Space n)} {T : ℝ} (J : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) {δ h : ℝ} (hδ : 0 < δ)
    (hh : 0 < h) (hsmall : h < δ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)) : StrongDual ℝ V :=
  h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J
    (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_pathQuotient_eq_primitive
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
  have hsr : s.val ≤ r.val := le_add_of_nonneg_right hh.le
  have hinc' := hinc s r hsr
  have hprim := PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hbt
    (hf.integrable p.dual.q_one_lt.le) s r hsr
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient, map_sub]
  rw [hinc', hprim]

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106GraphNormedSpace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106CLMNormedSpace (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := F) (𝕜' := ℝ)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106CLMModule (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Module ℝ (E →L[ℝ] F) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106CLMNormedSpace E F |>.toModule

private theorem rn106_ae_real_of_time {b T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → P x := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hP
  exact (ae_restrict_iff' measurableSet_Ioo).mp hi

private theorem rn106_ae_real_restriction {a c : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a c ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, P t.val := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo a c), P x := ae_restrict_of_ae hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_supporting_bounds
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (PParabolic.Space n)} (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (x y : PParabolic.FunctionSpaces.ValueLp D) (wx wy : V)
    (hx : j wx = Lp.posPart x)
    (hy : j wy = Lp.posPart y) :
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (x-y) wy ≤
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy x 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy y 0 ∧
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy x 0 - PParabolic.Analysis.Internal.Analysis.positivePartEnergy y 0 ≤
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (x-y) wx := by
  have hl := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds y (0 : PParabolic.FunctionSpaces.ValueLp D) (x-y)).1
  have hu := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds x (0 : PParabolic.FunctionSpaces.ValueLp D) (y-x)).1
  rw [add_sub_cancel] at hl hu
  rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative_apply, real_inner_comm] at hl hu
  have hneg : inner ℝ (y-x) (Lp.posPart (x-(0 : PParabolic.FunctionSpaces.ValueLp D))) =
      -inner ℝ (x-y) (Lp.posPart (x-(0 : PParabolic.FunctionSpaces.ValueLp D))) := by
    rw [← neg_sub x y, inner_neg_left]
  rw [hneg] at hu
  constructor
  · change inner ℝ (x-y) (j wy) ≤ _
    have hy' : j wy = Lp.posPart (y-(0 : PParabolic.FunctionSpaces.ValueLp D)) := by
      simpa only [sub_zero] using hy
    rw [hy']
    linarith
  · change _ ≤ inner ℝ (x-y) (j wx)
    have hx' : j wx = Lp.posPart (x-(0 : PParabolic.FunctionSpaces.ValueLp D)) := by
      simpa only [sub_zero] using hx
    rw [hx']
    linarith

private theorem rn106_differenceQuotient_bounds
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {D : Set (PParabolic.Space n)} {T : ℝ} (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V}
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      j (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
      (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ≤
          (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ∧
        (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h ≤
          (h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) := by
  let P : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo 0 T,
    j (w ⟨x,hx⟩) =
      Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨x,hx⟩))
  have hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t.val := by
    filter_upwards [hshared] with t ht
    intro hx
    exact ht
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
    filter_upwards [rn106_ae_real_of_time hP] with x hx
    by_cases hmem : x ∈ Ioo 0 T
    · exact hx hmem
    · intro hbad
      exact False.elim (hmem hbad)
  have hshift : ∀ᵐ x ∂(volume : Measure ℝ), P (x+h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hreal
  have hbase := rn106_ae_real_restriction (a := 0+δ) (c := T-δ) hreal
  have hnext := rn106_ae_real_restriction (a := 0+δ) (c := T-δ) hshift
  filter_upwards [hbase,hnext] with t ht hs
  have hy := ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
  have hx := hs (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t).property
  have hbound := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_supporting_bounds j
    (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
    (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))
    (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)
    (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) hx hy
  have hdiv := And.intro
    (div_le_div_of_nonneg_right hbound.1 hh.le)
    (div_le_div_of_nonneg_right hbound.2 hh.le)
  simpa only [rn106AbstractPositivePathQuotient,
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, map_smul, smul_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm] using hdiv

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_exists_test_margin_basic {T : ℝ} {φ : ℝ → ℝ}
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo 0 T) (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ tsupport φ ⊆ Ioo (0+δ) (T-δ) := by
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
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  have h₁ : a ≤ x := by
    have h₁ := hla x hx
    change a ≤ x - 0 at h₁
    simpa only [sub_zero] using h₁
  have h₂ := hlz x hx
  change z ≤ T-x at h₂
  constructor <;> linarith

private theorem rn106_integrable_test_mul {a c : ℝ} {g : PParabolic.FunctionSpaces.Evolution.Time a c → ℝ}
    (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) :
    Integrable (fun t => ψ t.val * g t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact hg.bdd_mul (hψ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

private theorem rn106_integrable_zeroExtend {T : ℝ} {g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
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

private theorem rn106_integral_real_eq_time {a c : ℝ} (g : ℝ → ℝ)
    (hg : ∀ x, x ∉ Ioo a c → g x = 0) :
    (∫ x, g x) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  calc
    (∫ x, g x) = ∫ x in Ioo a c, g x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c :=
      (integral_subtype_comap measurableSet_Ioo g).symm

private theorem rn106_integral_zeroExtend_test {T : ℝ} {g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    {ψ : ℝ → ℝ} (hs : support ψ ⊆ Ioo 0 T) :
    (∫ x, ψ x * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g x) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  rw [rn106_integral_real_eq_time
    (fun x => ψ x * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g x) (fun x hx => by
      have hnot : x ∉ support ψ := fun hm => hx (hs hm)
      rw [notMem_support.mp hnot]
      simp)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]

private theorem rn106_integrable_energyTime {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_integral_innerProfile {T : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ) {ψ : ℝ → ℝ}
    (hs : support ψ ⊆ Ioo (0+δ) (T-δ)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  calc
    _ = ∫ x, ψ x * PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g x := by
      symm
      rw [Wiener.Resolutivity.Obstacle.rn106_integral_real_eq_time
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
      Wiener.Resolutivity.Obstacle.rn106_integral_zeroExtend_test (g := g)
        (hs.trans (fun _ hx => ⟨by linarith [hx.1, hδ], by linarith [hx.2, hδ]⟩))

private theorem rn106_integrable_scalarEnergyQuotient
    {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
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
  have hsc : Continuous sc := (continuous_subtype_val.add continuous_const).subtype_mk _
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
    rw [hs,hb]
  obtain ⟨C, hC⟩ := (isCompact_range G.continuous).isBounded.exists_norm_le
  rw [heq]
  exact (integrable_const C).mono' (G.continuous.comp hproj).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (proj t)))

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_scalar_middle_limit
    {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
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
  have hf := Wiener.Resolutivity.Obstacle.rn106_integrable_zeroExtend (Wiener.Resolutivity.Obstacle.rn106_integrable_energyTime U)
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
    apply Wiener.Resolutivity.Obstacle.rn106_integral_real_eq_time
    intro x hx
    have hnot : x ∉ support φ := fun hm => hx (hsδ ((subset_tsupport φ) hm))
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
    rw [hsft,hbtm]
  have htime := hrealTime.congr' (Eventually.of_forall fun i => by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => congrFun (heq i) t)
  have hsderiv : support (deriv φ) ⊆ Ioo 0 T := support_deriv_subset.trans hs
  have htest := Wiener.Resolutivity.Obstacle.rn106_integral_zeroExtend_test
    (g := fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0) hsderiv
  have hlimit : -(∫ x, deriv φ x * f x) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, deriv φ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    rw [htest]
  simpa only [hlimit] using htime

private theorem rn106_tendsto_lpNorm_of_strong
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {ι : Type*} {l : Filter ι} {F : ι → α → X} {z : α → X}
    (hF : ∀ i, MemLp (F i) q μ) (hz : MemLp z q μ)
    (hlim : Tendsto (fun i => eLpNorm (F i - z) q μ) l (𝓝 0)) :
    Tendsto (fun i => lpNorm (F i) q μ) l (𝓝 (lpNorm z q μ)) := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF z hz).2 hlim
  have hnorm (i : ι) : ‖(hF i).toLp (F i)‖ = lpNorm (F i) q μ := by
    rw [Lp.norm_toLp, toReal_eLpNorm ((hF i).aestronglyMeasurable)]
  have hnormz : ‖hz.toLp z‖ = lpNorm z q μ := by
    rw [Lp.norm_toLp, toReal_eLpNorm hz.aestronglyMeasurable]
  convert hLp.norm using 1 <;> simp only [hnorm, hnormz]

private theorem rn106_tendsto_tested_dual_pairing_of_strong
    {b T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) {ι : Type*} {l : Filter ι}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X} {w : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {F : ι → PParabolic.FunctionSpaces.Evolution.Time b T → X} {G : ι → PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X}
    (hF : ∀ i, MemLp (F i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hG : ∀ i, MemLp (G i) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hFlim : Tendsto (fun i => eLpNorm (F i - w) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0))
    (hGlim : Tendsto (fun i => eLpNorm (G i - d) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) l (𝓝 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * G i t (F i t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) l
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * d t (w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hbound : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂μ, ‖φ t.val‖ ≤ C :=
    Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩
  have hboundK : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂μ, ‖φ t.val‖ ≤ K := by
    filter_upwards [hbound] with t ht
    exact ht.trans (le_max_left _ _)
  have hmeas : AEStronglyMeasurable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => φ t.val) μ :=
    (hφ.comp continuous_subtype_val).aestronglyMeasurable
  have hF0raw : Tendsto (fun i => (eLpNorm (F i - w) p.q μ).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def, μ, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hFlim
  have hF0 : Tendsto (fun i => lpNorm (F i - w) p.q μ) l (𝓝 0) := by
    apply hF0raw.congr'
    filter_upwards with i
    exact (toReal_eLpNorm ((hF i).sub hw).aestronglyMeasurable)
  have hG0raw : Tendsto (fun i => (eLpNorm (G i - d) p.dual.q μ).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def, μ, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hGlim
  have hG0 : Tendsto (fun i => lpNorm (G i - d) p.dual.q μ) l (𝓝 0) := by
    apply hG0raw.congr'
    filter_upwards with i
    exact (toReal_eLpNorm ((hG i).sub hd).aestronglyMeasurable)
  have hFn := rn106_tendsto_lpNorm_of_strong p.q_one_lt.le hF hw hFlim
  have hboundLimit : Tendsto (fun i =>
      lpNorm (G i - d) p.dual.q μ * lpNorm (F i) p.q μ +
        lpNorm d p.dual.q μ * lpNorm (F i - w) p.q μ) l (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      (hG0.mul hFn).add (hF0.const_mul (lpNorm d p.dual.q μ))
  have hpairBound (i : ι) :
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖G i t (F i t) - d t (w t)‖ ∂μ ≤
        lpNorm (G i - d) p.dual.q μ * lpNorm (F i) p.q μ +
          lpNorm d p.dual.q μ * lpNorm (F i - w) p.q μ := by
    have hi₁ : Integrable (fun t => ‖(G i - d) t‖ * ‖F i t‖) μ :=
      ((hG i).sub hd).norm.integrable_mul (hF i).norm
    have hi₂ : Integrable (fun t => ‖d t‖ * ‖(F i - w) t‖) μ :=
      hd.norm.integrable_mul ((hF i).sub hw).norm
    have hi := (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hG i) (hF i)).sub
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hw)
    calc
      _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          ‖(G i - d) t‖ * ‖F i t‖ + ‖d t‖ * ‖(F i - w) t‖ ∂μ := by
        apply integral_mono_ae hi.norm (hi₁.add hi₂)
        filter_upwards with t
        have he : G i t (F i t) - d t (w t) =
            (G i t - d t) (F i t) + d t (F i t - w t) := by
          simp only [sub_apply, map_sub]
          ring
        change ‖G i t (F i t) - d t (w t)‖ ≤
          ‖(G i - d) t‖ * ‖F i t‖ + ‖d t‖ * ‖(F i - w) t‖
        rw [he]
        exact (norm_add_le _ _).trans (add_le_add
          ((G i t - d t).le_opNorm _) ((d t).le_opNorm _))
      _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖(G i - d) t‖ * ‖F i t‖ ∂μ) +
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖d t‖ * ‖(F i - w) t‖ ∂μ := integral_add hi₁ hi₂
      _ ≤ _ := by
        have h₁ := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_mul_norm_le_time_Lp p ((hG i).sub hd) (hF i)
        have h₂ := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_mul_norm_le_time_Lp p hd ((hF i).sub hw)
        simp only [toReal_eLpNorm ((hG i).sub hd).aestronglyMeasurable,
          toReal_eLpNorm (hF i).aestronglyMeasurable,
          toReal_eLpNorm hd.aestronglyMeasurable,
          toReal_eLpNorm ((hF i).sub hw).aestronglyMeasurable] at h₁ h₂
        exact add_le_add h₁ h₂
  have htestPair (i : ι) :
      ‖(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * G i t (F i t) ∂μ) -
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * d t (w t) ∂μ‖ ≤
          K * (lpNorm (G i - d) p.dual.q μ * lpNorm (F i) p.q μ +
            lpNorm d p.dual.q μ * lpNorm (F i - w) p.q μ) := by
    have hiG := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hG i) (hF i)
    have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hw
    have hφG := hiG.bdd_mul hmeas hboundK
    have hφd := hi.bdd_mul hmeas hboundK
    have hdiffInt : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * G i t (F i t) ∂μ) -
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * d t (w t) ∂μ =
          ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * (G i t (F i t) - d t (w t)) ∂μ := by
      rw [← integral_sub hφG hφd]
      apply integral_congr_ae
      filter_upwards with t
      ring
    rw [hdiffInt]
    calc
      _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖φ t.val * (G i t (F i t) - d t (w t))‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, K * ‖G i t (F i t) - d t (w t)‖ ∂μ := by
        apply integral_mono_ae
          (((hiG.sub hi).bdd_mul hmeas hboundK).norm)
          ((hiG.sub hi).norm.const_mul K)
        filter_upwards [hboundK] with t ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = K * ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
          ‖G i t (F i t) - d t (w t)‖ ∂μ := by rw [integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpairBound i) hK
  have hnorm : Tendsto (fun i => ‖
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * G i t (F i t) ∂μ) -
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * d t (w t) ∂μ‖) l (𝓝 0) := by
    apply squeeze_zero (fun i => norm_nonneg _) _ (by simpa using hboundLimit.const_mul K)
    exact htestPair
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_abstractPathQuotient_pairing_limits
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
      φ t.val * ((h i)⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh i) (hsmall i) t) -
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
        (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) l
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) ∧
    Tendsto (fun i => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ),
      φ t.val * ((h i)⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh i) (hsmall i) t) -
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) l
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) ∧
    Tendsto (fun i => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        ((h i)⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j
        (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh i) (hsmall i) t) -
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))) -
          PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ))) l (𝓝 0) := by
  let q (i : ι) : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) → StrongDual ℝ V :=
    Wiener.Resolutivity.Obstacle.rn106AbstractPositivePathQuotient j U hδ (hh i) (hsmall i)
  have hq (i : ι) : q i = PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient
      (b := 0) (T := T) hT hδ (hh i) (hsmall i) f := by
    funext t
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_pathQuotient_eq_primitive hT j U hf hinc hδ (hh i) (hsmall i) t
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
  have hleft := Wiener.Resolutivity.Obstacle.rn106_tendsto_tested_dual_pairing_of_strong
    (b := 0+δ) (T := T-δ) p
    (d := PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f) (w := PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w)
    (F := fun _ : ι => PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w) (G := q)
    hfi hwi (fun _ => hwi) hqmem hconst hqconv hφ
  have hright := Wiener.Resolutivity.Obstacle.rn106_tendsto_tested_dual_pairing_of_strong
    (b := 0+δ) (T := T-δ) p
    (d := PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f) (w := PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w)
    (F := fun i : ι => PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh i) (hsmall i) w)
    (G := q) hfi hwi
    (fun i => PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hδ hw (hh i) (hsmall i))
    hqmem (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub p hδ hw hh hsmall ht)
    hqconv hφ
  exact ⟨hleft, hright, hqconv⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_integrated_positive_part_sandwich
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
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      j (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφnonneg : ∀ x, 0 ≤ φ x) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t
        (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) ∧
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / h)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), φ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) := by
  let q : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) → StrongDual ℝ V :=
    Wiener.Resolutivity.Obstacle.rn106AbstractPositivePathQuotient j U hδ hh hsmall
  have hq : q = PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f := by
    funext t
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_pathQuotient_eq_primitive hT j U hf hinc hδ hh hsmall t
  have hqmem : MemLp q p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
    rw [hq]
    exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_primitiveDifferenceQuotient p.dual hT hδ hf hh hsmall
  have hwi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw
  have hws := PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hδ hw hh hsmall
  have hleft := Wiener.Resolutivity.Obstacle.rn106_integrable_test_mul
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_primitiveDifferenceQuotient p.dual hT hδ hf hh hsmall) hwi) hφ
  have hright := Wiener.Resolutivity.Obstacle.rn106_integrable_test_mul
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_primitiveDifferenceQuotient p.dual hT hδ hf hh hsmall) hws) hφ
  have hmiddle := Wiener.Resolutivity.Obstacle.rn106_integrable_scalarEnergyQuotient U hδ hh hsmall hφ
  have hpoint := Wiener.Resolutivity.Obstacle.rn106_differenceQuotient_bounds j U hshared hδ hh hsmall
  constructor
  · apply integral_mono_ae hleft hmiddle
    filter_upwards [hpoint] with t ht
    have hqt : q t = PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t :=
      congrFun hq t
    have hlow := ht.1
    change q t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ≤ _ at hlow
    rw [hqt] at hlow
    exact mul_le_mul_of_nonneg_left hlow (hφnonneg t.val)
  · apply integral_mono_ae hmiddle hright
    filter_upwards [hpoint] with t ht
    have hqt : q t = PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ hh hsmall f t :=
      congrFun hq t
    have hupp := ht.2
    change _ ≤ q t (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) at hupp
    rw [hqt] at hupp
    exact mul_le_mul_of_nonneg_left hupp (hφnonneg t.val)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_positive_part_energy_test_identity
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 < T)
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D) {U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T}
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V}
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      j (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, (f t (w t)) * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  let g : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ := fun t => f t (w t)
  have hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hf hw
  intro φ hφ hc hs
  obtain ⟨δ,hδ,hsδ⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_exists_test_margin_basic hc hs hT
  let steps : ℕ → ℝ := fun k => (δ/2) * (1/((k:ℝ)+1))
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
  have hsteps : Tendsto steps atTop (𝓝 0) := by
    simpa only [steps, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ/2)
  have hqmem (k : ℕ) : MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        Wiener.Resolutivity.Obstacle.rn106AbstractPositivePathQuotient j U hδ (hstep k) (hsmall k) t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) := by
    have hq : (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        Wiener.Resolutivity.Obstacle.rn106AbstractPositivePathQuotient j U hδ (hstep k) (hsmall k) t) =
        PParabolic.FunctionSpaces.Internal.Evolution.primitiveDifferenceQuotient hT hδ (hstep k) (hsmall k) f := by
      funext t
      exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_pathQuotient_eq_primitive hT j U hf hinc hδ (hstep k) (hsmall k) t
    rw [hq]
    exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_primitiveDifferenceQuotient p.dual hT hδ hf (hstep k) (hsmall k)
  have hpoint (k : ℕ) : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ),
      Wiener.Resolutivity.Obstacle.rn106AbstractPositivePathQuotient j U hδ (hstep k) (hsmall k) t
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ≤
        (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k ∧
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k ≤
        Wiener.Resolutivity.Obstacle.rn106AbstractPositivePathQuotient j U hδ (hstep k) (hsmall k) t
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hstep k) (hsmall k) w t) := by
    have hb := Wiener.Resolutivity.Obstacle.rn106_differenceQuotient_bounds j U hshared hδ (hstep k) (hsmall k)
    filter_upwards [hb] with t ht
    constructor
    · simpa only [Wiener.Resolutivity.Obstacle.rn106AbstractPositivePathQuotient] using ht.1
    · simpa only [Wiener.Resolutivity.Obstacle.rn106AbstractPositivePathQuotient] using ht.2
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
    have houter := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_abstractPathQuotient_pairing_limits hT j U hf hinc hw
      hδ hstep hsmall hsteps hψ
    have hwi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw
    have hleft (k : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        ψ t.val * Wiener.Resolutivity.Obstacle.rn106AbstractPositivePathQuotient j U hδ (hstep k) (hsmall k) t
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
      Wiener.Resolutivity.Obstacle.rn106_integrable_test_mul
        (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hqmem k) hwi) hψ
    have hright (k : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) =>
        ψ t.val * Wiener.Resolutivity.Obstacle.rn106AbstractPositivePathQuotient j U hδ (hstep k) (hsmall k) t
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hstep k) (hsmall k) w t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
      Wiener.Resolutivity.Obstacle.rn106_integrable_test_mul
        (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p (hqmem k)
          (PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hδ hw (hstep k) (hsmall k))) hψ
    have hmid (k : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) => ψ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
      Wiener.Resolutivity.Obstacle.rn106_integrable_scalarEnergyQuotient U hδ (hstep k) (hsmall k) hψ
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
    dsimp only [ψ₁,ψ₂]
    exact (max_zero_sub_max_neg_zero_eq_self (φ x)).symm
  have hsψ₁ : support ψ₁ ⊆ Ioo (0+δ) (T-δ) := by
    intro x hx
    have hφx : x ∈ support φ := by
      apply Function.mem_support.mpr
      intro hzero
      apply hx
      simp [ψ₁,hzero]
    exact hsδ (subset_tsupport φ hφx)
  have hsψ₂ : support ψ₂ ⊆ Ioo (0+δ) (T-δ) := by
    intro x hx
    have hφx : x ∈ support φ := by
      apply Function.mem_support.mpr
      intro hzero
      apply hx
      simp [ψ₂,hzero]
    exact hsδ (subset_tsupport φ hφx)
  have hmiddle₁ := hmiddleLimit hψ₁ hψ₁pos
  have hmiddle₂ := hmiddleLimit hψ₂ hψ₂pos
  have hlim₁ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₁ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) =
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₁ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by rfl
  have hlim₂ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₂ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ f t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) =
    ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₂ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by rfl
  have hmiddle₁' := hmiddle₁.congr' (Eventually.of_forall fun k => by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by rfl)
  have hmiddle₂' := hmiddle₂.congr' (Eventually.of_forall fun k => by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by rfl)
  have hmiddle₁orig : Tendsto (fun k => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₁ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ₁ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
    convert hmiddle₁' using 1
    exact congrArg (fun x : ℝ => 𝓝 x)
        (hlim₁.trans (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_integral_innerProfile hδ g hsψ₁)).symm
  have hmiddle₂orig : Tendsto (fun k => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ), ψ₂ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ₂ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
    convert hmiddle₂' using 1
    exact congrArg (fun x : ℝ => 𝓝 x)
        (hlim₂.trans (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_integral_innerProfile hδ g hsψ₂)).symm
  have hp1 : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ψ₁ t.val * g t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := Wiener.Resolutivity.Obstacle.rn106_integrable_test_mul hg hψ₁
  have hp2 : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ψ₂ t.val * g t)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := Wiener.Resolutivity.Obstacle.rn106_integrable_test_mul hg hψ₂
  have hpairSplit : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ₁ t.val * g t
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) -
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ψ₂ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
    rw [← integral_sub hp1 hp2]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change ψ₁ t.val * g t - ψ₂ t.val * g t = φ t.val * g t
      rw [hsplit,sub_mul]
  have hq1 (k : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) => ψ₁ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
    Wiener.Resolutivity.Obstacle.rn106_integrable_scalarEnergyQuotient U hδ (hstep k) (hsmall k) hψ₁
  have hq2 (k : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+δ) (T-δ) => ψ₂ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hstep k) (hsmall k) t)) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) 0) / steps k))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+δ) (T-δ)) :=
    Wiener.Resolutivity.Obstacle.rn106_integrable_scalarEnergyQuotient U hδ (hstep k) (hsmall k) hψ₂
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
        rw [hsplit,sub_mul]
    have hsub' := hsub.congr' (Eventually.of_forall hseq)
    simpa only [hpairSplit] using hsub'
  have hscalar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_scalar_middle_limit U hφ hc hs hδ hsδ hstep hsmall hsteps
  have heq := tendsto_nhds_unique hmidSigned hscalar
  have hcomm : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      deriv φ t.val * PParabolic.Analysis.Internal.Analysis.positivePartEnergy
        (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by ring
  have hpaircomm : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, φ t.val * g t
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, g t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by ring
  have htest := congrArg Neg.neg heq
  simp only [neg_neg] at htest
  rw [hcomm,hpaircomm] at htest
  linarith

private theorem rn106_moving_positivePart_energy_of_primitive
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 < T)
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T}
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V}
    {w : PParabolic.FunctionSpaces.Evolution.Time 0 T → V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      j (w t) = Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U s) 0 =
          ∫ τ, f τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let Epath : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ) :=
    ⟨fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) 0,
      PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U 0⟩
  have hg : Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T => f τ (w τ))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hf hw
  have htest : ∀ {φ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) 0 *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, (f t (w t)) * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_positive_part_energy_test_identity p hT j hf hw hinc hshared
  have hprimitive := PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive hT Epath hg
    (fun φ hφ hc hs => by
      have hh := htest hφ hc hs
      change (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        Epath (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = _ at hh
      exact hh)
  intro s t hst
  have hpt := hprimitive t
  have hps := hprimitive s
  change Epath t - Epath s = _
  rw [hpt,hps]
  calc
    (Epath (PParabolic.FunctionSpaces.Evolution.initialTime hT) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hT
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T => f τ (w τ)) t) -
      (Epath (PParabolic.FunctionSpaces.Evolution.initialTime hT) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hT
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T => f τ (w τ)) s) =
        PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hT (fun τ => f τ (w τ)) t -
          PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hT (fun τ => f τ (w τ)) s := by ring
    _ = ∫ τ, f τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive_sub hT hg s t hst

/-- Endpoint energy identity for a positive-part truncation of an H-continuous path.
The path itself is only required to have the V-star primitive; the positive part is
represented by the Lp-in-time V-valued function `z`. -/
private theorem rn106_sourceMovingTruncationEnergy_identity_core
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 < T)
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D)
    {y : PParabolic.FunctionSpaces.Evolution.HPath D 0 T}
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V}
    {z : PParabolic.FunctionSpaces.Evolution.Time 0 T → V}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hprimitive : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (y t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (y s) =
          ∫ τ, f τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hzpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      j (z t) = Lp.posPart (y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (y t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (y s) 0 =
          ∫ τ, f τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  exact rn106_moving_positivePart_energy_of_primitive
    p hT j hf hz hprimitive hzpos

private theorem rn106_cDataDomain_isBounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : Bornology.IsBounded d.D := by
  let K : Set (PParabolic.Space n) :=
    (fun y : PParabolic.HilbertVec n => d.center + PParabolic.HilbertVec.toVec y) ''
      Metric.closedBall (0 : PParabolic.HilbertVec n) d.radius
  have hK : IsCompact K := by
    apply (ProperSpace.isCompact_closedBall (0 : PParabolic.HilbertVec n) d.radius).image
    exact continuous_const.add (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  apply hK.isBounded.subset
  intro x hx
  change x - d.center ∈ PParabolic.euclideanBall d.radius at hx
  change PParabolic.spatialLength (x - d.center) < d.radius at hx
  let y : PParabolic.HilbertVec n := PParabolic.HilbertVec.ofVec (x - d.center)
  refine ⟨y, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    rw [show ‖y‖ = PParabolic.spatialLength (x - d.center) by
      dsimp [y]
      exact (PParabolic.Analysis.spatialLength_eq_norm (x - d.center)).symm]
    exact hx.le
  · have hy : y.toVec = x - d.center := by
      dsimp [y]
      exact PParabolic.HilbertVec.toVec_ofVec _
    change d.center + y.toVec = x
    rw [hy]
    abel

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_memLp_sourceTime_restrict {X : Type*}
    [NormedAddCommGroup X] {T : ℝ} {q : ℝ≥0∞} {f : ℝ → X}
    (hf : MemLp f q (PParabolic.FunctionSpaces.timeMeasure T)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have hrest : MemLp (fun t : ℝ => f t) q (volume.restrict (Ioo 0 T)) := by
    simpa only [PParabolic.FunctionSpaces.timeMeasure] using hf
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
      (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)) =
        volume.restrict (Set.Ioo 0 T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  rw [← hmap] at hf
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff.mp hf

private theorem rn106_integrableTime_of_memLp {X : Type*} [TopologicalSpace X]
    [ContinuousENorm X] {T : ℝ} {q : ℝ≥0∞}
    {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → X}
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) (hq : 1 ≤ q) :
    Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := hf.integrable hq

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_movingProfile_memLp_time {n : ℕ} (hn : 1 ≤ n) {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T) (c : Set.Icc (0 : ℝ) T → ℝ)
    (hc : Continuous c) (hc0 : ∀ t, 0 ≤ c t)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT c hc0 u t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have h := PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_memLp hn p hD hDb T hT c hc hc0 u
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_memLp_sourceTime_restrict h.2

private theorem rn106_ae_sourceTime_restrict {T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂PParabolic.FunctionSpaces.timeMeasure T, P x) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t.val := by
  have hrest : ∀ᵐ x ∂volume.restrict (Ioo 0 T), P x := by
    simpa only [PParabolic.FunctionSpaces.timeMeasure] using hP
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
      (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)) =
        volume.restrict (Set.Ioo 0 T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hmap' : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = volume.restrict (Ioo 0 T) := by
    simpa only [PParabolic.FunctionSpaces.timeMeasure] using hmap
  rw [← hmap'] at hrest
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hrest

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_integral_sourceTime_eq_time {T : ℝ} (g : ℝ → ℝ) :
    (∫ x, g x ∂PParabolic.FunctionSpaces.timeMeasure T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, g t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  simpa only [PParabolic.FunctionSpaces.timeMeasure, PParabolic.FunctionSpaces.Evolution.timeMeasure] using
    (integral_subtype_comap measurableSet_Ioo g).symm

private theorem rn106_memLp_scalar_mul_fixed {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞}
    (a : α → ℝ) (ha : MemLp a q μ) (x : X) :
    MemLp (fun t => a t • x) q μ := by
  have hx : MemLp (fun _ : α => x) ⊤ μ := memLp_top_const x
  change MemLp (a • fun _ : α => x) q μ
  exact MemLp.smul hx ha

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_reverse_difference_aux
    {ι A : Type*} [AddCommGroup A] (F : ι → A) (R : ι → ι → Prop)
    (I : ι → ι → A)
    (hinc : ∀ s t, R s t → F t - F s = I s t) :
    ∀ s t, R t s → F t - F s = -I t s := by
  intro s t hts
  have hforward := hinc t s hts
  calc
    F t - F s = -(F s - F t) := by abel
    _ = -I t s := congrArg Neg.neg hforward

private theorem rn106_valueShift {n : ℕ} {D : Set (PParabolic.Space n)}
    (one : PParabolic.FunctionSpaces.ValueLp D)
    (hone : (one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (1 : ℝ))
    (a : ℝ) (v : PParabolic.FunctionSpaces.ValueLp D) :
    (a • one - v : PParabolic.FunctionSpaces.ValueLp D) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => a - v x := by
  have hscaled : (a • one : PParabolic.FunctionSpaces.ValueLp D) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => a := by
    have hmul := Lp.coeFn_smul a one
    filter_upwards [hmul, hone] with x hmul hone
    calc
      (a • one) x = a • one x := hmul
      _ = a := by simp [hone]
  have hsub := Lp.coeFn_sub (a • one) v
  filter_upwards [hsub, hscaled] with x hsub hscaled
  calc
    (a • one - v) x = (a • one) x - v x := hsub
    _ = a - v x := by rw [hscaled]

private theorem rn106_rawShiftValue {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    (one : PParabolic.FunctionSpaces.ValueLp D)
    (hone : (one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (1 : ℝ))
    (a : ℝ) (v : PParabolic.MixedGraph p hD) :
    (a • one - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.FunctionSpaces.ValueLp D) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => a - v.val.snd x := by
  have hscaled : (a • one : PParabolic.FunctionSpaces.ValueLp D) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => a := by
    have hmul := Lp.coeFn_smul a one
    filter_upwards [hmul, hone] with x hmul hone
    calc
      (a • one) x = a • one x := hmul
      _ = a := by simp [hone]
  have hvalue : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      v.val.snd := EventuallyEq.rfl
  have hsub := Lp.coeFn_sub (a • one)
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
  filter_upwards [hsub, hscaled, hvalue] with x hsub hscaled hvalue
  calc
    (a • one - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) x =
        (a • one) x - (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) x := hsub
    _ = a - v.val.snd x := by rw [hscaled, hvalue]

private theorem rn106_movingTruncation_inclusion_posPart {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {hD : IsOpen D} (hn : 1 ≤ n)
    (one : PParabolic.FunctionSpaces.ValueLp D)
    (hone : (one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (1 : ℝ))
    (d : Set.Ici (0 : ℝ)) (v : PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v) =
      Lp.posPart (-d.val • one - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
  have hsource := PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD d v
  have hraw := rn106_rawShiftValue (D := D) (hD := hD) one hone (-d.val) v
  have hpos := Lp.coeFn_posPart (-d.val • one - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)
  apply Lp.ext
  filter_upwards [hsource.1, hraw, hpos] with x hsource hraw hpos
  calc
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v)) x =
        max (-d.val - v.val.snd x) 0 := hsource
    _ = max ((-d.val • one - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) x) 0 := by
      rw [hraw]
    _ = (Lp.posPart (-d.val • one - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) x := hpos.symm

private theorem rn106_movingTruncation_inclusion_posPart_at {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {hD : IsOpen D} (hn : 1 ≤ n)
    (one : PParabolic.FunctionSpaces.ValueLp D)
    (hone : (one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (1 : ℝ))
    (d : Set.Ici (0 : ℝ)) (a : ℝ) (ha : d.val = a)
    (v : PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart hn p hD d v) =
      Lp.posPart (-a • one - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
  have h := rn106_movingTruncation_inclusion_posPart hn one hone d v
  rw [← ha]
  exact h

private theorem rn106_posPart_shift_congr {n : ℕ} {D : Set (PParabolic.Space n)}
    (one : PParabolic.FunctionSpaces.ValueLp D)
    (hone : (one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (1 : ℝ))
    (a : ℝ) {v w : PParabolic.FunctionSpaces.ValueLp D}
    (hvw : (v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (w : PParabolic.Space n → ℝ)) :
    Lp.posPart (a • one - v) = Lp.posPart (a • one - w) := by
  have hpv := Lp.coeFn_posPart (a • one - v)
  have hpw := Lp.coeFn_posPart (a • one - w)
  have hshiftv := rn106_valueShift one hone a v
  have hshiftw := rn106_valueShift one hone a w
  apply Lp.ext
  filter_upwards [hpv, hpw, hshiftv, hshiftw, hvw] with x hpv hpw hshiftv hshiftw hvw
  rw [hpv, hpw, hshiftv, hshiftw, hvw]

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_scalar_A3_increment
    {p : PParabolic.Exponent} {T : ℝ} (hT : 0 < T)
    {c : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ} {dc : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hc : MemLp c p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hdc : MemLp dc p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : ∀ (v : ℝ) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ((dc t) • (ContinuousLinearMap.id ℝ ℝ)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (c t) v * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    {C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)}
    (hC : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => c t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      C t - C s = ∫ τ, dc τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let j : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hdc' : MemLp (fun t => dc t • j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    PParabolic.Equation.Internal.Evolution.memLp_const_smul_source dc hdc j
  obtain ⟨C₀, hC₀, _huniq⟩ := PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent j hT hc hdc' hweak
  have hEq : C₀ = C := by
    apply PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT C₀ C
    filter_upwards [hC₀.1.symm.trans hC] with t ht
    simpa only [j, ContinuousLinearMap.id_apply] using ht
  intro s t hst
  have hinc := hC₀.2.1 s t hst
  rw [hEq] at hinc
  have happly := congrArg (fun F : StrongDual ℝ ℝ => F 1) hinc
  have hi : Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T => dc τ • j)
      (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
    (hdc'.integrable p.dual.q_one_lt.le).mono_measure Measure.restrict_le_self
  rw [ContinuousLinearMap.integral_apply hi] at happly
  simpa [PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply, j, smul_apply] using happly

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_boundary_shift_increment
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (PParabolic.Space n)} {T : ℝ}
    (j : V →L[ℝ] PParabolic.FunctionSpaces.ValueLp D) (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ))
    (one : PParabolic.FunctionSpaces.ValueLp D) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (y : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (hy : ∀ r, y r = -C r • one - U r)
    {G : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V}
    {dc : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ} (k : StrongDual ℝ V)
    (hk : k = PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j one)
    (hU : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) -
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s) =
          ∫ τ, G τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hC : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      C t - C s = ∫ τ, dc τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (hst : s.val ≤ t.val)
    (hGi : Integrable G (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t))
    (hdci : Integrable dc (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) :
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (y t) -
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (y s) =
        ∫ τ, -G τ - dc τ • k ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hmap (r : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) :
      PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (y r) =
        -(C r) • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j one -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U r) := by
    rw [hy r]
    simp only [map_sub, map_smul]
  calc
    _ = (-(C t) • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j one -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t)) -
        (-(C s) • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j one -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s)) := by rw [hmap t, hmap s]
    _ = -(C t - C s) • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j one -
        (PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U t) -
          PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual j (U s)) := by module
    _ = -(∫ τ, dc τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) • k -
        ∫ τ, G τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by rw [hC s t hst, hU s t hst, hk]
    _ = ∫ τ, -G τ - dc τ • k ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      symm
      calc
        ∫ τ, -G τ - dc τ • k ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t =
            (∫ τ, -G τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) -
              ∫ τ, dc τ • k ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t :=
          integral_sub hGi.neg (hdci.smul_const k)
        _ = -(∫ τ, G τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) -
              (∫ τ, dc τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) • k := by
          rw [integral_neg, integral_smul_const]
        _ = -(∫ τ, dc τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) • k -
              ∫ τ, G τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by module

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_sourceProfile_bridge
    {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) (one : PParabolic.FunctionSpaces.ValueLp D)
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ))
    (hCnonneg : ∀ t, 0 ≤ C t)
    (hone : (one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (1 : ℝ))
    (hUae : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    MemLp (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u)
      p.q (PParabolic.FunctionSpaces.timeMeasure T) ∧
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u t.val)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
        (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u t.val) =
      Lp.posPart (-(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) • one -
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) := by
  have hZSource := PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_memLp hn p hD hDb
    T hT C C.continuous hCnonneg u
  have hZTime := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rn106_movingProfile_memLp_time hn hD hDb hT C
    C.continuous hCnonneg u
  refine ⟨hZSource.2, hZTime, ?_⟩
  filter_upwards [hUae] with t hUt
  have hlevel : (PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT C hCnonneg t.val).val =
      C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    simpa only [PParabolic.FunctionSpaces.Evolution.Time.toClosed] using
      PParabolic.Obstacle.Internal.sourceTimeMovingLevel_agreesOn hT C hCnonneg t.property
  have hpoint := Wiener.Resolutivity.Obstacle.rn106_movingTruncation_inclusion_posPart_at hn
    one hone (PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT C hCnonneg t.val)
    (C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) hlevel (u.1 t.val)
  have hUtFun : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val) : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) :=
    Lp.ext_iff.mp hUt
  have hshift := Wiener.Resolutivity.Obstacle.rn106_posPart_shift_congr one hone
    (-(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) hUtFun
  exact hpoint.trans hshift


end Wiener.Resolutivity.Obstacle
