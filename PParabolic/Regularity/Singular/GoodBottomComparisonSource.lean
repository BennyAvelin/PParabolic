/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Weak.WeakTruncation
public import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.Regularity.Singular.Comparison.RestrictedEnergy
public import PParabolic.Equation.Weak.Trace.Coherence
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
import Mathlib.Topology.Order.ProjIcc
public import PParabolic.Regularity.Singular.Lower
public import PParabolic.Regularity.Singular.Lower.EssentialInfimum
import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
import PParabolic.Existence.Reaction.HomogeneousBoundsProvider
import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Regularity.Singular.Comparison.OrderedLateral
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.Equation.Scaling.Reception.TimeTranslation
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
public import PParabolic.Regularity.Upper.Continuous.Degenerate.Exhaustion
public import PParabolic.Regularity.Moser.Cutoff.Measures
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.HPath
end Wiener.LocalEnergy.Singular.HPath
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.weakIntegrand_add_test {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {φ ψ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (φ+ψ) = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ + PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ := by
  funext y
  have hd := fderiv_add (hφ.differentiable (by simp)).differentiableAt
    (hψ.differentiable (by simp)).differentiableAt (x := y)
  have ht : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ+ψ) y = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y + PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    rw [hd]
    rfl
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ+ψ) y = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y + PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ y := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (φ+ψ) y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
    rw [hd]
    rfl
  simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,ht,hg,inner_add_right,Pi.add_apply,mul_add]
  ring

/-- Both raw supersolution signs yield the full test equation on an interior
cylinder. General smooth tests are differences of two nonnegative smooth tests. -/
private theorem Raw.IsWeakSupersolutionOn.local_solution_of_neg {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hneg : PParabolic.IsWeakSupersolutionWith p U (fun y => -u y) (fun y => -G y))
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G := by
  have hE := hu.1.2.2 D hD hcD a b hab hQ
  have hplus : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u G := by
    simpa only [neg_neg] using hneg.neg_local_subsolution D hD hcD a b hab hQ
  have hminus := hu.neg_local_subsolution D hD hcD a b hab hQ
  have hnonneg (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b)) (hφ : ∀ y, 0 ≤ φ.val y) :
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
    apply le_antisymm (hplus.inequality φ hφ)
    have hn := hminus.inequality φ hφ
    have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => -u y) (fun y => -G y) φ =
        fun y => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y := by
      funext y
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.Internal.Evolution.pFlux_neg,inner_neg_left]
      ring
    rw [heq,integral_neg] at hn
    exact neg_nonpos.mp hn
  refine ⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hE)), ?_⟩
  intro φ
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    φ.property.2.1 (hD.prod isOpen_Ioo) φ.property.2.2
  obtain ⟨C,hC⟩ := φ.property.2.1.exists_bound_of_continuous φ.property.1.continuous
  let ζ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b) :=
    ⟨fun y => |C| *χ y, contDiff_const.mul hχ, hcχ.mul_left,
      (tsupport_mul_subset_right (f := fun _ => |C|) (g := χ)).trans hsχ⟩
  have hζ : ∀ y, 0 ≤ ζ.val y := fun y => mul_nonneg (abs_nonneg C) (hχ01 y).1
  have hsum : ∀ y, 0 ≤ (φ+ζ).val y := by
    intro y
    change 0 ≤ φ.val y + |C| *χ y
    by_cases hy : y ∈ tsupport (φ : PParabolic.Space n × ℝ → ℝ)
    · have hχy : χ y = 1 := (eventually_nhdsSet_iff_forall.mp hχone y hy).self_of_nhds
      rw [hχy,mul_one]
      have hbound := (abs_le.mp (show |φ.val y| ≤ C by simpa only [Real.norm_eq_abs] using hC y)).1
      linarith only [hbound,le_abs_self C]
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_add]
      exact hζ y
  have hi := hnonneg (φ+ζ) hsum
  have hz := hnonneg ζ hζ
  have hlin : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (φ+ζ) = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ + PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ζ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.weakIntegrand_add_test p u G φ.property.1 ζ.property.1
  change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (φ.val+ζ.val) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 at hi
  rw [hlin] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add
    ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand_C1 (hE := hE) (φ.property.1.of_le (by simp)) φ.property.2.1))
    ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand_C1 (hE := hE) (ζ.property.1.of_le (by simp)) ζ.property.2.1)),hz,add_zero] at hi
  exact hi

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Comparison

/-- Full energy witnesses restrict through the literal zero extension of inner tests. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.restrict_full_energy_witness {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D U : Set (PParabolic.Space n)} {hoD : IsOpen D} {hoU : IsOpen U}
    {hbD : Bornology.IsBounded D} {hbU : Bornology.IsBounded U} {a b : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hUD : U ⊆ D)
    {P : PParabolic.FunctionSpaces.Evolution.HPath D a b} {z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hoD}
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD}
    (hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoD hbD hp P z d) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoU hbU hp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD P)
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD (z t))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) := by
  refine ⟨(PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD).comp_memLp' hP.1,
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD).comp_memLp' hP.2.1, ?_, ?_⟩
  · filter_upwards [hP.2.2.1] with t ht
    have htU : (z t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (P.interior t : PParabolic.Space n → ℝ) :=
      ae_mono (Measure.restrict_mono hUD le_rfl) ht
    exact (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hoD hoU hUD (z t)).trans
      (htU.trans (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (P.interior t)).symm)
  · intro v φ hφ hcφ hsφ
    have hi := hP.2.2.2 (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v) φ hφ hcφ hsφ
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual_apply]
    rw [← hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => congrArg (fun y : ℝ => y * deriv φ t.val)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictValue_inner_zeroExtension hp hUD (P.interior t) v)

/-- An interior spatial restriction removes the cutoff from both the path and
its physical gradient, and retains the homogeneous equation for every inner test. -/
private theorem exists_inner_full_homogeneous_path {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D U : Set (PParabolic.Space n)} (hoD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hoU : IsOpen U) (hbU : Bornology.IsBounded U)
    (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    {a b : ℝ} (hab : a < b) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, |u y| ≤ M) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath U a b) (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hoU)
      (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoU hbU),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoU hbU hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoU hbU hp (fun _ => 0) z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
          fun x => G (x,t.val)) := by
  obtain ⟨q,hq,hcq,hsq,_hq01,hqone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcU hoD hUD
  have hsub : U ⊆ D := subset_closure.trans hUD
  have hqnear (x : PParabolic.Space n) (hx : x ∈ U) : q =ᶠ[𝓝 x] fun _ => 1 :=
    eventually_nhdsSet_iff_forall.mp hqone x (subset_closure hx)
  have hqvalue (x : PParabolic.Space n) (hx : x ∈ U) : q x = 1 :=
    (hqnear x hx).self_of_nhds
  have hqgradient (x : PParabolic.Space n) (hx : x ∈ U) : PParabolic.FunctionSpaces.smoothSpatialGradient q x = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
    rw [(hqnear x hx).fderiv_eq, fderiv_const_apply]
    rfl
  obtain ⟨P,z,d,hP,hraw,hgrad,hdual⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_cutoff_energyPath_of_energyOn (hn := hn) (ho := hoD) (hb := hbD) hp hab hu hE
      hM hbound q hq hcq hsq
  let zi : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hoU :=
    fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hsub (z t)
  let di : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoU hbU :=
    fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hsub (d t)
  have hGi : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((zi t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        fun x => G (x,t.val) := by
    filter_upwards [hgrad] with t ht
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p hoD hoU hsub (z t),
      ae_mono (Measure.restrict_mono hsub le_rfl) ht,
      ae_restrict_mem hoU.measurableSet] with x hx hgx hxU
    change (zi t).val.snd x = _ at hx
    rw [hx,hgx,hqvalue x hxU,hqgradient x hxU,one_smul,smul_zero,add_zero]
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hsub P, zi, di,
    PParabolic.Regularity.Internal.LocalEnergy.Singular.restrict_full_energy_witness hp hsub hP, ?_, ?_, hGi⟩
  · filter_upwards [hdual,hGi] with t ht hGt
    intro v
    have hind : (fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
        (q x • (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hsub v).gradientLp x +
          (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hsub v).scalarLp x •
            PParabolic.FunctionSpaces.smoothSpatialGradient q x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        U.indicator (fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x)) := by
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_gradientLp_ae hsub v,
        PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_scalarLp_ae hsub v] with x hx hv
      rw [hx,hv]
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU,indicator_of_mem hxU,indicator_of_mem hxU,
          hqvalue x hxU,hqgradient x hxU,one_smul,smul_zero,add_zero]
      · rw [indicator_of_notMem hxU,indicator_of_notMem hxU,indicator_of_notMem hxU,
          smul_zero,zero_smul,add_zero,inner_zero_right]
    have hint := PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator hoU hsub hind
    change d t (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hsub v) + _ = _
    rw [ht (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hsub v),hint]
    have he : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zi t).val.snd x)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure U) =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure U := by
      apply integral_congr_ae
      filter_upwards [hGt] with x hx
      rw [hx]
    rw [he]
    simp only [zero_mul,integral_zero,neg_add_cancel]
  · have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw (R := fun y => q y.1*u y) hsub P hraw
    filter_upwards [hi] with t ht
    filter_upwards [ht,ae_restrict_mem hoU.measurableSet] with x hx hxU
    rw [hx,hqvalue x hxU,one_mul]

end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

private theorem forced_equation_pullback {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a H : ℝ}
    {z : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) :
    let z0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.Sobolev p ho :=
      fun t => z (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
    let d0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
      fun t => d (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z0 d0 := by
  let z0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.Sobolev p ho :=
    fun t => z (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
  let d0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    fun t => d (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
  have hmp : MeasurePreserving (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable,
      PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with t ht
  intro φ
  exact ht φ

private theorem raw_representatives_pullback {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {a H : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H)} {z : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Sobolev p ho}
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H),
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) :
    let P0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 H :=
      ⟨fun t => P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
        P.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
    let z0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.Sobolev p ho :=
      fun t => z (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H,
      (fun x => u (x,a+t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P0.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,a+t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((z0 t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
  let P0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 H :=
    ⟨fun t => P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
      P.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
  let z0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.Sobolev p ho :=
    fun t => z (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
  have hmp : MeasurePreserving (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable,
      PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hraw] with t ht
  constructor
  · have he : P0.interior t = P.interior (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) := by
      have hc : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
          PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) := by
        apply Subtype.ext
        rfl
      change P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =
        P (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t))
      exact congrArg P hc
    rw [he]
    filter_upwards [ht.1] with x hx
    simpa [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime] using hx
  · filter_upwards [ht.2] with x hx
    simpa [z0, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime] using hx

private theorem initial_slice_pullback {n : ℕ} {D : Set (PParabolic.Space n)} {a H : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H)} {f : PParabolic.Space n → ℝ} (hH : 0 < H)
    (hinit : P (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] f) :
    let P0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 H :=
      ⟨fun t => P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
        P.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
    (P0 (PParabolic.FunctionSpaces.Evolution.initialTime hH) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] f := by
  let P0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 H :=
    ⟨fun t => P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
      P.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
  have hc : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.initialTime hH) =
      PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right a hH) := by
    apply Subtype.ext
    simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime]
  change (P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.initialTime hH)) :
    PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] f
  rw [hc]
  exact hinit

end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

private theorem negPart_eq_zero_of_ae_nonneg {n : ℕ} {D : Set (PParabolic.Space n)}
    (f : PParabolic.FunctionSpaces.ValueLp D) (hf : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ f x) :
    Lp.negPart f = 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_negPart_eq_max f, hf,
    Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hfx hz
  rw [hx, hz]
  exact max_eq_right (by linarith)

private theorem posPart_eq_zero_of_ae_nonpos {n : ℕ} {D : Set (PParabolic.Space n)}
    (f : PParabolic.FunctionSpaces.ValueLp D) (hf : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, f x ≤ 0) :
    Lp.posPart f = 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart f, hf,
    Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hfx hz
  rw [hx, hz]
  exact max_eq_right hfx

/-- Interior almost-everywhere range bounds extend to every closed slice of a
continuous L2 path. The order cones are closed in L2, so this includes both
endpoints without assigning raw values there. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.HPath.bounds_of_interior_ae_bounds {n : ℕ} {D : Set (PParabolic.Space n)}
    {b T : ℝ} (hbt : b < T) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)) (m M : ℝ)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      m ≤ P.interior t x ∧ P.interior t x ≤ M) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, m ≤ P t x ∧ P t x ≤ M := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := hfinite
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hm : MemLp (fun _ : PParabolic.Space n => m) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const m
  have hM : MemLp (fun _ : PParabolic.Space n => M) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const M
  let cm : PParabolic.FunctionSpaces.ValueLp D := hm.toLp (fun _ => m)
  let cM : PParabolic.FunctionSpaces.ValueLp D := hM.toLp (fun _ => M)
  have hcm : (cm : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => m := hm.coeFn_toLp
  have hcM : (cM : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => M := hM.coeFn_toLp
  let low : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.ValueLp D) :=
    ⟨fun t => P t - cm, P.continuous.sub continuous_const⟩
  let high : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, PParabolic.FunctionSpaces.ValueLp D) :=
    ⟨fun t => P t - cM, P.continuous.sub continuous_const⟩
  let lowNorm : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) :=
    ⟨fun t => ‖Lp.negPart (low t)‖,
      (Lp.continuous_negPart.comp low.continuous).norm⟩
  let highNorm : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) :=
    ⟨fun t => ‖Lp.posPart (high t)‖,
      (Lp.continuous_posPart.comp high.continuous).norm⟩
  have hlowAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => lowNorm (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      fun _ => 0 := by
    filter_upwards [hbound] with t ht
    have hpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (P.interior t - cm) x := by
      filter_upwards [ht, hcm,
        Lp.coeFn_sub (P.interior t) cm] with x hx hc hs
      rw [hs]
      change 0 ≤ (P.interior t : PParabolic.Space n → ℝ) x - (cm : PParabolic.Space n → ℝ) x
      rw [hc]
      exact sub_nonneg.mpr hx.1
    have hz := Wiener.LocalEnergy.Singular.negPart_eq_zero_of_ae_nonneg (P.interior t - cm) hpos
    change ‖Lp.negPart (P.interior t - cm)‖ = 0
    simp [hz]
  have hhighAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => highNorm (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      fun _ => 0 := by
    filter_upwards [hbound] with t ht
    have hnonpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (P.interior t - cM) x ≤ 0 := by
      filter_upwards [ht, hcM,
        Lp.coeFn_sub (P.interior t) cM] with x hx hc hs
      rw [hs]
      change (P.interior t : PParabolic.Space n → ℝ) x - (cM : PParabolic.Space n → ℝ) x ≤ 0
      rw [hc]
      exact sub_nonpos.mpr hx.2
    have hz := Wiener.LocalEnergy.Singular.posPart_eq_zero_of_ae_nonpos (P.interior t - cM) hnonpos
    change ‖Lp.posPart (P.interior t - cM)‖ = 0
    simp [hz]
  have hlow := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt lowNorm 0 hlowAE
  have hhigh := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt highNorm 0 hhighAE
  intro t
  have hlo : Lp.negPart (P t - cm) = 0 := by
    apply norm_eq_zero.mp
    have he := congrArg (fun f : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) => f t) hlow
    change ‖Lp.negPart (P t - cm)‖ = 0 at he
    exact he
  have hhi : Lp.posPart (P t - cM) = 0 := by
    apply norm_eq_zero.mp
    have he := congrArg (fun f : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) => f t) hhigh
    change ‖Lp.posPart (P t - cM)‖ = 0 at he
    exact he
  have hloAE : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, m ≤ P t x := by
    have hzero : (Lp.negPart (P t - cm) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 := by
      simpa only [hlo] using (Lp.coeFn_zero (ℝ) (2 : ℝ≥0∞) (PParabolic.FunctionSpaces.spatialMeasure D))
    filter_upwards [Lp.coeFn_negPart_eq_max (P t - cm),
      Lp.coeFn_sub (P t) cm, hcm, hzero] with x hneg hsub hc hz
    rw [hneg, hsub] at hz
    change max (-(P t x - cm x)) 0 = (0 : ℝ) at hz
    rw [hc] at hz
    change max (-(P t x - m)) 0 = 0 at hz
    have hle : max (-(P t x - m)) 0 ≤ 0 := by rw [hz]
    have hx := (max_le_iff.mp hle).1
    linarith
  have hhiAE : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, P t x ≤ M := by
    have hzero : (Lp.posPart (P t - cM) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 := by
      simpa only [hhi] using (Lp.coeFn_zero (ℝ) (2 : ℝ≥0∞) (PParabolic.FunctionSpaces.spatialMeasure D))
    filter_upwards [Lp.coeFn_posPart (P t - cM),
      Lp.coeFn_sub (P t) cM, hcM, hzero] with x hpos hsub hc hz
    rw [hpos, hsub] at hz
    change max (P t x - cM x) 0 = (0 : ℝ) at hz
    rw [hc] at hz
    change max (P t x - M) 0 = 0 at hz
    have hle : max (P t x - M) 0 ≤ 0 := by rw [hz]
    have hx := (max_le_iff.mp hle).1
    linarith
  filter_upwards [hloAE, hhiAE] with x hx hy
  exact ⟨hx, hy⟩

end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy.Weak.Trace
open Wiener.Evolution

/-- A specified forward L2 Lebesgue value is the actual initial value of any
continuous L2 path representing the same raw slices. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.initial_value_eq_of_forward_average {n : ℕ} {D : Set (PParabolic.Space n)}
    {b T : ℝ} (hbT : b < T) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (u : PParabolic.Space n × ℝ → ℝ) (q : PParabolic.Space n → ℝ)
    (hq : MemLp q 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val))
    (havg : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ t in Ioo b (b+h), eLpNorm (fun x => u (x,t)-q x) 2 (PParabolic.FunctionSpaces.spatialMeasure D))
      (𝓝[>] 0) (𝓝 0)) :
    (P (PParabolic.FunctionSpaces.Evolution.initialTime hbT) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q := by
  let Q := hq.toLp q
  suffices heq : P (PParabolic.FunctionSpaces.Evolution.initialTime hbT) = Q by
    rw [heq]
    exact hq.coeFn_toLp
  by_contra hne
  let e : ℝ := dist (P (PParabolic.FunctionSpaces.Evolution.initialTime hbT)) Q / 2
  have he : 0 < e := half_pos (dist_pos.mpr hne)
  let F : ℝ → PParabolic.FunctionSpaces.ValueLp D := fun t => P (projIcc b T hbT.le t)
  have hF : Continuous F := P.continuous.comp continuous_projIcc
  have hFb : F b = P (PParabolic.FunctionSpaces.Evolution.initialTime hbT) := by
    dsimp only [F]
    rw [projIcc_left]
    rfl
  have hnear : ∀ᶠ t in 𝓝 b, e < dist (F t) Q := by
    have hedist : e < dist (F b) Q := by rw [hFb]; exact half_lt_self (dist_pos.mpr hne)
    exact (hF.dist continuous_const).continuousAt.eventually (lt_mem_nhds hedist)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < min δ (T-b) := by
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
      (gt_mem_nhds (lt_min hδ (sub_pos.mpr hbT)))] with h hh hlt
    exact ⟨hh,hlt⟩
  have hsections : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ ht : t ∈ Ioo b T,
      eLpNorm (fun x => u (x,t)-q x) 2 (PParabolic.FunctionSpaces.spatialMeasure D) =
        edist (P ⟨t, ht.1.le, ht.2.le⟩) Q := by
    apply (ae_restrict_iff_subtype measurableSet_Ioo).mpr
    filter_upwards [hraw] with t ht hmem
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    filter_upwards [ht, hq.coeFn_toLp] with x hx hqx
    change u (x,t.val)-q x = P.interior t x-Q x
    rw [hx,hqx]
  have hbound : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ENNReal.ofReal e ≤ ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo b (b+h), eLpNorm (fun x => u (x,t)-q x) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hsmall] with h hh
    have hsub : Ioo b (b+h) ⊆ Ioo b T := by
      intro t ht
      exact ⟨ht.1, by linarith only [ht.2, (lt_min_iff.mp hh.2).2]⟩
    have hlow : ∀ᵐ t ∂volume.restrict (Ioo b (b+h)),
        ENNReal.ofReal e ≤ eLpNorm (fun x => u (x,t)-q x) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hsections,
        ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [ht (hsub hmem), edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have hdist : dist t b < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hmem.1)]
        linarith only [hmem.2, (lt_min_iff.mp hh.2).1]
      have hf := (hball hdist).le
      have hp : F t = P ⟨t,(hsub hmem).1.le,(hsub hmem).2.le⟩ := by
        dsimp only [F]
        rw [projIcc_of_mem hbT.le ⟨(hsub hmem).1.le,(hsub hmem).2.le⟩]
      rwa [hp] at hf
    have hi := lintegral_mono_ae hlow
    rw [lintegral_const, Measure.restrict_apply_univ] at hi
    have hmeasure : ENNReal.ofReal h⁻¹ * volume (Ioo b (b+h)) = 1 := by
      rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_inv_of_pos hh.1]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hh.1)
        ENNReal.ofReal_ne_top
    calc
      ENNReal.ofReal e = ENNReal.ofReal h⁻¹ *
          (ENNReal.ofReal e * volume (Ioo b (b+h))) := by
        rw [mul_left_comm, hmeasure, mul_one]
      _ ≤ _ := mul_le_mul_right hi _
  have hz : ENNReal.ofReal e ≤ 0 := ge_of_tendsto havg hbound
  exact (ENNReal.ofReal_pos.mpr he).not_ge hz

end Wiener.LocalEnergy.Weak.Trace

namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt {n : ℕ} {r R : ℝ} (h : r < R) :
    closure (PParabolic.euclideanBall (n := n) r) ⊆ PParabolic.euclideanBall R := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hcl : closure (PParabolic.euclideanBall (n := n) r) ⊆ {x | PParabolic.spatialLength x ≤ r} :=
    closure_minimal (fun x hx => show PParabolic.spatialLength x ≤ r from le_of_lt hx) (isClosed_Iic.preimage hc)
  exact fun _ hx => (hcl hx).trans_lt h

/-- Original two-sign raw data and the specified good bottom produce an
uncut homogeneous full energy path on the source inner ball. -/
private theorem exists_raw_good_bottom_full_path {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R s H m M : ℝ) (hR : 0 < R) (hH : 0 < H)
    (U : Set (PParabolic.Space n × ℝ))
    (hQ : closure (PParabolic.euclideanBall (n := n) (8*R)) ×ˢ Icc s (s+H) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hneg : PParabolic.IsWeakSupersolutionWith p U (fun y => -u y) (fun y => -G y))
    (hbound : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) (8*R) ×ˢ Ioo s (s+H)),
      m ≤ u y ∧ u y ≤ M)
    (hgood : MemLp (fun x => u (x,s)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (7*R))) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (7*R)))) (𝓝[>] 0) (𝓝 0)) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) s (s+H))
      (z : PParabolic.FunctionSpaces.Evolution.Time s (s+H) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (6*R)))
      (d : PParabolic.FunctionSpaces.Evolution.Time s (s+H) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R))),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
        hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp (fun _ => 0) z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s+H),
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
          fun x => u (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s+H),
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
          fun x => G (x,t.val)) ∧
      ((P (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right s hH)) : PParabolic.Space n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))] fun x => u (x,s)) := by
  have h67 : closure (PParabolic.euclideanBall (n := n) (6*R)) ⊆ PParabolic.euclideanBall (7*R) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt (by linarith only [hR])
  have h78 : closure (PParabolic.euclideanBall (n := n) (7*R)) ⊆ PParabolic.euclideanBall (8*R) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt (by linarith only [hR])
  have h7Q : closure (PParabolic.euclideanBall (n := n) (7*R)) ×ˢ Icc s (s+H) ⊆ U := by
    intro y hy
    exact hQ ⟨subset_closure (h78 hy.1),hy.2⟩
  have hcompact (r : ℝ) : IsCompact (closure (PParabolic.euclideanBall (n := n) r)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (PParabolic.Analysis.isBounded_euclideanBall r).closure
  have hlocal := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.local_solution_of_neg (hu := hu) hneg (PParabolic.euclideanBall (7*R))
    (PParabolic.Analysis.isOpen_euclideanBall (7*R)) (hcompact (7*R)) s (s+H)
    (lt_add_of_pos_right s hH) h7Q)
  have hE := hu.1.2.2 (PParabolic.euclideanBall (7*R)) (PParabolic.Analysis.isOpen_euclideanBall (7*R))
    (hcompact (7*R)) s (s+H) (lt_add_of_pos_right s hH) h7Q
  have hb7 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (7*R)) s (s+H),
      |u y| ≤ |m|+|M| := by
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (7*R)) s (s+H) ≤
        volume.restrict (PParabolic.euclideanBall (8*R) ×ˢ Ioo s (s+H)) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      exact Measure.restrict_mono (prod_mono (subset_closure.trans h78) Subset.rfl) le_rfl
    filter_upwards [ae_mono hm hbound] with y hy
    apply abs_le.mpr
    constructor <;> linarith only [hy.1,hy.2,le_abs_self M,neg_abs_le m,abs_nonneg m,abs_nonneg M]
  obtain ⟨P,z,d,hP,heq,hraw,hgrad⟩ := exists_inner_full_homogeneous_path hn p
    (PParabolic.Analysis.isOpen_euclideanBall (7*R)) (PParabolic.Analysis.isBounded_euclideanBall (7*R))
    (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
    (hcompact (6*R)) h67 (lt_add_of_pos_right s hH) hp hlocal hE
    (add_nonneg (abs_nonneg m) (abs_nonneg M)) hb7
  have hsub : PParabolic.euclideanBall (n := n) (6*R) ⊆ PParabolic.euclideanBall (7*R) := subset_closure.trans h67
  have hμ : PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)) ≤
      PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (7*R)) := Measure.restrict_mono hsub le_rfl
  have havg : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)))) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgood.2
    · exact fun _ => bot_le
    · intro h
      apply mul_le_mul_right
      exact lintegral_mono fun _ => eLpNorm_mono_measure _ hμ
  exact ⟨P,z,d,hP,heq,hraw,hgrad, PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.initial_value_eq_of_forward_average
    (lt_add_of_pos_right s hH) P u (fun x => u (x,s)) (hgood.1.mono_measure hμ) hraw havg⟩

end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy.Singular
/-- The source intrinsic clock yields the unminimized gain on the closed
second half of the receiver's time interval. -/
private theorem intrinsic_half_window_gain (p : PParabolic.Exponent) (hp : p.val < 2)
    (K ω R t : ℝ) (hK : 0 < K) (hω : 0 < ω) (hR : 0 < R)
    (ht : K*ω^(2-p.val)*R^p.val/2 ≤ t) :
    (K/2)^(1/(2-p.val))*ω ≤ (t/R^p.val)^(1/(2-p.val)) := by
  have hpow : 0 < R^p.val := Real.rpow_pos_of_pos hR _
  have hden : 2-p.val ≠ 0 := (sub_pos.mpr hp).ne'
  have ht' : (K/2)*ω^(2-p.val) ≤ t/R^p.val := by
    apply (le_div_iff₀ hpow).mpr
    calc
      (K/2)*ω^(2-p.val)*R^p.val = K*ω^(2-p.val)*R^p.val/2 := by ring
      _ ≤ t := ht
  have heq : ((K/2)*ω^(2-p.val))^(1/(2-p.val)) = (K/2)^(1/(2-p.val))*ω := by
    rw [Real.mul_rpow (half_pos hK).le (Real.rpow_nonneg hω.le _),
      ← Real.rpow_mul hω.le, mul_one_div_cancel hden, Real.rpow_one]
  rw [← heq]
  exact Real.rpow_le_rpow (mul_nonneg (half_pos hK).le (Real.rpow_nonneg hω.le _)) ht'
    (one_div_pos.mpr (sub_pos.mpr hp)).le
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

/-- The lower-bound constants also produce an actual bounded evolution on the
entire critical horizon, including its positive terminal slice. -/
private theorem exists_critical_horizon_lower_constants {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ cStar c : ℝ, 0 < cStar ∧ 0 < c ∧
    ∀ (R M : ℝ) (_hR : 0 < R)
      (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R))),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)), 0 ≤ u0 x ∧ u0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)), x ∉ PParabolic.euclideanBall R → u0 x = 0) →
      0 < (∫ x in PParabolic.euclideanBall R, u0 x) →
      let Tcrit := cStar * R^(p.val-(n:ℝ)*(2-p.val)) * (∫ x in PParabolic.euclideanBall R, u0 x)^(2-p.val)
      ∃ (hT : 0 < Tcrit) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) 0 Tcrit),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R)) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
          hT u0 (fun _ _ _ => 0) w ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 Tcrit, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
          0 ≤ w t x ∧ w t x ≤ M) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 Tcrit, 0 < t.val →
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
            c*(t.val/R^p.val)^(1/(2-p.val)) ≤ w t x) := by
  obtain ⟨cStar,c,hcStar,hc,hlower⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_energy_lower_constants n hn p hpLow hpHigh
  refine ⟨cStar,c,hcStar,hc,?_⟩
  intro R M hR u0 hi hs hm
  let Tcrit := cStar * R^(p.val-(n:ℝ)*(2-p.val)) * (∫ x in PParabolic.euclideanBall R, u0 x)^(2-p.val)
  have hT : 0 < Tcrit := mul_pos
    (mul_pos hcStar (Real.rpow_pos_of_pos hR _)) (Real.rpow_pos_of_pos hm _)
  have hzero : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall (n := n) (6*R))
      0 Tcrit 0 (fun _ _ _ => 0) := by
    exact ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ =>
        ⟨fun _ => by simp only [abs_zero,le_refl],antitone_const⟩⟩
  obtain ⟨w,hw,_hrep,_huniq⟩ := PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p
    (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (PParabolic.euclideanBall (6*R))
    (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall (by linarith only [hR]))
    0 Tcrit hT 0 (fun _ _ _ => 0) hzero u0
  have hbounds := PParabolic.Existence.Internal.Evolution.HomogeneousBoundsProvider.homogeneous_evolution_bounds n hn p
    (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (PParabolic.euclideanBall (6*R))
    (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall (by linarith only [hR]))
    0 Tcrit hT M u0 hi w hw
  refine ⟨hT,w,hw,hbounds,?_⟩
  intro t ht
  have hl := hlower R Tcrit M hR hT u0 w hi hs hw hm t ht t.property.2
  have he : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      essInf (fun x => (w t x : EReal)) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤
        (w t x : EReal) := ae_essInf_le
  filter_upwards [he] with x hx
  exact EReal.coe_le_coe_iff.mp (hl.trans hx)

end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution
private theorem full_energy_witness_pullback {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a H : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D a (a+H)}
    {z : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time a (a+H) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hw : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d) :
    let P0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 H :=
      ⟨fun t => P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
        P.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
    let z0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.Sobolev p ho :=
      fun t => z (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
    let d0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
      fun t => d (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P0 z0 d0 := by
  let P0 : PParabolic.FunctionSpaces.Evolution.HPath D 0 H :=
    ⟨fun t => P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a t),
      P.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
  let z0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.Sobolev p ho :=
    fun t => z (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
  let d0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    fun t => d (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t)
  have hmp : MeasurePreserving (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) :=
    ⟨(PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable,
      PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a⟩
  refine ⟨hw.1.comp_measurePreserving hmp, hw.2.1.comp_measurePreserving hmp, ?_, ?_⟩
  · filter_upwards [hmp.quasiMeasurePreserving.ae hw.2.2.1] with t ht
    have he : P0.interior t = P.interior (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) := by
      have hc : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
          PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) := by
        apply Subtype.ext
        rfl
      change P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =
        P (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t))
      exact congrArg P hc
    rw [he]
    exact ht
  · intro v φ hφ hc hs
    let ψ : ℝ → ℝ := fun t => φ (-a+t)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
      exact hφ.comp (contDiff_const.add contDiff_id)
    have hψcompact : HasCompactSupport ψ := by
      rw [show ψ = φ ∘ Homeomorph.addLeft (-a) from rfl]
      exact hc.comp_homeomorph (Homeomorph.addLeft (-a))
    have hψsupport : tsupport ψ ⊆ Ioo a (a+H) := by
      rw [show ψ = φ ∘ Homeomorph.addLeft (-a) from rfl, tsupport_comp_eq_preimage]
      intro t ht
      have hh := hs ht
      change 0 < -a+t ∧ -a+t < H at hh
      change a < t ∧ t < a+H
      constructor <;> linarith
    have hψderiv (t : ℝ) : deriv ψ t = deriv φ (-a+t) :=
      deriv_comp_const_add φ (-a) t
    have hdualInt : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => d t v) (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
      exact (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
        (hw.2.1.integrable (p.dual.q_one_lt.le))
    have hdualψ : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) => d t v * ψ t.val)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
      obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hψ.continuous.continuousOn)
      apply hdualInt.mul_bdd (hψ.continuous.comp continuous_subtype_val).aestronglyMeasurable
      filter_upwards [] with t
      have hb := hC t.val ⟨t.property.1.le,t.property.2.le⟩
      change |ψ t.val| ≤ C
      exact hb
    have hpathψ : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a (a+H) =>
        inner ℝ (P.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv ψ t.val)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) := by
      exact PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
        ((P.continuous.inner continuous_const).mul
          ((hψ.continuous_deriv (by norm_num)).comp continuous_subtype_val))
    have hmapdual :
        (∫ t, d t v * ψ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
          ∫ t, d (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) v *
            ψ (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t).val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H := by
      let e : PParabolic.FunctionSpaces.Evolution.Time 0 H ≃ᵐ PParabolic.FunctionSpaces.Evolution.Time a (a+H) := {
        toFun := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
        invFun := PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a
        left_inv := by
          intro t
          apply Subtype.ext
          simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime,
            PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
        right_inv := by
          intro t
          apply Subtype.ext
          simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime,
            PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
        measurable_toFun := (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable
        measurable_invFun := (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_unshiftTime a).measurable }
      have hmap : Measure.map e (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) = PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := by
        change Measure.map (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a) _ = _
        exact PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a
      have h := integral_map_equiv (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) e (fun t => d t v * ψ t.val)
      rw [hmap] at h
      exact h
    have hmappath :
        (∫ t, inner ℝ (P.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv ψ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H)) =
          ∫ t, inner ℝ (P.interior (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t))
              (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
            deriv ψ (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t).val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H := by
      let e : PParabolic.FunctionSpaces.Evolution.Time 0 H ≃ᵐ PParabolic.FunctionSpaces.Evolution.Time a (a+H) := {
        toFun := PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a
        invFun := PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime a
        left_inv := by
          intro t
          apply Subtype.ext
          simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime,
            PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
        right_inv := by
          intro t
          apply Subtype.ext
          simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime,
            PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
        measurable_toFun := (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_shiftTime a).measurable
        measurable_invFun := (PParabolic.Equation.Internal.Reception.TimeTranslation.continuous_unshiftTime a).measurable }
      have hmap : Measure.map e (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) = PParabolic.FunctionSpaces.Evolution.timeMeasure a (a+H) := by
        change Measure.map (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a) _ = _
        exact PParabolic.Equation.Internal.Reception.TimeTranslation.map_shiftTime a
      have h := integral_map_equiv (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H) e
        (fun t => inner ℝ (P.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv ψ t.val)
      rw [hmap] at h
      exact h
    have habs := hw.2.2.2 v ψ hψ hψcompact hψsupport
    rw [hmapdual, hmappath] at habs
    have hin (t : PParabolic.FunctionSpaces.Evolution.Time 0 H) :
        inner ℝ (P0.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val =
          inner ℝ (P.interior (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t))
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) *
            deriv ψ (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t).val := by
      rw [show P0.interior t = P.interior (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) by
        have hc : PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
            PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) := by
          apply Subtype.ext
          rfl
        change P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime a (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =
          P (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t))
        exact congrArg P hc]
      have ht : -a + (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t).val = t.val := by
        simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime]
      rw [hψderiv]
      simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime]
    have hright (t : PParabolic.FunctionSpaces.Evolution.Time 0 H) :
        d0 t v * φ t.val =
          d (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t) v *
            ψ (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t).val := by
      have ht : -a + (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime a t).val = t.val := by
        simp [PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime]
      simp [d0, ψ, PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime]
    rw [← integral_congr_ae (Eventually.of_forall hin),
      ← integral_congr_ae (Eventually.of_forall hright)] at habs
    exact habs

end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

/-- A normalized local solution with a good bottom trace has the full
homogeneous path on the inner ball. -/
private theorem exists_local_good_bottom_full_path {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R s H ω : ℝ) (hR : 0 < R) (hH : 0 < H) (hω : 0 < ω)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall (7*R)) s (s+H) v G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (7*R)) s (s+H) v G)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (7*R)) s (s+H),
      0 ≤ v y ∧ v y ≤ ω)
    (hgood : MemLp (fun x => v (x,s)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (7*R))) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => v (x,t)-v (x,s)) 2
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (7*R)))) (𝓝[>] 0) (𝓝 0)) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) s (s+H))
      (z : PParabolic.FunctionSpaces.Evolution.Time s (s+H) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (6*R)))
      (d : PParabolic.FunctionSpaces.Evolution.Time s (s+H) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R))),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
        hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp (fun _ => 0) z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s+H),
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
          fun x => v (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s+H),
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
          fun x => G (x,t.val)) ∧
      ((P (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right s hH)) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
        fun x => v (x,s)) := by
  have h67 : closure (PParabolic.euclideanBall (n := n) (6*R)) ⊆ PParabolic.euclideanBall (7*R) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt (by linarith only [hR])
  have hcompact (r : ℝ) : IsCompact (closure (PParabolic.euclideanBall (n := n) r)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (PParabolic.Analysis.isBounded_euclideanBall r).closure
  have habs : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (7*R)) s (s+H),
      |v y| ≤ ω := by
    filter_upwards [hbound] with y hy
    exact abs_le.mpr ⟨by linarith only [hy.1, hω], hy.2⟩
  obtain ⟨P,z,d,hP,hforced,hraw,hgrad⟩ := exists_inner_full_homogeneous_path hn p
    (PParabolic.Analysis.isOpen_euclideanBall (7*R)) (PParabolic.Analysis.isBounded_euclideanBall (7*R))
    (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
    (hcompact (6*R)) h67 (lt_add_of_pos_right s hH) hp hlocal hE (M := ω) hω.le habs
  have hsub : PParabolic.euclideanBall (n := n) (6*R) ⊆ PParabolic.euclideanBall (7*R) :=
    subset_closure.trans h67
  have hμ : PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)) ≤
      PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (7*R)) := Measure.restrict_mono hsub le_rfl
  have havg : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => v (x,t)-v (x,s)) 2
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)))) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgood.2
    · exact fun _ => bot_le
    · intro h
      apply mul_le_mul_right
      exact lintegral_mono fun _ => eLpNorm_mono_measure _ hμ
  exact ⟨P,z,d,hP,hforced,hraw,hgrad,
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.initial_value_eq_of_forward_average (lt_add_of_pos_right s hH) P v
      (fun x => v (x,s)) (hgood.1.mono_measure hμ) hraw havg⟩

end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy.Weak

private theorem integral_add_zero_for_gradient {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hg : Integrable g μ)
    (hzero : (∫ x, g x ∂μ) = 0) :
    (∫ x, f x + g x ∂μ) = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_add hf hg, hzero, add_zero]
  · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf),
      integral_undef hf]

private theorem weakGradient_add_const_energy {n : ℕ} {D : Set (PParabolic.Space n)}
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n} (h : PParabolic.FunctionSpaces.HasWeakGradientOn D u g)
    (k : ℝ) : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u x+k) g := by
  intro i φ hφ hc hs
  have hdcont : Continuous (fun x => fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdi : Integrable (fun x => k * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i))
      (volume.restrict D) :=
    ((hdcont.integrable_of_hasCompactSupport (μ := volume)
      (hc.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i))).mono_measure Measure.restrict_le_self).const_mul k
  have hzero : (∫ x in D, k * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
    simpa only [zero_mul, integral_zero, neg_zero] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D k i φ hφ hc hs
  simp_rw [add_mul]
  rw [integral_add_zero_for_gradient _ _ hdi hzero]
  exact h i φ hφ hc hs

/-- Full-cylinder energy retains its exact weak-gradient identity under an
additive constant on a bounded spatial set. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : Bornology.IsBounded D)
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) (k : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun y => V y+k) G := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  refine ⟨h.value_memLp.add (memLp_const k), h.gradient_memLp, ?_⟩
  filter_upwards [h.weakGradient] with t ht
  exact Wiener.LocalEnergy.Weak.weakGradient_add_const_energy ht k

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

private theorem bottom_difference_shift_eLpNorm {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ)
    (k s t : ℝ) (D : Set (PParabolic.Space n)) :
    eLpNorm (fun x => (u (x,t)+k)-(u (x,s)+k)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) =
      eLpNorm (fun x => u (x,t)-u (x,s)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
  apply eLpNorm_congr_ae
  filter_upwards [] with x
  ring

/-- Product-AE bounds on a larger cylinder transfer to every closed slice of
the represented inner H path. -/
private theorem HPath.bounds_of_raw_product_bounds {n : ℕ} {D E : Set (PParabolic.Space n)}
    {b T : ℝ} (hbt : b < T) (hED : E ⊆ D)
    (hbounded : Bornology.IsBounded E) (P : PParabolic.FunctionSpaces.Evolution.HPath E b T)
    (v : PParabolic.Space n × ℝ → ℝ) (m M : ℝ)
    (hprod : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, m ≤ v y ∧ v y ≤ M)
    (hraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] fun x => v (x,t.val)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E, m ≤ P t x ∧ P t x ≤ M := by
  have hprod' : ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T)),
      m ≤ v y ∧ v y ≤ M := hprod
  have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod'
  have hsectionReal : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E, m ≤ v (x,t) ∧ v (x,t) ≤ M := by
    filter_upwards [hsections] with t ht
    exact ae_mono (Measure.restrict_mono hED le_rfl) ht
  have hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E, m ≤ v (x,t.val) ∧ v (x,t.val) ≤ M :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (P := fun t : ℝ =>
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E, m ≤ v (x,t) ∧ v (x,t) ≤ M)).mpr hsectionReal
  have hpath : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E, m ≤ P.interior t x ∧ P.interior t x ≤ M := by
    filter_upwards [hsection,hraw] with t ht hr
    filter_upwards [ht,hr] with x hx hrep
    rw [hrep]
    exact hx
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure E) :=
    isFiniteMeasure_restrict.mpr hbounded.measure_lt_top.ne
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.HPath.bounds_of_interior_ae_bounds
    hbt P inferInstance m M hpath

private theorem bottom_difference_reflect_eLpNorm {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ)
    (k s t : ℝ) (D : Set (PParabolic.Space n)) :
    eLpNorm (fun x => (k-u (x,t))-(k-u (x,s))) 2 (PParabolic.FunctionSpaces.spatialMeasure D) =
      eLpNorm (fun x => u (x,t)-u (x,s)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
  have hf : (fun x : PParabolic.Space n => (k-u (x,t))-(k-u (x,s))) =
      (fun x => -(u (x,t)-u (x,s))) := by funext x; ring
  rw [hf]
  change eLpNorm (-(fun x : PParabolic.Space n => u (x,t)-u (x,s))) 2
    (PParabolic.FunctionSpaces.spatialMeasure D) = eLpNorm (fun x => u (x,t)-u (x,s)) 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  exact eLpNorm_neg _ _ _

/-- Either source affine orientation retains the local raw path and good-bottom
construction, with its true normalized initial value. -/
private theorem exists_normalized_good_bottom_full_path {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R s H m M ω : ℝ) (hR : 0 < R) (hH : 0 < H) (hω : 0 < ω)
    (hwidth : M-m=ω) (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (hQ : closure (PParabolic.euclideanBall (n := n) (8*R)) ×ˢ Icc s (s+H) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hneg : PParabolic.IsWeakSupersolutionWith p U (fun y => -u y) (fun y => -G y))
    (hbound : ∀ᵐ y ∂volume.restrict
      (PParabolic.euclideanBall (n := n) (8*R) ×ˢ Ioo s (s+H)), m ≤ u y ∧ u y ≤ M)
    (hgood : MemLp (fun x => u (x,s)) 2
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (7*R))) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (7*R)))) (𝓝[>] 0) (𝓝 0)) :
    ∃ (v : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (((v = fun y => u y-m) ∧ J=G) ∨
        ((v = fun y => M-u y) ∧ J=fun y => -G y)) ∧
      MemLp (fun x => v (x,s)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (7*R))) ∧
      (ω/2) * (volume (PParabolic.euclideanBall (n := n) R)).toReal ≤
        ∫ x in PParabolic.euclideanBall R, v (x,s) ∧
      ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) s (s+H))
        (z : PParabolic.FunctionSpaces.Evolution.Time s (s+H) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (6*R)))
        (d : PParabolic.FunctionSpaces.Evolution.Time s (s+H) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R))),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp P z d ∧
        PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp (fun _ => 0) z d ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s+H),
          (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
            fun x => v (x,t.val)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s+H),
          ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
            fun x => J (x,t.val)) ∧
        ((P (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right s hH)) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
          fun x => v (x,s)) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s (s+H), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
          0 ≤ P t x ∧ P t x ≤ ω) := by
  have h78 : closure (PParabolic.euclideanBall (n := n) (7*R)) ⊆ PParabolic.euclideanBall (8*R) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt (by linarith only [hR])
  have h7Q : closure (PParabolic.euclideanBall (n := n) (7*R)) ×ˢ Icc s (s+H) ⊆ U := by
    intro y hy
    exact hQ ⟨subset_closure (h78 hy.1),hy.2⟩
  have hcompact : IsCompact (closure (PParabolic.euclideanBall (n := n) (7*R))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (PParabolic.Analysis.isBounded_euclideanBall (7*R)).closure
  have h67 : closure (PParabolic.euclideanBall (n := n) (6*R)) ⊆ PParabolic.euclideanBall (7*R) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt (by linarith only [hR])
  have h6subset7 : PParabolic.euclideanBall (n := n) (6*R) ⊆ PParabolic.euclideanBall (7*R) :=
    subset_closure.trans h67
  have hlocalU := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.local_solution_of_neg (hu := hu) hneg (PParabolic.euclideanBall (7*R))
    (PParabolic.Analysis.isOpen_euclideanBall (7*R)) hcompact s (s+H)
    (lt_add_of_pos_right s hH) h7Q)
  have hlocalNeg : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall (7*R)) s (s+H)
      (fun y => -u y) (fun y => -G y) := by
    have hu' : PParabolic.IsWeakSupersolutionWith p U (fun y => -(-u y))
        (fun y => -(-G y)) := by simpa only [neg_neg] using hu
    simpa only [neg_neg] using (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.local_solution_of_neg (hu := hneg) hu' (PParabolic.euclideanBall (7*R))
      (PParabolic.Analysis.isOpen_euclideanBall (7*R)) hcompact s (s+H)
      (lt_add_of_pos_right s hH) h7Q)
  have hEraw := hu.1.2.2 (PParabolic.euclideanBall (7*R)) (PParabolic.Analysis.isOpen_euclideanBall (7*R))
    hcompact s (s+H) (lt_add_of_pos_right s hH) h7Q
  have hErawNeg := hneg.1.2.2 (PParabolic.euclideanBall (7*R)) (PParabolic.Analysis.isOpen_euclideanBall (7*R))
    hcompact s (s+H) (lt_add_of_pos_right s hH) h7Q
  have hsource : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (7*R)) s (s+H),
      m ≤ u y ∧ u y ≤ M := by
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (7*R)) s (s+H) ≤
        volume.restrict (PParabolic.euclideanBall (8*R) ×ˢ Ioo s (s+H)) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_mono (prod_mono (subset_closure.trans h78) Subset.rfl) le_rfl
    exact ae_mono hμ hbound
  let μ7 : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (7*R))
  let : IsFiniteMeasure μ7 := isFiniteMeasure_restrict.mpr
    (PParabolic.Analysis.isBounded_euclideanBall (7*R)).measure_lt_top.ne
  let vlow : PParabolic.Space n × ℝ → ℝ := fun y => u y-m
  let vhigh : PParabolic.Space n × ℝ → ℝ := fun y => M-u y
  have hgoodlow : MemLp (fun x => vlow (x,s)) 2 μ7 ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => vlow (x,t)-vlow (x,s)) 2 μ7)
        (𝓝[>] 0) (𝓝 0) := by
    refine ⟨?_, ?_⟩
    · change MemLp (fun x => u (x,s)-m) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (7*R)))
      exact hgood.1.sub (memLp_const m)
    · have heq : (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => vlow (x,t)-vlow (x,s)) 2 μ7) =
          (fun h => ENNReal.ofReal h⁻¹ *
            ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2 μ7) := by
        funext h
        congr 1
        apply lintegral_congr_ae
        filter_upwards [] with t
        change eLpNorm (fun x => (u (x,t)+(-m))-(u (x,s)+(-m))) 2 μ7 = _
        exact bottom_difference_shift_eLpNorm u (-m) s t (PParabolic.euclideanBall (n := n) (7*R))
      rw [heq]
      exact hgood.2
  have hgoodhigh : MemLp (fun x => vhigh (x,s)) 2 μ7 ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => vhigh (x,t)-vhigh (x,s)) 2 μ7)
        (𝓝[>] 0) (𝓝 0) := by
    refine ⟨?_, ?_⟩
    · change MemLp (fun x => M-u (x,s)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (7*R)))
      exact (memLp_const M).sub hgood.1
    · have heq : (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => vhigh (x,t)-vhigh (x,s)) 2 μ7) =
          (fun h => ENNReal.ofReal h⁻¹ *
            ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2 μ7) := by
        funext h
        congr 1
        apply lintegral_congr_ae
        filter_upwards [] with t
        simpa [vhigh, μ7] using
          bottom_difference_reflect_eLpNorm u M s t (PParabolic.euclideanBall (n := n) (7*R))
      rw [heq]
      exact hgood.2
  have hboundlow : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (7*R)) s (s+H),
      0 ≤ vlow y ∧ vlow y ≤ ω := by
    filter_upwards [hsource] with y hy
    constructor <;> dsimp [vlow] <;> linarith only [hy.1, hy.2, hwidth]
  have hboundhigh : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (7*R)) s (s+H),
      0 ≤ vhigh y ∧ vhigh y ≤ ω := by
    filter_upwards [hsource] with y hy
    constructor <;> dsimp [vhigh] <;> linarith only [hy.1, hy.2, hwidth]
  by_cases hside :
      (ω/2) * (volume (PParabolic.euclideanBall (n := n) R)).toReal ≤
        ∫ x in PParabolic.euclideanBall R, vlow (x,s)
  · have hl : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall (7*R)) s (s+H) vlow G := by
      simpa only [vlow, sub_eq_add_neg] using (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const (h := hlocalU) (-m))
    obtain ⟨P,z,d,hP,hforced,hraw,hgrad,hi⟩ := exists_local_good_bottom_full_path hn p hp
      R s H ω hR hH hω vlow G hl
      ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := hEraw) (PParabolic.Analysis.isBounded_euclideanBall (7*R))
        (-m))) hboundlow hgoodlow
    have hclosed := Wiener.LocalEnergy.Singular.HPath.bounds_of_raw_product_bounds
      (lt_add_of_pos_right s hH) h6subset7 (PParabolic.Analysis.isBounded_euclideanBall (6*R))
      P vlow 0 ω hboundlow hraw
    exact ⟨vlow,G,Or.inl ⟨rfl,rfl⟩,hgoodlow.1,hside,
      P,z,d,hP,hforced,hraw,hgrad,hi,hclosed⟩
  · have hsidehigh :
      (ω/2) * (volume (PParabolic.euclideanBall (n := n) R)).toReal ≤
        ∫ x in PParabolic.euclideanBall R, vhigh (x,s) := by
      -- the average of the two affine sides is exactly half the oscillation
      have hvlowInt : Integrable (fun x => vlow (x,s)) (volume.restrict (PParabolic.euclideanBall R)) := by
        have hR7 : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall (7*R) :=
          PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt (by linarith only [hR])
        exact (hgoodlow.1.integrable (by norm_num : (1:ENNReal) ≤ 2)).mono_measure
          (Measure.restrict_mono (subset_closure.trans hR7) le_rfl)
      have hvhighInt : Integrable (fun x => vhigh (x,s)) (volume.restrict (PParabolic.euclideanBall R)) := by
        have hR7 : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall (7*R) :=
          PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt (by linarith only [hR])
        exact (hgoodhigh.1.integrable (by norm_num : (1:ENNReal) ≤ 2)).mono_measure
          (Measure.restrict_mono (subset_closure.trans hR7) le_rfl)
      have hsum : (∫ x in PParabolic.euclideanBall R, vlow (x,s)) +
          (∫ x in PParabolic.euclideanBall R, vhigh (x,s)) =
          ω * (volume (PParabolic.euclideanBall (n := n) R)).toReal := by
        rw [← integral_add hvlowInt hvhighInt]
        have hfun : (fun x : PParabolic.Space n => vlow (x,s)+vhigh (x,s)) = fun _ => ω := by
          funext x
          dsimp [vlow,vhigh]
          linarith only [hwidth]
        rw [hfun, integral_const]
        simp only [measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
        ring
      linarith only [hside, hsum]
    have hl : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall (7*R)) s (s+H) vhigh (fun y => -G y) := by
      simpa only [vhigh, sub_eq_add_neg, add_comm] using (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const (h := hlocalNeg) M)
    obtain ⟨P,z,d,hP,hforced,hraw,hgrad,hi⟩ := exists_local_good_bottom_full_path hn p hp
      R s H ω hR hH hω vhigh (fun y => -G y) hl
      (by simpa only [vhigh, sub_eq_add_neg, add_comm] using
        (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := hErawNeg) (PParabolic.Analysis.isBounded_euclideanBall (7*R)) M))
      hboundhigh hgoodhigh
    have hclosed := Wiener.LocalEnergy.Singular.HPath.bounds_of_raw_product_bounds
      (lt_add_of_pos_right s hH) h6subset7 (PParabolic.Analysis.isBounded_euclideanBall (6*R))
      P vhigh 0 ω hboundhigh hraw
    exact ⟨vhigh,(fun y => -G y),Or.inr ⟨rfl,rfl⟩,hgoodhigh.1,hsidehigh,
      P,z,d,hP,hforced,hraw,hgrad,hi,hclosed⟩

private theorem intrinsic_mass_clock_compatible {n : ℕ} (p : PParabolic.Exponent) (hp : p.val < 2)
    (cStar β K ω R mass : ℝ) (hcStar : 0 ≤ cStar) (hβ : 0 < β)
    (hK : K ≤ cStar*(β/2)^(2-p.val)) (hω : 0 < ω) (hR : 0 < R)
    (hmass : (β/2)*ω*R^(n:ℝ) ≤ mass) :
    K*ω^(2-p.val)*R^p.val ≤
      cStar*R^(p.val-(n:ℝ)*(2-p.val))*mass^(2-p.val) := by
  have hq : 0 ≤ 2-p.val := (sub_pos.mpr hp).le
  have hβ0 : 0 ≤ β/2 := (half_pos hβ).le
  have hbase : 0 ≤ (β/2)*ω*R^(n:ℝ) := by positivity
  have hmassPow := Real.rpow_le_rpow hbase hmass hq
  have hscale :
      R^(p.val-(n:ℝ)*(2-p.val))*((β/2)*ω*R^(n:ℝ))^(2-p.val) =
        (β/2)^(2-p.val)*ω^(2-p.val)*R^p.val := by
    rw [Real.mul_rpow (mul_nonneg hβ0 hω.le) (Real.rpow_nonneg hR.le _),
      Real.mul_rpow hβ0 hω.le, ← Real.rpow_mul hR.le]
    calc
      _ = ((β/2)^(2-p.val)*ω^(2-p.val)) *
          (R^(p.val-(n:ℝ)*(2-p.val))*R^((n:ℝ)*(2-p.val))) := by ring
      _ = ((β/2)^(2-p.val)*ω^(2-p.val)) *
          R^(p.val-(n:ℝ)*(2-p.val)+(n:ℝ)*(2-p.val)) := by
        rw [← Real.rpow_add hR]
      _ = _ := by congr 2; ring
  calc
    K*ω^(2-p.val)*R^p.val ≤
        (cStar*(β/2)^(2-p.val))*ω^(2-p.val)*R^p.val := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hω.le _))
        (Real.rpow_nonneg hR.le _)
    _ = cStar*(R^(p.val-(n:ℝ)*(2-p.val))*
        ((β/2)*ω*R^(n:ℝ))^(2-p.val)) := by rw [hscale]; ring
    _ ≤ cStar*(R^(p.val-(n:ℝ)*(2-p.val))*mass^(2-p.val)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmassPow
          (Real.rpow_nonneg hR.le _)) hcStar
    _ = cStar*R^(p.val-(n:ℝ)*(2-p.val))*mass^(2-p.val) := by ring

end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution
/-- Good-bottom comparison, the full critical-time lower estimate, and its oscillation gain. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_good_bottom_comparison_and_gain {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hpHigh : p.val < 2) :
    ∃ cStar c K ε : ℝ, 0 < cStar ∧ 0 < c ∧ 0 < K ∧
    K ≤ cStar * ((volume (PParabolic.euclideanBall (n := n) 1)).toReal / 2)^(2-p.val) / 2 ∧
    ε = min (1/2) (c*(K/2)^(1/(2-p.val))) ∧ ε ∈ Ioo 0 1 ∧
    ∀ (R ω s m M : ℝ), 0 < R → 0 < ω → M-m=ω →
    let H := K*ω^(2-p.val)*R^p.val
    ∀ (hH : 0 < H) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    closure (PParabolic.euclideanBall (n := n) (8*R)) ×ˢ Icc s (s+H) ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G →
    PParabolic.IsWeakSupersolutionWith p U (fun z => -u z) (fun z => -G z) →
    (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) (8*R) ×ˢ Ioo s (s+H)),
      m ≤ u z ∧ u z ≤ M) →
    (MemLp (fun x => u (x,s)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) (7*R))) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) (7*R)))) (𝓝[>] 0) (𝓝 0)) →
    ∃ (v : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (((v = fun z => u z-m) ∧ J=G) ∨
        ((v = fun z => M-u z) ∧ J=fun z => -G z)) ∧
      ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) 0 H)
        (z : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (6*R)))
        (d : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R)))
        (w0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)))
        (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) 0 H),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (fun _ => 0) z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H,
        (fun x => v (x,s+t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))]
          (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => J (x,s+t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))]
          ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      ((P (PParabolic.FunctionSpaces.Evolution.initialTime hH) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))]
        fun x => v (x,s)) ∧
      ((w0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))]
        (PParabolic.euclideanBall R).indicator (fun x => v (x,s))) ∧
      (ω/2)*(volume (PParabolic.euclideanBall (n := n) R)).toReal ≤ (∫ x in PParabolic.euclideanBall R, w0 x) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R))
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) hH w0 (fun _ _ _ => 0) w ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)),
        0 ≤ w t x ∧ w t x ≤ ω) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)),
        w t x ≤ P t x) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, H/2 ≤ t.val →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R), ε*ω ≤ w t x) ∧
      let mass := ∫ x in PParabolic.euclideanBall R, w0 x
      let Tcrit := cStar * R^(p.val-(n:ℝ)*(2-p.val)) * mass^(2-p.val)
      0 < mass ∧ H ≤ Tcrit ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, 0 < t.val → t.val ≤ Tcrit →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          c*(t.val/R^p.val)^(1/(2-p.val)) ≤ w t x) ∧
      (∃ (hTcrit : 0 < Tcrit) (hHT : H ≤ Tcrit)
        (wExt : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) 0 Tcrit),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
          (PParabolic.Analysis.isBounded_euclideanBall (6*R)) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
          hTcrit w0 (fun _ _ _ => 0) wExt ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, wExt (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hHT t) = w t) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 Tcrit, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)),
          0 ≤ wExt t x ∧ wExt t x ≤ ω) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 Tcrit, 0 < t.val →
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
            c*(t.val/R^p.val)^(1/(2-p.val)) ≤ wExt t x)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, H/2 ≤ t.val →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          c*(K/2)^(1/(2-p.val))*ω ≤ P t x) ∧
      ((∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo (s+H/2) (s+H)),
          m+ε*ω ≤ u z ∧ u z ≤ M) ∨
       (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo (s+H/2) (s+H)),
          m ≤ u z ∧ u z ≤ M-ε*ω)) ∧
      (1-ε) ∈ Ioo (0:ℝ) 1 := by

  have hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val :=
    PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  obtain ⟨cStar,c,hcStar,hc,hcrit⟩ :=
    Wiener.LocalEnergy.Singular.exists_critical_horizon_lower_constants hn p hpLow _hpHigh
  let β : ℝ := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  have hβ : 0 < β := by
    dsimp [β]
    exact ENNReal.toReal_pos
      (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num : (0:ℝ)<1)).ne'
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 1).ne
  let K : ℝ := cStar*(β/2)^(2-p.val)/4
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (mul_pos hcStar (Real.rpow_pos_of_pos (by positivity) _)) (by norm_num)
  have hKbound : K ≤ cStar*(β/2)^(2-p.val)/2 := by
    have hA : 0 < cStar*(β/2)^(2-p.val) :=
      mul_pos hcStar (Real.rpow_pos_of_pos (by positivity) _)
    dsimp [K]
    linarith
  let ε : ℝ := min (1/2) (c*(K/2)^(1/(2-p.val)))
  have hεdef : ε = min (1/2) (c*(K/2)^(1/(2-p.val))) := rfl
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (by norm_num)
      (mul_pos hc (Real.rpow_pos_of_pos (half_pos hK) _))
  have hεhalf : ε ≤ 1/2 := by
    rw [hεdef]
    exact min_le_left _ _
  refine ⟨cStar,c,K,ε,hcStar,hc,hK,?_,hεdef,?_,?_⟩
  · simpa only [β] using hKbound
  · exact ⟨hε, by linarith only [hεhalf]⟩
  · intro R ω s m M hR hω hwidth
    dsimp only
    intro hH U hU hQ u G hu hneg hbound hgood
    let H := K*ω^(2-p.val)*R^p.val
    obtain ⟨v,J,hbranch,hbottom,hmass,P,z,d,hfull,hforced,hraw,hgrad,hinit,hPbounds⟩ :=
      Wiener.LocalEnergy.Singular.exists_normalized_good_bottom_full_path hn p hp R s H m M ω hR hH hω hwidth
        U hU hQ u G hu hneg hbound hgood
    let P0 : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) 0 H :=
      ⟨fun t => P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime s t),
        P.continuous.comp
          ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩
    let z0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (6*R)) :=
      fun t => z (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime s t)
    let d0 : PParabolic.FunctionSpaces.Evolution.Time 0 H → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
      (PParabolic.Analysis.isBounded_euclideanBall (6*R)) :=
      fun t => d (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftTime s t)
    have hfull0 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp P0 z0 d0 := by
      exact Wiener.LocalEnergy.Singular.full_energy_witness_pullback hfull
    have hforced0 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
        (PParabolic.Analysis.isOpen_euclideanBall (6*R)) (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp
        (fun _ => 0) z0 d0 := by
      exact Wiener.LocalEnergy.Singular.forced_equation_pullback hforced
    have hrawPair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s+H),
        ((P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
          (fun x => v (x,t.val))) ∧
        (((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
          (fun x => J (x,t.val))) := by
      filter_upwards [hraw,hgrad] with t ht hj
      exact ⟨ht,hj⟩
    have hrawReverse : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s+H),
        ((fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
          (P.interior t : PParabolic.Space n → ℝ)) ∧
        ((fun x => J (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
          ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) := by
      filter_upwards [hrawPair] with t ht
      exact ⟨ht.1.symm,ht.2.symm⟩
    have hraw0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H,
        (fun x => v (x,s+t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
          (P0.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => J (x,s+t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
          ((z0 t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
      exact Wiener.LocalEnergy.Singular.raw_representatives_pullback v J hrawReverse
    have hinit0 : (P0 (PParabolic.FunctionSpaces.Evolution.initialTime hH) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))]
        fun x => v (x,s) := by
      exact Wiener.LocalEnergy.Singular.initial_slice_pullback hH hinit
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (7*R))) :=
      isFiniteMeasure_restrict.mpr
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (7*R)).measure_lt_top.ne
    have hmem6 : MemLp (fun x => v (x,s)) 2
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))) := by
      exact hbottom.mono_measure
        (Measure.restrict_mono
          (subset_closure.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt
            (by linarith only [hR]))) le_rfl)
    have hB6 : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (6*R) :=
      subset_closure.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt
        (by linarith only [hR]))
    have hBmeas : MeasurableSet (PParabolic.euclideanBall (n := n) R) :=
      (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet
    have hmem0 : MemLp ((PParabolic.euclideanBall (n := n) R).indicator (fun x => v (x,s))) 2
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))) := by
      apply (memLp_indicator_iff_restrict hBmeas.nullMeasurableSet).2
      rw [show (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))).restrict
          (PParabolic.euclideanBall (n := n) R) = PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R) by
        change (volume.restrict (PParabolic.euclideanBall (n := n) (6*R))).restrict
          (PParabolic.euclideanBall (n := n) R) = _
        rw [Measure.restrict_restrict hBmeas, inter_eq_left.mpr hB6]
      ]
      exact hbottom.mono_measure
        (Measure.restrict_mono
          (subset_closure.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt
            (by linarith only [hR]))) le_rfl)
    let w0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)) :=
      hmem0.toLp ((PParabolic.euclideanBall (n := n) R).indicator (fun x => v (x,s)))
    have hw0 : (w0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))]
        (PParabolic.euclideanBall (n := n) R).indicator (fun x => v (x,s)) := hmem0.coeFn_toLp
    have hw0R : (fun x => w0 x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        fun x => v (x,s) := by
      filter_upwards [ae_mono (Measure.restrict_mono hB6 le_rfl) hw0,
        ae_restrict_mem hBmeas]
        with x hx hxin
      rw [hx, indicator_of_mem hxin]
    have hmassEq : (∫ x in PParabolic.euclideanBall (n := n) R, w0 x) =
        ∫ x in PParabolic.euclideanBall (n := n) R, v (x,s) := by
      exact integral_congr_ae hw0R
    have hmassLower : (ω/2)*(volume (PParabolic.euclideanBall (n := n) R)).toReal ≤
        ∫ x in PParabolic.euclideanBall (n := n) R, w0 x := by
      rw [hmassEq]
      exact hmass
    have hPinitBounds : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)),
        0 ≤ v (x,s) ∧ v (x,s) ≤ ω := by
      filter_upwards [hPbounds (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right s hH)),hinit]
        with x hx hxi
      rw [hxi] at hx
      exact hx
    have hw0Bounds : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)),
        0 ≤ w0 x ∧ w0 x ≤ ω := by
      filter_upwards [hw0,hPinitBounds] with x hx hb
      rw [hx]
      by_cases hxin : x ∈ PParabolic.euclideanBall (n := n) R
      · rw [indicator_of_mem hxin]
        exact hb
      · rw [indicator_of_notMem hxin]
        exact ⟨le_rfl,hω.le⟩
    have hw0Support : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)),
        x ∉ PParabolic.euclideanBall (n := n) R → w0 x = 0 := by
      filter_upwards [hw0] with x hx hnot
      rw [hx,indicator_of_notMem hnot]
    let mass := ∫ x in PParabolic.euclideanBall (n := n) R, w0 x
    have hmassPos : 0 < mass := by
      dsimp [mass]
      have hvol : 0 < (volume (PParabolic.euclideanBall (n := n) R)).toReal := by
        apply ENNReal.toReal_pos
        · exact (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos hR).ne'
        · exact (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top R).ne
      exact lt_of_lt_of_le (mul_pos (half_pos hω) hvol) hmassLower
    let Tcrit := cStar*R^(p.val-(n:ℝ)*(2-p.val))*mass^(2-p.val)
    have hvolR : (volume (PParabolic.euclideanBall (n := n) R)).toReal = R^(n:ℝ)*β := by
      simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero, Real.rpow_natCast] using
        PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal
          (0 : PParabolic.Space n) hR
    have hmassClock : (β/2)*ω*R^(n:ℝ) ≤ mass := by
      calc
        (β/2)*ω*R^(n:ℝ) = (ω/2)*(volume (PParabolic.euclideanBall (n := n) R)).toReal := by
          rw [hvolR]
          ring
        _ ≤ mass := by
          dsimp [mass]
          exact hmassLower
    have hKsource : K ≤ cStar*(β/2)^(2-p.val) := by
      have hA : 0 ≤ cStar*(β/2)^(2-p.val) := by positivity
      linarith [hKbound]
    have hHT : H ≤ Tcrit := by
      dsimp [H,Tcrit]
      exact Wiener.LocalEnergy.Singular.intrinsic_mass_clock_compatible p _hpHigh cStar β K ω R mass
        hcStar.le hβ hKsource hω hR hmassClock
    obtain ⟨hTcrit,wExt,hsolExt,hExtBounds,hExtLower⟩ :=
      hcrit R ω hR w0 hw0Bounds hw0Support hmassPos
    let w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (6*R)) 0 H := wExt.restrictHorizon hHT
    have hsolW : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R)) (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow)
        hH w0 (fun _ _ _ => 0) w := by
      exact hsolExt.restrictHorizon hH hHT
    have hwBounds : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)),
          0 ≤ w t x ∧ w t x ≤ ω := by
      intro t
      exact hExtBounds (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hHT t)
    have hwLower : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, 0 < t.val → t.val ≤ Tcrit →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          c*(t.val/R^p.val)^(1/(2-p.val)) ≤ w t x := by
      intro t ht htT
      have hl := hExtLower (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hHT t) ht
      change ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        c*(t.val/R^p.val)^(1/(2-p.val)) ≤
          wExt (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hHT t) x
      exact hl
    have hhalfLower : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, H/2 ≤ t.val →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R), ε*ω ≤ w t x := by
      intro t ht
      have htpos : 0 < t.val := by linarith [hH,ht]
      have htcrit : t.val ≤ Tcrit := t.property.2.trans hHT
      have hclock : K*ω^(2-p.val)*R^p.val/2 ≤ t.val := by
        dsimp [H] at ht
        linarith
      have hsource := Wiener.LocalEnergy.Singular.intrinsic_half_window_gain p _hpHigh K ω R t.val
        hK hω hR hclock
      have heps : ε*ω ≤ c*(t.val/R^p.val)^(1/(2-p.val)) := by
        calc
          ε*ω ≤ (c*(K/2)^(1/(2-p.val)))*ω := by
            apply mul_le_mul_of_nonneg_right _ hω.le
            rw [hεdef]
            exact min_le_right _ _
          _ = c*((K/2)^(1/(2-p.val))*ω) := by ring
          _ ≤ c*(t.val/R^p.val)^(1/(2-p.val)) :=
            mul_le_mul_of_nonneg_left hsource hc.le
      have hlower := hwLower t htpos htcrit
      filter_upwards [hlower] with x hx
      exact le_trans heps hx
    have hinitOrder : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)),
        w0 x ≤ P0 (PParabolic.FunctionSpaces.Evolution.initialTime hH) x := by
      filter_upwards [hw0,hPinitBounds,hinit0] with x hw hv hi
      rw [hw,hi]
      by_cases hx : x ∈ PParabolic.euclideanBall (n := n) R
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact hv.1
    have hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 H,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)),
          0 ≤ P0.interior t x := by
      apply ae_of_all
      intro t
      have hb := hPbounds (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime s
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      filter_upwards [hb] with x hx
      exact hx.1
    have hinitOrderW : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)),
        w (PParabolic.FunctionSpaces.Evolution.initialTime hH) x ≤ P0 (PParabolic.FunctionSpaces.Evolution.initialTime hH) x := by
      filter_upwards [hinitOrder] with x hx
      rw [hsolW.1]
      exact hx
    obtain ⟨zW,dW,hwW⟩ := hsolW.2
    have hcompare := PParabolic.Regularity.Internal.LocalEnergy.Singular.zeroDirichlet_le_full_of_initial_le hp hH
      hwW hfull0 hforced0 hnonneg hinitOrderW
    have hgain : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 H, H/2 ≤ t.val →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          c*(K/2)^(1/(2-p.val))*ω ≤ P0 t x := by
      intro t ht
      have htpos : 0 < t.val := by linarith [hH,ht]
      have htcrit : t.val ≤ Tcrit := t.property.2.trans hHT
      have hclock : K*ω^(2-p.val)*R^p.val/2 ≤ t.val := by
        dsimp [H] at ht
        linarith
      have hsource := Wiener.LocalEnergy.Singular.intrinsic_half_window_gain p _hpHigh K ω R t.val
        hK hω hR hclock
      have heps : ε*ω ≤ c*(t.val/R^p.val)^(1/(2-p.val)) := by
        calc
          ε*ω ≤ (c*(K/2)^(1/(2-p.val)))*ω := by
            apply mul_le_mul_of_nonneg_right _ hω.le
            rw [hεdef]
            exact min_le_right _ _
          _ = c*((K/2)^(1/(2-p.val))*ω) := by ring
          _ ≤ c*(t.val/R^p.val)^(1/(2-p.val)) :=
            mul_le_mul_of_nonneg_left hsource hc.le
      have hlow := hwLower t htpos htcrit
      have hcmp := hcompare t
      have hB6 : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (6*R) :=
        subset_closure.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt
          (by linarith only [hR]))
      have hcmpR := ae_mono (Measure.restrict_mono hB6 le_rfl) hcmp
      filter_upwards [hlow,hcmpR] with x hxL hxC
      calc
        c*(K/2)^(1/(2-p.val))*ω = c*((K/2)^(1/(2-p.val))*ω) := by ring
        _ ≤ c*(t.val/R^p.val)^(1/(2-p.val)) :=
          mul_le_mul_of_nonneg_left hsource hc.le
        _ ≤ w t x := hxL
        _ ≤ P0 t x := hxC
    have hshift (t : PParabolic.FunctionSpaces.Evolution.Time s (s+H)) :
        PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime s
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime s t)) =
            PParabolic.FunctionSpaces.Evolution.Time.toClosed t := by
      apply Subtype.ext
      change s + (t.val-s) = t.val
      ring
    have hPpath (t : PParabolic.FunctionSpaces.Evolution.Time s (s+H)) :
        P0.interior (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime s t) = P.interior t := by
      change P (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftClosedTime s
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime s t))) =
          P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      rw [hshift t]
    have hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s (s+H),
        t.val ∈ Ioo (s+H/2) (s+H) →
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
            ε*ω ≤ v (x,t.val) := by
      filter_upwards [hraw] with t htRaw
      intro htime
      let et := PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime s t
      let ec := PParabolic.FunctionSpaces.Evolution.Time.toClosed et
      have hPpathT := hPpath t
      by_cases hhalf : H/2 ≤ et.val
      · have hlowE := hhalfLower ec hhalf
        have hcmp := hcompare ec
        have hB6 : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (6*R) :=
          subset_closure.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt
            (by linarith only [hR]))
        have hcmpE : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R)),
            w ec x ≤ P0.interior et x := by
          exact hcmp
        have hcmpR := ae_mono (Measure.restrict_mono hB6 le_rfl) hcmpE
        have hrawR := ae_mono (Measure.restrict_mono hB6 le_rfl) htRaw.symm
        filter_upwards [hlowE,hcmpR,hrawR] with x hxL hxC hxRaw
        calc
          ε*ω ≤ w ec x := hxL
          _ ≤ P0.interior et x := hxC
          _ = P.interior t x := congrArg (fun f : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (6*R)) => f x) hPpathT
          _ = v (x,t.val) := hxRaw.symm
      · apply ae_of_all
        intro x
        have hcontr : H/2 ≤ et.val := by
          dsimp [et,PParabolic.Equation.Internal.Reception.TimeTranslation.unshiftTime]
          linarith only [htime.1]
        exact (hhalf hcontr).elim
    have hsectionReal : ∀ᵐ t ∂volume.restrict (Ioo s (s+H)),
        t ∈ Ioo (s+H/2) (s+H) →
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
            ε*ω ≤ v (x,t) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).mp hsection
    have hhalfSubset : Ioo (s+H/2) (s+H) ⊆ Ioo s (s+H) := by
      intro t ht
      exact ⟨lt_trans (by linarith [hH]) ht.1,ht.2⟩
    have hsectionRestr := ae_mono
      (Measure.restrict_mono hhalfSubset le_rfl) hsectionReal
    have hsectionHalf : ∀ᵐ t ∂volume.restrict (Ioo (s+H/2) (s+H)),
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) R),
          ε*ω ≤ v (x,t) := by
      filter_upwards [hsectionRestr,ae_restrict_mem measurableSet_Ioo] with t ht htm
      exact ht htm
    let E := PParabolic.euclideanBall (n := n) R ×ˢ Ioo (s+H/2) (s+H)
    let μ : Measure (PParabolic.Space n) := volume.restrict (PParabolic.euclideanBall (n := n) R)
    let ν : Measure ℝ := volume.restrict (Ioo (s+H/2) (s+H))
    have hprod : μ.prod ν = volume.restrict E := by
      dsimp [μ,ν,E]
      simp only [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hR8 : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (8*R) :=
      subset_closure.trans (PParabolic.Regularity.Internal.LocalEnergy.Singular.closure_euclideanBall_subset_of_radius_lt
        (by linarith only [hR]))
    have hE8 : E ⊆ PParabolic.euclideanBall (n := n) (8*R) ×ˢ Ioo s (s+H) := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      exact ⟨hR8 hx,⟨lt_trans (by linarith [hH]) ht.1,ht.2⟩⟩
    have hEU : E ⊆ U := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      apply hQ
      exact ⟨subset_closure (hR8 hx),
        ⟨(lt_trans (by linarith [hH]) ht.1).le,ht.2.le⟩⟩
    have hsmU : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => u y) (μ.prod ν) := by
      rw [hprod]
      exact hu.1.1.mono_measure (Measure.restrict_mono hEU le_rfl)
    have hboundE : ∀ᵐ y ∂volume.restrict E, m ≤ u y ∧ u y ≤ M := by
      exact ae_mono (Measure.restrict_mono hE8 le_rfl) hbound
    have hone : (1-ε) ∈ Ioo (0:ℝ) 1 := by
      constructor <;> linarith [hε,hεhalf]
    rcases hbranch with hlowBranch | hhighBranch
    · have hsectionLow : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, m+ε*ω ≤ u (x,t) := by
        filter_upwards [hsectionHalf] with t ht
        filter_upwards [ht] with x hx
        have hvx := congrArg (fun f : PParabolic.Space n × ℝ → ℝ => f (x,t)) hlowBranch.1
        rw [hvx] at hx
        linarith
      have hlowProd := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections μ ν
        (fun _ : PParabolic.Space n × ℝ => m+ε*ω) (fun y => u y)
        aestronglyMeasurable_const hsmU hsectionLow
      have hlowRaw : ∀ᵐ y ∂volume.restrict E, m+ε*ω ≤ u y := by
        simpa only [hprod] using hlowProd
      have hupperRaw : ∀ᵐ y ∂volume.restrict E, u y ≤ M := by
        filter_upwards [hboundE] with y hy
        exact hy.2
      have hreceiver : ∀ᵐ y ∂volume.restrict E,
          m+ε*ω ≤ u y ∧ u y ≤ M := by
        filter_upwards [hlowRaw,hupperRaw] with y hlo hup
        exact ⟨hlo,hup⟩
      exact ⟨v,J,Or.inl hlowBranch,P0,z0,d0,w0,w,hfull0,hforced0,hraw0,hinit0,hw0,hmassLower,
        hsolW,hwBounds,hcompare,hhalfLower,hmassPos,hHT,hwLower,
        ⟨hTcrit,hHT,wExt,hsolExt,by intro t; rfl,hExtBounds,hExtLower⟩,
        hgain,Or.inl hreceiver,hone⟩
    · have hsectionHigh : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, u (x,t) ≤ M-ε*ω := by
        filter_upwards [hsectionHalf] with t ht
        filter_upwards [ht] with x hx
        have hvx := congrArg (fun f : PParabolic.Space n × ℝ → ℝ => f (x,t)) hhighBranch.1
        rw [hvx] at hx
        linarith
      have hupperProd := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections μ ν
        (fun y => u y) (fun _ : PParabolic.Space n × ℝ => M-ε*ω)
        hsmU aestronglyMeasurable_const hsectionHigh
      have hupperRaw : ∀ᵐ y ∂volume.restrict E, u y ≤ M-ε*ω := by
        simpa only [hprod] using hupperProd
      have hlowerRaw : ∀ᵐ y ∂volume.restrict E, m ≤ u y := by
        filter_upwards [hboundE] with y hy
        exact hy.1
      have hreceiver : ∀ᵐ y ∂volume.restrict E,
          m ≤ u y ∧ u y ≤ M-ε*ω := by
        filter_upwards [hlowerRaw,hupperRaw] with y hlo hup
        exact ⟨hlo,hup⟩
      exact ⟨v,J,Or.inr hhighBranch,P0,z0,d0,w0,w,hfull0,hforced0,hraw0,hinit0,hw0,hmassLower,
        hsolW,hwBounds,hcompare,hhalfLower,hmassPos,hHT,hwLower,
        ⟨hTcrit,hHT,wExt,hsolExt,by intro t; rfl,hExtBounds,hExtLower⟩,
        hgain,Or.inr hreceiver,hone⟩

end Wiener.LocalEnergy.Singular
