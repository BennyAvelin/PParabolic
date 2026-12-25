/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MovingBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
public import PParabolic.Regularity.Degenerate.SourceEnergyData
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
public import PParabolic.Regularity.Singular.PlateauBarrier
public import PParabolic.Regularity.Singular.Lower.Exponent
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.Regularity.Singular.Comparison.Nested
public import PParabolic.Equation.Replacement.Order.BoundaryNorm
public import PParabolic.Equation.Weak.Testing.NonlinearTests
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.Equation.Weak.Trace.Coherence
import PParabolic.Regularity.Singular.Reception.Estimate
import PParabolic.Regularity.Degenerate.Cold.PlateauPersistenceComposition
import PParabolic.Regularity.Upper.Energy.Dirichlet
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Regularity.Singular.Mass.Restart
public import PParabolic.Regularity.Singular.RawEnergyComparison
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.HasPlateauDeficitTrace
end Wiener.LocalEnergy.HasPlateauDeficitTrace
namespace Wiener.LocalEnergy.HasPlateauSourceEnergy
end Wiener.LocalEnergy.HasPlateauSourceEnergy

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.BoundaryTrace
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate

/-- The source truncated deficit has exactly the original comparison positive
part when the upper barrier is nonnegative. No time derivative of a truncation
is needed to make this identification. -/
private theorem plateau_deficit_positivePart_eq (b v B : ℝ) (hB : 0 ≤ B) :
    max (b-min v b-B) 0 = max (b-B-v) 0 := by
  by_cases h : v < b
  · rw [min_eq_left h.le]
    congr 1
    ring
  · rw [min_eq_right (le_of_not_gt h)]
    have hnon : b-B-v ≤ 0 := by linarith only [hB,le_of_not_gt h]
    simp only [sub_self,zero_sub,max_eq_right (neg_nonpos.mpr hB),max_eq_right hnon]

/-- The active comparison set is the active set of the original barrier minus
supersolution, including the equality face. -/
private theorem plateau_deficit_active_iff (b v B : ℝ) (hB : 0 ≤ B) :
    0 < b-min v b-B ↔ 0 < b-B-v := by
  by_cases h : v < b
  · rw [min_eq_left h.le]
    constructor <;> intro hh <;> linarith only [hh]
  · rw [min_eq_right (le_of_not_gt h)]
    constructor <;> intro hh <;> linarith only [hh,hB,le_of_not_gt h]

/-- The exact source moving-layer flux is the original barrier-versus-v
monotonicity pairing. The truncation mask is removed only on the active set. -/
private theorem plateau_deficit_flux_eq_original {n : ℕ} (p : PParabolic.Exponent)
    (b v B : ℝ) (hB : 0 ≤ B) (G GB : PParabolic.HilbertVec n) :
    let Gu := -(if v < b then G else 0)
    inner ℝ (PParabolic.Equation.pFlux p Gu-PParabolic.Equation.pFlux p GB)
      (if 0 < b-min v b-B then Gu-GB else 0) =
    inner ℝ (PParabolic.Equation.pFlux p (-GB)-PParabolic.Equation.pFlux p G)
      (if 0 < b-B-v then -GB-G else 0) := by
  dsimp only
  simp only [plateau_deficit_active_iff b v B hB]
  by_cases h : v < b
  · simp only [if_pos h,PParabolic.Equation.Internal.Evolution.pFlux_neg]
    have hf : -PParabolic.Equation.pFlux p G-PParabolic.Equation.pFlux p GB = -PParabolic.Equation.pFlux p GB-PParabolic.Equation.pFlux p G := by abel
    have hg : -G-GB = -GB-G := by abel
    rw [hf,hg]
  · have hnon : ¬ 0 < b-B-v := by linarith only [hB,le_of_not_gt h]
    simp only [if_neg hnon,inner_zero_right]

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Singular

section RawBarrierComparison

/-- The positive residual of the original raw supersolution acts nonnegatively
on every nonnegative Bochner Dirichlet test. The time derivative is paired with
the literal scalar representative, so this assertion holds for every p > 1. -/
private theorem raw_scalar_energy_residual_nonneg
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {U : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} (hac : a < c)
    (hraw : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c) U G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c U G)
    (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hGr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => G (x,t.val))
    (hder : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, U (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (ψ t).scalarLp x) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      0 ≤ d t (ψ t) + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
        ((ψ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let g := fun t => (z t).val.snd
  have hg : MemLp g p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    hz.of_le (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).comp_aestronglyMeasurable hz.aestronglyMeasurable)
      (Eventually.of_forall (fun t => WithLp.norm_snd_le _ (z t).val))
  let K := PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
  let F := fun t => K (PParabolic.Equation.Internal.pFluxLp p (g t))
  have hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    K.comp_memLp' (PParabolic.Equation.Internal.Evolution.memLp_flux_profile_source p D a c g hg)
  have hphys : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hGr] with t ht
    intro v
    rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
    apply integral_congr_ae
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (g t),ht] with x hx hgx
    rw [hx,hgx]
  let f := fun t => d t (ψ t)+F t (ψ t)
  have hi : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hψ).add
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hF hψ)
  have hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, 0 ≤ f t := by
    apply ae_nonneg_of_forall_setIntegral_nonneg hi
    intro E hEmeas _hEfinite
    have hψE := hψ.indicator hEmeas.nullMeasurableSet
    have hposE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (E.indicator ψ t).scalarLp x := by
      filter_upwards [hpos] with t ht
      by_cases htx : t ∈ E
      · rw [indicator_of_mem htx]; exact ht
      · rw [indicator_of_notMem htx,PParabolic.FunctionSpaces.DirichletSpace.scalarLp_zero]
        exact (Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)).mono (fun x hx => hx.symm.le)
    have hsign := (PParabolic.Regularity.Internal.LocalEnergy.Singular.raw_dual_sign hac hraw hE d F hd hF hder hphys
      (E.indicator ψ) hψE hposE).2
    rw [← integral_indicator hEmeas]
    convert hsign using 1
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht,indicator_of_mem ht]
    · rw [indicator_of_notMem ht,indicator_of_notMem ht]
      simp only [map_zero,add_zero]
  filter_upwards [hnonneg] with t ht
  change 0 ≤ d t (ψ t)+F t (ψ t) at ht
  convert ht using 1
  congr 1
  rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
  apply integral_congr_ae
  filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (g t)] with x hx
  rw [hx]

/-- Scalar-pairing form of the raw subsolution residual sign, for all p > 1. -/
private theorem raw_scalar_energy_residual_nonpos
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} (hac : a < c)
    (hraw : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c)
      (fun y => -V y) (fun y => -G y))
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G)
    (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hGr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => G (x,t.val))
    (hder : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, V (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (ψ t).scalarLp x) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      d t (ψ t) + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
        ((ψ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ≤ 0 := by
  have hGn : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((-z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => -G (x,t.val) := by
    filter_upwards [hGr] with t ht
    filter_upwards [ht,Lp.coeFn_neg (z t).val.snd] with x hx hGx
    exact hGx.trans (congrArg Neg.neg hx)
  have hdn : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, -V (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (-d t) v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    intro v θ hθ hcθ hsθ
    simpa only [neg_mul,integral_neg,neg_neg,neg_apply] using
      congrArg Neg.neg (hder v θ hθ hcθ hsθ)
  have hsign := raw_scalar_energy_residual_nonneg hac hraw (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE))
    (fun t => -z t) (fun t => -d t) hz.neg hd.neg hGn hdn ψ hψ hpos
  filter_upwards [hsign] with t ht
  have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((-z t).val.snd x))
      ((ψ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      -(∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
        ((ψ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg (z t).val.snd] with x hx
    change inner ℝ (PParabolic.Equation.pFlux p ((-(z t).val.snd) x)) ((ψ t).gradientLp x) = _
    rw [hx,Pi.neg_apply,PParabolic.Equation.Internal.Evolution.pFlux_neg,inner_neg_left]
  rw [hflux] at ht
  change 0 ≤ -d t (ψ t) + _ at ht
  linarith only [ht]

/-- Construct the positive part of the original barrier minus supersolution,
then every positive truncation of that test. Both raw residual signs are tested
on these actual Dirichlet profiles, with their strict physical gradient masks.
Only the original scalar derivative identities and boundary trace order are
assumed; the exponent has no Dirichlet-to-L2 embedding restriction. -/
private theorem raw_ordered_trace_clipped_comparison_tests
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a c : ℝ) (hac : a < c)
    (V U : PParabolic.Space n × ℝ → ℝ) (GV GU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (zv zu : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
    (dv du : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hzv : MemLp zv p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) (hzu : MemLp zu p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hdv : MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) (hdu : MemLp du p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hsub : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c)
      (fun y => -V y) (fun y => -GV y))
    (hsuper : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c) U GU)
    (hEV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V GV) (hEU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c U GU)
    (hVr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((zv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t.val))
    (hUr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((zu t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val))
    (hGV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => GV (x,t.val))
    (hGU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((zu t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => GU (x,t.val))
    (hderV : ∀ (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t, (∫ x, V (x,t.val)*w.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t, dv t w*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hderU : ∀ (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t, (∫ x, U (x,t.val)*w.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t, du t w*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (zv t) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (zu t) xi) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (w t).scalarLp x = max (V (x,t.val)-U (x,t.val)) 0 ∧
        (w t).gradientLp x =
          (if 0 < V (x,t.val)-U (x,t.val) then GV (x,t.val)-GU (x,t.val) else 0)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ wε : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        MemLp wε p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          (wε t).scalarLp x = min ((w t).scalarLp x) ε ∧
          (wε t).gradientLp x =
            (if 0 < (w t).scalarLp x ∧ (w t).scalarLp x < ε then (w t).gradientLp x else 0)) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, (dv t-du t) (wε t) ≤ 0 := by
  obtain ⟨w,hw,hchar,hclip⟩ := PParabolic.Equation.Internal.Replacement.exists_ordered_trace_positivePart_profile
    hn p D ho hb hl a c 0 zv zu hzv hzu (by simpa only [add_zero] using htrace)
  refine ⟨w,hw,?_,?_⟩
  · filter_upwards [hchar,hVr,hUr,hGV,hGU] with t ht hv hu hgv hgu
    filter_upwards [ht,hv,hu,hgv,hgu] with x hx hvx hux hgvx hgux
    simpa only [sub_zero,hvx,hux,hgvx,hgux] using hx
  · intro ε hε
    obtain ⟨wε,hwε,hcharε⟩ := hclip ε hε
    have hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (wε t).scalarLp x := by
      filter_upwards [hchar,hcharε] with t ht hεt
      filter_upwards [ht,hεt] with x hx hεx
      rw [hεx.1,hx.1]
      exact le_min (le_max_right _ _) hε.le
    have hresV := raw_scalar_energy_residual_nonpos hac hsub hEV zv dv hzv hdv hGV
      hderV wε hwε hpos
    have hresU := raw_scalar_energy_residual_nonneg hac hsuper hEU zu du hzu hdu hGU
      hderU wε hwε hpos
    refine ⟨wε,hwε,hcharε,?_⟩
    filter_upwards [hchar,hcharε,hresV,hresU] with t ht hεt htV htU
    have hflux : 0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x))
        ((wε t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)-
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x))
          ((wε t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zv t).val.snd) (Lp.memLp (wε t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zu t).val.snd) (Lp.memLp (wε t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [ht,hεt] with x hx hεx
      rw [← inner_sub_left,hεx.2]
      split_ifs
      · rw [hx.2]
        split_ifs
        · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
        · simp only [inner_zero_right,Pi.zero_apply,le_refl]
      · simp only [inner_zero_right,Pi.zero_apply,le_refl]
    change dv t (wε t)-du t (wε t) ≤ 0
    linarith only [htV,htU,hflux]

/-- The negative residual sign of a raw subsolution, on its actual full-energy
path. No equation or comparison conclusion is assumed. -/
private theorem raw_full_energy_residual_nonpos
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hac : a < c)
    {P : PParabolic.FunctionSpaces.Evolution.HPath D a c} {z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (hraw : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c)
      (fun y => -V y) (fun y => -G y))
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V G)
    (hPr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t.val))
    (hGr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => G (x,t.val))
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (ψ t).scalarLp x) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      d t (ψ t) + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
        ((ψ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ≤ 0 := by
  have hn : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (-P) (fun t => -z t) (fun t => -d t) := by
    refine ⟨he.1.neg,he.2.1.neg,?_,he.2.2.2.neg hp⟩
    filter_upwards [he.2.2.1] with t ht
    filter_upwards [ht,Lp.coeFn_neg (z t).val.fst,Lp.coeFn_neg (P.interior t)] with x hx hz hP
    exact hz.trans ((congrArg Neg.neg hx).trans hP.symm)
  have hPn : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((-P).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => -V (x,t.val) := by
    filter_upwards [hPr] with t ht
    filter_upwards [ht,Lp.coeFn_neg (P.interior t)] with x hx hPx
    exact hPx.trans (congrArg Neg.neg hx)
  have hGn : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((-z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => -G (x,t.val) := by
    filter_upwards [hGr] with t ht
    filter_upwards [ht,Lp.coeFn_neg (z t).val.snd] with x hx hGx
    exact hGx.trans (congrArg Neg.neg hx)
  have hsign := PParabolic.Regularity.Internal.LocalEnergy.Singular.raw_full_energy_residual_nonneg hp hac hn hraw
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE)) hPn hGn ψ hψ hpos
  filter_upwards [hsign] with t ht
  have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((-z t).val.snd x))
      ((ψ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      -(∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
        ((ψ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg (z t).val.snd] with x hx
    change inner ℝ (PParabolic.Equation.pFlux p ((-(z t).val.snd) x)) ((ψ t).gradientLp x) = _
    rw [hx,Pi.neg_apply,PParabolic.Equation.Internal.Evolution.pFlux_neg,inner_neg_left]
  rw [hflux] at ht
  change 0 ≤ -d t (ψ t) + _ at ht
  linarith only [ht]

/-- Raw subsolutions lie below raw supersolutions from the original initial
order and Sobolev boundary trace order. Positive-part tests and their clipped
approximations are constructed internally on the actual source cylinder. -/
private theorem raw_full_energy_le_of_initial_spatialTrace_le
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (a c : ℝ) (hac : a < c)
    (V U : PParabolic.Space n × ℝ → ℝ) (GV GU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (v u : PParabolic.FunctionSpaces.Evolution.HPath D a c) (zv zu : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
    (dv du : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (hsub : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c)
      (fun y => -V y) (fun y => -GV y))
    (hsuper : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c) U GU)
    (hEV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V GV)
    (hEU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c U GU)
    (hVr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (v.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t.val))
    (hUr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (u.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val))
    (hGV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => GV (x,t.val))
    (hGU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((zu t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => GU (x,t.val))
    (htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (zv t) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (zu t) xi)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (PParabolic.FunctionSpaces.Evolution.initialTime hac) x ≤ u (PParabolic.FunctionSpaces.Evolution.initialTime hac) x) :
    (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-u) t) 0 ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-u) s) 0) ∧
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v t x ≤ u t x := by
  obtain ⟨w,hw,hchar,_hclip⟩ := PParabolic.Equation.Internal.Replacement.exists_ordered_trace_positivePart_profile
    hn p D ho hb hl a c 0 zv zu hv.1 hu.1 (by simpa only [add_zero] using htrace)
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((v-u).interior t-0) := by
    filter_upwards [hchar,hv.2.2.1,hu.2.2.1] with t ht hvt hut
    apply Lp.ext
    filter_upwards [ht,hvt,hut,(w t).toValueLp_ae hp,
      Lp.coeFn_posPart ((v-u).interior t-0),
      Lp.coeFn_sub (v.interior t) (u.interior t)] with x hx hvx hux hwx hpos hsubx
    rw [hwx,hx.1,hpos]
    simp only [sub_zero]
    change max ((zv t).val.fst x-(zu t).val.fst x) 0 =
      max ((v.interior t-u.interior t) x) 0
    rw [hsubx,Pi.sub_apply,hvx,hux]
  have hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (w t).scalarLp x := by
    filter_upwards [hchar] with t ht
    filter_upwards [ht] with x hx
    rw [hx.1]
    exact le_max_right _ _
  have hresV := raw_full_energy_residual_nonpos hp hac hv hsub hEV hVr hGV w hw hpos
  have hresU := PParabolic.Regularity.Internal.LocalEnergy.Singular.raw_full_energy_residual_nonneg hp hac hu hsuper hEU hUr hGU w hw hpos
  have hpair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, (dv t-du t) (w t) ≤ 0 := by
    filter_upwards [hresV,hresU,hchar] with t htV htU ht
    have hflux : 0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x))
        ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)-
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x))
          ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zv t).val.snd) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zu t).val.snd) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [ht] with x hx
      rw [← inner_sub_left,hx.2]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [inner_zero_right,Pi.zero_apply,le_refl]
    change dv t (w t)-du t (w t) ≤ 0
    linarith only [htV,htU,hflux]
  obtain ⟨_hi,henergy⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hac (v-u) 0
    (hv.2.1.sub hu.2.1) hw
    (hv.2.2.2.sub hp hu.2.2.2 hv.2.1 hu.2.1) hshared
  simp only [Pi.sub_apply] at henergy
  have hmono (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) (hst : s.val ≤ t.val) :
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-u) t) 0 ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-u) s) 0 := by
    have hI : (∫ τ, (dv τ-du τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤ 0 :=
      integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
    linarith only [henergy s t hst,hI]
  refine ⟨hmono,?_⟩
  have hini : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-u) (PParabolic.FunctionSpaces.Evolution.initialTime hac)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hi,Lp.coeFn_sub (v (PParabolic.FunctionSpaces.Evolution.initialTime hac)) (u (PParabolic.FunctionSpaces.Evolution.initialTime hac)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hsubx hz
    change (v (PParabolic.FunctionSpaces.Evolution.initialTime hac)-u (PParabolic.FunctionSpaces.Evolution.initialTime hac)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hsubx,hz]
    exact sub_nonpos.mpr hx
  intro t
  have hzE : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-u) t) 0 = 0 :=
    le_antisymm ((hmono (PParabolic.FunctionSpaces.Evolution.initialTime hac) t t.property.1).trans_eq hini)
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
  have horder := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hzE
  filter_upwards [horder,Lp.coeFn_sub (v t) (u t),Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)]
    with x hx hsubx hz
  change (v t-u t) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hsubx,hz] at hx
  exact sub_nonpos.mp hx

end RawBarrierComparison
end Wiener.LocalEnergy.Singular

namespace Wiener.LocalEnergy

/-- Literal local source energy data, including the initial endpoint. The
scalarLp pairing avoids imposing an embedding threshold on singular p>1. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (R s S : ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  ∀ r : ℝ, 0 < r → r < R → ∀ c : ℝ, s < c → c < S →
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall r) s c)
      (z : PParabolic.FunctionSpaces.Evolution.Time s c → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall r))
      (d : PParabolic.FunctionSpaces.Evolution.Time s c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall r)
        (PParabolic.Analysis.isBounded_euclideanBall r)),
      MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure s c) ∧
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure s c) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
        (z t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)]
          (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)]
          (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)]
          ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall r) (PParabolic.Analysis.isBounded_euclideanBall r),
        ∀ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
          tsupport θ ⊆ Ioo s c →
          (∫ t, (∫ x, v (x,t.val) * w.scalarLp x
            ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)) * deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c) =
          -(∫ t, d t w * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c)

/-- Source deficit trace through one common full-measure set. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace {n : ℕ} (R b s S : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) : Prop :=
  ∃ A : Set ℝ, volume Aᶜ = 0 ∧ ∀ r : ℝ, 0 < r → r < R →
    Tendsto (fun t => eLpNorm (fun x => max (b-v (x,t)) 0) 2
      (volume.restrict (PParabolic.euclideanBall (n := n) r)))
      (𝓝[A ∩ Ioo s S] s) (𝓝 0)

section PlateauSourceAdapters

/-- The literal source scalar pairing gives the standard full-energy witness
whenever the source exponent admits the existing Dirichlet-to-L2 embedding. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy.fullEnergyWitness {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {R s S : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (r : ℝ) (hr : 0 < r) (hrR : r < R) (c : ℝ) (hsc : s < c) (hcS : c < S) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall r) s c)
      (z : PParabolic.FunctionSpaces.Evolution.Time s c → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall r))
      (d : PParabolic.FunctionSpaces.Evolution.Time s c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall r)
        (PParabolic.Analysis.isBounded_euclideanBall r)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall r) (PParabolic.Analysis.isBounded_euclideanBall r)
        hp P z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)]
          fun x => v (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r)]
          fun x => G (x,t.val)) := by
  obtain ⟨P,z,d,hz,hd,hi,hder⟩ := h r hr hrR c hsc hcS
  refine ⟨P,z,d,⟨hz,hd,hi.mono (fun _ ht => ht.1),?_⟩,
    hi.mono (fun _ ht => ht.2.1.symm),hi.mono (fun _ ht => ht.2.2.symm)⟩
  intro w θ hθ hcθ hsθ
  rw [← hder w θ hθ hcθ hsθ]
  apply integral_congr_ae
  filter_upwards [hi] with t ht
  congr 1
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht.2.1,PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp w] with x hx hwx
  change inner ℝ (P.interior t x) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w x) = v (x,t.val)*w.scalarLp x
  rw [hx,hwx]
  exact mul_comm _ _

/-- One common admissible set for the source data gives the essential initial
filter under the stated raw trace assumption. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace.initialTrace {n : ℕ} {R b s S : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} (h : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v) :
    ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => max (b-v (x,t)) 0) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
  obtain ⟨A,hA,htrace⟩ := h
  intro r hr hrR
  apply (htrace r hr hrR).mono_left
  rw [nhdsWithin_inter]
  apply le_inf
  · rw [nhdsWithin,le_inf_iff]
    exact ⟨le_trans (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s S) nhdsWithin_le_nhds,
      Filter.le_principal_iff.mpr
        (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae s S (mem_ae_iff.mpr hA))⟩
  · exact PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s S

/-- Every prescribed left L2 Lebesgue slice inherits a proved spacetime lower
bound, including a slice exceptional for the original raw representative. -/
private theorem ae_lower_bound_of_left_l2_slice {n : ℕ} (D : Set (PParabolic.Space n))
    (hbD : Bornology.IsBounded D) (v : PParabolic.Space n × ℝ → ℝ) (b s H t : ℝ)
    (ht : t ∈ Ioo s H)
    (hbound : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s H), b ≤ v y)
    (hslice : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D v t (-1)) :
    ∀ᵐ x ∂volume.restrict D, b ≤ v (x,t) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  have hnon : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ v y-b := by
    have hsub : D ×ˢ Ioo s t ⊆ D ×ˢ Ioo s H :=
      Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl ht.2.le)
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hbound] with y hy
    exact sub_nonneg.mpr hy
  have htrace : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => (v (x,t-a)-b)-(v (x,t)-b)) 2
        (volume.restrict D)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_one_mul,← sub_eq_add_neg,sub_sub_sub_cancel_right] using hslice.2
  have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice D s t ht.1 (fun y => v y-b) hnon
    (hslice.1.sub (memLp_const b)) htrace
  exact h.mono (fun _ hx => sub_nonneg.mp hx)

/-- Continuous identified L2 paths inherit a spacetime lower bound at every
closed path time inside its open validity interval. No raw exceptional slice
is identified with a path value. -/
private theorem ae_lower_bound_on_shared_hpath {n : ℕ} (D : Set (PParabolic.Space n))
    (hbD : Bornology.IsBounded D) (v : PParabolic.Space n × ℝ → ℝ) (b s H c : ℝ)
    (hsc : s < c) (P : PParabolic.FunctionSpaces.Evolution.HPath D s c)
    (hbound : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo s H), b ≤ v y)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime s c) (hst : s < t.val) (htH : t.val < H) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, b ≤ P t x := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let hb : MemLp (fun _ : PParabolic.Space n => b) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const b
  let B : PParabolic.FunctionSpaces.ValueLp D := hb.toLp (fun _ => b)
  have hB : (B : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => b := hb.coeFn_toLp
  let d := min c H
  have hsd : s < d := lt_min hsc (hst.trans htH)
  let Q := PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P (le_refl s) (min_le_left c H)
  have hQshare : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s d,
      (fun x => v (x,τ.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Q.interior τ : PParabolic.Space n → ℝ) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion (le_refl s) (min_le_left c H)).ae hshare
  have hsub : D ×ˢ Ioo s d ⊆ D ×ˢ Ioo s H :=
    Set.prod_mono subset_rfl (Ioo_subset_Ioo le_rfl (min_le_right c H))
  have horder : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s d, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, b ≤ v (x,τ.val) := by
    have hj : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s d, b ≤ v y := by
      change ∀ᵐ y ∂((volume.restrict D).prod (volume.restrict (Ioo s d))), b ≤ v y
      rw [Measure.prod_restrict,← Measure.volume_eq_prod]
      exact ae_mono (Measure.restrict_mono hsub le_rfl) hbound
    exact (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hj)
  let E : C(PParabolic.FunctionSpaces.Evolution.ClosedTime s d,ℝ) :=
    ⟨fun τ => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (B-Q τ) 0,
      (PParabolic.Analysis.Internal.Analysis.continuous_positivePartEnergy 0).comp (continuous_const.sub Q.continuous)⟩
  have hEae : (fun τ : PParabolic.FunctionSpaces.Evolution.Time s d => E (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure s d]
      (fun _ => (0:ℝ)) := by
    filter_upwards [horder,hQshare] with τ ho hq
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [ho,hq,hB,Lp.coeFn_sub B (Q.interior τ),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hqx hBx hs hz
    change (B-Q.interior τ) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hs,hz,Pi.sub_apply,Pi.zero_apply,hBx,← hqx]
    exact sub_nonpos.mpr hx
  have hEeq : E = 0 := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hsd E 0 hEae
  let τ : PParabolic.FunctionSpaces.Evolution.ClosedTime s d := ⟨t.val, t.property.1,le_min t.property.2 htH.le⟩
  have hEt : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (B-P t) 0 = 0 := by
    have he := congrArg (fun f : C(PParabolic.FunctionSpaces.Evolution.ClosedTime s d,ℝ) => f τ) hEeq
    exact he
  have hle := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hEt
  filter_upwards [hle,hB,Lp.coeFn_sub B (P t),Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)]
    with x hx hBx hs hz
  change (B-P t) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hs,hz,Pi.sub_apply,Pi.zero_apply,hBx] at hx
  exact sub_nonpos.mp hx

end PlateauSourceAdapters

section EnergyRestriction
open Singular.Comparison

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.fullEnergyWitness_spatial_restrict
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D E : Set (PParabolic.Space n)}
    {hoD : IsOpen D} {hbD : Bornology.IsBounded D}
    {hoE : IsOpen E} {hbE : Bornology.IsBounded E}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {b T : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hoD}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoD hbD hp P z d) (hED : E ⊆ D) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoE hbE hp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hED P)
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoE hED (z t))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hED (d t)) := by
  refine ⟨(PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoE hED).comp_memLp' h.1,
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hED).comp_memLp' h.2.1,?_,?_⟩
  · filter_upwards [h.2.2.1] with t ht
    have ht' : ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
        (P.interior t : PParabolic.Space n → ℝ) :=
      ae_mono (Measure.restrict_mono hED le_rfl) ht
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hoD hoE hED (z t),ht',
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hED (P.interior t)] with x hx htx hPx
    exact hx.trans (htx.trans hPx.symm)
  · intro w θ hθ hcθ hsθ
    have he := h.2.2.2 (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hED w) θ hθ hcθ hsθ
    calc
      _ = (∫ t, inner ℝ (P.interior t)
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hED w)) hp)) * deriv θ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => congrArg (fun x : ℝ => x*deriv θ t.val)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictValue_inner_zeroExtension hp hED (P.interior t) w)
      _ = _ := he

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.fullEnergyWitness_restart
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {b a T : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d) (hba : b ≤ a) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath P hba)
      (fun t => z (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hba t))
      (fun t => d (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hba t)) := by
  exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_massRestartTime hba h.1,
    PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_massRestartTime hba h.2.1,
    QuasiMeasurePreserving.ae
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.quasiMeasurePreserving_massRestartTime hba) h.2.2.1,
    PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_distributional_derivative
      (h.2.1.integrable p.dual.q_one_lt.le) h.2.2.2 hba⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.fullEnergyWitness_restrictHorizon
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {b c T : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d) (hcT : c ≤ T) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (P.restrictHorizon hcT)
      (fun t => z (PParabolic.Existence.Evolution.horizonTimeInclusion hcT t))
      (fun t => d (PParabolic.Existence.Evolution.horizonTimeInclusion hcT t)) := by
  exact ⟨PParabolic.Existence.Internal.Evolution.memLp_horizonTimeInclusion hcT h.1,
    PParabolic.Existence.Internal.Evolution.memLp_horizonTimeInclusion hcT h.2.1,
    QuasiMeasurePreserving.ae
      (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion hcT) h.2.2.1,
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.restrictHorizon
      (h.2.1.integrable p.dual.q_one_lt.le) h.2.2.2 hcT⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.localSourceEnergyPaths_of_fullEnergyWitness
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D A : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {b s S T : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (hAD : A ⊆ D) (hbs : b ≤ s) (hST : S ≤ T)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) :
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp A s S v G := by
  intro E hoE hbE _hcompact hEA a c hsa _hac hcS
  have hED : E ⊆ D := subset_closure.trans (hEA.trans hAD)
  have hba : b ≤ a := hbs.trans hsa.le
  have hcT : c ≤ T := hcS.le.trans hST
  let P' := (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath P hba).restrictHorizon hcT
  let z' := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => z (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hba (PParabolic.Existence.Evolution.horizonTimeInclusion hcT t))
  let d' := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => d (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hba (PParabolic.Existence.Evolution.horizonTimeInclusion hcT t))
  have he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P' z' d' :=
    PParabolic.Regularity.Internal.LocalEnergy.fullEnergyWitness_restrictHorizon (PParabolic.Regularity.Internal.LocalEnergy.fullEnergyWitness_restart h hba) hcT
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hED P',
    (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p ho hoE hED (z' t)),
    (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hED (d' t)),PParabolic.Regularity.Internal.LocalEnergy.fullEnergyWitness_spatial_restrict he hED,?_⟩
  have hs := QuasiMeasurePreserving.ae
    (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion hcT)
    (QuasiMeasurePreserving.ae
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.quasiMeasurePreserving_massRestartTime hba) hshare)
  filter_upwards [hs] with t ht
  refine ⟨?_,?_⟩
  · have ht' : (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
        (P'.interior t : PParabolic.Space n → ℝ) := ae_mono (Measure.restrict_mono hED le_rfl) ht.1
    filter_upwards [ht',PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hED (P'.interior t)] with x hx hy
    exact hx.trans hy.symm
  · have ht' : (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
        ((z' t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) :=
      ae_mono (Measure.restrict_mono hED le_rfl) ht.2
    filter_upwards [ht',PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p ho hoE hED (z' t)] with x hx hy
    exact hx.trans hy.symm

end EnergyRestriction

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.localL2Path_of_shared_hpath
    {n : ℕ} {D A : Set (PParabolic.Space n)} {b s S T : ℝ}
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (v : PParabolic.Space n × ℝ → ℝ)
    (hAD : A ⊆ D) (hbs : b ≤ s) (hST : S ≤ T)
    (hshare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,t.val)) :
    ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ A →
      ∀ t ∈ Ico s S,
        MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
        Tendsto (fun τ => eLpNorm (fun x => v (x,τ)-v (x,t)) 2
          (volume.restrict E)) (𝓝[Ico s S] t) (𝓝 0) := by
  intro E _hoE _hcE hEA t ht
  have hED : E ⊆ D := subset_closure.trans (hEA.trans hAD)
  let inc : Ico s S → PParabolic.FunctionSpaces.Evolution.ClosedTime b T := fun τ =>
    ⟨τ.val,hbs.trans τ.property.1,τ.property.2.le.trans hST⟩
  let Q : Ico s S → PParabolic.FunctionSpaces.ValueLp E := fun τ => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hED (P (inc τ))
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hQ : Continuous Q :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hED).continuous.comp (P.continuous.comp hinc)
  have hQr (τ : Ico s S) : (Q τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
      fun x => v (x,τ.val) := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hED (P (inc τ)),
      ae_mono (Measure.restrict_mono hED le_rfl) (hshare (inc τ))] with x hx hy
    exact hx.trans hy
  let tt : Ico s S := ⟨t,ht⟩
  refine ⟨(Lp.memLp (Q tt)).ae_eq (hQr tt),?_⟩
  have hcont : ContinuousOn (fun τ => eLpNorm (fun x => v (x,τ)-v (x,t)) 2
      (volume.restrict E)) (Ico s S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (hQ.edist continuous_const).congr
    intro τ
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    filter_upwards [hQr τ,hQr tt] with x hx hy
    exact congrArg₂ (· - ·) hx hy
  have htend := hcont.continuousWithinAt ht
  change Tendsto _ _ (𝓝 (eLpNorm (fun x => v (x,t)-v (x,t)) 2
    (volume.restrict E))) at htend
  simpa using htend

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.raw_supersolution_of_local_weak_solution
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T v G) :
    PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo b T) v G := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (D ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  refine ⟨⟨hμ ▸ h.value_aestronglyMeasurable,
    hμ ▸ h.gradient_aestronglyMeasurable,?_⟩,?_⟩
  · intro E hoE hcE a c hac hsub
    by_cases hne : E.Nonempty
    · obtain ⟨x,hx⟩ := hne
      have hED : closure E ⊆ D := fun y hy =>
        (hsub (show (y,a) ∈ closure E ×ˢ Icc a c from ⟨hy,le_rfl,hac.le⟩)).1
      have hba : b < a := (hsub (show (x,a) ∈ closure E ×ˢ Icc a c from
        ⟨subset_closure hx,le_rfl,hac.le⟩)).2.1
      have hcT : c < T := (hsub (show (x,c) ∈ closure E ×ˢ Icc a c from
        ⟨subset_closure hx,hac.le,le_rfl⟩)).2.2
      exact h.localEnergy E hoE hcE hED a c hba hac hcT
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_empty p a c v G
  · intro φ _hφ
    have he := h.equation φ
    rw [hμ] at he
    exact he.ge

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.raw_data_of_shared_homogeneous_witness
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) P z d)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hshare : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P t : PParabolic.Space n → ℝ)) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo b T) v G ∧
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp D b T v G := by
  obtain ⟨w,G,hraw,hs⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_of_evolutionWitness hn p ho hb hp hbt P z d h
  have hsec : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => w (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,t) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hs] with t ht
    exact ht.1.trans (hshare (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
  have hwu : w =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] v :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hraw.value_aestronglyMeasurable hv hsec
  have hrawv := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.congr_ae (h := hraw) hwu (EventuallyEq.rfl))
  refine ⟨G,PParabolic.Regularity.Internal.LocalEnergy.raw_supersolution_of_local_weak_solution hrawv,?_⟩
  apply PParabolic.Regularity.Internal.LocalEnergy.localSourceEnergyPaths_of_fullEnergyWitness (h.toFullEnergyWitness hp)
    subset_rfl le_rfl le_rfl v G
  filter_upwards [hs] with t ht
  exact ⟨hshare (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),ht.2⟩

private theorem HasPlateauSourceEnergy.localSourceEnergyPaths
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {R s S : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (r : ℝ) (hr : 0 < r) (hrR : r < R) (c : ℝ) (hsc : s < c) (hcS : c < S) :
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp (PParabolic.euclideanBall r) s c v G := by
  obtain ⟨P,z,d,he,hPv,hG⟩ := h.fullEnergyWitness hp r hr hrR c hsc hcS
  apply PParabolic.Regularity.Internal.LocalEnergy.localSourceEnergyPaths_of_fullEnergyWitness he subset_rfl le_rfl le_rfl v G
  filter_upwards [hPv,hG] with t ht hg
  exact ⟨ht.symm,hg.symm⟩

/-- Only exceptional time slices are replaced. The original space-time AE
class is retained, and every closed slice agrees with the supplied H path. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.exists_shared_hpath_representative
    {n : ℕ} {D : Set (PParabolic.Space n)} {s c : ℝ} (hsc : s < c)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D s c) (v : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,t.val)) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c) ∧
      V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c] v ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s c,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P t : PParabolic.Space n → ℝ) := by
  classical
  let Q : ℝ → PParabolic.FunctionSpaces.ValueLp D := IccExtend hsc.le P
  have hQr (t : PParabolic.FunctionSpaces.Evolution.ClosedTime s c) : Q t.val = P t := IccExtend_of_mem hsc.le P t.property
  have hs : ∀ᵐ t ∂volume.restrict (Ioo s c),
      (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,t) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hshare] with t ht
    rw [show Q t.val = P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) from hQr (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)]
    exact ht
  have hg : ∀ᵐ t ∂volume, t ∈ Ioo s c →
      (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,t) :=
    (ae_restrict_iff' measurableSet_Ioo).mp hs
  let bad : Set ℝ := {t | ¬ (t ∈ Ioo s c →
    (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,t))}
  have hb : volume bad = 0 := ae_iff.mp hg
  let N : Set ℝ := toMeasurable volume bad ∪ {s,c}
  have hN : volume N = 0 := by
    have hm : volume (toMeasurable volume bad) = 0 := (measure_toMeasurable bad).trans hb
    have hpair : volume ({s,c} : Set ℝ) = 0 := ((Set.finite_singleton c).insert s).measure_zero volume
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hm,hpair,zero_add])) bot_le
  let V : PParabolic.Space n × ℝ → ℝ := fun y => if y.2 ∈ N then (Q y.2) y.1 else v y
  have htN : ∀ᵐ t ∂volume.restrict (Ioo s c), t ∉ N :=
    ae_restrict_of_ae (by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hN)
  have hVv : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c] v := by
    have hprod : ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo s c)), y.2 ∉ N :=
      Measure.quasiMeasurePreserving_snd.ae htN
    exact hprod.mono fun y hy => by dsimp only [V]; rw [if_neg hy]
  refine ⟨V,hv.congr hVv.symm,hVv,?_⟩
  intro t
  by_cases ht : t.val ∈ N
  · filter_upwards with x
    change (if t.val ∈ N then (Q t.val) x else v (x,t.val)) = (P t) x
    rw [if_pos ht,hQr t]
  · have hti : t.val ∈ Ioo s c := by
      constructor
      · exact lt_of_le_of_ne t.property.1 (fun he => ht (Or.inr (by simp only [he,mem_insert_iff,mem_singleton_iff,true_or])))
      · exact lt_of_le_of_ne t.property.2 (fun he => ht (Or.inr (by simp only [he,mem_insert_iff,mem_singleton_iff,or_true])))
    have hgood : t.val ∈ Ioo s c → (Q t.val : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => v (x,t.val) := by
      by_contra hnot
      exact ht (Or.inl (subset_toMeasurable volume bad hnot))
    have he := (hgood hti).symm
    rw [hQr t] at he
    filter_upwards [he] with x hx
    change (if t.val ∈ N then (Q t.val) x else v (x,t.val)) = (P t) x
    exact (if_neg ht).trans hx

/-- The literal initial deficit limit fixes the lower order of the uniquely
shared continuous path at its initial endpoint. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.initial_order_of_shared_path_deficit
    {n : ℕ} {D : Set (PParabolic.Space n)} (hbD : Bornology.IsBounded D)
    {s c b : ℝ} (hsc : s < c) (P : PParabolic.FunctionSpaces.Evolution.HPath D s c) (v : PParabolic.Space n × ℝ → ℝ)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,t.val))
    (htrace : Tendsto (fun t => eLpNorm (fun x => max (b-v (x,t)) 0) 2
      (PParabolic.FunctionSpaces.spatialMeasure D)) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s c) (𝓝 0)) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, b ≤ P (PParabolic.FunctionSpaces.Evolution.initialTime hsc) x := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let B : PParabolic.FunctionSpaces.ValueLp D := Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) b
  let Q : ℝ → PParabolic.FunctionSpaces.ValueLp D := IccExtend hsc.le P
  let F : ℝ → ℝ≥0∞ := fun t => ‖Lp.posPart (B-Q t)‖ₑ
  have hF : Continuous F := (Lp.continuous_posPart.comp
    (continuous_const.sub P.continuous.Icc_extend')).enorm
  have hs : ∀ᵐ t ∂volume.restrict (Ioo s c),
      (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,t) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hshare] with t ht
    rw [show Q t.val = P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) from IccExtend_of_mem hsc.le P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t).property]
    exact ht
  have hg := (ae_restrict_iff' measurableSet_Ioo).mp hs
  have hEq : F =ᶠ[PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s c]
      (fun t => eLpNorm (fun x => max (b-v (x,t)) 0) 2 (PParabolic.FunctionSpaces.spatialMeasure D)) := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae s c hg,
      PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s c self_mem_nhdsWithin] with t ht hi
    change ‖Lp.posPart (B-Q t)‖ₑ = _
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_posPart (B-Q t),Lp.coeFn_sub B (Q t),
      Lp.coeFn_const 2 (PParabolic.FunctionSpaces.spatialMeasure D) b,ht hi] with x hp hs hb hx
    rw [hp,hs,Pi.sub_apply,hb,Function.const_apply,hx]
  let : NeBot (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s c) := PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_neBot hsc
  have hlim := (hF.tendsto s).mono_left
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s c).trans nhdsWithin_le_nhds)
  have hFs : F s = 0 := tendsto_nhds_unique hlim (htrace.congr' hEq.symm)
  have hQ0 : Q s = P (PParabolic.FunctionSpaces.Evolution.initialTime hsc) := IccExtend_of_mem hsc.le P (PParabolic.FunctionSpaces.Evolution.initialTime hsc).property
  have hpos : Lp.posPart (B-P (PParabolic.FunctionSpaces.Evolution.initialTime hsc)) = 0 := by
    apply enorm_eq_zero.mp
    simpa only [F,hQ0] using hFs
  have henergy : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (B-P (PParabolic.FunctionSpaces.Evolution.initialTime hsc)) 0 = 0 := by
    rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergy,sub_zero,hpos,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  have hle := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp henergy
  filter_upwards [hle,Lp.coeFn_const 2 (PParabolic.FunctionSpaces.spatialMeasure D) b,
    Lp.coeFn_sub B (P (PParabolic.FunctionSpaces.Evolution.initialTime hsc)),Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hb hs hz
  change (B-P (PParabolic.FunctionSpaces.Evolution.initialTime hsc)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hs,Pi.sub_apply,hb,Function.const_apply,hz] at hx
  exact sub_nonpos.mp hx

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.raw_supersolution_congr_value
    {n : ℕ} {p : PParabolic.Exponent} {U : Set (PParabolic.Space n × ℝ)}
    {v V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U v G)
    (hv : v =ᵐ[volume.restrict U] V) :
    PParabolic.IsWeakSupersolutionWith p U V G := by
  refine ⟨⟨h.1.1.congr hv,h.1.2.1,?_⟩,?_⟩
  · intro E hoE hcE a c hac hsub
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a c ≤ volume.restrict U := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      have hsub' : E ×ˢ Ioo a c ⊆ U :=
        fun y hy => hsub ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
      exact Measure.restrict_mono hsub' le_rfl
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (h.1.2.2 E hoE hcE a c hac hsub))
      (ae_mono hμ hv) EventuallyEq.rfl)
  · intro φ hφ
    have he : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val y ∂volume.restrict U) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ.val y ∂volume.restrict U := by
      apply integral_congr_ae
      filter_upwards [hv] with y hy
      rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hy]
    rw [← he]
    exact h.2 φ hφ

/-- Assuming the raw supersolution, boundedness, energy, and deficit-trace
hypotheses (`hraw`, `hbounded`, `henergy`, and `htrace`), there is a
representative with the initial order on each interior ball and time window. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.plateau_source_representative_on_ball
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R b s S : ℝ) (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
      0 ≤ v y ∧ v y ≤ M)
    (henergy : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G)
    (htrace : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v)
    (r : ℝ) (hr : 0 < r) (hrR : r < R) (c : ℝ) (hsc : s < c) (hcS : c < S) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      V =ᵐ[volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo s c)] v ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall r ×ˢ Ioo s c) V G ∧
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp (PParabolic.euclideanBall r) s c V G ∧
      (∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ PParabolic.euclideanBall r →
        ∀ t ∈ Ico s c, MemLp (fun x => V (x,t)) 2 (volume.restrict E) ∧
          Tendsto (fun τ => eLpNorm (fun x => V (x,τ)-V (x,t)) 2
            (volume.restrict E)) (𝓝[Ico s c] t) (𝓝 0)) ∧
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo s c),
        0 ≤ V y ∧ V y ≤ M) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < r →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall ρ), b ≤ V (x,s)) := by
  have hsub : PParabolic.euclideanBall (n := n) r ×ˢ Ioo s c ⊆ PParabolic.euclideanBall R ×ˢ Ioo s S :=
    fun y hy => ⟨hy.1.trans hrR,hy.2.1,hy.2.2.trans hcS⟩
  have hrraw := PParabolic.IsWeakSupersolutionWith.restrict_open hraw hsub
    ((PParabolic.Analysis.isOpen_euclideanBall r).prod isOpen_Ioo)
  obtain ⟨P,z,d,he,hPr,hG⟩ := henergy.fullEnergyWitness hp r hr hrR c hsc hcS
  have hvm : AEStronglyMeasurable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) s c) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hrraw.1.1
  obtain ⟨V,_hVm,hVv,hVP⟩ := PParabolic.Regularity.Internal.LocalEnergy.exists_shared_hpath_representative hsc P v hvm hPr
  rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict] at hVv
  refine ⟨V,hVv,PParabolic.Regularity.Internal.LocalEnergy.raw_supersolution_congr_value hrraw hVv.symm,?_,?_,?_,?_⟩
  · apply PParabolic.Regularity.Internal.LocalEnergy.localSourceEnergyPaths_of_fullEnergyWitness he subset_rfl le_rfl le_rfl V G
    filter_upwards [hG] with t ht
    exact ⟨hVP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),ht.symm⟩
  · exact PParabolic.Regularity.Internal.LocalEnergy.localL2Path_of_shared_hpath P V subset_rfl le_rfl le_rfl (fun t => (hVP t).symm)
  · obtain ⟨M,hM⟩ := hbounded
    refine ⟨M,?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hM,hVv] with y hy hvy
    rw [hvy]
    exact hy
  · have hfilter : PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s c ≤ PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S :=
      inf_le_inf (nhdsWithin_mono s (fun t ht => ⟨ht.1,ht.2.trans hcS⟩)) le_rfl
    have hi := PParabolic.Regularity.Internal.LocalEnergy.initial_order_of_shared_path_deficit (PParabolic.Analysis.isBounded_euclideanBall r) hsc P v hPr
      ((htrace.initialTrace r hr hrR).mono_left hfilter)
    have hbottom : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall r), b ≤ V (x,s) := by
      filter_upwards [hi,hVP (PParabolic.FunctionSpaces.Evolution.initialTime hsc)] with x hx hvx
      change V (x,s) = (P (PParabolic.FunctionSpaces.Evolution.initialTime hsc)) x at hvx
      rw [hvx]
      exact hx
    intro ρ _hρ hρr
    have hρsub : PParabolic.euclideanBall (n := n) ρ ⊆ PParabolic.euclideanBall r :=
      fun _ hx => hx.trans hρr
    exact ae_mono (Measure.restrict_mono hρsub le_rfl) hbottom

end Wiener.LocalEnergy
