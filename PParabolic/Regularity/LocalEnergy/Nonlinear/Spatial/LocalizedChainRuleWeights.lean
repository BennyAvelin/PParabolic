/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The localized chain rule with a one-dimensional `W^{1,∞}` time weight for
the original data. -/
module
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.LocalizedConvexChainRule
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Time
end Wiener.LocalEnergy.Nonlinear.Time


@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.Evolution

/-- The scalar source definition of `W^{1,infinity}(a,b)`: an essentially
bounded function and essentially bounded weak derivative, with the usual
compactly supported distributional test identity on the actual open interval. -/
structure _root_.PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity (a b : ℝ) where
  toFun : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ
  weakDeriv : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ
  memLp_value : MemLp toFun ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
  memLp_weakDeriv : MemLp weakDeriv ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
  weak_identity : ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo a b →
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, toFun τ * deriv φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, weakDeriv τ * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)

end Wiener.Evolution

namespace Wiener.Evolution

/-- The source `W^{1,infinity}` data have a Lipschitz representative on the
closed interval. It agrees with the raw profile almost everywhere, its a.e.
derivative is the given weak derivative, and its increments are the literal
integrals of that derivative. -/
private theorem intervalW1Infinity_lipschitz_representative
    {a b : ℝ} (hab : a < b) (ρ : PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity a b) :
    ∃ U : ℝ → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b,
        dist (U x) (U y) ≤ C * dist x y) ∧
      ρ.toFun =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun τ => U τ.val) ∧
      AbsolutelyContinuousOnInterval U a b ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt U (ρ.weakDeriv τ) τ.val) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        U t.val - U s.val = ∫ τ, ρ.weakDeriv τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have hu : Integrable ρ.toFun (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    MemLp.integrable (by norm_num : 1 ≤ (∞ : ℝ≥0∞)) ρ.memLp_value
  have hd : Integrable ρ.weakDeriv (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    MemLp.integrable (by norm_num : 1 ≤ (∞ : ℝ≥0∞)) ρ.memLp_weakDeriv
  have hweak : ∀ (L : StrongDual ℝ ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, L (ρ.toFun τ) * deriv φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time a b, L (ρ.weakDeriv τ) * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    intro L φ hφ hc hs
    have hL (x : ℝ) : L x = L 1 * x := by
      simpa only [smul_eq_mul, mul_one, mul_comm] using L.map_smul x 1
    have hleft : (fun τ : PParabolic.FunctionSpaces.Evolution.Time a b => L (ρ.toFun τ) * deriv φ τ.val) =
        fun τ => L 1 * (ρ.toFun τ * deriv φ τ.val) := by
      funext τ
      rw [hL]
      ring
    have hright : (fun τ : PParabolic.FunctionSpaces.Evolution.Time a b => L (ρ.weakDeriv τ) * φ τ.val) =
        fun τ => L 1 * (ρ.weakDeriv τ * φ τ.val) := by
      funext τ
      rw [hL]
      ring
    rw [hleft, hright, integral_const_mul, integral_const_mul,
      ρ.weak_identity φ hφ hc hs, mul_neg]
  obtain ⟨U, _hUac, hUae, hUderiv, hUinc⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative
      hab hu hd hweak
  obtain ⟨C, hC0, hC⟩ :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top ρ.memLp_weakDeriv
  have hLip : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b,
      dist (U x) (U y) ≤ C * dist x y := by
    intro x hx y hy
    have hx' : x ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using hx
    have hy' : y ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using hy
    let sx : PParabolic.FunctionSpaces.Evolution.ClosedTime a b := ⟨x, hx'.1, hx'.2⟩
    let ty : PParabolic.FunctionSpaces.Evolution.ClosedTime a b := ⟨y, hy'.1, hy'.2⟩
    by_cases hxy : x ≤ y
    · have hbound : ‖U y - U x‖ ≤ C * (y - x) := by
        have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure sx ty) := by
          unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          infer_instance
        have hCslice : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure sx ty, ‖ρ.weakDeriv τ‖ ≤ C := by
          rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
          exact ae_restrict_of_ae hC
        calc
          ‖U y - U x‖ = ‖U ty.val - U sx.val‖ := by rfl
          _ = ‖∫ τ, ρ.weakDeriv τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure sx ty‖ := by
            rw [hUinc sx ty hxy]
          _ ≤ C * (y - x) := by
            have hi := @MeasureTheory.norm_integral_le_of_norm_le_const
              _ _ _ _ _ _ hfinite _ _ hCslice
            rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ sx ty hxy] at hi
            simpa [sx, ty, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hxy)] using hi
      rw [Real.dist_eq]
      have hbound' : |U y - U x| ≤ C * |y - x| := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hbound
      have hbound'' : |U x - U y| ≤ C * |x - y| := by
        simpa only [abs_sub_comm] using hbound'
      simpa only [Real.dist_eq] using hbound''
    · have hyx : y ≤ x := le_of_not_ge hxy
      have hbound : ‖U x - U y‖ ≤ C * (x - y) := by
        have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure ty sx) := by
          unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          infer_instance
        have hCslice : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure ty sx, ‖ρ.weakDeriv τ‖ ≤ C := by
          rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
          exact ae_restrict_of_ae hC
        calc
          ‖U x - U y‖ = ‖U sx.val - U ty.val‖ := by rfl
          _ = ‖∫ τ, ρ.weakDeriv τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure ty sx‖ := by
            rw [hUinc ty sx hyx]
          _ ≤ C * (x - y) := by
            have hi := @MeasureTheory.norm_integral_le_of_norm_le_const
              _ _ _ _ _ _ hfinite _ _ hCslice
            rw [PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ ty sx hyx] at hi
            simpa [sx, ty, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hyx)] using hi
      have hbound' : |U x - U y| ≤ C * |x - y| := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyx)] using hbound
      simpa only [Real.dist_eq] using hbound'
  let K : NNReal := C.toNNReal
  have hK : (K : ℝ) = C := Real.coe_toNNReal C hC0
  have hLipNN : LipschitzOnWith K U (uIcc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hK]
    exact hLip x hx y hy
  have hUac : AbsolutelyContinuousOnInterval U a b :=
    hLipNN.absolutelyContinuousOnInterval
  exact ⟨U, C, hC0, hLip, hUae, hUac, hUderiv, hUinc⟩

end Wiener.Evolution

namespace Wiener.LocalEnergy.Nonlinear.Time

open Wiener.Evolution
open Wiener.LocalEnergy.Nonlinear.Spatial

/-- Absolutely continuous representatives of one a.e. profile have the same
values throughout the closed interval, including both endpoints. -/
private theorem absolutelyContinuous_representative_unique
    {a b : ℝ} (hab : a < b) {f : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ}
    (U V : ℝ → ℝ) (hUac : AbsolutelyContinuousOnInterval U a b)
    (hVac : AbsolutelyContinuousOnInterval V a b)
    (hU : f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun τ => U τ.val))
    (hV : f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun τ => V τ.val)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, U t.val = V t.val := by
  let Uc : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ) :=
    ⟨fun t => U t.val,
      hUac.continuousOn.comp_continuous continuous_subtype_val
        (by simpa only [uIcc_of_le hab.le] using
          (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b => t.property))⟩
  let Vc : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ) :=
    ⟨fun t => V t.val,
      hVac.continuousOn.comp_continuous continuous_subtype_val
        (by simpa only [uIcc_of_le hab.le] using
          (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b => t.property))⟩
  have hEq : (fun τ : PParabolic.FunctionSpaces.Evolution.Time a b => Uc (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      (fun τ => Vc (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) := by
    filter_upwards [hU.symm.trans hV] with τ hτ
    exact hτ
  have hpaths := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hab Uc Vc hEq
  intro t
  have ht := congrArg (fun W : C(PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ℝ) => W t) hpaths
  exact ht

/-- Assuming the continuous path identity (`hU`) and distributional derivative
identity (`hweak`), together with the other original-data hypotheses, the
localized convex chain rule has the stated time-dependent output. -/
private theorem localizedConvexChainRule_timeArgument_originalData
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {a b : ℝ}
    (hbt : a < b) (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p ho)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Evolution.HPath.interior U t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => (z t).val.fst x)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (Incl.toValue v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃ E : ℝ → ℝ,
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
        1 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t)))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      AbsolutelyContinuousOnInterval E a b ∧
      ((fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => E t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt E
        (d t (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t)))
        t.val) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        E t.val - E s.val = ∫ τ, d τ
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z τ))
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, E t.val = PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U t)) ∧
      (AEStronglyMeasurable
          (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        MemLp
          (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        Integrable (fun t => |d t
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))|)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, |d t
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))|
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤
          (eLpNorm d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal *
            (eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK
              j hj hconv hM (z t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal) := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.localizedConvexChainRule_originalData hbt Incl hDlip U z hz hU q hq0
    hK hKD hqK j hj hconv hM d hd hweak

/-- Assuming the original-data hypotheses, including the distributional
derivative identity (`hweak`) and an interval `W^{1,∞}` weight `ρ`, the
localized chain rule holds for its continuous endpoint-valued representative. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.localizedConvexChainRule_W1Infinity_originalData
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {a b : ℝ}
    (hbt : a < b) (Incl : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D) (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p ho)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.Evolution.HPath.interior U t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => (z t).val.fst x)
    (q : PParabolic.FunctionSpaces.W1pFunction D ∞) (hq0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ q.toFun x)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hqK : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.toFun x = 0)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hconv : ConvexOn ℝ univ j)
    {M : ℝ} (hM : ∀ s, |deriv (deriv j) s| ≤ M)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (Incl.toValue v) *
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (ρ : PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity a b) :
    (∃ E : ℝ → ℝ,
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t))
        1 (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t
        (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t)))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      AbsolutelyContinuousOnInterval E a b ∧
      ((fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => E t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt E
        (d t (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t)))
        t.val) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        E t.val - E s.val = ∫ τ, d τ
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z τ))
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, E t.val = PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U t)) ∧
      (AEStronglyMeasurable
          (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        MemLp
          (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        Integrable (fun t => |d t
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))|)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, |d t
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM (z t))|
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ≤
          (eLpNorm d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal *
            (eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK
              j hj hconv hM (z t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)).toReal)) ∧
    ∃ ρrep : ℝ → ℝ, ∃ C : ℝ,
      0 ≤ C ∧
      (∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b,
        dist (ρrep x) (ρrep y) ≤ C * dist x y) ∧
      ρ.toFun =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun τ => ρrep τ.val) ∧
      AbsolutelyContinuousOnInterval ρrep a b ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt ρrep (ρ.weakDeriv τ) τ.val) ∧
      (∀ σ : ℝ → ℝ, AbsolutelyContinuousOnInterval σ a b →
        ρ.toFun =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun τ => σ τ.val) →
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ρrep t.val = σ t.val) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        (∫ τ, ρrep τ.val * d τ
          (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.localizedChainRuleSourceVMap hn p ho hb q hq0 hK hKD hqK j hj hconv hM
            (z τ)) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
          ρrep t.val * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U t) -
            ρrep s.val * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U s) -
            ∫ τ, ρ.weakDeriv τ * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j
              (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have htime := Wiener.LocalEnergy.Nonlinear.Time.localizedConvexChainRule_timeArgument_originalData hbt Incl
    hDlip U z hz hU q hq0 hK hKD hqK j hj hconv hM d hd hweak
  obtain ⟨ρrep, C, hC0, hLip, hρae, hρac, hρderiv, _hρinc⟩ :=
    Wiener.Evolution.intervalW1Infinity_lipschitz_representative hbt ρ
  refine ⟨htime, ρrep, C, hC0, hLip, hρae, hρac, hρderiv, ?_, ?_⟩
  · intro σ hσac hσae t
    exact Wiener.LocalEnergy.Nonlinear.Time.absolutelyContinuous_representative_unique hbt ρrep σ hρac hσac
      hρae hσae t
  have hweighted := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.localizedConvexChainRule_weighted_AC_originalData hbt Incl
    hDlip U z hz hU q hq0 hK hKD hqK j hj hconv hM d hd hweak ρrep hρac
  have hderiv : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      deriv ρrep τ.val = ρ.weakDeriv τ := by
    filter_upwards [hρderiv] with τ hτ
    exact hτ.deriv
  intro s t hst
  have hformula := hweighted s t hst
  have hderivSlice : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t,
      deriv ρrep τ.val = ρ.weakDeriv τ := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    exact ae_restrict_of_ae hderiv
  have hlast :
      (∫ τ, deriv ρrep τ.val * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j
          (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        ∫ τ, ρ.weakDeriv τ * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j
          (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    apply integral_congr_ae
    filter_upwards [hderivSlice] with τ hτ
    rw [hτ]
  calc
    _ = ρrep t.val * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U t) -
          ρrep s.val * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j (U s) -
          ∫ τ, deriv ρrep τ.val * PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q.toFun j
            (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hformula
    _ = _ := by rw [hlast]

end Wiener.LocalEnergy.Nonlinear.Time

end
