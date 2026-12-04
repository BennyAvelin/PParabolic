/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.SourcePositivePartDifferenceLimits
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.SmoothSobolevMultiplier
public import PParabolic.Analysis.TestFunctions.SmoothTest
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartCutoff
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HasSourceTimeDerivative
end Wiener.Evolution.HasSourceTimeDerivative


/-! Literal source derivative data, sharing of the positive part, and the
vanishing initial norm alternative. No temporal chain rule is used. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Distributional time differentiation against the actual source inclusion. -/
@[expose] def _root_.PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) : Prop :=
  ∀ (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ) (J.toValue z) * deriv φ τ.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, d τ z * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)

private theorem integrable_source_dual_scalar_test
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => d τ z * φ τ.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let _ := p.holder_conjugate
  have hi : Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => d τ z) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hd (memLp_const z : MemLp (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hc : Continuous (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => φ τ.val) :=
    hφ.comp continuous_subtype_val
  obtain ⟨C,hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
  exact hi.mul_bdd (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun τ => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)))

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative.sub (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    {U V : PParabolic.FunctionSpaces.Evolution.HPath D b T} {du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J U du) (hv : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J V dv)
    (hdu : MemLp du p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hdv : MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J (U-V) (du-dv) := by
  intro z φ hφ hc hs
  have hcont (W : PParabolic.FunctionSpaces.Evolution.HPath D b T) :
      Continuous (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => inner ℝ (W τ) (J.toValue z) * deriv φ τ.val) :=
    (W.continuous.inner continuous_const).mul
      ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val)
  have hU := PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _ (hcont U)
  have hV := PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _ (hcont V)
  change Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ) (J.toValue z) *
    deriv φ τ.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) at hU
  change Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior V τ) (J.toValue z) *
    deriv φ τ.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) at hV
  have hduφ := Wiener.Evolution.integrable_source_dual_scalar_test hdu z hφ.continuous
  have hdvφ := Wiener.Evolution.integrable_source_dual_scalar_test hdv z hφ.continuous
  change (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)-V (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ))
      (J.toValue z) * deriv φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
    -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, (du τ z-dv τ z) * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  simp only [inner_sub_left,sub_mul]
  change (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ) (J.toValue z) * deriv φ τ.val -
    inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior V τ) (J.toValue z) * deriv φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, du τ z * φ τ.val-dv τ z * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  rw [integral_sub hU hV,integral_sub hduφ hdvφ,hu z φ hφ hc hs,hv z φ hφ hc hs]
  ring

/-- The original Sobolev and continuous H representatives determine the same
positive part in the literal source V-to-H inclusion. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.source_positive_part_shared (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (U V : PParabolic.FunctionSpaces.Evolution.HPath D b T) (u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hU : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (u τ).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ : PParabolic.Space n → ℝ))
    (hV : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v τ).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior V τ : PParabolic.Space n → ℝ))
    (hw : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (w τ).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max ((u τ).val.fst x-(v τ).val.fst x) 0) :
    ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      J.toValue (w τ) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior (U-V) τ) := by
  filter_upwards [hU,hV,hw] with τ hUτ hVτ hwτ
  apply Lp.ext
  filter_upwards [J.value_ae (w τ),hwτ,hUτ,hVτ,
    Lp.coeFn_posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior (U-V) τ),
    Lp.coeFn_sub (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ) (PParabolic.FunctionSpaces.Evolution.HPath.interior V τ)] with x hj hx hux hvx hp hs
  change J.toValue (w τ) x = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ-PParabolic.FunctionSpaces.Evolution.HPath.interior V τ) x
  change Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ-PParabolic.FunctionSpaces.Evolution.HPath.interior V τ) x =
    max ((PParabolic.FunctionSpaces.Evolution.HPath.interior U τ-PParabolic.FunctionSpaces.Evolution.HPath.interior V τ) x) 0 at hp
  rw [hj,hx,hux,hvx,hp,hs,Pi.sub_apply]

/-- The source right limit is taken through the actual open time interval.
Continuity identifies the initial positive energy without any PDE argument. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.positivePart_initial_energy_zero_of_limit (hbt : b < T)
    (U V : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hlim : Tendsto (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => ‖Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior (U-V) τ)‖)
      (Filter.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (𝓝 b)) (𝓝 0)) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((U-V) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0 = 0 := by
  let ε := fun j : ℕ => (T-b)/2 * (1/((j : ℝ)+1))
  have hε (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  have hεle (j : ℕ) : ε j ≤ (T-b)/2 := by
    have hi : 1/((j : ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity : 0 < (j : ℝ)+1)).mpr
        (le_add_of_nonneg_left (Nat.cast_nonneg j))
    exact mul_le_of_le_one_right (by positivity) hi
  let s (j : ℕ) : PParabolic.FunctionSpaces.Evolution.Time b T := ⟨b+ε j, by
    have h₁ := hε j; have h₂ := hεle j
    constructor <;> linarith only [h₁,h₂,hbt]⟩
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((T-b)/2)
  have hreal : Tendsto (fun j => (s j).val) atTop (𝓝 b) := by
    simpa only [s,add_zero] using tendsto_const_nhds.add hεlim
  have hs : Tendsto s atTop
      (Filter.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (𝓝 b)) :=
    tendsto_comap_iff.mpr hreal
  have hclosed : Tendsto (fun j => PParabolic.FunctionSpaces.Evolution.Time.toClosed (s j)) atTop (𝓝 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) :=
    tendsto_subtype_rng.mpr hreal
  have hc : Continuous (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => ‖Lp.posPart ((U-V) τ)‖) :=
    (Lp.continuous_posPart.comp (U-V).continuous).norm
  have he : ‖Lp.posPart ((U-V) (PParabolic.FunctionSpaces.Evolution.initialTime hbt))‖ = 0 :=
    tendsto_nhds_unique ((hc.tendsto _).comp hclosed) (hlim.comp hs)
  simp only [PParabolic.Analysis.Internal.Analysis.positivePartEnergy,sub_zero,he,zero_pow (by norm_num : 2 ≠ 0),mul_zero]

/-- Iterated AE order of the original Bochner classes gives product AE order
for every jointly measurable pair of representatives. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.source_profile_order_product
    (u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (horder : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (u τ).val.fst x ≤ (v τ).val.fst x)
    (U V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (hU : StronglyMeasurable U) (hV : StronglyMeasurable V)
    (hu : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (u τ).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,τ))
    (hv : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v τ).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,τ)) :
    ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, U y ≤ V y := by
  have hm := measurableSet_le hU.measurable hV.measurable
  apply (Measure.ae_prod_iff_ae_ae hm).2
  apply (Measure.ae_ae_comm hm).2
  filter_upwards [horder,hu,hv] with τ ht huτ hvτ
  filter_upwards [ht,huτ,hvτ] with x hx hux hvx
  rwa [← hux,← hvx]

/-- Zero of the actual initial positive-part L2 class is exactly the source
initial order condition, with no choice of pointwise representatives. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.source_initial_order_of_positivePart_zero (U V : PParabolic.FunctionSpaces.ValueLp D)
    (hzero : Lp.posPart (U-V) = 0) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U x ≤ V x := by
  have hpos : (Lp.posPart (U-V) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
    rw [hzero]
    exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  filter_upwards [hpos,Lp.coeFn_posPart (U-V),Lp.coeFn_sub U V] with x hz hp hs
  rw [hs,Pi.sub_apply,hz] at hp
  exact sub_nonpos.mp ((le_max_left _ _).trans hp.symm.le)

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.source_initial_positive_energy_zero_of_order (U V : PParabolic.FunctionSpaces.ValueLp D)
    (horder : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U x ≤ V x) :
    PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U-V) 0 = 0 := by
  apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
  filter_upwards [horder,Lp.coeFn_sub U V,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hs hz
  rw [hs,Pi.sub_apply,hz]
  exact sub_nonpos.mpr hx

/-- Every arbitrary dual forcing which is nonpositive on the source positive
cone has a genuine nonpositive pairing with an admissible nonnegative profile.
This sign argument and every closed-interval integral are independent of the
temporal chain rule. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.source_nonpositive_dual_forcing
    (F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w τ).scalarLp x)
    (hcone : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) → F τ z ≤ 0) :
    Integrable (fun τ => F τ (w τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, F τ (w τ) ≤ 0) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, (∫ τ, F τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤ 0 := by
  let _ := p.holder_conjugate
  have hi : Integrable (fun τ => F τ (w τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hF hw)
  have hs : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, F τ (w τ) ≤ 0 := by
    filter_upwards [hcone,hpos] with τ hf ht
    exact hf (w τ) ht
  exact ⟨hi,hs,fun s t => integral_nonpos_of_ae
    (hs.filter_mono (ae_mono Measure.restrict_le_self))⟩

end Wiener.Evolution
end
