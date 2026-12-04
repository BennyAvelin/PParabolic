/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The compact-time observation uses Mathlib's actual Hölder `lpPairing`. -/
module

public import PParabolic.FunctionSpaces.TimeDependent.GelfandEnergyPath
public import PParabolic.FunctionSpaces.TimeDependent.InitialTraceLimit
public import Mathlib.MeasureTheory.Function.Holder
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Compact-time observations and passage of the literal distributional identity.
It constructs every test functional internally on the original Bochner space.
It does not produce a weak derivative subsequence from original Euler data. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace Wiener.Evolution
variable {b T : ℝ}

/-- A bounded scalar observation on the actual original time Lp space. -/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : PParabolic.Exponent) (L : X →L[ℝ] ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Lp X r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ := by
  letI : ENNReal.HolderConjugate r.q r.dual.q := r.holder_conjugate
  exact (((ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) r.q r.dual.q).flip
    ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) hφ r.dual.q).toLp (fun t => φ t.val))).comp
    (L.compLpL r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))

/-- The bounded observation has the literal integral action on every representative. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : PParabolic.Exponent) (L : X →L[ℝ] ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (f : Lp X r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation (b := b) (T := T) r L φ hφ f =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (f t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let : ENNReal.HolderConjugate r.q r.dual.q := r.holder_conjugate
  rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL f,
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) hφ r.dual.q).coeFn_toLp] with t hL hφt
  change (L.compLpL r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) f) t *
    ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := b) (T := T) hφ r.dual.q).toLp (fun t => φ t.val)) t = _
  rw [hL, hφt]

/-- Forming the Lp class preserves the literal scalar test integral. -/
private theorem compactTimeObservation_toLp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : PParabolic.Exponent) (L : X →L[ℝ] ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ)
    {f : PParabolic.FunctionSpaces.Evolution.Time b T → X} (hf : MemLp f r.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation (b := b) (T := T) r L φ hφ (hf.toLp f) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (f t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

/-- A continuous closed-H representative inherits the very same essential bound,
including both endpoints. The proof uses full support and density in closed time. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.norm_closedPath_le_of_ae {X : Type*} [NormedAddCommGroup X]
    (hbt : b < T) (W : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, X)) (K : ℝ)
    (hK : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ K) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ≤ K := by
  let : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hc : IsClosed {t : PParabolic.FunctionSpaces.Evolution.Time b T | ‖W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ K} :=
    isClosed_le (W.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).norm continuous_const
  have hd : Dense {t : PParabolic.FunctionSpaces.Evolution.Time b T | ‖W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ K} :=
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).dense_of_ae hK
  have hi (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ K := by
    have he : {t : PParabolic.FunctionSpaces.Evolution.Time b T | ‖W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ K} = univ :=
      hc.closure_eq.symm.trans hd.closure_eq
    have ht : t ∈ {t : PParabolic.FunctionSpaces.Evolution.Time b T | ‖W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)‖ ≤ K} := by
      rw [he]
      exact mem_univ t
    exact ht
  have hclosed : IsClosed {t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | ‖W t‖ ≤ K} :=
    isClosed_le W.continuous.norm continuous_const
  have hdense : DenseRange (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    change DenseRange (Set.inclusion (Ioo_subset_Icc_self : Ioo b T ⊆ Icc b T))
    rw [denseRange_inclusion_iff, closure_Ioo hbt.ne]
  have hsub : range (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ⊆
      {t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | ‖W t‖ ≤ K} := by
    rintro _ ⟨t, rfl⟩
    exact hi t
  intro t
  exact closure_minimal hsub hclosed (hdense t)

private theorem integrable_continuous_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => φ t.val • f t) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact hf.bdd_smul C (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Strong H and weak original V-star convergence pass the original all-V compact
interior distributional identity. No representation of the Bochner dual is used. -/
private theorem distributional_identity_of_strong_weak_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (ds : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : ∀ j, MemLp (u j).interior p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : ∀ j, MemLp (ds j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hstrong : Tendsto (fun j => (hu j).toLp (u j).interior) atTop (𝓝 U))
    (hdual : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun j => L ((hd j).toLp (ds j))) atTop (𝓝 (L d)))
    (hfinite : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (u j) (ds j)) :
    ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (U t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro v φ hφ hc hs
  let L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ := (innerSL ℝ).flip ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))
  let A := PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation (b := b) (T := T) p L (deriv φ)
    (hφ.continuous_deriv (by simp))
  let B := PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation (b := b) (T := T) p.dual
    (ContinuousLinearMap.apply ℝ ℝ v) φ hφ.continuous
  have ha := (A.continuous.tendsto U).comp hstrong
  have hb' := (hdual B).neg
  have heq (j : ℕ) : A ((hu j).toLp (u j).interior) = -B ((hd j).toLp (ds j)) := by
    dsimp only [A, B]
    rw [compactTimeObservation_toLp, compactTimeObservation_toLp]
    exact hfinite j v φ hφ hc hs
  have hlim := tendsto_nhds_unique ha (hb'.congr fun j => (heq j).symm)
  dsimp only [A, B] at hlim
  rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply, PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply] at hlim
  exact hlim

/-- The scalar compact tests give the literal V-star-valued Bochner identity.
Integrability and evaluation through both integrals are proved internally. -/
private theorem vector_distributional_identity_of_strong_weak_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (u : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (ds : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : ∀ j, MemLp (u j).interior p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : ∀ j, MemLp (ds j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hstrong : Tendsto (fun j => (hu j).toLp (u j).interior) atTop (𝓝 U))
    (hdual : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun j => L ((hd j).toLp (ds j))) atTop (𝓝 (L d)))
    (hfinite : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (u j) (ds j)) :
    ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv φ t.val •
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp (U t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val • d t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro φ hφ hc hs
  have hU : Integrable (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho)
      (hb := hb) hp (U t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp).integrable_comp ((Lp.memLp U).integrable p.q_one_lt.le)
  have hleft := integrable_continuous_smul hU (hφ.continuous_deriv (by simp))
  have hright := integrable_continuous_smul ((Lp.memLp d).integrable p.dual.q_one_lt.le)
    hφ.continuous
  apply ContinuousLinearMap.ext
  intro v
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  change ev (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv φ t.val • PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual
    (hn := hn) (ho := ho) (hb := hb) hp (U t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ev (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val • d t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
  rw [← ev.integral_comp_comm hleft, map_neg, ← ev.integral_comp_comm hright]
  simp only [map_smul, smul_eq_mul]
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv φ t.val *
    inner ℝ (U t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, φ t.val * d t v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  simpa only [mul_comm] using distributional_identity_of_strong_weak_limits hp u ds hu hd U d
    hstrong hdual hfinite v φ hφ hc hs

/-- The raw weak V profile supplies the H-infinity input to the energy theorem,
yielding one unique closed-H path and all closed-pair energies. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_energy_path_of_strong_weak_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (u : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (ds : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : ∀ j, MemLp (u j).interior p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : ∀ j, MemLp (ds j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (U : Lp (PParabolic.FunctionSpaces.ValueLp D) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hstrong : Tendsto (fun j => (hu j).toLp (u j).interior) atTop (𝓝 U))
    (hdual : ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun j => L ((hd j).toLp (ds j))) atTop (𝓝 (L d)))
    (hfinite : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (u j) (ds j))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp) = U t)
    (K : ℝ) (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖U t‖ ≤ K) :
    MemLp (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∃! W : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] W.interior ∧
      Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp W (fun t => d t) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖W t‖^2 - (1/2 : ℝ) * ‖W s‖^2 =
          ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hHU : (fun t => U t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)) := by
    filter_upwards [hshared] with t ht
    exact ht.symm
  have hH : MemLp (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (z t)) hp)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    MemLp.ae_eq hHU (MemLp.of_bound (Lp.memLp U).aestronglyMeasurable K hbound)
  refine ⟨hH, PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp hbt (Lp.memLp z) (Lp.memLp d) hH ?_⟩
  intro v φ hφ hc hs
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (U t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      apply integral_congr_ae
      filter_upwards [hshared] with t ht
      rw [ht]
    _ = _ := Wiener.Evolution.distributional_identity_of_strong_weak_limits hp u ds hu hd U d
      hstrong hdual hfinite v φ hφ hc hs

end Wiener.Evolution
end
