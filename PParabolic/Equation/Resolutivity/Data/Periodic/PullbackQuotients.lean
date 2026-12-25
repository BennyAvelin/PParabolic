/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.BallUpgrade
public import PParabolic.FunctionSpaces.Sobolev.Periodic.WeakGradientLocal
public import PParabolic.FunctionSpaces.Sobolev.Periodic.MetricHaar
public import PParabolic.Equation.Resolutivity.Data.DifferenceQuotients
import PParabolic.Equation.Resolutivity.Data.DerivativesDetail
import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import Mathlib.Topology.Covering.AddCircle

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic
open PParabolic.Equation.Internal.Resolutivity.Data

def pullbackSlab {n : ℕ} {ℓ T : ℝ} (F : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ)
    (z : Space n × Icc (0 : ℝ) T) : ℝ :=
  F (quotient ℓ z.1,z.2)

theorem pullback_slab_regular {n : ℕ} {ℓ T lam M Lx Lt : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    {G : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ}
    (S : ResolventSlab p T lam G M Lx Lt) (hLx : 0 ≤ Lx) :
    Continuous (pullbackSlab S.rep) ∧
    (∀ t x y, dist (pullbackSlab S.rep (x,t)) (pullbackSlab S.rep (y,t)) ≤
      Lx * ‖HilbertVec.ofVec (x - y)‖) ∧
    (∀ x s t, dist (pullbackSlab S.rep (x,s)) (pullbackSlab S.rep (x,t)) ≤ Lt * dist s t) := by
  have hquot : Continuous (quotient ℓ : Space n → FlatTorus n ℓ) := by
    exact continuous_pi fun i =>
      (AddCircle.isLocalHomeomorph_coe ℓ).continuous.comp (continuous_apply i)
  refine ⟨?_, ?_, ?_⟩
  · exact S.continuous_rep.comp
      (Continuous.prodMk (hquot.comp continuous_fst) continuous_snd)
  · intro t x y
    calc
      dist (pullbackSlab S.rep (x, t)) (pullbackSlab S.rep (y, t)) =
          dist (S.rep (quotient ℓ x, t)) (S.rep (quotient ℓ y, t)) := rfl
      _ ≤ Lx * dist (quotient ℓ x) (quotient ℓ y) := S.spatial_lip t _ _
      _ ≤ Lx * ‖HilbertVec.ofVec (x - y)‖ :=
        mul_le_mul_of_nonneg_left (quotient_dist_le x y).2 hLx
  · intro x s t
    exact S.temporal_lip (quotient ℓ x) s t

theorem pullback_slab_quotient_gradient {n : ℕ} {ℓ T lam M Lx Lt : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (hT : 0 < T) (hLx : 0 ≤ Lx) (hLt : 0 ≤ Lt)
    {G : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ} (S : ResolventSlab p T lam G M Lx Lt)
    (c : Space n) {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hsub : D ⊆ cube ℓ c) (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂(volume.restrict D),
      spatialDifferenceQuotientLimit (clampedExtension hT (pullbackSlab S.rep)) (x,t) =
        gradient (S.graphAt t) (quotient ℓ x) := by
  let F : Space n × Icc (0 : ℝ) T → ℝ := pullbackSlab S.rep
  let Fbar : Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
  let a : Space n × ℝ → HilbertVec n :=
    PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
  have hreg := pullback_slab_regular S hLx
  have hsp : ∀ s x y, dist (F (x, s)) (F (y, s)) ≤
      Lx * ‖HilbertVec.ofVec (x - y)‖ := by
    simpa [F] using hreg.2.1
  have htime : ∀ x s u, dist (F (x, s)) (F (x, u)) ≤ Lt * dist s u := by
    simpa [F] using hreg.2.2
  have hjoint := PParabolic.Equation.Internal.Resolutivity.Data.jointly_borel_spatial_time_derivatives
    hT hLx hLt F (by simpa [F] using hreg.1) hsp htime
  rcases hjoint with ⟨haMeas, _, _, _, hweak, _, _⟩
  have hdir := PParabolic.Equation.Internal.Resolutivity.Data.directional_difference_quotients_and_sharp_bound
    hT hLx hLt F (by simpa [F] using hreg.1) hsp htime
  have hweakA (i : Fin n) :
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D i
        (fun x => F (x, t)) (fun x => a (x, t) i) := by
    intro ψ hψ hψc hψD
    have hglobal := hweak t i ψ hψ hψc (subset_univ _)
    have hglobal' :
        (∫ x, F (x, t) * (fderiv ℝ ψ x)
          (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume) =
        -(∫ x, a (x, t) i * ψ x ∂volume) := by
      simpa [a, Fbar] using hglobal
    have hderivzero (x : Space n) (hx : x ∉ D) :
        (fderiv ℝ ψ x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
      have hnot : x ∉ tsupport ψ := fun hmem => hx (hψD hmem)
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      simp
    have hψzero (x : Space n) (hx : x ∉ D) : ψ x = 0 := by
      exact image_eq_zero_of_notMem_tsupport (fun hmem => hx (hψD hmem))
    have hleft :
        (∫ x in D, F (x, t) * (fderiv ℝ ψ x)
          (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume) =
        ∫ x, F (x, t) * (fderiv ℝ ψ x)
          (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hderivzero x hx, mul_zero]
    have hright :
        (∫ x in D, a (x, t) i * ψ x ∂volume) =
        ∫ x, a (x, t) i * ψ x ∂volume := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hψzero x hx, mul_zero]
    simpa only [Measure.restrict_univ] using (calc
      (∫ x in D, F (x, t) * (fderiv ℝ ψ x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume) =
          ∫ x, F (x, t) * (fderiv ℝ ψ x)
            (PParabolic.FunctionSpaces.Internal.basisVec i) ∂volume := hleft
      _ = -(∫ x, a (x, t) i * ψ x ∂volume) := hglobal'
      _ = -(∫ x in D, a (x, t) i * ψ x ∂volume) := by rw [← hright])
  have hvaluePull :
      (fun x => value2 (S.graphAt t) (quotient ℓ x)) =ᵐ[volume]
        (fun x => F (x, t)) := by
    simpa [F, pullbackSlab, Function.comp_def] using
      MeasureTheory.QuasiMeasurePreserving.ae_eq_comp (quasiMeasurePreserving_quotient ℓ) (S.rep_value t)
  have hvalueD :
      (fun x => value2 (S.graphAt t) (quotient ℓ x)) =ᵐ[volume.restrict D]
        (fun x => F (x, t)) := by
    have hbad : volume {x | ¬ value2 (S.graphAt t) (quotient ℓ x) = F (x, t)} = 0 :=
      ae_iff.mp hvaluePull
    have hbadD : (volume.restrict D)
        {x | ¬ value2 (S.graphAt t) (quotient ℓ x) = F (x, t)} = 0 := by
      apply le_antisymm
      · exact (Measure.restrict_le_self (μ := volume)) _ |>.trans_eq hbad
      · exact bot_le
    exact ae_iff.mpr hbadD
  have hweakGraph (i : Fin n) :=
    periodic_weak_gradient_pullback (S.graphAt t) c hD hsub i
  have hgradMem (i : Fin n) :
      MemLp (fun x => gradient (S.graphAt t) (quotient ℓ x) i) p.q (volume.restrict D) := by
    have hgi : MemLp (fun z => gradient (S.graphAt t) z i) p.q (torusVolume n ℓ) :=
      (Lp.memLp (gradient (S.graphAt t))).eval_piLp i
    exact memLp_quotient_restrict_of_isBounded hgi hDb
  have haCoordMeas (i : Fin n) : Measurable (fun x => a (x, t) i) := by
    have hslice : Measurable (fun x : Space n => (x, (t : ℝ))) :=
      (Continuous.prodMk continuous_id
        (continuous_const : Continuous fun _ : Space n => (t : ℝ))).measurable
    have hsliceA : Measurable (fun x : Space n => a (x, (t : ℝ))) := haMeas.comp hslice
    change Measurable (fun x : Space n => ((a (x, (t : ℝ))).ofLp i))
    exact (measurable_pi_apply i).comp
      ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp hsliceA)
  have haBound (i : Fin n) :
      ∀ᵐ x ∂volume, |a (x, t) i| ≤ Lx := by
    let e : HilbertVec n := HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)
    have he : ‖e‖ = 1 := by
      simp [e, PParabolic.FunctionSpaces.Internal.basisVec, PiLp.norm_single]
    filter_upwards [hdir.2.2.2 t e he] with x hx
    have hinner : inner ℝ e (a (x, t)) = a (x, t) i := by
      simp [e, PParabolic.FunctionSpaces.Internal.basisVec, PiLp.inner_apply]
    simpa [hinner, a, Fbar] using hx.2
  have haBoundD (i : Fin n) :
      ∀ᵐ x ∂(volume.restrict D), |a (x, t) i| ≤ Lx := by
    have hbad : volume {x | ¬ |a (x, t) i| ≤ Lx} = 0 := ae_iff.mp (haBound i)
    have hbadD : (volume.restrict D) {x | ¬ |a (x, t) i| ≤ Lx} = 0 := by
      apply le_antisymm
      · exact (Measure.restrict_le_self (μ := volume)) _ |>.trans_eq hbad
      · exact bot_le
    exact ae_iff.mpr hbadD
  have haMem (i : Fin n) : MemLp (fun x => a (x, t) i) p.q (volume.restrict D) := by
    letI : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
    apply MemLp.of_bound (haCoordMeas i).aestronglyMeasurable Lx
    filter_upwards [haBoundD i] with x hx
    simpa [Real.norm_eq_abs] using hx
  have hcoord (i : Fin n) :
      (fun x => a (x, t) i) =ᵐ[volume.restrict D]
        (fun x => gradient (S.graphAt t) (quotient ℓ x) i) := by
    have hweakA' :
        PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D i
          (fun x => value2 (S.graphAt t) (quotient ℓ x)) (fun x => a (x, t) i) :=
      PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.congr_ae
        hvalueD.symm Filter.EventuallyEq.rfl (hweakA i)
    exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.ae_eq hD
      (PParabolic.FunctionSpaces.Internal.memLp_locallyIntegrableOn hD p (haMem i))
      (PParabolic.FunctionSpaces.Internal.memLp_locallyIntegrableOn hD p (hgradMem i))
      hweakA' (hweakGraph i)
  have hall : ∀ᵐ x ∂(volume.restrict D),
      ∀ i : Fin n, a (x, t) i = gradient (S.graphAt t) (quotient ℓ x) i :=
    ae_all_iff.2 hcoord
  filter_upwards [hall] with x hx
  exact PiLp.ext fun i => hx i

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
