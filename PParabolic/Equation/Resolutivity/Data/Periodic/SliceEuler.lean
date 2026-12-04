/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.PullbackQuotients
public import PParabolic.FunctionSpaces.Sobolev.Periodic.SmoothGraph
public import PParabolic.FunctionSpaces.Sobolev.Periodic.ChartTransport
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic
open PParabolic.FunctionSpaces
open PParabolic.Equation.Internal.Resolutivity.Data

private theorem integral_torus_eq_chart {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (c : Space n) {U : Set (Space n)} (hU : IsOpen U) (hsub : U ⊆ cube ℓ c)
    (g : FlatTorus n ℓ → ℝ)
    (hg : AEStronglyMeasurable g (torusVolume n ℓ))
    (hzero : ∀ z ∉ quotient ℓ '' U, g z = 0) :
    (∫ z, g z ∂torusVolume n ℓ) = ∫ x in U, g (quotient ℓ x) ∂volume := by
  let hMP := measurePreserving_quotient_chart ℓ c hU.measurableSet hsub
  have hmap : Measure.map (quotient ℓ) (volume.restrict U) =
      (torusVolume n ℓ).restrict (quotient ℓ '' U) := hMP.map_eq
  have hgMap : AEStronglyMeasurable g (Measure.map (quotient ℓ) (volume.restrict U)) := by
    rw [hmap]
    exact hg.mono_measure Measure.restrict_le_self
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    ∫ z in quotient ℓ '' U, g z ∂torusVolume n ℓ =
        ∫ z, g z ∂(torusVolume n ℓ).restrict (quotient ℓ '' U) := rfl
    _ = ∫ z, g z ∂Measure.map (quotient ℓ) (volume.restrict U) := by rw [← hmap]
    _ = ∫ x, g (quotient ℓ x) ∂volume.restrict U :=
      MeasureTheory.integral_map hMP.measurable.aemeasurable hgMap
    _ = ∫ x in U, g (quotient ℓ x) ∂volume := rfl

theorem torus_euler_chart_slice {n : ℕ} {ℓ T lam M Lx Lt : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (hlam : 0 < lam) {G : FlatTorus n ℓ × Icc (0 : ℝ) T → ℝ}
    (S : ResolventSlab p T lam G M Lx Lt)
    (c : Space n) {D : Set (Space n)} (hD : IsOpen D) (hsub : D ⊆ cube ℓ c)
    (t : Icc (0 : ℝ) T) (φ : Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ D) :
    (∫ x in D, inner ℝ (pFlux p (gradient (S.graphAt t) (quotient ℓ x)))
      (smoothSpatialGradient φ x) ∂volume) =
    -(∫ x in D, ((pullbackSlab S.rep (x,t) - pullbackSlab G (x,t)) / lam) * φ x ∂volume) := by
  let F : Space n × ℝ → ℝ := fun z => φ z.1
  let K : Set (Space n) := tsupport φ
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hφ.comp (by fun_prop)
  have hK : IsCompact K := hφc
  have hKU : K ⊆ D := hφD
  have hzero : ∀ x s, x ∉ K → F (x,s) = 0 := by
    intro x s hx
    simpa [F] using image_eq_zero_of_notMem_tsupport hx
  have hlocal := periodize_local c hF hK hKU hsub hzero
  let Ψ : FlatTorus n ℓ → ℝ := fun z => periodize ℓ F (z, 0)
  have hΨlift : ContDiff ℝ (⊤ : ℕ∞) (Ψ ∘ quotient ℓ) := by
    have hper := (periodize_lift_smooth (ℓ := ℓ) hF hK hzero).1
    have hsection : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => (x, (0 : ℝ))) := by
      fun_prop
    simpa [Ψ, Function.comp_def] using hper.comp hsection
  have hΨ (x : Space n) (hx : x ∈ cube ℓ c) : Ψ (quotient ℓ x) = φ x := by
    simpa [Ψ, F] using hlocal.1 x hx 0
  have hgradΨ (x : Space n) (hx : x ∈ cube ℓ c) :
      periodicGradient ℓ Ψ (quotient ℓ x) =
        PParabolic.FunctionSpaces.smoothSpatialGradient φ x := by
    have hgrad := hlocal.2.1 x hx 0
    have hFderiv (i : Fin n) :
        fderiv ℝ F (x, 0) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
          (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      have hcomp : fderiv ℝ F (x, (0 : ℝ)) =
          (fderiv ℝ φ x).comp (ContinuousLinearMap.fst ℝ (Space n) ℝ) := by
        change fderiv ℝ (fun y : Space n × ℝ => φ y.1) (x, (0 : ℝ)) = _
        simpa only [fderiv_fst, Function.comp_def] using
          (fderiv_comp (x, (0 : ℝ)) (hφ.differentiable (by simp)).differentiableAt
            differentiableAt_fst)
      rw [hcomp]
      simp
    simpa [Ψ, PParabolic.FunctionSpaces.smoothSpatialGradient, hFderiv] using hgrad
  obtain ⟨v, hvValue, hvGradient, hvValue2⟩ :=
    exists_smooth_graph p (f := Ψ) hΨlift
  have hfluxInt : Integrable
      (fun z => inner ℝ (pFlux p (gradient (S.graphAt t) z)) (gradient v z))
      (torusVolume n ℓ) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p
      (Lp.memLp (gradient (S.graphAt t))) (Lp.memLp (gradient v))
  have hleftMeas : AEStronglyMeasurable
      (fun z => inner ℝ (pFlux p (gradient (S.graphAt t) z)) (periodicGradient ℓ Ψ z))
      (torusVolume n ℓ) := by
    have hfluxMeas : AEStronglyMeasurable
        (fun z => inner ℝ (pFlux p (gradient (S.graphAt t) z)) (gradient v z))
        (torusVolume n ℓ) := hfluxInt.aestronglyMeasurable
    have hfun : (fun z => inner ℝ (pFlux p (gradient (S.graphAt t) z)) (gradient v z)) =ᵐ[
        torusVolume n ℓ]
        (fun z => inner ℝ (pFlux p (gradient (S.graphAt t) z)) (periodicGradient ℓ Ψ z)) := by
      filter_upwards [hvGradient] with z hz
      simp [hz]
    exact hfluxMeas.congr hfun
  have hrightMeas : AEStronglyMeasurable
      (fun z => (S.rep (z,t) - G (z,t)) * Ψ z) (torusVolume n ℓ) := by
    have hGmeas : AEStronglyMeasurable (fun z : FlatTorus n ℓ => G (z,t))
        (torusVolume n ℓ) := by
      exact (Lp.aestronglyMeasurable (value2 (S.dataAt t))).congr (S.data_value t)
    exact ((S.continuous_rep.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.sub
      hGmeas).mul
      ((continuous_of_continuous_quotient_lift hΨlift.continuous).aestronglyMeasurable)
  have hzeroLeft : ∀ z ∉ quotient ℓ '' D,
      inner ℝ (pFlux p (gradient (S.graphAt t) z)) (periodicGradient ℓ Ψ z) = 0 := by
    intro z hz
    have hgrad0 := (hlocal.2.2 z hz 0).2
    have hzero' : periodicGradient ℓ Ψ z = 0 := by simpa [Ψ] using hgrad0
    simp [hzero']
  have hzeroRight : ∀ z ∉ quotient ℓ '' D, (S.rep (z,t) - G (z,t)) * Ψ z = 0 := by
    intro z hz
    have hΨ0 := (hlocal.2.2 z hz 0).1
    have hzero' : Ψ z = 0 := by simpa [Ψ] using hΨ0
    simp [hzero']
  have htorusEuler := S.euler t v
  have hEulerValues :
      (∫ z, (value2 (S.graphAt t) z - value2 (S.dataAt t) z) * value2 v z
        ∂torusVolume n ℓ) = ∫ z, (S.rep (z,t) - G (z,t)) * Ψ z ∂torusVolume n ℓ := by
    apply integral_congr_ae
    filter_upwards [S.rep_value t, S.data_value t, hvValue2] with z hrep hdata hv
    rw [hrep, hdata, hv]
  have hEulerFlux :
      (∫ z, inner ℝ (pFlux p (gradient (S.graphAt t) z)) (gradient v z)
        ∂torusVolume n ℓ) =
        ∫ z, inner ℝ (pFlux p (gradient (S.graphAt t) z)) (periodicGradient ℓ Ψ z)
          ∂torusVolume n ℓ := by
    apply integral_congr_ae
    filter_upwards [hvGradient] with z hz
    rw [hz]
  have hEuler :
      (∫ z, (S.rep (z,t) - G (z,t)) * Ψ z ∂torusVolume n ℓ) +
        lam * (∫ z, inner ℝ (pFlux p (gradient (S.graphAt t) z))
          (periodicGradient ℓ Ψ z) ∂torusVolume n ℓ) = 0 := by
    rw [← hEulerValues, ← hEulerFlux]
    exact htorusEuler
  have hleftChart := integral_torus_eq_chart c hD hsub
    (fun z => inner ℝ (pFlux p (gradient (S.graphAt t) z)) (periodicGradient ℓ Ψ z))
    hleftMeas hzeroLeft
  have hrightChart := integral_torus_eq_chart c hD hsub
    (fun z => (S.rep (z,t) - G (z,t)) * Ψ z) hrightMeas hzeroRight
  let L : ℝ := ∫ x in D, inner ℝ (pFlux p (gradient (S.graphAt t) (quotient ℓ x)))
    (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂volume
  let R : ℝ := ∫ x in D,
    ((pullbackSlab S.rep (x,t) - pullbackSlab G (x,t)) / lam) * φ x ∂volume
  have hL : L = ∫ z, inner ℝ (pFlux p (gradient (S.graphAt t) z))
      (periodicGradient ℓ Ψ z) ∂torusVolume n ℓ := by
    calc
      L = ∫ x in D, inner ℝ (pFlux p (gradient (S.graphAt t) (quotient ℓ x)))
          (periodicGradient ℓ Ψ (quotient ℓ x)) ∂volume := by
        dsimp [L]
        apply setIntegral_congr_fun hD.measurableSet
        intro x hx
        change inner ℝ (pFlux p (gradient (S.graphAt t) (quotient ℓ x)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) =
            inner ℝ (pFlux p (gradient (S.graphAt t) (quotient ℓ x)))
              (periodicGradient ℓ Ψ (quotient ℓ x))
        exact congrArg (fun w : HilbertVec n => inner ℝ
          (pFlux p (gradient (S.graphAt t) (quotient ℓ x))) w) (hgradΨ x (hsub hx)).symm
      _ = ∫ z, inner ℝ (pFlux p (gradient (S.graphAt t) z))
          (periodicGradient ℓ Ψ z) ∂torusVolume n ℓ := hleftChart.symm
  have hR : lam * R = ∫ z, (S.rep (z,t) - G (z,t)) * Ψ z ∂torusVolume n ℓ := by
    calc
      lam * R = ∫ x in D, lam *
          (((pullbackSlab S.rep (x,t) - pullbackSlab G (x,t)) / lam) * φ x)
          ∂volume := by
        dsimp [R]
        rw [← MeasureTheory.integral_const_mul]
      _ = ∫ x in D, (S.rep (quotient ℓ x,t) - G (quotient ℓ x,t)) *
          Ψ (quotient ℓ x) ∂volume := by
        apply setIntegral_congr_fun hD.measurableSet
        intro x hx
        simp only [pullbackSlab]
        rw [hΨ x (hsub hx)]
        field_simp [ne_of_gt hlam]
      _ = ∫ z, (S.rep (z,t) - G (z,t)) * Ψ z ∂torusVolume n ℓ := hrightChart.symm
  have hcomb : lam * R + lam * L = 0 := by rw [hR, hL]; exact hEuler
  change L = -R
  have hsum : lam * (R + L) = 0 := by nlinarith [hcomb]
  have hzero : R + L = 0 := (mul_eq_zero.mp hsum).resolve_left (ne_of_gt hlam)
  linarith

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
