/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Regularity.Continuity.Argument.LocalGradientStability.GradientCauchy
public import PParabolic.Dirichlet.Resolutivity.Argument.LocalGradientStability.GradientSource
public import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.DifferenceTestIdentity
public import PParabolic.Equation.Weak.JointTest
import Mathlib.MeasureTheory.Measure.Prod
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Evolution.FluxProductBounds
import PParabolic.Analysis.SmoothCompactCutoff
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

public section
noncomputable section
open MeasureTheory Filter Topology Set Wiener Wiener.LocalEnergy.Weak
  Wiener.Resolutivity.Dirichlet Wiener.Resolutivity.Argument
open scoped ENNReal

namespace Wiener.Resolutivity.Argument

private theorem dd51_iterated_integral_congr {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f g : α × β → ℝ}
    (hfg : f =ᵐ[μ.prod ν] g) :
    (∫ t, ∫ x, f (x,t) ∂μ ∂ν) =
      ∫ t, ∫ x, g (x,t) ∂μ ∂ν := by
  have hswap : ∀ᵐ y ∂ν.prod μ, f (y.2,y.1) = g (y.2,y.1) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hfg
  have hsections := Measure.ae_ae_of_ae_prod hswap
  apply integral_congr_ae
  filter_upwards [hsections] with t ht
  exact integral_congr_ae ht

private theorem dd51_iterated_integral_eq_cylinder {n : ℕ}
    (B : Set (PParabolic.Space n)) (b T : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T)) :
    (∫ t, ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure B
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T := by
  have hprod := integral_prod_symm
    (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val)) hf
  calc
    _ = ∫ y, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T := hprod.symm
    _ = ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure B b T f

private theorem dd51_cylinder_integrable_to_spaceTime {n : ℕ}
    (B : Set (PParabolic.Space n)) (b T : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T)) :
    Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
  have hm : MemLp f 1 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := memLp_one_iff_integrable.mpr hf
  exact memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hm)

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_raw_energy_restrict {n : ℕ} (p : PParabolic.Exponent)
    {Q U : Set (PParabolic.Space n × ℝ)} (hQU : Q ⊆ U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q u G := by
  refine ⟨hu.mono_measure (Measure.restrict_mono hQU le_rfl), hG.1.mono_measure
    (Measure.restrict_mono hQU le_rfl), ?_⟩
  intro D hD hDc a c hac hsub
  have hclosure : closure (PParabolic.spaceTimeCylinder D a c) ⊆ closure D ×ˢ Icc a c := by
    apply closure_minimal
    · intro y hy
      exact ⟨subset_closure hy.1, ⟨hy.2.1.le, hy.2.2.le⟩⟩
    · exact isClosed_closure.prod isClosed_Icc
  have hcylCompact : IsCompact (closure (PParabolic.spaceTimeCylinder D a c)) :=
    (hDc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hclosure
  have hcylU : closure (PParabolic.spaceTimeCylinder D a c) ⊆ U := hclosure.trans (hsub.trans hQU)
  exact hG.2 D hD a c hac hcylCompact hcylU

/-- The auxiliary gradients in the difference test agree on the source box with the
coherent gradient family determined by the original solution data. Thus all
three cutoff integrals use that same family. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_fixed_gradient_difference_identity {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (u j))
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ j, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖u j y‖ ≤ M)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j))
    {K : Set (PParabolic.Space n)} {J : Set ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi) (hchiSupport : tsupport chi ⊆ B)
    (hchiNonneg : ∀ x, 0 ≤ chi x) (hchiBound : ∀ x, ‖chi x‖ ≤ 1)
    (hchiOne : ∀ x ∈ K, chi x = 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta) (hetaSupport : tsupport eta ⊆ Ioo b T)
    (hetaNonneg : ∀ t, 0 ≤ eta t) (hetaBound : ∀ t, ‖eta t‖ ≤ 1)
    (hetaOne : ∀ t ∈ J, eta t = 1) :
    ∀ j k,
      (∫ t, ∫ x,
        eta t.val ^ 2 * chi x ^ 2 *
          inner ℝ (PParabolic.Equation.pFlux p (G j (x,t.val)) - PParabolic.Equation.pFlux p (G k (x,t.val)))
            (G j (x,t.val) - G k (x,t.val))
        ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (∫ t, ∫ x,
        deriv eta t.val * eta t.val * chi x ^ 2 *
          (u j (x,t.val) - u k (x,t.val)) ^ 2
        ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      2 * (∫ t, ∫ x,
        eta t.val ^ 2 * chi x * (u j (x,t.val) - u k (x,t.val)) *
          inner ℝ (PParabolic.Equation.pFlux p (G j (x,t.val)) - PParabolic.Equation.pFlux p (G k (x,t.val)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient chi x)
        ∂PParabolic.FunctionSpaces.spatialMeasure B ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro j k
  have hboundjk : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
      ‖u j y‖ ≤ M ∧ ‖u k y‖ ≤ M := by
    filter_upwards [hbounded j, hbounded k] with y hyj hyk
    exact ⟨hyj, hyk⟩
  obtain ⟨P, Q, hP, hQ, _hweak, hPair⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_difference_test hn p hU hB hBb hbt hcompact hsubset
      (u j) (u k) (hu j) (hu k) M hM hboundjk
      chi hchi hchiCompact hchiSupport hchiNonneg hchiBound hchiOne
      eta heta hetaCompact hetaSupport hetaNonneg hetaBound hetaOne
  have hEP : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u j) P :=
    hP.2 B hB b T hbt hcompact hsubset
  have hEQ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u k) Q :=
    hQ.2 B hB b T hbt hcompact hsubset
  have hEGj : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u j) (G j) :=
    hG j |>.2 B hB b T hbt hcompact hsubset
  have hEGk : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u k) (G k) :=
    hG k |>.2 B hB b T hbt hcompact hsubset
  have hPae := PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p hB hB
    (u j) P (G j) hEP hEGj
  have hQae := PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p hB hB
    (u k) Q (G k) hEQ hEGk
  have hPraw : P =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T] G j := by
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, max_self, min_self, Set.inter_self] using hPae.1
  have hQraw : Q =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T] G k := by
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, max_self, min_self, Set.inter_self] using hQae.1
  have hPST : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T,
      P (y.1,y.2.val) = G j (y.1,y.2.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hPraw.eventually
  have hQST : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T,
      Q (y.1,y.2.val) = G k (y.1,y.2.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hQraw.eventually
  let Ap : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    eta y.2.val ^ 2 * chi y.1 ^ 2 *
      inner ℝ (PParabolic.Equation.pFlux p (P (y.1,y.2.val)) - PParabolic.Equation.pFlux p (Q (y.1,y.2.val)))
        (P (y.1,y.2.val) - Q (y.1,y.2.val))
  let Ag : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    eta y.2.val ^ 2 * chi y.1 ^ 2 *
      inner ℝ (PParabolic.Equation.pFlux p (G j (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G k (y.1,y.2.val)))
        (G j (y.1,y.2.val) - G k (y.1,y.2.val))
  let Bp : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2 *
      (u j (y.1,y.2.val) - u k (y.1,y.2.val)) ^ 2
  let Bg : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := Bp
  let Cp : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    eta y.2.val ^ 2 * chi y.1 * (u j (y.1,y.2.val) - u k (y.1,y.2.val)) *
      inner ℝ (PParabolic.Equation.pFlux p (P (y.1,y.2.val)) - PParabolic.Equation.pFlux p (Q (y.1,y.2.val)))
        (PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)
  let Cg : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    eta y.2.val ^ 2 * chi y.1 * (u j (y.1,y.2.val) - u k (y.1,y.2.val)) *
      inner ℝ (PParabolic.Equation.pFlux p (G j (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G k (y.1,y.2.val)))
        (PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)
  have hAae : Ap =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T] Ag := by
    filter_upwards [hPST, hQST] with y hyP hyQ
    simp [Ap, Ag, hyP, hyQ]
  have hBae : Bp =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T] Bg := by
    exact Filter.Eventually.of_forall fun _ => rfl
  have hCae : Cp =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T] Cg := by
    filter_upwards [hPST, hQST] with y hyP hyQ
    simp [Cp, Cg, hyP, hyQ]
  have hAiter := Wiener.Resolutivity.Argument.dd51_iterated_integral_congr hAae
  have hBiter := Wiener.Resolutivity.Argument.dd51_iterated_integral_congr hBae
  have hCiter := Wiener.Resolutivity.Argument.dd51_iterated_integral_congr hCae
  simpa only [Ap, Ag, Bp, Bg, Cp, Cg] using
    (hAiter.symm.trans (hPair.trans (by rw [hBiter, hCiter])))


/-- Each term in the fixed-cutoff identity is integrable on the finite source
box. This is the source energy and bounded-value input needed to change its
iterated presentation into the product-measure statement used by the Cauchy
estimate. -/
private theorem dd51_fixed_cutoff_terms_integrable {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hBb : Bornology.IsBounded B) {b T : ℝ}
    (_hbt : b < T) (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ j, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T, ‖u j y‖ ≤ M)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (henergy : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u j) (G j))
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta)
    (hchiBound : ∀ x, ‖chi x‖ ≤ 1) (hetaBound : ∀ t, ‖eta t‖ ≤ 1) :
    ∀ j k,
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        eta y.2.val ^ 2 * chi y.1 ^ 2 *
          inner ℝ (PParabolic.Equation.pFlux p (G j (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G k (y.1,y.2.val)))
            (G j (y.1,y.2.val) - G k (y.1,y.2.val)))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2 *
          (u j (y.1,y.2.val) - u k (y.1,y.2.val)) ^ 2)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) ∧
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        eta y.2.val ^ 2 * chi y.1 * (u j (y.1,y.2.val) - u k (y.1,y.2.val)) *
          inner ℝ (PParabolic.Equation.pFlux p (G j (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G k (y.1,y.2.val)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
  let μ : Measure (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :=
    PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure B) :=
    isFiniteMeasure_restrict.mpr hBb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := inferInstance
  let : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]
    infer_instance
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    change IsFiniteMeasure ((volume.restrict B).prod (volume.restrict (Ioo b T)))
    infer_instance
  have hinfTriple : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hGradCont : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hchi.of_le (by norm_num))
  have hGradCompact : HasCompactSupport (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hchiCompact
  let Cgrad := (hGradCont.norm.bddAbove_range_of_hasCompactSupport
    hGradCompact.norm).choose
  have hCgradUpper : Cgrad ∈ upperBounds
      (range fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖) :=
    (hGradCont.norm.bddAbove_range_of_hasCompactSupport hGradCompact.norm).choose_spec
  have hCgrad0 : 0 ≤ Cgrad := le_trans
    (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient chi 0))
    (hCgradUpper (Set.mem_range_self 0))
  have hCgradBound (x : PParabolic.Space n) : ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cgrad :=
    hCgradUpper (Set.mem_range_self x)
  have hGradSTCont : Continuous
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1) :=
    hGradCont.comp continuous_fst
  have hgradChiST : MemLp
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)
      p.q μ := by
    apply MemLp.of_bound hGradSTCont.aestronglyMeasurable Cgrad
    exact ae_of_all _ fun y => hCgradBound y.1
  have hEtaCont : Continuous eta := heta.continuous
  have hChiCont : Continuous chi := hchi.continuous
  have hEtaDerivCont : Continuous (deriv eta) := heta.continuous_deriv (by norm_num)
  have hEtaDerivCompact : HasCompactSupport (deriv eta) := hetaCompact.deriv
  let Ceta := (hEtaDerivCont.norm.bddAbove_range_of_hasCompactSupport
    hEtaDerivCompact.norm).choose
  have hCetaUpper : Ceta ∈ upperBounds (range fun t => ‖deriv eta t‖) :=
    (hEtaDerivCont.norm.bddAbove_range_of_hasCompactSupport
      hEtaDerivCompact.norm).choose_spec
  have hCeta0 : 0 ≤ Ceta := le_trans (norm_nonneg (deriv eta 0))
    (hCetaUpper (Set.mem_range_self 0))
  have hCetaBound (t : ℝ) : ‖deriv eta t‖ ≤ Ceta :=
    hCetaUpper (Set.mem_range_self t)
  intro j k
  let H : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y =>
    PParabolic.Equation.pFlux p (G j (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G k (y.1,y.2.val))
  let d : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n := fun y =>
    G j (y.1,y.2.val) - G k (y.1,y.2.val)
  let z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    u j (y.1,y.2.val) - u k (y.1,y.2.val)
  have hEj : MemLp (G j) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) :=
    (henergy j).gradient_memLp
  have hEk : MemLp (G k) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) :=
    (henergy k).gradient_memLp
  have hHraw : MemLp (fun y : PParabolic.Space n × ℝ =>
      PParabolic.Equation.pFlux p (G j y) - PParabolic.Equation.pFlux p (G k y)) p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    have hfj := PParabolic.Equation.Internal.memLp_pFlux p hEj
    have hfk := PParabolic.Equation.Internal.memLp_pFlux p hEk
    have hsub := hfj.sub hfk
    have heq : (fun y : PParabolic.Space n × ℝ => PParabolic.Equation.pFlux p (G j y) - PParabolic.Equation.pFlux p (G k y)) =ᵐ[
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T]
        ((fun y => PParabolic.Equation.pFlux p (G j y)) - fun y => PParabolic.Equation.pFlux p (G k y)) :=
      Filter.Eventually.of_forall fun _ => rfl
    exact (memLp_congr_ae heq).2 hsub
  have hH : MemLp H p.dual.q μ := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 hHraw
  have hdRaw : MemLp (fun y : PParabolic.Space n × ℝ => G j y - G k y) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := hEj.sub hEk
  have hd : MemLp d p.q μ := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 hdRaw
  have hZRaw : MemLp (fun y : PParabolic.Space n × ℝ => u j y - u k y) p.dual.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    have hvalue := (henergy j).value_memLp.sub (henergy k).value_memLp
    have hboundZ : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T,
        ‖u j y - u k y‖ ≤ 2 * M := by
      filter_upwards [hbound j, hbound k] with y hj hk
      calc
        ‖u j y - u k y‖ ≤ ‖u j y‖ + ‖u k y‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add hj hk
        _ = 2 * M := by ring
    exact MemLp.of_bound hvalue.aestronglyMeasurable (2 * M) hboundZ
  have hZ : MemLp z p.dual.q μ := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 hZRaw
  have hZbound : ∀ᵐ y ∂μ, ‖z y‖ ≤ 2 * M :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff).2 (by
      filter_upwards [hbound j, hbound k] with y hj hk
      calc
        ‖u j y - u k y‖ ≤ ‖u j y‖ + ‖u k y‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add hj hk
        _ = 2 * M := by ring)
  let aCoeff : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    eta y.2.val ^ 2 * chi y.1 ^ 2
  have hACoeffCont : Continuous aCoeff := by
    dsimp [aCoeff]
    exact (hEtaCont.comp (continuous_subtype_val.comp continuous_snd)).pow 2 |>.mul
      ((hChiCont.comp continuous_fst).pow 2)
  have hACoeffBound (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : ‖aCoeff y‖ ≤ 1 := by
    have he : ‖eta y.2.val‖ ^ 2 ≤ 1 := by
      nlinarith [hetaBound y.2.val, norm_nonneg (eta y.2.val)]
    have hc : ‖chi y.1‖ ^ 2 ≤ 1 := by
      nlinarith [hchiBound y.1, norm_nonneg (chi y.1)]
    calc
      ‖aCoeff y‖ = ‖eta y.2.val‖ ^ 2 * ‖chi y.1‖ ^ 2 := by
        simp [aCoeff, norm_mul, norm_pow]
      _ ≤ 1 * 1 := mul_le_mul he hc (sq_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hACoeff : MemLp aCoeff ∞ μ :=
    MemLp.of_bound hACoeffCont.aestronglyMeasurable 1
      (ae_of_all _ hACoeffBound)
  have hdWeighted : MemLp (fun y => aCoeff y • d y) p.q μ :=
    hd.smul (p := ∞) (q := p.q) (r := p.q) hACoeff
  have hAInner : Integrable (fun y => inner ℝ (H y) (aCoeff y • d y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hH hdWeighted
  have hA : Integrable (fun y => aCoeff y * inner ℝ (H y) (d y)) μ := by
    apply hAInner.congr
    filter_upwards [] with y
    simp [inner_smul_right]
  let Bcoeff : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2
  have hBcoeffCont : Continuous Bcoeff := by
    dsimp [Bcoeff]
    exact (hEtaDerivCont.comp (continuous_subtype_val.comp continuous_snd)).mul
      (hEtaCont.comp (continuous_subtype_val.comp continuous_snd)) |>.mul
        ((hChiCont.comp continuous_fst).pow 2)
  have hBcoeffBound (y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) : ‖Bcoeff y‖ ≤ Ceta := by
    have he := hetaBound y.2.val
    have hc2 : ‖chi y.1‖ ^ 2 ≤ 1 := by
      nlinarith [hchiBound y.1, norm_nonneg (chi y.1)]
    calc
      ‖Bcoeff y‖ = ‖deriv eta y.2.val‖ * ‖eta y.2.val‖ * ‖chi y.1‖ ^ 2 := by
        simp [Bcoeff, norm_mul, norm_pow]
      _ ≤ Ceta * 1 * 1 := by
        exact mul_le_mul (mul_le_mul (hCetaBound y.2.val) he (norm_nonneg _) hCeta0)
          hc2 (sq_nonneg _) (mul_nonneg hCeta0 (by norm_num))
      _ = Ceta := by ring
  have hZ2Meas : AEStronglyMeasurable (fun y => z y * z y) μ :=
    hZ.aestronglyMeasurable.mul hZ.aestronglyMeasurable
  have hBMeas : AEStronglyMeasurable (fun y => Bcoeff y * z y * z y) μ :=
    (hBcoeffCont.aestronglyMeasurable.mul hZ2Meas).congr
      (ae_of_all _ fun y => by simp [mul_assoc])
  have hBbound : ∀ᵐ y ∂μ, ‖Bcoeff y * z y * z y‖ ≤ Ceta * (2 * M) ^ 2 := by
    filter_upwards [hZbound] with y hy
    have hM2 : 0 ≤ 2 * M := by positivity
    calc
      ‖Bcoeff y * z y * z y‖ = ‖Bcoeff y‖ * ‖z y‖ * ‖z y‖ := by simp [norm_mul]
      _ ≤ Ceta * (2 * M) ^ 2 := by
        have hfirst : ‖Bcoeff y‖ * ‖z y‖ ≤ Ceta * (2 * M) :=
          mul_le_mul (hBcoeffBound y) hy (norm_nonneg _) hCeta0
        calc
          _ ≤ (Ceta * (2 * M)) * (2 * M) :=
            mul_le_mul hfirst hy (norm_nonneg _) (mul_nonneg hCeta0 hM2)
          _ = Ceta * (2 * M) ^ 2 := by ring
  have hBmem : MemLp (fun y => Bcoeff y * z y * z y) 1 μ :=
    MemLp.of_bound hBMeas (Ceta * (2 * M) ^ 2) hBbound
  have hB : Integrable (fun y => Bcoeff y * z y * z y) μ :=
    hBmem.integrable le_rfl
  let CCoeff : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    eta y.2.val ^ 2 * chi y.1 * z y
  have hCCoeffCont : Continuous
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => eta y.2.val ^ 2 * chi y.1) := by
    exact (hEtaCont.comp (continuous_subtype_val.comp continuous_snd)).pow 2 |>.mul
      (hChiCont.comp continuous_fst)
  have hCCoeffMeas : AEStronglyMeasurable CCoeff μ :=
    (hCCoeffCont.aestronglyMeasurable.mul hZ.aestronglyMeasurable)
  have hCCoeffBound : ∀ᵐ y ∂μ, ‖CCoeff y‖ ≤ 2 * M := by
    filter_upwards [hZbound] with y hy
    have hbase : ‖eta y.2.val ^ 2 * chi y.1‖ ≤ 1 := by
      calc
        ‖eta y.2.val ^ 2 * chi y.1‖ = ‖eta y.2.val‖ ^ 2 * ‖chi y.1‖ := by
          simp [norm_mul, norm_pow]
        _ ≤ 1 * 1 := by
          apply mul_le_mul
          · nlinarith [hetaBound y.2.val, norm_nonneg (eta y.2.val)]
          · exact hchiBound y.1
          · exact norm_nonneg _
          · norm_num
        _ = 1 := by norm_num
    calc
      ‖CCoeff y‖ = ‖eta y.2.val ^ 2 * chi y.1‖ * ‖z y‖ := by simp [CCoeff, norm_mul]
      _ ≤ 1 * (2 * M) := mul_le_mul hbase hy (norm_nonneg _) (by positivity)
      _ = 2 * M := by ring
  have hCCoeffMem : MemLp CCoeff ∞ μ :=
    MemLp.of_bound hCCoeffMeas (2 * M) hCCoeffBound
  have hCGradMem : MemLp (fun y => CCoeff y • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)
      p.q μ := hgradChiST.smul (p := ∞) (q := p.q) (r := p.q) hCCoeffMem
  have hCInner : Integrable (fun y => inner ℝ (H y)
      (CCoeff y • PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hH hCGradMem
  have hC : Integrable (fun y => CCoeff y *
      inner ℝ (H y) (PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)) μ := by
    apply hCInner.congr
    filter_upwards [] with y
    simp [inner_smul_right]
  have hAraw : Integrable (fun y : PParabolic.Space n × ℝ =>
      eta y.2 ^ 2 * chi y.1 ^ 2 *
        inner ℝ (PParabolic.Equation.pFlux p (G j y) - PParabolic.Equation.pFlux p (G k y)) (G j y - G k y))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    have hmST : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        eta y.2.val ^ 2 * chi y.1 ^ 2 *
          inner ℝ (PParabolic.Equation.pFlux p (G j (y.1,y.2.val)) - PParabolic.Equation.pFlux p (G k (y.1,y.2.val)))
            (G j (y.1,y.2.val) - G k (y.1,y.2.val))) 1
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
      simpa only [μ, aCoeff, H, d] using memLp_one_iff_integrable.mpr hA
    exact memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hmST)
  have hBraw : Integrable (fun y : PParabolic.Space n × ℝ =>
      deriv eta y.2 * eta y.2 * chi y.1 ^ 2 * (u j y-u k y)^2)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    have hmST : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        deriv eta y.2.val * eta y.2.val * chi y.1 ^ 2 *
          (u j (y.1,y.2.val) - u k (y.1,y.2.val)) ^ 2) 1
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
      simpa only [μ, Bcoeff, z, pow_two, mul_assoc] using memLp_one_iff_integrable.mpr hB
    exact memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hmST)
  have hCraw : Integrable (fun y : PParabolic.Space n × ℝ =>
      eta y.2 ^ 2 * chi y.1 * (u j y-u k y) *
        inner ℝ (PParabolic.Equation.pFlux p (G j y)-PParabolic.Equation.pFlux p (G k y)) (PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    have hmST : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        eta y.2.val ^ 2 * chi y.1 * (u j (y.1,y.2.val)-u k (y.1,y.2.val)) *
          inner ℝ (PParabolic.Equation.pFlux p (G j (y.1,y.2.val))-PParabolic.Equation.pFlux p (G k (y.1,y.2.val)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient chi y.1)) 1
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure B b T) := by
      simpa only [μ, CCoeff, H, z] using memLp_one_iff_integrable.mpr hC
    exact memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hmST)
  have hAst := dd51_cylinder_integrable_to_spaceTime B b T _ hAraw
  have hBst := dd51_cylinder_integrable_to_spaceTime B b T _ hBraw
  have hCst := dd51_cylinder_integrable_to_spaceTime B b T _ hCraw
  exact ⟨hAst, hBst, hCst⟩


theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_source_gradient_memLp_and_bound {n : ℕ} (p : PParabolic.Exponent)
    {U Q Qc : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (hQcU : Qc ⊆ U) (hQQc : Q ⊆ Qc)
    {C : ℝ} (hC : 0 ≤ C)
    (hpow : Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict Qc))
    (hpowBound : (∫ z, ‖G z‖ ^ p.val ∂volume.restrict Qc) ≤ C) :
    MemLp G p.q (volume.restrict Q) ∧
      (eLpNorm G p.q (volume.restrict Q)).toReal ≤ C ^ p.val⁻¹ := by
  let μc : Measure (PParabolic.Space n × ℝ) := volume.restrict Qc
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  have hsm : AEStronglyMeasurable G μc :=
    hG.1.mono_measure (Measure.restrict_mono hQcU le_rfl)
  have hpowOne : MemLp (fun z => ‖G z‖ ^ p.val) 1 μc :=
    memLp_one_iff_integrable.mpr (by simpa [μc] using hpow)
  have hp0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hpt : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  have hpowq : MemLp (fun z => ‖G z‖ ^ p.q.toReal) (p.q / p.q) μc := by
    simpa only [PParabolic.Exponent.q_toReal, ENNReal.div_self hp0 hpt] using hpowOne
  have hmemc : MemLp G p.q μc := (memLp_norm_rpow_iff hsm hp0 hpt).mp hpowq
  have hmem : MemLp G p.q μ := by
    exact hmemc.mono_measure (Measure.restrict_mono hQQc le_rfl)
  have hlarge := PParabolic.Equation.Internal.eLpNorm_le_of_integral_norm_rpow_le p hmemc
    (B := C) (by simpa [μc] using hpowBound)
  have hrealc : (eLpNorm G p.q μc).toReal ≤ C ^ p.val⁻¹ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlarge
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg hC _)] using h
  have hreal : (eLpNorm G p.q μ).toReal ≤ C ^ p.val⁻¹ := by
    apply le_trans (ENNReal.toReal_mono hmemc.eLpNorm_ne_top
      (eLpNorm_mono_measure G (Measure.restrict_mono hQQc le_rfl)))
    exact hrealc
  exact ⟨hmem, hreal⟩

private theorem dd51_fixed_gradient_identity_product {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (u j))
    (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ j, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T, ‖u j y‖ ≤ M)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j))
    {K : Set (PParabolic.Space n)} {J : Set ℝ}
    (chi : PParabolic.Space n → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (hchiCompact : HasCompactSupport chi) (hchiSupport : tsupport chi ⊆ B)
    (hchiNonneg : ∀ x, 0 ≤ chi x) (hchiBound : ∀ x, ‖chi x‖ ≤ 1)
    (hchiOne : ∀ x ∈ K, chi x = 1)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta) (hetaSupport : tsupport eta ⊆ Ioo b T)
    (hetaNonneg : ∀ t, 0 ≤ eta t) (hetaBound : ∀ t, ‖eta t‖ ≤ 1)
    (hetaOne : ∀ t ∈ J, eta t = 1) :
    ∀ j k,
      (∫ z, (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest chi eta z) ^ 2 * inner ℝ
        (PParabolic.Equation.pFlux p (G j z) - PParabolic.Equation.pFlux p (G k z)) (G j z - G k z)
        ∂volume.restrict (PParabolic.spaceTimeCylinder B b T)) =
      (∫ z, PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest chi eta z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest chi eta) z *
        (u j z - u k z) ^ 2 ∂volume.restrict (PParabolic.spaceTimeCylinder B b T)) -
      2 * (∫ z, PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest chi eta z * (u j z-u k z) *
        inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (G k z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest chi eta) z)
        ∂volume.restrict (PParabolic.spaceTimeCylinder B b T)) := by
  have henergy : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u j) (G j) := by
    intro j
    exact (hG j).2 B hB b T hbt hcompact hsubset
  have hfixed := PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_fixed_gradient_difference_identity hn p hU hB hBb hbt
    hcompact hsubset u hu M hM hbounded G hG chi hchi hchiCompact hchiSupport
    hchiNonneg hchiBound hchiOne eta heta hetaCompact hetaSupport
    hetaNonneg hetaBound hetaOne
  have hterms := dd51_fixed_cutoff_terms_integrable p hBb hbt u M hM hbounded
    G henergy chi hchi hchiCompact eta heta hetaCompact hchiBound hetaBound
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T = volume.restrict (PParabolic.spaceTimeCylinder B b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  intro j k
  have hAi := (hterms j k).1
  have hBi := (hterms j k).2.1
  have hCi := (hterms j k).2.2
  let fA : PParabolic.Space n × ℝ → ℝ := fun z => eta z.2 ^ 2 * chi z.1 ^ 2 *
    inner ℝ (PParabolic.Equation.pFlux p (G j z) - PParabolic.Equation.pFlux p (G k z)) (G j z-G k z)
  let fB : PParabolic.Space n × ℝ → ℝ := fun z => deriv eta z.2 * eta z.2 * chi z.1 ^ 2 *
    (u j z-u k z)^2
  let fC : PParabolic.Space n × ℝ → ℝ := fun z => eta z.2 ^ 2 * chi z.1 * (u j z-u k z) *
    inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (G k z)) (PParabolic.FunctionSpaces.smoothSpatialGradient chi z.1)
  have hAprod := dd51_iterated_integral_eq_cylinder B b T fA (by simpa [fA] using hAi)
  have hBprod := dd51_iterated_integral_eq_cylinder B b T fB (by simpa [fB] using hBi)
  have hCprod := dd51_iterated_integral_eq_cylinder B b T fC (by simpa [fC] using hCi)
  have hiter : (∫ t, ∫ x, fA (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure B
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (∫ t, ∫ x, fB (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure B
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) -
      2 * (∫ t, ∫ x, fC (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure B
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa [fA, fB, fC] using hfixed j k
  rw [hAprod, hBprod, hCprod] at hiter
  have hAeq : (∫ z, (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest chi eta z) ^ 2 * inner ℝ
      (PParabolic.Equation.pFlux p (G j z) - PParabolic.Equation.pFlux p (G k z)) (G j z - G k z)
      ∂volume.restrict (PParabolic.spaceTimeCylinder B b T)) =
      (∫ z, eta z.2 ^ 2 * chi z.1 ^ 2 *
        inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (G k z)) (G j z-G k z)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    rw [hmeasure]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by simp [PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest, mul_pow, mul_comm]
  have hBeq : (∫ z, PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest chi eta z *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest chi eta) z * (u j z-u k z)^2
      ∂volume.restrict (PParabolic.spaceTimeCylinder B b T)) =
      (∫ z, deriv eta z.2 * eta z.2 * chi z.1 ^ 2 * (u j z-u k z)^2
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    rw [hmeasure]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest,
        PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hchi.of_le (by norm_num))
          (heta.of_le (by norm_num))]
      ring
  have hCeq : (∫ z, PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest chi eta z * (u j z-u k z) *
      inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (G k z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest chi eta) z)
      ∂volume.restrict (PParabolic.spaceTimeCylinder B b T)) =
      (∫ z, eta z.2 ^ 2 * chi z.1 * (u j z-u k z) *
        inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (G k z))
          (PParabolic.FunctionSpaces.smoothSpatialGradient chi z.1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T) := by
    rw [hmeasure]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest,
        PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hchi.of_le (by norm_num))
          (heta.of_le (by norm_num)), inner_smul_right]
      ring
  calc
    _ = _ := hAeq
    _ = _ := hiter
    _ = _ := by rw [← hBeq, ← hCeq]

/-- Assuming `hu`, `hbound`, and `huniform` give a locally uniformly convergent
sequence of bounded weak solutions, there is a coherent gradient family and one
separable cutoff on each compact cylinder. The estimates include cutoff-error
limits, monotonicity and weighted Hölder bounds, and strong local `Lᵖ` Cauchy
convergence. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_gradient_cauchy_source_data {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) (hM : 0 ≤ M)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (u j))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict U, ‖u j z‖ ≤ M)
    (v : PParabolic.Space n × ℝ → ℝ)
    (huniform : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn u v atTop K)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (hKB : K ⊆ B)
    {J : Set ℝ} (hJ : IsCompact J) (hJT : J ⊆ Ioo b T) :
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j) ∧
        PParabolic.IsWeakSupersolutionWith p U (u j) (G j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u j) (G j)) ∧
      ∃ C : ℝ,
        (0 ≤ C ∧ ∀ j,
          Integrable (fun z => ‖G j z‖ ^ p.val)
            (volume.restrict (closure (PParabolic.spaceTimeCylinder B b T))) ∧
          (∫ z in closure (PParabolic.spaceTimeCylinder B b T), ‖G j z‖ ^ p.val) ≤ C ∧
          Integrable (fun z => ‖PParabolic.Equation.pFlux p (G j z)‖ ^ (p.val / (p.val - 1)))
            (volume.restrict (closure (PParabolic.spaceTimeCylinder B b T))) ∧
          (∫ z in closure (PParabolic.spaceTimeCylinder B b T),
            ‖PParabolic.Equation.pFlux p (G j z)‖ ^ (p.val / (p.val - 1))) ≤ C) ∧
        ∃ chi : PParabolic.Space n → ℝ,
          ∃ hchi : ContDiff ℝ (⊤ : ℕ∞) chi,
            ∃ hchiCompact : HasCompactSupport chi,
              ∃ hchiSupport : tsupport chi ⊆ B,
                (∀ x, 0 ≤ chi x) ∧
                (∀ x, ‖chi x‖ ≤ 1) ∧
                (∀ x ∈ K, chi x = 1) ∧
      ∃ eta : ℝ → ℝ,
        ∃ heta : ContDiff ℝ (⊤ : ℕ∞) eta,
          ∃ hetaCompact : HasCompactSupport eta,
            ∃ hetaSupport : tsupport eta ⊆ Ioo b T,
              (∀ t, 0 ≤ eta t) ∧
              (∀ t, ‖eta t‖ ≤ 1) ∧
              (∀ t ∈ J, eta t = 1) ∧
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder B b T
    let KQ : Set (PParabolic.Space n × ℝ) := K ×ˢ J
    let η : PParabolic.Analysis.smoothTestSubmodule Q :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.compactTensorTest chi hchi hchiCompact hchiSupport eta heta hetaCompact hetaSupport
    let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun _ => 0
    Tendsto (fun kl : ℕ × ℕ =>
      ∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
        (u kl.1 z - u kl.2 z) ^ 2 ∂volume.restrict Q)
      (atTop ×ˢ atTop) (𝓝 0) ∧
    Tendsto (fun kl : ℕ × ℕ => -2 * ∫ z,
      η.val z * (u kl.1 z - u kl.2 z) *
        inner ℝ (PParabolic.Equation.pFlux p (a z + G kl.1 z) - PParabolic.Equation.pFlux p (a z + G kl.2 z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂volume.restrict Q)
      (atTop ×ˢ atTop) (𝓝 0) ∧
    Tendsto (fun kl : ℕ × ℕ =>
      (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
        (u kl.1 z - u kl.2 z) ^ 2 ∂volume.restrict Q) -
      2 * ∫ z, η.val z * (u kl.1 z - u kl.2 z) *
        inner ℝ (PParabolic.Equation.pFlux p (a z + G kl.1 z) - PParabolic.Equation.pFlux p (a z + G kl.2 z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂volume.restrict Q)
      (atTop ×ˢ atTop) (𝓝 0) ∧
    (∀ kl : ℕ × ℕ, ∀ z : PParabolic.Space n × ℝ,
      0 ≤ inner ℝ (PParabolic.Equation.pFlux p (a z + G kl.1 z) - PParabolic.Equation.pFlux p (a z + G kl.2 z))
        (G kl.1 z - G kl.2 z)) ∧
    (∀ kl : ℕ × ℕ,
      0 ≤ ∫ z, η.val z ^ (2 : ℝ) *
        inner ℝ (PParabolic.Equation.pFlux p (a z + G kl.1 z) - PParabolic.Equation.pFlux p (a z + G kl.2 z))
          (G kl.1 z - G kl.2 z) ∂volume.restrict Q) ∧
    (∀ᶠ kl : ℕ × ℕ in atTop ×ˢ atTop,
      0 ≤ (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
        (u kl.1 z - u kl.2 z) ^ 2 ∂volume.restrict Q) -
      2 * ∫ z, η.val z * (u kl.1 z - u kl.2 z) *
        inner ℝ (PParabolic.Equation.pFlux p (a z + G kl.1 z) - PParabolic.Equation.pFlux p (a z + G kl.2 z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂volume.restrict Q) ∧
    Tendsto (fun kl : ℕ × ℕ =>
      ∫ z, inner ℝ (PParabolic.Equation.pFlux p (a z + G kl.1 z) - PParabolic.Equation.pFlux p (a z + G kl.2 z))
        (G kl.1 z - G kl.2 z) ∂volume.restrict KQ)
      (atTop ×ˢ atTop) (𝓝 0) ∧
    (∀ kl : ℕ × ℕ, p.val < 2 →
      (∫ z, ‖G kl.1 z - G kl.2 z‖ ^ p.val ∂volume.restrict KQ) ≤
        (∫ z, ‖G kl.1 z - G kl.2 z‖ ^ (2 : ℝ) /
          (‖a z + G kl.1 z‖ + ‖a z + G kl.2 z‖) ^ (2-p.val)
          ∂volume.restrict KQ) ^ (p.val/2) *
        (∫ z, (‖a z + G kl.1 z‖ + ‖a z + G kl.2 z‖) ^ p.val
          ∂volume.restrict KQ) ^ ((2-p.val)/2)) ∧
    (∀ kl : ℕ × ℕ, p.val < 2 →
      (p.val - 1) * (2 : ℝ) ^ ((p.val-2)/2) *
        ∫ z, ‖G kl.1 z - G kl.2 z‖ ^ (2 : ℝ) /
          (‖a z + G kl.1 z‖ + ‖a z + G kl.2 z‖) ^ (2-p.val)
          ∂volume.restrict KQ ≤
        ∫ z, inner ℝ (PParabolic.Equation.pFlux p (a z + G kl.1 z) - PParabolic.Equation.pFlux p (a z + G kl.2 z))
          (G kl.1 z - G kl.2 z) ∂volume.restrict KQ) ∧
    (∀ kl : ℕ × ℕ, 2 ≤ p.val →
      (2 : ℝ) ^ (2-p.val) / (p.val-1) *
        ∫ z, ‖G kl.1 z - G kl.2 z‖ ^ p.val ∂volume.restrict KQ ≤
        ∫ z, inner ℝ (PParabolic.Equation.pFlux p (a z + G kl.1 z) - PParabolic.Equation.pFlux p (a z + G kl.2 z))
          (G kl.1 z - G kl.2 z) ∂volume.restrict KQ) ∧
    Tendsto (fun kl : ℕ × ℕ =>
      (eLpNorm (fun z => G kl.1 z - G kl.2 z) p.q
        (volume.restrict KQ)).toReal) (atTop ×ˢ atTop) (𝓝 0) ∧
    (∀ k l, MemLp (fun z => ‖a z + G k z‖ + ‖a z + G l z‖) p.q
      (volume.restrict Q)) ∧
    ∃ Wbound : ℝ, ∀ k l,
      (eLpNorm (fun z => ‖a z + G k z‖ + ‖a z + G l z‖) p.q
        (volume.restrict Q)).toReal ≤ Wbound := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder B b T
  let Qc : Set (PParabolic.Space n × ℝ) := closure Q
  have hQU : Q ⊆ U := subset_closure.trans hsubset
  have hQQc : Q ⊆ Qc := subset_closure
  have hsource := PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_fixed_source_gradient_family hn p hU M hM u hu hbound
    hB hBb hbt hcompact hsubset
  obtain ⟨G, hRest⟩ := hsource
  obtain ⟨hfamily, hRest⟩ := hRest
  obtain ⟨C, hCspec⟩ := hRest
  obtain ⟨chi, hchi, hchiCompact, hchiSupport, hchiRange, hchiNear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hB hKB
  have hchiNonneg (x : PParabolic.Space n) : 0 ≤ chi x := (hchiRange x).1
  have hchiBound (x : PParabolic.Space n) : ‖chi x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [(hchiRange x).1, (hchiRange x).2]
  have hchiOne (x : PParabolic.Space n) (hx : x ∈ K) : chi x = 1 := by
    exact hchiNear.self_of_nhdsSet x hx
  obtain ⟨eta, heta, hetaCompact, hetaSupport, hetaRange, hetaNear⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hJ isOpen_Ioo hJT
  have hetaNonneg (t : ℝ) : 0 ≤ eta t := (hetaRange t).1
  have hetaBound (t : ℝ) : ‖eta t‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [(hetaRange t).1, (hetaRange t).2]
  have hetaOne (t : ℝ) (ht : t ∈ J) : eta t = 1 := by
    exact hetaNear.self_of_nhdsSet t ht
  let η : PParabolic.Analysis.smoothTestSubmodule Q :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.compactTensorTest chi hchi hchiCompact hchiSupport eta heta hetaCompact hetaSupport
  let KQ : Set (PParabolic.Space n × ℝ) := K ×ˢ J
  have hKQcompact : IsCompact KQ := hK.prod hJ
  have hKQsubset : KQ ⊆ Q := by
    intro z hz
    change z.1 ∈ B ∧ z.2 ∈ Ioo b T
    exact ⟨hKB hz.1, hJT hz.2⟩
  have hηK : ∀ z ∈ KQ, η.val z = 1 := by
    intro z hz
    change PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest chi eta z = 1
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest, hchiOne z.1 hz.1, hetaOne z.2 hz.2]
  have hvals := PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_values_local_convergence p hU M hM u v hu hbound huniform
    Qc hcompact hsubset
  have hμ : volume.restrict Q ≤ volume.restrict Qc :=
    Measure.restrict_mono hQQc le_rfl
  have hvQ : MemLp v p.q (volume.restrict Q) := hvals.2.1.mono_measure hμ
  have hv₂Q : MemLp v 2 (volume.restrict Q) := hvals.2.2.1.mono_measure hμ
  have huvQ : ∀ j, MemLp (u j) p.q (volume.restrict Q) :=
    fun j => (hvals.1 j).1.mono_measure hμ
  have huv₂Q : ∀ j, MemLp (u j) 2 (volume.restrict Q) :=
    fun j => (hvals.1 j).2.mono_measure hμ
  have hLpQ : Tendsto (fun j => eLpNorm (fun z => u j z-v z) p.q
      (volume.restrict Q)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hvals.2.2.2.1 (fun _ => zero_le)
    intro j
    exact eLpNorm_mono_measure _ hμ
  have hL₂Q : Tendsto (fun j => eLpNorm (fun z => u j z-v z) 2
      (volume.restrict Q)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hvals.2.2.2.2 (fun _ => zero_le)
    intro j
    exact eLpNorm_mono_measure _ hμ
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T = volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have hboundCylinder : ∀ j, ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T, ‖u j z‖ ≤ M := by
    intro j
    rw [hmeasure]
    exact (hbound j).filter_mono
      (ae_mono (Measure.restrict_mono hQU le_rfl))
  have hcoherent : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j) :=
    fun j => (hfamily j).1
  have henergy : ∀ j, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (u j) (G j) := by
    intro j
    exact PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_raw_energy_restrict p hQU (hu j).1.1 (hcoherent j)
  have hgrad : ∀ j, MemLp (G j) p.q (volume.restrict Q) := by
    intro j
    exact (PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_source_gradient_memLp_and_bound p (hcoherent j) hsubset
      hQQc hCspec.1 (hCspec.2 j).1 (hCspec.2 j).2.1).1
  have hgradBound : ∀ j,
      ‖(hgrad j).toLp (G j)‖ ≤ C ^ p.val⁻¹ := by
    intro j
    rw [Lp.norm_toLp]
    exact (PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_source_gradient_memLp_and_bound p (hcoherent j) hsubset
      hQQc hCspec.1 (hCspec.2 j).1 (hCspec.2 j).2.1).2
  let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun _ => 0
  have hidentityProduct := Wiener.Resolutivity.Argument.dd51_fixed_gradient_identity_product hn p hU hB hBb
    hbt hcompact hsubset u hu M hM hboundCylinder G hcoherent
    chi hchi hchiCompact hchiSupport hchiNonneg hchiBound hchiOne
    eta heta hetaCompact hetaSupport hetaNonneg hetaBound hetaOne
  have hidentity : ∀ᶠ kl : ℕ × ℕ in atTop ×ˢ atTop,
      (∫ z, η.val z ^ 2 * inner ℝ
        (PParabolic.Equation.pFlux p (a z + G kl.1 z) - PParabolic.Equation.pFlux p (a z + G kl.2 z))
        (G kl.1 z-G kl.2 z) ∂volume.restrict Q) =
      (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
        (u kl.1 z-u kl.2 z)^2 ∂volume.restrict Q) -
      2 * ∫ z, η.val z * (u kl.1 z-u kl.2 z) *
        inner ℝ (PParabolic.Equation.pFlux p (a z + G kl.1 z)-PParabolic.Equation.pFlux p (a z + G kl.2 z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∂volume.restrict Q := by
    filter_upwards [] with kl
    have h := hidentityProduct kl.1 kl.2
    simpa [η, PParabolic.Equation.Internal.LocalEnergy.Weak.compactTensorTest, a, zero_add] using h
  have hQopen : IsOpen Q := by
    change IsOpen (B ×ˢ Ioo b T)
    exact hB.prod isOpen_Ioo
  have hcore := PParabolic.Regularity.Internal.Resolutivity.Argument.dd51_gradient_cauchy_fixed_cutoff_core hn p hQopen
    (Set.Subset.rfl : Q ⊆ Q) hKQcompact hKQsubset
    a v u G MemLp.zero hvQ hv₂Q huvQ huv₂Q
    hgrad (C ^ p.val⁻¹) hgradBound hLpQ hL₂Q henergy η hηK hidentity
  refine ⟨G, ?_⟩
  refine ⟨hfamily, ?_⟩
  refine ⟨C, ?_⟩
  refine ⟨hCspec, ?_⟩
  refine ⟨chi, ?_⟩
  refine ⟨hchi, ?_⟩
  refine ⟨hchiCompact, ?_⟩
  refine ⟨hchiSupport, ?_⟩
  refine ⟨hchiNonneg, ?_⟩
  refine ⟨hchiBound, ?_⟩
  refine ⟨hchiOne, ?_⟩
  refine ⟨eta, ?_⟩
  refine ⟨heta, ?_⟩
  refine ⟨hetaCompact, ?_⟩
  refine ⟨hetaSupport, ?_⟩
  refine ⟨hetaNonneg, ?_⟩
  refine ⟨hetaBound, ?_⟩
  refine ⟨hetaOne, ?_⟩
  exact hcore

end Wiener.Resolutivity.Argument
