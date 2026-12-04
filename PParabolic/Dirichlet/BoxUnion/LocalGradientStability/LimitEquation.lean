/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Regularity.Continuity.Argument.LocalIdentifyEquation
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.GradientCauchy
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

public section
noncomputable section
open MeasureTheory Filter Topology Set Wiener Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Argument

/-- The fixed source gradient inherits the literal homogeneous weak equation:
the original solution witness and the fixed coherent gradient are identified
through the source local-coherence theorem, on every relatively open test set. -/
private theorem dd51_selected_gradient_weak_equation_on_subdomain {n : ℕ}
    (p : PParabolic.Exponent) {U V : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hVU : V ⊆ U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict V) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V) = 0 := by
  obtain ⟨G₀, hG₀meas, hG₀energy, _hG₀pair, hG₀unique⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu.1
  obtain ⟨H, hHcoh, hHequation⟩ := hu.2
  have hHenergy : ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ),
      b < T → IsCompact (closure (PParabolic.spaceTimeCylinder D b T)) →
      closure (PParabolic.spaceTimeCylinder D b T) ⊆ U → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u H :=
    fun D hD b T hbT hcompact hsubset => hHcoh.2 D hD b T hbT hcompact hsubset
  have hGenergy : ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ),
      b < T → IsCompact (closure (PParabolic.spaceTimeCylinder D b T)) →
      closure (PParabolic.spaceTimeCylinder D b T) ⊆ U → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G :=
    fun D hD b T hbT hcompact hsubset => hG.2 D hD b T hbT hcompact hsubset
  have hHunique := hG₀unique H hHcoh.1 hHenergy
  have hGunique := hG₀unique G hG.1 hGenergy
  intro φ
  have hsV : tsupport φ.val ⊆ V := φ.property.2.2
  have hsU : tsupport φ.val ⊆ U := hsV.trans hVU
  have hHintegral :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z ∂volume.restrict U) = 0 := by
    exact hHequation ⟨φ.val, φ.property.1, φ.property.2.1, hsU⟩
  have hHcompare := hHunique.2 φ.val φ.property.1 φ.property.2.1 hsU
  have hGcompare := hGunique.2 φ.val φ.property.1 φ.property.2.1 hsU
  have hGintegralU :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U) = 0 := by
    calc
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U) =
          ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G₀ φ.val z ∂volume.restrict U :=
            hGcompare.2.2.symm
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z ∂volume.restrict U := hHcompare.2.2
      _ = 0 := hHintegral
  have hGintegrableU :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict U) := hGcompare.1
  have hGintegrableV :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict V) :=
    hGintegrableU.mono_measure (Measure.restrict_mono hVU le_rfl)
  have hVglobal :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hm => hz (hsV hm))
  have hUglobal :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
      (fun hm => hz (hVU (hsV hm)))
  refine ⟨hGintegrableV, ?_⟩
  calc
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume := hVglobal
    _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict U := hUglobal.symm
    _ = 0 := hGintegralU

/-- Completeness, distributional identification, flux convergence, and the
homogeneous equation on one compactly contained cylinder. The gradient family
is fixed throughout, and the limit is the given pointwise limit `v`. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_limit_equation_on_compact_cylinder {n : ℕ} (hn : 1 ≤ n)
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
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDc : IsCompact (closure D)) (hDB : closure D ⊆ B)
    {a c : ℝ} (hac : a < c) (hI : Icc a c ⊆ Ioo b T) :
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j) ∧
        PParabolic.IsWeakSupersolutionWith p U (u j) (G j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u j) (G j)) ∧
      Tendsto (fun kl : ℕ × ℕ =>
        (eLpNorm (fun z => G kl.1 z-G kl.2 z) p.q
          (volume.restrict (closure D ×ˢ Icc a c))).toReal)
        (atTop ×ˢ atTop) (𝓝 0) ∧
      (∀ j, MemLp (u j) p.q
        (volume.restrict (closure D ×ˢ Icc a c))) ∧
      MemLp v p.q (volume.restrict (closure D ×ˢ Icc a c)) ∧
      Tendsto (fun j => eLpNorm (fun z => u j z-v z) p.q
        (volume.restrict (closure D ×ˢ Icc a c))) atTop (𝓝 0) ∧
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        AEStronglyMeasurable H (volume.restrict (PParabolic.spaceTimeCylinder D a c)) ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder D a c) v H ∧
        (∀ K, IsCompact K → K ⊆ PParabolic.spaceTimeCylinder D a c →
          MemLp H p.q (volume.restrict K) ∧
          Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
            (volume.restrict K)) atTop (𝓝 0)) ∧
        (∀ K, IsCompact K → K ⊆ PParabolic.spaceTimeCylinder D a c →
          Tendsto (fun j => eLpNorm
            (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) p.dual.q
              (volume.restrict K)) atTop (𝓝 0)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val)
            (volume.restrict (tsupport φ.val)) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z
            ∂volume.restrict (PParabolic.spaceTimeCylinder D a c)) = 0) := by
  let S : Set (PParabolic.Space n) := closure D
  let I : Set ℝ := Icc a c
  let Q : Set (PParabolic.Space n × ℝ) := S ×ˢ I
  let O : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D a c
  have hQcompact : IsCompact Q := hDc.prod isCompact_Icc
  have hQeq : closure (PParabolic.spaceTimeCylinder D a c) = Q := by
    dsimp [Q, S, I]
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hac.ne]
  have hsmall : PParabolic.spaceTimeCylinder D a c ⊆ PParabolic.spaceTimeCylinder B b T := by
    intro z hz
    change z.1 ∈ B ∧ z.2 ∈ Ioo b T
    refine ⟨hDB (subset_closure hz.1), hI ?_⟩
    exact ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩
  have hQbase : Q ⊆ closure (PParabolic.spaceTimeCylinder B b T) := by
    rw [← hQeq]
    exact closure_mono hsmall
  have hQU : Q ⊆ U := hQbase.trans hsubset
  have hOQ : O ⊆ Q := by
    rw [← hQeq]
    exact subset_closure
  have hOU : O ⊆ U := hOQ.trans hQU
  have hOopen : IsOpen O := by
    dsimp [O]
    rw [PParabolic.spaceTimeCylinder]
    exact hD.prod isOpen_Ioo
  have hsource := PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_gradient_cauchy_source_data hn p hU M hM u hu hbound v huniform
    hB hBb hbt hcompact hsubset (K := S) hDc hDB (J := I) isCompact_Icc hI
  rcases hsource with
    ⟨G, hfamily, C, hCspec, _chi, _hchi, _hchiCompact, _hchiSupport,
      _hchiNonneg, _hchiBound, _hchiOne, _eta, _heta, _hetaCompact,
      _hetaSupport, _hetaNonneg, _hetaBound, _hetaOne, hcore⟩
  rcases hcore with ⟨_, _, _, _, _, _, _, _, _, _, hGCauchy, _, _⟩
  have hvalues := PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_values_local_convergence p hU M hM u v hu hbound huniform
    Q hQcompact hQU
  have hQmeasure : volume.restrict Q ≤ volume.restrict (closure (PParabolic.spaceTimeCylinder B b T)) :=
    Measure.restrict_mono hQbase le_rfl
  have hsourceGradient (j : ℕ) :=
    PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_source_gradient_memLp_and_bound p (hfamily j).1 hsubset hQbase
      hCspec.1 (hCspec.2 j).1 (hCspec.2 j).2.1
  have hgrad : ∀ j, MemLp (G j) p.q (volume.restrict Q) :=
    fun j => (hsourceGradient j).1
  have hgradBound : ∀ j, ‖(hgrad j).toLp (G j)‖ ≤ C ^ p.val⁻¹ := by
    intro j
    rw [Lp.norm_toLp]
    exact (hsourceGradient j).2
  have henergy : ∀ j, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (u j) (G j) := by
    intro j
    exact PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_raw_energy_restrict p hQU (hu j).1.1 (hfamily j).1
  have ha : MemLp (fun _ : PParabolic.Space n × ℝ => (0 : PParabolic.HilbertVec n)) p.q
      (volume.restrict Q) := MemLp.zero
  have hweakLocal : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ O →
      ∃ N : ℕ, ∀ k, N ≤ k → ∀ ψ : PParabolic.Analysis.smoothTestSubmodule O,
        tsupport ψ.val ⊆ K →
        Integrable (fun z => -u k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p ((fun _ => (0 : PParabolic.HilbertVec n)) z + G k z) -
            PParabolic.Equation.pFlux p ((fun _ => (0 : PParabolic.HilbertVec n)) z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict O) ∧
        Integrable (fun z => (0 : ℝ) * ψ.val z) (volume.restrict O) ∧
        (∫ z in O, -u k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p ((fun _ => (0 : PParabolic.HilbertVec n)) z + G k z) -
            PParabolic.Equation.pFlux p ((fun _ => (0 : PParabolic.HilbertVec n)) z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in O, (0 : ℝ) * ψ.val z) := by
    intro K hK hKO
    refine ⟨0, ?_⟩
    intro k _hk ψ _hψK
    have hsrc := Wiener.Resolutivity.Argument.dd51_selected_gradient_weak_equation_on_subdomain p hU hOU
      (u k) (hu k) (G k) (hfamily k).1 ψ
    have hfun :
        (fun z => -u k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p ((fun _ => (0 : PParabolic.HilbertVec n)) z + G k z) -
            PParabolic.Equation.pFlux p ((fun _ => (0 : PParabolic.HilbertVec n)) z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u k) (G k) ψ.val := by
      funext z
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.pFlux_zero]
    have hInt : Integrable
        (fun z => -u k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p ((fun _ => (0 : PParabolic.HilbertVec n)) z + G k z) -
            PParabolic.Equation.pFlux p ((fun _ => (0 : PParabolic.HilbertVec n)) z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict O) := by
      rw [hfun]
      exact hsrc.1
    have hEq :
        (∫ z in O, -u k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p ((fun _ => (0 : PParabolic.HilbertVec n)) z + G k z) -
            PParabolic.Equation.pFlux p ((fun _ => (0 : PParabolic.HilbertVec n)) z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0 := by
      calc
        _ = (∫ z in O, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (u k) (G k) ψ.val z) := by rw [hfun]
        _ = 0 := hsrc.2
    constructor
    · exact hInt
    constructor
    · simp
    · simpa using hEq
  let zeroFlux : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun _ => 0
  let zeroResidual : PParabolic.Space n × ℝ → ℝ := fun _ => 0
  have hvlp : Tendsto (fun j => eLpNorm (fun z => u j z-v z) p.q
      (volume.restrict Q)) atTop (𝓝 0) := hvalues.2.2.2.1
  have hvl₂ : Tendsto (fun j => eLpNorm (fun z => u j z-v z) 2
      (volume.restrict Q)) atTop (𝓝 0) := hvalues.2.2.2.2
  have hv : MemLp v p.q (volume.restrict Q) := hvalues.2.1
  have hv₂ : MemLp v 2 (volume.restrict Q) := hvalues.2.2.1
  have huv : ∀ j, MemLp (u j) p.q (volume.restrict Q) :=
    fun j => (hvalues.1 j).1
  have huv₂ : ∀ j, MemLp (u j) 2 (volume.restrict Q) :=
    fun j => (hvalues.1 j).2
  have hlocal := PParabolic.Regularity.Internal.Resolutivity.Argument.local_shifted_equation_limit_on_open
    hn p (Q := Q) (U := O) hOopen hOQ zeroFlux zeroResidual u G v henergy ha hv hv₂
    huv huv₂ hgrad (C ^ p.val⁻¹)
    (Real.rpow_nonneg hCspec.1 _) hgradBound hvlp hvl₂ hweakLocal
  rcases hlocal with ⟨H, hHmeas, hHenergy, hHgradient, _hfluxPairBound,
    _hcutoffLimits, _hWbound, hHflux, hHweak⟩
  have huq : ∀ j, MemLp (u j) p.q (volume.restrict Q) :=
    fun j => (hvalues.1 j).1
  have hvq : MemLp v p.q (volume.restrict Q) := hvalues.2.1
  refine ⟨G, hfamily, hGCauchy, huq, hvq, hvlp, H, hHmeas, hHenergy,
    hHgradient, ?_, ?_⟩
  · intro K hK hKO
    simpa [zeroFlux, PParabolic.Equation.Internal.pFlux_zero] using hHflux K hK hKO
  · intro φ
    have htest := hHweak φ
    let fw : PParabolic.Space n × ℝ → ℝ := fun z =>
      -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (zeroFlux z + H z) - PParabolic.Equation.pFlux p (zeroFlux z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
    have hweakfun : fw = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val := by
      funext z
      simp [fw, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, zeroFlux, PParabolic.Equation.Internal.pFlux_zero]
    have hIntDirect : Integrable fw (volume.restrict (tsupport φ.val)) := by
      simpa [fw, zeroFlux, PParabolic.Equation.Internal.pFlux_zero] using htest.1
    have hInt : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val)
        (volume.restrict (tsupport φ.val)) := by
      rw [← hweakfun]
      exact hIntDirect
    have hEqDirect : (∫ z in O, fw z) = 0 := by
      simpa [fw, zeroFlux, zeroResidual, PParabolic.Equation.Internal.pFlux_zero] using htest.2.2
    have hEq : (∫ z in O, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z) = 0 := by
      calc
        (∫ z in O, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z) = ∫ z in O, fw z := by
          rw [← hweakfun]
        _ = 0 := hEqDirect
    exact ⟨hInt, hEq⟩

/-- Weak gradients of the same limit agree on every overlap by the non-nested
energy-overlap uniqueness theorem. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_limit_gradient_overlap_unique {n : ℕ} (p : PParabolic.Exponent)
    {D E : Set (PParabolic.Space n)} (hD : IsOpen D) (hE : IsOpen E)
    {a b c d : ℝ} (u : PParabolic.Space n × ℝ → ℝ)
    (H K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hH : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u H) (hK : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E c d u K) :
    H =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (D ∩ E) (max a c) (min b d)] K :=
  (PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p hD hE u H K hH hK).1

end Wiener.Resolutivity.Argument
