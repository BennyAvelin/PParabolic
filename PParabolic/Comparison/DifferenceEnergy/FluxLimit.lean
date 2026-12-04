/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.GradientLimit
public import PParabolic.Comparison.DifferenceEnergy.VectorSections
public import PParabolic.Comparison.DifferenceEnergy.SectionProfiles
public import PParabolic.Equation.Weak.Testing.FluxAverages
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The ORIGINAL averaged mixed flux converges against the ACTUAL moving
nonlinear gradient. All profile memberships and strong limits are constructed
from original energies and bounded difference, never supplied as premises. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_power_flux_limit {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ M)
    (ell : ℝ) (hell : 2 ≤ ell) (eta : ℝ → ℝ) (heta : Continuous eta)
    (hc : HasCompactSupport eta) (hetaS : tsupport eta ⊆ Ioo b T)
    {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun k => ∫ t, ∫ x in D,
      inner ℝ (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T (s k) Gu Gv (x,t))
        (PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T (s k) ell eta (fun y => v y-u y) (fun y => Gv y-Gu y) (x,t)))
      atTop (𝓝 (∫ t, ∫ x in D,
        inner ℝ ((univ ×ˢ Ioo b T).indicator (fun y => PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (x,t))
          (PParabolic.Comparison.Internal.Necessity.sourcePowerTestGradient b T ell eta (fun y => v y-u y) (fun y => Gv y-Gu y) (x,t)))) := by
  let μ := volume.restrict D
  let w := fun y => v y-u y
  let g := fun y => Gv y-Gu y
  let flux := fun y => PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)
  have hflux : MemLp flux p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp)
  obtain ⟨F,hF,hFsec⟩ := PParabolic.Comparison.Internal.exists_source_global_Lp_profile p.dual D b T flux hflux
  have hf := PParabolic.Comparison.Internal.memLp_zero_time_extension D b T p.dual.q flux hflux
  obtain ⟨M,hM⟩ := hbounded
  have hgrad := PParabolic.Comparison.Internal.Necessity.moving_power_gradient_limit p D b T w g (hv.value_memLp.sub hu.value_memLp)
    (hv.gradient_memLp.sub hu.gradient_memLp) M hM ell hell eta heta hc hs hst
  have hex (k : ℕ) := PParabolic.Comparison.Internal.exists_supported_global_Lp_profile p D b T
    (PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T (s k) ell eta w g) (hgrad.1 k) (by
      intro x t ht
      have he : eta t = 0 := image_eq_zero_of_notMem_tsupport (fun hx => ht (hetaS hx))
      simp only [PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient,he,mul_zero,zero_mul,zero_smul])
  choose Ws hWs hWssec using hex
  obtain ⟨W,hW,hWsec⟩ := PParabolic.Comparison.Internal.exists_supported_global_Lp_profile p D b T
    (PParabolic.Comparison.Internal.Necessity.sourcePowerTestGradient b T ell eta w g) hgrad.2.1 (by
      intro x t ht
      exact indicator_of_notMem (show (x,t) ∉ univ ×ˢ Ioo b T from fun hx => ht hx.2) _)
  have hwt := PParabolic.Comparison.Internal.tendsto_profile_classes_of_raw μ p hgrad.1 hgrad.2.1 hWs hW hWssec hWsec hgrad.2.2
  have hlim := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.tendsto_integral_movingTimeAverage_flux_pairing p hF hWs hW hwt hs hst
  have hFavg (k : ℕ) (t : ℝ) :
      ((PParabolic.Analysis.Internal.movingTimeAverage (s k) F t : Lp (PParabolic.HilbertVec n) p.dual.q μ) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
        fun x => PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T (s k) Gu Gv (x,t) := by
    have hsec := PParabolic.Existence.Internal.movingTimeAverage_Lp_sections_sigmaFinite p.dual hf hF hFsec (s k) t
    apply hsec.trans
    filter_upwards [PParabolic.Comparison.Internal.vector_average_coordinate_sections μ p.dual hf (s k) t] with x hx
    apply PiLp.ext
    intro i
    rw [hx i]
    change PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun r => ((univ ×ˢ Ioo b T).indicator flux (x,r)) i) t =
      PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
        (fun y => (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) i) (x,r)) t
    apply congrArg (fun f : ℝ → ℝ => PParabolic.Analysis.Internal.movingTimeAverage (s k) f t)
    funext r
    change ((univ ×ˢ Ioo b T).indicator flux (x,r)) i =
      (univ ×ˢ Ioo b T).indicator (fun y => (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) i) (x,r)
    by_cases hr : (x,r) ∈ univ ×ˢ Ioo b T
    · rw [indicator_of_mem hr,indicator_of_mem hr]
    · rw [indicator_of_notMem hr,indicator_of_notMem hr]
      rfl
  have hseq (k : ℕ) : (∫ t, ∫ x, inner ℝ (PParabolic.Analysis.Internal.movingTimeAverage (s k) F t x) (Ws k t x) ∂μ) =
      ∫ t, ∫ x in D, inner ℝ (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T (s k) Gu Gv (x,t))
        (PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T (s k) ell eta w g (x,t)) := by
    apply integral_congr_ae
    filter_upwards [hWssec k] with t ht
    apply integral_congr_ae
    filter_upwards [hFavg k t,ht] with x hx htx
    rw [hx,htx]
  have hzero : (∫ t, ∫ x, inner ℝ (F t x) (W t x) ∂μ) =
      ∫ t, ∫ x in D, inner ℝ ((univ ×ˢ Ioo b T).indicator flux (x,t))
        (PParabolic.Comparison.Internal.Necessity.sourcePowerTestGradient b T ell eta w g (x,t)) := by
    apply integral_congr_ae
    filter_upwards [hFsec,hWsec] with t ht hwt0
    apply integral_congr_ae
    filter_upwards [ht,hwt0] with x hx hwx
    rw [hx,hwx]
  dsimp only [μ] at hseq hzero
  have ht := hlim.congr' (Eventually.of_forall hseq)
  rw [hzero] at ht
  exact ht
end Wiener.Necessity
