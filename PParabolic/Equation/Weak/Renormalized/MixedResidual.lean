/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.AveragedResidual.Quotient
public import PParabolic.Equation.Weak.Density.Nonnegative
import PParabolic.Analysis.EnergyDiagonal
import Mathlib.MeasureTheory.Function.Holder
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Extension of the actual forward residual by nonnegative mixed norm density.
The source-facing nonlinear construction is developed in subsequent modules. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Renormalized

/-- Strong convergence in a genuine conjugate Lp class gives convergence of
the scalar pairing with a fixed coefficient. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] [r.HolderConjugate s]
    {a f : α → ℝ} {fs : ι → α → ℝ}
    (ha : MemLp a r μ) (hf : MemLp f s μ) (hfs : ∀ j, MemLp (fs j) s μ)
    (ht : Tendsto (fun j => eLpNorm (fun x => fs j x - f x) s μ) l (𝓝 0)) :
    Tendsto (fun j => ∫ x, a x * fs j x ∂μ) l (𝓝 (∫ x, a x * f x ∂μ)) := by
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ r s
  have htLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fs hfs f hf).2 ht
  have heq (u : α → ℝ) (hu : MemLp u s μ) :
      P (ha.toLp a) (hu.toLp u) = ∫ x, a x * u x ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hu.coeFn_toLp] with x hax hux
    change ha.toLp a x * hu.toLp u x = _
    rw [hax, hux]
  have hP := (P (ha.toLp a)).continuous.tendsto (hf.toLp f) |>.comp htLp
  change Tendsto (fun j => P (ha.toLp a) ((hfs j).toLp (fs j))) l
    (𝓝 (P (ha.toLp a) (hf.toLp f))) at hP
  simpa only [heq] using hP

/-- A literal mixed-norm spatial distribution test is admissible for a
residual continuous in value L2 and physical spatial-gradient Lp. The smooth
approximants, their positivity, and both strong limits are constructed here. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.mixed_residual_nonpos {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a c : ℝ} (hD : IsOpen D)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKΩ : K ⊆ PParabolic.spaceTimeCylinder D a c)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsupport : Function.support f ⊆ K)
    (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g)
    (A : PParabolic.Space n × ℝ → ℝ) (F : Fin n → PParabolic.Space n × ℝ → ℝ)
    (hA : MemLp A 2 ((volume.restrict D).prod volume))
    (hF : ∀ i, MemLp (F i) p.dual.q ((volume.restrict D).prod volume))
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c), (∀ y, 0 ≤ φ.val y) →
      (∫ y, A y * φ.val y + ∑ i, F i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i
        ∂(volume.restrict D).prod volume) ≤ 0) :
    Integrable (fun y => A y * f y) ((volume.restrict D).prod volume) ∧
    (∀ i, Integrable (fun y => F i y * g y i) ((volume.restrict D).prod volume)) ∧
    (∫ y, A y * f y + ∑ i, F i y * g y i
      ∂(volume.restrict D).prod volume) ≤ 0 := by
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  have hμ : μ ≤ (volume : Measure (PParabolic.Space n × ℝ)) := by
    change (volume.restrict D).prod volume ≤ volume.prod volume
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hfr : MemLp f 2 μ := hf.mono_measure hμ
  have hgr : MemLp g p.q μ := hg.mono_measure hμ
  have hAi : Integrable (fun y => A y * f y) μ := hA.integrable_mul hfr
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hFi (i : Fin n) : Integrable (fun y => F i y * g y i) μ :=
    (hF i).integrable_mul (hgr.eval_piLp i)
  obtain ⟨ψ, hψ, hsψ, hval, hgrad⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.nonnegativeSpatialL2LpDensity_of_ae_nonneg p (PParabolic.spaceTimeCylinder D a c) K f g
      (hD.prod isOpen_Ioo) hK hKΩ hsupport hf hg hf0 hweak
  have hψm (j : ℕ) : MemLp (ψ j) 2 μ :=
    ((hψ j).1.continuous.memLp_of_hasCompactSupport (hψ j).2.1).mono_measure hμ
  have hdψm (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j)) p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (hψ j).1 (hψ j).2.1 p.q volume).mono_measure hμ
  have hvalt : Tendsto (fun j => eLpNorm (fun y => ψ j y - f y) 2 μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hval
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
  have hgradt (i : Fin n) : Tendsto (fun j => eLpNorm
      (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i - g y i) p.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad
      (fun _ => zero_le)
    intro j
    have hm := ((hdψm j).eval_piLp i).aestronglyMeasurable
    apply (eLpNorm_mono_ae (hm.sub (hgr.eval_piLp i).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)).trans
      (eLpNorm_mono_measure _ hμ)
    exact PiLp.norm_apply_le (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y - g y) i
  have hAt := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hA hfr hψm hvalt
  have hFt (i : Fin n) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed (hF i) (hgr.eval_piLp i)
    (fun j => (hdψm j).eval_piLp i) (hgradt i)
  have hsum := hAt.add (tendsto_finsetSum Finset.univ (fun i _ => hFt i))
  have heq (j : ℕ) :
      (∫ y, A y * ψ j y + ∑ i, F i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i ∂μ) =
      (∫ y, A y * ψ j y ∂μ) + ∑ i, ∫ y, F i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i ∂μ := by
    have hAj : Integrable (fun y => A y * ψ j y) μ := hA.integrable_mul (hψm j)
    have hFj (i : Fin n) : Integrable
        (fun y => F i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ j) y i) μ :=
      (hF i).integrable_mul ((hdψm j).eval_piLp i)
    rw [integral_add hAj (integrable_finsetSum Finset.univ (fun i _ => hFj i)),
      integral_finsetSum Finset.univ (fun i _ => hFj i)]
  refine ⟨hAi, hFi, ?_⟩
  rw [integral_add hAi (integrable_finsetSum Finset.univ (fun i _ => hFi i)),
    integral_finsetSum Finset.univ (fun i _ => hFi i)]
  apply le_of_tendsto hsum
  filter_upwards [hsψ] with j hj
  rw [← heq]
  exact hres ⟨ψ j, (hψ j).1, (hψ j).2.1, hj⟩ (hψ j).2.2

/-- The literal bounded local weak subsolution produces its mixed residual
internally. This is the admissibility step; the nonlinear construction must
still produce the compact test and its spatial distribution gradient. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.local_source_mixed_residual_nonpos {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T a c h : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) (hba : b < a) (hac : a < c) (hcT : c < T)
    (hh : 0 < h) (B : ℝ)
    (hB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, ‖V y‖ ≤ B)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKΩ : K ⊆ PParabolic.spaceTimeCylinder U a (c-h))
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hsupport : Function.support f ⊆ K)
    (hf : MemLp f 2 volume) (hg : MemLp g p.q volume)
    (hf0 : ∀ᵐ y ∂volume, 0 ≤ f y)
    (hweak : PParabolic.Equation.Internal.LocalEnergy.Weak.Density.HasSpatialDistributionGradient f g) :
    let μ := (volume.restrict U).prod (volume : Measure ℝ)
    let v := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c V
    let F := fun i : Fin n => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a c
      (fun y => PParabolic.Equation.pFlux p (G y) i)
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * f y) μ ∧
    (∀ i, Integrable (fun y =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2 * g y i) μ) ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h v y * f y + ∑ i,
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F i (y.1,t)) y.2 * g y i ∂μ) ≤ 0 := by
  obtain ⟨hA, hF⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.local_source_residual_memberships
    H U hU hcU hUD hba hac hcT hh B hB
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.mixed_residual_nonpos p hU K hK hKΩ f g hsupport hf hg hf0 hweak _ _ hA hF
    (fun φ hφ => (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.local_source_forwardDifferenceQuotient_inequality
      H U hU hcU hUD hba hac hcT hh φ hφ).2.2)

end Wiener.LocalEnergy.Weak.Renormalized
