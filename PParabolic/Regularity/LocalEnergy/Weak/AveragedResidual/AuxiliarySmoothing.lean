/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.CappedProfileTimeIdentity
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.MixedResidual
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Equation.Weak.Renormalized.MixedResidual
public import PParabolic.Existence.Rothe.Variational.LimitPassages.GoodTimes
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Strong convergence of the auxiliary backward smoothing of an energy
profile, with its physical gradient and the two residual pairings. -/
public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Testing

/-- The bounded cutoff profile and its physical gradient are recovered from
its auxiliary backward smoothing in the source Lp classes. Fixed residual and
flux pairings converge by the continuous Holder pairings. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.capped_profile_auxiliary_smoothing_pairings
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {H : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hDb : Bornology.IsBounded D)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T H G)
    (k : ℝ) (hk : 0 < k)
    (hHcap : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ H z ∧ H z ≤ k)
    (η : ℝ → ℝ) (hη : Continuous η)
    (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j)
    (hst : Tendsto s atTop (𝓝 0))
    (R : PParabolic.Space n × ℝ → ℝ)
    (hR : MemLp R p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF : MemLp F p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
    let Hs := fun j z => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T H (z.1,t)) z.2)
    let Gs := fun j z => PParabolic.HilbertVec.ofVec fun i =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j)
        (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => G y i) (z.1,t)) z.2
    (∀ j z, 0 ≤ Hs j z ∧ Hs j z ≤ k) ∧
    (∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ z ∂μ, Tendsto (fun j => Hs (σ j) z) atTop (𝓝 (H z))) ∧
    Tendsto (fun j => eLpNorm (fun z => η z.2*Hs j z-η z.2*H z) p.q μ)
        atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun z => Hs j z-H z) p.dual.q μ)
        atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun z => η z.2 • Gs j z-η z.2 • G z) p.q μ)
        atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ z, R z*(η z.2*Hs j z) ∂μ) atTop
      (𝓝 (∫ z, R z*(η z.2*H z) ∂μ)) ∧
    Tendsto (fun j => ∫ z, inner ℝ (F z) (η z.2 • Gs j z) ∂μ) atTop
      (𝓝 (∫ z, inner ℝ (F z) (η z.2 • G z) ∂μ)) := by
  dsimp only
  let μx : Measure (PParabolic.Space n) := volume.restrict D
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let μfull := μx.prod (volume : Measure ℝ)
  let ext (f : PParabolic.Space n × ℝ → ℝ) : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T f
  let B (j : ℕ) (f : PParabolic.Space n × ℝ → ℝ) : PParabolic.Space n × ℝ → ℝ := fun z =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j) (fun t => ext f (z.1,t)) z.2
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hμ : μ ≤ μfull := by
    change (volume.restrict D).prod (volume.restrict (Ioo b T)) ≤ μx.prod volume
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hExt (f : PParabolic.Space n × ℝ → ℝ) :
      ext f =ᵐ[μ] f := by
    have ht : ∀ᵐ z ∂μ, z.2 ∈ Ioo b T := by
      change ∀ᵐ z ∂(μx.prod (volume.restrict (Ioo b T))), z.2 ∈ Ioo b T
      exact (Measure.ae_prod_iff_ae_ae
        (measurableSet_Ioo.preimage measurable_snd)).2
        (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioo)
    filter_upwards [ht] with z hz
    exact Set.indicator_of_mem (s := univ ×ˢ Ioo b T) ⟨mem_univ _,hz⟩ f
  have hback : ∀ {f : PParabolic.Space n × ℝ → ℝ}, MemLp f p.q μ →
      Tendsto (fun j => eLpNorm (fun z => B j f z-f z) p.q μ) atTop (𝓝 0) := by
    intro f hf
    have hfext : MemLp (ext f) p.q μfull :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp f hf
    let ρ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,-z.2)
    have hρ : MeasurePreserving ρ μfull μfull := by
      have h := MeasureTheory.MeasurePreserving.prod
        (MeasureTheory.MeasurePreserving.id μx)
        (Measure.measurePreserving_neg (volume : Measure ℝ))
      change MeasurePreserving (fun z : PParabolic.Space n × ℝ => (z.1,-z.2)) μfull μfull at h
      exact h
    let fr : PParabolic.Space n × ℝ → ℝ := fun z => ext f (z.1,-z.2)
    have hfr : MemLp fr p.q μfull := by
      exact hfext.comp_measurePreserving hρ
    have hforward := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub
      μx p hfr hs hst
    have havg (j : ℕ) : MemLp (fun z : PParabolic.Space n × ℝ =>
        PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => fr (z.1,t)) z.2) p.q μfull :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage μx p hfr (hs j)
    let d (j : ℕ) (z : PParabolic.Space n × ℝ) : ℝ :=
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => fr (z.1,t)) z.2-fr z
    have hd (j : ℕ) : MemLp (d j) p.q μfull := (havg j).sub hfr
    have heq (j : ℕ) : eLpNorm (fun z => B j f z-ext f z) p.q μfull =
        eLpNorm (d j) p.q μfull := by
      have hpoint : (fun z => B j f z-ext f z) = d j ∘ ρ := by
        funext z
        change PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s j) (fun t => ext f (z.1,t)) z.2-ext f z =
          PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => fr (z.1,t)) (-z.2)-fr (z.1,-z.2)
        rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected]
        simp [fr]
      rw [hpoint]
      exact eLpNorm_comp_measurePreserving (hd j).aestronglyMeasurable hρ
    have hfull : Tendsto (fun j => eLpNorm (fun z => B j f z-ext f z)
        p.q μfull) atTop (𝓝 0) := by simpa only [heq] using hforward
    have hrestricted (j : ℕ) :
        eLpNorm (fun z => B j f z-f z) p.q μ ≤
          eLpNorm (fun z => B j f z-ext f z) p.q μfull := by
      have he : eLpNorm (fun z => B j f z-f z) p.q μ =
          eLpNorm (fun z => B j f z-ext f z) p.q μ := by
        apply eLpNorm_congr_ae
        filter_upwards [hExt f] with z hz
        rw [hz]
      rw [he]
      exact eLpNorm_mono_measure _ hμ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfull
      (fun _ => zero_le)
    exact fun j => hrestricted j
  have hval := hback hE.value_memLp
  have hgradCoord (i : Fin n) : Tendsto (fun j => eLpNorm
      (fun z => B j (fun y => G y i) z-(G z).ofLp i) p.q μ) atTop (𝓝 0) :=
    hback ((hE.gradient_memLp.eval_piLp i))
  have hgradMem (j : ℕ) : MemLp
      (fun z : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec fun i => B j (fun y => G y i) z)
      p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μx p
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hE.gradient_memLp.eval_piLp i))
      (hs j)).mono_measure hμ
  have hgrad : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.HilbertVec.ofVec (fun i => B j (fun y => G y i) z)-G z) p.q μ)
      atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
      (fun j => ((hgradMem j).sub hE.gradient_memLp).aestronglyMeasurable)
    intro i
    exact hgradCoord i
  have hηmeas : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => η z.2) μ :=
    (hη.comp continuous_snd).aestronglyMeasurable
  have hηmem : MemLp (fun z : PParabolic.Space n × ℝ => η z.2) ∞ μ := by
    apply memLp_top_of_bound hηmeas 1
    filter_upwards [] with z
    rw [Real.norm_eq_abs,abs_of_nonneg (hη01 z.2).1]
    exact (hη01 z.2).2
  let : ENNReal.HolderTriple ∞ p.dual.q p.dual.q :=
    (ENNReal.holderTriple_iff ∞ p.dual.q p.dual.q).2 (by simp)
  let : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  let Hs : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B j H z)
  let Gs : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z =>
    PParabolic.HilbertVec.ofVec fun i => B j (fun y => G y i) z
  have hHmem : MemLp H p.q μ := hE.value_memLp
  have hHs (j : ℕ) : MemLp (Hs j) p.q μ := by
    have hBmem : MemLp (B j H) p.q μ := by
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_spatial_backwardTimeAverage μx p
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp H hHmem) (hs j)).mono_measure hμ
    have hsm : AEStronglyMeasurable (Hs j) μ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hBmem.aestronglyMeasurable
    apply MemLp.of_bound hsm k
    filter_upwards [] with z
    change ‖min k (max (B j H z) 0)‖ ≤ k
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hk.le (le_max_right _ _))]
    exact min_le_left _ _
  have hHbound : ∀ᵐ z ∂μ, ‖H z‖ ≤ k := by
    filter_upwards [hHcap] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg hz.1]
    exact hz.2
  have hHsConv : Tendsto (fun j => eLpNorm (fun z => Hs j z-H z) p.q μ)
      atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hval (C := 1)
      (hf := fun j => ((hHs j).sub hHmem).aestronglyMeasurable)
    intro j
    filter_upwards [hHcap] with z hz
    have hLip := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).dist_le_mul
      (B j H z) (H z)
    have hfix : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (H z) = H z := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_left hz.1]
      exact min_eq_right hz.2
    have hLip' : |PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B j H z) -
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (H z)| ≤ |B j H z-H z| := by
      simpa only [Real.dist_eq,abs_sub_comm,one_mul,NNReal.coe_one] using hLip
    change |Hs j z-H z| ≤ 1*|B j H z-H z|
    change |PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B j H z)-H z| ≤
      1*|B j H z-H z|
    calc
      |PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B j H z)-H z| =
          |PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (B j H z)-
            PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (H z)| := by rw [hfix]
      _ ≤ 1*|B j H z-H z| := by simpa only [one_mul] using hLip'
  have hHsBound : ∀ j z, 0 ≤ Hs j z ∧ Hs j z ≤ k := by
    intro j z
    dsimp only [Hs,PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart]
    constructor
    · exact le_min hk.le (le_max_right _ _)
    · exact min_le_left _ _
  have hHabs : ∀ᵐ z ∂μ, |H z| ≤ k := by
    filter_upwards [hHcap] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2
  have hHsabs : ∀ j, ∀ᵐ z ∂μ, |Hs j z| ≤ k := by
    intro j
    filter_upwards [] with z
    rw [abs_of_nonneg (hHsBound j z).1]
    exact hHsBound j z |>.2
  have hHsDualConv := PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.tendsto_eLpNorm_capped_sub_dual p hE.value_memLp hHs
    hHabs hHsabs hHsConv
  have hLpt : Tendsto (fun j => (hHs j).toLp (Hs j)) atTop
      (𝓝 (hHmem.toLp H)) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Hs hHs H hHmem).2 hHsConv
  obtain ⟨σ,hσ,hAE⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hLpt).exists_seq_tendsto_ae
  have hHsRep : ∀ j, (hHs j).toLp (Hs j) =ᵐ[μ] Hs j := fun j => (hHs j).coeFn_toLp
  have hHRep : hHmem.toLp H =ᵐ[μ] H := hHmem.coeFn_toLp
  have hAEsmooth : ∀ᵐ z ∂μ, Tendsto (fun j => Hs (σ j) z) atTop (𝓝 (H z)) := by
    filter_upwards [hAE,hHRep,ae_all_iff.mpr (fun j => hHsRep (σ j))] with z hz hzH hzseq
    have hseq := hz.congr' (Eventually.of_forall fun j => hzseq j)
    simpa only [hzH] using hseq
  have hGshs (j : ℕ) : MemLp (Gs j) p.q μ := by
    simpa only [Gs] using hgradMem j
  have hGconv : Tendsto (fun j => eLpNorm (fun z => Gs j z-G z) p.q μ)
      atTop (𝓝 0) := by simpa only [Gs] using hgrad
  have hVmem (j : ℕ) : MemLp (fun z => η z.2*Hs j z) p.q μ :=
    hηmem.fun_mul (hHs j)
  have hVlim : MemLp (fun z => η z.2*H z) p.q μ :=
    hηmem.fun_mul hHmem
  have hVconv : Tendsto (fun j => eLpNorm
      (fun z => η z.2*Hs j z-η z.2*H z) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hHsConv (C := 1)
      (hf := fun j => ((hVmem j).sub hVlim).aestronglyMeasurable)
    intro j
    filter_upwards [] with z
    have hmul : η z.2*Hs j z-η z.2*H z = η z.2*(Hs j z-H z) := by ring
    rw [Pi.sub_apply, hmul, norm_mul, Real.norm_eq_abs]
    simpa only [NNReal.coe_one,one_mul] using
      (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hη01 z.2).1],
        (hη01 z.2).2⟩) (norm_nonneg (Hs j z-H z)))
  have hWmem (j : ℕ) : MemLp (fun z => η z.2 • Gs j z) p.q μ :=
    hηmem.smul (hGshs j)
  have hWlim : MemLp (fun z => η z.2 • G z) p.q μ := hηmem.smul hE.gradient_memLp
  have hWconv : Tendsto (fun j => eLpNorm
      (fun z => η z.2 • Gs j z-η z.2 • G z) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hGconv (C := 1)
      (hf := fun j => ((hWmem j).sub hWlim).aestronglyMeasurable)
    intro j
    filter_upwards [] with z
    have hsmul : η z.2 • Gs j z-η z.2 • G z = η z.2 • (Gs j z-G z) := by rw [smul_sub]
    rw [Pi.sub_apply, hsmul, norm_smul, Real.norm_eq_abs]
    simpa only [NNReal.coe_one,one_mul] using
      (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hη01 z.2).1],
        (hη01 z.2).2⟩) (norm_nonneg (Gs j z-G z)))
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hRpair := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    hR hVlim hVmem hVconv
  have hFt : Tendsto (fun _ : ℕ => eLpNorm (fun z => F z-F z) p.dual.q μ)
      atTop (𝓝 0) := by
    have hzero : (fun z : PParabolic.Space n × ℝ => F z-F z) = 0 := by
      funext z
      simp
    have hconst : (fun j : ℕ => eLpNorm (fun z => F z-F z) p.dual.q μ) =
        fun _ => (0 : ℝ≥0∞) := by
      funext j
      rw [hzero,eLpNorm_zero]
    rw [hconst]
    exact (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have hFpair := PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p
    hF hWlim (fun j => hF) hWmem hFt hWconv
  exact ⟨hHsBound,⟨σ,hσ,hAEsmooth⟩,hVconv,hHsDualConv,hWconv,hRpair,hFpair⟩

end Wiener.LocalEnergy.Weak.Testing
end
