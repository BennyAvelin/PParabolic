/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Resolutivity.Argument.MollifierConvergence
public import PParabolic.Regularity.Resolutivity.Argument.MollifierEquation
public import PParabolic.Equation.Weak.TruncatedEnergySteps
public import PParabolic.Equation.Weak.WeakMinLimit
public import PParabolic.Regularity.Continuity.LocalSourceBounds
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology ENNReal ContDiff

namespace Wiener.Resolutivity
open Wiener.LocalEnergy.Weak

private theorem rawEnergy_neg {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => -u z) (fun z => -g z) := by
  refine ⟨hE.1.neg, hE.2.1.neg, ?_⟩
  intro D hD hDc a b hab hDU
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := (hE.2.2 D hD hDc a b hab hDU)))

private theorem memLp_of_compact_support {n : ℕ} {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) {X : Type*} [NormedAddCommGroup X]
    {f : PParabolic.Space n × ℝ → X} {r : ℝ≥0∞}
    (hf : MemLp f r (volume.restrict K))
    (hs : Function.support f ⊆ K) : MemLp f r volume := by
  have hI : MemLp (K.indicator f) r volume :=
    (memLp_indicator_iff_restrict hK.measurableSet).2 hf
  have hEq : K.indicator f =ᵐ[volume] f := by
    filter_upwards with z
    by_cases hz : z ∈ K
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz]
      have hzero : f z = 0 := by
        apply Function.notMem_support.mp
        intro h
        exact hz (hs h)
      exact hzero.symm
  exact (memLp_congr_ae hEq).mp hI

private theorem rawEnergy_sub_value_gradient {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {g h : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g) (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v h) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z-v z) (fun z => g z-h z) :=
  hu.sub hv

/-- A compactly supported raw-energy test can be approximated in its L2 value
and physical Lp gradient by tests supported in the prescribed open set. The
positive and negative parts are smoothed separately so the L2 pairing remains
available throughout. -/
private theorem exists_signed_spatial_test_approximation {n : ℕ} (p : PParabolic.Exponent)
    {U K : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U f g)
    (hsf : Function.support f ⊆ K) (hsg : Function.support g ⊆ K)
    (hf2 : MemLp f 2 volume) :
    ∃ φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U,
      Tendsto (fun j => eLpNorm (fun z => (φ j).val z-f z) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z-g z)
        p.q volume) atTop (𝓝 0) := by
  let fpos : PParabolic.Space n × ℝ → ℝ := fun z => max (f z) 0
  let fneg : PParabolic.Space n × ℝ → ℝ := fun z => max (-f z) 0
  let gpos : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if 0 < f z then g z else 0
  let gneg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if f z < 0 then -g z else 0
  have hEneg : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (-f) (-g) := rawEnergy_neg hE
  have hEpos : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U fpos gpos := by
    have h := hEneg.lower_positivePart (0 : ℝ)
    simpa [fpos,gpos,sub_neg] using h
  have hEnegPart : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U fneg gneg := by
    have h := hE.lower_positivePart (0 : ℝ)
    simpa only [fneg,gneg,zero_sub] using h
  have hsfpos : Function.support fpos ⊆ K := by
    intro z hz
    by_contra hzK
    have hfz : f z = 0 := by
      apply Function.notMem_support.mp
      intro h
      exact hzK (hsf h)
    have : fpos z = 0 := by simp [fpos,hfz]
    exact (Function.mem_support.mp hz) this
  have hsfneg : Function.support fneg ⊆ K := by
    intro z hz
    by_contra hzK
    have hfz : f z = 0 := by
      apply Function.notMem_support.mp
      intro h
      exact hzK (hsf h)
    have : fneg z = 0 := by simp [fneg,hfz]
    exact (Function.mem_support.mp hz) this
  have hsgpos : Function.support gpos ⊆ K := by
    intro z hz
    by_contra hzK
    have hfz : f z = 0 := by
      apply Function.notMem_support.mp
      intro h
      exact hzK (hsf h)
    have hgz : g z = 0 := by
      apply Function.notMem_support.mp
      intro h
      exact hzK (hsg h)
    have : gpos z = 0 := by simp [gpos,hfz]
    exact (Function.mem_support.mp hz) this
  have hsgneg : Function.support gneg ⊆ K := by
    intro z hz
    by_contra hzK
    have hfz : f z = 0 := by
      apply Function.notMem_support.mp
      intro h
      exact hzK (hsf h)
    have hgz : g z = 0 := by
      apply Function.notMem_support.mp
      intro h
      exact hzK (hsg h)
    have : gneg z = 0 := by simp [gneg,hfz]
    exact (Function.mem_support.mp hz) this
  have hfpos2 : MemLp fpos 2 volume := by
    simpa only [Function.comp_def, Function.id_def, fpos] using
      (LipschitzWith.id.max_const (0 : ℝ)).comp_memLp (max_self 0) hf2
  have hfneg2 : MemLp fneg 2 volume := by
    simpa only [Function.comp_def, Function.id_def, Pi.neg_apply, fneg] using
      (LipschitzWith.id.max_const (0 : ℝ)).comp_memLp (max_self 0) hf2.neg
  have hzero : ∀ᵐ z ∂volume.restrict K, f z = 0 → g z = 0 :=
    hE.gradient_zero_on_level_compact hU K hK hKU 0
  have hzeroOn : ∀ᵐ z ∂volume, z ∈ K → (f z = 0 → g z = 0) :=
    (ae_restrict_iff' hK.measurableSet).mp hzero
  have hgOutside : ∀ᵐ z ∂volume, z ∉ K → g z = 0 := by
    filter_upwards with z hz
    exact Function.notMem_support.mp (fun h => hz (hsg h))
  have hsplitG : g =ᵐ[volume] fun z => gpos z-gneg z := by
    filter_upwards [hzeroOn,hgOutside] with z hz hzout
    by_cases hpos : 0 < f z
    · simp [gpos,gneg,hpos,not_lt.mpr hpos.le]
    · by_cases hneg : f z < 0
      · simp [gpos,gneg,not_lt.mpr (le_of_not_gt hpos),hneg]
      · have hfz : f z = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
        have hgz : g z = 0 := by
          by_cases hzK : z ∈ K
          · exact hz hzK hfz
          · exact hzout hzK
        simp [gpos,gneg,hfz,hgz]
  have hKpos := hEpos.memLp_compact hU hK hKU
  have hKneg := hEnegPart.memLp_compact hU hK hKU
  have hgpos : MemLp gpos p.q volume := memLp_of_compact_support hK hKpos.2 hsgpos
  have hgneg : MemLp gneg p.q volume := memLp_of_compact_support hK hKneg.2 hsgneg
  have hwpos := hEpos.compact_spatialDistribution hU hK hKU hsfpos hsgpos hfpos2 hgpos
  have hwneg := hEnegPart.compact_spatialDistribution hU hK hKU hsfneg hsgneg hfneg2 hgneg
  obtain ⟨ψp,hψp,hpsp,hvp,hgp⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.nonnegativeSpatialL2LpDensity p U K fpos gpos
    hU hK hKU hsfpos hfpos2 hgpos (fun z => le_max_right _ _) hwpos
  obtain ⟨ψn,hψn,hpsn,hvn,hgn⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.nonnegativeSpatialL2LpDensity p U K fneg gneg
    hU hK hKU hsfneg hfneg2 hgneg (fun z => le_max_right _ _) hwneg
  obtain ⟨Np,hNp⟩ := Filter.eventually_atTop.1 hpsp
  obtain ⟨Nn,hNn⟩ := Filter.eventually_atTop.1 hpsn
  let φp : ℕ → PParabolic.Analysis.smoothTestSubmodule U := fun j => if hj : Np ≤ j then
    ⟨ψp j,(hψp j).1,(hψp j).2.1,hNp j hj⟩ else 0
  let φn : ℕ → PParabolic.Analysis.smoothTestSubmodule U := fun j => if hj : Nn ≤ j then
    ⟨ψn j,(hψn j).1,(hψn j).2.1,hNn j hj⟩ else 0
  have hvp' : Tendsto (fun j => eLpNorm (fun z => (φp j).val z-fpos z) 2 volume)
      atTop (𝓝 0) := by
    apply hvp.congr'
    filter_upwards [eventually_atTop.2 ⟨Np,fun _ h => h⟩] with j hj
    simp [φp,hj]
  have hvn' : Tendsto (fun j => eLpNorm (fun z => (φn j).val z-fneg z) 2 volume)
      atTop (𝓝 0) := by
    apply hvn.congr'
    filter_upwards [eventually_atTop.2 ⟨Nn,fun _ h => h⟩] with j hj
    simp [φn,hj]
  have hgp' : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψp j) z-gpos z) p.q volume) atTop (𝓝 0) := hgp
  have hgn' : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψn j) z-gneg z) p.q volume) atTop (𝓝 0) := hgn
  have hgp'' : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φp j).val z-gpos z) p.q volume) atTop (𝓝 0) := by
    apply hgp'.congr'
    filter_upwards [eventually_atTop.2 ⟨Np,fun _ h => h⟩] with j hj
    simp [φp,hj]
  have hgn'' : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φn j).val z-gneg z) p.q volume) atTop (𝓝 0) := by
    apply hgn'.congr'
    filter_upwards [eventually_atTop.2 ⟨Nn,fun _ h => h⟩] with j hj
    simp [φn,hj]
  let φ : ℕ → PParabolic.Analysis.smoothTestSubmodule U := fun j => φp j-φn j
  have hval : Tendsto (fun j => eLpNorm (fun z => (φ j).val z-f z) 2 volume)
      atTop (𝓝 0) := by
    have hsum := hvp'.add hvn'
    simp only [zero_add] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hsum (fun _ => zero_le)
    intro j
    have he : (fun z => (φ j).val z-f z) =
        (fun z => ((φp j).val z-fpos z)-((φn j).val z-fneg z)) := by
      funext z
      rw [show (φ j).val z=(φp j).val z-(φn j).val z by rfl]
      by_cases hfz : 0 ≤ f z
      · simp [fpos,fneg,max_eq_left hfz,max_eq_right (by linarith : -f z ≤ 0)]
        ring
      · have hneg : f z < 0 := lt_of_not_ge hfz
        simp [fpos,fneg,max_eq_right hneg.le,max_eq_left (by linarith : 0 ≤ -f z)]
        ring
    change eLpNorm (fun z => (φ j).val z-f z) 2 volume ≤ _
    rw [he]
    exact eLpNorm_sub_le
      (((φp j).property.1.continuous).aestronglyMeasurable.sub hfpos2.1)
      (((φn j).property.1.continuous).aestronglyMeasurable.sub hfneg2.1)
      (by norm_num)
  have hgrad : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z-g z) p.q volume) atTop (𝓝 0) := by
    have hsum := hgp''.add hgn''
    simp only [zero_add] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hsum (fun _ => zero_le)
    intro j
    have hder (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φp j).val z-PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φn j).val z := by
      apply PiLp.ext
      intro i
      change fderiv ℝ ((φp j).val-(φn j).val) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
      rw [fderiv_sub ((φp j).property.1.differentiable (by simp) z)
        ((φn j).property.1.differentiable (by simp) z)]
      rfl
    have he : (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z-g z) =ᵐ[volume]
        (fun z => (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φp j).val z-gpos z)-
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φn j).val z-gneg z)) := by
      filter_upwards [hsplitG] with z hz
      rw [hder z, hz]
      abel
    change eLpNorm (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z-g z) p.q volume ≤ _
    rw [eLpNorm_congr_ae he]
    exact eLpNorm_sub_le
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
        ((φp j).property.1.of_le (by simp))).aestronglyMeasurable.sub hgpos.1)
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
        ((φn j).property.1.of_le (by simp))).aestronglyMeasurable.sub hgneg.1)
      p.q_one_lt.le
  exact ⟨φ,hval,hgrad⟩

private theorem compact_weak_test_ext {n : ℕ} (p : PParabolic.Exponent)
    {U C K : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {f : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U f g)
    (hsf : Function.support f ⊆ K) (hsg : Function.support g ⊆ K)
    (hf2 : MemLp f 2 volume)
    {D : PParabolic.Space n × ℝ → ℝ} {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : MemLp D 2 (volume.restrict C))
    (hF : MemLp F p.dual.q (volume.restrict C))
    (htest : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in C, D z*(φ.val z)+inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0) :
    (∫ z in C, D z*f z+inner ℝ (F z) (g z)) = 0 := by
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = 2 := by simp [two,PParabolic.Exponent.q]
  have htwoDual : two.dual.q = 2 := by norm_num [two,PParabolic.Exponent.dual,PParabolic.Exponent.q,PParabolic.Exponent.conjugate]
  obtain ⟨φ,hval,hgrad⟩ := exists_signed_spatial_test_approximation p hU hK hKU
    hE hsf hsg hf2
  have hvalR : Tendsto (fun j => eLpNorm (fun z => (φ j).val z-f z) two.q
      (volume.restrict C)) atTop (𝓝 0) := by
    rw [htwo]
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_restrict_of_global (fun j =>
      ((φ j).property.1.continuous.aestronglyMeasurable.sub hf2.1)) hval C
  have hgradR : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z-g z) p.q (volume.restrict C)) atTop (𝓝 0) := by
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_restrict_of_global (fun j =>
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
        ((φ j).property.1.of_le (by simp))).aestronglyMeasurable.sub
        (memLp_of_compact_support hK (hE.memLp_compact hU hK hKU).2 hsg).1)) hgrad C
  have hfg : MemLp g p.q volume := memLp_of_compact_support hK
    (hE.memLp_compact hU hK hKU).2 hsg
  have hD' : MemLp D two.dual.q (volume.restrict C) := by rwa [htwoDual]
  have hfs (j : ℕ) : MemLp (φ j).val two.q (volume.restrict C) := by
    rw [htwo]
    exact ((φ j).property.1.continuous.memLp_of_hasCompactSupport (φ j).property.2.1).restrict C
  have hgs (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val) p.q
      (volume.restrict C) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (φ j).property.1 (φ j).property.2.1 p.q volume).restrict C
  have hf2' : MemLp f two.q (volume.restrict C) := by
    simpa only [htwo] using hf2.restrict C
  have hmulT := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_mul_fixed_eventually two hD' hf2'
    (Eventually.of_forall hfs) hvalR
  have hFzero : eLpNorm (fun z => F z-F z) p.dual.q
      (volume.restrict C) = 0 := by
    rw [show (fun z => F z-F z) = (0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) from by
      funext z
      exact sub_self _]
    exact eLpNorm_zero
  have hFconst : Tendsto (fun _ : ℕ => eLpNorm (fun z => F z-F z)
      p.dual.q (volume.restrict C)) atTop (𝓝 0) := by
    have heq : (fun _ : ℕ => eLpNorm (fun z => F z-F z) p.dual.q
        (volume.restrict C)) = fun _ => (0 : ℝ≥0∞) := by
      funext j
      exact hFzero
    rw [heq]
    exact tendsto_const_nhds
  have hinnerT := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p (hF) (hfg.restrict C)
    (Eventually.of_forall fun j => ⟨hF,hgs j⟩) hFconst hgradR
  have htargetG : MemLp g p.q (volume.restrict C) := hfg.restrict C
  have hDtar : Integrable (fun z => D z*f z) (volume.restrict C) := by
    let : ENNReal.HolderConjugate two.dual.q two.q := two.holder_conjugate.symm
    exact hD'.integrable_mul hf2'
  have hFtar : Integrable (fun z => inner ℝ (F z) (g z)) (volume.restrict C) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hF htargetG
  have hDseq (j : ℕ) : Integrable (fun z => D z*(φ j).val z) (volume.restrict C) := by
    let : ENNReal.HolderConjugate two.dual.q two.q := two.holder_conjugate.symm
    exact hD'.integrable_mul (hfs j)
  have hFseq (j : ℕ) : Integrable
      (fun z => inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) (volume.restrict C) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hF (hgs j)
  have hzero (j : ℕ) :
      (∫ z in C, D z*(φ j).val z)+(∫ z in C,
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) = 0 := by
    rw [← integral_add (hDseq j) (hFseq j)]
    exact htest (φ j)
  have hsumT : Tendsto (fun j => (∫ z in C, D z*(φ j).val z)+
      (∫ z in C, inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z))) atTop
      (𝓝 ((∫ z in C, D z*f z)+(∫ z in C, inner ℝ (F z) (g z)))) := by
    have hmulT' : Tendsto (fun j => ∫ z in C, D z*(φ j).val z) atTop
        (𝓝 (∫ z in C, D z*f z)) := by
      exact hmulT
    exact hmulT'.add hinnerT
  have hzeroT : Tendsto (fun j => (∫ z in C, D z*(φ j).val z)+
      (∫ z in C, inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z))) atTop (𝓝 0) := by
    have heq : (fun j => (∫ z in C, D z*(φ j).val z)+
        (∫ z in C, inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z))) = fun _ => 0 :=
      funext hzero
    rw [heq]
    exact tendsto_const_nhds
  have hlimEq := tendsto_nhds_unique hzeroT hsumT
  rw [← integral_add hDtar hFtar] at hlimEq
  exact hlimEq.symm


private theorem signed_time_convolution_memLp {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.q volume)
    {d k : ℝ → ℝ} (hd : Continuous d) (hds : HasCompactSupport d)
    (hk : Continuous k) (hks : HasCompactSupport k)
    (hkn : ∀ s, 0 ≤ k s) (hki : ∫ s, k s = 1) :
    MemLp (fun z : PParabolic.Space n × ℝ => ∫ s, d s * f (z.1,z.2-s)) p.q volume := by
  let C := 1 + ∫ s, ‖d s‖
  let w : ℝ → ℝ := fun s => C⁻¹ * (‖d s‖ + k s)
  have hC : 0 < C := by
    dsimp [C]
    have hh : 0 ≤ ∫ s, ‖d s‖ := integral_nonneg fun _ => norm_nonneg _
    exact add_pos_of_pos_of_nonneg (by norm_num) hh
  have hwc : Continuous w := continuous_const.mul (hd.norm.add hk)
  have hws : HasCompactSupport w := (hds.norm.add hks).mul_left
  have hwn : ∀ s, 0 ≤ w s := fun s => mul_nonneg (inv_nonneg.mpr hC.le)
    (add_nonneg (norm_nonneg _) (hkn s))
  have hwi : ∫ s, w s = 1 := by
    dsimp only [w]
    rw [integral_const_mul, integral_add (hd.integrable_of_hasCompactSupport hds).norm
      (hk.integrable_of_hasCompactSupport hks), hki]
    change C⁻¹ * ((∫ s, ‖d s‖) + 1) = 1
    have he : (∫ s, ‖d s‖) + 1 = C := by dsimp [C]; ring
    rw [he, inv_mul_cancel₀ hC.ne']
  have hfp : MemLp f p.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hf
  have hdom := (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution (volume : Measure (PParabolic.Space n)) p hfp.norm
    hwc hws hwn hwi).1.const_mul C
  have hsm := PParabolic.Regularity.Internal.LocalEnergy.Weak.aestronglyMeasurable_joint_time_sub (volume : Measure (PParabolic.Space n))
    (volume : Measure ℝ) hfp.1
  have hprod : AEStronglyMeasurable (fun z : (PParabolic.Space n × ℝ) × ℝ =>
      d z.2 * f (z.1.1,z.1.2-z.2))
      (((volume : Measure (PParabolic.Space n)).prod volume).prod volume) :=
    (hd.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable.mul hsm
  have htarget := hprod.integral_prod_right'
  have hdominate : ∀ᵐ z ∂((volume : Measure (PParabolic.Space n)).prod volume),
      ‖∫ s, d s * f (z.1,z.2-s)‖ ≤
        C * ∫ s, w s * ‖f (z.1,z.2-s)‖ := by
    have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume : Measure (PParabolic.Space n)) p hfp
    have hxs := (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (PParabolic.Space n))) (ν := (volume : Measure ℝ))).ae hsections
    filter_upwards [hxs] with z hz
    have hiw : Integrable (fun s => w s * ‖f (z.1,z.2-s)‖) volume :=
      hws.convolutionExists_left (lsmul ℝ ℝ) hwc
        (hz.norm.locallyIntegrable Fact.out) z.2
    have hid : Integrable (fun s => d s * f (z.1,z.2-s)) volume :=
      hds.convolutionExists_left (lsmul ℝ ℝ) hd
        (hz.locallyIntegrable Fact.out) z.2
    have hpoint (s : ℝ) : ‖d s * f (z.1,z.2-s)‖ ≤
        C * (w s * ‖f (z.1,z.2-s)‖) := by
      rw [norm_mul]
      dsimp only [w]
      have he : C * (C⁻¹ * (‖d s‖ + k s) * ‖f (z.1,z.2-s)‖) =
          (‖d s‖ + k s) * ‖f (z.1,z.2-s)‖ := by field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hkn s)) (norm_nonneg _)
    have hle := integral_mono_ae hid.norm (hiw.const_mul C) (Eventually.of_forall hpoint)
    have hnrm := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
      (fun s => d s * f (z.1,z.2-s))
    rw [integral_const_mul] at hle
    exact hnrm.trans hle
  have h := hdom.mono' htarget hdominate
  simpa only [← Measure.volume_eq_prod] using h

/-- Global L2 time integration by parts for a compact temporal convolution.
The data need only lie in L2; compact smooth tests provide the other L2
factor. -/
private theorem global_l2_time_convolution_test_by_parts {n : ℕ}
    {u : PParabolic.Space n × ℝ → ℝ} (hu : MemLp u 2 volume)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    {h : ℝ} (hh : 0 < h) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hcq : HasCompactSupport q) :
    (∫ z, (∫ s : ℝ, (h⁻¹)^2 * deriv κ (s/h) * u (z.1,z.2-s))*q z) =
      -∫ z, (∫ s : ℝ, h⁻¹*κ (s/h)*u (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z := by
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = 2 := by simp [two, PParabolic.Exponent.q]
  have htwoDualLocal : two.dual.q = 2 := by
    norm_num [two, PParabolic.Exponent.dual, PParabolic.Exponent.q, PParabolic.Exponent.conjugate]
  have htwoDual : two.dual.q = 2 := by
    norm_num [two, PParabolic.Exponent.dual, PParabolic.Exponent.q, PParabolic.Exponent.conjugate]
  let k : ℝ → ℝ := fun s => h⁻¹*κ (s/h)
  let dk : ℝ → ℝ := fun s => (h⁻¹)^2*deriv κ (s/h)
  have hkprops := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hκ.continuous hcκ hκn hκi hh
  have hkc : HasCompactSupport k := hkprops.2.1
  have hdkc : HasCompactSupport dk := by
    have hc' : HasCompactSupport (fun s : ℝ => deriv κ (s/h)) := by
      simpa only [div_eq_mul_inv,smul_eq_mul,mul_comm] using
        hcκ.deriv.comp_smul (c := h⁻¹) (inv_ne_zero hh.ne')
    exact hc'.mul_left
  have hdk : Continuous dk :=
    continuous_const.mul ((hκ.continuous_deriv (by simp)).comp (continuous_id.div_const h))
  have huTwo : MemLp u two.q volume := by rw [htwo]; exact hu
  have hW : MemLp (fun z : PParabolic.Space n × ℝ => ∫ s, k s*u (z.1,z.2-s)) two.q volume := by
    have ht := signed_time_convolution_memLp two huTwo
      (continuous_const.mul (hκ.continuous.comp (continuous_id.div_const h))) hkc
      (continuous_const.mul (hκ.continuous.comp (continuous_id.div_const h))) hkc
      hkprops.2.2.1 hkprops.2.2.2
    convert ht using 1
    funext z
    congr 1
  have hD : MemLp (fun z : PParabolic.Space n × ℝ => ∫ s, dk s*u (z.1,z.2-s)) two.q volume := by
    have ht := signed_time_convolution_memLp two huTwo hdk hdkc
      (continuous_const.mul (hκ.continuous.comp (continuous_id.div_const h))) hkc
      hkprops.2.2.1 hkprops.2.2.2
    simpa only [dk,Function.comp_apply] using ht
  have hq2 : MemLp q two.q volume :=
    hq.continuous.memLp_of_hasCompactSupport hcq
  have hq'2 : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) two.q volume :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcq.fderiv_apply ℝ (0,1))
  have htwoDual : two.dual.q = 2 := by
    norm_num [two,PParabolic.Exponent.dual,PParabolic.Exponent.q,PParabolic.Exponent.conjugate]
  have hHolder : ENNReal.HolderTriple two.q two.q 1 := by
    have hc := two.holder_conjugate
    simpa only [htwo,htwoDual] using hc
  have hiD : Integrable (fun z : PParabolic.Space n × ℝ =>
      (∫ s : ℝ, dk s*u (z.1,z.2-s))*q z) volume :=
    @MemLp.integrable_mul _ _ _ _ _ two.q two.q _ _ hD hq2 hHolder
  have hiW : Integrable (fun z : PParabolic.Space n × ℝ =>
      (∫ s : ℝ, k s*u (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z) volume :=
    @MemLp.integrable_mul _ _ _ _ _ two.q two.q _ _ hW hq'2 hHolder
  have huProd : MemLp u two.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    rw [htwo]
    simpa only [← Measure.volume_eq_prod] using hu
  rw [Measure.volume_eq_prod] at hiD hiW ⊢
  rw [integral_prod _ hiD,integral_prod _ hiW,← integral_neg]
  apply integral_congr_ae
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume : Measure (PParabolic.Space n)) two huProd] with x hx
  have hqx : ContDiff ℝ (⊤ : ℕ∞) (fun t => q (x,t)) :=
    hq.comp (contDiff_const.prodMk contDiff_id)
  have hqcx : HasCompactSupport (fun t => q (x,t)) := PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section hcq x
  have hdt (t : ℝ) : deriv (fun s => q (x,s)) t = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) := by
    exact ((hq.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
  simpa only [hdt,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative,k,dk,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution] using
    PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_smooth_time_test_by_parts
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolution_contDiff hκ hcκ (hx.locallyIntegrable two.q_one_lt.le) hh)
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.hasDerivAt_scaled_time_convolution hκ hcκ (hx.locallyIntegrable two.q_one_lt.le) hh)
      hqx hqcx

private theorem global_l2_time_convolution_square_by_parts {n : ℕ}
    {u : PParabolic.Space n × ℝ → ℝ} (hu : MemLp u 2 volume)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    {h : ℝ} (hh : 0 < h) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hcq : HasCompactSupport q) :
    (∫ z, q z ^ 2 * (∫ s : ℝ, h⁻¹*κ (s/h)*u (z.1,z.2-s)) *
      (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*u (z.1,z.2-s))) =
    -∫ z, q z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z *
      (∫ s : ℝ, h⁻¹*κ (s/h)*u (z.1,z.2-s)) ^ 2 := by
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = 2 := by simp [two, PParabolic.Exponent.q]
  let k : ℝ → ℝ := fun s => h⁻¹*κ (s/h)
  let dk : ℝ → ℝ := fun s => (h⁻¹)^2*deriv κ (s/h)
  have hkprops := PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hκ.continuous hcκ hκn hκi hh
  have hkc : HasCompactSupport k := hkprops.2.1
  have hdkc : HasCompactSupport dk := by
    have hc' : HasCompactSupport (fun s : ℝ => deriv κ (s/h)) := by
      simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using
        hcκ.deriv.comp_smul (c := h⁻¹) (inv_ne_zero hh.ne')
    exact hc'.mul_left
  have hdk : Continuous dk :=
    continuous_const.mul ((hκ.continuous_deriv (by simp)).comp (continuous_id.div_const h))
  have huTwo : MemLp u two.q volume := by rw [htwo]; exact hu
  have hW : MemLp (fun z : PParabolic.Space n × ℝ => ∫ s, k s*u (z.1,z.2-s)) two.q volume := by
    have ht := signed_time_convolution_memLp two huTwo
      (continuous_const.mul (hκ.continuous.comp (continuous_id.div_const h))) hkc
      (continuous_const.mul (hκ.continuous.comp (continuous_id.div_const h))) hkc
      hkprops.2.2.1 hkprops.2.2.2
    convert ht using 1
    funext z
    congr 1
  have hD : MemLp (fun z : PParabolic.Space n × ℝ => ∫ s, dk s*u (z.1,z.2-s)) two.q volume := by
    have ht := signed_time_convolution_memLp two huTwo hdk hdkc
      (continuous_const.mul (hκ.continuous.comp (continuous_id.div_const h))) hkc
      hkprops.2.2.1 hkprops.2.2.2
    simpa only [dk, Function.comp_apply] using ht
  have hqTop : MemLp q ∞ volume := hq.continuous.memLp_of_hasCompactSupport hcq
  have hqdtCont : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) :=
    (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have hqdtSupp : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) := hcq.fderiv_apply ℝ (0,1)
  have hqdtTop : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q) ∞ volume :=
    hqdtCont.memLp_of_hasCompactSupport hqdtSupp
  have hqSqCont : Continuous (fun z : PParabolic.Space n × ℝ => q z*q z) := hq.continuous.mul hq.continuous
  have hqSqTop : MemLp (fun z : PParabolic.Space n × ℝ => q z*q z) ∞ volume :=
    hqSqCont.memLp_of_hasCompactSupport hcq.mul_left
  have hqdtMulCont : Continuous (fun z : PParabolic.Space n × ℝ => q z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z) :=
    hq.continuous.mul hqdtCont
  have hqdtMulTop : MemLp (fun z : PParabolic.Space n × ℝ => q z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z) ∞ volume :=
    hqdtMulCont.memLp_of_hasCompactSupport hqdtSupp.mul_left
  let : ENNReal.HolderConjugate two.q two.dual.q := two.holder_conjugate
  have htwoDual : two.dual.q = 2 := by
    norm_num [two, PParabolic.Exponent.dual, PParabolic.Exponent.q, PParabolic.Exponent.conjugate]
  have htwoEq : two.dual.q = two.q := by rw [htwoDual, ← htwo]
  have hD' : MemLp (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, dk s*u (z.1,z.2-s)) two.dual.q volume := by
    rw [htwoEq]
    exact hD
  have hW' : MemLp (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, k s*u (z.1,z.2-s)) two.dual.q volume := by
    rw [htwoEq]
    exact hW
  have hWDInt : Integrable (fun z : PParabolic.Space n × ℝ =>
      (∫ s : ℝ, k s*u (z.1,z.2-s))*(∫ s : ℝ, dk s*u (z.1,z.2-s))) volume :=
    hW.integrable_mul hD'
  have hqSqWInt : Integrable (fun z : PParabolic.Space n × ℝ => q z ^ 2 *
      (∫ s : ℝ, k s*u (z.1,z.2-s)) *
      (∫ s : ℝ, dk s*u (z.1,z.2-s))) volume := by
    have hi := hWDInt.smul_of_top_right hqSqTop
    apply hi.congr
    filter_upwards [] with z
    simp only [smul_eq_mul, pow_two, Pi.mul_apply]
    ring
  have hWWInt : Integrable (fun z : PParabolic.Space n × ℝ =>
      (∫ s : ℝ, k s*u (z.1,z.2-s))*(∫ s : ℝ, k s*u (z.1,z.2-s))) volume :=
    hW.integrable_mul hW'
  have hqdtWInt : Integrable (fun z : PParabolic.Space n × ℝ => q z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z *
      (∫ s : ℝ, k s*u (z.1,z.2-s)) ^ 2) volume := by
    have hi := hWWInt.smul_of_top_right hqdtMulTop
    apply hi.congr
    filter_upwards [] with z
    simp only [smul_eq_mul, pow_two, Pi.mul_apply]
  have huProd : MemLp u two.q ((volume : Measure (PParabolic.Space n)).prod volume) := by
    rw [htwo]
    simpa only [← Measure.volume_eq_prod] using hu
  rw [Measure.volume_eq_prod] at hqSqWInt hqdtWInt ⊢
  rw [integral_prod _ hqSqWInt, integral_prod _ hqdtWInt, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers (volume : Measure (PParabolic.Space n)) two huProd] with x hx
  have hloc := hx.locallyIntegrable two.q_one_lt.le
  let w : ℝ → ℝ := fun t => ∫ s : ℝ, h⁻¹*κ (s/h)*u (x,t-s)
  let d : ℝ → ℝ := fun t => ∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*u (x,t-s)
  let qx : ℝ → ℝ := fun t => q (x,t)
  have hwc : ContDiff ℝ (⊤ : ℕ∞) w :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_time_convolution_contDiff hκ hcκ hloc hh
  have hwd (t : ℝ) : HasDerivAt w (d t) t := by
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.hasDerivAt_scaled_time_convolution hκ hcκ hloc hh t
  have hqxc : ContDiff ℝ (⊤ : ℕ∞) qx :=
    hq.comp (contDiff_const.prodMk contDiff_id)
  have hqxs : HasCompactSupport qx := PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section hcq x
  have hqxd (t : ℝ) : deriv qx t = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) := by
    exact ((hq.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
  have hWsq : ContDiff ℝ (⊤ : ℕ∞) (w*w) := hwc.mul hwc
  have hWsqD (t : ℝ) : HasDerivAt (w*w) (2*w t*d t) t := by
    have ht := (hwd t).mul (hwd t)
    have hcoef : d t*w t+w t*d t = 2*w t*d t := by ring
    rw [hcoef] at ht
    exact ht
  have hqxsq : ContDiff ℝ (⊤ : ℕ∞) (qx*qx) := hqxc.mul hqxc
  have hqxsqSupp : HasCompactSupport (qx*qx) := hqxs.mul_left
  have hqxsqD (t : ℝ) : deriv (qx*qx) t =
      2*qx t*deriv qx t := by
    have ht := ((hqxc.differentiable (by simp) t).hasDerivAt.mul
      (hqxc.differentiable (by simp) t).hasDerivAt).deriv
    have hcoef : deriv qx t*qx t+qx t*deriv qx t = 2*qx t*deriv qx t := by ring
    rw [hcoef] at ht
    exact ht
  have hby := PParabolic.Regularity.Internal.LocalEnergy.Weak.integral_smooth_time_test_by_parts hWsq hWsqD hqxsq hqxsqSupp
  have hleft : (∫ t : ℝ, (2*w t*d t)*(qx t*qx t)) =
      2*∫ t : ℝ, qx t^2*w t*d t := by
    rw [show (fun t : ℝ => (2*w t*d t)*(qx t*qx t)) =
      fun t => 2*(qx t^2*w t*d t) from by funext t; ring, integral_const_mul]
  have hright : (∫ t : ℝ, (w t*w t)*(2*qx t*deriv qx t)) =
      2*∫ t : ℝ, qx t*deriv qx t*(w t*w t) := by
    rw [show (fun t : ℝ => (w t*w t)*(2*qx t*deriv qx t)) =
      fun t => 2*(qx t*deriv qx t*(w t*w t)) from by funext t; ring, integral_const_mul]
  have hsection := hby
  rw [show deriv (qx*qx) = (fun t => 2*qx t*deriv qx t) from funext fun t => hqxsqD t] at hsection
  simp only [Pi.mul_apply] at hsection
  rw [hleft, hright] at hsection
  have hhalf : (∫ t : ℝ, qx t^2*w t*d t) =
      -∫ t : ℝ, qx t*deriv qx t*(w t*w t) := by linarith
  have hqderiv : deriv qx = fun t => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) := funext hqxd
  rw [hqderiv] at hhalf
  simpa only [w,d,k,dk,qx,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolution,PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledTimeConvolutionDerivative,
    sq, mul_comm, mul_left_comm, mul_assoc] using hhalf

private theorem tendsto_integral_mul_strong_pair_filter
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {F v : α → ℝ} {Fs vs : ι → α → ℝ} (p : PParabolic.Exponent)
    (hF : MemLp F p.dual.q μ) (hv : MemLp v p.q μ)
    (hFs : ∀ i, MemLp (Fs i) p.dual.q μ) (hvs : ∀ i, MemLp (vs i) p.q μ)
    (hFt : Tendsto (fun i => eLpNorm (fun y => Fs i y-F y) p.dual.q μ) l (𝓝 0))
    (hvt : Tendsto (fun i => eLpNorm (fun y => vs i y-v y) p.q μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ y, Fs i y*vs i y ∂μ) l (𝓝 (∫ y, F y*v y ∂μ)) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q
  have hFl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Fs hFs F hF).2 hFt
  have hvl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' vs hvs v hv).2 hvt
  have heq (A B : α → ℝ) (hA : MemLp A p.dual.q μ) (hB : MemLp B p.q μ) :
      P (hA.toLp A) (hB.toLp B) = ∫ y, A y*B y ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with y hyA hyB
    change hA.toLp A y*hB.toLp B y = _
    rw [hyA,hyB]
  have ht := (P.continuous₂.tendsto (hF.toLp F,hv.toLp v)).comp (hFl.prodMk_nhds hvl)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, heq] using ht

private theorem testSpatialGradient_square {n : ℕ} (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => η y*η y) z = (2*η z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z := by
  have hηd : DifferentiableAt ℝ η z := (hη.differentiable (by simp)).differentiableAt
  apply PiLp.ext
  intro i
  change fderiv ℝ (η*η) z (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
    (2*η z)*fderiv ℝ η z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  rw [fderiv_mul hηd hηd]
  change η z*fderiv ℝ η z (PParabolic.FunctionSpaces.Internal.basisVec i,0)+η z*fderiv ℝ η z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
  ring


private theorem local_convolved_test_derivative_form {n : ℕ} (p : PParabolic.Exponent)
    {U C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'U : C' ⊆ U) {h0 : ℝ} (hbuffer : ∀ z ∈ C, ∀ t : ℝ,
      |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu2 : MemLp u 2 (volume.restrict C'))
    (hup : MemLp u p.q (volume.restrict C'))
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (heq : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z+
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0)
    {h : ℝ} (hh : h ∈ Ioo 0 h0) (φ : PParabolic.Analysis.smoothTestSubmodule (interior C))
    (hwh2 : MemLp (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h))*(U.indicator u) (z.1,z.2-s)) 2 (volume.restrict C))
    (hJh : MemLp (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s)) p.dual.q (volume.restrict C))
    (hdh2 : MemLp (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s)) 2 (volume.restrict C)) :
    (∫ z in C, (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))*φ.val z+
      inner ℝ (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0 := by
  let v : PParabolic.Space n × ℝ → ℝ := C'.indicator u
  have hv : MemLp v 2 volume := (memLp_indicator_iff_restrict hC'.measurableSet).2 hu2
  have hbp := global_l2_time_convolution_test_by_parts hv hκ hcκ hh.1 hκn hκi
    φ.val φ.property.1 φ.property.2.1
  have hwin : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h → (z.1,z.2-t) ∈ C' :=
    fun z hz t ht => hbuffer z hz t (ht.trans hh.2.le)
  have hWloc (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      (∫ s : ℝ, h⁻¹*κ (s/h)*v (z.1,z.2-s)) =
        ∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s) := by
    have hlU := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality hC'U
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) hwin u z hz
    have hlC := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality
      (Subset.rfl : C' ⊆ C') (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) hwin u z hz
    simpa only [smul_eq_mul,v] using hlC.trans hlU.symm
  have hDloc (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*v (z.1,z.2-s)) =
        ∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s) := by
    have hlU := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality hC'U
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hks hh.1) hwin u z hz
    have hlC := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality
      (Subset.rfl : C' ⊆ C') (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hks hh.1) hwin u z hz
    exact hlC.trans hlU.symm
  have hJloc (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      (∫ s : ℝ, (h⁻¹*κ (s/h)) • (C'.indicator J) (z.1,z.2-s)) =
        ∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s) := by
    have hlU := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality hC'U
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) hwin J z hz
    have hlC := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_zero_extension_locality
      (Subset.rfl : C' ⊆ C') (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) hwin J z hz
    exact hlC.trans hlU.symm
  have htimeGlobal : (∫ z, (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*v (z.1,z.2-s))*φ.val z) =
      -∫ z, (∫ s : ℝ, h⁻¹*κ (s/h)*v (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := hbp
  have hφdtCont : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have htestTopGlobal : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) ∞ volume :=
    hφdtCont.memLp_of_hasCompactSupport (φ.property.2.1.fderiv_apply ℝ (0,1))
  have htestTop : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) ∞ (volume.restrict C) :=
    htestTopGlobal.restrict C
  have hφTop : MemLp φ.val ∞ (volume.restrict C) :=
    (φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2.1).restrict C
  have htestGrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) p.q (volume.restrict C) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q volume).restrict C
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = 2 := by simp [two,PParabolic.Exponent.q]
  have hwh : MemLp (fun z : PParabolic.Space n × ℝ =>
      ∫ s : ℝ, (h⁻¹*κ (s/h))*(U.indicator u) (z.1,z.2-s)) two.q
      (volume.restrict C) := by rw [htwo]; exact hwh2
  have hdh : MemLp (fun z : PParabolic.Space n × ℝ =>
      ∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s)) two.q
      (volume.restrict C) := by rw [htwo]; exact hdh2
  let : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have htwoDual : two.dual.q = 2 := by norm_num [two,PParabolic.Exponent.dual,PParabolic.Exponent.q,PParabolic.Exponent.conjugate]
  have htestTwoDual : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) two.dual.q (volume.restrict C) := by
    rw [htwoDual]
    exact htestTop.mono_exponent (by norm_num)
  have hφTwoDual : MemLp φ.val two.dual.q (volume.restrict C) := by
    rw [htwoDual]
    exact hφTop.mono_exponent (by norm_num)
  have htimeInt : Integrable (fun z : PParabolic.Space n × ℝ =>
      (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      (volume.restrict C) := by
    let : ENNReal.HolderConjugate two.q two.dual.q := two.holder_conjugate
    exact hwh.integrable_mul htestTwoDual
  have hderivInt : Integrable (fun z : PParabolic.Space n × ℝ =>
      (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))*φ.val z)
      (volume.restrict C) := by
    let : ENNReal.HolderConjugate two.q two.dual.q := two.holder_conjugate
    exact hdh.integrable_mul hφTwoDual
  have hfluxInt : Integrable (fun z : PParabolic.Space n × ℝ =>
      inner ℝ (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hJh htestGrad
  have hleft : (∫ z in C,
      (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*v (z.1,z.2-s))*φ.val z) =
      ∫ z, (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*v (z.1,z.2-s))*φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnot : z ∉ tsupport φ.val := fun hs => hz (interior_subset (φ.property.2.2 hs))
    have hnotSup : z ∉ Function.support φ.val := fun hs => hnot (subset_tsupport _ hs)
    have hφ0 : φ.val z = 0 := Function.notMem_support.mp hnotSup
    simp [hφ0]
  have hright : (∫ z in C,
      (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) =
      ∫ z, (∫ s : ℝ, h⁻¹*κ (s/h)*v (z.1,z.2-s))*
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    calc
      _ = ∫ z in C,
          (∫ s : ℝ, h⁻¹*κ (s/h)*v (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
        rw [hWloc z hz]
      _ = ∫ z, (∫ s : ℝ, h⁻¹*κ (s/h)*v (z.1,z.2-s))*
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        have hnot : z ∉ tsupport φ.val := fun hs => hz (interior_subset (φ.property.2.2 hs))
        have hnotSup : z ∉ Function.support φ.val := fun hs => hnot (subset_tsupport _ hs)
        have hfd := fderiv_of_notMem_tsupport ℝ hnot
        have ht0 : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z = 0 := by
          change fderiv ℝ φ.val z (0,1) = 0
          rw [hfd,zero_apply]
        simp [ht0]
  have htimeRestricted : (∫ z in C,
      (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))*φ.val z) =
      -∫ z in C, (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    calc
      _ = ∫ z in C, (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*v (z.1,z.2-s))*φ.val z := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
        rw [hDloc z hz]
      _ = ∫ z, (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*v (z.1,z.2-s))*φ.val z := hleft
      _ = -∫ z, (∫ s : ℝ, h⁻¹*κ (s/h)*v (z.1,z.2-s))*
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := htimeGlobal
      _ = -∫ z in C, (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by rw [hright]
  have hlocalTime : (∫ z in C,
      (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))*φ.val z) =
      -∫ z in C, (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := htimeRestricted
  have hfirstInt : Integrable (fun z : PParabolic.Space n × ℝ =>
      -(∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      (volume.restrict C) := by
    apply htimeInt.neg.congr
    filter_upwards [] with z
    simp only [Pi.neg_apply]
    ring
  have hM := PParabolic.Regularity.Internal.Resolutivity.local_mollified_difference_equation p hC hC' hC'U hbuffer
    hκ.continuous hcκ hks hκn hκi hup hJ heq hh φ
  have hMints : (∫ z in C,
      -(∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)+
      (∫ z in C, inner ℝ (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0 := by
    rw [← integral_add hfirstInt hfluxInt]
    exact hM.2
  have hfirstEq : (∫ z in C,
      -(∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) =
      ∫ z in C, (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))*φ.val z := by
    calc
      _ = ∫ z in C,
          -((∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) := by
        apply integral_congr_ae
        filter_upwards [] with z
        ring
      _ = -∫ z in C,
          (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
        exact integral_neg _
      _ = ∫ z in C,
          (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))*φ.val z := hlocalTime.symm
  have hsumRewrite :
      (∫ z in C, (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))*φ.val z)+
        (∫ z in C, inner ℝ (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0 := by
    rw [← hfirstEq]
    exact hMints
  rw [integral_add hderivInt hfluxInt]
  exact hsumRewrite

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.mollified_product_test_step {n : ℕ} (p : PParabolic.Exponent)
    (_hn : 1 ≤ n) {U C C' : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {g J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g)
    (hu2 : MemLp u 2 (volume.restrict C'))
    (hJ : MemLp J p.dual.q (volume.restrict C'))
    (heq : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, -u z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z+
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0)
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)) {h : ℝ} (hh : h ∈ Ioo 0 h0) :
    let wh := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h))*(U.indicator u) (z.1,z.2-s)
    let gh := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) • (U.indicator g) (z.1,z.2-s)
    let Jh := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s)
    let dh := fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s)
    let ζ := fun z : PParabolic.Space n × ℝ => η.val z*η.val z
    (MemLp wh 2 (volume.restrict C) ∧
      MemLp wh p.q (volume.restrict C) ∧
      MemLp gh p.q (volume.restrict C) ∧
      MemLp Jh p.dual.q (volume.restrict C) ∧
      MemLp dh 2 (volume.restrict C) ∧
      (∀ᵐ z ∂(volume.restrict C), HasDerivAt
        (fun t => ∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,t-s)) (dh z) z.2) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
        (∫ z in C, dh z*φ.val z+inner ℝ (Jh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0) ∧
      (ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ interior C) ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (interior C) (fun z => ζ z*wh z)
        (fun z => ζ z • gh z+wh z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) ∧
      (∫ z in C, dh z*(ζ z*wh z)+inner ℝ (Jh z)
        (ζ z • gh z+wh z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)) = 0 ∧
      (∫ z in C, ζ z*wh z*dh z) =
        -∫ z in C, η.val z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z*(wh z)^2 ∧
      (∫ z in C, ζ z*inner ℝ (Jh z) (gh z)) =
      (∫ z in C, η.val z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z*(wh z)^2)-
        2*∫ z in C, η.val z*wh z*inner ℝ (Jh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)) := by
  dsimp only
  obtain ⟨hup,hgp⟩ := hEu.memLp_compact hU hC' hC'U
  have hconv := PParabolic.Regularity.Internal.Resolutivity.local_mollifier_convergence p hC hC' hCC' hC'U hh0 hbuffer
    hκ hcκ hks hκn hκi hu2 hup hgp hJ
  dsimp only at hconv
  rcases hconv with ⟨hper, hL2, hLp, hgLp, hJLp⟩
  have hwh2 (hh : h ∈ Ioo 0 h0) : MemLp (fun z : PParabolic.Space n × ℝ =>
      ∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s)) 2 (volume.restrict C) := by
    exact (hper h hh).1
  have hwhp : MemLp (fun z : PParabolic.Space n × ℝ =>
      ∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s)) p.q (volume.restrict C) :=
    (hper h hh).2.1
  have hghp : MemLp (fun z : PParabolic.Space n × ℝ =>
      ∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator g) (z.1,z.2-s)) p.q
      (volume.restrict C) := (hper h hh).2.2.1
  have hJhp : MemLp (fun z : PParabolic.Space n × ℝ =>
      ∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s)) p.dual.q
      (volume.restrict C) := (hper h hh).2.2.2.1
  have hdh2 : MemLp (fun z : PParabolic.Space n × ℝ =>
      ∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s)) 2
      (volume.restrict C) := (hper h hh).2.2.2.2.1
  let ζ : PParabolic.Space n × ℝ → ℝ := fun z => η.val z*η.val z
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := η.property.1.mul η.property.1
  have hcζ : HasCompactSupport ζ := η.property.2.1.mul_left
  have hKU : tsupport η.val ⊆ interior C := η.property.2.2
  have hKζ : tsupport ζ ⊆ interior C := tsupport_mul_subset_left.trans hKU
  have hKC : tsupport η.val ⊆ C := hKU.trans interior_subset
  have hzero (z : PParabolic.Space n × ℝ) (hz : z ∉ tsupport η.val) : η.val z = 0 :=
    image_eq_zero_of_notMem_tsupport hz
  have hfs : Function.support (fun z => ζ z *
      (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))) ⊆ tsupport η.val := by
    intro z hz
    by_contra hzK
    have he : ζ z=0 := by simp [ζ,hzero z hzK]
    exact (Function.mem_support.mp hz) (by simp [he])
  have hgradζ (z : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z =
      (2*η.val z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z :=
    Wiener.Resolutivity.testSpatialGradient_square η.val η.property.1 z
  have hgs : Function.support (fun z =>
      ζ z • (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator g) (z.1,z.2-s))+
      (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)
      ⊆ tsupport η.val := by
    intro z hz
    by_contra hzK
    have he : ζ z=0 := by simp [ζ,hzero z hzK]
    have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z=0 := by rw [hgradζ z, hzero z hzK]; simp
    exact (Function.mem_support.mp hz) (by simp [he,hg])
  have hEwh := hEu.time_convolution_hasEnergy hU hC hC' hCC' hC'U hh0 hbuffer
    hκ.continuous hcκ hks hκn hκi hh
  have hEprod := hEwh.smooth_mul ζ hζ hcζ
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  have htwo : two.q = 2 := by simp [two, PParabolic.Exponent.q]
  have htwoDualLocal : two.dual.q = 2 := by
    norm_num [two, PParabolic.Exponent.dual, PParabolic.Exponent.q, PParabolic.Exponent.conjugate]
  let : ENNReal.HolderTriple ∞ two.q two.q :=
    (ENNReal.holderTriple_iff ∞ two.q two.q).2 (by simp)
  let : ENNReal.HolderTriple two.q ∞ two.q :=
    (ENNReal.holderTriple_iff two.q ∞ two.q).2 (by simp)
  have hζTopC : MemLp ζ ∞ (volume.restrict C) :=
    (hζ.continuous.memLp_of_hasCompactSupport hcζ).restrict C
  have hf2C : MemLp (fun z => ζ z *
      (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))) two.q
      (volume.restrict C) := by
    have hwhTwo : MemLp (fun z : PParabolic.Space n × ℝ =>
        ∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s)) two.q
        (volume.restrict C) := by rw [htwo]; exact hwh2 hh
    have hm : MemLp (fun z =>
        (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*ζ z) two.q
        (volume.restrict C) := hζTopC.mul hwhTwo
    simpa only [mul_comm] using hm
  have hf2K : MemLp (fun z => ζ z *
      (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))) 2
      (volume.restrict (tsupport η.val)) := by
    have hμ : volume.restrict (tsupport η.val) ≤ volume.restrict C :=
      Measure.restrict_mono hKC le_rfl
    have hm := hf2C.mono_measure hμ
    rw [htwo] at hm
    exact hm
  have hf2 : MemLp (fun z => ζ z *
      (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))) 2 volume :=
    Wiener.Resolutivity.memLp_of_compact_support η.property.2.1 hf2K hfs
  have htest (φ : PParabolic.Analysis.smoothTestSubmodule (interior C)) :
      (∫ z in C, (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))*φ.val z+
        inner ℝ (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0 := by
    exact Wiener.Resolutivity.local_convolved_test_derivative_form p hC hC' hC'U hbuffer hκ hcκ hks hκn hκi
      hu2 hup hJ heq hh φ (hwh2 hh) (hJhp) (hdh2)
  have htestExtend := Wiener.Resolutivity.compact_weak_test_ext p isOpen_interior
    (η.property.2.1) hKU hEprod hfs hgs hf2
    (D := fun z => ∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))
    (F := fun z => ∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s))
    (hper h hh).2.2.2.2.1 (hJhp) htest
  have htestProduct :
      (∫ z in C, (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))*
        (ζ z * (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s)))+
        inner ℝ (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s))
          (ζ z • (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator g) (z.1,z.2-s))+
            (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s)) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)) = 0 := htestExtend
  have hv : MemLp (C'.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hC'.measurableSet).2 hu2
  have htimeGlobal := Wiener.Resolutivity.global_l2_time_convolution_square_by_parts hv hκ hcκ hh.1 hκn hκi
    η.val η.property.1 η.property.2.1
  have hWloc (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      (∫ s : ℝ, h⁻¹*κ (s/h)*(C'.indicator u) (z.1,z.2-s)) =
        ∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s) := by
    simpa only [smul_eq_mul] using (PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hbuffer
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks) u hz)
  have hDloc (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(C'.indicator u) (z.1,z.2-s)) =
        ∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s) := by
    simpa only [smul_eq_mul] using (PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_extension_eq hC'U hh hbuffer
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaled_deriv_kernel_support hks hh.1) u hz)
  have htime : (∫ z in C, (η.val z)^2 *
      (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s)) *
      (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s))) =
      -∫ z in C, η.val z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
        (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))^2 := by
    calc
      _ = ∫ z in C, (η.val z)^2 *
          (∫ s : ℝ, h⁻¹*κ (s/h)*(C'.indicator u) (z.1,z.2-s)) *
          (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(C'.indicator u) (z.1,z.2-s)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
        rw [hWloc z hz,hDloc z hz]
      _ = ∫ z, (η.val z)^2 *
          (∫ s : ℝ, h⁻¹*κ (s/h)*(C'.indicator u) (z.1,z.2-s)) *
          (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(C'.indicator u) (z.1,z.2-s)) := by
        exact setIntegral_eq_integral_of_forall_compl_eq_zero
          (f := fun z : PParabolic.Space n × ℝ => (η.val z)^2 *
            (∫ s : ℝ, h⁻¹*κ (s/h)*(C'.indicator u) (z.1,z.2-s)) *
            (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*(C'.indicator u) (z.1,z.2-s)))
          (s := C) (μ := volume) (by
            intro z hz
            have hη0 := hzero z (fun hk => hz (hKC hk))
            simp [hη0])
      _ = -∫ z, η.val z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
          (∫ s : ℝ, h⁻¹*κ (s/h)*(C'.indicator u) (z.1,z.2-s))^2 := htimeGlobal
      _ = -∫ z in C, η.val z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
          (∫ s : ℝ, h⁻¹*κ (s/h)*(C'.indicator u) (z.1,z.2-s))^2 := by
        congr 1
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero
          (f := fun z : PParabolic.Space n × ℝ => η.val z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
            (∫ s : ℝ, h⁻¹*κ (s/h)*(C'.indicator u) (z.1,z.2-s))^2)
          (s := C) (μ := volume) (by
            intro z hz
            have hη0 := hzero z (fun hk => hz (hKC hk))
            simp [hη0])).symm
      _ = -∫ z in C, η.val z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
          (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))^2 := by
        congr 1
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
        rw [hWloc z hz]
  have hformula : (∫ z in C, ζ z*inner ℝ
      (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s))
      (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator g) (z.1,z.2-s))) =
      (∫ z in C, η.val z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z*
        (∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))^2)-
      2*∫ z in C, η.val z*(∫ s : ℝ, h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s))*
        inner ℝ (∫ s : ℝ, (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) := by
    let W : PParabolic.Space n × ℝ → ℝ := fun z => ∫ s : ℝ,
      h⁻¹*κ (s/h)*(U.indicator u) (z.1,z.2-s)
    let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ s : ℝ,
      (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s)
    let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) • (U.indicator J) (z.1,z.2-s)
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) • (U.indicator g) (z.1,z.2-s)
    have hIntD : Integrable (fun z => D z*(ζ z*W z)) (volume.restrict C) := by
      let : ENNReal.HolderConjugate two.q two.dual.q := two.holder_conjugate
      have htwoD : MemLp D two.q (volume.restrict C) := by rw [htwo]; exact hdh2
      have htwoW : MemLp W two.dual.q (volume.restrict C) := by
        rw [htwoDualLocal]
        exact hwh2 hh
      have hi := htwoD.integrable_mul htwoW
      have hζC : MemLp ζ ∞ (volume.restrict C) := hζTopC
      have hi' := hi.smul_of_top_right hζC
      convert hi' using 1
      ext z
      change D z * (ζ z * W z) = ζ z * (D z * W z)
      ring
    have hJHG : Integrable (fun z => inner ℝ (H z) (ζ z • G z))
        (volume.restrict C) := PParabolic.Analysis.Internal.integrable_dual_inner p hJhp (hghp.smul hζTopC)
    have hJcross : Integrable (fun z => inner ℝ (H z)
        (W z • ((η.val z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))) (volume.restrict C) := by
      have hetaTop : MemLp η.val ∞ (volume.restrict C) :=
        (η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1).restrict C
      have hgηTop : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val) ∞ (volume.restrict C) :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient η.property.1 η.property.2.1 ∞ volume).restrict C
      let : ENNReal.HolderTriple ∞ p.q p.q :=
        (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
      let : ENNReal.HolderTriple p.q ∞ p.q :=
        (ENNReal.holderTriple_iff p.q ∞ p.q).2 (by simp)
      have hV : MemLp ((fun z => W z) •
          (fun z => η.val z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))
          p.q (volume.restrict C) := by
        have hcoef : MemLp (fun z => η.val z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) ∞
            (volume.restrict C) := by
          exact hgηTop.smul hetaTop
        exact MemLp.smul (p := p.q) (q := ∞) (r := p.q) hcoef hwhp
      have hcross' := PParabolic.Analysis.Internal.integrable_dual_inner p hJhp hV
      apply hcross'.congr
      filter_upwards [] with z
      dsimp [H]
    have hsum := htestProduct
    have hsumEq : (fun z => D z*(ζ z*W z)+inner ℝ (H z)
        (ζ z • G z+W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)) =
        (fun z => D z*(ζ z*W z)+(inner ℝ (H z) (ζ z • G z)+
          inner ℝ (H z) (W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z))) := by
      funext z
      simp only [inner_add_right]
    have hsumInt : ∫ z in C, D z*(ζ z*W z)+inner ℝ (H z)
        (ζ z • G z+W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) = 0 := by
      simpa only [W,D,H,G,ζ] using htestProduct
    rw [hsumEq] at hsumInt
    change (∫ z in C, D z*(ζ z*W z) +
      (inner ℝ (H z) (ζ z • G z) +
        inner ℝ (H z) (W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z))) = 0 at hsumInt
    have hJgradZeta : Integrable (fun z => inner ℝ (H z)
        (W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)) (volume.restrict C) := by
      have hscaled := hJcross.const_mul (2 : ℝ)
      apply hscaled.congr
      filter_upwards [] with z
      rw [hgradζ z]
      simp only [real_inner_smul_right, smul_smul]
      ring
    have hlin : (∫ z, (D z*(ζ z*W z) +
        (inner ℝ (H z) (ζ z • G z) +
          inner ℝ (H z) (W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z))) ∂ volume.restrict C) =
        (∫ z, D z*(ζ z*W z) ∂ volume.restrict C) +
          ((∫ z, inner ℝ (H z) (ζ z • G z) ∂ volume.restrict C) +
            (∫ z, inner ℝ (H z) (W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) ∂ volume.restrict C)) := by
      calc
        _ = (∫ z, D z*(ζ z*W z) ∂ volume.restrict C) +
            (∫ z, (inner ℝ (H z) (ζ z • G z) +
              inner ℝ (H z) (W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)) ∂ volume.restrict C) :=
          integral_add hIntD (hJHG.add hJgradZeta)
        _ = _ := by congr 1; exact integral_add hJHG hJgradZeta
    change (∫ z, (D z*(ζ z*W z) +
        (inner ℝ (H z) (ζ z • G z) +
          inner ℝ (H z) (W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z))) ∂ volume.restrict C) = 0 at hsumInt
    rw [hlin] at hsumInt
    have hfluxEq : (∫ z in C, inner ℝ (H z) (ζ z • G z)) =
        (∫ z in C, η.val z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z*W z^2)-
          2*∫ z in C, η.val z*W z*inner ℝ (H z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z) := by
      have htime' : (∫ z in C, D z*(ζ z*W z)) =
          -∫ z in C, η.val z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z*W z^2 := by
        calc
          _ = ∫ z in C, η.val z^2 * W z * D z := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
            dsimp [D,W,ζ]
            ring
          _ = -∫ z in C, η.val z*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z*W z^2 := htime
      rw [htime'] at hsumInt
      have hcrossEq : (fun z => inner ℝ (H z)
          (W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)) =
          (fun z => 2*(η.val z*W z*inner ℝ (H z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))) := by
        funext z
        rw [hgradζ z]
        simp only [real_inner_smul_right]
        ring
      have hcrossIntegral := integral_congr_ae (μ := volume.restrict C)
        (Eventually.of_forall fun z => congrFun hcrossEq z)
      rw [hcrossIntegral] at hsumInt
      rw [integral_const_mul] at hsumInt
      linarith
    simpa only [W,H,G,ζ,real_inner_smul_right] using hfluxEq
  let dh : PParabolic.Space n × ℝ → ℝ := fun z => ∫ s : ℝ,
    (h⁻¹)^2*deriv κ (s/h)*(U.indicator u) (z.1,z.2-s)
  refine ⟨(hper h hh).1, (hper h hh).2.1, (hper h hh).2.2.1,
    (hper h hh).2.2.2.1, (hper h hh).2.2.2.2.1, (hper h hh).2.2.2.2.2,
    htest, ⟨hζ,hcζ,hKζ⟩, hEprod, htestProduct, ?_, ?_⟩
  · simpa only [dh,ζ,pow_two,mul_assoc] using htime
  · simpa [ζ, pow_two] using hformula

end Wiener.Resolutivity
end
